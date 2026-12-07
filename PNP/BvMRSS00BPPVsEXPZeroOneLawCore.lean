/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvMRSS00BettingGameAndMeasureCore
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Buhrman–van Melkebeek–Regan–Sivakumar–Strauss (2000): `BPP` Amplification & Bad-Randomness Measure

This module formalizes the first half of the `BPP` vs. `EXP` construction of Harry Buhrman,
Dieter van Melkebeek, Kenneth W. Regan, D. Sivakumar, and Martin Strauss,
*"A Generalization of Resource-Bounded Measure, with Application to the BPP vs. EXP Problem"*,
*SIAM Journal on Computing* **30**(2):576–601, 2000 (`doi:10.1137/s0097539798343891`; extended
abstract in *15th STACS '98*, LNCS 1373, pp. 161–171, 1998, `doi:10.1007/bfb0028558`).

## Contents

1. **Concrete Clocked `InBPP` and Pure-`ℚ` Chernoff Amplification:**
   - `InBPP` over `PNP.BinaryMachine.Program` with polynomial randomness `m` and step bound `T`.
   - Pure-`ℚ` multiplicative-weight Chernoff bound (`bvmrss00_chernoff_majority_bound`) and
     exponential majority error amplification (`bvmrss00_bpp_error_amplification`).
2. **Contiguous Amplified Coin Layout and Bad-Randomness Lutz Martingale (`X₁`):**
   - Disjoint coin-block placement `coinBase` into `true`-prefixed words and exact
     conditional-expectation Lutz `p₂`-martingale witnessing
     `HasLutzMeasureZero (BadRandSet p m T)` (`bvmrss00_bad_rand_has_lutz_measure_zero`).
-/

set_option autoImplicit false

namespace PNP.BvMRSS00

open scoped BigOperators

/-! ## Section 1: Concrete Clocked `InBPP` and Pure-`ℚ` Chernoff Amplification -/

/-- Exact rational fraction of `m`-bit random strings satisfying Boolean predicate `P`. -/
def bitProb (m : ℕ) (P : (Fin m → Bool) → Bool) : ℚ :=
  ((Finset.univ.filter (fun r : Fin m → Bool => P r = true)).card : ℚ) / ((2 : ℚ) ^ m)

/-- `bitProb` is always non-negative. -/
theorem bitProb_nonneg (m : ℕ) (P : (Fin m → Bool) → Bool) : 0 ≤ bitProb m P := by
  unfold bitProb; positivity

/-- `bitProb` is always at most `1`. -/
theorem bitProb_le_one (m : ℕ) (P : (Fin m → Bool) → Bool) : bitProb m P ≤ 1 := by
  unfold bitProb
  have hcard : (Finset.univ.filter (fun r : Fin m → Bool => P r = true)).card ≤ 2 ^ m := by
    calc
      (Finset.univ.filter (fun r : Fin m → Bool => P r = true)).card
        ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ m := by simp [Fintype.card_pi, Fintype.card_bool]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hcard

/-- Concrete clocked randomized polynomial-time class `InBPP` over `BinaryMachine.Program`:
for every input `x`, `p` runs in `T.eval |x|` steps on `r ++ x` for uniform `m.eval |x|`-bit
randomness `r` and errs with probability strictly less than `1 / 3` (equivalently, succeeds with
probability strictly greater than `2 / 3`). -/
def InBPP (L : Lang) : Prop :=
  ∃ (p : PNP.BinaryMachine.Program) (m T : PolyBound),
    ∀ x : Word,
      (∀ r : Fin (m.eval x.length) → Bool,
        ∃ b : Bool, PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) = some b) ∧
      bitProb (m.eval x.length) (fun r =>
        decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) ≠ some (L x))) <
        (1 : ℚ) / 3

/-- Helper: `List.ofFn` on `bitsOfNat m k` matches the binary digits of `k < 2 ^ m`. -/
def natToFinBits (m k : ℕ) : Fin m → Bool :=
  fun i => decide ((k / 2 ^ i.val) % 2 = 1)

/-- `List.ofFn (natToFinBits m k)` equals `bitsOfNat m k`. -/
theorem ofFn_natToFinBits (m k : ℕ) : List.ofFn (natToFinBits m k) = bitsOfNat m k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, bitsOfNat]
    congr 1
    · simp [natToFinBits]
    · have hfn : (fun i : Fin m => natToFinBits (m + 1) k i.succ) = natToFinBits m (k / 2) := by
        funext i
        simp only [natToFinBits, Fin.val_succ, Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [hfn, ih (k / 2)]

/-- Convert a Boolean function `Fin m → Bool` back into its `ℕ` index `< 2 ^ m`. -/
def finBitsToNat : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, r => (if r 0 then 1 else 0) + 2 * finBitsToNat (fun i : Fin m => r i.succ)

/-- `finBitsToNat r < 2 ^ m`. -/
theorem finBitsToNat_lt : ∀ {m : ℕ} (r : Fin m → Bool), finBitsToNat r < 2 ^ m
  | 0, _ => by simp [finBitsToNat]
  | m + 1, r => by
    have ih := finBitsToNat_lt (fun i : Fin m => r i.succ)
    simp only [finBitsToNat, Nat.pow_succ]
    cases r 0 <;> simp <;> omega

/-- `natToFinBits m (finBitsToNat r) = r`. -/
theorem natToFinBits_finBitsToNat : ∀ {m : ℕ} (r : Fin m → Bool),
    natToFinBits m (finBitsToNat r) = r
  | 0, r => by funext i; exact Fin.elim0 i
  | m + 1, r => by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [natToFinBits, finBitsToNat, Fin.val_zero, pow_zero, Nat.div_one]
      cases h0 : r 0 <;> simp
    · have hdiv : finBitsToNat r / 2 = finBitsToNat (fun l : Fin m => r l.succ) := by
        simp only [finBitsToNat]
        cases r 0
        · simp
        · simp; omega
      have hrec := congrFun (natToFinBits_finBitsToNat (fun l : Fin m => r l.succ)) j
      simp only [natToFinBits, Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact hrec

/-- `finBitsToNat (natToFinBits m k) = k` for all `k < 2 ^ m`. -/
theorem finBitsToNat_natToFinBits : ∀ {m k : ℕ}, k < 2 ^ m →
    finBitsToNat (natToFinBits m k) = k
  | 0, k, hk => by simp at hk; simp [finBitsToNat, hk]
  | m + 1, k, hk => by
    have hlt : k / 2 < 2 ^ m := by rw [Nat.pow_succ] at hk; omega
    have hfn : (fun i : Fin m => natToFinBits (m + 1) k i.succ) = natToFinBits m (k / 2) := by
      funext i; simp only [natToFinBits, Fin.val_succ, Nat.pow_succ', Nat.div_div_eq_div_mul]
    simp only [finBitsToNat, hfn, finBitsToNat_natToFinBits hlt]
    simp only [natToFinBits, Fin.val_zero, pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm] <;> omega

/-- Exact bijection between `Fin (2 ^ m)` and `Fin m → Bool`. -/
def finTwoPowEquivBits (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun k := natToFinBits m k.val
  invFun r := ⟨finBitsToNat r, finBitsToNat_lt r⟩
  left_inv k := Fin.ext (finBitsToNat_natToFinBits k.isLt)
  right_inv r := natToFinBits_finBitsToNat r

private theorem evalProg_ite {C T F : BvProg} {v r : BvVal} {b : Bool} {fC fB fuel : ℕ}
    (hC : evalProg fC C v = some (.bool b))
    (hB : evalProg fB (if b then T else F) v = some r)
    (hf : max fC fB + 1 ≤ fuel) : evalProg fuel (.ite C T F) v = some r := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalProg, Option.bind_eq_some_iff]
    refine ⟨.bool b, evalProg_mono (by omega) hC, ?_⟩
    cases b
    · simpa using evalProg_mono (by omega) hB
    · simpa using evalProg_mono (by omega) hB

/-- **Pure-`ℚ` Multiplicative-Weight Chernoff Majority Bound (`bvmrss00_chernoff_majority_bound`):**
If a Boolean error predicate `bad : Fin m → Bool` holds on fewer than `1 / 3` of `{0,1}^m`, then
among `2 * k + 1` independent random trials `R : Fin (2 * k + 1) → (Fin m → Bool)`, the exact
rational fraction of trials where at least `k + 1` coordinates err is at most `(2 / 3) * (8 / 9)^k`. -/
theorem bvmrss00_chernoff_majority_bound {m : ℕ} (bad : (Fin m → Bool) → Bool)
    (hbad : bitProb m bad < (1 : ℚ) / 3) (k : ℕ) :
    ((Finset.univ.filter (fun R : Fin (2 * k + 1) → (Fin m → Bool) =>
        k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => bad (R j) = true)).card)).card : ℚ) /
      ((2 : ℚ) ^ ((2 * k + 1) * m)) ≤
      ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ k := by
  let t := 2 * k + 1
  let w : (Fin m → Bool) → ℚ := fun r => if bad r = true then 2 else 1
  let W : (Fin t → (Fin m → Bool)) → ℚ := fun R => ∏ j : Fin t, w (R j)
  have hw_pos : ∀ r, 0 ≤ w r := fun r => by dsimp only [w]; split_ifs <;> norm_num
  have hW_nonneg : ∀ R, 0 ≤ W R := fun R => Finset.prod_nonneg (fun j _ => hw_pos (R j))
  have hsum_w : ∑ r : Fin m → Bool, w r ≤ ((4 : ℚ) / 3) * (2 : ℚ) ^ m := by
    have hsplit : ∑ r : Fin m → Bool, w r =
        ((Finset.univ.filter (fun r : Fin m → Bool => bad r = true)).card : ℚ) + (2 : ℚ) ^ m := by
      have h1 : ∀ r : Fin m → Bool, w r = (if bad r = true then (1 : ℚ) else 0) + 1 := by
        intro r; dsimp only [w]; split_ifs <;> norm_num
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hsplit]
    unfold bitProb at hbad
    have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    have hlt : ((Finset.univ.filter (fun r : Fin m → Bool => bad r = true)).card : ℚ) <
        ((1 : ℚ) / 3) * (2 : ℚ) ^ m := (div_lt_iff₀ h2m).mp hbad
    linarith
  have hsum_W : ∑ R : Fin t → (Fin m → Bool), W R ≤ (((4 : ℚ) / 3) * (2 : ℚ) ^ m) ^ t := by
    have hprod : ∑ R : Fin t → (Fin m → Bool), ∏ j : Fin t, w (R j) =
        ∏ _j : Fin t, ∑ r : Fin m → Bool, w r :=
      (Fintype.prod_sum (fun (_ : Fin t) (r : Fin m → Bool) => w r)).symm
    rw [show (∑ R : Fin t → (Fin m → Bool), W R) = ∏ _j : Fin t, ∑ r : Fin m → Bool, w r from hprod]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_nonneg : 0 ≤ ∑ r : Fin m → Bool, w r := Finset.sum_nonneg (fun r _ => hw_pos r)
    exact pow_le_pow_left₀ hsum_nonneg hsum_w t
  let badTrials := Finset.univ.filter (fun R : Fin t → (Fin m → Bool) =>
    k + 1 ≤ (Finset.univ.filter (fun j : Fin t => bad (R j) = true)).card)
  have hW_ge : ∀ R ∈ badTrials, (2 : ℚ) ^ (k + 1) ≤ W R := by
    intro R hR
    have hcard : k + 1 ≤ (Finset.univ.filter (fun j : Fin t => bad (R j) = true)).card :=
      (Finset.mem_filter.mp hR).2
    have hW_eq : W R = (2 : ℚ) ^ (Finset.univ.filter (fun j : Fin t => bad (R j) = true)).card := by
      dsimp only [W, w]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin t => bad (R j) = true)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => bad (R j) = true),
          (if bad (R j) = true then (2 : ℚ) else 1) =
          (2 : ℚ) ^ (Finset.univ.filter (fun j : Fin t => bad (R j) = true)).card := by
        calc
          ∏ j ∈ Finset.univ.filter (fun j : Fin t => bad (R j) = true),
              (if bad (R j) = true then (2 : ℚ) else 1)
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin t => bad (R j) = true), (2 : ℚ) :=
              Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          _ = (2 : ℚ) ^ (Finset.univ.filter (fun j : Fin t => bad (R j) = true)).card :=
              Finset.prod_const _
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin t => ¬ bad (R j) = true),
          (if bad (R j) = true then (2 : ℚ) else 1) = 1 := by
        calc
          ∏ j ∈ Finset.univ.filter (fun j : Fin t => ¬ bad (R j) = true),
              (if bad (R j) = true then (2 : ℚ) else 1)
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin t => ¬ bad (R j) = true), (1 : ℚ) :=
              Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          _ = 1 := Finset.prod_const_one
      rw [h1, h2, mul_one]
    rw [hW_eq]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hcard
  have hmarkov : (badTrials.card : ℚ) * (2 : ℚ) ^ (k + 1) ≤ ∑ R : Fin t → (Fin m → Bool), W R := by
    calc
      (badTrials.card : ℚ) * (2 : ℚ) ^ (k + 1)
        = ∑ _R ∈ badTrials, (2 : ℚ) ^ (k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ R ∈ badTrials, W R := Finset.sum_le_sum hW_ge
      _ ≤ ∑ R : Fin t → (Fin m → Bool), W R :=
          Finset.sum_le_univ_sum_of_nonneg hW_nonneg
  have hbound : (badTrials.card : ℚ) * (2 : ℚ) ^ (k + 1) ≤
      ((4 : ℚ) / 3) ^ t * (2 : ℚ) ^ (t * m) := by
    have hpow : (((4 : ℚ) / 3) * (2 : ℚ) ^ m) ^ t = ((4 : ℚ) / 3) ^ t * (2 : ℚ) ^ (t * m) := by
      rw [mul_pow, ← pow_mul, mul_comm m t]
    exact le_trans hmarkov (hpow ▸ hsum_W)
  have h2tm : (0 : ℚ) < (2 : ℚ) ^ (t * m) := by positivity
  have h2k1 : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  have hdiv1 : (badTrials.card : ℚ) / (2 : ℚ) ^ (t * m) ≤ ((4 : ℚ) / 3) ^ t / (2 : ℚ) ^ (k + 1) := by
    rw [div_le_div_iff₀ h2tm h2k1]
    linarith
  have halg : ((4 : ℚ) / 3) ^ t / (2 : ℚ) ^ (k + 1) = ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ k := by
    have ht : t = 2 * k + 1 := rfl
    have h43 : ((4 : ℚ) / 3) ^ 2 = (16 : ℚ) / 9 := by norm_num
    have h16 : ((16 : ℚ) / 9) ^ k / (2 : ℚ) ^ k = ((8 : ℚ) / 9) ^ k := by
      rw [← div_pow]; congr 1; norm_num
    calc
      ((4 : ℚ) / 3) ^ t / (2 : ℚ) ^ (k + 1)
        = ((((4 : ℚ) / 3) ^ 2) ^ k * ((4 : ℚ) / 3)) / ((2 : ℚ) ^ k * 2) := by
            rw [ht, pow_succ ((4 : ℚ) / 3), pow_mul, pow_succ (2 : ℚ)]
      _ = (((16 : ℚ) / 9) ^ k / (2 : ℚ) ^ k) * (((4 : ℚ) / 3) / 2) := by rw [h43]; ring
      _ = ((8 : ℚ) / 9) ^ k * ((2 : ℚ) / 3) := by rw [h16]; norm_num
      _ = ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ k := by ring
  simpa only [t, badTrials, halg] using hdiv1

/-- Arithmetic helper: `(8 / 9) ^ 6 < 1 / 2` in `ℚ`. -/
theorem eight_ninths_pow_six_lt_half : ((8 : ℚ) / 9) ^ 6 < (1 : ℚ) / 2 := by norm_num

/-- Arithmetic helper: `(2 / 3) * (8 / 9) ^ (6 * q) < (1 / 2) ^ q` for all `q : ℕ`. -/
theorem chernoff_decay_lt_inv_two_pow (q : ℕ) :
    ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (6 * q) < (1 : ℚ) / ((2 : ℚ) ^ q) := by
  have h1 : ((8 : ℚ) / 9) ^ (6 * q) ≤ ((1 : ℚ) / 2) ^ q := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (le_of_lt eight_ninths_pow_six_lt_half) q
  have h2 : ((1 : ℚ) / 2) ^ q = (1 : ℚ) / ((2 : ℚ) ^ q) := by rw [one_div, inv_pow, one_div]
  have hpos : (0 : ℚ) < (1 : ℚ) / ((2 : ℚ) ^ q) := by positivity
  calc
    ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (6 * q)
      ≤ ((2 : ℚ) / 3) * ((1 : ℚ) / ((2 : ℚ) ^ q)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ < 1 * ((1 : ℚ) / ((2 : ℚ) ^ q)) := mul_lt_mul_of_pos_right (by norm_num) hpos
    _ = (1 : ℚ) / ((2 : ℚ) ^ q) := one_mul _

/-- Majority vote of `t` Boolean values: `true` iff strictly more than `t / 2` entries are `true`. -/
def majBool {t : ℕ} (bs : Fin t → Bool) : Bool :=
  decide (t / 2 < (Finset.univ.filter (fun j : Fin t => bs j = true)).card)

/-- For odd `t = 2 * k + 1`, `majBool bs ≠ b` implies at least `k + 1` coordinates differ from `b`. -/
theorem majBool_ne_imp_many_bad {k : ℕ} (bs : Fin (2 * k + 1) → Bool) (b : Bool)
    (hne : majBool bs ≠ b) :
    k + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k + 1) => decide (bs j ≠ b) = true)).card := by
  let trues := Finset.univ.filter (fun j : Fin (2 * k + 1) => bs j = true)
  let falses := Finset.univ.filter (fun j : Fin (2 * k + 1) => bs j = false)
  have hpart : trues.card + falses.card = 2 * k + 1 := by
    have hdisj : Disjoint trues falses := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      rw [h1] at h2; cases h2
    have hunion : trues ∪ falses = Finset.univ := by
      ext j
      simp only [trues, falses, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases bs j <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  cases b with
  | true =>
    have hmaj : ¬ ((2 * k + 1) / 2 < trues.card) := by
      simpa [majBool, trues] using hne
    have hfeq : Finset.univ.filter (fun j : Fin (2 * k + 1) => decide (bs j ≠ true) = true) = falses := by
      ext j; simp [falses]
    rw [hfeq]; omega
  | false =>
    have hmaj : (2 * k + 1) / 2 < trues.card := by
      simpa [majBool, trues] using hne
    have hteq : Finset.univ.filter (fun j : Fin (2 * k + 1) => decide (bs j ≠ false) = true) = trues := by
      ext j; simp [trues]
    rw [hteq]; omega

/-- **Concrete `BPP` Error Amplification (`bvmrss00_bpp_error_amplification`):**
Given `InBPP L` via `(p, m, T)` and any target exponent `q : ℕ`, taking `t = 12 * q + 1`
independent trials yields majority-vote error strictly less than `2 ^ (-q)`. -/
theorem bvmrss00_bpp_error_amplification {L : Lang} {p : PNP.BinaryMachine.Program}
    {m T : PolyBound}
    (hp : ∀ x : Word,
      (∀ r : Fin (m.eval x.length) → Bool,
        ∃ b : Bool, PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) = some b) ∧
      bitProb (m.eval x.length) (fun r =>
        decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) ≠ some (L x))) <
        (1 : ℚ) / 3)
    (x : Word) (q : ℕ) :
    let t := 12 * q + 1
    let mx := m.eval x.length
    let Tx := T.eval x.length
    ((Finset.univ.filter (fun R : Fin t → (Fin mx → Bool) =>
        majBool (fun j => (PNP.BinaryMachine.evaluate p (List.ofFn (R j) ++ x) Tx).getD false) ≠
          L x)).card : ℚ) / ((2 : ℚ) ^ (t * mx)) <
      (1 : ℚ) / ((2 : ℚ) ^ q) := by
  intro t mx Tx
  let bad : (Fin mx → Bool) → Bool := fun r =>
    decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) Tx ≠ some (L x))
  have hsub : Finset.univ.filter (fun R : Fin (2 * (6 * q) + 1) → (Fin mx → Bool) =>
      majBool (fun j => (PNP.BinaryMachine.evaluate p (List.ofFn (R j) ++ x) Tx).getD false) ≠ L x) ⊆
      Finset.univ.filter (fun R : Fin (2 * (6 * q) + 1) → (Fin mx → Bool) =>
        6 * q + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * (6 * q) + 1) => bad (R j) = true)).card) := by
    intro R hR
    have hne := (Finset.mem_filter.mp hR).2
    have hmany := majBool_ne_imp_many_bad (k := 6 * q)
      (fun j => (PNP.BinaryMachine.evaluate p (List.ofFn (R j) ++ x) Tx).getD false) (L x) hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine le_trans hmany (Finset.card_le_card ?_)
    intro j hj
    have hjne := (Finset.mem_filter.mp hj).2
    simp only [decide_eq_true_eq] at hjne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [bad, decide_eq_true_eq]
    intro heq
    rw [heq] at hjne
    exact hjne rfl
  have ht_eq : t = 2 * (6 * q) + 1 := by dsimp only [t]; omega
  have hcard : ((Finset.univ.filter (fun R : Fin (2 * (6 * q) + 1) → (Fin mx → Bool) =>
      majBool (fun j => (PNP.BinaryMachine.evaluate p (List.ofFn (R j) ++ x) Tx).getD false) ≠
        L x)).card : ℚ) ≤
      ((Finset.univ.filter (fun R : Fin (2 * (6 * q) + 1) → (Fin mx → Bool) =>
        6 * q + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * (6 * q) + 1) => bad (R j) = true)).card)).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ ((2 * (6 * q) + 1) * mx) := by positivity
  have hbound : ((Finset.univ.filter (fun R : Fin (2 * (6 * q) + 1) → (Fin mx → Bool) =>
      majBool (fun j => (PNP.BinaryMachine.evaluate p (List.ofFn (R j) ++ x) Tx).getD false) ≠
        L x)).card : ℚ) / ((2 : ℚ) ^ ((2 * (6 * q) + 1) * mx)) <
      (1 : ℚ) / ((2 : ℚ) ^ q) :=
    calc
      ((Finset.univ.filter (fun R : Fin (2 * (6 * q) + 1) → (Fin mx → Bool) =>
          majBool (fun j => (PNP.BinaryMachine.evaluate p (List.ofFn (R j) ++ x) Tx).getD false) ≠
            L x)).card : ℚ) / ((2 : ℚ) ^ ((2 * (6 * q) + 1) * mx))
        ≤ ((Finset.univ.filter (fun R : Fin (2 * (6 * q) + 1) → (Fin mx → Bool) =>
            6 * q + 1 ≤ (Finset.univ.filter (fun j : Fin (2 * (6 * q) + 1) => bad (R j) = true)).card)).card : ℚ) /
          ((2 : ℚ) ^ ((2 * (6 * q) + 1) * mx)) := div_le_div_of_nonneg_right hcard (le_of_lt h2pos)
      _ ≤ ((2 : ℚ) / 3) * ((8 : ℚ) / 9) ^ (6 * q) :=
          bvmrss00_chernoff_majority_bound bad (hp x).2 (6 * q)
      _ < (1 : ℚ) / ((2 : ℚ) ^ q) := chernoff_decay_lt_inv_two_pow q
  have ht_cast : 2 * (6 * q) + 1 = t := by dsimp only [t]; omega
  convert hbound using 2
  · congr 1
    exact ht_cast.symm ▸ rfl
  · rw [ht_cast]

/-! ## Section 2: `BvProg` Combinators, `InCircuitSize`, and `InIoSubexp` Measure Zero -/

/-- Unary primitive combinator `bvUn op P := P; op`. -/
def bvUn (op : BvPrim) (P : BvProg) : BvProg := .comp P (.prim op)

/-- Binary primitive combinator `bvBin op P Q := (P, Q); op`. -/
def bvBin (op : BvPrim) (P Q : BvProg) : BvProg := .comp (.mkPair P Q) (.prim op)

/-- Boolean equality combinator `bvBoolEq P Q := (P ∧ Q) ∨ (¬P ∧ ¬Q)`. -/
def bvBoolEq (P Q : BvProg) : BvProg :=
  bvBin .boolOr (bvBin .boolAnd P Q) (bvBin .boolAnd (bvUn .boolNot P) (bvUn .boolNot Q))

/-- Fuel-split form of `evalProg_comp`. -/
theorem evalProg_comp' {P Q : BvProg} {v w r : BvVal} {f₁ f₂ fuel : ℕ}
    (h1 : evalProg f₁ P v = some w) (h2 : evalProg f₂ Q w = some r)
    (hf1 : f₁ + 1 ≤ fuel) (hf2 : f₂ + 1 ≤ fuel) : evalProg fuel (.comp P Q) v = some r :=
  evalProg_comp h1 h2 (by
    rcases le_total f₁ f₂ with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega)

/-- Fuel-split form of `evalProg_mkPair`. -/
theorem evalProg_mkPair' {P Q : BvProg} {v a b : BvVal} {f₁ f₂ fuel : ℕ}
    (h1 : evalProg f₁ P v = some a) (h2 : evalProg f₂ Q v = some b)
    (hf1 : f₁ + 1 ≤ fuel) (hf2 : f₂ + 1 ≤ fuel) : evalProg fuel (.mkPair P Q) v = some (.pair a b) :=
  evalProg_mkPair h1 h2 (by
    rcases le_total f₁ f₂ with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega)

/-- Fuel-split form of `evalProg_ite`. -/
theorem evalProg_ite' {C T F : BvProg} {v r : BvVal} {b : Bool} {fC fB fuel : ℕ}
    (hC : evalProg fC C v = some (.bool b))
    (hB : evalProg fB (if b then T else F) v = some r)
    (hfC : fC + 1 ≤ fuel) (hfB : fB + 1 ≤ fuel) : evalProg fuel (.ite C T F) v = some r :=
  evalProg_ite hC hB (by
    rcases le_total fC fB with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega)

/-- Constant combinator evaluation for any `fuel ≥ 1`. -/
theorem evalProg_const' (c v : BvVal) {fuel : ℕ} (hf : 1 ≤ fuel) :
    evalProg fuel (.constVal c) v = some c :=
  evalProg_mono hf (by simp [evalProg])

/-- Zero-cost primitive evaluation for any `fuel ≥ 1`. -/
theorem evalProg_prim0 {op : BvPrim} {v r : BvVal} {fuel : ℕ}
    (hop : evalPrim op v 0 = some r) (hf : 1 ≤ fuel) : evalProg fuel (.prim op) v = some r :=
  evalProg_mono hf (by simpa [evalProg] using hop)

/-- Unary primitive combinator evaluation bound. -/
theorem evalProg_bvUn {op : BvPrim} {P : BvProg} {v a r : BvVal} {f fuel : ℕ}
    (hP : evalProg f P v = some a) (hop : evalPrim op a 0 = some r) (hf : f + 1 ≤ fuel) :
    evalProg fuel (bvUn op P) v = some r :=
  evalProg_comp' hP (evalProg_prim0 hop (le_refl 1)) hf (by
    have hf1 : 1 ≤ f := by cases f with | zero => simp [evalProg] at hP | succ _ => omega
    omega)

/-- Binary primitive combinator evaluation bound. -/
theorem evalProg_bvBin {op : BvPrim} {P Q : BvProg} {v a b r : BvVal} {f₁ f₂ fuel : ℕ}
    (hP : evalProg f₁ P v = some a) (hQ : evalProg f₂ Q v = some b)
    (hop : evalPrim op (.pair a b) 0 = some r) (hf1 : f₁ + 2 ≤ fuel) (hf2 : f₂ + 2 ≤ fuel) :
    evalProg fuel (bvBin op P Q) v = some r :=
  evalProg_comp' (evalProg_mkPair' hP hQ (f₁ := f₁) (f₂ := f₂) (fuel := max f₁ f₂ + 1)
    (by omega) (by omega)) (evalProg_prim0 hop (le_refl 1))
    (by rcases le_total f₁ f₂ with h | h
        · rw [Nat.max_eq_right h]; omega
        · rw [Nat.max_eq_left h]; omega) (by omega)

/-- Boolean equality combinator evaluation bound. -/
theorem evalProg_bvBoolEq {P Q : BvProg} {v : BvVal} {a b : Bool} {f₁ f₂ fuel : ℕ}
    (hP : evalProg f₁ P v = some (.bool a)) (hQ : evalProg f₂ Q v = some (.bool b))
    (hf1 : f₁ + 5 ≤ fuel) (hf2 : f₂ + 5 ≤ fuel) :
    evalProg fuel (bvBoolEq P Q) v = some (.bool (a == b)) := by
  have h1 : evalProg (max f₁ f₂ + 2) (bvBin .boolAnd P Q) v = some (.bool (a && b)) :=
    evalProg_bvBin hP hQ rfl (by omega) (by omega)
  have hna : evalProg (f₁ + 1) (bvUn .boolNot P) v = some (.bool (!a)) :=
    evalProg_bvUn hP rfl (le_refl _)
  have hnb : evalProg (f₂ + 1) (bvUn .boolNot Q) v = some (.bool (!b)) :=
    evalProg_bvUn hQ rfl (le_refl _)
  have h2 : evalProg (max f₁ f₂ + 3) (bvBin .boolAnd (bvUn .boolNot P) (bvUn .boolNot Q)) v =
      some (.bool (!a && !b)) := evalProg_bvBin hna hnb rfl (by omega) (by omega)
  have h3 : evalProg fuel (bvBoolEq P Q) v = some (.bool ((a && b) || (!a && !b))) :=
    evalProg_bvBin h1 h2 rfl
      (by rcases le_total f₁ f₂ with h | h <;> [rw [Nat.max_eq_right h]; rw [Nat.max_eq_left h]] <;> omega)
      (by rcases le_total f₁ f₂ with h | h <;> [rw [Nat.max_eq_right h]; rw [Nat.max_eq_left h]] <;> omega)
  have hbeq : ((a && b) || (!a && !b)) = (a == b) := by cases a <;> cases b <;> rfl
  rwa [hbeq] at h3

private theorem evalIter_bound (stepP : BvProg) (stepF N : ℕ) (f : ℕ → BvVal)
    (hstep : ∀ j < N, evalProg stepF stepP (f j) = some (f (j + 1))) :
    ∀ m start fuel, start + m ≤ N → m + stepF ≤ fuel →
      evalProg.evalIter fuel m stepP (f start) = some (f (start + m)) := by
  intro m
  induction m with
  | zero => intro start fuel _ _; simp [evalProg.evalIter]
  | succ m ihm =>
    intro start fuel hsm hfm
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [evalProg.evalIter, Option.bind_eq_some_iff]
      refine ⟨f (start + 1), evalProg_mono (by omega) (hstep start (by omega)), ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using ihm (start + 1) fuel (by omega) (by omega)

/-- Bounded iteration evaluation lemma `evalProg_iter'`. -/
theorem evalProg_iter' {countP stepP : BvProg} {fC stepF N fuel : ℕ} {f : ℕ → BvVal}
    (hC : evalProg fC countP (f 0) = some (.nat N))
    (hstep : ∀ j < N, evalProg stepF stepP (f j) = some (f (j + 1)))
    (hfC : fC + 1 ≤ fuel) (hfS : N + stepF + 1 ≤ fuel) :
    evalProg fuel (.iter countP stepP) (f 0) = some (f N) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    rw [evalProg, Option.bind_eq_some_iff]
    refine ⟨.nat N, evalProg_mono (by omega) hC, ?_⟩
    simpa only [Nat.zero_add] using evalIter_bound stepP stepF N f hstep N 0 fuel (by omega) (by omega)

/-- Monotonicity of `Nat.log2`. -/
theorem natLog2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_contra hgt
    have h1 := Nat.log2_self_le ha
    have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
    have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Archimedean upper bound on rationals by naturals. -/
theorem rat_exists_nat_ge (q : ℚ) : ∃ B : ℕ, q ≤ (B : ℚ) := by
  set B : ℕ := q.num.natAbs
  refine ⟨B, ?_⟩
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hnum_z : q.num ≤ (B : ℤ) := Int.le_natAbs
  have hnum : (q.num : ℚ) ≤ (B : ℚ) := by
    calc (q.num : ℚ) ≤ ((B : ℤ) : ℚ) := Int.cast_le.mpr hnum_z
      _ = (B : ℚ) := by norm_cast
  have hpos : (0 : ℚ) < (q.den : ℚ) := by linarith
  have hmul : (q.num : ℚ) ≤ (B : ℚ) * (q.den : ℚ) := by
    calc (q.num : ℚ) ≤ (B : ℚ) := hnum
      _ = (B : ℚ) * 1 := (mul_one _).symm
      _ ≤ (B : ℚ) * (q.den : ℚ) := mul_le_mul_of_nonneg_left hden (by positivity)
  have hdiv : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hdiv, div_le_iff₀ hpos]
  exact hmul

/-- Length of `charPrefix A t` equals `t`. -/
theorem charPrefix_len (A : Lang) (t : ℕ) : (charPrefix A t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [charPrefix_succ, ih]

/-- Entry `i < t` of `charPrefix A t` equals `A (natToWord i)`. -/
theorem charPrefix_get (A : Lang) (t i : ℕ) (hi : i < t) :
    (charPrefix A t).getD i false = A (natToWord i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [charPrefix_succ]
    by_cases hilt : i < t
    · have hget : (charPrefix A t ++ [A (natToWord t)]).getD i false = (charPrefix A t).getD i false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [charPrefix_len A t]; exact hilt)]
      rw [hget]; exact ih hilt
    · have hie : i = t := by omega
      subst hie
      simp [List.getD_eq_getElem?_getD, charPrefix_len]

/-- Exact count of words of length `< n` equals `2 ^ n - 1`, so `natToWord j` has length `n`
iff `2 ^ n - 1 ≤ j ∧ j < 2 ^ (n + 1) - 1`. -/
theorem natToWord_length_eq_iff (j n : ℕ) :
    (natToWord j).length = n ↔ 2 ^ n - 1 ≤ j ∧ j < 2 ^ (n + 1) - 1 := by
  constructor
  · intro hlen
    have hlo := two_pow_sub_one_le_wordToNat (natToWord j)
    have hhi := wordToNat_succ_lt_two_pow_succ (natToWord j)
    rw [wordToNat_natToWord, hlen] at hlo hhi; omega
  · rintro ⟨hlo, hhi⟩
    set m := (natToWord j).length
    have hm_lo := two_pow_sub_one_le_wordToNat (natToWord j)
    have hm_hi := wordToNat_succ_lt_two_pow_succ (natToWord j)
    rw [wordToNat_natToWord] at hm_lo hm_hi
    change 2 ^ m - 1 ≤ j at hm_lo
    change j + 1 < 2 ^ (m + 1) at hm_hi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : m + 1 ≤ n); omega
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : n + 1 ≤ m); omega

/-- Length monotonicity of `wordToNat`: `wordToNat u ≤ wordToNat v → u.length ≤ v.length`. -/
theorem length_le_of_wordToNat_le {u v : Word} (h : wordToNat u ≤ wordToNat v) :
    u.length ≤ v.length := by
  have h1 := two_pow_sub_one_le_wordToNat u
  have h2 := wordToNat_succ_lt_two_pow_succ v
  by_contra hgt
  have hpow := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : v.length + 1 ≤ u.length)
  omega

/-- Elementary dominance lemma: `2 ^ n` eventually exceeds `C * (n + 1) ^ d + n + B`. -/
theorem two_pow_dominates_poly (C d B : ℕ) :
    ∃ n : ℕ, C * (n + 1) ^ d + n + B ≤ 2 ^ n := by
  have hsq : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h4 : 4 ≤ m
      · have h1 := ih h4
        have h2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
        have h4' : 2 * m + 1 ≤ m ^ 2 := by nlinarith
        omega
      · have hm3 : m = 3 := by omega
        subst hm3; decide
  let M : ℕ := C + B + d + 10
  have hM2 : M ^ 2 ≤ 2 ^ M := hsq M (by omega)
  refine ⟨(d + 2) * M, ?_⟩
  have hlin1 : (d + 2) * M + 1 ≤ M ^ 2 := by
    have : d + 3 ≤ M := by omega
    have hM1 : 1 ≤ M := by omega
    nlinarith
  have hlin2 : C + (d + 2) * M + B ≤ M ^ 2 := by
    have : C + B + d + 2 ≤ M := by omega
    nlinarith
  have hpow1 : ((d + 2) * M + 1) ^ d ≤ 2 ^ (d * M) :=
    calc
      ((d + 2) * M + 1) ^ d ≤ (M ^ 2) ^ d := Nat.pow_le_pow_left hlin1 d
      _ ≤ (2 ^ M) ^ d := Nat.pow_le_pow_left hM2 d
      _ = 2 ^ (d * M) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpos1 : 1 ≤ ((d + 2) * M + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hd_le : (d + 1) * M ≤ (d + 2) * M := Nat.mul_le_mul_right M (by omega)
  have hstep1 : C * ((d + 2) * M + 1) ^ d + ((d + 2) * M + B) ≤
      (C + ((d + 2) * M + B)) * ((d + 2) * M + 1) ^ d := by
    set K := ((d + 2) * M + 1) ^ d
    calc C * K + ((d + 2) * M + B)
        ≤ C * K + ((d + 2) * M + B) * K := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hpos1) _
      _ = (C + ((d + 2) * M + B)) * K := (Nat.add_mul _ _ _).symm
  calc
    C * ((d + 2) * M + 1) ^ d + (d + 2) * M + B
      = C * ((d + 2) * M + 1) ^ d + ((d + 2) * M + B) := by omega
    _ ≤ (C + ((d + 2) * M + B)) * ((d + 2) * M + 1) ^ d := hstep1
    _ = (C + (d + 2) * M + B) * ((d + 2) * M + 1) ^ d := by ring
    _ ≤ 2 ^ M * 2 ^ (d * M) := Nat.mul_le_mul (le_trans hlin2 hM2) hpow1
    _ = 2 ^ ((d + 1) * M) := by rw [← Nat.pow_add]; congr 1; ring
    _ ≤ 2 ^ ((d + 2) * M) := Nat.pow_le_pow_right (by omega) hd_le

/-- Partial geometric sum `∑_{n < M} 2 ^ (-(n + 1)) ≤ 1`. -/
theorem geo_sum_half_le (M : ℕ) :
    ∑ n ∈ Finset.range M, ((1 : ℚ) / ((2 : ℚ) ^ (n + 1))) ≤ 1 := by
  have hge : ∀ r, ∑ m ∈ Finset.range r, ((1 : ℚ) / ((2 : ℚ) ^ (m + 1))) =
      1 - (1 : ℚ) / ((2 : ℚ) ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ s ihs =>
      rw [Finset.sum_range_succ, ihs, pow_succ]
      have hne : (2 : ℚ) ^ s ≠ 0 := by positivity
      field_simp [hne]; ring
  rw [hge M]
  have : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ M := by positivity
  linarith

/-- Equivalence between `List.range (b - a)` check and `Finset.Ico a b` universal quantifier. -/
theorem range_all_iff_Ico (a b : ℕ) (P : ℕ → Bool) :
    ((List.range (b - a)).all (fun d => P (a + d)) = true) ↔
      ∀ i ∈ Finset.Ico a b, P i = true := by
  simp only [List.all_eq_true, List.mem_range, Finset.mem_Ico]
  constructor
  · intro h i ⟨h1, h2⟩
    have := h (i - a) (by omega)
    rwa [show a + (i - a) = i by omega] at this
  · intro h d hd
    exact h (a + d) ⟨by omega, by omega⟩

/-! ## Section 3: Amplified `BPP` Evaluation, Disjoint Coin Layout, and the BvMRSS Two-Game Cover -/

/-- Amplified majority-vote trial count `12 * (3 * ny + 4) + 1` achieving error `< 2 ^ (-(3 * ny + 4))`. -/
def ampT (ny : ℕ) : ℕ := 12 * (3 * ny + 4) + 1

/-- Total amplified random coin count `ampT ny * m.eval ny` for input length `ny`. -/
def ampR (m : PolyBound) (ny : ℕ) : ℕ := ampT ny * m.eval ny

/-- Amplified majority-vote evaluation of `(p, m, T)` on word `y` using a packed coin integer `k`. -/
def ampEvalNat (p : PNP.BinaryMachine.Program) (m T : PolyBound) (y : Word) (coinNat : ℕ) : Bool :=
  let ny := y.length
  let t := ampT ny
  let mx := m.eval ny
  let Tx := T.eval ny
  decide (t / 2 < (List.range t).countP (fun j =>
    (PNP.BinaryMachine.evaluate p (bitsOfNat mx (coinNat / (2 ^ mx) ^ j) ++ y) Tx).getD false))

/-- Pack a tuple of `t` independent `mx`-bit coin strings into a natural number `< 2 ^ (t * mx)`. -/
def trialsToNat : {t : ℕ} → (mx : ℕ) → (Fin t → (Fin mx → Bool)) → ℕ
  | 0, _, _ => 0
  | _ + 1, mx, R => finBitsToNat (R 0) + 2 ^ mx * trialsToNat mx (fun j => R j.succ)

private theorem trialsToNat_lt : ∀ {t : ℕ} (mx : ℕ) (R : Fin t → (Fin mx → Bool)),
    trialsToNat mx R < 2 ^ (t * mx)
  | 0, _, _ => by simp [trialsToNat]
  | t + 1, mx, R => by
    have h0 := finBitsToNat_lt (R 0)
    have ih := trialsToNat_lt mx (fun j => R j.succ)
    have hmul : 2 ^ ((t + 1) * mx) = 2 ^ mx * 2 ^ (t * mx) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    simp only [trialsToNat, hmul]
    have hpos : 1 ≤ 2 ^ mx := Nat.one_le_two_pow
    nlinarith

private theorem natToFinBits_trialsToNat :
    ∀ {t : ℕ} (mx : ℕ) (R : Fin t → (Fin mx → Bool)) (j : Fin t),
      natToFinBits mx (trialsToNat mx R / (2 ^ mx) ^ j.val) = R j
  | 0, _, _, j => Fin.elim0 j
  | t + 1, mx, R, j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, trialsToNat]
      funext i
      have hdiv : (finBitsToNat (R 0) + 2 ^ mx * trialsToNat mx (fun l => R l.succ)) / 2 ^ i.val =
          finBitsToNat (R 0) / 2 ^ i.val + 2 ^ (mx - i.val) * trialsToNat mx (fun l => R l.succ) := by
        have hsp : 2 ^ mx = 2 ^ i.val * 2 ^ (mx - i.val) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt i.isLt)]
        rw [hsp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
      have hmod2 : (finBitsToNat (R 0) / 2 ^ i.val +
          2 ^ (mx - i.val) * trialsToNat mx (fun l => R l.succ)) % 2 =
          (finBitsToNat (R 0) / 2 ^ i.val) % 2 := by
        have h2 : 2 ∣ 2 ^ (mx - i.val) := by
          rw [show mx - i.val = (mx - i.val - 1) + 1 by omega, Nat.pow_succ]; exact dvd_mul_left 2 _
        rcases h2 with ⟨q, hq⟩
        rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      have hrec := congrFun (natToFinBits_finBitsToNat (R 0)) i
      simpa only [natToFinBits, hdiv, hmod2] using hrec
    · have hdiv : trialsToNat mx R / 2 ^ mx = trialsToNat mx (fun l => R l.succ) := by
        simp only [trialsToNat]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos mx), Nat.div_eq_of_lt (finBitsToNat_lt (R 0)),
          Nat.zero_add]
      simp only [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact natToFinBits_trialsToNat mx (fun l => R l.succ) j'

private theorem trialsToNat_natToFinBits :
    ∀ {t : ℕ} (mx k : ℕ), k < 2 ^ (t * mx) →
      trialsToNat mx (fun j : Fin t => natToFinBits mx (k / (2 ^ mx) ^ j.val)) = k
  | 0, _, k, hk => by simp at hk; simp [trialsToNat, hk]
  | t + 1, mx, k, hk => by
    have hmul : 2 ^ ((t + 1) * mx) = 2 ^ mx * 2 ^ (t * mx) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    have hq_lt : k / 2 ^ mx < 2 ^ (t * mx) := by
      rw [hmul] at hk
      exact Nat.div_lt_of_lt_mul hk
    have hrem : finBitsToNat (natToFinBits mx k) = k % 2 ^ mx := by
      have hsame : natToFinBits mx k = natToFinBits mx (k % 2 ^ mx) := by
        funext i
        have hsp : 2 ^ mx = 2 ^ i.val * 2 ^ (mx - i.val) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt i.isLt)]
        have hdiv : k = k % 2 ^ mx + 2 ^ i.val * (2 ^ (mx - i.val) * (k / 2 ^ mx)) := by
          rw [← Nat.mul_assoc, ← hsp]; exact (Nat.mod_add_div k (2 ^ mx)).symm
        have hd : k / 2 ^ i.val = (k % 2 ^ mx) / 2 ^ i.val + 2 ^ (mx - i.val) * (k / 2 ^ mx) := by
          conv_lhs => rw [hdiv]
          exact Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)
        have h2 : 2 ∣ 2 ^ (mx - i.val) := by
          rw [show mx - i.val = (mx - i.val - 1) + 1 by omega, Nat.pow_succ]; exact dvd_mul_left 2 _
        rcases h2 with ⟨q, hq⟩
        simp only [natToFinBits, hd, hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      rw [hsame, finBitsToNat_natToFinBits (Nat.mod_lt k (Nat.two_pow_pos mx))]
    have htail : (fun j : Fin t => natToFinBits mx (k / (2 ^ mx) ^ j.succ.val)) =
        (fun j : Fin t => natToFinBits mx ((k / 2 ^ mx) / (2 ^ mx) ^ j.val)) := by
      funext j
      simp only [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    simp only [trialsToNat, Fin.val_zero, pow_zero, Nat.div_one, hrem, htail,
      trialsToNat_natToFinBits mx (k / 2 ^ mx) hq_lt]
    exact Nat.mod_add_div k (2 ^ mx)

/-- Exact bijection between `Fin (2 ^ (t * mx))` and `t`-trial coin matrices `Fin t → Fin mx → Bool`. -/
def finTwoPowEquivTrials (t mx : ℕ) : Fin (2 ^ (t * mx)) ≃ (Fin t → (Fin mx → Bool)) where
  toFun k j := natToFinBits mx (k.val / (2 ^ mx) ^ j.val)
  invFun R := ⟨trialsToNat mx R, trialsToNat_lt mx R⟩
  left_inv k := Fin.ext (trialsToNat_natToFinBits mx k.val k.isLt)
  right_inv R := funext (natToFinBits_trialsToNat mx R)

private theorem countP_range_eq_card_fin (t : ℕ) (P : ℕ → Bool) :
    (List.range t).countP P = (Finset.univ.filter (fun j : Fin t => P j.val = true)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
    have hbij : (Finset.univ.filter (fun j : Fin (t + 1) => P j.val = true)).card =
        (Finset.univ.filter (fun j : Fin t => P j.val = true)).card + (if P t = true then 1 else 0) := by
      have hsplit : Finset.univ.filter (fun j : Fin (t + 1) => P j.val = true) =
          (Finset.univ.filter (fun j : Fin t => P j.val = true)).map Fin.castSuccEmb ∪
          (if P t = true then {Fin.last t} else ∅) := by
        ext j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
            Fin.castSuccEmb_apply, Fin.val_last]
          have hno : ∀ a : Fin t, a.castSucc ≠ Fin.last t := fun a => Fin.castSucc_ne_last a
          simp only [hno, and_false, exists_false, false_or]
          by_cases hPt : P t = true <;> simp [hPt]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
            Fin.castSuccEmb_apply, Fin.val_castSucc]
          have hne : j'.castSucc ≠ Fin.last t := Fin.castSucc_ne_last j'
          by_cases hPt : P t = true <;> simp [hPt, hne, Fin.castSucc_inj]
      have hdisj : Disjoint
          ((Finset.univ.filter (fun j : Fin t => P j.val = true)).map Fin.castSuccEmb)
          (if P t = true then {Fin.last t} else ∅) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
        by_cases hPt : P t = true
        · simp only [hPt, ↓reduceIte, Finset.mem_singleton] at hx2
          exact Fin.castSucc_ne_last a hx2
        · simp [hPt] at hx2
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      by_cases hPt : P t = true <;> simp [hPt]
    exact hbij.symm

/-- Amplified packed-integer error bound `< 2 ^ (-(3 * y.length + 4))`. -/
theorem ampEvalNat_error_lt {L : Lang} {p : PNP.BinaryMachine.Program} {m T : PolyBound}
    (hp : ∀ x : Word,
      (∀ r : Fin (m.eval x.length) → Bool,
        ∃ b : Bool, PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) = some b) ∧
      bitProb (m.eval x.length) (fun r =>
        decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) ≠ some (L x))) <
        (1 : ℚ) / 3)
    (y : Word) :
    (((Finset.range (2 ^ ampR m y.length)).filter
      (fun k => decide (ampEvalNat p m T y k ≠ L y))).card : ℚ) /
      ((2 : ℚ) ^ (ampR m y.length)) <
      (1 : ℚ) / ((2 : ℚ) ^ (3 * y.length + 4)) := by
  have hamp := bvmrss00_bpp_error_amplification hp y (3 * y.length + 4)
  dsimp only at hamp
  have ht_eq : 12 * (3 * y.length + 4) + 1 = ampT y.length := by unfold ampT; omega
  have hcard : ((Finset.range (2 ^ ampR m y.length)).filter
      (fun k => decide (ampEvalNat p m T y k ≠ L y))).card =
      (Finset.univ.filter (fun R : Fin (ampT y.length) → (Fin (m.eval y.length) → Bool) =>
        majBool (fun j =>
          (PNP.BinaryMachine.evaluate p (List.ofFn (R j) ++ y) (T.eval y.length)).getD false) ≠
          L y)).card := by
    refine Finset.card_bij
      (fun k hk => finTwoPowEquivTrials (ampT y.length) (m.eval y.length)
        ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
        decide_eq_true_eq] at hk ⊢
      have heq : ampEvalNat p m T y k =
          majBool (fun j : Fin (ampT y.length) =>
            (PNP.BinaryMachine.evaluate p
              (List.ofFn (finTwoPowEquivTrials (ampT y.length) (m.eval y.length) ⟨k, hk.1⟩ j) ++ y)
              (T.eval y.length)).getD false) := by
        unfold ampEvalNat majBool; dsimp only
        simp only [finTwoPowEquivTrials, Equiv.coe_fn_mk, ofFn_natToFinBits]
        rw [countP_range_eq_card_fin]
      rw [← heq]; exact hk.2
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (finTwoPowEquivTrials (ampT y.length) (m.eval y.length)).injective heq
      exact congrArg Fin.val h1
    · intro R hR
      let kFin := (finTwoPowEquivTrials (ampT y.length) (m.eval y.length)).symm R
      refine ⟨kFin.val, ?_, by simp [kFin]⟩
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
        decide_eq_true_eq] at hR ⊢
      refine ⟨kFin.isLt, ?_⟩
      have hback : finTwoPowEquivTrials (ampT y.length) (m.eval y.length) kFin = R :=
        (finTwoPowEquivTrials (ampT y.length) (m.eval y.length)).apply_symm_apply R
      have heq : ampEvalNat p m T y kFin.val =
          majBool (fun j : Fin (ampT y.length) =>
            (PNP.BinaryMachine.evaluate p (List.ofFn (R j) ++ y) (T.eval y.length)).getD false) := by
        unfold ampEvalNat majBool; dsimp only
        rw [countP_range_eq_card_fin]
        congr 1; congr 1; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj := congrFun hback j
        simp only [finTwoPowEquivTrials, Equiv.coe_fn_mk] at hj
        rw [← hj, ofFn_natToFinBits]
      rwa [heq]
  rw [hcard]
  convert hamp using 2 <;> rfl

private def ampLoopStep (p : PNP.BinaryMachine.Program) : BvProg :=
  let ctx := BvProg.prim .fst
  let yP := bvUn .fst ctx
  let p1 := bvUn .snd ctx
  let mxP := bvUn .fst p1
  let p2 := bvUn .snd p1
  let TxP := bvUn .fst p2
  let pow2mxP := bvUn .snd p2
  let curC := bvUn .fst (.prim .snd)
  let trues := bvUn .snd (.prim .snd)
  let rWord := bvBin .bitsOfNat mxP curC
  let evalB := .comp (.mkPair (.constVal (.nat (Encodable.encode p)))
    (.mkPair (bvBin .wordAppend rWord yP) TxP)) (.prim .evalBM)
  let nextC := bvBin .natDiv curC pow2mxP
  let nextT := .ite evalB (bvBin .natAdd trues (.constVal (.nat 1))) trues
  .mkPair ctx (.mkPair nextC nextT)

/-- Concrete `BvProg` computing `ampEvalNat p m T y coinNat` from `(.pair (.word y) (.nat coinNat))`. -/
def ampEvalProg (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  let yP := BvProg.prim .fst
  let cP := BvProg.prim .snd
  let nyP := bvUn .wordLen yP
  let tP := bvBin .natAdd (bvBin .natMul (.constVal (.nat 36)) nyP) (.constVal (.nat 49))
  let mxP := .comp nyP (polyBoundProg m)
  let TxP := .comp nyP (polyBoundProg T)
  let pow2mxP := bvUn .natPow2 mxP
  let initArg := .mkPair tP
    (.mkPair (.mkPair yP (.mkPair mxP (.mkPair TxP pow2mxP))) (.mkPair cP (.constVal (.nat 0))))
  let wrapStep := .mkPair (.prim .fst) (.comp (.prim .snd) (ampLoopStep p))
  let outTrues := .comp (.prim .snd) (bvUn .snd (.prim .snd))
  let halfT := bvBin .natDiv (.prim .fst) (.constVal (.nat 2))
  .comp initArg (.comp (.iter (.prim .fst) wrapStep) (bvBin .natLt halfT outTrues))

/-- Exact specification and fuel bound for `ampEvalProg p m T`. -/
theorem ampEvalProg_spec (p : PNP.BinaryMachine.Program) (m T : PolyBound) (y : Word) (coinNat : ℕ) :
    evalProg (ampT y.length + m.eval y.length + T.eval y.length + 2 * (m.k + T.k) + 40)
      (ampEvalProg p m T) (.pair (.word y) (.nat coinNat)) =
      some (.bool (ampEvalNat p m T y coinNat)) := by
  set ny := y.length; set t := ampT ny; set mx := m.eval ny; set Tx := T.eval ny
  set ctxV := BvVal.pair (.word y) (.pair (.nat mx) (.pair (.nat Tx) (.nat (2 ^ mx))))
  let fTrue : ℕ → ℕ := fun k => (List.range k).countP (fun j =>
    (PNP.BinaryMachine.evaluate p (bitsOfNat mx (coinNat / (2 ^ mx) ^ j) ++ y) Tx).getD false)
  have hfSucc : ∀ k, fTrue (k + 1) = fTrue k +
      (if (PNP.BinaryMachine.evaluate p (bitsOfNat mx (coinNat / (2 ^ mx) ^ k) ++ y) Tx).getD false
       then 1 else 0) := by
    intro k; simp only [fTrue, List.range_succ, List.countP_append, List.countP_singleton]
  have hstep : ∀ k < t,
      evalProg (mx + Tx + 20) (ampLoopStep p)
        (.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ k)) (.nat (fTrue k)))) =
        some (.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ (k + 1))) (.nat (fTrue (k + 1))))) := by
    intro k _
    set v := BvVal.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ k)) (.nat (fTrue k)))
    have hctx : evalProg 1 (.prim .fst) v = some ctxV := by simp [evalProg, evalPrim, v]
    have hsnd : evalProg 1 (.prim .snd) v =
        some (.pair (.nat (coinNat / (2 ^ mx) ^ k)) (.nat (fTrue k))) := by simp [evalProg, evalPrim, v]
    have hyV := evalProg_bvUn hctx (op := .fst) rfl (fuel := 2) (le_refl _)
    have hp1 := evalProg_bvUn hctx (op := .snd) rfl (fuel := 2) (le_refl _)
    have hmxV := evalProg_bvUn hp1 (op := .fst) rfl (fuel := 3) (le_refl _)
    have hp2 := evalProg_bvUn hp1 (op := .snd) rfl (fuel := 3) (le_refl _)
    have hTxV := evalProg_bvUn hp2 (op := .fst) rfl (fuel := 4) (le_refl _)
    have hpowV := evalProg_bvUn hp2 (op := .snd) rfl (fuel := 4) (le_refl _)
    have hcurV := evalProg_bvUn hsnd (op := .fst) rfl (fuel := 2) (le_refl _)
    have htrV := evalProg_bvUn hsnd (op := .snd) rfl (fuel := 2) (le_refl _)
    have hrWord : evalProg (mx + 6) (bvBin .bitsOfNat (bvUn .fst (bvUn .snd (.prim .fst)))
        (bvUn .fst (.prim .snd))) v =
        some (.word (bitsOfNat mx (coinNat / (2 ^ mx) ^ k))) :=
      evalProg_comp' (evalProg_mkPair' hmxV hcurV (fuel := 4) (by omega) (by omega))
        (by simp [evalProg, evalPrim] : evalProg (mx + 1) (.prim .bitsOfNat)
          (.pair (.nat mx) (.nat (coinNat / (2 ^ mx) ^ k))) =
          some (.word (bitsOfNat mx (coinNat / (2 ^ mx) ^ k)))) (by omega) (by omega)
    have hinp := evalProg_bvBin hrWord hyV (op := .wordAppend) rfl (fuel := mx + 8) (by omega) (by omega)
    set bVal := (PNP.BinaryMachine.evaluate p (bitsOfNat mx (coinNat / (2 ^ mx) ^ k) ++ y) Tx).getD false
    have hevalB : evalProg (mx + Tx + 12)
        (.comp (.mkPair (.constVal (.nat (Encodable.encode p)))
          (.mkPair (bvBin .wordAppend (bvBin .bitsOfNat (bvUn .fst (bvUn .snd (.prim .fst)))
            (bvUn .fst (.prim .snd))) (bvUn .fst (.prim .fst)))
            (bvUn .fst (bvUn .snd (bvUn .snd (.prim .fst)))))) (.prim .evalBM)) v =
        some (.bool bVal) :=
      evalProg_comp' (evalProg_mkPair' (evalProg_const' _ v (le_refl 1))
        (evalProg_mkPair' hinp hTxV (fuel := mx + 9) (by omega) (by omega))
        (fuel := mx + 10) (by omega) (by omega))
        (by simp [evalProg, evalPrim, PNP.BinaryMachine.evalCode, bVal] :
          evalProg (Tx + 1) (.prim .evalBM)
            (.pair (.nat (Encodable.encode p))
              (.pair (.word (bitsOfNat mx (coinNat / (2 ^ mx) ^ k) ++ y)) (.nat Tx))) =
            some (.bool bVal)) (by omega) (by omega)
    have hnextC : evalProg 6 (bvBin .natDiv (bvUn .fst (.prim .snd))
        (bvUn .snd (bvUn .snd (bvUn .snd (.prim .fst))))) v =
        some (.nat (coinNat / (2 ^ mx) ^ (k + 1))) := by
      have h := evalProg_bvBin hcurV hpowV (op := .natDiv) rfl (fuel := 6) (by omega) (by omega)
      rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h
    have hnextT : evalProg (mx + Tx + 15)
        (.ite (.comp (.mkPair (.constVal (.nat (Encodable.encode p)))
          (.mkPair (bvBin .wordAppend (bvBin .bitsOfNat (bvUn .fst (bvUn .snd (.prim .fst)))
            (bvUn .fst (.prim .snd))) (bvUn .fst (.prim .fst)))
            (bvUn .fst (bvUn .snd (bvUn .snd (.prim .fst)))))) (.prim .evalBM))
          (bvBin .natAdd (bvUn .snd (.prim .snd)) (.constVal (.nat 1))) (bvUn .snd (.prim .snd))) v =
        some (.nat (fTrue (k + 1))) := by
      rw [hfSucc k]
      change evalProg _ _ v = some (.nat (fTrue k + if bVal = true then 1 else 0))
      apply evalProg_ite' hevalB (fB := 5) _ (by omega) (by omega)
      cases bVal
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact evalProg_mono (by omega) htrV
      · simp only [↓reduceIte]
        exact evalProg_bvBin htrV (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl
          (by omega) (by omega)
    exact evalProg_mkPair' hctx (evalProg_mkPair' hnextC hnextT (fuel := mx + Tx + 17)
      (by omega) (by omega)) (by omega) (by omega)
  set v0 := BvVal.pair (.word y) (.nat coinNat)
  have hy0 : evalProg 1 (.prim .fst) v0 = some (.word y) := by simp [evalProg, evalPrim, v0]
  have hc0 : evalProg 1 (.prim .snd) v0 = some (.nat coinNat) := by simp [evalProg, evalPrim, v0]
  have hny0 := evalProg_bvUn hy0 (op := .wordLen) rfl (fuel := 2) (le_refl _)
  have ht0 : evalProg 6 (bvBin .natAdd (bvBin .natMul (.constVal (.nat 36)) (bvUn .wordLen (.prim .fst)))
      (.constVal (.nat 49))) v0 = some (.nat t) := by
    have h := evalProg_bvBin (evalProg_bvBin (evalProg_const' (.nat 36) v0 (le_refl 1)) hny0
      (op := .natMul) rfl (fuel := 4) (by omega) (by omega)) (evalProg_const' (.nat 49) v0 (le_refl 1))
      (op := .natAdd) rfl (fuel := 6) (by omega) (by omega)
    rwa [show 36 * ny + 49 = t by dsimp [t, ampT]; omega] at h
  have hmx0 := evalProg_comp' hny0 (polyBoundProg_spec m ny) (fuel := 2 * m.k + 7) (by omega) (by omega)
  have hTx0 := evalProg_comp' hny0 (polyBoundProg_spec T ny) (fuel := 2 * T.k + 7) (by omega) (by omega)
  have hpow0 := evalProg_bvUn hmx0 (op := .natPow2) rfl (fuel := 2 * m.k + 8) (le_refl _)
  have hinit := evalProg_mkPair' ht0
    (evalProg_mkPair' (evalProg_mkPair' hy0 (evalProg_mkPair' hmx0 (evalProg_mkPair' hTx0 hpow0
      (fuel := 2 * (m.k + T.k) + 10) (by omega) (by omega)) (fuel := 2 * (m.k + T.k) + 11)
      (by omega) (by omega)) (fuel := 2 * (m.k + T.k) + 12) (by omega) (by omega))
      (evalProg_mkPair' hc0 (evalProg_const' (.nat 0) v0 (le_refl 1)) (fuel := 3) (by omega) (by omega))
      (fuel := 2 * (m.k + T.k) + 13) (by omega) (by omega))
    (fuel := 2 * (m.k + T.k) + 15) (by omega) (by omega)
  have hwrap : ∀ k < t, evalProg (mx + Tx + 24)
      (.mkPair (.prim .fst) (.comp (.prim .snd) (ampLoopStep p)))
      (.pair (.nat t) (.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ k)) (.nat (fTrue k))))) =
      some (.pair (.nat t) (.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ (k + 1))) (.nat (fTrue (k + 1)))))) := by
    intro k hk
    exact evalProg_mkPair'
      (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat t))
      (evalProg_comp'
        (by simp [evalProg, evalPrim] : evalProg 1 (.prim .snd) _ =
          some (.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ k)) (.nat (fTrue k)))))
        (hstep k hk) (fuel := mx + Tx + 22) (by omega) (by omega)) (by omega) (by omega)
  have hit := evalProg_iter' (f := fun k => .pair (.nat t)
      (.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ k)) (.nat (fTrue k)))))
    (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat t)) hwrap
    (fuel := t + mx + Tx + 26) (by omega) (by omega)
  have hzero : coinNat / (2 ^ mx) ^ 0 = coinNat ∧ fTrue 0 = 0 := ⟨by simp, rfl⟩
  simp only [hzero.1, hzero.2] at hit
  have hout : evalProg 7 (bvBin .natLt (bvBin .natDiv (.prim .fst) (.constVal (.nat 2)))
      (.comp (.prim .snd) (bvUn .snd (.prim .snd))))
      (.pair (.nat t) (.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ t)) (.nat (fTrue t))))) =
      some (.bool (decide (t / 2 < fTrue t))) := by
    set vEnd := BvVal.pair (.nat t) (.pair ctxV (.pair (.nat (coinNat / (2 ^ mx) ^ t)) (.nat (fTrue t))))
    have ha := evalProg_bvBin (by simp [evalProg, evalPrim, vEnd] : evalProg 1 (.prim .fst) vEnd = some (.nat t))
      (evalProg_const' (.nat 2) vEnd (le_refl 1)) (op := .natDiv) rfl (fuel := 3) (by omega) (by omega)
    have hb : evalProg 4 (.comp (.prim .snd) (bvUn .snd (.prim .snd))) vEnd = some (.nat (fTrue t)) := by
      simp [evalProg, evalPrim, bvUn, vEnd]
    exact evalProg_bvBin ha hb (op := .natLt) rfl (by omega) (by omega)
  exact evalProg_comp' hinit (evalProg_comp' hit hout (fuel := t + mx + Tx + 30) (by omega) (by omega))
    (by omega) (by omega)

/-- Linear coin-word length `coinWordLen m ny := (m.k + 2) * ny + (m.c + m.k + 12)` ensuring
strictly disjoint length slices and enough `true`-prefixed words for all `2 ^ ny` words `y`. -/
def coinWordLen (m : PolyBound) (ny : ℕ) : ℕ := (m.k + 2) * ny + (m.c + m.k + 12)

/-- Base length-lex index of the contiguous `ampR m y.length`-bit coin block for word `y`. -/
def coinBase (m : PolyBound) (y : Word) : ℕ :=
  let L := coinWordLen m y.length
  (2 ^ L - 1) + 2 ^ (L - 1) + (wordToNat y - (2 ^ y.length - 1)) * ampR m y.length

/-- Capacity bound: all `2 ^ ny` words of length `ny` fit inside the `true`-prefixed half of
length `coinWordLen m ny`. -/
theorem ampR_fits_coinWordLen (m : PolyBound) (ny : ℕ) :
    2 ^ ny * ampR m ny ≤ 2 ^ (coinWordLen m ny - 1) := by
  have h1 : ny + 1 ≤ 2 ^ (ny + 1) := nat_le_two_pow (ny + 1)
  have h2 : 36 * ny + 49 ≤ 85 * (ny + 1) := by omega
  have h3 : 85 * m.c ≤ 2 ^ (m.c + 8) := by
    have hc : m.c ≤ 2 ^ m.c := nat_le_two_pow m.c
    have hpow : 2 ^ (m.c + 8) = 256 * 2 ^ m.c := by rw [Nat.pow_add]; norm_num; ring
    omega
  have hamp : ampR m ny ≤ 2 ^ (m.c + 8) * 2 ^ ((m.k + 1) * (ny + 1)) := by
    have hamp_eq : ampR m ny = (36 * ny + 49) * (m.c * (ny + 1) ^ m.k) := by
      unfold ampR ampT PolyBound.eval; ring
    calc ampR m ny = (36 * ny + 49) * (m.c * (ny + 1) ^ m.k) := hamp_eq
      _ ≤ (85 * (ny + 1)) * (m.c * (ny + 1) ^ m.k) := Nat.mul_le_mul_right _ h2
      _ = (85 * m.c) * (ny + 1) ^ (m.k + 1) := by rw [Nat.pow_succ]; ring
      _ ≤ 2 ^ (m.c + 8) * (2 ^ (ny + 1)) ^ (m.k + 1) :=
          Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 _)
      _ = 2 ^ (m.c + 8) * 2 ^ ((m.k + 1) * (ny + 1)) := by
          rw [← Nat.pow_mul, Nat.mul_comm (ny + 1) (m.k + 1)]
  calc 2 ^ ny * ampR m ny
      ≤ 2 ^ ny * (2 ^ (m.c + 8) * 2 ^ ((m.k + 1) * (ny + 1))) := Nat.mul_le_mul_left _ hamp
    _ = 2 ^ (ny + (m.c + 8) + (m.k + 1) * (ny + 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
    _ ≤ 2 ^ (coinWordLen m ny - 1) := Nat.pow_le_pow_right (by omega) (by
        unfold coinWordLen
        have h1' : (m.k + 1) * (ny + 1) = m.k * ny + m.k + ny + 1 := by ring
        have h2' : (m.k + 2) * ny = m.k * ny + 2 * ny := by ring
        omega)

/-- Every coin index `coinBase m y + j` (`j < ampR m y.length`) lies in the upper (`true`-prefixed)
half of length `coinWordLen m y.length`. -/
theorem coinBase_bounds (m : PolyBound) (y : Word) (j : ℕ) (hj : j < ampR m y.length) :
    2 ^ coinWordLen m y.length - 1 + 2 ^ (coinWordLen m y.length - 1) ≤ coinBase m y + j ∧
    coinBase m y + j < 2 ^ (coinWordLen m y.length + 1) - 1 := by
  set L := coinWordLen m y.length
  have hL1 : 1 ≤ L := by dsimp [L, coinWordLen]; omega
  have hlo := two_pow_sub_one_le_wordToNat y
  have hhi := wordToNat_succ_lt_two_pow_succ y
  have hoff_lt : wordToNat y - (2 ^ y.length - 1) < 2 ^ y.length := by
    have h2 : 2 ^ (y.length + 1) = 2 ^ y.length + 2 ^ y.length := by rw [Nat.pow_succ]; ring
    have hpos : 1 ≤ 2 ^ y.length := Nat.one_le_two_pow
    omega
  have hprod : (wordToNat y - (2 ^ y.length - 1)) * ampR m y.length + j < 2 ^ (L - 1) := by
    have h1 : (wordToNat y - (2 ^ y.length - 1)) * ampR m y.length + j <
        ((wordToNat y - (2 ^ y.length - 1)) + 1) * ampR m y.length := by rw [Nat.add_mul]; omega
    have h2 : ((wordToNat y - (2 ^ y.length - 1)) + 1) * ampR m y.length ≤ 2 ^ y.length * ampR m y.length :=
      Nat.mul_le_mul_right _ hoff_lt
    exact lt_of_lt_of_le h1 (le_trans h2 (ampR_fits_coinWordLen m y.length))
  have hpowL : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
    have hL_eq : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL_eq, Nat.pow_succ]
    ring
  have hpowL1 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; ring
  have hposL : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
  constructor
  · unfold coinBase; dsimp only; change 2 ^ L - 1 + 2 ^ (L - 1) ≤ (2 ^ L - 1) + 2 ^ (L - 1) + _ + j; omega
  · unfold coinBase; dsimp only; change (2 ^ L - 1) + 2 ^ (L - 1) + _ + j < 2 ^ (L + 1) - 1; omega

/-- Every `false`-prefixed word lies strictly below the upper (`true`-prefixed) half of its slice. -/
theorem wordToNat_cons_false_lt (u : Word) :
    wordToNat (false :: u) < 2 ^ (u.length + 1) - 1 + 2 ^ u.length := by
  induction u using List.reverseRecOn with
  | nil => simp [wordToNat]
  | append_singleton u b ih =>
    have hcons : false :: (u ++ [b]) = (false :: u) ++ [b] := rfl
    rw [hcons, wordToNat_append_singleton, List.length_append, List.length_singleton]
    have h1 : 2 ^ (u.length + 1 + 1) = 2 * 2 ^ (u.length + 1) := by rw [Nat.pow_succ]; ring
    have h2 : 2 ^ (u.length + 1) = 2 * 2 ^ u.length := by rw [Nat.pow_succ]; ring
    have hpos : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
    cases b <;> simp <;> omega

/-- Coin query words `natToWord (coinBase m y + j)` are strictly disjoint from all `false :: u`. -/
theorem coinWord_ne_cons_false (m : PolyBound) (y : Word) (j : ℕ) (hj : j < ampR m y.length) (u : Word) :
    natToWord (coinBase m y + j) ≠ false :: u := by
  intro heq
  have hb := coinBase_bounds m y j hj
  have hlen : (natToWord (coinBase m y + j)).length = coinWordLen m y.length := by
    refine (natToWord_length_eq_iff _ _).mpr ⟨?_, hb.2⟩
    have := Nat.one_le_two_pow (n := coinWordLen m y.length - 1); omega
  rw [heq, List.length_cons] at hlen
  have hval := congrArg wordToNat heq
  rw [wordToNat_natToWord] at hval
  have hlt := wordToNat_cons_false_lt u
  rw [← hval, hlen] at hlt
  have hsub : coinWordLen m y.length - 1 = u.length := by omega
  rw [hsub] at hb
  omega

/-- Injectivity of the coin-block index `(y, j) ↦ coinBase m y + j` across all `(y, j < ampR m |y|)`. -/
theorem coinBase_injective (m : PolyBound) {y₁ y₂ : Word} {j₁ j₂ : ℕ}
    (h1 : j₁ < ampR m y₁.length) (h2 : j₂ < ampR m y₂.length)
    (heq : coinBase m y₁ + j₁ = coinBase m y₂ + j₂) : y₁ = y₂ ∧ j₁ = j₂ := by
  have hb1 := coinBase_bounds m y₁ j₁ h1
  have hb2 := coinBase_bounds m y₂ j₂ h2
  have hl1 : (natToWord (coinBase m y₁ + j₁)).length = coinWordLen m y₁.length :=
    (natToWord_length_eq_iff _ _).mpr ⟨by have := Nat.one_le_two_pow (n := coinWordLen m y₁.length - 1); omega, hb1.2⟩
  have hl2 : (natToWord (coinBase m y₂ + j₂)).length = coinWordLen m y₂.length :=
    (natToWord_length_eq_iff _ _).mpr ⟨by have := Nat.one_le_two_pow (n := coinWordLen m y₂.length - 1); omega, hb2.2⟩
  rw [heq] at hl1
  have hL : coinWordLen m y₁.length = coinWordLen m y₂.length := hl1.symm.trans hl2
  have hylen : y₁.length = y₂.length := by
    unfold coinWordLen at hL
    have hk : 1 ≤ m.k + 2 := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m.k + 2) (by omega)
  unfold coinBase at heq; dsimp only at heq
  rw [hylen] at heq h1
  set R := ampR m y₂.length
  set o1 := wordToNat y₁ - (2 ^ y₂.length - 1)
  set o2 := wordToNat y₂ - (2 ^ y₂.length - 1)
  have hlin : o1 * R + j₁ = o2 * R + j₂ := by omega
  have hj : j₁ = j₂ := by
    have hm1 : (o1 * R + j₁) % R = j₁ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have hm2 : (o2 * R + j₂) % R = j₂ := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    rw [← hm1, hlin, hm2]
  have hRpos : 0 < R := by omega
  have ho : o1 = o2 := Nat.eq_of_mul_eq_mul_right hRpos (by omega)
  have hlo1 := two_pow_sub_one_le_wordToNat y₁
  have hlo2 := two_pow_sub_one_le_wordToNat y₂
  rw [hylen] at hlo1
  exact ⟨wordToNat_injective (by dsimp [o1, o2] at ho; omega), hj⟩

/-- Any word `y` whose coin block starts strictly before `wlen` satisfies
`coinWordLen m y.length ≤ Nat.log2 (wlen + 1)`. -/
theorem coinWordLen_le_of_coinBase_lt (m : PolyBound) {y : Word} {wlen : ℕ}
    (h : coinBase m y < wlen) : coinWordLen m y.length ≤ Nat.log2 (wlen + 1) := by
  have h1 : 2 ^ coinWordLen m y.length - 1 ≤ coinBase m y := by
    unfold coinBase; dsimp only
    have := Nat.one_le_two_pow (n := coinWordLen m y.length - 1)
    omega
  have h2 : 2 ^ coinWordLen m y.length ≤ wlen + 1 := by
    have := Nat.one_le_two_pow (n := coinWordLen m y.length); omega
  have hlt : wlen + 1 < 2 ^ (Nat.log2 (wlen + 1) + 1) := Nat.lt_log2_self
  by_contra hgt
  have hpow := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : Nat.log2 (wlen + 1) + 1 ≤ coinWordLen m y.length)
  omega

/-- Auxiliary LSB-first packing of the first `r` oracle coin bits of `y` from oracle `A`. -/
def oracleCoinsAux (A : Lang) (m : PolyBound) (y : Word) : ℕ → ℕ
  | 0 => 0
  | r + 1 => oracleCoinsAux A m y r + if A (natToWord (coinBase m y + r)) then 2 ^ r else 0

/-- Full packed coin integer extracted from oracle `A` for word `y`. -/
def oracleCoins (A : Lang) (m : PolyBound) (y : Word) : ℕ :=
  oracleCoinsAux A m y (ampR m y.length)

/-- Number of coin bits of word `y` already revealed in characteristic prefix `w`. -/
def prefixRev (m : PolyBound) (y : Word) (w : List Bool) : ℕ :=
  min (w.length - coinBase m y) (ampR m y.length)

/-- Auxiliary LSB-first packing of the first `r` coin bits of `y` from characteristic prefix `w`. -/
def prefixCoinsAux (m : PolyBound) (y : Word) (w : List Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => prefixCoinsAux m y w r + if w.getD (coinBase m y + r) false then 2 ^ r else 0

/-- Packed revealed coin prefix of `y` inside characteristic prefix `w`. -/
def prefixCoins (m : PolyBound) (y : Word) (w : List Bool) : ℕ :=
  prefixCoinsAux m y w (prefixRev m y w)

private theorem prefixCoinsAux_eq_append (m : PolyBound) (y : Word) (w : List Bool) (b : Bool) :
    ∀ r, coinBase m y + r ≤ w.length →
      prefixCoinsAux m y (w ++ [b]) r = prefixCoinsAux m y w r
  | 0, _ => rfl
  | r + 1, hr => by
    have hlt : coinBase m y + r < w.length := by omega
    have hget : (w ++ [b]).getD (coinBase m y + r) false = w.getD (coinBase m y + r) false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    simp only [prefixCoinsAux, prefixCoinsAux_eq_append m y w b r (by omega), hget]

private theorem prefixCoinsAux_charPrefix (A : Lang) (m : PolyBound) (y : Word) (t : ℕ) :
    ∀ r, coinBase m y + r ≤ t →
      prefixCoinsAux m y (charPrefix A t) r = oracleCoinsAux A m y r
  | 0, _ => rfl
  | r + 1, hr => by
    have hget := charPrefix_get A t (coinBase m y + r) (by omega)
    simp only [prefixCoinsAux, oracleCoinsAux, prefixCoinsAux_charPrefix A m y t r (by omega), hget]

/-- Count of remaining coin completions `u < 2 ^ unrev` causing `ampEvalNat` to err on `y`. -/
def condBadCount (p : PNP.BinaryMachine.Program) (m T : PolyBound) (y : Word) (w : List Bool) : ℕ :=
  let rev := prefixRev m y w
  let unrev := ampR m y.length - rev
  let pfx := prefixCoins m y w
  ((Finset.range (2 ^ unrev)).filter
    (fun u => decide (ampEvalNat p m T y (pfx + u * 2 ^ rev) ≠ kExpLang y))).card

/-- Exact conditional error probability on `y` given characteristic prefix `w`. -/
def condBadProb (p : PNP.BinaryMachine.Program) (m T : PolyBound) (y : Word) (w : List Bool) : ℚ :=
  (condBadCount p m T y w : ℚ) / ((2 : ℚ) ^ (ampR m y.length - prefixRev m y w))

private theorem condBadProb_nonneg (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (y : Word) (w : List Bool) : 0 ≤ condBadProb p m T y w := by
  unfold condBadProb; positivity

private theorem condBadProb_eq_nil_of_le (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (y : Word) (w : List Bool) (hw : w.length ≤ coinBase m y) :
    condBadProb p m T y w = condBadProb p m T y [] := by
  have hr : prefixRev m y w = 0 := by unfold prefixRev; simp [Nat.sub_eq_zero_of_le hw]
  have hr0 : prefixRev m y [] = 0 := by unfold prefixRev; simp
  have hp : prefixCoins m y w = 0 := by unfold prefixCoins; rw [hr]; rfl
  have hp0 : prefixCoins m y [] = 0 := by unfold prefixCoins; rw [hr0]; rfl
  unfold condBadProb condBadCount; simp only [hr, hr0, hp, hp0]

private theorem condBadProb_fair (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (y : Word) (w : List Bool) :
    condBadProb p m T y (w ++ [false]) + condBadProb p m T y (w ++ [true]) =
      2 * condBadProb p m T y w := by
  by_cases hlt : w.length < coinBase m y
  · have h1 := condBadProb_eq_nil_of_le p m T y (w ++ [false]) (by simp; omega)
    have h2 := condBadProb_eq_nil_of_le p m T y (w ++ [true]) (by simp; omega)
    have h3 := condBadProb_eq_nil_of_le p m T y w (by omega)
    rw [h1, h2, h3]; ring
  · by_cases hge : coinBase m y + ampR m y.length ≤ w.length
    · have hEq : ∀ b : Bool, condBadProb p m T y (w ++ [b]) = condBadProb p m T y w := fun b => by
        have hr1 : prefixRev m y w = ampR m y.length := by
          unfold prefixRev; exact min_eq_right (by omega)
        have hr2 : prefixRev m y (w ++ [b]) = ampR m y.length := by
          unfold prefixRev; simp only [List.length_append, List.length_singleton]
          exact min_eq_right (by omega)
        have hp : prefixCoins m y (w ++ [b]) = prefixCoins m y w := by
          unfold prefixCoins; rw [hr1, hr2]; exact prefixCoinsAux_eq_append m y w b _ hge
        unfold condBadProb condBadCount; simp only [hr1, hr2, hp]
      rw [hEq false, hEq true]; ring
    · set rev := w.length - coinBase m y
      set unrev' := ampR m y.length - (rev + 1)
      have hrev_lt : rev < ampR m y.length := by omega
      have hrevW : prefixRev m y w = rev := by unfold prefixRev; exact min_eq_left (by omega)
      have hrevB : ∀ b : Bool, prefixRev m y (w ++ [b]) = rev + 1 := fun b => by
        unfold prefixRev; simp only [List.length_append, List.length_singleton]
        rw [show w.length + 1 - coinBase m y = rev + 1 by omega]
        exact min_eq_left (by omega)
      have hpB : ∀ b : Bool, prefixCoins m y (w ++ [b]) =
          prefixCoins m y w + (if b then 2 ^ rev else 0) := fun b => by
        unfold prefixCoins; rw [hrevW, hrevB b, prefixCoinsAux]
        have hprev := prefixCoinsAux_eq_append m y w b rev (by omega)
        have hlast : (w ++ [b]).getD (coinBase m y + rev) false = b := by
          rw [show coinBase m y + rev = w.length by omega]; simp [List.getD_eq_getElem?_getD]
        rw [hprev, hlast]
      set pfx := prefixCoins m y w
      let pred : ℕ → Bool := fun k => decide (ampEvalNat p m T y k ≠ kExpLang y)
      have hunrev : ampR m y.length - rev = unrev' + 1 := by omega
      have hsplit : condBadCount p m T y (w ++ [false]) + condBadCount p m T y (w ++ [true]) =
          condBadCount p m T y w := by
        unfold condBadCount
        simp only [hrevB, hrevW, hpB, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hunrev]
        set S0 := (Finset.range (2 ^ unrev')).filter (fun v => pred (pfx + v * 2 ^ (rev + 1)))
        set S1 := (Finset.range (2 ^ unrev')).filter (fun v => pred (pfx + 2 ^ rev + v * 2 ^ (rev + 1)))
        set S := (Finset.range (2 ^ (unrev' + 1))).filter (fun u => pred (pfx + u * 2 ^ rev))
        have hdisj : Disjoint (S0.image (fun v => 2 * v)) (S1.image (fun v => 2 * v + 1)) := by
          rw [Finset.disjoint_left]; intro x hx0 hx1
          rcases Finset.mem_image.mp hx0 with ⟨v0, _, rfl⟩
          rcases Finset.mem_image.mp hx1 with ⟨v1, _, h⟩; omega
        have hunion : S0.image (fun v => 2 * v) ∪ S1.image (fun v => 2 * v + 1) = S := by
          ext u; simp only [Finset.mem_union, Finset.mem_image, S0, S1, S, Finset.mem_filter,
            Finset.mem_range]
          constructor
          · rintro (⟨v, ⟨hv, hp⟩, rfl⟩ | ⟨v, ⟨hv, hp⟩, rfl⟩)
            · refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
              rwa [show pfx + 2 * v * 2 ^ rev = pfx + v * 2 ^ (rev + 1) by rw [Nat.pow_succ]; ring]
            · refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
              rwa [show pfx + (2 * v + 1) * 2 ^ rev = pfx + 2 ^ rev + v * 2 ^ (rev + 1) by
                rw [Nat.pow_succ]; ring]
          · rintro ⟨hu, hp⟩
            rcases Nat.even_or_odd u with ⟨v, rfl⟩ | ⟨v, rfl⟩
            · left; refine ⟨v, ⟨by rw [Nat.pow_succ] at hu; omega, ?_⟩, by omega⟩
              rwa [show pfx + v * 2 ^ (rev + 1) = pfx + (v + v) * 2 ^ rev by rw [Nat.pow_succ]; ring]
            · right; refine ⟨v, ⟨by rw [Nat.pow_succ] at hu; omega, ?_⟩, rfl⟩
              rwa [show pfx + 2 ^ rev + v * 2 ^ (rev + 1) = pfx + (2 * v + 1) * 2 ^ rev by
                rw [Nat.pow_succ]; ring]
        have hi0 : (S0.image (fun v => 2 * v)).card = S0.card :=
          Finset.card_image_of_injective _ (fun a b h => by omega)
        have hi1 : (S1.image (fun v => 2 * v + 1)).card = S1.card :=
          Finset.card_image_of_injective _ (fun a b h => by omega)
        change S0.card + S1.card = S.card
        rw [← hi0, ← hi1, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hsplitQ : (condBadCount p m T y (w ++ [false]) : ℚ) +
          (condBadCount p m T y (w ++ [true]) : ℚ) = (condBadCount p m T y w : ℚ) := by
        exact_mod_cast hsplit
      unfold condBadProb
      rw [hrevB false, hrevB true, hrevW, hunrev, pow_succ]
      change (condBadCount p m T y (w ++ [false]) : ℚ) / (2 : ℚ) ^ unrev' +
          (condBadCount p m T y (w ++ [true]) : ℚ) / (2 : ℚ) ^ unrev' =
        2 * ((condBadCount p m T y w : ℚ) / ((2 : ℚ) ^ unrev' * 2))
      have hne : (2 : ℚ) ^ unrev' ≠ 0 := by positivity
      rw [← add_div, hsplitQ]; field_simp [hne]

/-- The bad-randomness oracle class `X₁` for `(p, m, T)` on `kExpLang`. -/
def BadRandSet (p : PNP.BinaryMachine.Program) (m T : PolyBound) : Set Lang :=
  {A | ∀ n₀ : ℕ, ∃ y : Word, n₀ ≤ y.length ∧ ampEvalNat p m T y (oracleCoins A m y) ≠ kExpLang y}

/-- Finite-sum `p₂`-computable Lutz martingale value defeating `BadRandSet p m T`. -/
def badRandMartVal (p : PNP.BinaryMachine.Program) (m T : PolyBound) (w : List Bool) : ℚ :=
  1 + ∑ idx ∈ Finset.range (2 ^ Nat.log2 (w.length + 1) - 1),
    (2 : ℚ) ^ ((natToWord idx).length + 1) *
      (condBadProb p m T (natToWord idx) w - condBadProb p m T (natToWord idx) [])

private theorem badRandMartVal_eq_sum_any (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (N : ℕ) (w : List Bool) (hN : 2 ^ Nat.log2 (w.length + 1) - 1 ≤ N) :
    badRandMartVal p m T w =
      1 + ∑ idx ∈ Finset.range N, (2 : ℚ) ^ ((natToWord idx).length + 1) *
        (condBadProb p m T (natToWord idx) w - condBadProb p m T (natToWord idx) []) := by
  unfold badRandMartVal; congr 1
  refine Finset.sum_subset (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hN))
    fun idx _ hnot => ?_
  simp only [Finset.mem_range] at hnot
  have hlen_ge : Nat.log2 (w.length + 1) ≤ (natToWord idx).length := by
    by_contra hlt
    have hhi := wordToNat_succ_lt_two_pow_succ (natToWord idx)
    rw [wordToNat_natToWord] at hhi
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega)
      (by omega : (natToWord idx).length + 1 ≤ Nat.log2 (w.length + 1))
    omega
  have hle : w.length ≤ coinBase m (natToWord idx) := by
    by_contra hgt
    have hcw := coinWordLen_le_of_coinBase_lt m (not_le.mp hgt)
    unfold coinWordLen at hcw
    have : (m.k + 2) * (natToWord idx).length ≥ (natToWord idx).length := by nlinarith
    omega
  rw [condBadProb_eq_nil_of_le p m T (natToWord idx) w hle]; ring

private theorem badRand_init_sum_le_half {p : PNP.BinaryMachine.Program} {m T : PolyBound}
    (hp : ∀ x : Word,
      (∀ r : Fin (m.eval x.length) → Bool,
        ∃ b : Bool, PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) = some b) ∧
      bitProb (m.eval x.length) (fun r =>
        decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) ≠ some (kExpLang x))) <
        (1 : ℚ) / 3)
    (L : ℕ) :
    ∑ idx ∈ Finset.range (2 ^ L - 1),
      (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) [] ≤ 1 / 2 := by
  have hslice : ∀ n : ℕ,
      ∑ idx ∈ Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1),
        (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) [] ≤
      (1 / 2 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ (n + 1))) := by
    intro n
    have hterm : ∀ idx ∈ Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1),
        (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) [] ≤
        (2 : ℚ) ^ (n + 1) * ((1 : ℚ) / ((2 : ℚ) ^ (3 * n + 4))) := by
      intro idx hidx
      have hlen : (natToWord idx).length = n := (natToWord_length_eq_iff idx n).mpr (Finset.mem_Ico.mp hidx)
      rw [hlen]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have herr := ampEvalNat_error_lt hp (natToWord idx)
      rw [hlen] at herr
      have hnil : condBadProb p m T (natToWord idx) [] =
          (((Finset.range (2 ^ ampR m n)).filter
            (fun k => decide (ampEvalNat p m T (natToWord idx) k ≠ kExpLang (natToWord idx)))).card : ℚ) /
            ((2 : ℚ) ^ ampR m n) := by
        have hpr0 : prefixRev m (natToWord idx) [] = 0 := by
          unfold prefixRev; simp only [List.length_nil, Nat.zero_sub]; exact min_eq_left (Nat.zero_le _)
        have hpc0 : prefixCoins m (natToWord idx) [] = 0 := by unfold prefixCoins; rw [hpr0]; rfl
        unfold condBadProb condBadCount; dsimp only
        simp only [hpr0, hpc0, Nat.sub_zero, pow_zero, mul_one, zero_add, hlen]
      rw [hnil]; exact le_of_lt herr
    calc ∑ idx ∈ Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1),
          (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) []
        ≤ ∑ _idx ∈ Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1),
          (2 : ℚ) ^ (n + 1) * ((1 : ℚ) / ((2 : ℚ) ^ (3 * n + 4))) := Finset.sum_le_sum hterm
      _ = ((Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1)).card : ℚ) *
            ((2 : ℚ) ^ (n + 1) * ((1 : ℚ) / ((2 : ℚ) ^ (3 * n + 4)))) := by simp
      _ = (2 : ℚ) ^ n * ((2 : ℚ) ^ (n + 1) * ((1 : ℚ) / ((2 : ℚ) ^ (3 * n + 4)))) := by
          rw [Nat.card_Ico, show (2 ^ (n + 1) - 1) - (2 ^ n - 1) = 2 ^ n by
            have := Nat.one_le_two_pow (n := n); rw [Nat.pow_succ]; omega]
          push_cast; rfl
      _ ≤ (1 / 2 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ (n + 1))) := by
          have hpow : (2 : ℚ) ^ (3 * n + 4) =
              (2 : ℚ) ^ n * (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (n + 1) * 4 := by
            rw [← pow_add, ← pow_add, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
            congr 1; omega
          rw [hpow]
          have hne : (2 : ℚ) ^ n ≠ 0 ∧ (2 : ℚ) ^ (n + 1) ≠ 0 := ⟨by positivity, by positivity⟩
          have hle1 : (1 : ℚ) / ((2 : ℚ) ^ (n + 1) * 4) ≤ (1 / 2 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ (n + 1))) := by
            have : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := by positivity
            rw [show (1 / 2 : ℚ) * (1 / (2 : ℚ) ^ (n + 1)) = 1 / ((2 : ℚ) ^ (n + 1) * 2) by ring]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          calc (2 : ℚ) ^ n * ((2 : ℚ) ^ (n + 1) * (1 / ((2 : ℚ) ^ n * (2 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (n + 1) * 4)))
              = 1 / ((2 : ℚ) ^ (n + 1) * 4) := by field_simp [hne.1, hne.2]
            _ ≤ (1 / 2 : ℚ) * (1 / (2 : ℚ) ^ (n + 1)) := hle1
  have hpart : ∀ k : ℕ,
      ∑ idx ∈ Finset.range (2 ^ k - 1),
        (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) [] =
      ∑ n ∈ Finset.range k, ∑ idx ∈ Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1),
        (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) [] := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hle : 2 ^ k - 1 ≤ 2 ^ (k + 1) - 1 := by
        have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
      rw [← Finset.sum_range_add_sum_Ico _ hle]
  rw [hpart L]
  calc ∑ n ∈ Finset.range L, ∑ idx ∈ Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1),
        (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) []
      ≤ ∑ n ∈ Finset.range L, ((1 / 2 : ℚ) * ((1 : ℚ) / ((2 : ℚ) ^ (n + 1)))) :=
        Finset.sum_le_sum fun n _ => hslice n
    _ = (1 / 2 : ℚ) * ∑ n ∈ Finset.range L, ((1 : ℚ) / ((2 : ℚ) ^ (n + 1))) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℚ) * 1 := mul_le_mul_of_nonneg_left (geo_sum_half_le L) (by norm_num)
    _ = 1 / 2 := mul_one _

/-- Classical Lutz martingale `badRandMart` defeating `BadRandSet p m T`. -/
def badRandMart {p : PNP.BinaryMachine.Program} {m T : PolyBound}
    (hp : ∀ x : Word,
      (∀ r : Fin (m.eval x.length) → Bool,
        ∃ b : Bool, PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) = some b) ∧
      bitProb (m.eval x.length) (fun r =>
        decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) ≠ some (kExpLang x))) <
        (1 : ℚ) / 3) : LutzMartingale where
  val := badRandMartVal p m T
  nonneg w := by
    unfold badRandMartVal
    set L := Nat.log2 (w.length + 1)
    have hsplit : ∑ idx ∈ Finset.range (2 ^ L - 1),
        (2 : ℚ) ^ ((natToWord idx).length + 1) *
          (condBadProb p m T (natToWord idx) w - condBadProb p m T (natToWord idx) []) =
        (∑ idx ∈ Finset.range (2 ^ L - 1),
          (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) w) -
        (∑ idx ∈ Finset.range (2 ^ L - 1),
          (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) []) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have hpos : (0 : ℚ) ≤ ∑ idx ∈ Finset.range (2 ^ L - 1),
        (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) w :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (condBadProb_nonneg p m T _ w)
    linarith [badRand_init_sum_le_half hp L]
  fair w := by
    set N := 2 ^ Nat.log2 ((w.length + 1) + 1) - 1
    have hle1 : 2 ^ Nat.log2 (w.length + 1) - 1 ≤ N := by
      dsimp only [N]
      have h1 := Nat.pow_le_pow_right (n := 2) (by omega) (natLog2_mono (by omega : w.length + 1 ≤ w.length + 1 + 1))
      omega
    rw [badRandMartVal_eq_sum_any p m T N (w ++ [false]) (by simp [N]),
      badRandMartVal_eq_sum_any p m T N (w ++ [true]) (by simp [N]),
      badRandMartVal_eq_sum_any p m T N w hle1]
    have hsum :
        (∑ idx ∈ Finset.range N, (2 : ℚ) ^ ((natToWord idx).length + 1) *
          (condBadProb p m T (natToWord idx) (w ++ [false]) - condBadProb p m T (natToWord idx) [])) +
        (∑ idx ∈ Finset.range N, (2 : ℚ) ^ ((natToWord idx).length + 1) *
          (condBadProb p m T (natToWord idx) (w ++ [true]) - condBadProb p m T (natToWord idx) [])) =
        2 * ∑ idx ∈ Finset.range N, (2 : ℚ) ^ ((natToWord idx).length + 1) *
          (condBadProb p m T (natToWord idx) w - condBadProb p m T (natToWord idx) []) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by
        have hf := condBadProb_fair p m T (natToWord idx) w
        calc (2 : ℚ) ^ ((natToWord idx).length + 1) *
              (condBadProb p m T (natToWord idx) (w ++ [false]) - condBadProb p m T (natToWord idx) []) +
            (2 : ℚ) ^ ((natToWord idx).length + 1) *
              (condBadProb p m T (natToWord idx) (w ++ [true]) - condBadProb p m T (natToWord idx) [])
            = (2 : ℚ) ^ ((natToWord idx).length + 1) *
                ((condBadProb p m T (natToWord idx) (w ++ [false]) +
                  condBadProb p m T (natToWord idx) (w ++ [true])) -
                  2 * condBadProb p m T (natToWord idx) []) := by ring
          _ = (2 : ℚ) ^ ((natToWord idx).length + 1) *
                (2 * condBadProb p m T (natToWord idx) w -
                  2 * condBadProb p m T (natToWord idx) []) := by rw [hf]
          _ = 2 * ((2 : ℚ) ^ ((natToWord idx).length + 1) *
                (condBadProb p m T (natToWord idx) w - condBadProb p m T (natToWord idx) [])) := by ring
    linarith

/-- `badRandMart` succeeds on every oracle `A ∈ BadRandSet p m T`. -/
theorem badRandMart_succeeds {p : PNP.BinaryMachine.Program} {m T : PolyBound}
    (hp : ∀ x : Word,
      (∀ r : Fin (m.eval x.length) → Bool,
        ∃ b : Bool, PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) = some b) ∧
      bitProb (m.eval x.length) (fun r =>
        decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) ≠ some (kExpLang x))) <
        (1 : ℚ) / 3)
    (A : Lang) (hA : A ∈ BadRandSet p m T) : (badRandMart hp).Succeeds A := by
  intro M
  obtain ⟨B, hB⟩ := rat_exists_nat_ge (M + 2)
  obtain ⟨y, hy_len, hy_err⟩ := hA (B + 2)
  set t := coinBase m y + ampR m y.length
  refine ⟨t, ?_⟩
  set w := charPrefix A t
  have hwlen : w.length = t := charPrefix_len A t
  set L := Nat.log2 (w.length + 1)
  have hy_lt : wordToNat y < 2 ^ L - 1 := by
    have hcw : coinWordLen m y.length ≤ L := by
      have h1 : 2 ^ coinWordLen m y.length - 1 ≤ t := by
        unfold t coinBase; dsimp only; have := Nat.one_le_two_pow (n := coinWordLen m y.length - 1); omega
      have h2 : 2 ^ coinWordLen m y.length ≤ w.length + 1 := by
        rw [hwlen]; have := Nat.one_le_two_pow (n := coinWordLen m y.length); omega
      have hlt : w.length + 1 < 2 ^ (L + 1) := Nat.lt_log2_self
      by_contra hgt
      have hpow := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : L + 1 ≤ coinWordLen m y.length)
      omega
    have hhi := wordToNat_succ_lt_two_pow_succ y
    have hlen_lt : y.length + 1 ≤ L := by unfold coinWordLen at hcw; nlinarith
    have hpow := Nat.pow_le_pow_right (n := 2) (by omega) hlen_lt
    omega
  have hcond1 : condBadProb p m T y w = 1 := by
    have hr : prefixRev m y w = ampR m y.length := by
      unfold prefixRev; rw [hwlen]; exact min_eq_right (by omega)
    have hpc : prefixCoins m y w = oracleCoins A m y := by
      unfold prefixCoins oracleCoins; rw [hr]; exact prefixCoinsAux_charPrefix A m y t _ (le_refl _)
    unfold condBadProb condBadCount
    simp only [hr, hpc, Nat.sub_self, pow_zero, Finset.range_one, Finset.filter_singleton,
      zero_mul, add_zero, hy_err, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
      Finset.card_singleton, Nat.cast_one, div_one]
  have hlower : (1 / 2 : ℚ) + (2 : ℚ) ^ (y.length + 1) ≤ (badRandMart hp).val w := by
    change _ ≤ 1 + ∑ idx ∈ Finset.range (2 ^ L - 1),
      (2 : ℚ) ^ ((natToWord idx).length + 1) *
        (condBadProb p m T (natToWord idx) w - condBadProb p m T (natToWord idx) [])
    have hsplit : ∑ idx ∈ Finset.range (2 ^ L - 1),
        (2 : ℚ) ^ ((natToWord idx).length + 1) *
          (condBadProb p m T (natToWord idx) w - condBadProb p m T (natToWord idx) []) =
        (∑ idx ∈ Finset.range (2 ^ L - 1),
          (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) w) -
        (∑ idx ∈ Finset.range (2 ^ L - 1),
          (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) []) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have hterm := Finset.single_le_sum
      (f := fun idx => (2 : ℚ) ^ ((natToWord idx).length + 1) * condBadProb p m T (natToWord idx) w)
      (fun _ _ => mul_nonneg (by positivity) (condBadProb_nonneg p m T _ w))
      (Finset.mem_range.mpr hy_lt)
    rw [natToWord_wordToNat, hcond1, mul_one] at hterm
    linarith [badRand_init_sum_le_half hp L]
  have hBpow : (B : ℚ) ≤ (2 : ℚ) ^ (y.length + 1) := by
    exact_mod_cast le_trans (by omega : B ≤ y.length + 1) (nat_le_two_pow (y.length + 1))
  linarith

/-- Concrete `BvProg` computing `ampR m ny` from `.nat ny`. -/
def ampRProg (m : PolyBound) : BvProg :=
  let tP := bvBin .natAdd (bvBin .natMul (.constVal (.nat 36)) .id) (.constVal (.nat 49))
  bvBin .natMul tP (polyBoundProg m)

/-- Evaluation specification of `ampRProg`: returns `ampR m ny` within `2 * m.k + 10` fuel. -/
theorem ampRProg_spec (m : PolyBound) (ny : ℕ) :
    evalProg (2 * m.k + 10) (ampRProg m) (.nat ny) = some (.nat (ampR m ny)) := by
  have hid : evalProg 1 .id (.nat ny) = some (.nat ny) := by simp [evalProg]
  have ht : evalProg 6 (bvBin .natAdd (bvBin .natMul (.constVal (.nat 36)) .id) (.constVal (.nat 49)))
      (.nat ny) = some (.nat (ampT ny)) := by
    have h := evalProg_bvBin (evalProg_bvBin (evalProg_const' (.nat 36) (.nat ny) (le_refl 1)) hid
      (op := .natMul) rfl (fuel := 3) (by omega) (by omega))
      (evalProg_const' (.nat 49) (.nat ny) (le_refl 1)) (op := .natAdd) rfl (fuel := 6) (by omega) (by omega)
    rwa [show 36 * ny + 49 = ampT ny by unfold ampT; omega] at h
  exact evalProg_bvBin ht (polyBoundProg_spec m ny) (op := .natMul) rfl (by omega) (by omega)

/-- Concrete `BvProg` computing `coinBase m y` from `.word y`. -/
def coinBaseProg (m : PolyBound) : BvProg :=
  let nyP := bvUn .wordLen .id
  let LP := bvBin .natAdd (bvBin .natMul (.constVal (.nat (m.k + 2))) nyP)
    (.constVal (.nat (m.c + m.k + 12)))
  let startL := bvBin .natSub (bvUn .natPow2 LP) (.constVal (.nat 1))
  let halfL := bvUn .natPow2 (bvBin .natSub LP (.constVal (.nat 1)))
  let offY := bvBin .natSub (bvUn .wordToNat .id) (bvBin .natSub (bvUn .natPow2 nyP) (.constVal (.nat 1)))
  let rP := .comp nyP (ampRProg m)
  bvBin .natAdd (bvBin .natAdd startL halfL) (bvBin .natMul offY rP)

/-- Evaluation specification of `coinBaseProg`: returns `coinBase m y` within `2 * m.k + 20` fuel. -/
theorem coinBaseProg_spec (m : PolyBound) (y : Word) :
    evalProg (2 * m.k + 20) (coinBaseProg m) (.word y) = some (.nat (coinBase m y)) := by
  have hid : evalProg 1 .id (.word y) = some (.word y) := by simp [evalProg]
  have hny := evalProg_bvUn hid (op := .wordLen) rfl (fuel := 2) (le_refl _)
  have hL : evalProg 6 (bvBin .natAdd (bvBin .natMul (.constVal (.nat (m.k + 2))) (bvUn .wordLen .id))
      (.constVal (.nat (m.c + m.k + 12)))) (.word y) = some (.nat (coinWordLen m y.length)) :=
    evalProg_bvBin (evalProg_bvBin (evalProg_const' (.nat (m.k + 2)) _ (le_refl 1)) hny
      (op := .natMul) rfl (fuel := 4) (by omega) (by omega))
      (evalProg_const' (.nat (m.c + m.k + 12)) _ (le_refl 1)) (op := .natAdd) rfl (fuel := 6) (by omega) (by omega)
  have hst := evalProg_bvBin (evalProg_bvUn hL (op := .natPow2) rfl (fuel := 7) (le_refl _))
    (evalProg_const' (.nat 1) _ (le_refl 1)) (op := .natSub) rfl (fuel := 9) (by omega) (by omega)
  have hhf := evalProg_bvUn (evalProg_bvBin hL (evalProg_const' (.nat 1) _ (le_refl 1))
    (op := .natSub) rfl (fuel := 8) (by omega) (by omega)) (op := .natPow2) rfl (fuel := 9) (le_refl _)
  have hoff := evalProg_bvBin (evalProg_bvUn hid (op := .wordToNat) rfl (fuel := 2) (le_refl _))
    (evalProg_bvBin (evalProg_bvUn hny (op := .natPow2) rfl (fuel := 3) (le_refl _))
      (evalProg_const' (.nat 1) _ (le_refl 1)) (op := .natSub) rfl (fuel := 5) (by omega) (by omega))
    (op := .natSub) rfl (fuel := 7) (by omega) (by omega)
  have hr := evalProg_comp' hny (ampRProg_spec m y.length) (fuel := 2 * m.k + 12) (by omega) (by omega)
  have hmul := evalProg_bvBin hoff hr (op := .natMul) rfl (fuel := 2 * m.k + 15) (by omega) (by omega)
  have h1 := evalProg_bvBin hst hhf (op := .natAdd) rfl (fuel := 11) (by omega) (by omega)
  exact evalProg_bvBin h1 hmul (op := .natAdd) rfl (by omega) (by omega)

private def prefixCoinsStep : BvProg :=
  let ctx := BvProg.prim .fst
  let wP := bvUn .fst ctx; let baseP := bvUn .snd ctx
  let jP := bvUn .fst (.prim .snd); let accP := bvUn .snd (.prim .snd)
  let bitB := bvBin .wordGetBit wP (bvBin .natAdd baseP jP)
  let nextAcc := .ite bitB (bvBin .natAdd accP (bvUn .natPow2 jP)) accP
  .mkPair ctx (.mkPair (bvBin .natAdd jP (.constVal (.nat 1))) nextAcc)

private def prefixCoinsProg : BvProg :=
  let wP := BvProg.prim .fst; let baseP := bvUn .fst (.prim .snd); let revP := bvUn .snd (.prim .snd)
  let init := .mkPair revP (.mkPair (.mkPair wP baseP) (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0))))
  let wrap := .mkPair (.prim .fst) (.comp (.prim .snd) prefixCoinsStep)
  .comp init (.comp (.iter (.prim .fst) wrap) (.comp (.prim .snd) (bvUn .snd (.prim .snd))))

private theorem prefixCoinsProg_spec (m : PolyBound) (y : Word) (w : List Bool) (r : ℕ) :
    evalProg (r + 25) prefixCoinsProg (.pair (.word w) (.pair (.nat (coinBase m y)) (.nat r))) =
      some (.nat (prefixCoinsAux m y w r)) := by
  set base := coinBase m y
  set ctxV := BvVal.pair (.word w) (.nat base)
  have hstep : ∀ j < r, evalProg 12 prefixCoinsStep
      (.pair ctxV (.pair (.nat j) (.nat (prefixCoinsAux m y w j)))) =
      some (.pair ctxV (.pair (.nat (j + 1)) (.nat (prefixCoinsAux m y w (j + 1))))) := by
    intro j _
    set v := BvVal.pair ctxV (.pair (.nat j) (.nat (prefixCoinsAux m y w j)))
    have hctx : evalProg 1 (.prim .fst) v = some ctxV := by simp [evalProg, evalPrim, v]
    have hsnd : evalProg 1 (.prim .snd) v = some (.pair (.nat j) (.nat (prefixCoinsAux m y w j))) := by
      simp [evalProg, evalPrim, v]
    have hwP := evalProg_bvUn hctx (op := .fst) rfl (fuel := 2) (le_refl _)
    have hbP := evalProg_bvUn hctx (op := .snd) rfl (fuel := 2) (le_refl _)
    have hjP := evalProg_bvUn hsnd (op := .fst) rfl (fuel := 2) (le_refl _)
    have haP := evalProg_bvUn hsnd (op := .snd) rfl (fuel := 2) (le_refl _)
    have hbit := evalProg_bvBin hwP (evalProg_bvBin hbP hjP (op := .natAdd) rfl (fuel := 4)
      (by omega) (by omega)) (op := .wordGetBit) rfl (fuel := 6) (by omega) (by omega)
    have hnextA : evalProg 8 (.ite (bvBin .wordGetBit (bvUn .fst (.prim .fst))
        (bvBin .natAdd (bvUn .snd (.prim .fst)) (bvUn .fst (.prim .snd))))
        (bvBin .natAdd (bvUn .snd (.prim .snd)) (bvUn .natPow2 (bvUn .fst (.prim .snd))))
        (bvUn .snd (.prim .snd))) v = some (.nat (prefixCoinsAux m y w (j + 1))) := by
      rw [prefixCoinsAux]
      apply evalProg_ite' hbit (fB := 6) _ (by omega) (by omega)
      cases w.getD (base + j) false
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact evalProg_mono (by omega) haP
      · simp only [↓reduceIte]
        exact evalProg_bvBin haP (evalProg_bvUn hjP (op := .natPow2) rfl (fuel := 3) (le_refl _))
          (op := .natAdd) rfl (by omega) (by omega)
    have hnextJ := evalProg_bvBin hjP (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl
      (fuel := 4) (by omega) (by omega)
    exact evalProg_mkPair' hctx (evalProg_mkPair' hnextJ hnextA (fuel := 10) (by omega) (by omega))
      (by omega) (by omega)
  have hwrap : ∀ j < r, evalProg 15 (.mkPair (.prim .fst) (.comp (.prim .snd) prefixCoinsStep))
      (.pair (.nat r) (.pair ctxV (.pair (.nat j) (.nat (prefixCoinsAux m y w j))))) =
      some (.pair (.nat r) (.pair ctxV (.pair (.nat (j + 1)) (.nat (prefixCoinsAux m y w (j + 1)))))) := by
    intro j hj
    exact evalProg_mkPair' (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat r))
      (evalProg_comp' (by simp [evalProg, evalPrim] : evalProg 1 (.prim .snd) _ = _)
        (hstep j hj) (fuel := 13) (by omega) (by omega)) (by omega) (by omega)
  have hit := evalProg_iter'
    (f := fun j => .pair (.nat r) (.pair ctxV (.pair (.nat j) (.nat (prefixCoinsAux m y w j)))))
    (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat r)) hwrap
    (fuel := r + 17) (by omega) (by omega)
  have hinit : evalProg 5 (.mkPair (bvUn .snd (.prim .snd)) (.mkPair (.mkPair (.prim .fst) (bvUn .fst (.prim .snd)))
      (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0)))))
      (.pair (.word w) (.pair (.nat base) (.nat r))) =
      some (.pair (.nat r) (.pair ctxV (.pair (.nat 0) (.nat 0)))) := by simp [evalProg, evalPrim, bvUn, ctxV]
  have hout : evalProg 4 (.comp (.prim .snd) (bvUn .snd (.prim .snd)))
      (.pair (.nat r) (.pair ctxV (.pair (.nat r) (.nat (prefixCoinsAux m y w r))))) =
      some (.nat (prefixCoinsAux m y w r)) := by simp [evalProg, evalPrim, bvUn]
  exact evalProg_comp' hinit (evalProg_comp' hit hout (fuel := r + 20) (by omega) (by omega))
    (by omega) (by omega)

private def countBadStep (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  let ctx := BvProg.prim .fst
  let yP := bvUn .fst (bvUn .fst ctx); let kValP := bvUn .snd (bvUn .fst ctx)
  let pfxP := bvUn .fst (bvUn .snd ctx); let powRevP := bvUn .snd (bvUn .snd ctx)
  let uP := bvUn .fst (.prim .snd); let cntP := bvUn .snd (.prim .snd)
  let coinP := bvBin .natAdd pfxP (bvBin .natMul uP powRevP)
  let predB := .comp (.mkPair yP coinP) (ampEvalProg p m T)
  let isBad := bvUn .boolNot (bvBoolEq predB kValP)
  let nextCnt := .ite isBad (bvBin .natAdd cntP (.constVal (.nat 1))) cntP
  .mkPair ctx (.mkPair (bvBin .natAdd uP (.constVal (.nat 1))) nextCnt)

private def countBadProg (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  let ykP := BvProg.prim .fst
  let pfxP := bvUn .fst (.prim .snd)
  let revP := bvUn .fst (bvUn .snd (.prim .snd))
  let unrevP := bvUn .snd (bvUn .snd (.prim .snd))
  let cntLim := bvUn .natPow2 unrevP
  let init := .mkPair cntLim (.mkPair (.mkPair ykP (.mkPair pfxP (bvUn .natPow2 revP)))
    (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0))))
  let wrap := .mkPair (.prim .fst) (.comp (.prim .snd) (countBadStep p m T))
  .comp init (.comp (.iter (.prim .fst) wrap) (.comp (.prim .snd) (bvUn .snd (.prim .snd))))

private theorem countBadProg_spec (p : PNP.BinaryMachine.Program) (m T : PolyBound)
    (y : Word) (kVal : Bool) (pfx rev unrev : ℕ) :
    evalProg (2 ^ unrev + ampT y.length + m.eval y.length + T.eval y.length + 2 * (m.k + T.k) + 75)
      (countBadProg p m T)
      (.pair (.pair (.word y) (.bool kVal)) (.pair (.nat pfx) (.pair (.nat rev) (.nat unrev)))) =
      some (.nat (((Finset.range (2 ^ unrev)).filter
        (fun u => decide (ampEvalNat p m T y (pfx + u * 2 ^ rev) ≠ kVal))).card)) := by
  set ampF := ampT y.length + m.eval y.length + T.eval y.length + 2 * (m.k + T.k) + 40
  set ctxV := BvVal.pair (.pair (.word y) (.bool kVal)) (.pair (.nat pfx) (.nat (2 ^ rev)))
  let fCnt : ℕ → ℕ := fun u => ((Finset.range u).filter
    (fun j => decide (ampEvalNat p m T y (pfx + j * 2 ^ rev) ≠ kVal))).card
  have hfSucc : ∀ u, fCnt (u + 1) = fCnt u +
      (if !(ampEvalNat p m T y (pfx + u * 2 ^ rev) == kVal) then 1 else 0) := by
    intro u; simp only [fCnt, Finset.range_add_one, Finset.filter_insert]
    have hnot : u ∉ Finset.range u := Finset.notMem_range_self
    cases h1 : ampEvalNat p m T y (pfx + u * 2 ^ rev) <;> cases kVal <;> simp [hnot]
  have hstep : ∀ u < 2 ^ unrev, evalProg (ampF + 20) (countBadStep p m T)
      (.pair ctxV (.pair (.nat u) (.nat (fCnt u)))) =
      some (.pair ctxV (.pair (.nat (u + 1)) (.nat (fCnt (u + 1))))) := by
    intro u _
    set v := BvVal.pair ctxV (.pair (.nat u) (.nat (fCnt u)))
    have hctx : evalProg 1 (.prim .fst) v = some ctxV := by simp [evalProg, evalPrim, v]
    have hsnd : evalProg 1 (.prim .snd) v = some (.pair (.nat u) (.nat (fCnt u))) := by simp [evalProg, evalPrim, v]
    have hyk := evalProg_bvUn hctx (op := .fst) rfl (fuel := 2) (le_refl _)
    have hpr := evalProg_bvUn hctx (op := .snd) rfl (fuel := 2) (le_refl _)
    have hyP := evalProg_bvUn hyk (op := .fst) rfl (fuel := 3) (le_refl _)
    have hkP := evalProg_bvUn hyk (op := .snd) rfl (fuel := 3) (le_refl _)
    have hpfxP := evalProg_bvUn hpr (op := .fst) rfl (fuel := 3) (le_refl _)
    have hpowP := evalProg_bvUn hpr (op := .snd) rfl (fuel := 3) (le_refl _)
    have huP := evalProg_bvUn hsnd (op := .fst) rfl (fuel := 2) (le_refl _)
    have hcP := evalProg_bvUn hsnd (op := .snd) rfl (fuel := 2) (le_refl _)
    have hcoin := evalProg_bvBin hpfxP (evalProg_bvBin huP hpowP (op := .natMul) rfl (fuel := 5)
      (by omega) (by omega)) (op := .natAdd) rfl (fuel := 7) (by omega) (by omega)
    have hpred := evalProg_comp' (evalProg_mkPair' hyP hcoin (fuel := 8) (by omega) (by omega))
      (ampEvalProg_spec p m T y (pfx + u * 2 ^ rev)) (fuel := ampF + 9) (by omega) (by omega)
    have hbad := evalProg_bvUn (evalProg_bvBoolEq hpred hkP (fuel := ampF + 14) (by omega) (by omega))
      (op := .boolNot) rfl (fuel := ampF + 15) (le_refl _)
    let ctx := BvProg.prim .fst
    let yP' := bvUn .fst (bvUn .fst ctx); let kValP' := bvUn .snd (bvUn .fst ctx)
    let pfxP' := bvUn .fst (bvUn .snd ctx); let powRevP' := bvUn .snd (bvUn .snd ctx)
    let uP' := bvUn .fst (.prim .snd); let cntP' := bvUn .snd (.prim .snd)
    let coinP' := bvBin .natAdd pfxP' (bvBin .natMul uP' powRevP')
    let isBad' := bvUn .boolNot (bvBoolEq (.comp (.mkPair yP' coinP') (ampEvalProg p m T)) kValP')
    have hnextC : evalProg (ampF + 17) (.ite isBad' (bvBin .natAdd cntP' (.constVal (.nat 1))) cntP') v =
        some (.nat (fCnt (u + 1))) := by
      rw [hfSucc u]
      apply evalProg_ite' hbad (fB := 5) _ (by omega) (by omega)
      cases !(ampEvalNat p m T y (pfx + u * 2 ^ rev) == kVal)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact evalProg_mono (by omega) hcP
      · simp only [↓reduceIte]
        exact evalProg_bvBin hcP (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl (by omega) (by omega)
    have hnextU := evalProg_bvBin huP (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl
      (fuel := 4) (by omega) (by omega)
    exact evalProg_mkPair' hctx (evalProg_mkPair' hnextU hnextC (fuel := ampF + 18) (by omega) (by omega))
      (by omega) (by omega)
  have hwrap : ∀ u < 2 ^ unrev, evalProg (ampF + 24)
      (.mkPair (.prim .fst) (.comp (.prim .snd) (countBadStep p m T)))
      (.pair (.nat (2 ^ unrev)) (.pair ctxV (.pair (.nat u) (.nat (fCnt u))))) =
      some (.pair (.nat (2 ^ unrev)) (.pair ctxV (.pair (.nat (u + 1)) (.nat (fCnt (u + 1)))))) := by
    intro u hu
    exact evalProg_mkPair' (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat (2 ^ unrev)))
      (evalProg_comp' (by simp [evalProg, evalPrim] : evalProg 1 (.prim .snd) _ = _)
        (hstep u hu) (fuel := ampF + 22) (by omega) (by omega)) (by omega) (by omega)
  have hposU : 1 ≤ 2 ^ unrev := Nat.one_le_two_pow
  have hit := evalProg_iter' (f := fun u => .pair (.nat (2 ^ unrev)) (.pair ctxV (.pair (.nat u) (.nat (fCnt u)))))
    (by simp [evalProg, evalPrim] : evalProg 1 (.prim .fst) _ = some (.nat (2 ^ unrev))) hwrap
    (fuel := 2 ^ unrev + ampF + 26) (by omega) (by omega)
  have hf0 : fCnt 0 = 0 := by simp [fCnt]
  rw [hf0] at hit
  have hinit : evalProg 8 (.mkPair (bvUn .natPow2 (bvUn .snd (bvUn .snd (.prim .snd))))
      (.mkPair (.mkPair (.prim .fst) (.mkPair (bvUn .fst (.prim .snd))
        (bvUn .natPow2 (bvUn .fst (bvUn .snd (.prim .snd))))))
        (.mkPair (.constVal (.nat 0)) (.constVal (.nat 0)))))
      (.pair (.pair (.word y) (.bool kVal)) (.pair (.nat pfx) (.pair (.nat rev) (.nat unrev)))) =
      some (.pair (.nat (2 ^ unrev)) (.pair ctxV (.pair (.nat 0) (.nat 0)))) := by
    simp [evalProg, evalPrim, bvUn, ctxV]
  have hout : evalProg 4 (.comp (.prim .snd) (bvUn .snd (.prim .snd)))
      (.pair (.nat (2 ^ unrev)) (.pair ctxV (.pair (.nat (2 ^ unrev)) (.nat (fCnt (2 ^ unrev)))))) =
      some (.nat (fCnt (2 ^ unrev))) := by simp [evalProg, evalPrim, bvUn]
  exact evalProg_comp' hinit (evalProg_comp' hit hout (fuel := 2 ^ unrev + ampF + 30) (by omega) (by omega))
    (by omega) (by omega)

private def badRandStep (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  let wP := BvProg.prim .fst
  let idxP := bvUn .fst (.prim .snd); let accP := bvUn .snd (.prim .snd)
  let yP := bvUn .natToWord idxP
  let nyP := bvUn .wordLen yP
  let wLenP := bvUn .wordLen wP
  let baseP := .comp yP (coinBaseProg m)
  let rP := .comp nyP (ampRProg m)
  let diffP := bvBin .natSub wLenP baseP
  let revP := .ite (bvBin .natLt diffP rP) diffP rP
  let unrevP := bvBin .natSub rP revP
  let pfxP := .comp (.mkPair wP (.mkPair baseP revP)) prefixCoinsProg
  let kValP := .comp yP kExpProg
  let cntW := .comp (.mkPair (.mkPair yP kValP) (.mkPair pfxP (.mkPair revP unrevP))) (countBadProg p m T)
  let cnt0 := .comp (.mkPair (.mkPair yP kValP) (.mkPair (.constVal (.nat 0)) (.mkPair (.constVal (.nat 0)) rP)))
    (countBadProg p m T)
  let probW := bvBin .ratDiv (bvUn .ratOfNat cntW) (bvUn .ratOfNat (bvUn .natPow2 unrevP))
  let prob0 := bvBin .ratDiv (bvUn .ratOfNat cnt0) (bvUn .ratOfNat (bvUn .natPow2 rP))
  let wtP := bvUn .ratOfNat (bvUn .natPow2 (bvBin .natAdd nyP (.constVal (.nat 1))))
  let deltaP := .ite (bvBin .natLt baseP wLenP) (bvBin .ratMul wtP (bvBin .ratSub probW prob0)) (.constVal (.rat 0))
  .mkPair wP (.mkPair (bvBin .natAdd idxP (.constVal (.nat 1))) (bvBin .ratAdd accP deltaP))

/-- Concrete `BvProg` computing `badRandMartVal p m T w` in `2 ^ poly(Nat.log2 (|w| + 1))` fuel. -/
def badRandMartProg (p : PNP.BinaryMachine.Program) (m T : PolyBound) : BvProg :=
  let countP := bvBin .natSub (bvUn .natPow2 (bvUn .natLog2 (bvBin .natAdd (bvUn .wordLen (.prim .fst))
    (.constVal (.nat 1))))) (.constVal (.nat 1))
  .comp (.mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.rat 1))))
    (.comp (.iter countP (badRandStep p m T)) (bvUn .snd (.prim .snd)))

/-- Concrete `LutzP2Martingale` witnessing `HasLutzMeasureZero (BadRandSet p m T)`. -/
def badRandP2Mart {p : PNP.BinaryMachine.Program} {m T : PolyBound}
    (hp : ∀ x : Word,
      (∀ r : Fin (m.eval x.length) → Bool,
        ∃ b : Bool, PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) = some b) ∧
      bitProb (m.eval x.length) (fun r =>
        decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) ≠ some (kExpLang x))) <
        (1 : ℚ) / 3) : LutzP2Martingale where
  mart := badRandMart hp
  valProg := badRandMartProg p m T
  timeBound := PolyBound.add (PolyBound.add ⟨85 * m.c, m.k + 1⟩ T)
    (PolyBound.add ⟨4, 1⟩ (PolyBound.const (2 * m.k + 2 * T.k + 120)))
  valProg_spec w := by
    set L := Nat.log2 (w.length + 1)
    set Rmax := ampR m L
    set ampMax := ampT L + m.eval L + T.eval L + 2 * (m.k + T.k) + 75
    set stepF := 2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 70
    let fSum : ℕ → ℚ := fun k =>
      1 + ∑ idx ∈ Finset.range k, (2 : ℚ) ^ ((natToWord idx).length + 1) *
        (condBadProb p m T (natToWord idx) w - condBadProb p m T (natToWord idx) [])
    have hstep : ∀ idx < 2 ^ L - 1, evalProg stepF (badRandStep p m T)
        (.pair (.word w) (.pair (.nat idx) (.rat (fSum idx)))) =
        some (.pair (.word w) (.pair (.nat (idx + 1)) (.rat (fSum (idx + 1))))) := by
      intro idx hidx
      set v := BvVal.pair (.word w) (.pair (.nat idx) (.rat (fSum idx)))
      set y := natToWord idx; set ny := y.length; set R := ampR m ny
      set rev := prefixRev m y w; set unrev := R - rev
      have hny_le : y.length ≤ L := by
        have hlo := two_pow_sub_one_le_wordToNat y; rw [wordToNat_natToWord] at hlo
        by_contra hgt
        have h1 := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : L + 1 ≤ y.length)
        have h2 := Nat.one_le_two_pow (n := L); rw [Nat.pow_succ] at h1; omega
      have hR_le : R ≤ Rmax := by
        dsimp only [R, Rmax, ampR, ampT, ny]
        exact Nat.mul_le_mul (by omega) (PolyBound.eval_mono m hny_le)
      have hamp_le : ampT y.length + m.eval y.length + T.eval y.length + 2 * (m.k + T.k) + 75 ≤ ampMax := by
        have h1 := PolyBound.eval_mono m hny_le; have h2 := PolyBound.eval_mono T hny_le
        dsimp only [ampMax, ampT]; omega
      have h2u_le : 2 ^ unrev ≤ 2 ^ Rmax := Nat.pow_le_pow_right (by omega) (by omega)
      have h2R_le : 2 ^ R ≤ 2 ^ Rmax := Nat.pow_le_pow_right (by omega) hR_le
      have h2y_le : 2 ^ (y.length + 4) ≤ 2 ^ (L + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      have hposR : 1 ≤ 2 ^ Rmax := Nat.one_le_two_pow
      have hposL : 1 ≤ 2 ^ (L + 4) := Nat.one_le_two_pow
      have hpos2u : 1 ≤ 2 ^ unrev := Nat.one_le_two_pow
      have hpos2R : 1 ≤ 2 ^ R := Nat.one_le_two_pow
      have hpos2y : 1 ≤ 2 ^ (y.length + 4) := Nat.one_le_two_pow
      have hwP : evalProg 1 (.prim .fst) v = some (.word w) := by simp [evalProg, evalPrim, v]
      have hsnd : evalProg 1 (.prim .snd) v = some (.pair (.nat idx) (.rat (fSum idx))) := by
        simp [evalProg, evalPrim, v]
      have hidxP := evalProg_bvUn hsnd (op := .fst) rfl (fuel := 2) (le_refl _)
      have haccP := evalProg_bvUn hsnd (op := .snd) rfl (fuel := 2) (le_refl _)
      have hyP := evalProg_bvUn hidxP (op := .natToWord) rfl (fuel := 3) (le_refl _)
      have hnyP := evalProg_bvUn hyP (op := .wordLen) rfl (fuel := 4) (le_refl _)
      have hwLenP := evalProg_bvUn hwP (op := .wordLen) rfl (fuel := 2) (le_refl _)
      have hbaseP := evalProg_comp' hyP (coinBaseProg_spec m y) (fuel := 2 * m.k + 22) (by omega) (by omega)
      have hrP := evalProg_comp' hnyP (ampRProg_spec m ny) (fuel := 2 * m.k + 12) (by omega) (by omega)
      have hdiffP := evalProg_bvBin hwLenP hbaseP (op := .natSub) rfl (fuel := 2 * m.k + 25) (by omega) (by omega)
      let diffP := bvBin .natSub (bvUn .wordLen (.prim .fst))
        (.comp (bvUn .natToWord (bvUn .fst (.prim .snd))) (coinBaseProg m))
      let rP := BvProg.comp (bvUn .wordLen (bvUn .natToWord (bvUn .fst (.prim .snd)))) (ampRProg m)
      let revP := BvProg.ite (bvBin .natLt diffP rP) diffP rP
      have hrev_le_R : rev ≤ Rmax := le_trans (min_le_right _ _) hR_le
      have hrevP : evalProg (2 * m.k + 30) revP v = some (.nat rev) := by
        apply evalProg_ite' (evalProg_bvBin hdiffP hrP (op := .natLt) rfl (fuel := 2 * m.k + 28)
          (by omega) (by omega)) (fB := 2 * m.k + 26) _ (by omega) (by omega)
        by_cases hlt : w.length - coinBase m y < ampR m ny
        · simp only [decide_eq_true hlt, ↓reduceIte, rev, prefixRev,
            min_eq_left (show w.length - coinBase m y ≤ ampR m y.length from le_of_lt hlt)]
          exact evalProg_mono (by omega) hdiffP
        · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, rev, prefixRev,
            min_eq_right (show ampR m y.length ≤ w.length - coinBase m y from not_lt.mp hlt)]
          exact evalProg_mono (by omega) hrP
      have hunrevP := evalProg_bvBin hrP hrevP (op := .natSub) rfl (fuel := 2 * m.k + 33) (by omega) (by omega)
      have hpfxP := evalProg_comp' (evalProg_mkPair' hwP (evalProg_mkPair' hbaseP hrevP (fuel := 2 * m.k + 32)
        (by omega) (by omega)) (fuel := 2 * m.k + 33) (by omega) (by omega))
        (prefixCoinsProg_spec m y w rev) (fuel := Rmax + 2 * m.k + 36) (by omega) (by omega)
      have hkValP := evalProg_comp' hyP (kExpProg_spec_total y) (fuel := 2 ^ (L + 4) + 5) (by omega) (by omega)
      have hcntW := evalProg_comp' (evalProg_mkPair' (evalProg_mkPair' hyP hkValP (fuel := 2 ^ (L + 4) + 7)
        (by omega) (by omega)) (evalProg_mkPair' hpfxP (evalProg_mkPair' hrevP hunrevP (fuel := 2 * m.k + 35)
        (by omega) (by omega)) (fuel := Rmax + 2 * m.k + 38) (by omega) (by omega))
        (fuel := 2 ^ (L + 4) + Rmax + 2 * m.k + 40) (by omega) (by omega))
        (countBadProg_spec p m T y (kExpLang y) (prefixCoins m y w) rev unrev)
        (fuel := 2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 45) (by omega) (by omega)
      have hcnt0 := evalProg_comp' (evalProg_mkPair' (evalProg_mkPair' hyP hkValP (fuel := 2 ^ (L + 4) + 7)
        (by omega) (by omega)) (evalProg_mkPair' (evalProg_const' (.nat 0) v (le_refl 1))
        (evalProg_mkPair' (evalProg_const' (.nat 0) v (le_refl 1)) hrP (fuel := 2 * m.k + 15) (by omega) (by omega))
        (fuel := 2 * m.k + 17) (by omega) (by omega))
        (fuel := 2 ^ (L + 4) + 2 * m.k + 20) (by omega) (by omega))
        (countBadProg_spec p m T y (kExpLang y) 0 0 R)
        (fuel := 2 ^ Rmax + 2 ^ (L + 4) + ampMax + 2 * m.k + 25) (by omega) (by omega)
      have hcnt0_eq : ((Finset.range (2 ^ R)).filter
          (fun u => decide (ampEvalNat p m T y (0 + u * 2 ^ 0) ≠ kExpLang y))).card =
          condBadCount p m T y [] := by
        have hpr0 : prefixRev m y [] = 0 := by
          unfold prefixRev; simp only [List.length_nil, Nat.zero_sub]; exact min_eq_left (Nat.zero_le _)
        have hpc0 : prefixCoins m y [] = 0 := by unfold prefixCoins; rw [hpr0]; rfl
        unfold condBadCount; dsimp only; simp only [hpr0, hpc0, Nat.sub_zero, R, ny]
      rw [hcnt0_eq] at hcnt0
      let yP' := bvUn .natToWord (bvUn .fst (.prim .snd))
      let nyP' := bvUn .wordLen yP'
      let wLenP' := bvUn .wordLen (.prim .fst)
      let baseP' := BvProg.comp yP' (coinBaseProg m)
      let unrevP' := bvBin .natSub rP revP
      let pfxP' := BvProg.comp (.mkPair (.prim .fst) (.mkPair baseP' revP)) prefixCoinsProg
      let kValP' := BvProg.comp yP' kExpProg
      let cntWP' := BvProg.comp
        (.mkPair (.mkPair yP' kValP') (.mkPair pfxP' (.mkPair revP unrevP'))) (countBadProg p m T)
      let cnt0P' := BvProg.comp
        (.mkPair (.mkPair yP' kValP') (.mkPair (.constVal (.nat 0)) (.mkPair (.constVal (.nat 0)) rP)))
        (countBadProg p m T)
      let probWP' := bvBin .ratDiv (bvUn .ratOfNat cntWP') (bvUn .ratOfNat (bvUn .natPow2 unrevP'))
      let prob0P' := bvBin .ratDiv (bvUn .ratOfNat cnt0P') (bvUn .ratOfNat (bvUn .natPow2 rP))
      let wtP' := bvUn .ratOfNat (bvUn .natPow2 (bvBin .natAdd nyP' (.constVal (.nat 1))))
      let deltaP' := BvProg.ite (bvBin .natLt baseP' wLenP') (bvBin .ratMul wtP' (bvBin .ratSub probWP' prob0P'))
        (.constVal (.rat 0))
      have hprobW : evalProg (2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 50) probWP' v =
          some (.rat (condBadProb p m T y w)) := by
        have h := evalProg_bvBin (evalProg_bvUn hcntW (op := .ratOfNat) rfl (le_refl _))
          (evalProg_bvUn (evalProg_bvUn hunrevP (op := .natPow2) rfl (le_refl _)) (op := .ratOfNat) rfl (le_refl _))
          (op := .ratDiv) rfl (fuel := 2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 50) (by omega) (by omega)
        have hcast : ((2 ^ unrev : ℕ) : ℚ) = (2 : ℚ) ^ unrev := by push_cast; rfl
        rwa [hcast] at h
      have hprob0 : evalProg (2 ^ Rmax + 2 ^ (L + 4) + ampMax + 2 * m.k + 30) prob0P' v =
          some (.rat (condBadProb p m T y [])) := by
        have h := evalProg_bvBin (evalProg_bvUn hcnt0 (op := .ratOfNat) rfl (le_refl _))
          (evalProg_bvUn (evalProg_bvUn hrP (op := .natPow2) rfl (le_refl _)) (op := .ratOfNat) rfl (le_refl _))
          (op := .ratDiv) rfl (fuel := 2 ^ Rmax + 2 ^ (L + 4) + ampMax + 2 * m.k + 30) (by omega) (by omega)
        have hcast : ((2 ^ ampR m ny : ℕ) : ℚ) = (2 : ℚ) ^ (ampR m y.length - prefixRev m y []) := by
          have hr0 : ampR m y.length - prefixRev m y [] = ampR m ny := by
            unfold prefixRev; simp only [List.length_nil, Nat.zero_sub, min_eq_left (Nat.zero_le _), Nat.sub_zero, ny]
          rw [hr0]; push_cast; rfl
        rw [hcast] at h; exact h
      have hwtP : evalProg 10 wtP' v = some (.rat ((2 : ℚ) ^ (ny + 1))) := by
        have h := evalProg_bvUn (evalProg_bvUn (evalProg_bvBin hnyP (evalProg_const' (.nat 1) v (le_refl 1))
          (op := .natAdd) rfl (fuel := 6) (by omega) (by omega)) (op := .natPow2) rfl (fuel := 7) (le_refl _))
          (op := .ratOfNat) rfl (fuel := 10) (by omega)
        have hcast : ((2 ^ (ny + 1) : ℕ) : ℚ) = (2 : ℚ) ^ (ny + 1) := by push_cast; rfl
        rwa [hcast] at h
      have hdelta : evalProg (2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 60) deltaP' v =
          some (.rat ((2 : ℚ) ^ (ny + 1) * (condBadProb p m T y w - condBadProb p m T y []))) := by
        apply evalProg_ite' (evalProg_bvBin hbaseP hwLenP (op := .natLt) rfl (fuel := 2 * m.k + 25)
          (by omega) (by omega)) (fB := 2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 58) _
          (by omega) (by omega)
        by_cases hlt : coinBase m y < w.length
        · simp only [decide_eq_true hlt, ↓reduceIte]
          exact evalProg_bvBin hwtP (evalProg_bvBin hprobW hprob0 (op := .ratSub) rfl
            (fuel := 2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 54) (by omega) (by omega))
            (op := .ratMul) rfl (by omega) (by omega)
        · have hle : w.length ≤ coinBase m y := not_lt.mp hlt
          simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
            condBadProb_eq_nil_of_le p m T y w hle, sub_self, mul_zero]
          exact evalProg_const' _ _ (by omega)
      have hnextAcc := evalProg_bvBin haccP hdelta (op := .ratAdd) rfl
        (fuel := 2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 64) (by omega) (by omega)
      have heq : fSum (idx + 1) = fSum idx + (2 : ℚ) ^ (ny + 1) * (condBadProb p m T y w - condBadProb p m T y []) := by
        simp only [fSum, Finset.sum_range_succ, y, ny]; ring
      rw [← heq] at hnextAcc
      have hnextIdx := evalProg_bvBin hidxP (evalProg_const' (.nat 1) v (le_refl 1)) (op := .natAdd) rfl
        (fuel := 4) (by omega) (by omega)
      exact evalProg_mkPair' hwP (evalProg_mkPair' hnextIdx hnextAcc
        (fuel := 2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 66) (by omega) (by omega))
        (by omega) (by omega)
    set tb := PolyBound.add (PolyBound.add ⟨85 * m.c, m.k + 1⟩ T)
      (PolyBound.add ⟨4, 1⟩ (PolyBound.const (2 * m.k + 2 * T.k + 120)))
    have htb_ge : Rmax + T.eval L + 4 * (L + 1) + (2 * m.k + 2 * T.k + 120) ≤ tb.eval L := by
      have ha := PolyBound.le_add (PolyBound.add ⟨85 * m.c, m.k + 1⟩ T)
        (PolyBound.add ⟨4, 1⟩ (PolyBound.const (2 * m.k + 2 * T.k + 120))) L
      have hb := PolyBound.le_add ⟨85 * m.c, m.k + 1⟩ T L
      have hc := PolyBound.le_add ⟨4, 1⟩ (PolyBound.const (2 * m.k + 2 * T.k + 120)) L
      simp only [PolyBound.eval_const] at hc
      have hRm : Rmax ≤ (⟨85 * m.c, m.k + 1⟩ : PolyBound).eval L := by
        dsimp only [Rmax, ampR, ampT, PolyBound.eval]
        have h1 : 12 * (3 * L + 4) + 1 ≤ 85 * (L + 1) := by omega
        calc (12 * (3 * L + 4) + 1) * (m.c * (L + 1) ^ m.k)
            ≤ 85 * (L + 1) * (m.c * (L + 1) ^ m.k) := Nat.mul_le_mul_right _ h1
          _ = 85 * m.c * (L + 1) ^ (m.k + 1) := by rw [Nat.pow_succ]; ring
      have h4L : (⟨4, 1⟩ : PolyBound).eval L = 4 * (L + 1) := by simp [PolyBound.eval]
      change (PolyBound.add ⟨85 * m.c, m.k + 1⟩ T).eval L +
        (PolyBound.add ⟨4, 1⟩ (PolyBound.const (2 * m.k + 2 * T.k + 120))).eval L ≤ tb.eval L at ha
      omega
    have hfuel : (2 ^ L - 1) + stepF + 10 ≤ 2 ^ tb.eval L := by
      have hpow_tb := Nat.pow_le_pow_right (n := 2) (by omega) htb_ge
      have hsplit : 2 ^ (Rmax + T.eval L + 4 * (L + 1) + (2 * m.k + 2 * T.k + 120)) =
          (2 ^ Rmax * 2 ^ T.eval L) * 2 ^ (4 * (L + 1)) * 2 ^ (2 * m.k + 2 * T.k + 120) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      set Q := (2 ^ Rmax * 2 ^ T.eval L) * 2 ^ (4 * (L + 1))
      have hpR : 1 ≤ 2 ^ Rmax := Nat.one_le_two_pow
      have hpT : 1 ≤ 2 ^ T.eval L := Nat.one_le_two_pow
      have hpL : 1 ≤ 2 ^ (4 * (L + 1)) := Nat.one_le_two_pow
      have hQ1 : 1 ≤ Q := Nat.mul_pos (Nat.mul_pos hpR hpT) hpL
      have h2R_Q : 2 ^ Rmax ≤ Q :=
        calc 2 ^ Rmax ≤ 2 ^ Rmax * 2 ^ T.eval L := Nat.le_mul_of_pos_right _ hpT
          _ ≤ Q := Nat.le_mul_of_pos_right _ hpL
      have h2L4_Q : 2 ^ (L + 4) ≤ Q :=
        calc 2 ^ (L + 4) ≤ 2 ^ (4 * (L + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ Q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hpR hpT)
      have hTL_Q : T.eval L ≤ Q :=
        calc T.eval L ≤ 2 ^ T.eval L := nat_le_two_pow _
          _ ≤ 2 ^ Rmax * 2 ^ T.eval L := Nat.le_mul_of_pos_left _ hpR
          _ ≤ Q := Nat.le_mul_of_pos_right _ hpL
      have hRm_Q : Rmax ≤ Q := le_trans (nat_le_two_pow Rmax) h2R_Q
      have hm_le_R : m.eval L ≤ Rmax := by
        dsimp only [Rmax, ampR, ampT]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hampT_Q : ampT L ≤ 85 * Q := by
        have h1 : ampT L ≤ 85 * (L + 1) := by unfold ampT; omega
        have h2 : L + 1 ≤ 2 ^ (L + 4) := le_trans (by omega) (nat_le_two_pow (L + 4))
        omega
      have hk_half : 2 * m.k + 2 * T.k + 120 ≤ 2 ^ (2 * m.k + 2 * T.k + 119) := by
        have h1 := nat_le_two_pow (2 * m.k + 2 * T.k + 118)
        have h2 : 256 ≤ 2 ^ (2 * m.k + 2 * T.k + 118) := by
          simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 8 ≤ 2 * m.k + 2 * T.k + 118)
        have h3 : 2 ^ (2 * m.k + 2 * T.k + 119) = 2 ^ (2 * m.k + 2 * T.k + 118) + 2 ^ (2 * m.k + 2 * T.k + 118) := by
          rw [show 2 * m.k + 2 * T.k + 119 = (2 * m.k + 2 * T.k + 118) + 1 by omega, Nat.pow_succ]; ring
        omega
      have h100Q : 100 * Q + (2 * m.k + 2 * T.k + 120) * 2 ≤ Q * 2 ^ (2 * m.k + 2 * T.k + 120) := by
        have h2_119 : 512 ≤ 2 ^ (2 * m.k + 2 * T.k + 119) := by
          simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 9 ≤ 2 * m.k + 2 * T.k + 119)
        have hpow_d : 2 ^ (2 * m.k + 2 * T.k + 120) =
            2 ^ (2 * m.k + 2 * T.k + 119) + 2 ^ (2 * m.k + 2 * T.k + 119) := by
          rw [show 2 * m.k + 2 * T.k + 120 = (2 * m.k + 2 * T.k + 119) + 1 by omega, Nat.pow_succ]; ring
        have h2k_le : (2 * m.k + 2 * T.k + 120) * 2 ≤ 2 ^ (2 * m.k + 2 * T.k + 119) := by
          have h1 := nat_le_two_pow (2 * m.k + 2 * T.k + 117)
          have h2 : 128 ≤ 2 ^ (2 * m.k + 2 * T.k + 117) := by
            simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 7 ≤ 2 * m.k + 2 * T.k + 117)
          have h3 : 2 ^ (2 * m.k + 2 * T.k + 119) = 4 * 2 ^ (2 * m.k + 2 * T.k + 117) := by
            rw [show 2 * m.k + 2 * T.k + 119 = (2 * m.k + 2 * T.k + 117) + 2 by omega, Nat.pow_add]; norm_num; ring
          omega
        calc 100 * Q + (2 * m.k + 2 * T.k + 120) * 2
            ≤ 100 * Q + 2 ^ (2 * m.k + 2 * T.k + 119) := by omega
          _ ≤ 100 * Q + Q * 2 ^ (2 * m.k + 2 * T.k + 119) :=
              Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hQ1) _
          _ = Q * (100 + 2 ^ (2 * m.k + 2 * T.k + 119)) := by ring
          _ ≤ Q * 2 ^ (2 * m.k + 2 * T.k + 120) := Nat.mul_le_mul_left Q (by omega)
      have hpos2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      have h2L_le : 2 ^ L - 1 ≤ Q :=
        le_trans (by omega) (le_trans (Nat.pow_le_pow_right (by omega) (by omega : L ≤ L + 4)) h2L4_Q)
      have hstepF_def : stepF = 2 ^ Rmax + 2 ^ (L + 4) + Rmax + ampMax + 2 * m.k + 70 := rfl
      have hampMax_def : ampMax = ampT L + m.eval L + T.eval L + 2 * (m.k + T.k) + 75 := rfl
      omega
    have hf0 : fSum 0 = 1 := by simp [fSum]
    have hcnt : evalProg 9 (bvBin .natSub (bvUn .natPow2 (bvUn .natLog2 (bvBin .natAdd (bvUn .wordLen (.prim .fst))
        (.constVal (.nat 1))))) (.constVal (.nat 1)))
        (.pair (.word w) (.pair (.nat 0) (.rat (fSum 0)))) = some (.nat (2 ^ L - 1)) := by
      simp [evalProg, evalPrim, bvBin, bvUn, L]
    have hposL0 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have hposR0 : 1 ≤ 2 ^ Rmax := Nat.one_le_two_pow
    have hposL4 : 1 ≤ 2 ^ (L + 4) := Nat.one_le_two_pow
    have hposTb : 1 ≤ 2 ^ tb.eval L := Nat.one_le_two_pow
    have hit := evalProg_iter' (f := fun k => .pair (.word w) (.pair (.nat k) (.rat (fSum k))))
      hcnt hstep (fuel := (2 ^ L - 1) + stepF + 1) (by omega) (by omega)
    rw [hf0] at hit
    have hinit : evalProg 3 (.mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.rat 1)))) (.word w) =
        some (.pair (.word w) (.pair (.nat 0) (.rat 1))) := by simp [evalProg]
    have hout : evalProg 3 (bvUn .snd (.prim .snd))
        (.pair (.word w) (.pair (.nat (2 ^ L - 1)) (.rat (fSum (2 ^ L - 1))))) =
        some (.rat (fSum (2 ^ L - 1))) := by simp [evalProg, evalPrim, bvUn]
    exact evalProg_comp' hinit (evalProg_comp' hit hout (fuel := (2 ^ L - 1) + stepF + 2)
      (by omega) (by omega)) (by omega) (by omega)

/-- The bad-randomness oracle class `BadRandSet p m T` for a `BPP` decider of `kExpLang`
unconditionally has classical Lutz `p₂`-measure zero (and hence `p₂`-betting-game measure zero). -/
theorem bvmrss00_bad_rand_has_lutz_measure_zero {p : PNP.BinaryMachine.Program} {m T : PolyBound}
    (hp : ∀ x : Word,
      (∀ r : Fin (m.eval x.length) → Bool,
        ∃ b : Bool, PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) = some b) ∧
      bitProb (m.eval x.length) (fun r =>
        decide (PNP.BinaryMachine.evaluate p (List.ofFn r ++ x) (T.eval x.length) ≠ some (kExpLang x))) <
        (1 : ℚ) / 3) :
    HasLutzMeasureZero (BadRandSet p m T) :=
  ⟨badRandP2Mart hp, fun A hA => badRandMart_succeeds hp A hA⟩


end PNP.BvMRSS00
