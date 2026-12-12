/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PNP.GGS23MarkovCycleDecompositionCore

/-!
# GGS23 Core II: Exact Negative Binomial Moments, 2-Block Weierstrass Cover, & Repaired `Lemma 3.4`

This module is the second of four modules formalizing Ofer Grossman, Meghal Gupta, and Mark Sellke,
*"Tight Space Lower Bound for Pseudo-Deterministic Approximate Counting"* (*FOCS 2023*,
`doi:10.1109/FOCS57990.2023.00091`; `arXiv:2304.01438v3`, `doi:10.48550/arXiv.2304.01438`),
replacing Berry–Esseen completely with elementary pure-algebraic probability.

## Contents

1. **Exact Negative Binomial Series, Moments, & Chebyshev (`Section 1`):**
   - Defines `negBinPMF r q k = C(k + r - 1, r - 1) * q ^ k * (1 - q) ^ r` and proves its exact
     summability (`hasSum_negBinPMF`), first moment `μ = r * q / (1 - q)` (`hasSum_negBin_mean`),
     second factorial moment, and exact variance `σ² = r * q / (1 - q) ^ 2` (`hasSum_negBin_var`)
     purely via geometric comparison and index-shift telescoping (`0` `MeasureTheory`, `0` power
     series differentiation).
   - Derives the finite-interval Chebyshev mass lower bound `negBin_chebyshev_interval`.
2. **Unimodality, 2-Block Weierstrass Product, & Zero-Black-Box `Lemma 3.3` (`Section 2`):**
   - Proves the Weierstrass product inequality `prod_one_sub_ge_one_sub_sum` and unimodality of
     `negBinPMF r q` around `negBinMode r q = ⌊(r - 1) q / (1 - q)⌋`.
   - Applies a symmetric 2-block Weierstrass lower bound on both sides of `negBinMode` with
     `q_eff = p_small / n²` (`1 - n⁻¹⁶ ≤ p_small ≤ 1`, `n ≥ 10¹⁰`) to prove a covering density
     strictly exceeding `204 / 1000 > 6 / 100` across `[k* - n⁶, k* + n⁶]`, eliminating Berry–Esseen
     completely.
   - Formalizes `Definition 4` (`IsIntervalPeriodic`, `IsIntervalPeriodicDistSeq`), `Definition 5`
     (`IsCCover`), repaired `Lemma 3.3` (`ggs23_lemma_3_3`, including `J ≤ n³³` and `n⁶ < J - I < n⁸`),
     and documents the exact conditional geometric bias `q_eff = p_small / n² < 1 / n²` when
     `p_small < 1`.
3. **Repaired `Lemma 3.4` & Normalized Excursion-to-Periodic Lower Bound (`Section 3`):**
   - Fixes the paper's missing `t`-shift (`u = s - t - d ≥ 0`), inverted summation limits
     (`u ∈ [T' + n⁵ - J, T' - I]`), and missing `1 / N_r` normalization factor in `omegaDist`.
   - Proves exact probability normalization (`∑_w omegaDist ... w = 1`), exact `m_v`-periodicity,
     the `0.03`-covering inequality (`ggs23_lemma_3_4`), and the end-to-end Markov-chain bound
     `stepDist_ge_disintegrated_omega` tying Module 1's `excursionMass` disintegration directly to
     `omegaDist`.
-/

set_option autoImplicit false

namespace PNP.GGS23NegativeBinomialCoverCore

open Finset BigOperators
open PNP.GGS23MarkovCycleDecompositionCore

/-! ## Section 1: Exact Negative Binomial Distribution, Moments, & Chebyshev -/

/-- Exact Negative Binomial probability mass function `NegBin(r, q)` at `k : ℕ`:
`C(k + r - 1, r - 1) * q ^ k * (1 - q) ^ r`. -/
def negBinPMF (r : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (k + r - 1) (r - 1) : ℝ) * q ^ k * (1 - q) ^ r

/-- `negBinPMF r q k` is nonnegative for `0 ≤ q ≤ 1`. -/
theorem negBinPMF_nonneg (r : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ negBinPMF r q k := by
  unfold negBinPMF
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

/-- `negBinPMF r q k` is strictly positive for `1 ≤ r` and `0 < q < 1`. -/
theorem negBinPMF_pos {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    0 < negBinPMF r q k := by
  unfold negBinPMF
  have hch : 0 < Nat.choose (k + r - 1) (r - 1) :=
    Nat.choose_pos (by omega)
  have hchR : (0 : ℝ) < (Nat.choose (k + r - 1) (r - 1) : ℝ) := by exact_mod_cast hch
  have h1 : 0 < 1 - q := by linarith
  positivity

-- Elementary divisibility from equal remainders: `b ≤ a → a % m = b % m → m ∣ (a - b)`.
private theorem dvd_sub_of_mod_eq {a b m : ℕ} (hba : b ≤ a) (h : a % m = b % m) :
    m ∣ (a - b) := by
  refine ⟨a / m - b / m, ?_⟩
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hdiv : b / m ≤ a / m := Nat.div_le_div_right hba
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Exact consecutive ratio identity for `negBinPMF r q`:
`negBinPMF r q (k + 1) = ((k + r) / (k + 1)) * q * negBinPMF r q k` for `1 ≤ r`. -/
theorem negBinPMF_succ_ratio {r : ℕ} (hr : 1 ≤ r) (q : ℝ) (k : ℕ) :
    negBinPMF r q (k + 1) = (((k + r : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q * negBinPMF r q k := by
  unfold negBinPMF
  have hch_nat : (k + 1) * Nat.choose (k + 1 + r - 1) (r - 1) =
      (k + r) * Nat.choose (k + r - 1) (r - 1) := by
    have h1 : k + 1 + r - 1 = k + r := by omega
    have h2 : k + r - 1 + 1 = k + r := by omega
    have h3 : (k + r) - (r - 1) = k + 1 := by omega
    rw [h1]
    have hmul := Nat.choose_mul_succ_eq (k + r - 1) (r - 1)
    rw [h2, h3] at hmul
    linarith
  have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1 + r - 1) (r - 1) : ℝ) =
      ((k + r : ℕ) : ℝ) * (Nat.choose (k + r - 1) (r - 1) : ℝ) := by
    exact_mod_cast hch_nat
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hk1]
  linarith [congrArg (fun x => x * q ^ k * q * (1 - q) ^ r) hchR]

-- Geometric-tail summability of `k ↦ C(k + r, r) * q ^ k` for `0 ≤ q < 1`.
private theorem summable_choose_mul_pow (r : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => (Nat.choose (k + r) r : ℝ) * q ^ k) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [zero_pow hk0]
  · let qm : ℝ := (1 + q) / 2
    have hqm_pos : 0 < qm := by dsimp [qm]; linarith
    have hqm_lt : qm < 1 := by dsimp [qm]; linarith
    have hq_lt_qm : q < qm := by dsimp [qm]; linarith
    -- Pick threshold `K` such that for all `k ≥ K`, `((k + r + 1) / (k + 1)) * q ≤ qm`.
    let K : ℕ := Nat.ceil ((r : ℝ) * q / (qm - q)) + 1
    have hstep_ratio : ∀ k ≥ K,
        (Nat.choose ((k + 1) + r) r : ℝ) * q ^ (k + 1) ≤
          qm * ((Nat.choose (k + r) r : ℝ) * q ^ k) := by
      intro k hk
      have hrat : (Nat.choose ((k + 1) + r) r : ℝ) * q ^ (k + 1) =
          (((k + r + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q *
            ((Nat.choose (k + r) r : ℝ) * q ^ k) := by
        have hch_nat : (k + 1) * Nat.choose (k + 1 + r) r = (k + r + 1) * Nat.choose (k + r) r := by
          have hmul := Nat.choose_mul_succ_eq (k + r) r
          have h1 : k + 1 + r = k + r + 1 := by omega
          have h2 : k + r + 1 - r = k + 1 := by omega
          rw [h1]
          rw [h2] at hmul
          linarith
        have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1 + r) r : ℝ) =
            ((k + r + 1 : ℕ) : ℝ) * (Nat.choose (k + r) r : ℝ) := by exact_mod_cast hch_nat
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [hk1]
        linarith [congrArg (fun x => x * q ^ k * q) hchR]
      rw [hrat]
      have hfac_le : (((k + r + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q ≤ qm := by
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hdiff_pos : (0 : ℝ) < qm - q := by linarith
        have hk_ge : (r : ℝ) * q / (qm - q) ≤ ((k + 1 : ℕ) : ℝ) := by
          have hceil : (r : ℝ) * q / (qm - q) ≤ (Nat.ceil ((r : ℝ) * q / (qm - q)) : ℝ) :=
            Nat.le_ceil _
          have hK_le : (Nat.ceil ((r : ℝ) * q / (qm - q)) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil ((r : ℝ) * q / (qm - q)) ≤ k + 1)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hk_ge (le_of_lt hdiff_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hdiff_pos)] at hmul
        rw [div_mul_eq_mul_div, div_le_iff₀ hk1_pos]
        push_cast at hmul ⊢
        nlinarith
      exact mul_le_mul_of_nonneg_right hfac_le (by positivity)
    have htail : ∀ j : ℕ,
        (Nat.choose (K + j + r) r : ℝ) * q ^ (K + j) ≤
          ((Nat.choose (K + r) r : ℝ) * q ^ K) * qm ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          rw [show K + (j + 1) + r = ((K + j) + 1) + r by omega,
            show K + (j + 1) = (K + j) + 1 by omega, pow_succ]
          have h1 := hstep_ratio (K + j) (by omega)
          have h2 := mul_le_mul_of_nonneg_left ih (le_of_lt hqm_pos)
          calc (Nat.choose (K + j + 1 + r) r : ℝ) * q ^ (K + j + 1)
              ≤ qm * ((Nat.choose (K + j + r) r : ℝ) * q ^ (K + j)) := h1
            _ ≤ qm * (((Nat.choose (K + r) r : ℝ) * q ^ K) * qm ^ j) := h2
            _ = ((Nat.choose (K + r) r : ℝ) * q ^ K) * (qm ^ j * qm) := by ring
    have hsum_tail : Summable (fun j : ℕ => (Nat.choose (K + j + r) r : ℝ) * q ^ (K + j)) := by
      refine Summable.of_nonneg_of_le (fun j => by positivity) htail ?_
      exact (hasSum_geometric_of_lt_one (le_of_lt hqm_pos) hqm_lt).summable.mul_left _
    rw [← summable_nat_add_iff K]
    simpa [Nat.add_comm K] using hsum_tail

/-- **Exact Negative Binomial Power Series (`0`-BB):**
For every `r : ℕ` and `0 ≤ q < 1`,
`HasSum (fun k => C(k + r, r) * q ^ k) ((1 - q)⁻¹ ^ (r + 1))`. -/
theorem hasSum_choose_mul_pow :
    ∀ (r : ℕ) {q : ℝ}, 0 ≤ q → q < 1 →
      HasSum (fun k : ℕ => (Nat.choose (k + r) r : ℝ) * q ^ k) ((1 - q)⁻¹ ^ (r + 1))
  | 0, q, hq0, hq1 => by
      simpa using hasSum_geometric_of_lt_one hq0 hq1
  | r + 1, q, hq0, hq1 => by
      let a : ℕ → ℝ := fun k => (Nat.choose (k + (r + 1)) (r + 1) : ℝ) * q ^ k
      have ha_sum : Summable a := summable_choose_mul_pow (r + 1) hq0 hq1
      let L : ℝ := ∑' k, a k
      have hL : HasSum a L := ha_sum.hasSum
      have hshift : HasSum (fun k => a (k + 1)) (L - 1) := by
        have h1 := (hasSum_nat_add_iff (f := a) (g := L - 1) 1).mpr
        apply h1
        have ha0 : a 0 = 1 := by simp [a]
        simpa [Finset.sum_range_one, ha0] using hL
      have hmulq : HasSum (fun k => q * a k) (q * L) := hL.mul_left q
      have hsub : HasSum (fun k => a (k + 1) - q * a k) ((L - 1) - q * L) :=
        hshift.sub hmulq
      have hident : (fun k => a (k + 1) - q * a k) =
          (fun k => (Nat.choose ((k + 1) + r) r : ℝ) * q ^ (k + 1)) := by
        funext k
        dsimp only [a]
        rw [pow_succ]
        have hch : Nat.choose (k + 1 + (r + 1)) (r + 1) =
            Nat.choose (k + (r + 1)) (r + 1) + Nat.choose (k + 1 + r) r := by
          rw [show k + 1 + (r + 1) = (k + r + 1) + 1 by omega,
            show k + (r + 1) = k + r + 1 by omega,
            show k + 1 + r = k + r + 1 by omega, Nat.choose_succ_succ, add_comm]
        have hchR : (Nat.choose (k + 1 + (r + 1)) (r + 1) : ℝ) =
            (Nat.choose (k + (r + 1)) (r + 1) : ℝ) + (Nat.choose (k + 1 + r) r : ℝ) := by
          exact_mod_cast hch
        rw [hchR]
        ring
      rw [hident] at hsub
      have hprev : HasSum (fun k => (Nat.choose (k + r) r : ℝ) * q ^ k) ((1 - q) * L) := by
        have hback := (hasSum_nat_add_iff
          (f := fun k => (Nat.choose (k + r) r : ℝ) * q ^ k) (g := (L - 1) - q * L) 1).mp hsub
        have h0 : ∑ i ∈ Finset.range 1, (Nat.choose (i + r) r : ℝ) * q ^ i = 1 := by simp
        rw [h0] at hback
        have hval : (L - 1) - q * L + 1 = (1 - q) * L := by ring
        rw [hval] at hback
        exact hback
      have hih := hasSum_choose_mul_pow r hq0 hq1
      have heq : (1 - q) * L = (1 - q)⁻¹ ^ (r + 1) := hprev.unique hih
      have h1mq_ne : 1 - q ≠ 0 := by linarith
      have hL_eq : L = (1 - q)⁻¹ ^ (r + 2) := by
        rw [pow_succ]
        have hmul := congrArg (fun x => (1 - q)⁻¹ * x) heq
        rw [← mul_assoc, inv_mul_cancel₀ h1mq_ne, one_mul, mul_comm] at hmul
        exact hmul
      rw [hL_eq] at hL
      exact hL

/-- `negBinPMF r q` sums to `1` over `k : ℕ` whenever `1 ≤ r` and `0 ≤ q < 1`. -/
theorem hasSum_negBinPMF {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (negBinPMF r q) 1 := by
  have h1 := (hasSum_choose_mul_pow (r - 1) hq0 hq1).mul_right ((1 - q) ^ r)
  have h1mq_ne : 1 - q ≠ 0 := by linarith
  have hval : (1 - q)⁻¹ ^ (r - 1 + 1) * (1 - q) ^ r = 1 := by
    rw [Nat.sub_add_cancel hr, inv_pow, inv_mul_cancel₀ (pow_ne_zero r h1mq_ne)]
  rw [hval] at h1
  convert h1 using 1
  funext k
  unfold negBinPMF
  have hsub : k + r - 1 = k + (r - 1) := by omega
  rw [hsub]

/-- Exact mean of `NegBin(r, q)`: `∑_{k=0}^∞ k * negBinPMF r q k = r * q / (1 - q)`. -/
theorem hasSum_negBin_mean {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * negBinPMF r q k) ((r : ℝ) * q / (1 - q)) := by
  have h1 := (hasSum_negBinPMF (r := r + 1) (by omega) hq0 hq1).mul_left
    ((r : ℝ) * q / (1 - q))
  rw [mul_one] at h1
  have hshift := (hasSum_nat_add_iff
    (f := fun k : ℕ => (k : ℝ) * negBinPMF r q k) (g := (r : ℝ) * q / (1 - q)) 1).mp
  have hterm : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * negBinPMF r q (k + 1)) =
      fun k : ℕ => ((r : ℝ) * q / (1 - q)) * negBinPMF (r + 1) q k := by
    funext k
    unfold negBinPMF
    have hch_nat : (k + 1) * Nat.choose (k + 1 + r - 1) (r - 1) =
        r * Nat.choose (k + (r + 1) - 1) r := by
      have h1' : k + 1 + r - 1 = k + r := by omega
      have h2' : k + (r + 1) - 1 = k + r := by omega
      rw [h1', h2']
      have hmul := Nat.choose_succ_right_eq (k + r) (r - 1)
      have hsub : k + r - (r - 1) = k + 1 := by omega
      have hr_eq : r - 1 + 1 = r := by omega
      rw [hsub, hr_eq] at hmul
      linarith
    have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1 + r - 1) (r - 1) : ℝ) =
        (r : ℝ) * (Nat.choose (k + (r + 1) - 1) r : ℝ) := by exact_mod_cast hch_nat
    have h1mq_ne : 1 - q ≠ 0 := by linarith
    have hrr : r + 1 - 1 = r := by omega
    rw [hrr, pow_succ (1 - q) r, pow_succ q k]
    field_simp [h1mq_ne]
    calc ((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1 + r - 1) (r - 1) : ℝ) * q ^ k * q
        = (((k + 1 : ℕ) : ℝ) * (Nat.choose (k + 1 + r - 1) (r - 1) : ℝ)) * (q ^ k * q) := by ring
      _ = ((r : ℝ) * (Nat.choose (k + (r + 1) - 1) r : ℝ)) * (q ^ k * q) := by rw [hchR]
      _ = q ^ k * q * (r : ℝ) * (Nat.choose (k + (r + 1) - 1) r : ℝ) := by ring
  rw [hterm] at hshift
  have hres := hshift h1
  simpa [Finset.sum_range_one] using hres

/-- Exact second factorial moment of `NegBin(r, q)`:
`∑_{k=0}^∞ k * (k - 1) * negBinPMF r q k = r * (r + 1) * q ^ 2 / (1 - q) ^ 2`. -/
theorem hasSum_negBin_second_factorial {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * negBinPMF r q k)
      ((r : ℝ) * ((r : ℝ) + 1) * q ^ 2 / (1 - q) ^ 2) := by
  have h1 := (hasSum_negBinPMF (r := r + 2) (by omega) hq0 hq1).mul_left
    ((r : ℝ) * ((r : ℝ) + 1) * q ^ 2 / (1 - q) ^ 2)
  rw [mul_one] at h1
  have hshift := (hasSum_nat_add_iff
    (f := fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * negBinPMF r q k)
    (g := (r : ℝ) * ((r : ℝ) + 1) * q ^ 2 / (1 - q) ^ 2) 2).mp
  have hterm : (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * negBinPMF r q (k + 2)) =
      fun k : ℕ => ((r : ℝ) * ((r : ℝ) + 1) * q ^ 2 / (1 - q) ^ 2) * negBinPMF (r + 2) q k := by
    funext k
    unfold negBinPMF
    have hch1 : (k + 2) * Nat.choose (k + r + 1) (r - 1) = r * Nat.choose (k + r + 1) r := by
      have hmul := Nat.choose_succ_right_eq (k + r + 1) (r - 1)
      have hsub : k + r + 1 - (r - 1) = k + 2 := by omega
      have hr_eq : r - 1 + 1 = r := by omega
      rw [hsub, hr_eq] at hmul
      linarith
    have hch2 : (k + 1) * Nat.choose (k + r + 1) r = (r + 1) * Nat.choose (k + r + 1) (r + 1) := by
      have hmul := Nat.choose_succ_right_eq (k + r + 1) r
      have hsub : k + r + 1 - r = k + 1 := by omega
      rw [hsub] at hmul
      linarith
    have hch_nat : (k + 2) * (k + 1) * Nat.choose (k + 2 + r - 1) (r - 1) =
        r * (r + 1) * Nat.choose (k + (r + 2) - 1) (r + 2 - 1) := by
      have h1' : k + 2 + r - 1 = k + r + 1 := by omega
      have h2' : k + (r + 2) - 1 = k + r + 1 := by omega
      have h3' : r + 2 - 1 = r + 1 := by omega
      rw [h1', h2', h3']
      calc (k + 2) * (k + 1) * Nat.choose (k + r + 1) (r - 1)
          = (k + 1) * ((k + 2) * Nat.choose (k + r + 1) (r - 1)) := by ring
        _ = (k + 1) * (r * Nat.choose (k + r + 1) r) := by rw [hch1]
        _ = r * ((k + 1) * Nat.choose (k + r + 1) r) := by ring
        _ = r * ((r + 1) * Nat.choose (k + r + 1) (r + 1)) := by rw [hch2]
        _ = r * (r + 1) * Nat.choose (k + r + 1) (r + 1) := by ring
    have hchR : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
        (Nat.choose (k + 2 + r - 1) (r - 1) : ℝ) =
        (r : ℝ) * ((r : ℝ) + 1) * (Nat.choose (k + (r + 2) - 1) (r + 2 - 1) : ℝ) := by
      have hnatR : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (Nat.choose (k + 2 + r - 1) (r - 1) : ℝ) =
          (r : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.choose (k + (r + 2) - 1) (r + 2 - 1) : ℝ) := by
        exact_mod_cast hch_nat
      push_cast at hnatR ⊢
      linarith
    have h1mq_ne : 1 - q ≠ 0 := by linarith
    have hp1 : (1 - q) ^ (r + 2) = (1 - q) ^ r * (1 - q) ^ 2 := by rw [pow_add]
    have hp2 : q ^ (k + 2) = q ^ k * q ^ 2 := by rw [pow_add]
    rw [hp1, hp2]
    field_simp [h1mq_ne]
    calc ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            (Nat.choose (k + 2 + r - 1) (r - 1) : ℝ) * q ^ k * q ^ 2
        = (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            (Nat.choose (k + 2 + r - 1) (r - 1) : ℝ)) * (q ^ k * q ^ 2) := by ring
      _ = ((r : ℝ) * ((r : ℝ) + 1) * (Nat.choose (k + (r + 2) - 1) (r + 2 - 1) : ℝ)) *
            (q ^ k * q ^ 2) := by rw [hchR]
      _ = q ^ k * q ^ 2 * (r : ℝ) * ((r : ℝ) + 1) *
            (Nat.choose (k + (r + 2) - 1) (r + 2 - 1) : ℝ) := by ring
  rw [hterm] at hshift
  have hres := hshift h1
  have hsum2 : ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * negBinPMF r q i = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum2, add_zero] at hres
  exact hres

/-- Exact variance of `NegBin(r, q)`:
`∑_{k=0}^∞ (k - μ) ^ 2 * negBinPMF r q k = r * q / (1 - q) ^ 2`, where `μ = r * q / (1 - q)`. -/
theorem hasSum_negBin_var {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) - (r : ℝ) * q / (1 - q)) ^ 2 * negBinPMF r q k)
      ((r : ℝ) * q / (1 - q) ^ 2) := by
  let μ : ℝ := (r : ℝ) * q / (1 - q)
  have h0 := (hasSum_negBinPMF hr hq0 hq1).mul_left (μ ^ 2)
  have h1 := (hasSum_negBin_mean hr hq0 hq1).mul_left (1 - 2 * μ)
  have h2 := hasSum_negBin_second_factorial hr hq0 hq1
  have hcomb := (h2.add h1).add h0
  have hfun : (fun k : ℕ => ((k : ℝ) * ((k : ℝ) - 1) * negBinPMF r q k +
        (1 - 2 * μ) * ((k : ℝ) * negBinPMF r q k)) + μ ^ 2 * negBinPMF r q k) =
      fun k : ℕ => ((k : ℝ) - μ) ^ 2 * negBinPMF r q k := by
    funext k; ring
  have hval : (r : ℝ) * ((r : ℝ) + 1) * q ^ 2 / (1 - q) ^ 2 +
      (1 - 2 * μ) * ((r : ℝ) * q / (1 - q)) + μ ^ 2 * 1 =
      (r : ℝ) * q / (1 - q) ^ 2 := by
    have h1mq_ne : 1 - q ≠ 0 := by linarith
    dsimp only [μ]
    field_simp [h1mq_ne]
    ring
  rw [hfun, hval] at hcomb
  exact hcomb

-- Finite indicator sum has exact `HasSum` equal to the finite sum over `I`.
private theorem hasSum_ite_finset (I : Finset ℕ) (f : ℕ → ℝ) :
    HasSum (fun k : ℕ => if k ∈ I then f k else 0) (∑ k ∈ I, f k) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsgl : HasSum (fun k : ℕ => if k = a then f k else 0) (f a) := by
        convert hasSum_ite_eq a (f a) using 1
        funext k
        by_cases h : k = a
        · subst h; simp
        · simp [h]
      have hadd := hsgl.add ih
      convert hadd using 1
      funext k
      by_cases hka : k = a
      · subst hka; simp [ha]
      · simp [hka]

/-- **Chebyshev Concentration on a Finite Window for `NegBin(r, q)`:**
For any finite set `I : Finset ℕ` and `D > 0` such that `D ≤ |k - μ|` for every `k ∉ I`,
`1 - σ² / D² ≤ ∑ k ∈ I, negBinPMF r q k`. -/
theorem negBin_chebyshev_finset {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (I : Finset ℕ) {D : ℝ} (hD : 0 < D)
    (hsep : ∀ k : ℕ, k ∉ I → D ≤ |(k : ℝ) - (r : ℝ) * q / (1 - q)|) :
    1 - ((r : ℝ) * q / (1 - q) ^ 2) / D ^ 2 ≤ ∑ k ∈ I, negBinPMF r q k := by
  let μ : ℝ := (r : ℝ) * q / (1 - q)
  let σ2 : ℝ := (r : ℝ) * q / (1 - q) ^ 2
  have hP := hasSum_negBinPMF hr hq0 hq1
  have hV := hasSum_negBin_var hr hq0 hq1
  have hfin : HasSum (fun k : ℕ => if k ∈ I then negBinPMF r q k else 0)
      (∑ k ∈ I, negBinPMF r q k) := hasSum_ite_finset I (negBinPMF r q)
  have htail : HasSum (fun k : ℕ => negBinPMF r q k - if k ∈ I then negBinPMF r q k else 0)
      (1 - ∑ k ∈ I, negBinPMF r q k) := hP.sub hfin
  have htailD := htail.mul_left (D ^ 2)
  have hpw : ∀ k : ℕ,
      D ^ 2 * (negBinPMF r q k - if k ∈ I then negBinPMF r q k else 0) ≤
        ((k : ℝ) - μ) ^ 2 * negBinPMF r q k := by
    intro k
    by_cases hk : k ∈ I
    · rw [ite_eq_left hk, sub_self, mul_zero]
      exact mul_nonneg (sq_nonneg _) (negBinPMF_nonneg r hq0 (le_of_lt hq1) k)
    · rw [ite_eq_right hk, sub_zero]
      have hge := hsep k hk
      have hsq : D ^ 2 ≤ ((k : ℝ) - μ) ^ 2 := by
        rw [← sq_abs ((k : ℝ) - μ)]
        exact pow_le_pow_left₀ (le_of_lt hD) hge 2
      exact mul_le_mul_of_nonneg_right hsq (negBinPMF_nonneg r hq0 (le_of_lt hq1) k)
  have hle : D ^ 2 * (1 - ∑ k ∈ I, negBinPMF r q k) ≤ σ2 :=
    hasSum_le hpw htailD hV
  have hD2 : 0 < D ^ 2 := by positivity
  have hdiv : 1 - ∑ k ∈ I, negBinPMF r q k ≤ σ2 / D ^ 2 :=
    (le_div_iff₀' hD2).mpr hle
  linarith

/-! ## Section 2: Unimodality, 2-Block Weierstrass Product, & Zero-Black-Box `Lemma 3.3` -/

/-- Pure finite Weierstrass product inequality: if `0 ≤ x i ≤ 1` for all `i ∈ s`, then
`1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i)`. -/
theorem prod_one_sub_ge_one_sub_sum {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ x a := h0 a (Finset.mem_insert_self a t)
      have ha1 : x a ≤ 1 := h1 a (Finset.mem_insert_self a t)
      have ht := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      have h1ma : 0 ≤ 1 - x a := by linarith
      have hmul : (1 - x a) * (1 - ∑ i ∈ t, x i) ≤ (1 - x a) * ∏ i ∈ t, (1 - x i) :=
        mul_le_mul_of_nonneg_left ht h1ma
      have hsum_nn : 0 ≤ ∑ i ∈ t, x i :=
        Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hprod_nn : 0 ≤ x a * ∑ i ∈ t, x i := mul_nonneg ha0 hsum_nn
      linarith

/-- Mode index `k* = ⌊(r - 1) q / (1 - q)⌋` of `negBinPMF r q`. -/
noncomputable def negBinMode (r : ℕ) (q : ℝ) : ℕ :=
  Nat.floor (((r - 1 : ℕ) : ℝ) * q / (1 - q))

/-- `negBinPMF r q` is non-decreasing for `k ≤ negBinMode r q`. -/
theorem negBinPMF_le_succ_of_lt_mode {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {k : ℕ} (hk : k < negBinMode r q) :
    negBinPMF r q k ≤ negBinPMF r q (k + 1) := by
  rw [negBinPMF_succ_ratio hr q k]
  have h1mq : 0 < 1 - q := by linarith
  have hk1_le : k + 1 ≤ negBinMode r q := hk
  have hfloor_le : ((k + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * q / (1 - q) := by
    have hfl := Nat.floor_le (a := ((r - 1 : ℕ) : ℝ) * q / (1 - q)) (by positivity)
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ (negBinMode r q : ℝ) := by exact_mod_cast hk1_le
    exact le_trans hcast hfl
  have hrat_ge : 1 ≤ (((k + r : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q := by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, one_le_div hk1_pos]
    have hmul := (le_div_iff₀ h1mq).mp hfloor_le
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      have : (r - 1) + 1 = r := Nat.sub_add_cancel hr
      have hR : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast this
      linarith
    rw [hr1] at hmul
    push_cast at hmul ⊢
    nlinarith
  have hnn := negBinPMF_nonneg r hq0 (le_of_lt hq1) k
  nlinarith

/-- `negBinPMF r q` is non-increasing for `k ≥ negBinMode r q`. -/
theorem negBinPMF_succ_le_of_ge_mode {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {k : ℕ} (hk : negBinMode r q ≤ k) :
    negBinPMF r q (k + 1) ≤ negBinPMF r q k := by
  rw [negBinPMF_succ_ratio hr q k]
  have h1mq : 0 < 1 - q := by linarith
  have hlt_floor : ((r - 1 : ℕ) : ℝ) * q / (1 - q) < ((k + 1 : ℕ) : ℝ) := by
    have hfl := Nat.lt_floor_add_one (((r - 1 : ℕ) : ℝ) * q / (1 - q))
    have hcast : (negBinMode r q : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
      push_cast; exact_mod_cast (by omega : negBinMode r q + 1 ≤ k + 1)
    exact lt_of_lt_of_le hfl hcast
  have hrat_le : (((k + r : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * q ≤ 1 := by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_one hk1_pos]
    have hmul := (div_lt_iff₀ h1mq).mp hlt_floor
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      have : (r - 1) + 1 = r := Nat.sub_add_cancel hr
      have hR : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast this
      linarith
    rw [hr1] at hmul
    push_cast at hmul ⊢
    nlinarith
  have hnn := negBinPMF_nonneg r hq0 (le_of_lt hq1) k
  nlinarith

/-- Monotonicity left of mode: `a ≤ b ≤ negBinMode r q → negBinPMF r q a ≤ negBinPMF r q b`. -/
theorem negBinPMF_mono_left {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ negBinMode r q) :
    negBinPMF r q a ≤ negBinPMF r q b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := negBinPMF_le_succ_of_lt_mode hr hq0 hq1 (k := a + d) (by omega)
      rw [show a + (d + 1) = (a + d) + 1 by omega]
      exact le_trans h1 h2

/-- Antitonicity right of mode: `negBinMode r q ≤ a ≤ b → negBinPMF r q b ≤ negBinPMF r q a`. -/
theorem negBinPMF_anti_right {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {a b : ℕ} (ha : negBinMode r q ≤ a) (hab : a ≤ b) :
    negBinPMF r q b ≤ negBinPMF r q a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 := ih (by omega)
      have h2 := negBinPMF_succ_le_of_ge_mode hr hq0 hq1 (k := a + d) (by omega)
      rw [show a + (d + 1) = (a + d) + 1 by omega]
      exact le_trans h2 h1

/-- Global maximality of `negBinMode r q`: `∀ k, negBinPMF r q k ≤ negBinPMF r q (negBinMode r q)`. -/
theorem negBinPMF_le_mode {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    negBinPMF r q k ≤ negBinPMF r q (negBinMode r q) := by
  rcases le_total k (negBinMode r q) with hle | hge
  · exact negBinPMF_mono_left hr hq0 hq1 hle le_rfl
  · exact negBinPMF_anti_right hr hq0 hq1 le_rfl hge

-- Product of consecutive right-step ratios from `k0` to `k0 + M`.
private theorem negBinPMF_right_prod {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (k0 : ℕ) :
    ∀ M : ℕ,
      negBinPMF r q (k0 + M) =
        negBinPMF r q k0 *
          ∏ j ∈ Finset.range M, ((((k0 + j + r : ℕ) : ℝ) / ((k0 + j + 1 : ℕ) : ℝ)) * q)
  | 0 => by simp
  | M + 1 => by
      rw [show k0 + (M + 1) = (k0 + M) + 1 by omega, negBinPMF_succ_ratio hr q (k0 + M),
        negBinPMF_right_prod hr k0 M, Finset.prod_range_succ]
      ring

-- Product of consecutive left-step ratios from `k0` down to `k0 - M` (for `M ≤ k0`).
private theorem negBinPMF_left_prod {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq0 : 0 < q) (k0 : ℕ) :
    ∀ M : ℕ, M ≤ k0 →
      negBinPMF r q (k0 - M) =
        negBinPMF r q k0 *
          ∏ j ∈ Finset.range M, (((k0 - j : ℕ) : ℝ) / ((((k0 - j - 1 + r : ℕ) : ℝ) * q)))
  | 0, _ => by simp
  | M + 1, hM => by
      have hstep := negBinPMF_succ_ratio hr q (k0 - (M + 1))
      have hsub_succ : k0 - (M + 1) + 1 = k0 - M := by omega
      rw [hsub_succ] at hstep
      have hnum_pos : (0 : ℝ) < (((k0 - (M + 1) + r : ℕ) : ℝ) * q) := by
        have hpos : 0 < k0 - (M + 1) + r := by omega
        exact mul_pos (by exact_mod_cast hpos) hq0
      have hden_pos : (0 : ℝ) < ((k0 - M : ℕ) : ℝ) := by
        have hpos : 0 < k0 - M := by omega
        exact_mod_cast hpos
      have hinv : negBinPMF r q (k0 - (M + 1)) =
          negBinPMF r q (k0 - M) *
            (((k0 - M : ℕ) : ℝ) / ((((k0 - M - 1 + r : ℕ) : ℝ) * q))) := by
        have heq_sub : k0 - (M + 1) = k0 - M - 1 := by omega
        rw [heq_sub] at hstep ⊢
        field_simp [ne_of_gt hnum_pos, ne_of_gt hden_pos] at hstep ⊢
        linarith
      rw [hinv, negBinPMF_left_prod hr hq0 k0 M (by omega), Finset.prod_range_succ]
      ring

-- Sum of `1 + ... + m` in `ℝ`: `∑ j ∈ range m, ((j + 1 : ℕ) : ℝ) = m * (m + 1) / 2`.
private theorem sum_range_succ_real :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_succ_real m]
      push_cast
      ring

-- Nonnegative finite product monotonicity on `ℝ`.
private theorem prod_le_prod_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hale : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have ht0 : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have htle : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hale htle ht0 (le_trans ha0 hale)

-- Standalone 2-block Weierstrass product bound on `range (n ^ 6)` with clean local context.
private theorem negBin_two_block_prod_lb (n : ℕ) (hn : 10 ^ 10 ≤ n) (D : ℝ)
    (hD_ge : (9999 / 10000 : ℝ) * (n : ℝ) ^ 12 ≤ D) :
    (874 / 1000 : ℝ) * (624 / 1000 : ℝ) ≤
      ∏ j ∈ Finset.range (n ^ 6), (1 - ((j + 1 : ℕ) : ℝ) / D) := by
  let H := n ^ 6
  let b1 : ℕ := H / 2
  have hb1_le : b1 ≤ H := Nat.div_le_self H 2
  have h2b1_le : 2 * b1 ≤ H := Nat.mul_div_le H 2
  have hH_le_2b1 : H ≤ 2 * b1 + 1 := by omega
  have hnR : (10 ^ 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH_eq : (H : ℝ) = (n : ℝ) ^ 6 := by dsimp [H]; push_cast; rfl
  have hn6_ge : (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ 6 := by
    calc (10 ^ 6 : ℝ) ≤ (n : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : ((n : ℝ) ^ 6) ^ 2 = (n : ℝ) ^ 12 := by ring
  have hn12_ge_mul : (10 ^ 6 : ℝ) * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 12 := by
    nlinarith [hn6_ge, hsq]
  have hD_pos : 0 < D := by nlinarith [hn6_ge, hn12_ge_mul]
  have hunion : Finset.range b1 ∪ Finset.Ico b1 H = Finset.range H := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range b1) (Finset.Ico b1 H) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range] at hj1
    simp only [Finset.mem_Ico] at hj2
    omega
  have hx0 : ∀ j ∈ Finset.range H, 0 ≤ ((j + 1 : ℕ) : ℝ) / D := fun j _ => by positivity
  have hx1 : ∀ j ∈ Finset.range H, ((j + 1 : ℕ) : ℝ) / D ≤ 1 := fun j hj => by
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    rw [div_le_one hD_pos]
    linarith
  have hp1 : 1 - ∑ j ∈ Finset.range b1, ((j + 1 : ℕ) : ℝ) / D ≤
      ∏ j ∈ Finset.range b1, (1 - ((j + 1 : ℕ) : ℝ) / D) :=
    prod_one_sub_ge_one_sub_sum _ _
      (fun j hj => hx0 j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hb1_le)))
      (fun j hj => hx1 j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hb1_le)))
  have hp2 : 1 - ∑ j ∈ Finset.Ico b1 H, ((j + 1 : ℕ) : ℝ) / D ≤
      ∏ j ∈ Finset.Ico b1 H, (1 - ((j + 1 : ℕ) : ℝ) / D) :=
    prod_one_sub_ge_one_sub_sum _ _
      (fun j hj => hx0 j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2))
      (fun j hj => hx1 j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2))
  have hb1_le_half : (b1 : ℝ) ≤ (n : ℝ) ^ 6 / 2 := by
    have h' : ((2 * b1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast h2b1_le
    push_cast at h'
    linarith
  have hb1_ge_half : (n : ℝ) ^ 6 / 2 - 1 ≤ (b1 : ℝ) := by
    have h' : (H : ℝ) ≤ ((2 * b1 + 1 : ℕ) : ℝ) := by exact_mod_cast hH_le_2b1
    push_cast at h'
    linarith
  have hsum_b1 : ∑ j ∈ Finset.range b1, ((j + 1 : ℕ) : ℝ) / D ≤ 126 / 1000 := by
    rw [← Finset.sum_div, sum_range_succ_real, div_le_iff₀ hD_pos]
    have hquad : (b1 : ℝ) * ((b1 : ℝ) + 1) ≤ ((n : ℝ) ^ 6 / 2) * ((n : ℝ) ^ 6 / 2 + 1) :=
      mul_le_mul hb1_le_half (by linarith) (by positivity) (by positivity)
    have hexp : ((n : ℝ) ^ 6 / 2) * ((n : ℝ) ^ 6 / 2 + 1) =
        (1 / 4 : ℝ) * (n : ℝ) ^ 12 + (1 / 2 : ℝ) * (n : ℝ) ^ 6 := by
      rw [← hsq]; ring
    linarith
  have hsum_b2 : ∑ j ∈ Finset.Ico b1 H, ((j + 1 : ℕ) : ℝ) / D ≤ 376 / 1000 := by
    have hsplit_sum : ∑ j ∈ Finset.range b1, ((j + 1 : ℕ) : ℝ) +
        ∑ j ∈ Finset.Ico b1 H, ((j + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.range H, ((j + 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [← Finset.sum_div, div_le_iff₀ hD_pos]
    have hdiff : ∑ j ∈ Finset.Ico b1 H, ((j + 1 : ℕ) : ℝ) =
        (H : ℝ) * ((H : ℝ) + 1) / 2 - (b1 : ℝ) * ((b1 : ℝ) + 1) / 2 := by
      linarith [sum_range_succ_real H, sum_range_succ_real b1]
    rw [hdiff, hH_eq]
    have hquad_lo : ((n : ℝ) ^ 6 / 2 - 1) * ((n : ℝ) ^ 6 / 2) ≤ (b1 : ℝ) * ((b1 : ℝ) + 1) :=
      mul_le_mul hb1_ge_half (by linarith) (by linarith) (by positivity)
    have hexp1 : (n : ℝ) ^ 6 * ((n : ℝ) ^ 6 + 1) = (n : ℝ) ^ 12 + (n : ℝ) ^ 6 := by
      rw [← hsq]; ring
    have hexp2 : ((n : ℝ) ^ 6 / 2 - 1) * ((n : ℝ) ^ 6 / 2) =
        (1 / 4 : ℝ) * (n : ℝ) ^ 12 - (1 / 2 : ℝ) * (n : ℝ) ^ 6 := by
      rw [← hsq]; ring
    linarith
  have h1 : (874 / 1000 : ℝ) ≤ ∏ j ∈ Finset.range b1, (1 - ((j + 1 : ℕ) : ℝ) / D) := by linarith
  have h2 : (624 / 1000 : ℝ) ≤ ∏ j ∈ Finset.Ico b1 H, (1 - ((j + 1 : ℕ) : ℝ) / D) := by linarith
  change _ ≤ ∏ j ∈ Finset.range H, _
  rw [← hunion, Finset.prod_union hdisj]
  nlinarith

-- Right-step ratio lower bound from mode `k* = negBinMode R q`.
private theorem negBin_right_step_lb {R : ℕ} (hR : 1 ≤ R) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (j : ℕ) :
    let kStar := negBinMode R q
    1 - ((j + 1 : ℕ) : ℝ) / ((kStar + 1 : ℕ) : ℝ) ≤
      (((kStar + j + R : ℕ) : ℝ) / ((kStar + j + 1 : ℕ) : ℝ)) * q := by
  intro kStar
  have h1mq_pos : 0 < 1 - q := by linarith
  have hfl : (kStar : ℝ) ≤ ((R - 1 : ℕ) : ℝ) * q / (1 - q) :=
    Nat.floor_le (a := ((R - 1 : ℕ) : ℝ) * q / (1 - q)) (by positivity)
  have hmul := (le_div_iff₀ h1mq_pos).mp hfl
  have hr1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    have : (R - 1) + 1 = R := Nat.sub_add_cancel hR
    have h' : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by exact_mod_cast this
    linarith
  rw [hr1] at hmul
  have hnum : ((kStar + j + 1 : ℕ) : ℝ) - ((kStar + j + R : ℕ) : ℝ) * q ≤
      ((j + 1 : ℕ) : ℝ) := by
    push_cast
    have hid : ((kStar : ℝ) + (j : ℝ) + 1) - ((kStar : ℝ) + (j : ℝ) + (R : ℝ)) * q =
        ((kStar : ℝ) * (1 - q) - ((R : ℝ) - 1) * q) + ((j : ℝ) + 1) - ((j : ℝ) + 1) * q := by ring
    have hq_nn : (0 : ℝ) ≤ ((j : ℝ) + 1) * q := by positivity
    linarith
  have hden_le : ((kStar + 1 : ℕ) : ℝ) ≤ ((kStar + j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : kStar + 1 ≤ kStar + j + 1)
  have hstep1 : 1 - (((kStar + j + R : ℕ) : ℝ) / ((kStar + j + 1 : ℕ) : ℝ)) * q ≤
      ((j + 1 : ℕ) : ℝ) / ((kStar + j + 1 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, one_sub_div (by positivity)]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hstep2 : ((j + 1 : ℕ) : ℝ) / ((kStar + j + 1 : ℕ) : ℝ) ≤
      ((j + 1 : ℕ) : ℝ) / ((kStar + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  linarith

-- Left-step ratio lower bound from mode `k* = negBinMode R q`.
private theorem negBin_left_step_lb {R : ℕ} (hR : 1 ≤ R) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {j : ℕ} (hjk : j + 1 ≤ negBinMode R q) :
    let kStar := negBinMode R q
    1 - ((j + 1 : ℕ) : ℝ) / ((R : ℝ) * q / (1 - q)) ≤
      ((kStar - j : ℕ) : ℝ) / (((kStar - j - 1 + R : ℕ) : ℝ) * q) := by
  intro kStar
  have h1mq_pos : 0 < 1 - q := by linarith
  have hfl : ((R - 1 : ℕ) : ℝ) * q / (1 - q) < (kStar : ℝ) + 1 :=
    Nat.lt_floor_add_one (((R - 1 : ℕ) : ℝ) * q / (1 - q))
  have hmul := (div_lt_iff₀ h1mq_pos).mp hfl
  have hr1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
    have : (R - 1) + 1 = R := Nat.sub_add_cancel hR
    have h' : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by exact_mod_cast this
    linarith
  rw [hr1] at hmul
  have hden_pos' : (0 : ℝ) < ((kStar - j - 1 + R : ℕ) : ℝ) * q := by
    have hpos : 0 < kStar - j - 1 + R := by omega
    exact mul_pos (by exact_mod_cast hpos) hq0
  have hden_ge : (R : ℝ) * q ≤ ((kStar - j - 1 + R : ℕ) : ℝ) * q := by
    have hle : R ≤ kStar - j - 1 + R := Nat.le_add_left R _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hq0)
  have hnum : ((kStar - j - 1 + R : ℕ) : ℝ) * q - ((kStar - j : ℕ) : ℝ) ≤
      ((j + 1 : ℕ) : ℝ) * (1 - q) := by
    have hc1 : ((kStar - j - 1 + R : ℕ) : ℝ) = (kStar : ℝ) - (j : ℝ) - 1 + (R : ℝ) := by
      have : kStar - j - 1 + (j + 1) = kStar := by omega
      have h' : ((kStar - j - 1 : ℕ) : ℝ) + ((j : ℝ) + 1) = (kStar : ℝ) := by exact_mod_cast this
      push_cast; linarith
    have hc2 : ((kStar - j : ℕ) : ℝ) = (kStar : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hc1, hc2]
    push_cast
    have hid : ((kStar : ℝ) - (j : ℝ) - 1 + (R : ℝ)) * q - ((kStar : ℝ) - (j : ℝ)) =
        (((R : ℝ) - 1) * q - ((kStar : ℝ) + 1) * (1 - q)) + (1 - q) + (j : ℝ) * (1 - q) := by ring
    linarith
  have hstep1 : 1 - ((kStar - j : ℕ) : ℝ) / (((kStar - j - 1 + R : ℕ) : ℝ) * q) ≤
      (((j + 1 : ℕ) : ℝ) * (1 - q)) / (((kStar - j - 1 + R : ℕ) : ℝ) * q) := by
    rw [one_sub_div (ne_of_gt hden_pos')]
    exact div_le_div_of_nonneg_right hnum (le_of_lt hden_pos')
  have hstep2 : (((j + 1 : ℕ) : ℝ) * (1 - q)) / (((kStar - j - 1 + R : ℕ) : ℝ) * q) ≤
      (((j + 1 : ℕ) : ℝ) * (1 - q)) / ((R : ℝ) * q) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  have hstep3 : (((j + 1 : ℕ) : ℝ) * (1 - q)) / ((R : ℝ) * q) =
      ((j + 1 : ℕ) : ℝ) / ((R : ℝ) * q / (1 - q)) := by
    have hRq_ne : (R : ℝ) * q ≠ 0 := by positivity
    field_simp [hRq_ne, ne_of_gt h1mq_pos]
  linarith

-- Pure rational scaling: `(204/1000)/(2H+1) ≤ (874/1000)*(624/1000)*((749/1000)/(4H+1))`.
private theorem cover_const_le_product (H : ℕ) :
    ((204 : ℝ) / 1000) / ((2 * H + 1 : ℕ) : ℝ) ≤
      (874 / 1000 : ℝ) * (624 / 1000 : ℝ) * ((749 / 1000 : ℝ) / ((4 * H + 1 : ℕ) : ℝ)) := by
  have h1 : (0 : ℝ) < ((2 * H + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((4 * H + 1 : ℕ) : ℝ) := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
  push_cast
  linarith

-- Chebyshev mode lower bound: `negBinPMF (n^14) q kStar ≥ (749 / 1000) / (4 * n^6 + 1)`.
private theorem negBin_cheb_mode_lb (n : ℕ) (hn : 10 ^ 10 ≤ n) (p_small : ℝ)
    (hp_ge : 1 - 1 / (n : ℝ) ^ 16 ≤ p_small) (hp_le : p_small ≤ 1) :
    let R := n ^ 14
    let H := n ^ 6
    let q := p_small / (n : ℝ) ^ 2
    let kStar := negBinMode R q
    2 * H ≤ kStar ∧
      (749 / 1000 : ℝ) / ((4 * H + 1 : ℕ) : ℝ) ≤ negBinPMF R q kStar := by
  intro R H q kStar
  have hnR : (10 ^ 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hR_ge : 1 ≤ R := Nat.one_le_pow 14 n (by omega)
  have hn2_ge : (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (10 ^ 6 : ℝ) ≤ (n : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hn6_ge : (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ 6 := by
    calc (10 ^ 6 : ℝ) ≤ (n : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : ((n : ℝ) ^ 6) ^ 2 = (n : ℝ) ^ 12 := by ring
  have hn12_ge_mul : (10 ^ 6 : ℝ) * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 12 := by nlinarith [hn6_ge, hsq]
  have hn16_ge : (2 : ℝ) ≤ (n : ℝ) ^ 16 := by
    calc (2 : ℝ) ≤ (n : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
  have hp_pos : (1 / 2 : ℝ) ≤ p_small := by
    have hinv : (1 : ℝ) / (n : ℝ) ^ 16 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hq_pos : 0 < q := div_pos (by linarith) (by positivity)
  have hq_le_n2 : q ≤ 1 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hp_le (by positivity)
  have hq_lt_tiny : q ≤ 1 / 10 ^ 6 := by
    have : 1 / (n : ℝ) ^ 2 ≤ 1 / 10 ^ 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hq_lt1 : q < 1 := by linarith
  have h1mq_ge : (1 - 1 / 10 ^ 6 : ℝ) ≤ 1 - q := by linarith
  have h1mq_pos : (0 : ℝ) < 1 - q := by linarith
  let μ : ℝ := (R : ℝ) * q / (1 - q)
  let σ2 : ℝ := (R : ℝ) * q / (1 - q) ^ 2
  have hRq_eq : (R : ℝ) * q = (n : ℝ) ^ 12 * p_small := by
    dsimp only [R, q]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    push_cast; field_simp [hne]
  have hRq_ge : (n : ℝ) ^ 12 - 1 ≤ (R : ℝ) * q := by
    rw [hRq_eq]
    have h1 : (n : ℝ) ^ 12 * (1 - 1 / (n : ℝ) ^ 16) ≤ (n : ℝ) ^ 12 * p_small :=
      mul_le_mul_of_nonneg_left hp_ge (by positivity)
    rw [mul_sub, mul_one] at h1
    have h2 : (n : ℝ) ^ 12 * (1 / (n : ℝ) ^ 16) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      have : (n : ℝ) ^ 12 * 1 ≤ (n : ℝ) ^ 12 * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
      linarith [show (n : ℝ) ^ 12 * (n : ℝ) ^ 4 = (n : ℝ) ^ 16 by ring]
    linarith
  have hRq_le : (R : ℝ) * q ≤ (n : ℝ) ^ 12 := by
    rw [hRq_eq]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 12 by positivity]
  have hμ_ge : (n : ℝ) ^ 12 - 1 ≤ μ := by
    dsimp only [μ]
    have h1 : (R : ℝ) * q ≤ (R : ℝ) * q / (1 - q) :=
      le_div_iff₀ h1mq_pos |>.mpr (by nlinarith [show (0 : ℝ) ≤ (R : ℝ) * q by positivity])
    linarith
  have hkStar_le_μ : (kStar : ℝ) ≤ μ := by
    have hfl := Nat.floor_le (a := ((R - 1 : ℕ) : ℝ) * q / (1 - q)) (by positivity)
    have hr1 : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
    exact le_trans hfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr1 (le_of_lt hq_pos)) (le_of_lt h1mq_pos))
  have hμ_le_kStar_add2 : μ ≤ (kStar : ℝ) + 2 := by
    have hfl : ((R - 1 : ℕ) : ℝ) * q / (1 - q) < (kStar : ℝ) + 1 :=
      Nat.lt_floor_add_one (((R - 1 : ℕ) : ℝ) * q / (1 - q))
    have hr1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      have : (R - 1) + 1 = R := Nat.sub_add_cancel hR_ge
      have h' : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by exact_mod_cast this
      linarith
    have hq_div : q / (1 - q) ≤ 1 := by rw [div_le_one h1mq_pos]; linarith
    have heq : μ = ((R - 1 : ℕ) : ℝ) * q / (1 - q) + q / (1 - q) := by
      dsimp only [μ]; rw [hr1]; ring
    linarith
  have hH_eq : (H : ℝ) = (n : ℝ) ^ 6 := by dsimp [H]; push_cast; rfl
  have h2H_le_kStar : 2 * H ≤ kStar := by
    have hR' : ((2 * H : ℕ) : ℝ) ≤ (kStar : ℝ) := by
      push_cast; linarith [hn6_ge, hn12_ge_mul]
    exact_mod_cast hR'
  refine ⟨h2H_le_kStar, ?_⟩
  let I := Finset.Icc (kStar - 2 * H) (kStar + 2 * H)
  have hD_pos : (0 : ℝ) < (2 * (H : ℝ) - 2) := by linarith
  have hsep : ∀ k : ℕ, k ∉ I → 2 * (H : ℝ) - 2 ≤ |(k : ℝ) - μ| := by
    intro k hk
    simp only [I, Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hlt | hgt
    · have hk_le : (k : ℝ) + 1 ≤ ((kStar - 2 * H : ℕ) : ℝ) := by exact_mod_cast hlt
      have hsub_cast : ((kStar - 2 * H : ℕ) : ℝ) = (kStar : ℝ) - 2 * (H : ℝ) := by
        rw [Nat.cast_sub h2H_le_kStar]; push_cast; rfl
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hk_ge : ((kStar + 2 * H : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      push_cast at hk_ge
      rw [abs_of_nonneg (by linarith)]; linarith
  have hc := negBin_chebyshev_finset hR_ge (le_of_lt hq_pos) hq_lt1 I hD_pos hsep
  have hσ2_le : σ2 ≤ (10001 / 10000 : ℝ) * (n : ℝ) ^ 12 := by
    dsimp only [σ2]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (10000 : ℝ) ≤ 10001 * (1 - 1 / 10 ^ 6) ^ 2 := by norm_num
    have hsq1 : (1 - 1 / 10 ^ 6 : ℝ) ^ 2 ≤ (1 - q) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1mq_ge 2
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 12 by positivity]
  have hD2_ge : (3999 / 1000 : ℝ) * (n : ℝ) ^ 12 ≤ (2 * (H : ℝ) - 2) ^ 2 := by
    rw [hH_eq]
    have hexp : (2 * (n : ℝ) ^ 6 - 2) ^ 2 = 4 * (n : ℝ) ^ 12 - 8 * (n : ℝ) ^ 6 + 4 := by
      rw [← hsq]; ring
    rw [hexp]; linarith [hn12_ge_mul]
  have hratio : σ2 / (2 * (H : ℝ) - 2) ^ 2 ≤ 251 / 1000 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 12 by positivity]
  have hcheb : (749 / 1000 : ℝ) ≤ ∑ k ∈ I, negBinPMF R q k := by linarith
  have hsum_le : ∑ k ∈ I, negBinPMF R q k ≤ (I.card : ℝ) * negBinPMF R q kStar := by
    calc ∑ k ∈ I, negBinPMF R q k
        ≤ ∑ _k ∈ I, negBinPMF R q kStar :=
            Finset.sum_le_sum fun k _ => negBinPMF_le_mode hR_ge (le_of_lt hq_pos) hq_lt1 k
      _ = (I.card : ℝ) * negBinPMF R q kStar := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : I.card = 4 * H + 1 := by dsimp only [I]; rw [Nat.card_Icc]; omega
  rw [hcard] at hsum_le
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Zero-Black-Box 2-Block Weierstrass Lower Bound for `NegBin(n¹⁴, p_small / n²)`:**
For `n ≥ 10¹⁰`, `1 - n⁻¹⁶ ≤ p_small ≤ 1`, `q = p_small / n²`, `k* = negBinMode (n¹⁴) q`, and
`H = n⁶`:
1. `H ≤ k*` and `k* + H ≤ 2 * n¹²`,
2. For every `k ∈ [k* - H, k* + H]`,
   `(204 / 1000 : ℝ) / (2 * H + 1) ≤ negBinPMF (n ^ 14) q k` (strictly exceeding `0.06 / (2H+1)`). -/
theorem negBin_two_block_cover_bound (n : ℕ) (hn : 10 ^ 10 ≤ n) (p_small : ℝ)
    (hp_ge : 1 - 1 / (n : ℝ) ^ 16 ≤ p_small) (hp_le : p_small ≤ 1) :
    let R := n ^ 14
    let H := n ^ 6
    let q := p_small / (n : ℝ) ^ 2
    let kStar := negBinMode R q
    H ≤ kStar ∧ kStar + H ≤ 2 * n ^ 12 ∧
      ∀ k ∈ Finset.Icc (kStar - H) (kStar + H),
        ((204 : ℝ) / 1000) / ((2 * H + 1 : ℕ) : ℝ) ≤ negBinPMF R q k := by
  intro R H q kStar
  have hnR : (10 ^ 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hR_ge : 1 ≤ R := Nat.one_le_pow 14 n (by omega)
  have hn2_ge : (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (10 ^ 6 : ℝ) ≤ (n : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hn6_ge : (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ 6 := by
    calc (10 ^ 6 : ℝ) ≤ (n : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hn12_ge_mul : (10 ^ 6 : ℝ) * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 12 := by
    have hsq : (n : ℝ) ^ 6 * (n : ℝ) ^ 6 = (n : ℝ) ^ 12 := by ring
    nlinarith [hn6_ge, hsq]
  have hn12_ge : (10 ^ 6 : ℝ) ≤ (n : ℝ) ^ 12 := by nlinarith [hn6_ge, hn12_ge_mul]
  have hn16_ge : (2 : ℝ) ≤ (n : ℝ) ^ 16 := by
    calc (2 : ℝ) ≤ (n : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
  have hp_pos : (1 / 2 : ℝ) ≤ p_small := by
    have hinv : (1 : ℝ) / (n : ℝ) ^ 16 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hq_pos : 0 < q := div_pos (by linarith) (by positivity)
  have hq_le_n2 : q ≤ 1 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hp_le (by positivity)
  have hq_lt_tiny : q ≤ 1 / 10 ^ 6 := by
    have : 1 / (n : ℝ) ^ 2 ≤ 1 / 10 ^ 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hq_lt1 : q < 1 := by linarith
  have h1mq_ge : (1 - 1 / 10 ^ 6 : ℝ) ≤ 1 - q := by linarith
  have h1mq_pos : (0 : ℝ) < 1 - q := by linarith
  let μ : ℝ := (R : ℝ) * q / (1 - q)
  have hRq_eq : (R : ℝ) * q = (n : ℝ) ^ 12 * p_small := by
    dsimp only [R, q]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    push_cast; field_simp [hne]
  have hRq_ge : (n : ℝ) ^ 12 - 1 ≤ (R : ℝ) * q := by
    rw [hRq_eq]
    have h1 : (n : ℝ) ^ 12 * (1 - 1 / (n : ℝ) ^ 16) ≤ (n : ℝ) ^ 12 * p_small :=
      mul_le_mul_of_nonneg_left hp_ge (by positivity)
    rw [mul_sub, mul_one] at h1
    have h2 : (n : ℝ) ^ 12 * (1 / (n : ℝ) ^ 16) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      have : (n : ℝ) ^ 12 * 1 ≤ (n : ℝ) ^ 12 * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
      linarith [show (n : ℝ) ^ 12 * (n : ℝ) ^ 4 = (n : ℝ) ^ 16 by ring]
    linarith
  have hRq_le : (R : ℝ) * q ≤ (n : ℝ) ^ 12 := by
    rw [hRq_eq]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 12 by positivity]
  have hμ_ge : (n : ℝ) ^ 12 - 1 ≤ μ := by
    dsimp only [μ]
    have h1 : (R : ℝ) * q ≤ (R : ℝ) * q / (1 - q) :=
      le_div_iff₀ h1mq_pos |>.mpr (by nlinarith [show (0 : ℝ) ≤ (R : ℝ) * q by positivity])
    linarith
  have hμ_le : μ ≤ (100001 / 100000 : ℝ) * (n : ℝ) ^ 12 := by
    dsimp only [μ]
    rw [div_le_iff₀ h1mq_pos]
    have h1 : (100000 : ℝ) ≤ 100001 * (1 - 1 / 10 ^ 6) := by norm_num
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 12 by positivity]
  have hkStar_le_μ : (kStar : ℝ) ≤ μ := by
    have hfl := Nat.floor_le (a := ((R - 1 : ℕ) : ℝ) * q / (1 - q)) (by positivity)
    have hr1 : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
    exact le_trans hfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr1 (le_of_lt hq_pos)) (le_of_lt h1mq_pos))
  have hμ_le_kStar_add2 : μ ≤ (kStar : ℝ) + 2 := by
    have hfl : ((R - 1 : ℕ) : ℝ) * q / (1 - q) < (kStar : ℝ) + 1 :=
      Nat.lt_floor_add_one (((R - 1 : ℕ) : ℝ) * q / (1 - q))
    have hr1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      have : (R - 1) + 1 = R := Nat.sub_add_cancel hR_ge
      have h' : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := by exact_mod_cast this
      linarith
    have hq_div : q / (1 - q) ≤ 1 := by rw [div_le_one h1mq_pos]; linarith
    have heq : μ = ((R - 1 : ℕ) : ℝ) * q / (1 - q) + q / (1 - q) := by
      dsimp only [μ]; rw [hr1]; ring
    linarith
  have hkStar_ge_half : (9999 / 10000 : ℝ) * (n : ℝ) ^ 12 ≤ (kStar : ℝ) := by linarith
  have hcheb_pair := negBin_cheb_mode_lb n hn p_small hp_ge hp_le
  have h2H_le_kStar : 2 * H ≤ kStar := hcheb_pair.1
  have hH_le_kStar : H ≤ kStar := by omega
  have hmode_lb : (749 / 1000 : ℝ) / ((4 * H + 1 : ℕ) : ℝ) ≤ negBinPMF R q kStar := hcheb_pair.2
  have hkStar_add_H_le : kStar + H ≤ 2 * n ^ 12 := by
    have hR' : ((kStar + H : ℕ) : ℝ) ≤ ((2 * n ^ 12 : ℕ) : ℝ) := by
      push_cast
      have hH_eq : (H : ℝ) = (n : ℝ) ^ 6 := by dsimp [H]; push_cast; rfl
      linarith [hn6_ge, hn12_ge_mul]
    exact_mod_cast hR'
  -- Right endpoint `P(kStar + H)`:
  have hright : (874 / 1000 : ℝ) * (624 / 1000 : ℝ) * negBinPMF R q kStar ≤
      negBinPMF R q (kStar + H) := by
    rw [negBinPMF_right_prod hR_ge kStar H, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (negBinPMF_nonneg R (le_of_lt hq_pos) (le_of_lt hq_lt1) _)
    refine le_trans (negBin_two_block_prod_lb n hn ((kStar + 1 : ℕ) : ℝ) (by push_cast; linarith)) ?_
    refine prod_le_prod_nonneg _ _ _ (fun j hj => ?_)
      (fun j _ => negBin_right_step_lb hR_ge (le_of_lt hq_pos) hq_lt1 j)
    have hj_lt : j < H := Finset.mem_range.mp hj
    have hle1 : ((j + 1 : ℕ) : ℝ) / ((kStar + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : j + 1 ≤ kStar + 1)
    linarith
  -- Left endpoint `P(kStar - H)`:
  have hleft : (874 / 1000 : ℝ) * (624 / 1000 : ℝ) * negBinPMF R q kStar ≤
      negBinPMF R q (kStar - H) := by
    rw [negBinPMF_left_prod hR_ge hq_pos kStar H hH_le_kStar, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (negBinPMF_nonneg R (le_of_lt hq_pos) (le_of_lt hq_lt1) _)
    refine le_trans (negBin_two_block_prod_lb n hn μ (by linarith)) ?_
    refine prod_le_prod_nonneg _ _ _ (fun j hj => ?_) (fun j hj => ?_)
    · have hj_lt : j < H := Finset.mem_range.mp hj
      have hjR : ((j + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hj_lt
      have hH_eq : (H : ℝ) = (n : ℝ) ^ 6 := by dsimp [H]; push_cast; rfl
      have hle1 : ((j + 1 : ℕ) : ℝ) / μ ≤ 1 := by
        rw [div_le_one (by linarith [hn12_ge])]; linarith [hn6_ge, hn12_ge_mul]
      linarith
    · have hj_lt : j < H := Finset.mem_range.mp hj
      exact negBin_left_step_lb hR_ge hq_pos hq_lt1 (by omega)
  -- Combine via unimodality and `cover_const_le_product`:
  refine ⟨hH_le_kStar, hkStar_add_H_le, fun k hk => ?_⟩
  have hk' := Finset.mem_Icc.mp hk
  have hk_ge_end : (874 / 1000 : ℝ) * (624 / 1000 : ℝ) * negBinPMF R q kStar ≤ negBinPMF R q k := by
    rcases le_total k kStar with hle | hge
    · exact le_trans hleft (negBinPMF_mono_left hR_ge (le_of_lt hq_pos) hq_lt1 hk'.1 hle)
    · exact le_trans hright (negBinPMF_anti_right hR_ge (le_of_lt hq_pos) hq_lt1 hge hk'.2)
  have hcomb : (874 / 1000 : ℝ) * (624 / 1000 : ℝ) * ((749 / 1000 : ℝ) / ((4 * H + 1 : ℕ) : ℝ)) ≤
      negBinPMF R q k :=
    le_trans (mul_le_mul_of_nonneg_left hmode_lb (by norm_num)) hk_ge_end
  exact le_trans (cover_const_le_product H) hcomb

/-- **Definition 4 (Part 1 — Scalar `m`-Interval-Periodic Distribution on `ℕ`):**
`ν : ℕ → ℝ` is `m`-interval-periodic on `{I, ..., J}` if it is a nonnegative probability
distribution supported inside `Icc I J` whose values depend only on `d % m` within `Icc I J`. -/
def IsIntervalPeriodic (ν : ℕ → ℝ) (m I J : ℕ) : Prop :=
  (∀ d, 0 ≤ ν d) ∧
  (∀ d, d ∉ Finset.Icc I J → ν d = 0) ∧
  (∑ d ∈ Finset.Icc I J, ν d = 1) ∧
  (∀ d₁ d₂, d₁ ∈ Finset.Icc I J → d₂ ∈ Finset.Icc I J → d₁ % m = d₂ % m → ν d₁ = ν d₂)

/-- **Definition 4 (Part 2 — Sequence of Distributions `m`-Interval-Periodic on `[I, J]`):**
`ω : ℕ → Fin n → ℝ` is an `m`-interval-periodic sequence of probability distributions on `[I, J]`
if each `ω s` is a probability distribution on `Fin n` and `ω s₁ = ω s₂` whenever `s₁ ≡ s₂ (mod m)`
within `[I, J]`. -/
def IsIntervalPeriodicDistSeq {n : ℕ} (ω : ℕ → Fin n → ℝ) (m I J : ℕ) : Prop :=
  (∀ s ∈ Finset.Icc I J, (∀ w : Fin n, 0 ≤ ω s w) ∧ ∑ w : Fin n, ω s w = 1) ∧
  (∀ s₁ ∈ Finset.Icc I J, ∀ s₂ ∈ Finset.Icc I J, s₁ % m = s₂ % m → ∀ w : Fin n, ω s₁ w = ω s₂ w)

/-- **Definition 5 (`c`-Covering on `ℕ`):** `μ` is a `c`-cover for `ν` if `c * ν d ≤ μ d` for all
`d : ℕ`. -/
def IsCCover (μ ν : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ d : ℕ, c * ν d ≤ μ d

/-- Exact conditional duration distribution `μ_{tot, v, ℓ}(d)` given `(x_t = v, E_v, ℓ)`:
places mass `negBinPMF (n¹⁴) (qEff M v) k` at `d = typTupleSum ℓ + k * m_v`. -/
noncomputable def muTot {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (ℓ : Fin (n ^ 14) → Fin (n ^ 18)) (d : ℕ) : ℝ :=
  let m := modeReturnPeriod M hn v
  let L0 := typTupleSum ℓ
  if L0 ≤ d ∧ (d - L0) % m = 0 then
    negBinPMF (n ^ 14) (qEff M v) ((d - L0) / m)
  else 0

/-- Lower endpoint `I(v, ℓ) = typTupleSum ℓ + (k* - n⁶) * m_v` of the covering interval. -/
noncomputable def nuLow {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (ℓ : Fin (n ^ 14) → Fin (n ^ 18)) : ℕ :=
  typTupleSum ℓ + (negBinMode (n ^ 14) (qEff M v) - n ^ 6) * modeReturnPeriod M hn v

/-- Upper endpoint `J(v, ℓ) = typTupleSum ℓ + (k* + n⁶) * m_v` of the covering interval. -/
noncomputable def nuHigh {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (ℓ : Fin (n ^ 14) → Fin (n ^ 18)) : ℕ :=
  typTupleSum ℓ + (negBinMode (n ^ 14) (qEff M v) + n ^ 6) * modeReturnPeriod M hn v

/-- Explicit `m_v`-interval-periodic distribution `ν_{v, ℓ}` on `[nuLow, nuHigh]`: uniform
`1 / (2 * n⁶ + 1)` on the `2 * n⁶ + 1` points congruent to `typTupleSum ℓ (mod m_v)`. -/
noncomputable def nuDist {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (ℓ : Fin (n ^ 14) → Fin (n ^ 18)) (d : ℕ) : ℝ :=
  if d ∈ Finset.Icc (nuLow M hn v ℓ) (nuHigh M hn v ℓ) ∧
      d % modeReturnPeriod M hn v = typTupleSum ℓ % modeReturnPeriod M hn v then
    1 / ((2 * n ^ 6 + 1 : ℕ) : ℝ)
  else 0

/-- **Zero-Black-Box Repaired `Lemma 3.3` of GGS23:**
For `n ≥ 10¹⁰`, every `v` with `pSmall M v ≥ 1 - n⁻¹⁶`, and every typical-step tuple
`ℓ : Fin (n¹⁴) → Fin (n¹⁸)`:
1. `nuDist M hn v ℓ` is `m_v`-interval-periodic on `[I, J] = [nuLow, nuHigh]`,
2. `n⁶ < J - I ∧ J - I < n⁸ ∧ J ≤ n³³`,
3. `muTot M hn v ℓ` is a `204 / 1000`-cover (hence a `6 / 100`-cover) of `nuDist M hn v ℓ`. -/
theorem ggs23_lemma_3_3 {n : ℕ} (M : StreamingThresholdChain n) (hn : 10 ^ 10 ≤ n) (v : Fin n)
    (hp : 1 - 1 / (n : ℝ) ^ 16 ≤ pSmall M v) (ℓ : Fin (n ^ 14) → Fin (n ^ 18)) :
    let hn1 : 1 ≤ n := by omega
    let m := modeReturnPeriod M hn1 v
    let I := nuLow M hn1 v ℓ
    let J := nuHigh M hn1 v ℓ
    IsIntervalPeriodic (nuDist M hn1 v ℓ) m I J ∧
    n ^ 6 < J - I ∧ J - I < n ^ 8 ∧ J ≤ n ^ 33 ∧
    IsCCover (muTot M hn1 v ℓ) (nuDist M hn1 v ℓ) (204 / 1000) ∧
    IsCCover (muTot M hn1 v ℓ) (nuDist M hn1 v ℓ) (6 / 100) := by
  intro hn1 m I J
  have hp_le : pSmall M v ≤ 1 := by
    have hc := firstHit_sum_add_noHit M v (n ^ 18) v
    have hnn := noHit_nonneg M v (n ^ 18) v
    unfold pSmall retProb; linarith
  have hnb := negBin_two_block_cover_bound n hn (pSmall M v) hp hp_le
  have hH_le : n ^ 6 ≤ negBinMode (n ^ 14) (qEff M v) := hnb.1
  have hk_add_le : negBinMode (n ^ 14) (qEff M v) + n ^ 6 ≤ 2 * n ^ 12 := hnb.2.1
  have hcov := hnb.2.2
  have hm_spec := modeReturnPeriod_spec M hn1 v
  have hm_pos : 1 ≤ m := hm_spec.1
  have hm_le : m ≤ 10 * n := hm_spec.2.1
  let kStar := negBinMode (n ^ 14) (qEff M v)
  -- Bijection between `[kStar - n⁶, kStar + n⁶]` and `{d ∈ [I, J] : d ≡ typTupleSum ℓ (mod m)}`.
  have hfilt_card :
      ((Finset.Icc I J).filter (fun d => d % m = typTupleSum ℓ % m)).card = 2 * n ^ 6 + 1 := by
    have hbij : ((Finset.Icc I J).filter (fun d => d % m = typTupleSum ℓ % m)).card =
        (Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6)).card := by
      symm
      refine Finset.card_nbij (fun k => typTupleSum ℓ + k * m) ?_ ?_ ?_
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.add_le_add_left (Nat.mul_le_mul_right m hk'.1) _,
          Nat.add_le_add_left (Nat.mul_le_mul_right m hk'.2) _⟩, ?_⟩
        rw [Nat.add_mul_mod_self_right]
      · intro k₁ _ k₂ _ heq
        dsimp only at heq
        have hmul : k₁ * m = k₂ * m := Nat.add_left_cancel heq
        exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd
        have hL_le : typTupleSum ℓ ≤ d := le_trans (Nat.le_add_right _ _) hd.1.1
        have hdvd : m ∣ (d - typTupleSum ℓ) := dvd_sub_of_mod_eq hL_le hd.2
        let k := (d - typTupleSum ℓ) / m
        have hk_eq : typTupleSum ℓ + k * m = d := by
          have hkm : k * m = d - typTupleSum ℓ := Nat.div_mul_cancel hdvd
          omega
        refine ⟨k, ?_, hk_eq⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        have hlo : (kStar - n ^ 6) * m ≤ k * m := by
          have h1 : typTupleSum ℓ + (kStar - n ^ 6) * m ≤ typTupleSum ℓ + k * m := by
            rw [hk_eq]; exact hd.1.1
          exact Nat.le_of_add_le_add_left h1
        have hhi : k * m ≤ (kStar + n ^ 6) * m := by
          have h2 : typTupleSum ℓ + k * m ≤ typTupleSum ℓ + (kStar + n ^ 6) * m := by
            rw [hk_eq]; exact hd.1.2
          exact Nat.le_of_add_le_add_left h2
        exact ⟨Nat.le_of_mul_le_mul_right hlo hm_pos, Nat.le_of_mul_le_mul_right hhi hm_pos⟩
    rw [hbij, Nat.card_Icc]
    omega
  -- Property 1: `IsIntervalPeriodic (nuDist ...) m I J`.
  have hper : IsIntervalPeriodic (nuDist M hn1 v ℓ) m I J := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d; unfold nuDist; split_ifs <;> positivity
    · intro d hd; unfold nuDist; rw [ite_eq_right (fun h => hd h.1)]
    · unfold nuDist
      have hrew : ∑ d ∈ Finset.Icc I J,
          (if d ∈ Finset.Icc I J ∧ d % m = typTupleSum ℓ % m then
            1 / ((2 * n ^ 6 + 1 : ℕ) : ℝ) else 0) =
          ∑ d ∈ (Finset.Icc I J).filter (fun d => d % m = typTupleSum ℓ % m),
            (1 / ((2 * n ^ 6 + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d hd => by simp [hd]
      rw [hrew, Finset.sum_const, nsmul_eq_mul, hfilt_card]
      have hne : ((2 * n ^ 6 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    · intro d₁ d₂ hd₁ hd₂ hmod
      unfold nuDist
      dsimp only [I, J, m] at hd₁ hd₂ hmod
      simp only [hd₁, hd₂, true_and, hmod]
  -- Property 2: Range `n⁶ < J - I < n⁸` and `J ≤ n³³`.
  have hrange_eq : J - I = 2 * n ^ 6 * m := by
    have hdiff : (kStar + n ^ 6) * m - (kStar - n ^ 6) * m = 2 * n ^ 6 * m := by
      rw [← Nat.sub_mul]
      congr 1; omega
    have hJI_sub : J - I = (kStar + n ^ 6) * m - (kStar - n ^ 6) * m := by
      dsimp only [I, J, nuLow, nuHigh, kStar, m]
      omega
    rw [hJI_sub, hdiff]
  have hrange_lo : n ^ 6 < J - I := by
    rw [hrange_eq]
    have hpos6 : 0 < n ^ 6 := by positivity
    calc n ^ 6 < 2 * n ^ 6 := by omega
      _ = 2 * n ^ 6 * 1 := by ring
      _ ≤ 2 * n ^ 6 * m := Nat.mul_le_mul_left _ hm_pos
  have hrange_hi : J - I < n ^ 8 := by
    rw [hrange_eq]
    have h20 : 20 < n := by omega
    calc 2 * n ^ 6 * m ≤ 2 * n ^ 6 * (10 * n) := Nat.mul_le_mul_left _ hm_le
      _ = 20 * n ^ 7 := by ring
      _ < n * n ^ 7 := Nat.mul_lt_mul_of_pos_right h20 (by positivity)
      _ = n ^ 8 := by ring
  have hL_le : typTupleSum ℓ ≤ n ^ 32 := by
    unfold typTupleSum
    calc ∑ i : Fin (n ^ 14), ((ℓ i).val + 1)
        ≤ ∑ _i : Fin (n ^ 14), n ^ 18 := Finset.sum_le_sum fun i _ => (ℓ i).isLt
      _ = n ^ 14 * n ^ 18 := by simp
      _ = n ^ 32 := by rw [← pow_add]
  have hJ_le : J ≤ n ^ 33 := by
    have hterm2 : (kStar + n ^ 6) * m ≤ 20 * n ^ 13 := by
      calc (kStar + n ^ 6) * m ≤ (2 * n ^ 12) * (10 * n) := Nat.mul_le_mul hk_add_le hm_le
        _ = 20 * n ^ 13 := by ring
    have h20_le : 20 * n ^ 13 ≤ n ^ 32 := by
      have h19 : 20 ≤ n ^ 19 := le_trans (by omega : 20 ≤ n) (Nat.le_self_pow (by norm_num) n)
      calc 20 * n ^ 13 ≤ n ^ 19 * n ^ 13 := Nat.mul_le_mul_right _ h19
        _ = n ^ 32 := by rw [← pow_add]
    have h2n32 : 2 * n ^ 32 ≤ n ^ 33 := by
      calc 2 * n ^ 32 ≤ n * n ^ 32 := Nat.mul_le_mul_right _ (by omega)
        _ = n ^ 33 := by ring
    have hJ_def : J = typTupleSum ℓ + (kStar + n ^ 6) * m := rfl
    omega
  -- Property 3: `204 / 1000`-cover (hence `6 / 100`-cover).
  have hcover204 : IsCCover (muTot M hn1 v ℓ) (nuDist M hn1 v ℓ) (204 / 1000) := by
    intro d
    unfold nuDist
    by_cases hcond : d ∈ Finset.Icc I J ∧ d % m = typTupleSum ℓ % m
    · rw [ite_eq_left hcond]
      have hL_le_d : typTupleSum ℓ ≤ d := le_trans (Nat.le_add_right _ _) (Finset.mem_Icc.mp hcond.1).1
      have hdvd : m ∣ (d - typTupleSum ℓ) := dvd_sub_of_mod_eq hL_le_d hcond.2
      have hmod0 : (d - typTupleSum ℓ) % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      unfold muTot
      dsimp only
      rw [ite_eq_left ⟨hL_le_d, hmod0⟩]
      let k := (d - typTupleSum ℓ) / m
      have hkm : k * m = d - typTupleSum ℓ := Nat.div_mul_cancel hdvd
      have hk_eq : typTupleSum ℓ + k * m = d := by omega
      have hk_mem : k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6) := by
        have hdI := (Finset.mem_Icc.mp hcond.1).1
        have hdJ := (Finset.mem_Icc.mp hcond.1).2
        have hlo : (kStar - n ^ 6) * m ≤ k * m :=
          Nat.le_of_add_le_add_left (hk_eq.symm ▸ hdI)
        have hhi : k * m ≤ (kStar + n ^ 6) * m :=
          Nat.le_of_add_le_add_left (hk_eq.symm ▸ hdJ)
        exact Finset.mem_Icc.mpr
          ⟨Nat.le_of_mul_le_mul_right hlo hm_pos, Nat.le_of_mul_le_mul_right hhi hm_pos⟩
      have hbound := hcov k hk_mem
      change (204 / 1000 : ℝ) * (1 / ((2 * n ^ 6 + 1 : ℕ) : ℝ)) ≤ negBinPMF (n ^ 14) (qEff M v) k
      rw [mul_one_div]
      exact hbound
    · rw [ite_eq_right hcond, mul_zero]
      unfold muTot
      dsimp only
      split_ifs
      · have hq0 : 0 ≤ qEff M v := by
          unfold qEff pSmall
          exact div_nonneg (Finset.sum_nonneg fun _ _ => retProb_nonneg M v _) (by positivity)
        have hq1 : qEff M v ≤ 1 := by
          unfold qEff
          have h1 : pSmall M v / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hp_le (by positivity)
          have h2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
          linarith
        exact negBinPMF_nonneg (n ^ 14) hq0 hq1 _
      · exact le_rfl
  have hcover06 : IsCCover (muTot M hn1 v ℓ) (nuDist M hn1 v ℓ) (6 / 100) := fun d => by
    have h204 := hcover204 d
    have hnn := hper.1 d
    linarith
  exact ⟨hper, hrange_lo, hrange_hi, hJ_le, hcover204, hcover06⟩

/-- **Formal Documentation of the Conditional Geometric Bias (`L434–437` Repair):**
Whenever `pSmall M v < 1` (non-zero probability of a cycle exceeding `n¹⁸`), the effective special
cycle parameter `qEff M v = pSmall M v / n²` is strictly smaller than the paper's `1 / n²`,
so conditioning on `(v, E_v)` produces `Geom(1 - n⁻² p_small)` rather than `Geom(1 - n⁻²)`. -/
theorem conditional_geom_bias_strict {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n)
    (v : Fin n) (hlt : pSmall M v < 1) :
    qEff M v < 1 / (n : ℝ) ^ 2 := by
  unfold qEff
  exact div_lt_div_of_pos_right hlt (by positivity)

/-! ## Section 3: Repaired `Lemma 3.4` (Normalized `ω_{v, ℓ, s}` & Excursion-to-Periodic Bridge) -/

/-- Congruence class `{u ∈ [A, B] : u ≡ r (mod m)}` inside the `s`-independent inner window. -/
def congClass (A B m r : ℕ) : Finset ℕ :=
  (Finset.Icc A B).filter fun u => u % m = r % m

/-- Lower bound on the cardinality of a congruence class in `[A, B]`:
`(B - A + 1) / m ≤ (congClass A B m r).card` for every `A ≤ B` and `1 ≤ m`. -/
theorem card_congClass_ge {A B m : ℕ} (hAB : A ≤ B) (hm : 1 ≤ m) (r : ℕ) :
    (B - A + 1) / m ≤ (congClass A B m r).card := by
  let q := (B - A + 1) / m
  let off := (r % m + m - A % m) % m
  have hoff_lt : off < m := Nat.mod_lt _ hm
  have hoff_mod : (A + off) % m = r % m := by
    have hrm : r % m < m := Nat.mod_lt r hm
    have hAm : A % m < m := Nat.mod_lt A hm
    have h1 : (A % m + (r % m + m - A % m)) % m = r % m := by
      have heq : A % m + (r % m + m - A % m) = r % m + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hrm]
    calc (A + off) % m
        = (A % m + ((r % m + m - A % m) % m) % m) % m := by rw [Nat.add_mod]
      _ = (A % m + (r % m + m - A % m) % m) % m := by rw [Nat.mod_mod]
      _ = ((A % m) % m + (r % m + m - A % m) % m) % m := by rw [Nat.mod_mod]
      _ = (A % m + (r % m + m - A % m)) % m := (Nat.add_mod _ _ _).symm
      _ = r % m := h1
  have hcard : (Finset.range q).card ≤ (congClass A B m r).card := by
    refine Finset.card_le_card_of_injOn (fun j => A + j * m + off) ?_ ?_
    · intro j hj
      have hj_lt : j < q := Finset.mem_range.mp hj
      simp only [Finset.mem_coe, congClass, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have hqm : q * m ≤ B - A + 1 := Nat.div_mul_le_self (B - A + 1) m
        have hjm : (j + 1) * m ≤ q * m := Nat.mul_le_mul_right m hj_lt
        rw [Nat.add_mul, one_mul] at hjm
        omega
      · rw [Nat.add_right_comm, Nat.add_mul_mod_self_right, hoff_mod]
    · intro j₁ _ j₂ _ heq
      dsimp only at heq
      have hmul : j₁ * m = j₂ * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm hmul
  simpa [Finset.card_range] using hcard

/-- Target residue `(s - t - typTupleSum ℓ) mod m_v` for the normalized periodic distribution
`ω_{v, ℓ, s}`. -/
noncomputable def omegaResidue {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (ℓ : Fin (n ^ 14) → Fin (n ^ 18)) (t s : ℕ) : ℕ :=
  (s - t - typTupleSum ℓ) % modeReturnPeriod M hn v

/-- Normalized `m_v`-periodic distribution `ω_{v, ℓ, s}` on `Fin n` (`Repaired Lemma 3.4`):
averages `stepDist M v u` uniformly over all `u ∈ [T' + n⁵ - J, T' - I]` congruent to
`s - t - typTupleSum ℓ (mod m_v)`. -/
noncomputable def omegaDist {n : ℕ} (M : StreamingThresholdChain n) (hn : 1 ≤ n) (v : Fin n)
    (ℓ : Fin (n ^ 14) → Fin (n ^ 18)) (T' t s : ℕ) (w : Fin n) : ℝ :=
  let m := modeReturnPeriod M hn v
  let A := T' + n ^ 5 - nuHigh M hn v ℓ
  let B := T' - nuLow M hn v ℓ
  let r := omegaResidue M hn v ℓ t s
  let C := congClass A B m r
  (1 / (C.card : ℝ)) * ∑ u ∈ C, stepDist M v u w

/-- **Repaired `Lemma 3.4` of GGS23 (Normalized `ω_{v, ℓ, s}`, `u = s - t - d ≥ 0`, `0.03`-Cover):**
For `n ≥ 10¹⁰`, `v` with `pSmall M v ≥ 1 - n⁻¹⁶`, `ℓ : Fin (n¹⁴) → Fin (n¹⁸)`, `T' > n³³`,
`t : ℕ`, and `T = T' + t`:
1. `omegaDist M hn1 v ℓ T' t` is an `m_v`-interval-periodic sequence of EXACT probability
   distributions on `[T, T + n⁵]` (each summing to `1` over `w : Fin n`).
2. For every `s ∈ [T, T + n⁵]` and `w : Fin n`:
   `(3 / 100 : ℝ) * omegaDist M hn1 v ℓ T' t s w ≤
     ∑ k ∈ Icc (k* - n⁶) (k* + n⁶), negBinPMF (n¹⁴) (qEff M v) k *
       stepDist M v (s - t - (typTupleSum ℓ + k * m_v)) w`. -/
theorem ggs23_lemma_3_4 {n : ℕ} (M : StreamingThresholdChain n) (hn : 10 ^ 10 ≤ n) (v : Fin n)
    (hp : 1 - 1 / (n : ℝ) ^ 16 ≤ pSmall M v) (ℓ : Fin (n ^ 14) → Fin (n ^ 18))
    {T' t : ℕ} (hT' : n ^ 33 < T') :
    let hn1 : 1 ≤ n := by omega
    let m := modeReturnPeriod M hn1 v
    let kStar := negBinMode (n ^ 14) (qEff M v)
    let T := T' + t
    IsIntervalPeriodicDistSeq (omegaDist M hn1 v ℓ T' t) m T (T + n ^ 5) ∧
    ∀ s ∈ Finset.Icc T (T + n ^ 5), ∀ w : Fin n,
      (3 / 100 : ℝ) * omegaDist M hn1 v ℓ T' t s w ≤
        ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
          negBinPMF (n ^ 14) (qEff M v) k *
            stepDist M v (s - t - (typTupleSum ℓ + k * m)) w := by
  intro hn1 m kStar T
  have h33 := ggs23_lemma_3_3 M hn v hp ℓ
  have hp_le : pSmall M v ≤ 1 := by
    have hc := firstHit_sum_add_noHit M v (n ^ 18) v
    have hnn := noHit_nonneg M v (n ^ 18) v
    unfold pSmall retProb; linarith
  have hnb := negBin_two_block_cover_bound n hn (pSmall M v) hp hp_le
  have hH_le : n ^ 6 ≤ kStar := hnb.1
  have hcov := hnb.2.2
  have hm_spec := modeReturnPeriod_spec M hn1 v
  have hm_pos : 1 ≤ m := hm_spec.1
  let I := nuLow M hn1 v ℓ
  let J := nuHigh M hn1 v ℓ
  have hJI_lo : n ^ 6 < J - I := h33.2.1
  have hJ_le : J ≤ n ^ 33 := h33.2.2.2.1
  have hI_le_J : I ≤ J := by
    dsimp only [I, J, nuLow, nuHigh]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right m (by omega)) _
  have hL_le_I : typTupleSum ℓ ≤ I := Nat.le_add_right _ _
  have hJI_eq : J - I = 2 * n ^ 6 * m := by
    have hdiff : (kStar + n ^ 6) * m - (kStar - n ^ 6) * m = 2 * n ^ 6 * m := by
      rw [← Nat.sub_mul]; congr 1; omega
    have hJI_sub : J - I = (kStar + n ^ 6) * m - (kStar - n ^ 6) * m := by
      dsimp only [I, J, nuLow, nuHigh, kStar, m]; omega
    rw [hJI_sub, hdiff]
  let A := T' + n ^ 5 - J
  let B := T' - I
  have hAB : A ≤ B := by
    dsimp only [A, B]
    have hn5_lt_n6 : n ^ 5 < n ^ 6 := by
      have h1 : 1 < n := by omega
      calc n ^ 5 = n ^ 5 * 1 := by ring
        _ < n ^ 5 * n := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        _ = n ^ 6 := by ring
    omega
  have hBA_eq : B - A = J - I - n ^ 5 := by
    dsimp only [A, B]; omega
  -- Cardinality lower bound `N_r ≥ (99/100) * (2 * n^6 + 1) > 0` for every residue `r`.
  have hcard_ge : ∀ r : ℕ,
      ((99 / 100 : ℝ) * ((2 * n ^ 6 + 1 : ℕ) : ℝ)) ≤ ((congClass A B m r).card : ℝ) := by
    intro r
    have hc_nat := card_congClass_ge hAB hm_pos r
    rw [hBA_eq, hJI_eq] at hc_nat
    have hdiv_ge : 2 * n ^ 6 - n ^ 5 ≤ (2 * n ^ 6 * m - n ^ 5 + 1) / m := by
      rw [Nat.le_div_iff_mul_le hm_pos]
      have hsub_mul : (2 * n ^ 6 - n ^ 5) * m = 2 * n ^ 6 * m - n ^ 5 * m := Nat.sub_mul _ _ _
      rw [hsub_mul]
      have hn5_le : n ^ 5 ≤ n ^ 5 * m := Nat.le_mul_of_pos_right _ hm_pos
      omega
    have hc_le2 : 2 * n ^ 6 - n ^ 5 ≤ (congClass A B m r).card := le_trans hdiv_ge hc_nat
    have hn5_le_2n6 : n ^ 5 ≤ 2 * n ^ 6 := by
      calc n ^ 5 ≤ n ^ 5 * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = n ^ 6 := by ring
        _ ≤ 2 * n ^ 6 := by omega
    have hcR : (2 * (n : ℝ) ^ 6 - (n : ℝ) ^ 5) ≤ ((congClass A B m r).card : ℝ) := by
      have hcast : ((2 * n ^ 6 - n ^ 5 : ℕ) : ℝ) ≤ ((congClass A B m r).card : ℝ) := by
        exact_mod_cast hc_le2
      rw [Nat.cast_sub hn5_le_2n6] at hcast
      push_cast at hcast
      exact hcast
    have hnR : (10 ^ 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h5_le_6 : 100 * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := by
      have h100 : (100 : ℝ) ≤ (n : ℝ) := by linarith
      calc 100 * (n : ℝ) ^ 5 ≤ (n : ℝ) * (n : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right h100 (by positivity)
        _ = (n : ℝ) ^ 6 := by ring
    have h1_le_6 : (100 : ℝ) ≤ (n : ℝ) ^ 6 := by
      calc (100 : ℝ) ≤ (n : ℝ) := by linarith
        _ ≤ (n : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    push_cast
    linarith
  have hcard_pos : ∀ r : ℕ, 0 < (congClass A B m r).card := fun r => by
    have hge := hcard_ge r
    have hpos : (0 : ℝ) < (99 / 100 : ℝ) * ((2 * n ^ 6 + 1 : ℕ) : ℝ) := by positivity
    have hcR : (0 : ℝ) < ((congClass A B m r).card : ℝ) := lt_of_lt_of_le hpos hge
    exact_mod_cast hcR
  -- Part 1: `IsIntervalPeriodicDistSeq`.
  have hseq : IsIntervalPeriodicDistSeq (omegaDist M hn1 v ℓ T' t) m T (T + n ^ 5) := by
    refine ⟨fun s _ => ⟨?_, ?_⟩, ?_⟩
    · intro w
      unfold omegaDist
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => stepDist_nonneg M v u w)
    · change ∑ w : Fin n,
          (1 / ((congClass A B m (omegaResidue M hn1 v ℓ t s)).card : ℝ)) *
            ∑ u ∈ congClass A B m (omegaResidue M hn1 v ℓ t s), stepDist M v u w = 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum1 : ∀ u ∈ congClass A B m (omegaResidue M hn1 v ℓ t s),
          ∑ w : Fin n, stepDist M v u w = 1 := fun u _ => stepDist_sum_one M v u
      rw [Finset.sum_congr rfl hsum1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : ((congClass A B m (omegaResidue M hn1 v ℓ t s)).card : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (hcard_pos _)
      exact one_div_mul_cancel hne
    · intro s₁ hs₁ s₂ hs₂ hmod w
      have hs1_ge : t + typTupleSum ℓ ≤ s₁ := by
        have := (Finset.mem_Icc.mp hs₁).1; omega
      have hs2_ge : t + typTupleSum ℓ ≤ s₂ := by
        have := (Finset.mem_Icc.mp hs₂).1; omega
      have hres_eq : omegaResidue M hn1 v ℓ t s₁ = omegaResidue M hn1 v ℓ t s₂ := by
        unfold omegaResidue
        have hsub1 : s₁ - t - typTupleSum ℓ = s₁ - (t + typTupleSum ℓ) := by omega
        have hsub2 : s₂ - t - typTupleSum ℓ = s₂ - (t + typTupleSum ℓ) := by omega
        rw [hsub1, hsub2]
        have hcongr : ∀ a b c : ℕ, c ≤ a → c ≤ b → a % m = b % m → (a - c) % m = (b - c) % m := by
          intro a b c hca hcb hab
          rcases le_total a b with hle | hge
          · have hdvd : m ∣ (b - a) := dvd_sub_of_mod_eq hle hab.symm
            obtain ⟨q, hq⟩ := hdvd
            have hbc : b - c = (a - c) + m * q := by omega
            rw [hbc, Nat.add_mul_mod_self_left]
          · have hdvd : m ∣ (a - b) := dvd_sub_of_mod_eq hge hab
            obtain ⟨q, hq⟩ := hdvd
            have hac : a - c = (b - c) + m * q := by omega
            rw [hac, Nat.add_mul_mod_self_left]
        exact hcongr s₁ s₂ (t + typTupleSum ℓ) hs1_ge hs2_ge hmod
      unfold omegaDist
      dsimp only
      rw [hres_eq]
  -- Part 2: `0.03`-cover inequality for every `s ∈ [T, T + n⁵]` and `w : Fin n`.
  refine ⟨hseq, fun s hs w => ?_⟩
  have hs' := Finset.mem_Icc.mp hs
  let s' := s - t
  have hs'_ge : T' ≤ s' := by dsimp [s', T]; omega
  have hs'_le : s' ≤ T' + n ^ 5 := by dsimp [s', T]; omega
  let r := omegaResidue M hn1 v ℓ t s
  let C := congClass A B m r
  -- Every `u ∈ C` corresponds injectively to a `k ∈ [kStar - n⁶, kStar + n⁶]` via
  -- `u = s' - (typTupleSum ℓ + k * m)`.
  have hsum_ge :
      ∑ u ∈ C, stepDist M v u w ≤
        ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
          stepDist M v (s' - (typTupleSum ℓ + k * m)) w := by
    let phi : ℕ → ℕ := fun u => (s' - u - typTupleSum ℓ) / m
    have hphi_maps : ∀ u ∈ C, phi u ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6) := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have huI := Finset.mem_Icc.mp hu'.1
      have hAB_u : A ≤ u ∧ u ≤ B := huI
      have hu_le_s' : u ≤ s' := by dsimp only [B] at hAB_u; omega
      have hL_le_su : typTupleSum ℓ ≤ s' - u := by dsimp only [B] at hAB_u; omega
      have hdvd : m ∣ (s' - u - typTupleSum ℓ) := by
        have hmod_u : u % m = (s' - typTupleSum ℓ) % m := by
          have := hu'.2
          dsimp only [r, omegaResidue] at this
          rw [Nat.mod_mod] at this
          exact this
        have h1 : (s' - typTupleSum ℓ) - u = s' - u - typTupleSum ℓ := by omega
        rw [← h1]
        exact dvd_sub_of_mod_eq (by omega) hmod_u.symm
      have hkm : phi u * m = s' - u - typTupleSum ℓ := Nat.div_mul_cancel hdvd
      have hI_def : I = typTupleSum ℓ + (kStar - n ^ 6) * m := rfl
      have hJ_def : J = typTupleSum ℓ + (kStar + n ^ 6) * m := rfl
      have hlo : (kStar - n ^ 6) * m ≤ phi u * m := by
        dsimp only [B] at hAB_u
        omega
      have hhi : phi u * m ≤ (kStar + n ^ 6) * m := by
        dsimp only [A] at hAB_u
        omega
      exact Finset.mem_Icc.mpr
        ⟨Nat.le_of_mul_le_mul_right hlo hm_pos, Nat.le_of_mul_le_mul_right hhi hm_pos⟩
    have hphi_inv : ∀ u ∈ C, s' - (typTupleSum ℓ + phi u * m) = u := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have huI := Finset.mem_Icc.mp hu'.1
      have hmod_u : u % m = (s' - typTupleSum ℓ) % m := by
        have := hu'.2
        dsimp only [r, omegaResidue] at this
        rw [Nat.mod_mod] at this
        exact this
      have h1 : (s' - typTupleSum ℓ) - u = s' - u - typTupleSum ℓ := by
        dsimp only [B] at huI; omega
      have hdvd : m ∣ (s' - u - typTupleSum ℓ) := by
        rw [← h1]
        exact dvd_sub_of_mod_eq (by dsimp only [B] at huI; omega) hmod_u.symm
      have hkm : phi u * m = s' - u - typTupleSum ℓ := Nat.div_mul_cancel hdvd
      dsimp only [B] at huI
      omega
    have hphi_inj : Set.InjOn phi (C : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 := hphi_inv u₁ hu₁
      have h2 := hphi_inv u₂ hu₂
      rw [← h1, ← h2, heq]
    have himage_sub : C.image phi ⊆ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
      exact hphi_maps u hu
    calc ∑ u ∈ C, stepDist M v u w
        = ∑ u ∈ C, stepDist M v (s' - (typTupleSum ℓ + phi u * m)) w :=
            Finset.sum_congr rfl fun u hu => by rw [hphi_inv u hu]
      _ = ∑ k ∈ C.image phi, stepDist M v (s' - (typTupleSum ℓ + k * m)) w :=
            (Finset.sum_image (f := fun k => stepDist M v (s' - (typTupleSum ℓ + k * m)) w)
              (fun u₁ hu₁ u₂ hu₂ h => hphi_inj hu₁ hu₂ h)).symm
      _ ≤ ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
            stepDist M v (s' - (typTupleSum ℓ + k * m)) w :=
            Finset.sum_le_sum_of_subset_of_nonneg himage_sub fun _ _ _ => stepDist_nonneg M v _ w
  -- Combine `hcov` (`≥ (204/1000) / (2n⁶+1)`), `hsum_ge`, and `hcard_ge` (`≥ (99/100) * (2n⁶+1)`).
  have hstep1 : ((204 : ℝ) / 1000) / ((2 * n ^ 6 + 1 : ℕ) : ℝ) * ∑ u ∈ C, stepDist M v u w ≤
      ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
        negBinPMF (n ^ 14) (qEff M v) k * stepDist M v (s' - (typTupleSum ℓ + k * m)) w := by
    calc ((204 : ℝ) / 1000) / ((2 * n ^ 6 + 1 : ℕ) : ℝ) * ∑ u ∈ C, stepDist M v u w
        ≤ ((204 : ℝ) / 1000) / ((2 * n ^ 6 + 1 : ℕ) : ℝ) *
            ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
              stepDist M v (s' - (typTupleSum ℓ + k * m)) w :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      _ = ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
            ((204 : ℝ) / 1000) / ((2 * n ^ 6 + 1 : ℕ) : ℝ) *
              stepDist M v (s' - (typTupleSum ℓ + k * m)) w := by rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
            negBinPMF (n ^ 14) (qEff M v) k * stepDist M v (s' - (typTupleSum ℓ + k * m)) w :=
            Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_right (hcov k hk) (stepDist_nonneg M v _ w)
  have hcoeff : (3 / 100 : ℝ) * (1 / (C.card : ℝ)) ≤
      ((204 : ℝ) / 1000) / ((2 * n ^ 6 + 1 : ℕ) : ℝ) := by
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hcard_pos r
    have hC_ge := hcard_ge r
    rw [mul_one_div, div_le_div_iff₀ hC_pos (by positivity)]
    nlinarith [show (0 : ℝ) < ((2 * n ^ 6 + 1 : ℕ) : ℝ) by positivity]
  have hstep2 : (3 / 100 : ℝ) * omegaDist M hn1 v ℓ T' t s w ≤
      ((204 : ℝ) / 1000) / ((2 * n ^ 6 + 1 : ℕ) : ℝ) * ∑ u ∈ C, stepDist M v u w := by
    unfold omegaDist
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff
      (Finset.sum_nonneg fun u _ => stepDist_nonneg M v u w)
  exact le_trans hstep2 hstep1

/-- **End-to-End Excursion-to-Periodic Markov Chain Lower Bound (`stepDist_ge_disintegrated_omega`):**
Combines Module 1's `stepDist_ge_sum_excursionMass` and `excursionMass_eq_disintegrated` with the
exact three-way factorization `excursionMass = pEv * pTyp * negBinPMF` and Repaired `Lemma 3.4` to
bound `stepDist M v (s - t) w` from below by
`pEv M v * ∑ ℓ, pTyp M hn1 v ℓ * ((3 / 100) * omegaDist M hn1 v ℓ T' t s w)`. -/
theorem stepDist_ge_disintegrated_omega {n : ℕ} (M : StreamingThresholdChain n) (hn : 10 ^ 10 ≤ n)
    (v : Fin n) (h10 : (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 (10 * n), retProb M v r)
    (hp : 1 - 1 / (n : ℝ) ^ 16 ≤ pSmall M v) {T' t s : ℕ} (hT' : n ^ 33 < T')
    (hs : s ∈ Finset.Icc (T' + t) (T' + t + n ^ 5)) (w : Fin n) :
    let hn1 : 1 ≤ n := by omega
    pEv M v * ∑ ℓ : Fin (n ^ 14) → Fin (n ^ 18),
        pTyp M hn1 v ℓ * ((3 / 100 : ℝ) * omegaDist M hn1 v ℓ T' t s w) ≤
      stepDist M v (s - t) w := by
  intro hn1
  let R := n ^ 14
  let m := modeReturnPeriod M hn1 v
  let q := qEff M v
  let τ := typStep M hn1 v
  let kStar := negBinMode R q
  let s' := s - t
  have hR_pos : 1 ≤ R := Nat.one_le_pow 14 n (by omega)
  have hm_pos : 1 ≤ m := (modeReturnPeriod_spec M hn1 v).1
  have hq_le_mode : q ≤ retProb M v m := qEff_le_retProb_mode M (by omega) v h10
  have hp_le : pSmall M v ≤ 1 := by
    have hc := firstHit_sum_add_noHit M v (n ^ 18) v
    have hnn := noHit_nonneg M v (n ^ 18) v
    unfold pSmall retProb; linarith
  have hp_pos : (0 : ℝ) < pSmall M v := by
    have h1 : (1 : ℝ) / (n : ℝ) ^ 16 < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
    linarith
  have hfac_ne : ((1 - 1 / (n : ℝ) ^ 2) * pSmall M v) ^ R ≠ 0 := by
    have h1 : (1 : ℝ) / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
    have hbase : 0 < (1 - 1 / (n : ℝ) ^ 2) * pSmall M v := mul_pos (by linarith) hp_pos
    positivity
  have h1mq_ne : (1 - q) ^ R ≠ 0 := by
    have h1 : q ≤ 1 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hp_le (by positivity)
    have h2 : (1 : ℝ) / (n : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
    have hbase : 0 < 1 - q := by linarith
    positivity
  have hEv_nn : 0 ≤ pEv M v := le_trans (by norm_num) (pEv_ge_99_div_100 M (by omega) v hp)
  have hTyp_nn : ∀ ℓ, 0 ≤ pTyp M hn1 v ℓ := (pTyp_prob M (by omega) v h10 hp).1
  -- Exact algebraic three-way factorization identity!
  have hfactor : ∀ (ℓ : Fin R → Fin (n ^ 18)) (k : ℕ),
      pEv M v * (pTyp M hn1 v ℓ * negBinPMF R q k) =
        (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ := by
    intro ℓ k
    unfold pEv pTyp negBinPMF
    have hsub : k + R - 1 = k + (R - 1) := by omega
    rw [hsub, div_pow]
    set A_fac : ℝ := ((1 - 1 / (n : ℝ) ^ 2) * pSmall M v) ^ R
    set B_fac : ℝ := (1 - q) ^ R
    change (A_fac / B_fac) * ((typTupleWeight τ ℓ / A_fac) *
        ((Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * B_fac)) = _
    calc (A_fac / B_fac) * ((typTupleWeight τ ℓ / A_fac) *
            ((Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * B_fac))
        = (A_fac / A_fac) * (B_fac / B_fac) *
            ((Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ) := by ring
      _ = 1 * 1 * ((Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ) := by
            rw [div_self hfac_ne, div_self h1mq_ne]
      _ = (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ := by ring
  -- Start from Module 1's renewal inequality at `r = R` and `s' = s - t`.
  have hren := stepDist_ge_sum_excursionMass M (by omega) v w hq_le_mode R s'
  have hR_eq : R = (R - 1) + 1 := (Nat.sub_add_cancel hR_pos).symm
  -- Rewrite `excursionMass` via `excursionMass_eq_disintegrated`.
  have hexp :
      ∑ d ∈ Finset.range (s' + 1), excursionMass (n ^ 18) m q τ R d * stepDist M v (s' - d) w =
        ∑ ℓ : Fin R → Fin (n ^ 18),
          ∑ k ∈ Finset.range (s' + 1),
            if typTupleSum ℓ + k * m ≤ s' then
              (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ *
                stepDist M v (s' - (typTupleSum ℓ + k * m)) w
            else 0 := by
    have hdis : ∀ d ∈ Finset.range (s' + 1),
        excursionMass (n ^ 18) m q τ R d * stepDist M v (s' - d) w =
          ∑ ℓ : Fin R → Fin (n ^ 18), ∑ k ∈ Finset.range (s' + 1),
            if typTupleSum ℓ + k * m = d then
              (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ *
                stepDist M v (s' - d) w
            else 0 := by
      intro d hd
      have hds : d ≤ s' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hdis_d := excursionMass_eq_disintegrated (n ^ 18) m hm_pos q τ (R - 1) d
      rw [← hR_eq] at hdis_d
      rw [hdis_d, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_mul]
      have hext :
          ∑ k ∈ Finset.range (d + 1),
            (if typTupleSum ℓ + k * m = d then
              (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ
            else 0) * stepDist M v (s' - d) w =
          ∑ k ∈ Finset.range (s' + 1),
            (if typTupleSum ℓ + k * m = d then
              (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ
            else 0) * stepDist M v (s' - d) w := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
        have hk_gt : d < k := by simp only [Finset.mem_range] at hnot; omega
        have hkm : k ≤ k * m := Nat.le_mul_of_pos_right k hm_pos
        have hne : typTupleSum ℓ + k * m ≠ d := by omega
        rw [ite_eq_right hne, zero_mul]
      rw [hext]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl hdis, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hle : typTupleSum ℓ + k * m ≤ s'
    · rw [ite_eq_left hle]
      rw [Finset.sum_eq_single (typTupleSum ℓ + k * m)]
      · simp
      · intro d _ hne; rw [ite_eq_right (Ne.symm hne)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hle]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hds : d ≤ s' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hne : typTupleSum ℓ + k * m ≠ d := by omega
      rw [ite_eq_right hne]
  rw [hexp] at hren
  -- Restrict `k` to `[kStar - n⁶, kStar + n⁶]` (all terms satisfy `typTupleSum ℓ + k * m ≤ J ≤ n³³ < s'`)
  -- and apply Repaired `Lemma 3.4`.
  have h34 := fun ℓ => (ggs23_lemma_3_4 M hn v hp ℓ hT').2 s hs w
  calc pEv M v * ∑ ℓ : Fin R → Fin (n ^ 18),
          pTyp M hn1 v ℓ * ((3 / 100 : ℝ) * omegaDist M hn1 v ℓ T' t s w)
      ≤ pEv M v * ∑ ℓ : Fin R → Fin (n ^ 18),
          pTyp M hn1 v ℓ * ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
            negBinPMF R q k * stepDist M v (s' - (typTupleSum ℓ + k * m)) w := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) hEv_nn
          exact mul_le_mul_of_nonneg_left (h34 ℓ) (hTyp_nn ℓ)
    _ = ∑ ℓ : Fin R → Fin (n ^ 18),
          ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
            (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ *
              stepDist M v (s' - (typTupleSum ℓ + k * m)) w := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, ← mul_assoc, ← hfactor ℓ k]
          ring
    _ ≤ ∑ ℓ : Fin R → Fin (n ^ 18),
          ∑ k ∈ Finset.range (s' + 1),
            if typTupleSum ℓ + k * m ≤ s' then
              (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ *
                stepDist M v (s' - (typTupleSum ℓ + k * m)) w
            else 0 := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          have hJ_le : nuHigh M hn1 v ℓ ≤ n ^ 33 := (ggs23_lemma_3_3 M hn v hp ℓ).2.2.2.1
          have hs'_ge : T' ≤ s' := by
            have := (Finset.mem_Icc.mp hs).1; dsimp [s']; omega
          have hsub : Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6) ⊆ Finset.range (s' + 1) := by
            intro k hk
            have hk_hi : k ≤ kStar + n ^ 6 := (Finset.mem_Icc.mp hk).2
            have hkm : k ≤ (kStar + n ^ 6) * m :=
              le_trans hk_hi (Nat.le_mul_of_pos_right _ hm_pos)
            have hJ_def : nuHigh M hn1 v ℓ = typTupleSum ℓ + (kStar + n ^ 6) * m := rfl
            have hlt : k < s' + 1 := by omega
            exact Finset.mem_range.mpr hlt
          have heq_on :
              ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
                (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ *
                  stepDist M v (s' - (typTupleSum ℓ + k * m)) w =
              ∑ k ∈ Finset.Icc (kStar - n ^ 6) (kStar + n ^ 6),
                if typTupleSum ℓ + k * m ≤ s' then
                  (Nat.choose (k + (R - 1)) (R - 1) : ℝ) * q ^ k * typTupleWeight τ ℓ *
                    stepDist M v (s' - (typTupleSum ℓ + k * m)) w
                else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_hi : k ≤ kStar + n ^ 6 := (Finset.mem_Icc.mp hk).2
            have hle_J : typTupleSum ℓ + k * m ≤ nuHigh M hn1 v ℓ :=
              Nat.add_le_add_left (Nat.mul_le_mul_right m hk_hi) _
            rw [ite_eq_left (by omega)]
          rw [heq_on]
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
          split_ifs
          · have hq0 : 0 ≤ q := by
              unfold q qEff pSmall
              exact div_nonneg (Finset.sum_nonneg fun _ _ => retProb_nonneg M v _) (by positivity)
            have hwt : 0 ≤ typTupleWeight τ ℓ :=
              Finset.prod_nonneg fun i _ => typStep_nonneg M hn1 v hq_le_mode _
            exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hwt)
              (stepDist_nonneg M v _ w)
          · exact le_rfl
    _ ≤ stepDist M v s' w := hren

end PNP.GGS23NegativeBinomialCoverCore
