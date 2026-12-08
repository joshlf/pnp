/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.PositiveCalculusFPHPNormalFormCore

/-!
# Razborov Pigeon Filter and Pseudo-Width Reduction

Formalizes Razborov's (2003) Pigeon Filter (Lemma 6) and pseudo-width reduction for positive
calculus refutations of `FPHP^m_n`:

1. **Finite Binomial Bounds (`Section 1`):**
   - `sum_choose_lt_bound`: for `10 * w₀ ≤ N`, `2 ^ (4 * w₀) * ∑ j < w₀, choose N j ≤ 2 ^ N`.
   - `sum_choose_ge_ut_bound`: for `1 ≤ M`, `N < 4 * M`, `4 ≤ w₀`,
     `2 ^ (4 * w₀) * ∑ j ∈ [8 * w₀, N], choose N j * (M - 1) ^ (N - j) ≤ M ^ N`.
2. **Deterministic Pigeon Filter Lemma (`Section 2`, Lemma 6):**
   - `pigeon_filter_nat`: given `1 ≤ t`, `m < 4 * 2 ^ (t - 1)`, `4 ≤ w₀`, `2 * S < 2 ^ (4 * w₀)`,
     and any positive array `rVec : Fin S → Fin m → Nat`, there exists a threshold level function
     `r : Fin m → Nat` (`1 ≤ r i ≤ t`) such that every `ℓ : Fin S` either has `≥ w₀` pigeons with
     `rVec ℓ i < r i` or `< 19 * w₀` pigeons with `rVec ℓ i < r i + 1`.
3. **Positive Calculus Pseudo-Width Strengthening (`Section 3`):**
   - Defines `superHeavy`, `heavy`, `pcPseudoWidth`, and `fphp_pc_filter_to_low_pseudowidth`,
     transforming any `PCProof m n (isFPHPPCAxiom m n)` of size `2 * P.size < 2 ^ (4 * w₀)` into
     a `PCProof m n (pcAxiomsWithCut m n A)` with `A.length ≤ P.size` cut axioms of exact
     super-heavy support `w₀` (vanishing outside their support), thresholds `δ < d i ≤ n`, and
     uniform pseudo-width `≤ 19 * w₀`.

## References
- A. A. Razborov (2003), *Resolution lower bounds for the weak functional pigeonhole principle*,
  *Theor. Comput. Sci.* 303(1):233–243, `doi:10.1016/S0304-3975(02)00453-X`, Section 3
  (Lemma 6).
-/

set_option autoImplicit false

namespace PNP.RazborovPigeonFilterPseudoWidthCore

open Finset BigOperators
open PNP.PositiveCalculusFPHPNormalFormCore

/-! ## Section 1: Finite Binomial Tail Bounds -/

/-- Standard factorial-bounded binomial inequality `choose N j * j! ≤ N ^ j`. -/
theorem choose_mul_factorial_le_pow (N j : Nat) :
    Nat.choose N j * j.factorial ≤ N ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.factorial_succ, ← Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.mul_assoc,
        Nat.mul_comm (N - j) j.factorial, ← Nat.mul_assoc, Nat.pow_succ]
      exact Nat.mul_le_mul ih (Nat.sub_le N j)

/-- Elementary `Nat` lower-tail binomial bound: for `10 * w₀ ≤ N`,
`2 ^ (4 * w₀) * ∑ j ∈ Finset.range w₀, Nat.choose N j ≤ 2 ^ N`. -/
theorem sum_choose_lt_bound {N w₀ : Nat} (hN : 10 * w₀ ≤ N) :
    2 ^ (4 * w₀) * ∑ j ∈ Finset.range w₀, Nat.choose N j ≤ 2 ^ N := by
  have hwN : w₀ ≤ N := by omega
  have h13 : ∑ j ∈ Finset.range (N + 1), Nat.choose N j * 3 ^ (N - j) = 4 ^ N := by
    have h := add_pow (1 : Nat) 3 N
    simp only [one_pow, one_mul, mul_comm] at h
    simpa [show (1 + 3 : Nat) = 4 by norm_num] using h.symm
  have hsub : Finset.range w₀ ⊆ Finset.range (N + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  have hterm : 3 ^ (N - w₀) * ∑ j ∈ Finset.range w₀, Nat.choose N j ≤
      ∑ j ∈ Finset.range w₀, Nat.choose N j * 3 ^ (N - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsum_le : ∑ j ∈ Finset.range w₀, Nat.choose N j * 3 ^ (N - j) ≤ 4 ^ N :=
    (Finset.sum_le_sum_of_subset hsub).trans (le_of_eq h13)
  have h4pow : 4 ^ N = 2 ^ N * 2 ^ N := by
    have h4 : (4 : Nat) = 2 * 2 := by norm_num
    rw [h4, Nat.mul_pow]
  have hmul3 : 3 ^ N * ∑ j ∈ Finset.range w₀, Nat.choose N j ≤ 3 ^ w₀ * (2 ^ N * 2 ^ N) := by
    have hpow : 3 ^ w₀ * 3 ^ (N - w₀) = 3 ^ N := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hwN]
    calc 3 ^ N * ∑ j ∈ Finset.range w₀, Nat.choose N j
        = 3 ^ w₀ * (3 ^ (N - w₀) * ∑ j ∈ Finset.range w₀, Nat.choose N j) := by
          rw [← Nat.mul_assoc, hpow]
      _ ≤ 3 ^ w₀ * (4 ^ N) := Nat.mul_le_mul_left _ (hterm.trans hsum_le)
      _ = 3 ^ w₀ * (2 ^ N * 2 ^ N) := by rw [h4pow]
  have h48_2 : 48 ^ w₀ * 2 ^ N ≤ 3 ^ N := by
    have hbase : 48 * 2 ^ 10 ≤ 3 ^ 10 := by norm_num
    have hpow_w : 48 ^ w₀ * 2 ^ (10 * w₀) ≤ 3 ^ (10 * w₀) := by
      calc 48 ^ w₀ * 2 ^ (10 * w₀)
          = 48 ^ w₀ * (2 ^ 10) ^ w₀ := by rw [Nat.pow_mul]
        _ = (48 * 2 ^ 10) ^ w₀ := by rw [Nat.mul_pow]
        _ ≤ (3 ^ 10) ^ w₀ := Nat.pow_le_pow_left hbase w₀
        _ = 3 ^ (10 * w₀) := by rw [Nat.pow_mul]
    have hrem : 2 ^ (N - 10 * w₀) ≤ 3 ^ (N - 10 * w₀) :=
      Nat.pow_le_pow_left (by norm_num) _
    calc 48 ^ w₀ * 2 ^ N
        = 48 ^ w₀ * (2 ^ (10 * w₀ + (N - 10 * w₀))) := by rw [Nat.add_sub_of_le hN]
      _ = (48 ^ w₀ * 2 ^ (10 * w₀)) * 2 ^ (N - 10 * w₀) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ ≤ 3 ^ (10 * w₀) * 3 ^ (N - 10 * w₀) := Nat.mul_le_mul hpow_w hrem
      _ = 3 ^ N := by rw [← Nat.pow_add, Nat.add_sub_of_le hN]
  have h48_eq : 2 ^ (4 * w₀) * 3 ^ w₀ = 48 ^ w₀ := by
    calc 2 ^ (4 * w₀) * 3 ^ w₀
        = (2 ^ 4) ^ w₀ * 3 ^ w₀ := by rw [Nat.pow_mul]
      _ = (2 ^ 4 * 3) ^ w₀ := by rw [Nat.mul_pow]
      _ = 48 ^ w₀ := by norm_num
  have htotal : 3 ^ N * (2 ^ (4 * w₀) * ∑ j ∈ Finset.range w₀, Nat.choose N j) ≤
      3 ^ N * 2 ^ N := by
    calc 3 ^ N * (2 ^ (4 * w₀) * ∑ j ∈ Finset.range w₀, Nat.choose N j)
        = 2 ^ (4 * w₀) * (3 ^ N * ∑ j ∈ Finset.range w₀, Nat.choose N j) := by ring
      _ ≤ 2 ^ (4 * w₀) * (3 ^ w₀ * (2 ^ N * 2 ^ N)) := Nat.mul_le_mul_left _ hmul3
      _ = (2 ^ (4 * w₀) * 3 ^ w₀) * 2 ^ N * 2 ^ N := by ring
      _ = (48 ^ w₀ * 2 ^ N) * 2 ^ N := by rw [← h48_eq]
      _ ≤ 3 ^ N * 2 ^ N := Nat.mul_le_mul_right _ h48_2
  exact Nat.le_of_mul_le_mul_left htotal (pow_pos (by norm_num) N)

private theorem rat_three_pow_div_fact_tail {k : Nat} :
    (3 : ℚ) ^ (k + 6) / ((k + 6).factorial : ℚ) ≤
      (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ k := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
      have hk1 : (k + 7 : ℚ) ≠ 0 := by positivity
      have hstep : (3 : ℚ) ^ (k + 7) / ((k + 7).factorial : ℚ) =
          (3 / (k + 7 : ℚ)) * ((3 : ℚ) ^ (k + 6) / ((k + 6).factorial : ℚ)) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp [hk1]
        ring
      have h3le : (3 : ℚ) / (k + 7 : ℚ) ≤ (1 / 2 : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [show (0 : ℚ) ≤ (k : ℚ) by positivity]
      calc (3 : ℚ) ^ (k + 1 + 6) / ((k + 1 + 6).factorial : ℚ)
          = (3 : ℚ) ^ (k + 7) / ((k + 7).factorial : ℚ) := rfl
        _ = (3 / (k + 7 : ℚ)) * ((3 : ℚ) ^ (k + 6) / ((k + 6).factorial : ℚ)) := hstep
        _ ≤ (1 / 2 : ℚ) * ((729 / 720 : ℚ) * (1 / 2 : ℚ) ^ k) :=
          mul_le_mul h3le ih (by positivity) (by norm_num)
        _ = (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ (k + 1) := by rw [pow_succ]; ring

private theorem rat_geom_half_sum_le (K : Nat) :
    ∑ k ∈ Finset.range K, (1 / 2 : ℚ) ^ k ≤ 2 := by
  have h : ∀ n : Nat,
      ∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k = 2 - 2 * (1 / 2 : ℚ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [h K]
  have hnonneg : (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ K := by positivity
  linarith

private theorem rat_sum_three_pow_div_factorial_le (M : Nat) :
    ∑ j ∈ Finset.range (M + 1), (3 : ℚ) ^ j / (j.factorial : ℚ) ≤ 32 := by
  have hterm : ∀ j : Nat,
      (3 : ℚ) ^ j / (j.factorial : ℚ) ≤
        if j < 6 then (3 : ℚ) ^ j / (j.factorial : ℚ)
        else (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ (j - 6) := by
    intro j
    split_ifs with hj
    · exact le_rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hj)
      rw [Nat.add_sub_cancel]
      exact rat_three_pow_div_fact_tail
  have h1 : ∑ j ∈ Finset.range (M + 1), (3 : ℚ) ^ j / (j.factorial : ℚ) ≤
      ∑ j ∈ Finset.range (M + 1),
        (if j < 6 then (3 : ℚ) ^ j / (j.factorial : ℚ) else 0) +
      ∑ j ∈ Finset.range (M + 1),
        (if j < 6 then 0 else (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ (j - 6)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have ht := hterm j
    split_ifs at ht ⊢ <;> linarith
  have hhead : ∑ j ∈ Finset.range (M + 1),
      (if j < 6 then (3 : ℚ) ^ j / (j.factorial : ℚ) else 0) ≤ 20 := by
    have hsub : ∑ j ∈ Finset.range (M + 1),
        (if j < 6 then (3 : ℚ) ^ j / (j.factorial : ℚ) else 0) ≤
        ∑ j ∈ Finset.range 6, (3 : ℚ) ^ j / (j.factorial : ℚ) := by
      have hsplit : ∑ j ∈ Finset.range (M + 1),
          (if j < 6 then (3 : ℚ) ^ j / (j.factorial : ℚ) else 0) =
          ∑ j ∈ (Finset.range (M + 1)).filter (· < 6),
            (3 : ℚ) ^ j / (j.factorial : ℚ) := by
        rw [Finset.sum_filter]
      rw [hsplit]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have h6 : ∑ j ∈ Finset.range 6, (3 : ℚ) ^ j / (j.factorial : ℚ) = 184 / 10 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have htail : ∑ j ∈ Finset.range (M + 1),
      (if j < 6 then 0 else (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ (j - 6)) ≤ 4 := by
    have hle : ∑ j ∈ Finset.range (M + 1),
        (if j < 6 then 0 else (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ (j - 6)) ≤
        ∑ k ∈ Finset.range (M + 1), (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ k := by
      have hsub : ∑ j ∈ Finset.range (M + 1),
          (if j < 6 then (0 : ℚ) else (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ (j - 6)) =
          ∑ j ∈ (Finset.range (M + 1)).filter (6 ≤ ·),
            (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ (j - 6) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j < 6
        · simp [hj, Nat.not_le.mpr hj]
        · simp [hj, Nat.le_of_not_lt hj]
      rw [hsub]
      let f : Nat → ℚ := fun k => (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ k
      let S6 := (Finset.range (M + 1)).filter (6 ≤ ·)
      have himg : S6.image (· - 6) ⊆ Finset.range (M + 1) := by
        intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨x, hx, rfl⟩ := hj
        rw [Finset.mem_range]
        have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        omega
      have hinj : ∀ a ∈ S6, ∀ b ∈ S6, a - 6 = b - 6 → a = b := by
        intro a ha b hb hab
        have ha6 := (Finset.mem_filter.mp ha).2
        have hb6 := (Finset.mem_filter.mp hb).2
        omega
      calc ∑ j ∈ S6, f (j - 6)
          = ∑ k ∈ S6.image (· - 6), f k := (Finset.sum_image hinj).symm
        _ ≤ ∑ k ∈ Finset.range (M + 1), f k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by dsimp [f]; positivity)
    have hgeom : ∑ k ∈ Finset.range (M + 1), (729 / 720 : ℚ) * (1 / 2 : ℚ) ^ k ≤
        (729 / 720 : ℚ) * 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (rat_geom_half_sum_le (M + 1)) (by norm_num)
    linarith
  linarith

/-- Elementary upper-tail binomial bound for `U_t`: for `1 ≤ M`, `N < 4 * M`, and `4 ≤ w₀`,
`2 ^ (4 * w₀) * ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j) ≤ M ^ N`. -/
theorem sum_choose_ge_ut_bound {M N w₀ : Nat} (hM : 1 ≤ M) (hN : N < 4 * M) (hw₀ : 4 ≤ w₀) :
    2 ^ (4 * w₀) * ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j) ≤ M ^ N := by
  have hpow4 : 4 ^ (8 * w₀) *
      ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j) ≤ (M + 3) ^ N := by
    have hbin : ∑ j ∈ Finset.range (N + 1), Nat.choose N j * 4 ^ j * (M - 1) ^ (N - j) =
        (M + 3) ^ N := by
      have h := add_pow (4 : Nat) (M - 1) N
      rw [show 4 + (M - 1) = M + 3 by omega] at h
      calc ∑ j ∈ Finset.range (N + 1), Nat.choose N j * 4 ^ j * (M - 1) ^ (N - j)
          = ∑ j ∈ Finset.range (N + 1), 4 ^ j * (M - 1) ^ (N - j) * Nat.choose N j := by
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (M + 3) ^ N := h.symm
    have hterm : 4 ^ (8 * w₀) *
        ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j) ≤
        ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * 4 ^ j * (M - 1) ^ (N - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hp : 4 ^ (8 * w₀) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
      calc 4 ^ (8 * w₀) * (Nat.choose N j * (M - 1) ^ (N - j))
          = Nat.choose N j * 4 ^ (8 * w₀) * (M - 1) ^ (N - j) := by ring
        _ ≤ Nat.choose N j * 4 ^ j * (M - 1) ^ (N - j) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    have hsub : Finset.Icc (8 * w₀) N ⊆ Finset.range (N + 1) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
    exact hterm.trans ((Finset.sum_le_sum_of_subset hsub).trans (le_of_eq hbin))
  have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hM3 : (((M + 3 : Nat) : ℚ) / (M : ℚ)) ^ M ≤ 32 := by
    have h1 : (((M + 3 : Nat) : ℚ) / (M : ℚ)) = 1 + 3 / (M : ℚ) := by
      push_cast
      field_simp [ne_of_gt hMpos]
    rw [h1, add_pow]
    have hle : ∑ j ∈ Finset.range (M + 1),
        (1 : ℚ) ^ j * (3 / (M : ℚ)) ^ (M - j) * (Nat.choose M j : ℚ) =
        ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℚ) * (3 : ℚ) ^ j / (M : ℚ) ^ j := by
      rw [← Finset.sum_flip]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.choose_symm hjM, one_pow, one_mul, Nat.sub_sub_self hjM, div_pow]
      ring
    rw [hle]
    have hterm_le : ∑ j ∈ Finset.range (M + 1),
        (Nat.choose M j : ℚ) * (3 : ℚ) ^ j / (M : ℚ) ^ j ≤
        ∑ j ∈ Finset.range (M + 1), (3 : ℚ) ^ j / (j.factorial : ℚ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hfac : (0 : ℚ) < (j.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hMj : (0 : ℚ) < (M : ℚ) ^ j := pow_pos hMpos j
      rw [div_le_div_iff₀ hMj hfac]
      have hnat : Nat.choose M j * j.factorial ≤ M ^ j := choose_mul_factorial_le_pow M j
      have hq : (Nat.choose M j : ℚ) * (j.factorial : ℚ) ≤ (M : ℚ) ^ j := by
        exact_mod_cast hnat
      nlinarith [show (0 : ℚ) ≤ (3 : ℚ) ^ j by positivity]
    exact hterm_le.trans (rat_sum_three_pow_div_factorial_le M)
  have hMN : ((M + 3 : Nat) : ℚ) ^ N ≤ (2 : ℚ) ^ 20 * (M : ℚ) ^ N := by
    have hge1 : (1 : ℚ) ≤ ((M + 3 : Nat) : ℚ) / (M : ℚ) := by
      rw [le_div_iff₀ hMpos, one_mul]
      exact_mod_cast (by omega : M ≤ M + 3)
    have hNle : N ≤ 4 * M := le_of_lt hN
    have hpow_le : (((M + 3 : Nat) : ℚ) / (M : ℚ)) ^ N ≤
        ((((M + 3 : Nat) : ℚ) / (M : ℚ)) ^ M) ^ 4 := by
      calc (((M + 3 : Nat) : ℚ) / (M : ℚ)) ^ N
          ≤ (((M + 3 : Nat) : ℚ) / (M : ℚ)) ^ (4 * M) := pow_le_pow_right₀ hge1 hNle
        _ = ((((M + 3 : Nat) : ℚ) / (M : ℚ)) ^ M) ^ 4 := by rw [Nat.mul_comm, pow_mul]
    have hpow_32 : ((((M + 3 : Nat) : ℚ) / (M : ℚ)) ^ M) ^ 4 ≤ (32 : ℚ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hM3 4
    have h220 : (32 : ℚ) ^ 4 = (2 : ℚ) ^ 20 := by norm_num
    have hdiv : (((M + 3 : Nat) : ℚ) / (M : ℚ)) ^ N ≤ (2 : ℚ) ^ 20 :=
      hpow_le.trans (hpow_32.trans (le_of_eq h220))
    rw [div_pow, div_le_iff₀ (pow_pos hMpos N)] at hdiv
    exact hdiv
  have hMN_nat : (M + 3) ^ N ≤ 2 ^ 20 * M ^ N := by exact_mod_cast hMN
  have h4eq : 4 ^ (8 * w₀) = 2 ^ (16 * w₀) := by
    calc 4 ^ (8 * w₀) = (2 ^ 2) ^ (8 * w₀) := by norm_num
      _ = 2 ^ (2 * (8 * w₀)) := by rw [← Nat.pow_mul]
      _ = 2 ^ (16 * w₀) := by ring_nf
  have h20 : 2 ^ 20 * 2 ^ (4 * w₀) ≤ 2 ^ (16 * w₀) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfinal : 2 ^ 20 * (2 ^ (4 * w₀) *
      ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j)) ≤ 2 ^ 20 * M ^ N := by
    calc 2 ^ 20 * (2 ^ (4 * w₀) *
          ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j))
        = (2 ^ 20 * 2 ^ (4 * w₀)) *
          ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j) := by ring
      _ ≤ 2 ^ (16 * w₀) *
          ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j) :=
          Nat.mul_le_mul_right _ h20
      _ = 4 ^ (8 * w₀) *
          ∑ j ∈ Finset.Icc (8 * w₀) N, Nat.choose N j * (M - 1) ^ (N - j) := by rw [h4eq]
      _ ≤ (M + 3) ^ N := hpow4
      _ ≤ 2 ^ 20 * M ^ N := hMN_nat
  exact Nat.le_of_mul_le_mul_left hfinal (by norm_num)

/-! ## Section 2: Deterministic Pigeon Filter Lemma (`Lemma 6`) -/

/-- Auxiliary binary-threshold rank decoder mapping `y < 2 ^ (t - 1)` to `1..t`. -/
def rankAux (t : Nat) : Nat → Nat → Nat
  | 0, _ => t
  | k + 1, y => if y < 2 ^ k then rankAux t k y else t - (k + 1)

/-- Canonical level decoder on `Fin (2 ^ (t - 1))` returning a rank in `{1, ..., t}`. -/
def rankFn (t : Nat) (y : Fin (2 ^ (t - 1))) : Nat :=
  rankAux t (t - 1) y.val

private theorem rankAux_bounds (t k y : Nat) (ht : 1 ≤ t) (hk : k ≤ t - 1) :
    1 ≤ rankAux t k y ∧ rankAux t k y ≤ t := by
  induction k with
  | zero => simp [rankAux, ht]
  | succ k ih =>
      dsimp only [rankAux]
      split_ifs
      · exact ih (by omega)
      · omega

/-- Rank output `rankFn t y` lies in `[1, t]` whenever `1 ≤ t`. -/
theorem rankFn_bounds {t : Nat} (ht : 1 ≤ t) (y : Fin (2 ^ (t - 1))) :
    1 ≤ rankFn t y ∧ rankFn t y ≤ t :=
  rankAux_bounds t (t - 1) y.val ht le_rfl

private theorem rankAux_ge (t k y : Nat) : t - k ≤ rankAux t k y := by
  induction k with
  | zero => simp [rankAux]
  | succ k ih =>
      dsimp only [rankAux]
      split_ifs
      · exact Nat.le_trans (by omega) ih
      · exact le_rfl

private theorem rankAux_le_iff {t k y r : Nat} (ht : 1 ≤ t) (hk : k ≤ t - 1)
    (hy : y < 2 ^ k) (hr1 : 1 ≤ r) (hrt : r ≤ t) (hkr : t - r ≤ k) :
    r ≤ rankAux t k y ↔ y < 2 ^ (t - r) := by
  induction k generalizing y with
  | zero =>
      have hrt' : r = t := by omega
      subst hrt'
      simp only [rankAux, Nat.sub_self, pow_zero] at hy ⊢
      constructor
      · intro _; exact hy
      · intro _; exact le_rfl
  | succ k ih =>
      dsimp only [rankAux]
      rcases Nat.eq_or_lt_of_le hkr with heq | hlt
      · have hr_eq : r = t - (k + 1) := by omega
        rw [heq]
        constructor
        · intro _; exact hy
        · intro _
          split_ifs with hcond
          · exact Nat.le_trans (by omega) (rankAux_ge t k y)
          · exact le_of_eq hr_eq
      · by_cases hcond : y < 2 ^ k
        · simp only [hcond, ↓reduceIte]
          exact ih (by omega) hcond (by omega)
        · simp only [hcond, ↓reduceIte]
          have hfalse : ¬ (r ≤ t - (k + 1)) := by omega
          have hlt_pow : ¬ (y < 2 ^ (t - r)) := by
            intro hy2
            have hp : 2 ^ (t - r) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact hcond (lt_of_lt_of_le hy2 hp)
          simp [hfalse, hlt_pow]

/-- Exact characterization of `r ≤ rankFn t y` for `1 ≤ r ≤ t`. -/
theorem rankFn_le_iff {t r : Nat} (ht : 1 ≤ t) (hr1 : 1 ≤ r) (hrt : r ≤ t)
    (y : Fin (2 ^ (t - 1))) :
    r ≤ rankFn t y ↔ y.val < 2 ^ (t - r) :=
  rankAux_le_iff ht le_rfl y.isLt hr1 hrt (by omega)

/-- Exact characterization of `r < rankFn t y` for `1 ≤ r < t`. -/
theorem rankFn_lt_iff {t r : Nat} (ht : 1 ≤ t) (hr1 : 1 ≤ r) (hrt : r < t)
    (y : Fin (2 ^ (t - 1))) :
    r < rankFn t y ↔ y.val < 2 ^ (t - r - 1) := by
  have h1 : r + 1 ≤ t := hrt
  have h2 : 1 ≤ r + 1 := by omega
  have heq : t - (r + 1) = t - r - 1 := by omega
  simpa [Nat.succ_le_iff, heq] using rankFn_le_iff ht h2 h1 y

/-- Exact characterization of `rankFn t y = t`. -/
theorem rankFn_eq_top_iff {t : Nat} (ht : 1 ≤ t) (y : Fin (2 ^ (t - 1))) :
    rankFn t y = t ↔ y.val = 0 := by
  have hb := (rankFn_bounds ht y).2
  have hle := rankFn_le_iff ht ht le_rfl y
  rw [Nat.sub_self, pow_zero] at hle
  omega

private theorem card_fin_lt_eq {M A : Nat} (hAM : A ≤ M) :
    (Finset.univ.filter fun y : Fin M => y.val < A).card = A := by
  have him : Finset.univ.filter (fun y : Fin M => y.val < A) =
      (Finset.univ : Finset (Fin A)).image fun z => ⟨z.val, lt_of_lt_of_le z.isLt hAM⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      exact ⟨⟨y.val, hy⟩, Fin.ext rfl⟩
    · rintro ⟨z, rfl⟩
      exact z.isLt
  have hinj : Function.Injective (fun z : Fin A => (⟨z.val, lt_of_lt_of_le z.isLt hAM⟩ : Fin M)) :=
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin M → Nat) h)
  rw [him, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem card_fin_lt_half_eq {M A : Nat} (hA : 2 * A ≤ M) :
    (Finset.univ.filter fun y : Fin M => y.val < A).card = A ∧
    (Finset.univ.filter fun y : Fin M => A ≤ y.val ∧ y.val < 2 * A).card = A := by
  have h1 := card_fin_lt_eq (show A ≤ M by omega)
  have h2 := card_fin_lt_eq hA
  have hsplit : (Finset.univ.filter fun y : Fin M => y.val < 2 * A) =
      (Finset.univ.filter fun y : Fin M => y.val < A) ∪
      (Finset.univ.filter fun y : Fin M => A ≤ y.val ∧ y.val < 2 * A) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun y : Fin M => y.val < A)
      (Finset.univ.filter fun y : Fin M => A ≤ y.val ∧ y.val < 2 * A) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, h1] at h2
  exact ⟨h1, by omega⟩

private theorem card_fin_zero_eq {M : Nat} (hM : 1 ≤ M) :
    (Finset.univ.filter fun y : Fin M => y.val = 0).card = 1 ∧
    (Finset.univ.filter fun y : Fin M => y.val ≠ 0).card = M - 1 := by
  have h1 : (Finset.univ.filter fun y : Fin M => y.val = 0) = {⟨0, hM⟩} := by
    ext y
    simp [Fin.ext_iff]
  have h2 : (Finset.univ.filter fun y : Fin M => y.val = 0) ∪
      (Finset.univ.filter fun y : Fin M => y.val ≠ 0) = Finset.univ := by
    ext y; simp [em]
  have hdisj : Disjoint
      (Finset.univ.filter fun y : Fin M => y.val = 0)
      (Finset.univ.filter fun y : Fin M => y.val ≠ 0) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    exact hy2.2 hy1.2
  have hc1 : (Finset.univ.filter fun y : Fin M => y.val = 0).card = 1 := by rw [h1]; simp
  have htot := congrArg Finset.card h2
  rw [Finset.card_union_of_disjoint hdisj, hc1, Finset.card_univ, Fintype.card_fin] at htot
  exact ⟨hc1, by omega⟩

private theorem card_piFinset_fiber_partition {m : Nat} {α : Type} [Fintype α] [DecidableEq α]
    (dom : Fin m → Finset α) (S₀ : Finset (Fin m)) (p : Fin m → α → Bool)
    (Q : (Fin m → α) → Prop) [DecidablePred Q] :
    let fiberDom := fun (T : Finset (Fin m)) (i : Fin m) =>
      if i ∈ T then (dom i).filter fun y => p i y
      else if i ∈ S₀ then (dom i).filter fun y => !p i y
      else dom i
    ((Fintype.piFinset dom).filter Q).card =
      ∑ T ∈ S₀.powerset, ((Fintype.piFinset (fiberDom T)).filter Q).card := by
  intro fiberDom
  have heq : (Fintype.piFinset dom).filter Q =
      S₀.powerset.biUnion fun T => (Fintype.piFinset (fiberDom T)).filter Q := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion, Finset.mem_powerset]
    constructor
    · rintro ⟨hx, hQ⟩
      refine ⟨S₀.filter fun i => p i (x i), Finset.filter_subset _ _, fun i => ?_, hQ⟩
      dsimp only [fiberDom]
      by_cases hi : i ∈ S₀
      · by_cases hp : p i (x i) = true
        · simp [hi, hp, hx i]
        · simp [hi, hp, hx i]
      · have hnin : i ∉ S₀.filter fun j => p j (x j) := fun h => hi (Finset.mem_filter.mp h).1
        simp [hi, hnin, hx i]
    · rintro ⟨T, hTS, hxT, hQ⟩
      refine ⟨fun i => ?_, hQ⟩
      have hxi := hxT i
      dsimp only [fiberDom] at hxi
      split_ifs at hxi with h1 h2
      · exact (Finset.mem_filter.mp hxi).1
      · exact (Finset.mem_filter.mp hxi).1
      · exact hxi
  have hdisj : Set.PairwiseDisjoint (S₀.powerset : Set (Finset (Fin m)))
      fun T => (Fintype.piFinset (fiberDom T)).filter Q := by
    intro T₁ hT1 T₂ hT2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1' := (Finset.mem_filter.mp hx1).1
    have hx2' := (Finset.mem_filter.mp hx2).1
    rw [Fintype.mem_piFinset] at hx1' hx2'
    apply hne
    ext i
    constructor
    · intro hi1
      have h1 := hx1' i
      have hiS : i ∈ S₀ := (Finset.mem_powerset.mp hT1) hi1
      dsimp only [fiberDom] at h1
      simp only [hi1, ↓reduceIte, Finset.mem_filter] at h1
      have h2 := hx2' i
      dsimp only [fiberDom] at h2
      by_cases hi2 : i ∈ T₂
      · exact hi2
      · simp only [hi2, ↓reduceIte, hiS, Finset.mem_filter, Bool.not_eq_true'] at h2
        rw [h1.2] at h2
        cases h2.2
    · intro hi2
      have h2 := hx2' i
      have hiS : i ∈ S₀ := (Finset.mem_powerset.mp hT2) hi2
      dsimp only [fiberDom] at h2
      simp only [hi2, ↓reduceIte, Finset.mem_filter] at h2
      have h1 := hx1' i
      dsimp only [fiberDom] at h1
      by_cases hi1 : i ∈ T₁
      · exact hi1
      · simp only [hi1, ↓reduceIte, hiS, Finset.mem_filter, Bool.not_eq_true'] at h1
        rw [h2.2] at h1
        cases h1.2
  rw [heq, Finset.card_biUnion hdisj]

private theorem piFinset_fiber_mem_iff {m : Nat} {α : Type} [Fintype α] [DecidableEq α]
    (dom : Fin m → Finset α) {S₀ T : Finset (Fin m)} (hTS : T ⊆ S₀) (p : Fin m → α → Bool)
    (x : Fin m → α) (hx : x ∈ Fintype.piFinset dom) :
    x ∈ Fintype.piFinset (fun i =>
      if i ∈ T then (dom i).filter fun y => p i y
      else if i ∈ S₀ then (dom i).filter fun y => !p i y
      else dom i) ↔ S₀.filter (fun i => p i (x i)) = T := by
  rw [Fintype.mem_piFinset] at hx ⊢
  constructor
  · intro h
    ext i
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hiS, hp⟩
      by_contra hnin
      have hi := h i
      simp only [hiS, hnin, ↓reduceIte, Finset.mem_filter, Bool.not_eq_true'] at hi
      rw [hp] at hi
      cases hi.2
    · intro hiT
      have hi := h i
      simp only [hiT, ↓reduceIte, Finset.mem_filter] at hi
      exact ⟨hTS hiT, hi.2⟩
  · intro heq i
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte, Finset.mem_filter]
      have him : i ∈ S₀.filter (fun j => p j (x j)) := heq ▸ hiT
      exact ⟨hx i, (Finset.mem_filter.mp him).2⟩
    · by_cases hiS : i ∈ S₀
      · simp only [hiT, ↓reduceIte, hiS, Finset.mem_filter, Bool.not_eq_true']
        refine ⟨hx i, ?_⟩
        by_contra hnt
        have hp : p i (x i) = true := by cases hp' : p i (x i) <;> simp_all
        have him : i ∈ S₀.filter (fun j => p j (x j)) := Finset.mem_filter.mpr ⟨hiS, hp⟩
        rw [heq] at him
        exact hiT him
      · simp only [hiT, ↓reduceIte, hiS]
        exact hx i

private theorem bad_lt_count_le {m t w₀ : Nat} (ht : 1 ≤ t) (r_c : Fin m → Nat) :
    let M := 2 ^ (t - 1)
    let U_lt : Finset (Fin m) := Finset.univ.filter fun i => r_c i < t ∧ 1 ≤ r_c i
    let badSet := (Finset.univ : Finset (Fin m → Fin M)).filter fun x =>
      (U_lt.filter fun i => r_c i < rankFn t (x i)).card < w₀ ∧
      10 * w₀ ≤ (U_lt.filter fun i => r_c i = rankFn t (x i)).card
    2 ^ (4 * w₀) * badSet.card ≤ (Finset.univ : Finset (Fin m → Fin M)).card := by
  classical
  intro M U_lt badSet
  let lePred : Fin m → Fin M → Bool := fun i y => decide (r_c i ≤ rankFn t y)
  let ltPred : Fin m → Fin M → Bool := fun i y => decide (r_c i < rankFn t y)
  let dom0 : Fin m → Finset (Fin M) := fun _ => Finset.univ
  have hdom0 : Fintype.piFinset dom0 = Finset.univ := by
    ext x; simp [dom0]
  let fiberDom : Finset (Fin m) → Fin m → Finset (Fin M) := fun T i =>
    if i ∈ T then (dom0 i).filter fun y => lePred i y
    else if i ∈ U_lt then (dom0 i).filter fun y => !lePred i y
    else dom0 i
  have hpart := card_piFinset_fiber_partition dom0 U_lt lePred
    (fun x => (U_lt.filter fun i => r_c i < rankFn t (x i)).card < w₀ ∧
      10 * w₀ ≤ (U_lt.filter fun i => r_c i = rankFn t (x i)).card)
  rw [hdom0] at hpart
  have hfiber_le : ∀ T ∈ U_lt.powerset,
      2 ^ (4 * w₀) * ((Fintype.piFinset (fiberDom T)).filter fun x =>
        (U_lt.filter fun i => r_c i < rankFn t (x i)).card < w₀ ∧
        10 * w₀ ≤ (U_lt.filter fun i => r_c i = rankFn t (x i)).card).card ≤
      (Fintype.piFinset (fiberDom T)).card := by
    intro T hT
    have hTU : T ⊆ U_lt := Finset.mem_powerset.mp hT
    by_cases hTcard : 10 * w₀ ≤ T.card
    · let subDom : Finset (Fin m) → Fin m → Finset (Fin M) := fun G i =>
        if i ∈ G then (fiberDom T i).filter fun y => ltPred i y
        else if i ∈ T then (fiberDom T i).filter fun y => !ltPred i y
        else fiberDom T i
      have hsub_le : ((Fintype.piFinset (fiberDom T)).filter fun x =>
          (U_lt.filter fun i => r_c i < rankFn t (x i)).card < w₀ ∧
          10 * w₀ ≤ (U_lt.filter fun i => r_c i = rankFn t (x i)).card).card ≤
          ((Fintype.piFinset (fiberDom T)).filter fun x =>
            (T.filter fun i => r_c i < rankFn t (x i)).card < w₀).card := by
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, lt_of_le_of_lt (Finset.card_le_card ?_) hx.2.1⟩
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hTU hi.1, hi.2⟩
      have hpart2 := card_piFinset_fiber_partition (fiberDom T) T ltPred
        (fun x => (T.filter fun i => r_c i < rankFn t (x i)).card < w₀)
      have hG_drop : ∑ G ∈ T.powerset, ((Fintype.piFinset (subDom G)).filter fun x =>
          (T.filter fun i => r_c i < rankFn t (x i)).card < w₀).card =
          ∑ G ∈ T.powerset.filter (fun G => G.card < w₀), (Fintype.piFinset (subDom G)).card := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun G hG => ?_
        have hGT := Finset.mem_powerset.mp hG
        by_cases hGc : G.card < w₀
        · simp only [hGc, ↓reduceIte]
          have hall : (Fintype.piFinset (subDom G)).filter (fun x =>
              (T.filter fun i => r_c i < rankFn t (x i)).card < w₀) =
              Fintype.piFinset (subDom G) := by
            rw [Finset.filter_eq_self]
            intro x hx
            have hmem := (piFinset_fiber_mem_iff (fiberDom T) hGT ltPred x ?_).mp hx
            · have heq := hmem
              simp only [ltPred, decide_eq_true_eq] at heq
              rw [heq]; exact hGc
            · rw [Fintype.mem_piFinset] at hx ⊢
              intro i
              have hi := hx i
              dsimp only [subDom] at hi
              split_ifs at hi with h1 h2
              · exact (Finset.mem_filter.mp hi).1
              · exact (Finset.mem_filter.mp hi).1
              · exact hi
          rw [hall]
        · simp only [hGc, ↓reduceIte, Finset.card_eq_zero]
          rw [Finset.filter_eq_empty_iff]
          intro x hx hlt
          have hmem := (piFinset_fiber_mem_iff (fiberDom T) hGT ltPred x ?_).mp hx
          · have heq := hmem
            simp only [ltPred, decide_eq_true_eq] at heq
            rw [heq] at hlt; exact hGc hlt
          · rw [Fintype.mem_piFinset] at hx ⊢
            intro i
            have hi := hx i
            dsimp only [subDom] at hi
            split_ifs at hi with h1 h2
            · exact (Finset.mem_filter.mp hi).1
            · exact (Finset.mem_filter.mp hi).1
            · exact hi
      have hcard_G : ∀ G ∈ T.powerset,
          (Fintype.piFinset (subDom G)).card * 2 ^ T.card = (Fintype.piFinset (fiberDom T)).card := by
        intro G hG
        have hGT := Finset.mem_powerset.mp hG
        rw [Fintype.card_piFinset, Fintype.card_piFinset]
        have hprod2 : 2 ^ T.card = ∏ i : Fin m, if i ∈ T then 2 else 1 := by
          rw [← Finset.prod_filter (p := fun i => i ∈ T) (f := fun _ => 2)]
          simp [Finset.prod_const]
        rw [hprod2, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hiT : i ∈ T
        · have hiU := hTU hiT
          have hi_lt : r_c i < t ∧ 1 ≤ r_c i := (Finset.mem_filter.mp hiU).2
          have hpow2 : 2 ^ (t - r_c i) = 2 * 2 ^ (t - r_c i - 1) := by
            rw [Nat.mul_comm, ← Nat.pow_succ]
            exact congrArg (2 ^ ·) (by omega)
          have hA_le : 2 * 2 ^ (t - r_c i - 1) ≤ M := by
            rw [← hpow2]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          have hcards := card_fin_lt_half_eq hA_le
          have hdom_T : fiberDom T i = Finset.univ.filter fun y : Fin M => y.val < 2 ^ (t - r_c i) := by
            dsimp only [fiberDom, dom0, lePred]
            simp only [hiT, ↓reduceIte]
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
            exact rankFn_le_iff ht hi_lt.2 (le_of_lt hi_lt.1) y
          have hT_eq : (fiberDom T i).card = 2 ^ (t - r_c i) := by
            rw [hdom_T]
            have hle' : 2 ^ (t - r_c i) ≤ M := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact card_fin_lt_eq hle'
          by_cases hiG : i ∈ G
          · have hsub_eq : subDom G i =
                Finset.univ.filter fun y : Fin M => y.val < 2 ^ (t - r_c i - 1) := by
              dsimp only [subDom, ltPred]
              simp only [hiG, ↓reduceIte, hdom_T]
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
              rw [rankFn_lt_iff ht hi_lt.2 hi_lt.1 y]
              constructor
              · intro h; exact h.2
              · intro h; exact ⟨lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)), h⟩
            simp only [hiT, ↓reduceIte]
            rw [hsub_eq, hcards.1, hT_eq, Nat.mul_comm, ← hpow2]
          · have hsub_eq : subDom G i = Finset.univ.filter fun y : Fin M =>
                2 ^ (t - r_c i - 1) ≤ y.val ∧ y.val < 2 ^ (t - r_c i) := by
              dsimp only [subDom, ltPred]
              simp only [hiG, ↓reduceIte, hiT, hdom_T]
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
                decide_eq_false_iff_not]
              rw [rankFn_lt_iff ht hi_lt.2 hi_lt.1 y]
              omega
            simp only [hiT, ↓reduceIte]
            conv_lhs => rw [hsub_eq, hpow2, hcards.2]
            rw [hT_eq, Nat.mul_comm, ← hpow2]
        · have hiG : i ∉ G := fun h => hiT (hGT h)
          have hsub : subDom G i = fiberDom T i := by
            dsimp only [subDom]
            simp only [hiG, ↓reduceIte, hiT]
          simp only [hsub, hiT, ↓reduceIte, Nat.mul_one]
      have hsum_exact :
          (∑ G ∈ T.powerset.filter (fun G => G.card < w₀), (Fintype.piFinset (subDom G)).card) *
            2 ^ T.card =
          (Fintype.piFinset (fiberDom T)).card * ∑ j ∈ Finset.range w₀, Nat.choose T.card j := by
        rw [Finset.sum_mul]
        have hsum1 : ∑ G ∈ T.powerset.filter (fun G => G.card < w₀),
            (Fintype.piFinset (subDom G)).card * 2 ^ T.card =
            ∑ _G ∈ T.powerset.filter (fun G => G.card < w₀), (Fintype.piFinset (fiberDom T)).card :=
          Finset.sum_congr rfl fun G hG => hcard_G G (Finset.mem_filter.mp hG).1
        rw [hsum1, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        congr 1
        have hpart_len : T.powerset.filter (fun G => G.card < w₀) =
            (Finset.range w₀).biUnion fun j => T.powersetCard j := by
          ext G
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨G.card, h2, h1, rfl⟩
          · rintro ⟨j, hj, h1, rfl⟩; exact ⟨h1, hj⟩
        have hdisj_len : Set.PairwiseDisjoint (Finset.range w₀ : Set Nat)
            fun j => T.powersetCard j := by
          intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro G hGa hGb
          rw [Finset.mem_powersetCard] at hGa hGb
          exact hab (hGa.2.symm.trans hGb.2)
        rw [hpart_len, Finset.card_biUnion hdisj_len]
        exact Finset.sum_congr rfl fun j _ => Finset.card_powersetCard j T
      have hchoose := sum_choose_lt_bound hTcard
      have htot : (2 ^ (4 * w₀) * ((Fintype.piFinset (fiberDom T)).filter fun x =>
            (T.filter fun i => r_c i < rankFn t (x i)).card < w₀).card) * 2 ^ T.card ≤
          (Fintype.piFinset (fiberDom T)).card * 2 ^ T.card := by
        calc (2 ^ (4 * w₀) * ((Fintype.piFinset (fiberDom T)).filter fun x =>
              (T.filter fun i => r_c i < rankFn t (x i)).card < w₀).card) * 2 ^ T.card
            = 2 ^ (4 * w₀) *
                (((∑ G ∈ T.powerset.filter (fun G => G.card < w₀),
                  (Fintype.piFinset (subDom G)).card) * 2 ^ T.card)) := by
              rw [hpart2, hG_drop]; ring
          _ = (Fintype.piFinset (fiberDom T)).card *
                (2 ^ (4 * w₀) * ∑ j ∈ Finset.range w₀, Nat.choose T.card j) := by
              rw [hsum_exact]; ring
          _ ≤ (Fintype.piFinset (fiberDom T)).card * 2 ^ T.card :=
              Nat.mul_le_mul_left _ hchoose
      exact (Nat.mul_le_mul_left _ hsub_le).trans
        (Nat.le_of_mul_le_mul_right htot (pow_pos (by norm_num) T.card))
    · have hzero : ((Fintype.piFinset (fiberDom T)).filter fun x =>
          (U_lt.filter fun i => r_c i < rankFn t (x i)).card < w₀ ∧
          10 * w₀ ≤ (U_lt.filter fun i => r_c i = rankFn t (x i)).card).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hcond
        have hdom_x : x ∈ Fintype.piFinset dom0 :=
          Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _
        have hmem := (piFinset_fiber_mem_iff dom0 hTU lePred x hdom_x).mp hx
        have hsub_T : (U_lt.filter fun i => r_c i = rankFn t (x i)) ⊆ T := by
          intro i hi
          rw [← hmem, Finset.mem_filter]
          rw [Finset.mem_filter] at hi
          exact ⟨hi.1, decide_eq_true (le_of_eq hi.2)⟩
        have hle := (Finset.card_le_card hsub_T).trans' hcond.2
        omega
      rw [hzero, Nat.mul_zero]
      exact Nat.zero_le _
  have hsum_all : 2 ^ (4 * w₀) * badSet.card ≤
      ∑ T ∈ U_lt.powerset, (Fintype.piFinset (fiberDom T)).card := by
    dsimp only [badSet]
    rw [hpart, Finset.mul_sum]
    exact Finset.sum_le_sum hfiber_le
  have hpart_univ := card_piFinset_fiber_partition dom0 U_lt lePred (fun _ => True)
  have htrue : ∀ s : Finset (Fin m → Fin M), s.filter (fun _ => True) = s := fun s => by
    ext x; simp
  simp only [htrue, hdom0] at hpart_univ
  exact hsum_all.trans (le_of_eq hpart_univ.symm)

private theorem bad_eq_count_le {m t w₀ : Nat} (ht : 1 ≤ t) (hm_lt : m < 4 * 2 ^ (t - 1))
    (hw₀ : 4 ≤ w₀) (r_c : Fin m → Nat) :
    let M := 2 ^ (t - 1)
    let U_eq : Finset (Fin m) := Finset.univ.filter fun i => r_c i = t
    let badSet := (Finset.univ : Finset (Fin m → Fin M)).filter fun x =>
      8 * w₀ ≤ (U_eq.filter fun i => r_c i = rankFn t (x i)).card
    2 ^ (4 * w₀) * badSet.card ≤ (Finset.univ : Finset (Fin m → Fin M)).card := by
  classical
  intro M U_eq badSet
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have hU_lt : U_eq.card < 4 * M := lt_of_le_of_lt
    ((Finset.card_le_univ U_eq).trans (by simp)) hm_lt
  let zeroPred : Fin m → Fin M → Bool := fun _ y => decide (y.val = 0)
  let dom0 : Fin m → Finset (Fin M) := fun _ => Finset.univ
  have hdom0 : Fintype.piFinset dom0 = Finset.univ := by
    ext x; simp [dom0]
  let fiberDom : Finset (Fin m) → Fin m → Finset (Fin M) := fun B i =>
    if i ∈ B then (dom0 i).filter fun y => zeroPred i y
    else if i ∈ U_eq then (dom0 i).filter fun y => !zeroPred i y
    else dom0 i
  have hbad_eq : badSet =
      (Finset.univ : Finset (Fin m → Fin M)).filter fun x =>
        8 * w₀ ≤ (U_eq.filter fun i => zeroPred i (x i) = true).card := by
    ext x
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, zeroPred, decide_eq_true_eq]
    have hfilt : (U_eq.filter fun i => r_c i = rankFn t (x i)) =
        (U_eq.filter fun i => (x i).val = 0) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, heq⟩
        have hri : r_c i = t := (Finset.mem_filter.mp hi).2
        rw [hri] at heq
        exact ⟨hi, (rankFn_eq_top_iff ht (x i)).mp heq.symm⟩
      · rintro ⟨hi, hx0⟩
        have hri : r_c i = t := (Finset.mem_filter.mp hi).2
        exact ⟨hi, hri.trans ((rankFn_eq_top_iff ht (x i)).mpr hx0).symm⟩
    rw [hfilt]
  have hpart := card_piFinset_fiber_partition dom0 U_eq zeroPred
    (fun x => 8 * w₀ ≤ (U_eq.filter fun i => zeroPred i (x i) = true).card)
  rw [hdom0, ← hbad_eq] at hpart
  have hdrop : ∑ B ∈ U_eq.powerset, ((Fintype.piFinset (fiberDom B)).filter fun x =>
      8 * w₀ ≤ (U_eq.filter fun i => zeroPred i (x i) = true).card).card =
      ∑ B ∈ U_eq.powerset.filter (fun B => 8 * w₀ ≤ B.card), (Fintype.piFinset (fiberDom B)).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hBU := Finset.mem_powerset.mp hB
    by_cases hBc : 8 * w₀ ≤ B.card
    · simp only [hBc, ↓reduceIte]
      have hall : (Fintype.piFinset (fiberDom B)).filter (fun x =>
          8 * w₀ ≤ (U_eq.filter fun i => zeroPred i (x i) = true).card) =
          Fintype.piFinset (fiberDom B) := by
        rw [Finset.filter_eq_self]
        intro x hx
        have hdom_x : x ∈ Fintype.piFinset dom0 :=
          Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _
        have hmem := (piFinset_fiber_mem_iff dom0 hBU zeroPred x hdom_x).mp hx
        rw [hmem]; exact hBc
      rw [hall]
    · simp only [hBc, ↓reduceIte, Finset.card_eq_zero]
      rw [Finset.filter_eq_empty_iff]
      intro x hx hle
      have hdom_x : x ∈ Fintype.piFinset dom0 :=
        Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _
      have hmem := (piFinset_fiber_mem_iff dom0 hBU zeroPred x hdom_x).mp hx
      rw [hmem] at hle; exact hBc hle
  have hcards := card_fin_zero_eq hM
  have hfib_card : ∀ B ∈ U_eq.powerset,
      (Fintype.piFinset (fiberDom B)).card = M ^ (m - U_eq.card) * (M - 1) ^ (U_eq.card - B.card) := by
    intro B hB
    have hBU := Finset.mem_powerset.mp hB
    rw [Fintype.card_piFinset]
    have h1 : ∏ i : Fin m, (fiberDom B i).card =
        ∏ i : Fin m, if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [fiberDom, dom0, zeroPred]
      by_cases hiB : i ∈ B
      · simp only [hiB, ↓reduceIte, decide_eq_true_eq]
        exact hcards.1
      · by_cases hiU : i ∈ U_eq
        · simp only [hiB, ↓reduceIte, hiU, Bool.not_eq_true', decide_eq_false_iff_not]
          exact hcards.2
        · simp [hiB, hiU]
    rw [h1]
    have hsplit1 : (Finset.univ : Finset (Fin m)) = U_eq ∪ (Finset.univ \ U_eq) := by
      ext i; simp
    have hdisj1 : Disjoint U_eq (Finset.univ \ U_eq) :=
      Finset.disjoint_left.mpr fun _ hi1 hi2 => (Finset.mem_sdiff.mp hi2).2 hi1
    have hsplit2 : U_eq = B ∪ (U_eq \ B) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hi; by_cases hb : i ∈ B <;> [exact Or.inl hb; exact Or.inr ⟨hi, hb⟩]
      · rintro (hb | ⟨hi, _⟩) <;> [exact hBU hb; exact hi]
    have hdisj2 : Disjoint B (U_eq \ B) :=
      Finset.disjoint_left.mpr fun _ hi1 hi2 => (Finset.mem_sdiff.mp hi2).2 hi1
    have hf_eq : ∏ i : Fin m, (if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) =
        (∏ i ∈ B, if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) *
        (∏ i ∈ U_eq \ B, if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) *
        (∏ i ∈ Finset.univ \ U_eq, if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) := by
      let g : Fin m → Nat := fun i => if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M
      change ∏ i : Fin m, g i =
        (∏ i ∈ B, g i) * (∏ i ∈ U_eq \ B, g i) * (∏ i ∈ Finset.univ \ U_eq, g i)
      conv_lhs => rw [hsplit1, Finset.prod_union hdisj1, hsplit2, Finset.prod_union hdisj2]
      rw [← hsplit2]
    have hp1 : ∏ i ∈ B, (if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) = 1 := by
      refine Finset.prod_eq_one fun i hi => by simp [hi]
    have hp2 : ∏ i ∈ U_eq \ B, (if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) =
        (M - 1) ^ (U_eq.card - B.card) := by
      have hcon : ∏ i ∈ U_eq \ B, (if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) =
          ∏ _i ∈ U_eq \ B, (M - 1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := Finset.mem_sdiff.mp hi
        simp [hi'.1, hi'.2]
      rw [hcon, Finset.prod_const, Finset.card_sdiff_of_subset hBU]
    have hp3 : ∏ i ∈ Finset.univ \ U_eq, (if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) =
        M ^ (m - U_eq.card) := by
      have hcon : ∏ i ∈ Finset.univ \ U_eq, (if i ∈ B then 1 else if i ∈ U_eq then M - 1 else M) =
          ∏ _i ∈ Finset.univ \ U_eq, M := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hnin : i ∉ U_eq := (Finset.mem_sdiff.mp hi).2
        have hninB : i ∉ B := fun h => hnin (hBU h)
        simp [hnin, hninB]
      rw [hcon, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ U_eq),
        Finset.card_univ, Fintype.card_fin]
    rw [hf_eq, hp1, one_mul, hp2, hp3, Nat.mul_comm]
  have hsum_len :
      ∑ B ∈ U_eq.powerset.filter (fun B => 8 * w₀ ≤ B.card), (Fintype.piFinset (fiberDom B)).card =
      M ^ (m - U_eq.card) *
        ∑ j ∈ Finset.Icc (8 * w₀) U_eq.card, Nat.choose U_eq.card j * (M - 1) ^ (U_eq.card - j) := by
    have hpart_len : U_eq.powerset.filter (fun B => 8 * w₀ ≤ B.card) =
        (Finset.Icc (8 * w₀) U_eq.card).biUnion fun j => U_eq.powersetCard j := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨B.card, ⟨h2, Finset.card_le_card h1⟩, h1, rfl⟩
      · rintro ⟨j, hj, h1, rfl⟩; exact ⟨h1, hj.1⟩
    have hdisj_len : Set.PairwiseDisjoint (Finset.Icc (8 * w₀) U_eq.card : Set Nat)
        fun j => U_eq.powersetCard j := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro B hBa hBb
      rw [Finset.mem_powersetCard] at hBa hBb
      exact hab (hBa.2.symm.trans hBb.2)
    rw [hpart_len, Finset.sum_biUnion hdisj_len, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcon : ∑ B ∈ U_eq.powersetCard j, (Fintype.piFinset (fiberDom B)).card =
        ∑ _B ∈ U_eq.powersetCard j, M ^ (m - U_eq.card) * (M - 1) ^ (U_eq.card - j) := by
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [Finset.mem_powersetCard] at hB
      rw [hfib_card B (Finset.mem_powerset.mpr hB.1), hB.2]
    rw [hcon, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    ring
  have hbound := sum_choose_ge_ut_bound hM hU_lt hw₀
  have huniv_card : (Finset.univ : Finset (Fin m → Fin M)).card =
      M ^ (m - U_eq.card) * M ^ U_eq.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_add,
      Nat.sub_add_cancel ((Finset.card_le_univ U_eq).trans (by simp))]
  calc 2 ^ (4 * w₀) * badSet.card
      = M ^ (m - U_eq.card) * (2 ^ (4 * w₀) *
          ∑ j ∈ Finset.Icc (8 * w₀) U_eq.card, Nat.choose U_eq.card j * (M - 1) ^ (U_eq.card - j)) := by
        rw [hpart, hdrop, hsum_len]; ring
    _ ≤ M ^ (m - U_eq.card) * M ^ U_eq.card := Nat.mul_le_mul_left _ hbound
    _ = (Finset.univ : Finset (Fin m → Fin M)).card := huniv_card.symm

/-- **Razborov Pigeon Filter (`pigeon_filter_nat`):** Given `1 ≤ t`, `m < 4 * 2 ^ (t - 1)`,
`4 ≤ w₀`, `2 * S < 2 ^ (4 * w₀)`, and `rVec : Fin S → Fin m → Nat` (`1 ≤ rVec ℓ i`), there exists
`r : Fin m → Nat` (`∀ i, 1 ≤ r i ∧ r i ≤ t`) such that every `ℓ : Fin S` either has at least
`w₀` indices with `rVec ℓ i < r i` or fewer than `19 * w₀` indices with `rVec ℓ i < r i + 1`. -/
theorem pigeon_filter_nat {m t S w₀ : Nat} (ht : 1 ≤ t) (hm_lt : m < 4 * 2 ^ (t - 1))
    (hw₀ : 4 ≤ w₀) (hsize : 2 * S < 2 ^ (4 * w₀))
    (rVec : Fin S → Fin m → Nat) (hrVec : ∀ ℓ i, 1 ≤ rVec ℓ i) :
    ∃ r : Fin m → Nat, (∀ i, 1 ≤ r i ∧ r i ≤ t) ∧
      ∀ ℓ : Fin S,
        w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < r i).card ∨
        (Finset.univ.filter fun i => rVec ℓ i < r i + 1).card < 19 * w₀ := by
  classical
  let M := 2 ^ (t - 1)
  let allBad : Finset (Fin m → Fin M) :=
    Finset.univ.filter fun x => ∃ ℓ : Fin S,
      (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
      19 * w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1).card
  have hcover : allBad ⊆ Finset.univ.biUnion fun ℓ : Fin S =>
      Finset.univ.filter fun x : Fin m → Fin M =>
        (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
        19 * w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1).card := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨ℓ, h1, h2⟩ := hx.2
    exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1, h2⟩⟩
  have hℓ_bound : ∀ ℓ : Fin S,
      2 ^ (4 * w₀) * (Finset.univ.filter fun x : Fin m → Fin M =>
        (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
        19 * w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1).card).card ≤
      2 * (Finset.univ : Finset (Fin m → Fin M)).card := by
    intro ℓ
    let U_lt := Finset.univ.filter fun i : Fin m => rVec ℓ i < t ∧ 1 ≤ rVec ℓ i
    let U_eq := Finset.univ.filter fun i : Fin m => rVec ℓ i = t
    let B1 := (Finset.univ : Finset (Fin m → Fin M)).filter fun x =>
      (U_lt.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
      10 * w₀ ≤ (U_lt.filter fun i => rVec ℓ i = rankFn t (x i)).card
    let B2 := (Finset.univ : Finset (Fin m → Fin M)).filter fun x =>
      8 * w₀ ≤ (U_eq.filter fun i => rVec ℓ i = rankFn t (x i)).card
    have hsub : (Finset.univ.filter fun x : Fin m → Fin M =>
        (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
        19 * w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1).card) ⊆ B1 ∪ B2 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx.2 with ⟨hlt_w, hge_19⟩
      have heq_split : (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1) =
          (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)) ∪
          (U_lt.filter fun i => rVec ℓ i = rankFn t (x i)) ∪
          (U_eq.filter fun i => rVec ℓ i = rankFn t (x i)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, U_lt, U_eq]
        have hr_le := (rankFn_bounds ht (x i)).2
        have hr_ge := hrVec ℓ i
        omega
      have hcard_le : 19 * w₀ ≤
          (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card +
          (U_lt.filter fun i => rVec ℓ i = rankFn t (x i)).card +
          (U_eq.filter fun i => rVec ℓ i = rankFn t (x i)).card := by
        have hu1 := Finset.card_union_le
          ((Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)) ∪
            (U_lt.filter fun i => rVec ℓ i = rankFn t (x i)))
          (U_eq.filter fun i => rVec ℓ i = rankFn t (x i))
        have hu2 := Finset.card_union_le
          (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i))
          (U_lt.filter fun i => rVec ℓ i = rankFn t (x i))
        rw [← heq_split] at hu1
        omega
      have hlt_w' : (U_lt.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ :=
        lt_of_le_of_lt (Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩) hlt_w
      by_cases h10 : 10 * w₀ ≤ (U_lt.filter fun i => rVec ℓ i = rankFn t (x i)).card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt_w', h10⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩)
    have hb1 := bad_lt_count_le (w₀ := w₀) ht (rVec ℓ)
    have hb2 := bad_eq_count_le ht hm_lt hw₀ (rVec ℓ)
    have hcard_u : (Finset.univ.filter fun x : Fin m → Fin M =>
        (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
        19 * w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1).card).card ≤
        B1.card + B2.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
    calc 2 ^ (4 * w₀) * (Finset.univ.filter fun x : Fin m → Fin M =>
          (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
          19 * w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1).card).card
        ≤ 2 ^ (4 * w₀) * B1.card + 2 ^ (4 * w₀) * B2.card := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcard_u
      _ ≤ (Finset.univ : Finset (Fin m → Fin M)).card +
          (Finset.univ : Finset (Fin m → Fin M)).card := Nat.add_le_add hb1 hb2
      _ = 2 * (Finset.univ : Finset (Fin m → Fin M)).card := by ring
  have hall_bound : 2 ^ (4 * w₀) * allBad.card ≤
      2 * S * (Finset.univ : Finset (Fin m → Fin M)).card := by
    have hbu := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc 2 ^ (4 * w₀) * allBad.card
        ≤ 2 ^ (4 * w₀) * ∑ ℓ : Fin S,
            (Finset.univ.filter fun x : Fin m → Fin M =>
              (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
              19 * w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1).card).card :=
          Nat.mul_le_mul_left _ hbu
      _ = ∑ ℓ : Fin S, 2 ^ (4 * w₀) *
            (Finset.univ.filter fun x : Fin m → Fin M =>
              (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i)).card < w₀ ∧
              19 * w₀ ≤ (Finset.univ.filter fun i => rVec ℓ i < rankFn t (x i) + 1).card).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _ℓ : Fin S, (2 * (Finset.univ : Finset (Fin m → Fin M)).card) :=
          Finset.sum_le_sum fun ℓ _ => hℓ_bound ℓ
      _ = 2 * S * (Finset.univ : Finset (Fin m → Fin M)).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hpos_univ : 0 < (Finset.univ : Finset (Fin m → Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact pow_pos (pow_pos (by norm_num) (t - 1)) m
  have hlt_univ : allBad.card < (Finset.univ : Finset (Fin m → Fin M)).card := by
    have hlt_mul : 2 ^ (4 * w₀) * allBad.card <
        2 ^ (4 * w₀) * (Finset.univ : Finset (Fin m → Fin M)).card :=
      lt_of_le_of_lt hall_bound (Nat.mul_lt_mul_of_pos_right hsize hpos_univ)
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hex : ∃ x ∈ (Finset.univ : Finset (Fin m → Fin M)), x ∉ allBad := by
    by_contra hno
    push Not at hno
    have hle : (Finset.univ : Finset (Fin m → Fin M)).card ≤ allBad.card :=
      Finset.card_le_card fun x hx => hno x hx
    omega
  obtain ⟨x, _, hx_not⟩ := hex
  refine ⟨fun i => rankFn t (x i), fun i => rankFn_bounds ht (x i), fun ℓ => ?_⟩
  by_contra hneg
  push Not at hneg
  exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ℓ, hneg.1, hneg.2⟩)

/-! ## Section 3: Pseudo-Width Strengthening on `PCProof` -/

/-- Super-heavy pigeons of a positive-calculus clause `C`: `{ i | d i ≤ (C i).card }`. -/
def superHeavy {m n : Nat} (d : Fin m → Nat) (C : PClause m n) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => d i ≤ (C i).card

/-- Heavy pigeons of a positive-calculus clause `C`: `{ i | d i - δ < (C i).card }`. -/
def heavy {m n : Nat} (d : Fin m → Nat) (δ : Nat) (C : PClause m n) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => d i - δ < (C i).card

/-- Every super-heavy pigeon is heavy when `1 ≤ δ` and `δ ≤ d i`. -/
theorem superHeavy_subset_heavy {m n : Nat} {d : Fin m → Nat} {δ : Nat}
    (hδ1 : 1 ≤ δ) (hd : ∀ i, δ < d i) (C : PClause m n) :
    superHeavy d C ⊆ heavy d δ C := by
  intro i hi
  simp only [superHeavy, heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hdi := hd i
  omega

/-- Monotonicity of `heavy` under positive-calculus clause inclusion. -/
theorem heavy_mono {m n : Nat} (d : Fin m → Nat) (δ : Nat) {C₀ C : PClause m n}
    (hsub : pClauseSubset C₀ C) :
    heavy d δ C₀ ⊆ heavy d δ C := by
  intro i hi
  simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_lt_of_le hi (Finset.card_le_card (hsub i))

/-- Pseudo-width `w_{d, δ}(C) = (heavy d δ C).card` of a positive-calculus clause. -/
def pcClausePseudoWidth {m n : Nat} (d : Fin m → Nat) (δ : Nat) (C : PClause m n) : Nat :=
  (heavy d δ C).card

/-- Pseudo-width of a positive-calculus proof: max `pcClausePseudoWidth` over its steps. -/
def pcPseudoWidth {m n : Nat} (d : Fin m → Nat) (δ : Nat) {axioms : PClause m n → Bool}
    (P : PCProof m n axioms) : Nat :=
  P.steps.foldl (fun acc s => max acc (pcClausePseudoWidth d δ s.clause)) 0

/-- Every step in `P` has `pcClausePseudoWidth` bounded by `pcPseudoWidth d δ P`. -/
theorem pcClausePseudoWidth_le_pcPseudoWidth {m n : Nat} (d : Fin m → Nat) (δ : Nat)
    {axioms : PClause m n → Bool} (P : PCProof m n axioms) {s : PCStep m n} (hs : s ∈ P.steps) :
    pcClausePseudoWidth d δ s.clause ≤ pcPseudoWidth d δ P := by
  have haux : ∀ (steps : List (PCStep m n)) (init : Nat),
      (init ≤ steps.foldl (fun acc x => max acc (pcClausePseudoWidth d δ x.clause)) init) ∧
      (∀ x ∈ steps, pcClausePseudoWidth d δ x.clause ≤
        steps.foldl (fun acc y => max acc (pcClausePseudoWidth d δ y.clause)) init) := by
    intro steps
    induction steps with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons x xs ih =>
        intro init
        have hrec := ih (max init (pcClausePseudoWidth d δ x.clause))
        refine ⟨(le_max_left _ _).trans hrec.1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hxs
        · exact (le_max_right _ _).trans hrec.1
        · exact hrec.2 y hxs
  exact (haux P.steps 0).2 s hs

/-- Upper bound on `pcPseudoWidth` when every step has pseudo-width `≤ B`. -/
theorem pcPseudoWidth_le_of_forall {m n : Nat} (d : Fin m → Nat) (δ : Nat)
    {axioms : PClause m n → Bool} (P : PCProof m n axioms) {B : Nat}
    (hall : ∀ s ∈ P.steps, pcClausePseudoWidth d δ s.clause ≤ B) :
    pcPseudoWidth d δ P ≤ B := by
  have haux : ∀ (steps : List (PCStep m n)) (init : Nat),
      init ≤ B → (∀ s ∈ steps, pcClausePseudoWidth d δ s.clause ≤ B) →
      steps.foldl (fun acc s => max acc (pcClausePseudoWidth d δ s.clause)) init ≤ B := by
    intro steps
    induction steps with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
        intro init hi hall'
        exact ih _ (max_le hi (hall' x List.mem_cons_self))
          (fun s hs => hall' s (List.mem_cons_of_mem x hs))
  exact haux P.steps 0 (Nat.zero_le B) hall

/-- Strengthen a positive-calculus clause `C` to a chosen pigeon subset `W`. -/
def restrictPClause {m n : Nat} (W : Finset (Fin m)) (C : PClause m n) : PClause m n :=
  fun i => if i ∈ W then C i else ∅

/-- `restrictPClause W C` is a subclause of `C`. -/
theorem restrictPClause_subset {m n : Nat} (W : Finset (Fin m)) (C : PClause m n) :
    pClauseSubset (restrictPClause W C) C := by
  intro i
  dsimp only [restrictPClause]
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.empty_subset _

/-- `superHeavy` and `heavy` of `restrictPClause W C` equal `W` whenever `W ⊆ superHeavy d C` and
`δ < d i`. -/
theorem restrictPClause_heavy_eq {m n : Nat} {d : Fin m → Nat} {δ : Nat}
    (hδ1 : 1 ≤ δ) (hd : ∀ i, δ < d i) {C : PClause m n} {W : Finset (Fin m)}
    (hW : W ⊆ superHeavy d C) :
    superHeavy d (restrictPClause W C) = W ∧ heavy d δ (restrictPClause W C) = W := by
  constructor
  · ext i
    rw [superHeavy, Finset.mem_filter]
    dsimp only [restrictPClause]
    by_cases hi : i ∈ W
    · simp only [Finset.mem_univ, true_and, hi, ↓reduceIte, iff_true]
      exact (Finset.mem_filter.mp (hW hi)).2
    · simp only [Finset.mem_univ, true_and, hi, ↓reduceIte, Finset.card_empty, iff_false]
      have hdi := hd i
      omega
  · ext i
    rw [heavy, Finset.mem_filter]
    dsimp only [restrictPClause]
    by_cases hi : i ∈ W
    · simp only [Finset.mem_univ, true_and, hi, ↓reduceIte, iff_true]
      have hsh := (Finset.mem_filter.mp (hW hi)).2
      have hdi := hd i
      omega
    · simp only [Finset.mem_univ, true_and, hi, ↓reduceIte, Finset.card_empty, iff_false]
      exact Nat.not_lt_zero _

/-- Extended axiom predicate admitting both base `FPHP` positive-calculus axioms and cut axioms
`a ∈ A`. -/
def pcAxiomsWithCut (m n : Nat) (A : List (PClause m n)) (C : PClause m n) : Bool :=
  isFPHPPCAxiom m n C || decide (C ∈ A)

private noncomputable def strengthenPCStep {m n : Nat} (d : Fin m → Nat) (w₀ : Nat)
    (prev' : List (PClause m n)) (s : PCStep m n) : PCStep m n × List (PClause m n) :=
  by
    classical
    exact if h : w₀ ≤ (superHeavy d s.clause).card then
      let W := Classical.choose (Finset.exists_subset_card_eq h)
      let c' := restrictPClause W s.clause
      (.axiomClause c', [c'])
    else
      match s with
      | .axiomClause c0 => (.axiomClause c0, [])
      | .weaken idx _ =>
          match prev'[idx]? with
          | some c0' => (.weaken idx c0', [])
          | none => (.axiomClause s.clause, [])
      | .resolve i₀ iL iR _ =>
          match prev'[iL]?, prev'[iR]? with
          | some cL', some cR' =>
              let res : PClause m n := fun i => if i = i₀ then cL' i₀ ∩ cR' i₀ else cL' i ∪ cR' i
              (.resolve i₀ iL iR res, [])
          | _, _ => (.axiomClause s.clause, [])

private noncomputable def strengthenPCSteps {m n : Nat} (d : Fin m → Nat) (w₀ : Nat) :
    List (PClause m n) → List (PCStep m n) → List (PCStep m n) × List (PClause m n)
  | _, [] => ([], [])
  | prev', s :: ss =>
      let p := strengthenPCStep d w₀ prev' s
      let rest := strengthenPCSteps d w₀ (prev' ++ [p.1.clause]) ss
      (p.1 :: rest.1, p.2 ++ rest.2)

private theorem strengthenPCStep_axioms_len {m n : Nat} (d : Fin m → Nat) (w₀ : Nat)
    (prev' : List (PClause m n)) (s : PCStep m n) :
    (strengthenPCStep d w₀ prev' s).2.length ≤ 1 := by
  classical
  unfold strengthenPCStep
  split_ifs
  · simp
  · cases s with
    | axiomClause _ => simp
    | weaken idx _ =>
        dsimp only
        cases prev'[idx]? <;> simp
    | resolve i₀ iL iR _ =>
        dsimp only
        cases prev'[iL]? with
        | none => simp
        | some _ => cases prev'[iR]? <;> simp

private theorem strengthenPCSteps_lengths {m n : Nat} (d : Fin m → Nat) (w₀ : Nat) :
    ∀ (prev' : List (PClause m n)) (ss : List (PCStep m n)),
      (strengthenPCSteps d w₀ prev' ss).1.length = ss.length ∧
      (strengthenPCSteps d w₀ prev' ss).2.length ≤ ss.length
  | _, [] => ⟨rfl, le_rfl⟩
  | prev', s :: ss => by
      dsimp only [strengthenPCSteps]
      have hrec := strengthenPCSteps_lengths d w₀
        (prev' ++ [(strengthenPCStep d w₀ prev' s).1.clause]) ss
      have hax := strengthenPCStep_axioms_len d w₀ prev' s
      refine ⟨by simp [hrec.1], ?_⟩
      rw [List.length_append, List.length_cons]
      omega

private def PCStrengthenInv {m n : Nat} (prev prev' : List (PClause m n)) : Prop :=
  prev'.length = prev.length ∧
    ∀ (idx : Nat) (c : PClause m n), prev[idx]? = some c →
      ∃ c' : PClause m n, prev'[idx]? = some c' ∧ pClauseSubset c' c

private theorem pcStrengthenInv_snoc {m n : Nat} {prev prev' : List (PClause m n)}
    (hinv : PCStrengthenInv prev prev') {c c' : PClause m n} (hsub : pClauseSubset c' c) :
    PCStrengthenInv (prev ++ [c]) (prev' ++ [c']) := by
  refine ⟨by simp [hinv.1], fun j cj hget => ?_⟩
  rcases Nat.lt_or_ge j prev.length with hlt | hge
  · have hlt' : j < prev'.length := hinv.1.symm ▸ hlt
    rw [List.getElem?_append_left hlt] at hget
    obtain ⟨cj', hget', hsub'⟩ := hinv.2 j cj hget
    exact ⟨cj', by rw [List.getElem?_append_left hlt']; exact hget', hsub'⟩
  · have hj_lt : j < (prev ++ [c]).length := (List.getElem?_eq_some_iff.mp hget).1
    rw [List.length_append, List.length_singleton] at hj_lt
    have hj_eq : j = prev.length := by omega
    subst hj_eq
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hget
    have hcj : cj = c := Option.some.inj hget.symm
    subst hcj
    refine ⟨c', ?_, hsub⟩
    rw [List.getElem?_append_right hinv.1.le, hinv.1, Nat.sub_self, List.getElem?_cons_zero]

private theorem strengthenPCSteps_spec {m n : Nat} {d : Fin m → Nat} {δ w₀ B : Nat}
    (hδ1 : 1 ≤ δ) (hd : ∀ i, δ < d i) (hw₀B : w₀ ≤ B) :
    ∀ (prev prev' : List (PClause m n)) (ss : List (PCStep m n)),
      PCStrengthenInv prev prev' →
      pcStepsValid (isFPHPPCAxiom m n) prev ss = true →
      (∀ s ∈ ss, w₀ ≤ (superHeavy d s.clause).card ∨
        pcClausePseudoWidth d δ s.clause ≤ B) →
      let res := strengthenPCSteps d w₀ prev' ss
      (∀ a ∈ res.2, (superHeavy d a).card = w₀ ∧ ∀ i ∉ superHeavy d a, a i = ∅) ∧
      ((∀ A : List (PClause m n), (∀ a ∈ res.2, a ∈ A) →
        pcStepsValid (pcAxiomsWithCut m n A) prev' res.1 = true) ∧
      ((∀ s' ∈ res.1, pcClausePseudoWidth d δ s'.clause ≤ B) ∧
      (∀ (hne : ss ≠ []) (hne' : res.1 ≠ []),
        pClauseSubset (res.1.getLast hne').clause (ss.getLast hne).clause))) := by
  classical
  intro prev prev' ss
  induction ss generalizing prev prev' with
  | nil =>
      intro _ _ _
      dsimp only [strengthenPCSteps]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ _; rfl
      · intro _ h; cases h
      · intro h; exact absurd rfl h
  | cons s ss ih =>
      intro hinv hval hcase
      simp only [pcStepsValid, Bool.and_eq_true] at hval
      dsimp only [strengthenPCSteps]
      by_cases hsh : w₀ ≤ (superHeavy d s.clause).card
      · set W := Classical.choose (Finset.exists_subset_card_eq hsh)
        have hWspec := Classical.choose_spec (Finset.exists_subset_card_eq hsh)
        set c' := restrictPClause W s.clause
        have hp_eq : strengthenPCStep d w₀ prev' s = (.axiomClause c', [c']) := by
          unfold strengthenPCStep; simp only [hsh, ↓reduceDIte, W, c']
        rw [hp_eq]
        dsimp only
        have hsub : pClauseSubset c' s.clause := restrictPClause_subset W s.clause
        have hheq := restrictPClause_heavy_eq hδ1 hd hWspec.1
        have hrec := ih (prev ++ [s.clause]) (prev' ++ [c']) (pcStrengthenInv_snoc hinv hsub)
          hval.2 (fun x hx => hcase x (List.mem_cons_of_mem s hx))
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with ha1 | ha2
          · rw [List.mem_singleton.mp ha1]
            refine ⟨by rw [hheq.1, hWspec.2], fun i hi => ?_⟩
            rw [hheq.1] at hi
            dsimp only [c', restrictPClause]
            split_ifs with h
            · exact False.elim (hi h)
            · rfl
          · exact hrec.1 a ha2
        · intro A hA
          simp only [pcStepsValid, Bool.and_eq_true, PCStep.isValid, PCStep.clause,
            pcAxiomsWithCut, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨Or.inr (hA c' (List.mem_append_left _ List.mem_cons_self)),
            hrec.2.1 A (fun a ha => hA a (List.mem_append_right _ ha))⟩
        · intro s' hs'
          rcases List.mem_cons.mp hs' with rfl | hs'2
          · dsimp only [PCStep.clause]
            rw [pcClausePseudoWidth, hheq.2, hWspec.2]
            exact hw₀B
          · exact hrec.2.2.1 s' hs'2
        · intro _ _
          cases ss with
          | nil => simpa [strengthenPCSteps, PCStep.clause] using hsub
          | cons s2 ss2 =>
              have hne_tail : (s2 :: ss2) ≠ [] := List.cons_ne_nil _ _
              have hne'_tail : (strengthenPCSteps d w₀ (prev' ++ [c']) (s2 :: ss2)).1 ≠ [] := by
                intro he
                have hlen := (strengthenPCSteps_lengths d w₀ (prev' ++ [c']) (s2 :: ss2)).1
                rw [he] at hlen; simp at hlen
              simp only [PCStep.clause]
              rw [List.getLast_cons hne'_tail, List.getLast_cons hne_tail]
              exact hrec.2.2.2 hne_tail hne'_tail
      · have hB : pcClausePseudoWidth d δ s.clause ≤ B :=
          (hcase s List.mem_cons_self).resolve_left hsh
        set s' := (strengthenPCStep d w₀ prev' s).1
        have hax_nil : (strengthenPCStep d w₀ prev' s).2 = [] := by
          unfold strengthenPCStep
          simp only [hsh, ↓reduceDIte]
          cases s with
          | axiomClause _ => rfl
          | weaken idx _ => dsimp only; cases prev'[idx]? <;> rfl
          | resolve i₀ iL iR _ =>
              dsimp only
              cases prev'[iL]? with
              | none => rfl
              | some _ => cases prev'[iR]? <;> rfl
        have hstep_ok : pClauseSubset s'.clause s.clause ∧
            ∀ A : List (PClause m n), s'.isValid (pcAxiomsWithCut m n A) prev' = true := by
          dsimp only [s']
          unfold strengthenPCStep
          simp only [hsh, ↓reduceDIte]
          cases s with
          | axiomClause c0 =>
              exact ⟨fun _ => Finset.Subset.rfl, fun A => by
                simp only [PCStep.isValid, pcAxiomsWithCut, Bool.or_eq_true]
                exact Or.inl hval.1⟩
          | weaken idx c =>
              dsimp only [PCStep.isValid] at hval
              cases hget : prev[idx]? with
              | none => rw [hget] at hval; cases hval.1
              | some c₀ =>
                  rw [hget] at hval
                  have hsub0 : pClauseSubset c₀ c := of_decide_eq_true hval.1
                  obtain ⟨c₀', hget', hsub'⟩ := hinv.2 idx c₀ hget
                  dsimp only
                  rw [hget']
                  refine ⟨fun i => (hsub' i).trans (hsub0 i), fun _ => ?_⟩
                  simp only [PCStep.isValid]
                  rw [hget']
                  exact decide_eq_true (fun _ => Finset.Subset.rfl)
          | resolve i₀ iL iR c =>
              dsimp only [PCStep.isValid] at hval
              cases hL : prev[iL]? with
              | none => rw [hL] at hval; cases hval.1
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hval; cases hval.1
                  | some cR =>
                      rw [hL, hR, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
                      obtain ⟨cL', hgetL', hsubL⟩ := hinv.2 iL cL hL
                      obtain ⟨cR', hgetR', hsubR⟩ := hinv.2 iR cR hR
                      dsimp only
                      rw [hgetL', hgetR']
                      refine ⟨fun i => ?_, fun _ => ?_⟩
                      · dsimp only [PCStep.clause]
                        by_cases hi : i = i₀
                        · subst hi
                          simp only [↓reduceIte]
                          exact (Finset.inter_subset_inter (hsubL i) (hsubR i)).trans hval.1.2
                        · simp only [hi, ↓reduceIte]
                          exact Finset.union_subset (hval.1.1 i hi).1
                            (hval.1.1 i hi).2 |>.trans'
                            (Finset.union_subset_union (hsubL i) (hsubR i))
                      · simp only [PCStep.isValid]
                        rw [hgetL', hgetR', Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
                        refine ⟨fun i _ => ⟨?_, ?_⟩, ?_⟩
                        · intro j hj; simp [show i ≠ i₀ from ‹_›, hj]
                        · intro j hj; simp [show i ≠ i₀ from ‹_›, hj]
                        · simp
        rw [hax_nil, List.nil_append]
        have hsub := hstep_ok.1
        have hpw' : pcClausePseudoWidth d δ s'.clause ≤ B :=
          (Finset.card_le_card (heavy_mono d δ hsub)).trans hB
        have hrec := ih (prev ++ [s.clause]) (prev' ++ [s'.clause])
          (pcStrengthenInv_snoc hinv hsub) hval.2 (fun x hx => hcase x (List.mem_cons_of_mem s hx))
        refine ⟨hrec.1, ?_, ?_, ?_⟩
        · intro A hA
          simp only [pcStepsValid, Bool.and_eq_true]
          exact ⟨hstep_ok.2 A, hrec.2.1 A hA⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx2
          · exact hpw'
          · exact hrec.2.2.1 x hx2
        · intro _ _
          cases ss with
          | nil => simpa [strengthenPCSteps] using hsub
          | cons s2 ss2 =>
              have hne_tail : (s2 :: ss2) ≠ [] := List.cons_ne_nil _ _
              have hne'_tail :
                  (strengthenPCSteps d w₀ (prev' ++ [s'.clause]) (s2 :: ss2)).1 ≠ [] := by
                intro he
                have hlen := (strengthenPCSteps_lengths d w₀ (prev' ++ [s'.clause]) (s2 :: ss2)).1
                rw [he] at hlen; simp at hlen
              rw [List.getLast_cons hne'_tail, List.getLast_cons hne_tail]
              exact hrec.2.2.2 hne_tail hne'_tail

/-- **Filtered Pseudo-Width Reduction (`fphp_pc_filter_to_low_pseudowidth`):**
Given `0 < n`, `4 ≤ m`, `t = Nat.log2 m`, `2 ≤ δ`, `(t + 1) * δ ≤ n`, `4 ≤ w₀`, and any
`PCProof m n (isFPHPPCAxiom m n)` `P` with `2 * P.size < 2 ^ (4 * w₀)`, there exist pigeon
thresholds `d : Fin m → Nat` (`δ < d i ≤ n`), a cut-axiom list `A` (`A.length ≤ P.size`) where
every `a ∈ A` has `(superHeavy d a).card = w₀` and vanishes outside `superHeavy d a`, and a
positive-calculus refutation `P'` of `pcAxiomsWithCut m n A` of pseudo-width at most `19 * w₀`. -/
theorem fphp_pc_filter_to_low_pseudowidth {m n w₀ δ : Nat} (_hn : 0 < n) (hm : 4 ≤ m)
    (hδ2 : 2 ≤ δ) (hδn : (Nat.log2 m + 1) * δ ≤ n) (hw₀ : 4 ≤ w₀)
    (P : PCProof m n (isFPHPPCAxiom m n)) (hsize : 2 * P.size < 2 ^ (4 * w₀)) :
    ∃ (d : Fin m → Nat) (A : List (PClause m n)) (P' : PCProof m n (pcAxiomsWithCut m n A)),
      (∀ i : Fin m, δ < d i ∧ d i ≤ n) ∧
      A.length ≤ P.size ∧
      (∀ a ∈ A, (superHeavy d a).card = w₀ ∧ ∀ i ∉ superHeavy d a, a i = ∅) ∧
      pcPseudoWidth d δ P' ≤ 19 * w₀ := by
  let t := Nat.log2 m
  have ht1 : 1 ≤ t := by
    dsimp only [t]
    have hm1 : 2 ≤ m := by omega
    have hlog := Nat.log2_self_le (by omega : m ≠ 0)
    by_contra h0
    have hzero : Nat.log2 m = 0 := by omega
    have hm_lt : m < 2 ^ (0 + 1) := (Nat.log2_lt (by omega)).mp (by omega)
    omega
  have hm_lt : m < 4 * 2 ^ (t - 1) := by
    have hm_log : m < 2 ^ (t + 1) := (Nat.log2_lt (by omega)).mp (by dsimp only [t]; omega)
    have hpow : 2 ^ (t + 1) = 4 * 2 ^ (t - 1) := by
      rw [show t + 1 = 2 + (t - 1) by omega, Nat.pow_add]
    omega
  let rVec : Fin P.size → Fin m → Nat := fun ℓ i =>
    (n - (P.steps[ℓ.val].clause i).card) / δ + 1
  obtain ⟨r, hr_bounds, hr_filt⟩ :=
    pigeon_filter_nat ht1 hm_lt hw₀ hsize rVec (fun _ _ => Nat.succ_pos _)
  let d : Fin m → Nat := fun i => n - δ * (r i - 1)
  have hd_bounds : ∀ i : Fin m, δ < d i ∧ d i ≤ n := by
    intro i
    have hr1 := (hr_bounds i).1
    have hrt := (hr_bounds i).2
    have hmul : δ * (r i - 1) ≤ δ * (t - 1) := Nat.mul_le_mul_left δ (by omega)
    have hδt : δ * (t - 1) + δ ≤ δ * t := by
      have h1 : δ * (t - 1) + δ = δ * (t - 1 + 1) := by ring
      rw [h1, show t - 1 + 1 = t by omega]
    have ht_le : δ * (t + 1) ≤ n := by simpa [Nat.mul_comm] using hδn
    have hsub : δ * t + δ ≤ n := by
      calc δ * t + δ = δ * (t + 1) := by ring
        _ ≤ n := ht_le
    dsimp only [d]
    omega
  have hcase : ∀ s ∈ P.steps,
      w₀ ≤ (superHeavy d s.clause).card ∨ pcClausePseudoWidth d δ s.clause ≤ 19 * w₀ := by
    intro s hs
    obtain ⟨idx, hidx, hs_eq⟩ := List.getElem_of_mem hs
    let ℓ : Fin P.size := ⟨idx, hidx⟩
    rcases hr_filt ℓ with h1 | h2
    · left
      refine h1.trans (Finset.card_le_card fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rVec, ℓ, hs_eq] at hi
      simp only [superHeavy, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiv_lt : (n - (s.clause i).card) / δ < r i - 1 := by omega
      have hlt_mul : n - (s.clause i).card < δ * (r i - 1) := by
        rw [Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < δ)).mp hdiv_lt
      have hcard_le : (s.clause i).card ≤ n := by
        simpa using Finset.card_le_univ (s.clause i)
      dsimp only [d]
      omega
    · right
      refine (le_of_lt ((Finset.card_le_card fun i hi => ?_).trans_lt h2))
      simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rVec, ℓ, hs_eq]
      have hcard_le : (s.clause i).card ≤ n := by
        simpa using Finset.card_le_univ (s.clause i)
      have hri1 := (hr_bounds i).1
      have hrt := (hr_bounds i).2
      have hd_sub : d i - δ = n - δ * r i := by
        dsimp only [d]
        have h1 : δ * (r i - 1) + δ = δ * r i := by
          calc δ * (r i - 1) + δ = δ * ((r i - 1) + 1) := by ring
            _ = δ * r i := by rw [Nat.sub_add_cancel hri1]
        omega
      rw [hd_sub] at hi
      have hri_lt : δ * r i ≤ n := by
        have h1 : δ * r i ≤ δ * t := Nat.mul_le_mul_left δ hrt
        have ht_le : δ * (t + 1) ≤ n := by simpa [Nat.mul_comm] using hδn
        have h2 : δ * t ≤ δ * (t + 1) := Nat.mul_le_mul_left δ (Nat.le_succ t)
        omega
      have hsub_lt : n - (s.clause i).card < r i * δ := by rw [Nat.mul_comm]; omega
      have hdiv_lt : (n - (s.clause i).card) / δ < r i :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < δ)).mpr hsub_lt
      omega
  have hw₀B : w₀ ≤ 19 * w₀ := by omega
  have hspec := strengthenPCSteps_spec (by omega : 1 ≤ δ) (fun i => (hd_bounds i).1) hw₀B
    [] [] P.steps ⟨rfl, fun _ _ h => by simp at h⟩ P.valid hcase
  have hlens := strengthenPCSteps_lengths d w₀ [] P.steps
  set res := strengthenPCSteps d w₀ [] P.steps
  have hne' : res.1 ≠ [] := by
    intro he
    have hlen := hlens.1
    rw [he, List.length_nil] at hlen
    exact P.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  have hlast' : (res.1.getLast hne').clause = pClauseNil m n := by
    have hsub := hspec.2.2.2 P.nonempty hne'
    rw [P.last_nil] at hsub
    ext i j
    constructor
    · intro hj; exact False.elim (Finset.notMem_empty j (hsub i hj))
    · intro hj; exact False.elim (Finset.notMem_empty j hj)
  let P' : PCProof m n (pcAxiomsWithCut m n res.2) :=
    { steps := res.1
      valid := hspec.2.1 res.2 (fun _ h => h)
      nonempty := hne'
      last_nil := hlast' }
  exact ⟨d, res.2, P', hd_bounds, hlens.2, hspec.1,
    pcPseudoWidth_le_of_forall d δ P' hspec.2.2.1⟩

end PNP.RazborovPigeonFilterPseudoWidthCore
