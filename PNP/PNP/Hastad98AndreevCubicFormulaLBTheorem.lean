/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Hastad98FormulaShrinkCore
import PNP.Hastad98RestrictionShrink2Core

/-!
# Håstad (1998) Shrinkage Exponent `Γ = 2` and `Ω(n^{3 - o(1)})` Andreev Formula Lower Bound

This module packages the two landmark theorems of Johan Håstad,
*The Shrinkage Exponent of de Morgan Formulas is 2*, SIAM Journal on Computing 27(1):48–64 (1998),
`doi:10.1137/s0097539794261556` (preliminary version FOCS '93, pp. 114–123,
`doi:10.1109/sfcs.1993.366876`), together with concrete non-vacuity and basis-separation witnesses.

## Main Results

1. **Shrinkage Exponent `Γ = 2` (`Section 1`):**
   - `hastad98_shrinkage_exponent_eq_two`: conjoins the unconditional quadratic upper bound
     `𝔼_{R_p}[L*(φ|_ρ)] ≤ 10⁹ · p² · (log(1/p) + 2)² · L(φ) + 2`, the matching exact lower-bound
     witness `𝔼_{R_p}[L*(PARITY_{2^k}|_ρ)] ≥ p² · L*(PARITY_{2^k})`, and the strict impossibility
     of any super-quadratic exponent `2 + ε` (`ε > 0`).
   - `hastad98_quadratic_shrinkage_with_sqrt`: equivalent additive form with `p · √L(φ) + 1`.
2. **Near-Cubic `Ω(n^{3 - o(1)})` Andreev Formula Lower Bound (`Section 2`):**
   - `hastad98_andreev_parametric_lb`: parametric restriction lower bound for `andreevFn k m`
     at `p = (log(2k) + 1) / m`.
   - `hastad98_andreev_near_cubic_formula_lb`: for every `k ≥ 8`, setting `m = ⌊2^k / k⌋` and
     `n = 2^k + k · m`, every De Morgan formula computing `andreevFn k m` has leaf size at least
     `n³ / (4096 · 10⁹ · (log n + 2)⁷)`.
   - `hastad98_andreev_beats_any_subcubic_exponent`: for every `ε > 0` and `C > 0`, there exists
     `k ≥ 8` with `C · n^{3 - ε} < L*(Andreev_{k, ⌊2^k / k⌋})`.
3. **Non-Vacuity, Sharpness, General Circuit Upper Bound, and `U_2` vs. `B_2` Separation (`Section 3`):**
   - Explicit `PARITY_4` (`L* = 16`) and `PARITY_8` (`L* = 64`) De Morgan witnesses plus
     Khrapchenko's `n² ≤ L*(PARITY_n)`.
   - Explicit linear-size (`≤ 7 · n + 5`) acyclic Boolean DAG circuit computing `andreevFn k m`,
     contrasting `O(n)` general circuit size with `Ω(n^{3 - o(1)})` De Morgan formula size.
   - Explicit `B_2` (full binary basis with `XOR`) linear-size `n`-leaf formula for `PARITY_n`,
     contrasting linear `B_2` size with exact `(2^k)²` De Morgan (`U_2`) leaf size.
-/

namespace PNP.Hastad98AndreevCubicFormulaLBTheorem

open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core

/-! ## Section 1: Flagship Shrinkage Exponent `Γ = 2` Theorem -/

/-- Additive-`p √L` presentation of Håstad's quadratic shrinkage upper bound:
for every De Morgan formula `φ : DMFormula n` and `p ∈ (0, 1]`,
`𝔼_{R_p}[L*(φ|_ρ)] ≤ 10⁹ · (p² · L(φ) · (log(1/p) + 2)² + p · √(L(φ)) + 1)`. -/
theorem hastad98_quadratic_shrinkage_with_sqrt {n : Nat} (φ : DMFormula n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ)) ≤
      (10 ^ 9 : ℝ) *
        (p ^ 2 * (φ.leafSize : ℝ) * (Real.log (1 / p) + 2) ^ 2 +
          p * Real.sqrt (φ.leafSize : ℝ) + 1) := by
  have h := hastad98_quadratic_shrinkage φ hp0 hp1
  have hsqrt_nn : 0 ≤ p * Real.sqrt (φ.leafSize : ℝ) :=
    mul_nonneg (le_of_lt hp0) (Real.sqrt_nonneg _)
  have h1 : (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * (φ.leafSize : ℝ) + 2 ≤
      (10 ^ 9 : ℝ) *
        (p ^ 2 * (φ.leafSize : ℝ) * (Real.log (1 / p) + 2) ^ 2 +
          p * Real.sqrt (φ.leafSize : ℝ) + 1) := by
    nlinarith
  exact le_trans h h1

/-- **Håstad (1998) Shrinkage Exponent `Γ = 2` Theorem:**
Unconditionally establishes that the De Morgan formula shrinkage exponent under `R_p` is `2`:
1. Every De Morgan formula `φ` shrinks by `O(p² · (log(1/p) + 2)² · L(φ) + 2)` under `R_p`.
2. `PARITY_{2^k}` achieves the matching quadratic lower bound `𝔼[L*(PARITY_{2^k}|_ρ)] ≥ p² · L*`.
3. No super-quadratic exponent `2 + ε` (`ε > 0`) can hold uniformly across all formulas and `p`. -/
theorem hastad98_shrinkage_exponent_eq_two :
    (∀ {n : Nat} (φ : DMFormula n) {p : ℝ}, 0 < p → p ≤ 1 →
      restrExpect p (fun ρ => (minLeafSize (restrictEval φ.eval ρ) : ℝ)) ≤
        (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * (φ.leafSize : ℝ) + 2) ∧
    (∀ (k : Nat) {p : ℝ}, 0 ≤ p → p ≤ 1 →
      p ^ 2 * (minLeafSize (parityFn (2 ^ k)) : ℝ) ≤
        restrExpect p (fun ρ => (minLeafSize (restrictEval (parityFn (2 ^ k)) ρ) : ℝ))) ∧
    (∀ {ε C C₀ : ℝ}, 0 < ε → 0 ≤ C → 0 ≤ C₀ →
      ∃ (k : Nat) (p : ℝ), 0 < p ∧ p ≤ 1 ∧
        C * p ^ ((2 : ℝ) + ε) * ((parityPow2Formula k).leafSize : ℝ) + C₀ <
          restrExpect p (fun ρ => (minLeafSize (restrictEval (parityPow2Formula k).eval ρ) : ℝ))) :=
  ⟨fun {_} φ {_} hp0 hp1 => hastad98_quadratic_shrinkage φ hp0 hp1,
   fun k {_} hp0 hp1 => hastad98_parityPow2_shrinkage_tight k hp0 hp1,
   fun hε hC hC₀ => hastad98_no_superquadratic_shrinkage hε hC hC₀⟩

/-! ## Section 2: Håstad (1998) `Ω(n^{3 - o(1)})` Andreev Formula Lower Bound -/

/-- **Parametric Håstad–Andreev Restriction Lower Bound:**
For every `k ≥ 4` and block size `m ≥ 4 * k`, setting `p = (log(2k) + 1) / m` yields
`((⌊2^k / (2 ⌊log₂ k⌋ + 8)⌋) / 2 - 2) / (10⁹ · p² · (log(1/p) + 2)²) ≤ L*(Andreev_{k, m})`. -/
theorem hastad98_andreev_parametric_lb {k m : Nat} (hk : 4 ≤ k) (hm : 4 * k ≤ m) :
    let p : ℝ := (Real.log (2 * (k : ℝ)) + 1) / (m : ℝ)
    (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) / 2 - 2) /
        ((10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2) ≤
      (minLeafSize (andreevFn k m) : ℝ) := by
  intro p
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (2 * (k : ℝ)) := by
    apply Real.log_pos; exact_mod_cast (by omega : 1 < 2 * k)
  have hlog_le : Real.log (2 * (k : ℝ)) + 1 ≤ 2 * (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos h2k_pos]
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hm_pos]
    have hm_ge : 4 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpow_le : (1 - p) ^ m ≤ Real.exp (-(p * (m : ℝ))) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
      _ = Real.exp ((m : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(p * (m : ℝ))) := by ring_nf
  have hpm : p * (m : ℝ) = Real.log (2 * (k : ℝ)) + 1 := by
    dsimp only [p]; field_simp
  have hexp_bound : (k : ℝ) * (1 - p) ^ m ≤ 1 / 2 := by
    have he1 : Real.exp (-(Real.log (2 * (k : ℝ)) + 1)) ≤ 1 / (2 * (k : ℝ)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log h2k_pos]
      have he : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      calc (2 * (k : ℝ))⁻¹ * Real.exp (-1) ≤ (2 * (k : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = 1 / (2 * (k : ℝ)) := by ring
    calc (k : ℝ) * (1 - p) ^ m
        ≤ (k : ℝ) * Real.exp (-(p * (m : ℝ))) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hk_pos)
      _ = (k : ℝ) * Real.exp (-(Real.log (2 * (k : ℝ)) + 1)) := by rw [hpm]
      _ ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) := mul_le_mul_of_nonneg_left he1 (le_of_lt hk_pos)
      _ = 1 / 2 := by field_simp
  have hB_ge2 : (2 : ℝ) ≤ Real.log (1 / p) + 2 := by
    linarith [Real.log_nonneg ((one_le_div hp_pos).mpr hp1)]
  have hF_pos : 0 < (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 := by positivity
  have hred := andreev_lb_of_shrinkage (k := k) (m := m) hk (le_of_lt hp_pos) hp1 hF_pos
    (C := 2) (fun g => hastad98_quadratic_shrinkage_minLeafSize g hp_pos hp1)
  have hS_nn : (0 : ℝ) ≤ ((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) := Nat.cast_nonneg _
  calc (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) / 2 - 2) /
          ((10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2)
      ≤ (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) * (1 - (k : ℝ) * (1 - p) ^ m) - 2) /
          ((10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hF_pos); nlinarith
    _ ≤ (minLeafSize (andreevFn k m) : ℝ) := hred

private theorem four_sq_le_pow2 : ∀ {k : Nat}, 8 ≤ k → 4 * k ^ 2 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      have hsq : 4 * (j + 1) ^ 2 ≤ 2 * (4 * j ^ 2) := by nlinarith
      calc 4 * (j + 1) ^ 2 ≤ 2 * (4 * j ^ 2) := hsq
        _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (j + 1) := by rw [pow_succ]; ring

/-- **Håstad (1998) Near-Cubic `Ω(n^{3 - o(1)})` Explicit De Morgan Formula Lower Bound:**
For every `k ≥ 8`, setting `m := 2 ^ k / k` and input length `n := 2 ^ k + k * m` (satisfying
`2 ^ k ≤ n ≤ 2 * 2 ^ k`), every De Morgan formula computing `andreevFn k m` has leaf size at least
`n³ / (4096 · 10⁹ · (log n + 2)⁷)`. -/
theorem hastad98_andreev_near_cubic_formula_lb {k : Nat} (hk : 8 ≤ k) :
    let m : Nat := 2 ^ k / k
    let n : Nat := 2 ^ k + k * m
    (n : ℝ) ^ 3 / ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) ≤
      (minLeafSize (andreevFn k m) : ℝ) := by
  intro m n
  have h4sq : 4 * k ^ 2 ≤ 2 ^ k := four_sq_le_pow2 hk
  have hm_ge_4k : 4 * k ≤ m := by
    dsimp only [m]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by nlinarith)
  have hpara := hastad98_andreev_parametric_lb (k := k) (m := m) (by omega) hm_ge_4k
  set p : ℝ := (Real.log (2 * (k : ℝ)) + 1) / (m : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2k_pos : (0 : ℝ) < (2 ^ k : Nat) := by positivity
  have hkm_le : k * m ≤ 2 ^ k := Nat.mul_div_le (2 ^ k) k
  have hkm_ge : 2 ^ k ≤ k * m + k := by
    dsimp only [m]
    have := Nat.div_add_mod (2 ^ k) k
    have hmod : 2 ^ k % k < k := Nat.mod_lt _ (by omega)
    omega
  have hn_ge_pow : 2 ^ k ≤ n := by dsimp only [n]; omega
  have hn_le_2pow : n ≤ 2 * 2 ^ k := by dsimp only [n]; omega
  have h2k_one : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h; linarith
  have hlog_n_ge : (k : ℝ) / 2 ≤ Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn_ge_pow
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg; nlinarith
  set L : ℝ := Real.log (n : ℝ) + 2
  have hL_ge2 : (2 : ℝ) ≤ L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have hk_le_2L : (k : ℝ) ≤ 2 * L := by dsimp only [L]; linarith
  -- Bound the numerator from below: `((2^k / (2 * Nat.log 2 k + 8)) : ℝ) / 2 - 2 ≥ 2^k / (32 * L)`.
  have hlog2k_le : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  have hden_le : 2 * Nat.log 2 k + 8 ≤ 3 * k := by omega
  have hq_ge : 2 ^ k / (3 * k) ≤ 2 ^ k / (2 * Nat.log 2 k + 8) :=
    Nat.div_le_div_left hden_le (by omega)
  have hq_ge_10 : 10 ≤ 2 ^ k / (3 * k) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 3 * k)).mpr (by nlinarith)
  have hnum_div : (2 ^ k : ℝ) / (3 * (k : ℝ)) - 1 ≤ ((2 ^ k / (3 * k) : Nat) : ℝ) := by
    have hlt : 2 ^ k < (2 ^ k / (3 * k) + 1) * (3 * k) := by
      have h1 := Nat.div_add_mod (2 ^ k) (3 * k)
      have h2 : 2 ^ k % (3 * k) < 3 * k := Nat.mod_lt _ (by omega)
      nlinarith
    have hltR : (2 ^ k : ℝ) < (((2 ^ k / (3 * k) : Nat) : ℝ) + 1) * (3 * (k : ℝ)) := by
      exact_mod_cast hlt
    have hdiv : (2 ^ k : ℝ) / (3 * (k : ℝ)) < ((2 ^ k / (3 * k) : Nat) : ℝ) + 1 :=
      (div_lt_iff₀ (by positivity)).mpr hltR
    linarith
  have hnum_ge : (2 ^ k : ℝ) / (32 * L) ≤
      ((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) / 2 - 2 := by
    have h1 : ((2 ^ k / (3 * k) : Nat) : ℝ) ≤ ((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) := by
      exact_mod_cast hq_ge
    have h10 : (10 : ℝ) ≤ ((2 ^ k / (3 * k) : Nat) : ℝ) := by exact_mod_cast hq_ge_10
    have h2 : ((2 ^ k / (3 * k) : Nat) : ℝ) / 4 ≤ ((2 ^ k / (3 * k) : Nat) : ℝ) / 2 - 2 := by
      linarith
    have h3 : (2 ^ k : ℝ) / (16 * (k : ℝ)) ≤ ((2 ^ k / (3 * k) : Nat) : ℝ) / 4 := by
      have h4 : (2 ^ k : ℝ) / (3 * (k : ℝ)) ≥ 8 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        have : (8 * (3 * k) : Nat) ≤ 2 ^ k := by nlinarith
        exact_mod_cast this
      have h5 : (2 ^ k : ℝ) / (4 * (k : ℝ)) ≤ (2 ^ k : ℝ) / (3 * (k : ℝ)) - 1 := by
        have hsub : (2 ^ k : ℝ) / (3 * (k : ℝ)) - (2 ^ k : ℝ) / (4 * (k : ℝ)) =
            (2 ^ k : ℝ) / (12 * (k : ℝ)) := by field_simp; ring
        have hge1 : 1 ≤ (2 ^ k : ℝ) / (12 * (k : ℝ)) := by
          rw [one_le_div (by positivity)]
          have : (12 * k : Nat) ≤ 2 ^ k := by nlinarith
          exact_mod_cast this
        linarith
      have h6 : (2 ^ k : ℝ) / (16 * (k : ℝ)) = ((2 ^ k : ℝ) / (4 * (k : ℝ))) / 4 := by ring
      linarith
    have h4 : (2 ^ k : ℝ) / (32 * L) ≤ (2 ^ k : ℝ) / (16 * (k : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    linarith
  -- Bound the denominator `10^9 * p^2 * (log(1/p) + 2)^2` from above in terms of `L` and `2^k`.
  have hlog2k_le_L : Real.log (2 * (k : ℝ)) + 1 ≤ L := by
    have h2k_le_n : 2 * (k : ℝ) ≤ (n : ℝ) := by
      have : 2 * k ≤ 2 ^ k := by nlinarith
      exact_mod_cast (by omega : 2 * k ≤ n)
    have hlg := Real.log_le_log (by positivity) h2k_le_n
    dsimp only [L]; linarith
  have hm_ge_half : (2 ^ k : ℝ) / (2 * (k : ℝ)) ≤ (m : ℝ) := by
    have hkm2 : 2 ^ k ≤ 2 * (k * m) := by nlinarith
    have hkm2R : (2 ^ k : ℝ) ≤ (m : ℝ) * (2 * (k : ℝ)) := by
      have : (2 ^ k : Nat) ≤ m * (2 * k) := by linarith
      exact_mod_cast this
    exact (div_le_iff₀ (by positivity)).mpr hkm2R
  have hp_pos : 0 < p := by
    have hlg : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * k))
    dsimp only [p]; positivity
  have hp_ge_inv_n : 1 / (n : ℝ) ≤ p := by
    have hlg : 0 ≤ Real.log (2 * (k : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k))
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
      have : m ≤ 2 ^ k := Nat.div_le_self _ _
      exact_mod_cast (by omega : m ≤ n)
    calc 1 / (n : ℝ) ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hm_pos hm_le_n
      _ ≤ (Real.log (2 * (k : ℝ)) + 1) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
  have hlog_invp_le : Real.log (1 / p) + 2 ≤ L := by
    have h1p : 1 / p ≤ (n : ℝ) := by
      rw [div_le_iff₀ hp_pos]
      have := (div_le_iff₀ hn_pos).mp hp_ge_inv_n
      linarith
    have hlg := Real.log_le_log (by positivity) h1p
    dsimp only [L]; linarith
  have hp_le : p ≤ 4 * L ^ 2 / (2 ^ k : ℝ) := by
    have h1 : p ≤ L / (m : ℝ) := div_le_div_of_nonneg_right hlog2k_le_L (le_of_lt hm_pos)
    have h2 : L / (m : ℝ) ≤ L / ((2 ^ k : ℝ) / (2 * (k : ℝ))) :=
      div_le_div_of_nonneg_left (le_of_lt hL_pos) (by positivity) hm_ge_half
    have h3 : L / ((2 ^ k : ℝ) / (2 * (k : ℝ))) = (2 * (k : ℝ) * L) / (2 ^ k : ℝ) := by
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < (2 ^ k : ℝ))]
    have h4 : (2 * (k : ℝ) * L) / (2 ^ k : ℝ) ≤ (4 * L ^ 2) / (2 ^ k : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith
  have hdenom_le : (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 ≤
      (16 * 10 ^ 9 : ℝ) * L ^ 6 / ((2 ^ k : ℝ) ^ 2) := by
    have hp2 : p ^ 2 ≤ (4 * L ^ 2 / (2 ^ k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hp_pos) hp_le 2
    have hlog_p_ge : 0 ≤ Real.log (1 / p) + 2 := by
      have hp1 : p ≤ 1 := by
        dsimp only [p]; rw [div_le_one hm_pos]
        have hle1 : Real.log (2 * (k : ℝ)) + 1 ≤ 2 * (k : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
        have hm4 : 4 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_4k
        linarith
      linarith [Real.log_nonneg ((one_le_div hp_pos).mpr hp1)]
    have hB2 : (Real.log (1 / p) + 2) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ hlog_p_ge hlog_invp_le 2
    have hprod := mul_le_mul hp2 hB2 (sq_nonneg _) (by positivity)
    have hsimp : (4 * L ^ 2 / (2 ^ k : ℝ)) ^ 2 * L ^ 2 = 16 * L ^ 6 / ((2 ^ k : ℝ) ^ 2) := by
      rw [div_pow]; ring
    rw [hsimp] at hprod
    have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ (10 ^ 9 : ℝ) by positivity)
    calc (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2
        = (10 ^ 9 : ℝ) * (p ^ 2 * (Real.log (1 / p) + 2) ^ 2) := by ring
      _ ≤ (10 ^ 9 : ℝ) * (16 * L ^ 6 / ((2 ^ k : ℝ) ^ 2)) := hmul
      _ = (16 * 10 ^ 9 : ℝ) * L ^ 6 / ((2 ^ k : ℝ) ^ 2) := by ring
  have hdenom_pos : 0 < (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 := by
    have hp1 : p ≤ 1 := by
      dsimp only [p]; rw [div_le_one hm_pos]
      have hle1 : Real.log (2 * (k : ℝ)) + 1 ≤ 2 * (k : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
      have hm4 : 4 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_4k
      linarith
    have hB2 : (2 : ℝ) ≤ Real.log (1 / p) + 2 := by
      linarith [Real.log_nonneg ((one_le_div hp_pos).mpr hp1)]
    positivity
  have hn3_le : (n : ℝ) ^ 3 ≤ 8 * (2 ^ k : ℝ) ^ 3 := by
    have hnR : (n : ℝ) ≤ 2 * (2 ^ k : ℝ) := by exact_mod_cast hn_le_2pow
    have := pow_le_pow_left₀ (le_of_lt hn_pos) hnR 3
    linarith
  have hstep1 : ((2 ^ k : ℝ) / (32 * L)) / ((16 * 10 ^ 9 : ℝ) * L ^ 6 / ((2 ^ k : ℝ) ^ 2)) ≤
      (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) / 2 - 2) /
        ((10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2) := by
    calc ((2 ^ k : ℝ) / (32 * L)) / ((16 * 10 ^ 9 : ℝ) * L ^ 6 / ((2 ^ k : ℝ) ^ 2))
        ≤ ((2 ^ k : ℝ) / (32 * L)) / ((10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
      _ ≤ (((2 ^ k / (2 * Nat.log 2 k + 8) : Nat) : ℝ) / 2 - 2) /
            ((10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2) :=
          div_le_div_of_nonneg_right hnum_ge (le_of_lt hdenom_pos)
  have hstep0 : (n : ℝ) ^ 3 / ((4096 * 10 ^ 9 : ℝ) * L ^ 7) ≤
      ((2 ^ k : ℝ) / (32 * L)) / ((16 * 10 ^ 9 : ℝ) * L ^ 6 / ((2 ^ k : ℝ) ^ 2)) := by
    have hrhs_eq : ((2 ^ k : ℝ) / (32 * L)) / ((16 * 10 ^ 9 : ℝ) * L ^ 6 / ((2 ^ k : ℝ) ^ 2)) =
        (8 * (2 ^ k : ℝ) ^ 3) / ((4096 * 10 ^ 9 : ℝ) * L ^ 7) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt (by positivity : (0 : ℝ) < (2 ^ k : ℝ))]
      ring
    rw [hrhs_eq]
    exact div_le_div_of_nonneg_right hn3_le (by positivity)
  exact le_trans hstep0 (le_trans hstep1 hpara)

/-- **Asymptotic `Ω(n^{3 - o(1)})` Consequence:**
For every `ε > 0` and every constant `C > 0`, there exists `k ≥ 8` such that on input length
`n = 2^k + k * (2^k / k)`, `C · n^{3 - ε} < L*(Andreev_{k, 2^k / k})`. -/
theorem hastad98_andreev_beats_any_subcubic_exponent {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ k : Nat, 8 ≤ k ∧
      let m : Nat := 2 ^ k / k
      let n : Nat := 2 ^ k + k * m
      C * (n : ℝ) ^ ((3 : ℝ) - ε) < (minLeafSize (andreevFn k m) : ℝ) := by
  -- Use `log(n) + 2 ≤ 2 * k` and `n^ε ≥ (2^k)^ε = (2^ε)^k`, plus `x^7 / e^x → 0` via `7!`.
  let r : ℝ := ε * Real.log 2
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h; linarith
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  -- For every `u > 0`, `exp(u) ≥ (u / 8)^8` (via `1 + y ≤ exp(y)` raised to power `8`!).
  have hexp_pow8 : ∀ u : ℝ, 0 ≤ u → (u / 8) ^ 8 ≤ Real.exp u := by
    intro u hu
    have h1 : u / 8 ≤ Real.exp (u / 8) := by linarith [Real.add_one_le_exp (u / 8)]
    calc (u / 8) ^ 8 ≤ (Real.exp (u / 8)) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
      _ = Real.exp ((8 : Nat) * (u / 8)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp u := by congr 1; norm_num; ring
  let B : ℝ := C * (4096 * 10 ^ 9 : ℝ) * 2 ^ 7 * (8 / r) ^ 8 + 1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max B 8)
  let k : Nat := max k₀ 8
  have hk8 : 8 ≤ k := le_max_right k₀ 8
  have hk_gt : B < (k : ℝ) := by
    have h1 : B ≤ max B 8 := le_max_left B 8
    have h2 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₀ 8
    linarith
  refine ⟨k, hk8, ?_⟩
  intro m n
  have hlb := hastad98_andreev_near_cubic_formula_lb hk8
  have hn_ge_pow : 2 ^ k ≤ n := by dsimp only [n]; omega
  have h2k_one : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hn_le_2pow : n ≤ 2 * 2 ^ k := by
    dsimp only [n, m]; have := Nat.mul_div_le (2 ^ k) k; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_n_le : Real.log (n : ℝ) + 2 ≤ 2 * (k : ℝ) := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have : n ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
      exact_mod_cast this
    have hlg := Real.log_le_log hn_pos hn_le
    rw [Real.log_pow] at hlg
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast at hlg
    have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    nlinarith
  have hpow_eps : (r * (k : ℝ) / 8) ^ 8 ≤ (n : ℝ) ^ ε := by
    have hpow2 : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn_ge_pow
    have h1 : ((2 : ℝ) ^ k) ^ ε ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hpow2 (le_of_lt hε)
    have h2 : ((2 : ℝ) ^ k) ^ ε = Real.exp (r * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [r]; ring
    rw [h2] at h1
    exact le_trans (hexp_pow8 (r * (k : ℝ)) (by positivity)) h1
  have hratio : C * ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) < (n : ℝ) ^ ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_pos : 0 ≤ Real.log (n : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith [Real.log_nonneg this]
    have hpow7 : (Real.log (n : ℝ) + 2) ^ 7 ≤ (2 * (k : ℝ)) ^ 7 :=
      pow_le_pow_left₀ hlog_pos hlog_n_le 7
    have h1 : C * ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) ≤
        C * (4096 * 10 ^ 9 : ℝ) * 2 ^ 7 * (k : ℝ) ^ 7 := by
      have h27 : (2 * (k : ℝ)) ^ 7 = 2 ^ 7 * (k : ℝ) ^ 7 := by ring
      rw [h27] at hpow7
      have := mul_le_mul_of_nonneg_left hpow7 (show 0 ≤ C * (4096 * 10 ^ 9 : ℝ) by positivity)
      linarith
    have h2 : C * (4096 * 10 ^ 9 : ℝ) * 2 ^ 7 * (k : ℝ) ^ 7 < (r * (k : ℝ) / 8) ^ 8 := by
      have hfac : (r * (k : ℝ) / 8) ^ 8 = (r / 8) ^ 8 * (k : ℝ) * (k : ℝ) ^ 7 := by ring
      rw [hfac]
      have hB_lt : C * (4096 * 10 ^ 9 : ℝ) * 2 ^ 7 < (r / 8) ^ 8 * (k : ℝ) := by
        have hpos8 : 0 < (r / 8) ^ 8 := by positivity
        have hinv : (8 / r) ^ 8 = ((r / 8) ^ 8)⁻¹ := by
          rw [← inv_pow, inv_div]
        have hk_gt' : C * (4096 * 10 ^ 9 : ℝ) * 2 ^ 7 * ((r / 8) ^ 8)⁻¹ < (k : ℝ) := by
          dsimp only [B] at hk_gt; rw [hinv] at hk_gt; linarith
        have := mul_lt_mul_of_pos_left hk_gt' hpos8
        have hcan : (r / 8) ^ 8 * (C * (4096 * 10 ^ 9 : ℝ) * 2 ^ 7 * ((r / 8) ^ 8)⁻¹) =
            C * (4096 * 10 ^ 9 : ℝ) * 2 ^ 7 := by
          field_simp [ne_of_gt hpos8]
        linarith
      exact mul_lt_mul_of_pos_right hB_lt (by positivity)
    linarith
  have hn3_eq : (n : ℝ) ^ ((3 : ℝ) - ε) * (n : ℝ) ^ ε = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_add hn_pos]
    have : ((3 : ℝ) - ε) + ε = (3 : ℝ) := by ring
    rw [this]; norm_cast
  have hlt_lb : C * (n : ℝ) ^ ((3 : ℝ) - ε) <
      (n : ℝ) ^ 3 / ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) := by
    have hL_pos : 0 < Real.log (n : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith [Real.log_nonneg this]
    rw [lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hratio (Real.rpow_pos_of_pos hn_pos ((3 : ℝ) - ε))
    have hrearr : C * (n : ℝ) ^ ((3 : ℝ) - ε) * ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) =
        C * ((4096 * 10 ^ 9 : ℝ) * (Real.log (n : ℝ) + 2) ^ 7) * (n : ℝ) ^ ((3 : ℝ) - ε) := by ring
    have hrearr2 : (n : ℝ) ^ ε * (n : ℝ) ^ ((3 : ℝ) - ε) = (n : ℝ) ^ 3 := by
      rw [mul_comm, hn3_eq]
    linarith
  exact lt_of_lt_of_le hlt_lb hlb

/-! ## Section 3: Concrete Witnesses, Linear-Size Circuit Upper Bound, and `U_2` vs. `B_2` Contrast -/

/-- Explicit `PARITY_4` witness: `parityPow2Formula 2` has exact leaf size `16` and realizes
`minLeafSize (parityFn 4) = 16`. -/
theorem parity4_exact_size :
    (parityPow2Formula 2).leafSize = 16 ∧ minLeafSize (parityFn 4) = 16 := by
  have h1 : (parityPow2Formula 2).leafSize = 16 := by
    simpa using leafSize_parityPow2Formula 2
  have h2 : minLeafSize (parityFn 4) = 16 := by
    simpa using parityPow2_minLeafSize_eq 2
  exact ⟨h1, h2⟩

/-- Explicit `PARITY_8` witness: `parityPow2Formula 3` has exact leaf size `64` and realizes
`minLeafSize (parityFn 8) = 64`. -/
theorem parity8_exact_size :
    (parityPow2Formula 3).leafSize = 64 ∧ minLeafSize (parityFn 8) = 64 := by
  have h1 : (parityPow2Formula 3).leafSize = 64 := by
    simpa using leafSize_parityPow2Formula 3
  have h2 : minLeafSize (parityFn 8) = 64 := by
    simpa using parityPow2_minLeafSize_eq 3
  exact ⟨h1, h2⟩

/-- General acyclic Boolean DAG gate over `n` inputs (allowing arbitrary fan-out / gate reuse). -/
inductive GateOp (n : Nat) : Type where
  | const (b : Bool) : GateOp n
  | input (i : Fin n) : GateOp n
  | not (a : Nat) : GateOp n
  | and (a b : Nat) : GateOp n
  | or (a b : Nat) : GateOp n
  deriving DecidableEq, Repr

/-- Acyclic Boolean circuit represented as a topologically ordered list of gates with designated
output wire `out`. -/
structure BoolCircuit (n : Nat) where
  gates : List (GateOp n)
  out : Nat

/-- A gate at index `idx` is acyclic if all referenced input wires are strictly `< idx`. -/
def GateOp.WellFormedAt {n : Nat} (idx : Nat) : GateOp n → Prop
  | .const _ => True
  | .input _ => True
  | .not a => a < idx
  | .and a b => a < idx ∧ b < idx
  | .or a b => a < idx ∧ b < idx

/-- A list of gates is topologically well-formed if every gate references only earlier wires. -/
def GateListWF {n : Nat} (gs : List (GateOp n)) : Prop :=
  ∀ (idx : Nat) (h : idx < gs.length), (gs[idx]'h).WellFormedAt idx

/-- Well-formedness of a `BoolCircuit`: the gate list is acyclic and `out < gates.length`. -/
def BoolCircuit.WellFormed {n : Nat} (C : BoolCircuit n) : Prop :=
  GateListWF C.gates ∧ C.out < C.gates.length

/-- Number of gates in a `BoolCircuit`. -/
def BoolCircuit.size {n : Nat} (C : BoolCircuit n) : Nat :=
  C.gates.length

/-- Evaluate wire `w` of a gate list `gs` on input `x : Fin n → Bool` (fuel-free strong recursion
on `w`). -/
def evalWire {n : Nat} (gs : List (GateOp n)) (x : Fin n → Bool) (w : Nat) : Bool :=
  if hw : w < gs.length then
    match gs[w]'hw with
    | .const b => b
    | .input i => x i
    | .not a => if _ha : a < w then !(evalWire gs x a) else false
    | .and a b => if _ha : a < w then if _hb : b < w then evalWire gs x a && evalWire gs x b else false else false
    | .or a b => if _ha : a < w then if _hb : b < w then evalWire gs x a || evalWire gs x b else false else false
  else false
termination_by w

/-- Evaluate a `BoolCircuit` at its output wire. -/
def BoolCircuit.eval {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  evalWire C.gates x C.out

/-- Appending extra gates preserves `evalWire` on all existing wires `w < gs.length`. -/
theorem evalWire_append {n : Nat} (gs ext : List (GateOp n)) (x : Fin n → Bool) :
    ∀ w : Nat, w < gs.length → evalWire (gs ++ ext) x w = evalWire gs x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro hw
      have hw' : w < (gs ++ ext).length := by simp; omega
      have hget : (gs ++ ext)[w]'hw' = gs[w]'hw := List.getElem_append_left hw
      rw [evalWire, evalWire]
      simp only [hw, hw', ↓reduceDIte, hget]
      cases gs[w]'hw with
      | const b => rfl
      | input i => rfl
      | not a =>
          by_cases ha : a < w
          · simp only [ha, ↓reduceDIte, ih a ha (by omega)]
          · simp [ha]
      | and a b =>
          by_cases ha : a < w
          · by_cases hb : b < w
            · simp only [ha, hb, ↓reduceDIte, ih a ha (by omega), ih b hb (by omega)]
            · simp [ha, hb]
          · simp [ha]
      | or a b =>
          by_cases ha : a < w
          · by_cases hb : b < w
            · simp only [ha, hb, ↓reduceDIte, ih a ha (by omega), ih b hb (by omega)]
            · simp [ha, hb]
          · simp [ha]

private theorem gateListWF_append_one {n : Nat} {gs : List (GateOp n)} {g : GateOp n}
    (hwf : GateListWF gs) (hg : g.WellFormedAt gs.length) :
    GateListWF (gs ++ [g]) := by
  intro idx hidx
  simp only [List.length_append, List.length_singleton] at hidx
  by_cases hlt : idx < gs.length
  · rw [List.getElem_append_left hlt]; exact hwf idx hlt
  · have heq : idx = gs.length := by omega
    subst heq
    have hget : (gs ++ [g])[gs.length]'(by simp) = g := by simp
    rw [hget]; exact hg

private theorem evalWire_append_one_self {n : Nat} (gs : List (GateOp n)) (g : GateOp n)
    (x : Fin n → Bool) :
    evalWire (gs ++ [g]) x gs.length =
      match g with
      | .const b => b
      | .input i => x i
      | .not a => if a < gs.length then !(evalWire gs x a) else false
      | .and a b =>
          if a < gs.length then if b < gs.length then evalWire gs x a && evalWire gs x b else false else false
      | .or a b =>
          if a < gs.length then if b < gs.length then evalWire gs x a || evalWire gs x b else false else false := by
  rw [evalWire]
  have hlt : gs.length < (gs ++ [g]).length := by simp
  have hget : (gs ++ [g])[gs.length]'hlt = g := by simp
  simp only [hlt, ↓reduceDIte, hget]
  cases g with
  | const b => rfl
  | input i => rfl
  | not a =>
      by_cases ha : a < gs.length
      · simp only [ha, ↓reduceDIte, ↓reduceIte, evalWire_append gs [.not a] x a ha]
      · simp [ha]
  | and a b =>
      by_cases ha : a < gs.length
      · by_cases hb : b < gs.length
        · simp only [ha, hb, ↓reduceDIte, ↓reduceIte,
            evalWire_append gs [.and a b] x a ha, evalWire_append gs [.and a b] x b hb]
        · simp [ha, hb]
      · simp [ha]
  | or a b =>
      by_cases ha : a < gs.length
      · by_cases hb : b < gs.length
        · simp only [ha, hb, ↓reduceDIte, ↓reduceIte,
            evalWire_append gs [.or a b] x a ha, evalWire_append gs [.or a b] x b hb]
        · simp [ha, hb]
      · simp [ha]

/-- Append a 5-gate XOR gadget `xor(a, b) = (a ∧ ¬b) ∨ (¬a ∧ b)` to gate list `gs`. -/
private def addXor {n : Nat} (gs : List (GateOp n)) (a b : Nat) : List (GateOp n) × Nat :=
  let w0 := gs.length
  let gs1 := gs ++ [.not a, .not b, .and a (w0 + 1), .and w0 b, .or (w0 + 2) (w0 + 3)]
  (gs1, w0 + 4)

private theorem addXor_spec {n : Nat} (gs : List (GateOp n)) {a b : Nat}
    (hwf : GateListWF gs) (ha : a < gs.length) (hb : b < gs.length) :
    let res := addXor gs a b
    GateListWF res.1 ∧
    res.1.length = gs.length + 5 ∧
    res.2 < res.1.length ∧
    (∃ ext, res.1 = gs ++ ext) ∧
    (∀ x : Fin n → Bool, evalWire res.1 x res.2 = xor (evalWire gs x a) (evalWire gs x b)) := by
  let w0 := gs.length
  let g1 := gs ++ [.not a]
  let g2 := g1 ++ [.not b]
  let g3 := g2 ++ [.and a (w0 + 1)]
  let g4 := g3 ++ [.and w0 b]
  let g5 := g4 ++ [.or (w0 + 2) (w0 + 3)]
  have hwf1 : GateListWF g1 := gateListWF_append_one hwf ha
  have hwf2 : GateListWF g2 :=
    gateListWF_append_one hwf1 (show b < g1.length by simp only [g1, List.length_append, List.length_singleton]; omega)
  have hwf3 : GateListWF g3 := gateListWF_append_one hwf2 ⟨by simp [g2, g1]; omega, by simp [g2, g1, w0]⟩
  have hwf4 : GateListWF g4 := gateListWF_append_one hwf3 ⟨by simp [g3, g2, g1, w0], by simp [g3, g2, g1]; omega⟩
  have hwf5 : GateListWF g5 := gateListWF_append_one hwf4 ⟨by simp [g4, g3, g2, g1, w0], by simp [g4, g3, g2, g1, w0]⟩
  have heq : (addXor gs a b).1 = g5 := by simp [addXor, g5, g4, g3, g2, g1, w0, List.append_assoc]
  refine ⟨by rw [heq]; exact hwf5, by simp [addXor], by simp [addXor],
    ⟨[.not a, .not b, .and a (w0 + 1), .and w0 b, .or (w0 + 2) (w0 + 3)], rfl⟩, ?_⟩
  intro x
  rw [heq]
  have e1 : evalWire g1 x w0 = !evalWire gs x a := by
    have := evalWire_append_one_self gs (.not a) x; simpa [g1, w0, ha] using this
  have e2 : evalWire g2 x (w0 + 1) = !evalWire gs x b := by
    have hlen : g1.length = w0 + 1 := by simp [g1, w0]
    have hself := evalWire_append_one_self g1 (.not b) x
    rw [hlen] at hself
    have hb1 : b < w0 + 1 := by omega
    have hval : evalWire g1 x b = evalWire gs x b := evalWire_append gs [.not a] x b hb
    simpa [g2, hb1, hval] using hself
  have e3 : evalWire g3 x (w0 + 2) = (evalWire gs x a && !evalWire gs x b) := by
    have hlen : g2.length = w0 + 2 := by simp [g2, g1, w0]
    have := evalWire_append_one_self g2 (.and a (w0 + 1)) x
    rw [hlen] at this
    have ha2 : evalWire g2 x a = evalWire gs x a := by
      have : g2 = gs ++ [.not a, .not b] := by simp [g2, g1]
      rw [this, evalWire_append gs _ x a ha]
    have hlt1 : a < w0 + 2 := by omega
    have hlt2 : w0 + 1 < w0 + 2 := by omega
    simpa [g3, hlen, hlt1, hlt2, ha2, e2] using this
  have e4 : evalWire g4 x (w0 + 3) = (!evalWire gs x a && evalWire gs x b) := by
    have hlen : g3.length = w0 + 3 := by simp [g3, g2, g1, w0]
    have := evalWire_append_one_self g3 (.and w0 b) x
    rw [hlen] at this
    have hw0_3 : evalWire g3 x w0 = !evalWire gs x a := by
      have : g3 = g1 ++ [.not b, .and a (w0 + 1)] := by simp [g3, g2]
      rw [this, evalWire_append g1 _ x w0 (by simp [g1, w0]), e1]
    have hb3 : evalWire g3 x b = evalWire gs x b := by
      have : g3 = gs ++ [.not a, .not b, .and a (w0 + 1)] := by simp [g3, g2, g1]
      rw [this, evalWire_append gs _ x b hb]
    have hlt1 : w0 < w0 + 3 := by omega
    have hlt2 : b < w0 + 3 := by omega
    simpa [g4, hlen, hlt1, hlt2, hw0_3, hb3] using this
  have e5 : evalWire g5 x (w0 + 4) =
      ((evalWire gs x a && !evalWire gs x b) || (!evalWire gs x a && evalWire gs x b)) := by
    have hlen : g4.length = w0 + 4 := by simp [g4, g3, g2, g1, w0]
    have := evalWire_append_one_self g4 (.or (w0 + 2) (w0 + 3)) x
    rw [hlen] at this
    have hw2_4 : evalWire g4 x (w0 + 2) = (evalWire gs x a && !evalWire gs x b) := by
      rw [evalWire_append g3 [.and w0 b] x (w0 + 2) (by simp [g3, g2, g1, w0]), e3]
    have hlt1 : w0 + 2 < w0 + 4 := by omega
    have hlt2 : w0 + 3 < w0 + 4 := by omega
    simpa [g5, hlen, hlt1, hlt2, hw2_4, e4] using this
  change evalWire g5 x (w0 + 4) = _
  rw [e5]
  cases evalWire gs x a <;> cases evalWire gs x b <;> rfl

/-- Append a 4-gate MUX gadget `mux(s, hi, lo) = (s ∧ hi) ∨ (¬s ∧ lo)` to gate list `gs`. -/
private def addMux {n : Nat} (gs : List (GateOp n)) (s hi lo : Nat) : List (GateOp n) × Nat :=
  let w0 := gs.length
  let gs1 := gs ++ [.not s, .and s hi, .and w0 lo, .or (w0 + 1) (w0 + 2)]
  (gs1, w0 + 3)

private theorem addMux_spec {n : Nat} (gs : List (GateOp n)) {s hi lo : Nat}
    (hwf : GateListWF gs) (hs : s < gs.length) (hhi : hi < gs.length) (hlo : lo < gs.length) :
    let res := addMux gs s hi lo
    GateListWF res.1 ∧
    res.1.length = gs.length + 4 ∧
    res.2 < res.1.length ∧
    (∃ ext, res.1 = gs ++ ext) ∧
    (∀ x : Fin n → Bool,
      evalWire res.1 x res.2 = if evalWire gs x s then evalWire gs x hi else evalWire gs x lo) := by
  let w0 := gs.length
  let g1 := gs ++ [.not s]
  let g2 := g1 ++ [.and s hi]
  let g3 := g2 ++ [.and w0 lo]
  let g4 := g3 ++ [.or (w0 + 1) (w0 + 2)]
  have hwf1 : GateListWF g1 := gateListWF_append_one hwf hs
  have hwf2 : GateListWF g2 := gateListWF_append_one hwf1 ⟨by simp [g1]; omega, by simp [g1]; omega⟩
  have hwf3 : GateListWF g3 := gateListWF_append_one hwf2 ⟨by simp [g2, g1, w0], by simp [g2, g1]; omega⟩
  have hwf4 : GateListWF g4 := gateListWF_append_one hwf3 ⟨by simp [g3, g2, g1, w0], by simp [g3, g2, g1, w0]⟩
  have heq : (addMux gs s hi lo).1 = g4 := by simp [addMux, g4, g3, g2, g1, w0, List.append_assoc]
  refine ⟨by rw [heq]; exact hwf4, by simp [addMux], by simp [addMux],
    ⟨[.not s, .and s hi, .and w0 lo, .or (w0 + 1) (w0 + 2)], rfl⟩, ?_⟩
  intro x; rw [heq]
  have e1 : evalWire g1 x w0 = !evalWire gs x s := by
    simpa [g1, w0, hs] using evalWire_append_one_self gs (.not s) x
  have e2 : evalWire g2 x (w0 + 1) = (evalWire gs x s && evalWire gs x hi) := by
    have hlen : g1.length = w0 + 1 := by simp [g1, w0]
    have hself := evalWire_append_one_self g1 (.and s hi) x
    rw [hlen] at hself
    have hs1 : evalWire g1 x s = evalWire gs x s := evalWire_append gs [.not s] x s hs
    have hhi1 : evalWire g1 x hi = evalWire gs x hi := evalWire_append gs [.not s] x hi hhi
    simpa [g2, (by omega : s < w0 + 1), (by omega : hi < w0 + 1), hs1, hhi1] using hself
  have e3 : evalWire g3 x (w0 + 2) = (!evalWire gs x s && evalWire gs x lo) := by
    have hlen : g2.length = w0 + 2 := by simp [g2, g1, w0]
    have := evalWire_append_one_self g2 (.and w0 lo) x
    rw [hlen] at this
    have hw0_2 : evalWire g2 x w0 = !evalWire gs x s := by
      rw [evalWire_append g1 [.and s hi] x w0 (by simp [g1, w0]), e1]
    have hlo2 : evalWire g2 x lo = evalWire gs x lo := by
      have : g2 = gs ++ [.not s, .and s hi] := by simp [g2, g1]
      rw [this, evalWire_append gs _ x lo hlo]
    simpa [g3, hlen, (by omega : w0 < w0 + 2), (by omega : lo < w0 + 2), hw0_2, hlo2] using this
  have e4 : evalWire g4 x (w0 + 3) =
      ((evalWire gs x s && evalWire gs x hi) || (!evalWire gs x s && evalWire gs x lo)) := by
    have hlen : g3.length = w0 + 3 := by simp [g3, g2, g1, w0]
    have := evalWire_append_one_self g3 (.or (w0 + 1) (w0 + 2)) x
    rw [hlen] at this
    have hw1_3 : evalWire g3 x (w0 + 1) = (evalWire gs x s && evalWire gs x hi) := by
      rw [evalWire_append g2 [.and w0 lo] x (w0 + 1) (by simp [g2, g1, w0]), e2]
    simpa [g4, hlen, (by omega : w0 + 1 < w0 + 3), (by omega : w0 + 2 < w0 + 3), hw1_3, e3] using this
  change evalWire g4 x (w0 + 3) = _
  rw [e4]
  cases evalWire gs x s <;> cases evalWire gs x hi <;> cases evalWire gs x lo <;> rfl

/-- Build a linear-size parity chain over a list of input coordinates `idxs` in `1 + 6 * idxs.length`
gates. -/
private def addParityList {n : Nat} (gs : List (GateOp n)) (idxs : List (Fin n)) :
    List (GateOp n) × Nat :=
  let gs0 := gs ++ [.const false]
  let w0 := gs.length
  idxs.foldl
    (fun (st : List (GateOp n) × Nat) (i : Fin n) =>
      let gs' := st.1 ++ [.input i]
      let wi := st.1.length
      addXor gs' st.2 wi)
    (gs0, w0)

private theorem addParityList_spec {n : Nat} (gs : List (GateOp n)) (idxs : List (Fin n))
    (hwf : GateListWF gs) :
    let res := addParityList gs idxs
    GateListWF res.1 ∧
    res.1.length = gs.length + 1 + 6 * idxs.length ∧
    res.2 < res.1.length ∧
    (∃ ext, res.1 = gs ++ ext) ∧
    (∀ x : Fin n → Bool, evalWire res.1 x res.2 = idxs.foldl (fun acc i => xor acc (x i)) false) := by
  -- Generalize over initial accumulator `(gs0, w0)` computing `init`.
  have hgen : ∀ (l : List (Fin n)) (st : List (GateOp n) × Nat) (init : (Fin n → Bool) → Bool),
      GateListWF st.1 → st.2 < st.1.length → (∀ x, evalWire st.1 x st.2 = init x) →
      let res := l.foldl
        (fun (s : List (GateOp n) × Nat) (i : Fin n) => addXor (s.1 ++ [.input i]) s.2 s.1.length) st
      GateListWF res.1 ∧
      res.1.length = st.1.length + 6 * l.length ∧
      res.2 < res.1.length ∧
      (∃ ext, res.1 = st.1 ++ ext) ∧
      (∀ x, evalWire res.1 x res.2 = l.foldl (fun acc i => xor acc (x i)) (init x)) := by
    intro l
    induction l with
    | nil =>
        intro st init hwf0 hw0 hev0
        exact ⟨hwf0, by simp, hw0, ⟨[], by simp⟩, hev0⟩
    | cons i t ih =>
        intro st init hwf0 hw0 hev0
        let gs1 := st.1 ++ [.input i]
        have hwf1 : GateListWF gs1 := gateListWF_append_one hwf0 trivial
        have hst1 := addXor_spec gs1 (a := st.2) (b := st.1.length) hwf1
          (by simp only [gs1, List.length_append, List.length_singleton]; omega)
          (by simp only [gs1, List.length_append, List.length_singleton]; omega)
        obtain ⟨hwf2, hlen2, hw2, ⟨ext2, hext2⟩, hev2⟩ := hst1
        have hev2' : ∀ x, evalWire (addXor gs1 st.2 st.1.length).1 x
            (addXor gs1 st.2 st.1.length).2 = xor (init x) (x i) := by
          intro x
          rw [hev2 x, evalWire_append st.1 [.input i] x st.2 hw0, hev0 x]
          have := evalWire_append_one_self st.1 (.input i) x
          simpa [gs1] using this
        obtain ⟨hwf3, hlen3, hw3, ⟨ext3, hext3⟩, hev3⟩ := ih _ (fun x => xor (init x) (x i)) hwf2 hw2 hev2'
        refine ⟨hwf3, ?_, hw3, ?_, hev3⟩
        · simp only [List.foldl_cons, List.length_cons] at hlen3 ⊢
          change (List.foldl (fun s i => addXor (s.1 ++ [.input i]) s.2 s.1.length)
            (addXor gs1 st.2 st.1.length) t).1.length = st.1.length + 6 * (t.length + 1)
          rw [hlen3, hlen2]
          simp only [gs1, List.length_append, List.length_singleton]
          omega
        · exact ⟨[.input i] ++ ext2 ++ ext3, by
            simp only [List.foldl_cons]
            change (List.foldl (fun s i => addXor (s.1 ++ [.input i]) s.2 s.1.length)
              (addXor gs1 st.2 st.1.length) t).1 = st.1 ++ ([.input i] ++ ext2 ++ ext3)
            rw [hext3, hext2]; simp [gs1, List.append_assoc]⟩
  have hwf0 : GateListWF (gs ++ [.const false]) := gateListWF_append_one hwf trivial
  have hev0 : ∀ x, evalWire (gs ++ [.const false]) x gs.length = false := fun x => by
    simpa using evalWire_append_one_self gs (.const false) x
  obtain ⟨hwfR, hlenR, hwR, ⟨extR, hextR⟩, hevR⟩ :=
    hgen idxs (gs ++ [.const false], gs.length) (fun _ => false) hwf0 (by simp) hev0
  dsimp only [addParityList]
  refine ⟨hwfR, ?_, hwR, ⟨[.const false] ++ extR, by rw [hextR, List.append_assoc]⟩, hevR⟩
  simp only [List.length_append, List.length_singleton] at hlenR; omega

/-- Build a binary MUX tree of depth `d` over `2^d` input leaves using selector wires `sels`
in at most `5 * 2^d` gates. -/
private def addMuxTree {n : Nat} :
    (d : Nat) → List (GateOp n) → (Fin d → Nat) → (Fin (2 ^ d) → Fin n) → List (GateOp n) × Nat
  | 0, gs, _, leaf => (gs ++ [.input (leaf ⟨0, by decide⟩)], gs.length)
  | d + 1, gs, sels, leaf =>
      let leafLo : Fin (2 ^ d) → Fin n := fun t =>
        leaf ⟨2 * t.val, by have := t.isLt; rw [pow_succ]; omega⟩
      let leafHi : Fin (2 ^ d) → Fin n := fun t =>
        leaf ⟨1 + 2 * t.val, by have := t.isLt; rw [pow_succ]; omega⟩
      let rLo := addMuxTree d gs (fun j => sels j.succ) leafLo
      let rHi := addMuxTree d rLo.1 (fun j => sels j.succ) leafHi
      addMux rHi.1 (sels 0) rHi.2 rLo.2

private theorem addMuxTree_spec {n : Nat} :
    ∀ (d : Nat) (gs : List (GateOp n)) (sels : Fin d → Nat) (leaf : Fin (2 ^ d) → Fin n),
      GateListWF gs → (∀ j : Fin d, sels j < gs.length) →
      let res := addMuxTree d gs sels leaf
      GateListWF res.1 ∧
      res.1.length + 4 ≤ gs.length + 5 * 2 ^ d ∧
      res.2 < res.1.length ∧
      (∃ ext, res.1 = gs ++ ext) ∧
      (∀ x : Fin n → Bool,
        evalWire res.1 x res.2 = x (leaf (bitsToFin (fun j => evalWire gs x (sels j))))) := by
  intro d
  induction d with
  | zero =>
      intro gs sels leaf hwf _
      dsimp only [addMuxTree]
      refine ⟨gateListWF_append_one hwf trivial, by simp, by simp, ⟨[_], rfl⟩, fun x => ?_⟩
      have h0 : bitsToFin (fun j : Fin 0 => evalWire gs x (sels j)) = ⟨0, by decide⟩ := rfl
      rw [h0]
      simpa [addMuxTree] using evalWire_append_one_self gs (.input (leaf ⟨0, by decide⟩)) x
  | succ d' ih =>
      intro gs sels leaf hwf hsels
      let leafLo : Fin (2 ^ d') → Fin n := fun t =>
        leaf ⟨2 * t.val, by have := t.isLt; rw [pow_succ]; omega⟩
      let leafHi : Fin (2 ^ d') → Fin n := fun t =>
        leaf ⟨1 + 2 * t.val, by have := t.isLt; rw [pow_succ]; omega⟩
      let rLo := addMuxTree d' gs (fun j => sels j.succ) leafLo
      let rHi := addMuxTree d' rLo.1 (fun j => sels j.succ) leafHi
      obtain ⟨hwf1, hlen1, hw1, ⟨ext1, hext1⟩, hev1⟩ :=
        ih gs (fun j => sels j.succ) leafLo hwf (fun j => hsels j.succ)
      have hsels1 : ∀ j : Fin (d' + 1), sels j < rLo.1.length := by
        intro j; rw [show rLo.1 = gs ++ ext1 from hext1]; simp only [List.length_append]
        have := hsels j; omega
      obtain ⟨hwf2, hlen2, hw2, ⟨ext2, hext2⟩, hev2⟩ :=
        ih rLo.1 (fun j => sels j.succ) leafHi hwf1 (fun j => hsels1 j.succ)
      have hs0_2 : sels 0 < rHi.1.length := by
        rw [show rHi.1 = rLo.1 ++ ext2 from hext2]; simp only [List.length_append]
        have := hsels1 0; omega
      have hw1_2 : rLo.2 < rHi.1.length := by
        rw [show rHi.1 = rLo.1 ++ ext2 from hext2]; simp only [List.length_append]
        exact Nat.lt_of_lt_of_le hw1 (Nat.le_add_right _ _)
      obtain ⟨hwf3, hlen3, hw3, ⟨ext3, hext3⟩, hev3⟩ := addMux_spec rHi.1 hwf2 hs0_2 hw2 hw1_2
      dsimp only [addMuxTree]
      refine ⟨hwf3, ?_, hw3, ⟨ext1 ++ ext2 ++ ext3, ?_⟩, ?_⟩
      · have hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [pow_succ]; ring
        have h1 : rLo.1.length + 4 ≤ gs.length + 5 * 2 ^ d' := hlen1
        have h2 : rHi.1.length + 4 ≤ rLo.1.length + 5 * 2 ^ d' := hlen2
        have h3 : (addMux rHi.1 (sels 0) rHi.2 rLo.2).1.length = rHi.1.length + 4 := hlen3
        change (addMux rHi.1 (sels 0) rHi.2 rLo.2).1.length + 4 ≤ gs.length + 5 * 2 ^ (d' + 1)
        omega
      · change (addMux rHi.1 (sels 0) rHi.2 rLo.2).1 = gs ++ (ext1 ++ ext2 ++ ext3)
        rw [show (addMux rHi.1 (sels 0) rHi.2 rLo.2).1 = rHi.1 ++ ext3 from hext3,
          show rHi.1 = rLo.1 ++ ext2 from hext2,
          show rLo.1 = gs ++ ext1 from hext1]
        simp only [List.append_assoc]
      · intro x
        change evalWire (addMux rHi.1 (sels 0) rHi.2 rLo.2).1 x
          (addMux rHi.1 (sels 0) rHi.2 rLo.2).2 = _
        rw [hev3 x]
        have hs0_eq : evalWire rHi.1 x (sels 0) = evalWire gs x (sels 0) := by
          rw [show rHi.1 = gs ++ (ext1 ++ ext2) by rw [hext2, hext1, List.append_assoc],
            evalWire_append gs _ x (sels 0) (hsels 0)]
        have hlo_eq : evalWire rHi.1 x rLo.2 =
            x (leafLo (bitsToFin (fun j => evalWire gs x (sels j.succ)))) := by
          rw [show rHi.1 = rLo.1 ++ ext2 from hext2, evalWire_append rLo.1 ext2 x rLo.2 hw1, hev1 x]
        have hhi_eq : evalWire rHi.1 x rHi.2 =
            x (leafHi (bitsToFin (fun j => evalWire gs x (sels j.succ)))) := by
          rw [hev2 x]
          congr 3; funext j
          rw [show rLo.1 = gs ++ ext1 from hext1,
            evalWire_append gs ext1 x (sels j.succ) (hsels j.succ)]
        rw [hs0_eq, hlo_eq, hhi_eq]
        simp only [bitsToFin, leafLo, leafHi]
        by_cases h0 : evalWire gs x (sels 0) = true <;> simp [h0]

/-- **Explicit Linear-Size Boolean DAG Circuit Upper Bound for Andreev's Function:**
For all `k, m : Nat`, `andreevFn k m` (on `n = 2^k + k * m` variables) is computed by a
well-formed acyclic Boolean DAG circuit of size at most `7 * (2^k + k * m) + 5` — contrasting
`O(n)` general circuit complexity against Håstad's `Ω(n^{3 - o(1)})` De Morgan formula lower bound. -/
theorem andreev_linear_boolCircuit (k m : Nat) :
    ∃ C : BoolCircuit (2 ^ k + k * m),
      C.WellFormed ∧
      (∀ z : Fin (2 ^ k + k * m) → Bool, C.eval z = andreevFn k m z) ∧
      C.size ≤ 7 * (2 ^ k + k * m) + 5 := by
  let n := 2 ^ k + k * m
  -- Build parity wires for blocks `0, ..., t - 1` by induction on `t ≤ k`.
  have hblocks : ∀ (t : Nat) (ht : t ≤ k),
      ∃ (gs : List (GateOp n)) (wires : Fin t → Nat),
        GateListWF gs ∧
        gs.length = t + 6 * t * m ∧
        (∀ j : Fin t, wires j < gs.length) ∧
        (∀ (z : Fin n → Bool) (j : Fin t),
          evalWire gs z (wires j) =
            parityFn m (fun i : Fin m =>
              z ⟨2 ^ k + j.val * m + i.val, by
                have hj := j.isLt; have hi := i.isLt
                have hmul : (j.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
                dsimp only [n]; nlinarith⟩)) := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨[], Fin.elim0, fun _ h => absurd h (Nat.not_lt_zero _), by simp,
          fun j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
    | succ t' ih =>
        intro ht
        obtain ⟨gs, wires, hwf, hlen, hw, hev⟩ := ih (by omega)
        let idxs : List (Fin n) := (List.finRange m).map (fun i : Fin m =>
          ⟨2 ^ k + t' * m + i.val, by
            have hi := i.isLt
            have hmul : (t' + 1) * m ≤ k * m := Nat.mul_le_mul_right m ht
            dsimp only [n]; nlinarith⟩)
        obtain ⟨hwf1, hlen1, hw1, ⟨ext1, hext1⟩, hev1⟩ := addParityList_spec gs idxs hwf
        let wires' : Fin (t' + 1) → Nat := fun j =>
          if hj : j.val < t' then wires ⟨j.val, hj⟩ else (addParityList gs idxs).2
        refine ⟨(addParityList gs idxs).1, wires', hwf1, ?_, ?_, ?_⟩
        · have hidx_len : idxs.length = m := by simp [idxs]
          rw [hlen1, hlen, hidx_len]; ring
        · intro j
          dsimp only [wires']
          by_cases hj : j.val < t'
          · simp only [hj, ↓reduceDIte]; rw [hext1]; simp only [List.length_append]
            have := hw ⟨j.val, hj⟩; omega
          · simp only [hj, ↓reduceDIte]; exact hw1
        · intro z j
          dsimp only [wires']
          by_cases hj : j.val < t'
          · simp only [hj, ↓reduceDIte]
            rw [hext1, evalWire_append gs ext1 z _ (hw ⟨j.val, hj⟩), hev z ⟨j.val, hj⟩]
          · have hjeq : j.val = t' := by omega
            simp only [hj, ↓reduceDIte, hev1 z, idxs, List.foldl_map]
            unfold parityFn
            congr 1; funext acc i; simp [hjeq]
  obtain ⟨gsP, sels, hwfP, hlenP, hsels, hevP⟩ := hblocks k (Nat.le_refl k)
  let leaf : Fin (2 ^ k) → Fin n := fun t => ⟨t.val, by have := t.isLt; omega⟩
  obtain ⟨hwfM, hlenM, hwM, _, hevM⟩ := addMuxTree_spec k gsP sels leaf hwfP hsels
  refine ⟨⟨(addMuxTree k gsP sels leaf).1, (addMuxTree k gsP sels leaf).2⟩, ⟨hwfM, hwM⟩, ?_, ?_⟩
  · intro z
    change evalWire (addMuxTree k gsP sels leaf).1 z (addMuxTree k gsP sels leaf).2 = andreevFn k m z
    rw [hevM z]
    unfold andreevFn
    congr 1; apply Fin.ext
    dsimp only [leaf]
    congr 2; funext j; exact hevP z j
  · change (addMuxTree k gsP sels leaf).1.length ≤ 7 * (2 ^ k + k * m) + 5
    have hk_le_pow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    have h6km : 6 * k * m = 6 * (k * m) := by ring
    omega

/-- Boolean formulas over the full binary basis `B_2` (including `XOR` gates). -/
inductive B2Formula (n : Nat) : Type where
  | const (b : Bool) : B2Formula n
  | var (i : Fin n) : B2Formula n
  | not (a : B2Formula n) : B2Formula n
  | and (a b : B2Formula n) : B2Formula n
  | or (a b : B2Formula n) : B2Formula n
  | xor (a b : B2Formula n) : B2Formula n
  deriving DecidableEq, Repr

/-- Evaluate a `B_2` formula on assignment `x : Fin n → Bool`. -/
def B2Formula.eval {n : Nat} : B2Formula n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .not a, x => !a.eval x
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x
  | .xor a b, x => Bool.xor (a.eval x) (b.eval x)

/-- Variable-leaf count of a `B_2` formula. -/
def B2Formula.leafSize {n : Nat} : B2Formula n → Nat
  | .const _ => 0
  | .var _ => 1
  | .not a => a.leafSize
  | .and a b => a.leafSize + b.leafSize
  | .or a b => a.leafSize + b.leafSize
  | .xor a b => a.leafSize + b.leafSize

/-- Linear-size `B_2` formula computing `parityFn n` using `n` variable leaves. -/
def parityB2Formula (n : Nat) : B2Formula n :=
  (List.finRange n).foldl (fun acc i => .xor acc (.var i)) (.const false)

/-- `parityB2Formula n` computes `parityFn n`. -/
theorem eval_parityB2Formula (n : Nat) (x : Fin n → Bool) :
    (parityB2Formula n).eval x = parityFn n x := by
  unfold parityB2Formula parityFn
  have hgen : ∀ (l : List (Fin n)) (init : B2Formula n),
      (l.foldl (fun acc i => B2Formula.xor acc (.var i)) init).eval x =
        l.foldl (fun acc i => xor acc (x i)) (init.eval x) := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a t ih => intro init; simp only [List.foldl_cons, ih, B2Formula.eval]
  exact hgen (List.finRange n) (.const false)

/-- `parityB2Formula n` has exact leaf size `n`. -/
theorem leafSize_parityB2Formula (n : Nat) :
    (parityB2Formula n).leafSize = n := by
  unfold parityB2Formula
  have hgen : ∀ (l : List (Fin n)) (init : B2Formula n),
      (l.foldl (fun acc i => B2Formula.xor acc (.var i)) init).leafSize =
        init.leafSize + l.length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih => intro init; simp only [List.foldl_cons, ih, B2Formula.leafSize, List.length_cons]; omega
  simpa [B2Formula.leafSize] using hgen (List.finRange n) (.const false)

/-- **`U_2` (De Morgan) vs. `B_2` (Full Binary Basis) Quadratic Separation on `PARITY`:**
For every `k : Nat`, `PARITY_{2^k}` is computed in `B_2` by a formula of exact linear leaf size
`2^k`, whereas its exact minimal De Morgan (`U_2`) leaf size is `(2^k)²`. -/
theorem u2_vs_b2_parity_separation (k : Nat) :
    (∀ x, (parityB2Formula (2 ^ k)).eval x = parityFn (2 ^ k) x) ∧
    (parityB2Formula (2 ^ k)).leafSize = 2 ^ k ∧
    minLeafSize (parityFn (2 ^ k)) = (2 ^ k) ^ 2 :=
  ⟨eval_parityB2Formula (2 ^ k), leafSize_parityB2Formula (2 ^ k), parityPow2_minLeafSize_eq k⟩

end PNP.Hastad98AndreevCubicFormulaLBTheorem
