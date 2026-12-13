/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DY22ExactHyperplaneCoverCore
import PNP.LRT22EntropyAndInfoTheoryCore

/-!
# Exponential Lower Bound for Exact Hyperplane Covers of Disjointness (DY22)

This module completes the formalization of Benjamin E. Diamond and Amir Yehudayoff,
*"Explicit Exponential Lower Bounds for Exact Hyperplane Covers"*, ECCC TR21-148
(`https://eccc.weizmann.ac.il/report/2021/148/`), *Discrete Mathematics* 345(11):113114, 2022
(`https://doi.org/10.1016/j.disc.2022.113114`), using elementary discrete combinatorics and finite
sums, without measure-theoretic probability, real exponentials, or Stirling's approximation.

## Main Components

1. **Binary Entropy Monotonicity and Exact Integer-Power Bounds (Section 1):**
   - `binEntropy_monotoneOn_Icc_zero_half` and `binEntropy_antitoneOn_Icc_half_one`.
   - Exact integer-power entropy inequalities `25^50 > 17^34 * 8^16 * 2^45`
     (`25^250 > 17^170 * 8^80 * 2^225`) certifying `H_2(17/25) > 9/10`, and
     `30^60 < 29^58 * 2^13` (`30^3000 < 29^2900 * 2^690`) certifying `H_2(1/30) < 13/60` and
     `6/7 + (1/7) * H_2(1/30) < 373/420 < 89/100`.
2. **Zero-Stirling Finite Binomial Maximum-Term Lower Bound (Section 2):**
   - `choose_mul_pow_max_term` and `log2_choose_ge_binEntropy_sub_log2`:
     `log_2 C(m + 1, ell) >= (m + 1) * H_2(ell / (m + 1)) - log_2(m + 2)` via pure binomial
     maximum-term dominance.
   - `log2_add_two_le_div_250`: `log_2(m + 2) <= (m + 1) / 250` for all `m >= 3000` (`n >= 12002`).
3. **Definition 2.4 and Claim 2.5 via `LRT22` Entropy Subadditivity (Section 3):**
   - `GoodPartX`, `GoodPartY`, `dy22_claim2_5_good_part_x`, and `dy22_claim2_5_good_part_y`,
     using `entropy_id_uniform`, `entropy_pi_le_sum`, and `entropy_bool_eq_binEntropy` from
     `PNP.LRT22EntropyAndInfoTheoryCore`.
4. **Claim 2.6, `[DY22-E1]` Clamp Repair, and Section 2.2 Slice Bound (Section 4):**
   - `dy22_claim2_6_good_expectation` (`>= 1/10` good mass).
   - `dy22_e1_unclamped_product_refutation` refuting the literal unclamped intermediate inequality
     `0 >= (a - u)(b - u)` at `a = b = 0`, paired with the sound repair
     `max_sub_zero_mul_ge`: `max(a - u, 0) * max(b - u, 0) >= a * b - u * (a + b)`.
   - `dy22_sec2_2_slice_density_bound`: `mu_{ell_x, ell_y}(H) <= 1400 * (1/2)^(n / 600)` for
     `n = 4m + 2 >= 12002`.
5. **Main Lemma and Main Theorem for All Even `n = 2h` (Section 5):**
   - `dy22_hyperplane_disjointness_lemma`: for any commutative ring `R` (in particular any field `F`
     or `R` or `Z`), any `h : Nat`, and any hyperplane `H` contained in `D_{2h}`,
     `H.cubePoints.card * 2^(h / 15000) <= 2808 * 3^h`.
   - `dy22_exact_cover_exponential_lower_bound`: every exact hyperplane cover `C` of `D_{2h}`
     satisfies `1 <= C.length` and `2^(h / 15000) <= 2808 * C.length` (`ec(D_{2h}) >= 2^{Omega(n)}`),
     yielding the separation `dy22_monotone_dnf_vs_symmetric_separation`.
-/

set_option autoImplicit false

namespace PNP.DY22DisjointnessCoveringTheorem

open scoped BigOperators
open Finset
open PNP.DY22ExactHyperplaneCoverCore
open PNP.LRT22EntropyAndInfoTheoryCore

/-! ## Section 1: Binary Entropy Monotonicity and Exact Integer-Power Bounds -/

/-- Strict monotonicity of `log2` on `(0, infinity)`. -/
theorem log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

/-- Binary entropy `binEntropy` is monotone increasing on `[0, 1 / 2]`. -/
theorem binEntropy_monotoneOn_Icc_zero_half :
    MonotoneOn binEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  let g : ℝ → ℝ := fun u => -(u * Real.log u + (1 - u) * Real.log (1 - u))
  have hg_eq : ∀ u ∈ Set.Ioc (0 : ℝ) (1 / 2), binEntropy u = g u / Real.log 2 := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith [hu.2]
    unfold binEntropy negMulLog2 log2 g
    simp only [not_le.mpr hu0, not_le.mpr h1u, ite_false]
    ring
  have hg_cont : ContinuousOn g (Set.Ioc 0 (1 / 2)) := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    exact ContinuousAt.continuousWithinAt <|
      ((continuousAt_id.mul (Real.continuousAt_log hu0)).add
        ((continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log h1u).comp (continuousAt_const.sub continuousAt_id)))).neg
  have hg_deriv : ∀ u ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)),
      HasDerivAt g (Real.log (1 - u) - Real.log u) u := by
    intro u hu
    rw [interior_Ioc] at hu
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have d1 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log u + u * (1 / u)) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_id u).log hu0)
    have d2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x))
        ((0 - 1) * Real.log (1 - u) + (1 - u) * ((0 - 1) / (1 - u))) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h1u)
    have dsum : HasDerivAt g (-(1 * Real.log u + u * (1 / u) +
        ((0 - 1) * Real.log (1 - u) + (1 - u) * ((0 - 1) / (1 - u))))) u := (d1.add d2).neg
    have hval : -(1 * Real.log u + u * (1 / u) +
        ((0 - 1) * Real.log (1 - u) + (1 - u) * ((0 - 1) / (1 - u)))) =
        Real.log (1 - u) - Real.log u := by
      field_simp [hu0, h1u]; ring
    rwa [hval] at dsum
  have hg_mono : MonotoneOn g (Set.Ioc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2)) hg_cont
      (fun u hu => (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hg_deriv u hu).deriv]
    rw [interior_Ioc] at hu
    have hle : Real.log u ≤ Real.log (1 - u) := Real.log_le_log hu.1 (by linarith [hu.2])
    linarith
  intro x hx y hy hxy
  by_cases hx0 : x = 0
  · subst hx0
    rw [binEntropy_zero]
    exact binEntropy_nonneg hy.1 (by linarith [hy.2])
  · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    rw [hg_eq x ⟨hx_pos, hx.2⟩, hg_eq y ⟨hy_pos, hy.2⟩]
    exact div_le_div_of_nonneg_right (hg_mono ⟨hx_pos, hx.2⟩ ⟨hy_pos, hy.2⟩ hxy)
      (le_of_lt log_two_pos)

/-- Binary entropy `binEntropy` is antitone decreasing on `[1 / 2, 1]`. -/
theorem binEntropy_antitoneOn_Icc_half_one :
    AntitoneOn binEntropy (Set.Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [← binEntropy_symm x, ← binEntropy_symm y]
  exact binEntropy_monotoneOn_Icc_zero_half ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

/-- Exact identity expressing `b * binEntropy (a / b)` as a base-2 log of integer powers. -/
theorem nat_mul_binEntropy_div {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (b : ℝ) * binEntropy ((a : ℝ) / (b : ℝ)) =
      log2 ((b : ℝ) ^ b) - log2 ((a : ℝ) ^ a * ((b - a : ℕ) : ℝ) ^ (b - a)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast (lt_trans ha hab)
  have hbaR : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hab)
  have h1sub : (1 : ℝ) - (a : ℝ) / (b : ℝ) = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
    have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
    rw [hcast]; field_simp [ne_of_gt hbR]
  have hp_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos haR hbR
  have hq_pos : (0 : ℝ) < 1 - (a : ℝ) / (b : ℝ) := by rw [h1sub]; exact div_pos hbaR hbR
  unfold binEntropy negMulLog2
  simp only [not_le.mpr hp_pos, not_le.mpr hq_pos, ite_false]
  rw [h1sub, log2_div (ne_of_gt haR) (ne_of_gt hbR), log2_div (ne_of_gt hbaR) (ne_of_gt hbR),
    log2_mul (pow_ne_zero _ (ne_of_gt haR)) (pow_ne_zero _ (ne_of_gt hbaR)),
    log2_pow, log2_pow, log2_pow]
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
  have hmul : (b : ℝ) * (-((a : ℝ) / (b : ℝ)) * (log2 a - log2 b) +
      -(((b - a : ℕ) : ℝ) / (b : ℝ)) * (log2 ((b - a : ℕ) : ℝ) - log2 b)) =
      -((a : ℝ) * (log2 a - log2 b)) - ((b - a : ℕ) : ℝ) * (log2 ((b - a : ℕ) : ℝ) - log2 b) := by
    field_simp [ne_of_gt hbR]; ring
  rw [hmul]
  have hsum : (a : ℝ) * log2 b + ((b - a : ℕ) : ℝ) * log2 b = (b : ℝ) * log2 b := by
    rw [hcast]; ring
  linarith

/-- **Exact Integer-Power Entropy Lower Bound (`H_2(17/25) > 9/10`):**
Certified by `17^34 * 8^16 * 2^45 < 25^50` (and its 5th power `17^170 * 8^80 * 2^225 < 25^250`). -/
theorem binEntropy_17_div_25_gt :
    (17 : ℕ) ^ 34 * 8 ^ 16 * 2 ^ 45 < 25 ^ 50 ∧
    (17 : ℕ) ^ 170 * 8 ^ 80 * 2 ^ 225 < 25 ^ 250 ∧
    (9 / 10 : ℝ) < binEntropy (17 / 25 : ℝ) := by
  have h50 : (17 : ℕ) ^ 34 * 8 ^ 16 * 2 ^ 45 < 25 ^ 50 := by norm_num
  have h250 : (17 : ℕ) ^ 170 * 8 ^ 80 * 2 ^ 225 < 25 ^ 250 := by
    have hpow := Nat.pow_lt_pow_left h50 (by norm_num : 5 ≠ 0)
    have hlhs : ((17 : ℕ) ^ 34 * 8 ^ 16 * 2 ^ 45) ^ 5 = 17 ^ 170 * 8 ^ 80 * 2 ^ 225 := by ring
    have hrhs : ((25 : ℕ) ^ 50) ^ 5 = 25 ^ 250 := by ring
    rwa [hlhs, hrhs] at hpow
  refine ⟨h50, h250, ?_⟩
  have hEq := nat_mul_binEntropy_div (a := 17) (b := 25) (by norm_num) (by norm_num)
  rw [show 25 - 17 = 8 by norm_num] at hEq
  have hR : ((17 : ℝ) ^ 34 * 8 ^ 16 * 2 ^ 45) < (25 : ℝ) ^ 50 := by exact_mod_cast h50
  have hlog := log2_lt_log2 (by positivity : (0 : ℝ) < (17 : ℝ) ^ 34 * 8 ^ 16 * 2 ^ 45) hR
  rw [log2_mul (by positivity) (by positivity), log2_mul (by positivity) (by positivity),
    log2_pow, log2_pow, log2_pow, log2_pow, log2_two] at hlog
  rw [log2_mul (by positivity) (by positivity), log2_pow, log2_pow, log2_pow] at hEq
  push_cast at hlog hEq
  linarith

/-- **Exact Integer-Power Entropy Upper Bound (`H_2(1/30) < 13/60`):**
Certified by `30^60 < 29^58 * 2^13` (and `30^3000 < 29^2900 * 2^690`), giving
`6/7 + (1/7) * H_2(1/30) < 373/420 < 89/100`. -/
theorem binEntropy_1_div_30_lt :
    (30 : ℕ) ^ 60 < 29 ^ 58 * 2 ^ 13 ∧
    (30 : ℕ) ^ 3000 < 29 ^ 2900 * 2 ^ 690 ∧
    binEntropy (1 / 30 : ℝ) < 13 / 60 ∧
    (6 / 7 : ℝ) + (1 / 7 : ℝ) * binEntropy (1 / 30 : ℝ) < 373 / 420 ∧
    (6 / 7 : ℝ) + (1 / 7 : ℝ) * binEntropy (1 / 30 : ℝ) < 89 / 100 := by
  have h60 : (30 : ℕ) ^ 60 < 29 ^ 58 * 2 ^ 13 := by norm_num
  have h3000 : (30 : ℕ) ^ 3000 < 29 ^ 2900 * 2 ^ 690 := by
    have hpow := Nat.pow_lt_pow_left h60 (by norm_num : 50 ≠ 0)
    have hlhs : ((30 : ℕ) ^ 60) ^ 50 = 30 ^ 3000 := by
      rw [← pow_mul, show 60 * 50 = 3000 by norm_num]
    have hrhs : ((29 : ℕ) ^ 58 * 2 ^ 13) ^ 50 = 29 ^ 2900 * 2 ^ 650 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 58 * 50 = 2900 by norm_num,
        show 13 * 50 = 650 by norm_num]
    rw [hlhs, hrhs] at hpow
    have h690 : (2 : ℕ) ^ 650 ≤ 2 ^ 690 := by
      rw [show (690 : ℕ) = 650 + 40 by decide, pow_add]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) 40)
    exact hpow.trans_le (Nat.mul_le_mul_left _ h690)
  have hent : binEntropy (1 / 30 : ℝ) < 13 / 60 := by
    have hEq := nat_mul_binEntropy_div (a := 1) (b := 30) (by norm_num) (by norm_num)
    rw [show 30 - 1 = 29 by norm_num] at hEq
    have hR : (30 : ℝ) ^ 60 < (29 : ℝ) ^ 58 * 2 ^ 13 := by exact_mod_cast h60
    have hlog := log2_lt_log2 (by positivity : (0 : ℝ) < (30 : ℝ) ^ 60) hR
    rw [log2_mul (by positivity) (by positivity), log2_pow, log2_pow, log2_pow, log2_two] at hlog
    rw [Nat.cast_one, one_pow, one_mul, log2_pow, log2_pow] at hEq
    push_cast at hlog hEq
    linarith
  exact ⟨h60, h3000, hent, by linarith, by linarith⟩

/-! ## Section 2: Zero-Stirling Finite Binomial Maximum-Term Lower Bound -/

/-- **Maximum-Term Dominance for Binomial Distribution (`0`-Stirling):**
For `1 <= ell < N`, `p = ell / N`, every term `C(N, k) p^k (1 - p)^(N - k)` (`k <= N`) is
bounded above by the mode term at `k = ell`. -/
theorem choose_mul_pow_max_term {N ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓN : ℓ < N) :
    let p : ℝ := (ℓ : ℝ) / (N : ℝ)
    ∀ k : ℕ, k ≤ N →
      (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤
        (Nat.choose N ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (N - ℓ) := by
  intro p
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_trans (Nat.zero_lt_of_lt hℓ1) hℓN)
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hNℓ_pos : (0 : ℝ) < ((N - ℓ : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hℓN)
  have hp_pos : 0 < p := div_pos hℓ_pos hN_pos
  have hq_eq : 1 - p = ((N - ℓ : ℕ) : ℝ) / (N : ℝ) := by
    dsimp [p]
    rw [Nat.cast_sub (le_of_lt hℓN)]; field_simp [ne_of_gt hN_pos]
  have hq_pos : 0 < 1 - p := by rw [hq_eq]; exact div_pos hNℓ_pos hN_pos
  let term : ℕ → ℝ := fun k => (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k)
  have hstep_up : ∀ k : ℕ, k < ℓ → term k ≤ term (k + 1) := by
    intro k hk
    have hkN : k < N := lt_trans hk hℓN
    have hrec : (Nat.choose N (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose N k : ℝ) * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    have hNk : N - k = (N - (k + 1)) + 1 := by omega
    have hrat : ((k + 1 : ℕ) : ℝ) * (1 - p) ≤ ((N - k : ℕ) : ℝ) * p := by
      rw [hq_eq]; dsimp [p]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hN_pos]
      have hnat : (k + 1) * (N - ℓ) ≤ (N - k) * ℓ := by
        zify [le_of_lt hℓN, le_of_lt hkN]
        nlinarith
      exact_mod_cast hnat
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hk1_pos
    dsimp only [term]
    rw [hNk, pow_succ (1 - p), pow_succ p]
    have hlhs : (Nat.choose N k : ℝ) * p ^ k * ((1 - p) ^ (N - (k + 1)) * (1 - p)) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((k + 1 : ℕ) : ℝ) * (1 - p)) := by ring
    have hrhs : (Nat.choose N (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((N - k : ℕ) : ℝ) * p) := by
      calc (Nat.choose N (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)) * ((k + 1 : ℕ) : ℝ)
          = ((Nat.choose N (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * p ^ k * (1 - p) ^ (N - (k + 1)) * p := by ring
        _ = ((Nat.choose N k : ℝ) * ((N - k : ℕ) : ℝ)) * p ^ k * (1 - p) ^ (N - (k + 1)) * p := by rw [hrec]
        _ = (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((N - k : ℕ) : ℝ) * p) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hrat (by positivity)
  have hstep_dn : ∀ k : ℕ, ℓ ≤ k → k < N → term (k + 1) ≤ term k := by
    intro k hk hkN
    have hrec : (Nat.choose N (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose N k : ℝ) * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    have hNk : N - k = (N - (k + 1)) + 1 := by omega
    have hrat : ((N - k : ℕ) : ℝ) * p ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) := by
      rw [hq_eq]; dsimp [p]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hN_pos]
      have hnat : (N - k) * ℓ ≤ (k + 1) * (N - ℓ) := by
        zify [le_of_lt hℓN, le_of_lt hkN]
        nlinarith
      exact_mod_cast hnat
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hk1_pos
    dsimp only [term]
    rw [hNk, pow_succ (1 - p), pow_succ p]
    have hlhs : (Nat.choose N (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((N - k : ℕ) : ℝ) * p) := by
      calc (Nat.choose N (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)) * ((k + 1 : ℕ) : ℝ)
          = ((Nat.choose N (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * p ^ k * (1 - p) ^ (N - (k + 1)) * p := by ring
        _ = ((Nat.choose N k : ℝ) * ((N - k : ℕ) : ℝ)) * p ^ k * (1 - p) ^ (N - (k + 1)) * p := by rw [hrec]
        _ = (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((N - k : ℕ) : ℝ) * p) := by ring
    have hrhs : (Nat.choose N k : ℝ) * p ^ k * ((1 - p) ^ (N - (k + 1)) * (1 - p)) * ((k + 1 : ℕ) : ℝ) =
        (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)) * (((k + 1 : ℕ) : ℝ) * (1 - p)) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hrat (by positivity)
  have hup : ∀ d : ℕ, d ≤ ℓ → term (ℓ - d) ≤ term ℓ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hlt : ℓ - (d + 1) < ℓ := by omega
      have hsucc : ℓ - (d + 1) + 1 = ℓ - d := by omega
      exact (hstep_up (ℓ - (d + 1)) hlt).trans (hsucc ▸ ih (by omega))
  have hdn : ∀ d : ℕ, ℓ + d ≤ N → term (ℓ + d) ≤ term ℓ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hlt : ℓ + d < N := by omega
      exact (hstep_dn (ℓ + d) (by omega) hlt).trans (ih (by omega))
  intro k hkN
  by_cases hkℓ : k ≤ ℓ
  · simpa [Nat.sub_sub_self hkℓ] using hup (ℓ - k) (by omega)
  · simpa [Nat.add_sub_cancel' (by omega : ℓ ≤ k)] using hdn (k - ℓ) (by omega)

/-- **Zero-Stirling Binomial Entropy Lower Bound:**
For `1 <= ell <= m`, `(m + 1) * H_2(ell / (m + 1)) - log_2(m + 2) <= log_2 C(m + 1, ell)`. -/
theorem log2_choose_ge_binEntropy_sub_log2 {m ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    ((m + 1 : ℕ) : ℝ) * binEntropy ((ℓ : ℝ) / ((m + 1 : ℕ) : ℝ)) - log2 ((m + 2 : ℕ) : ℝ) ≤
      log2 (Nat.choose (m + 1) ℓ : ℝ) := by
  let N : ℕ := m + 1
  have hℓN : ℓ < N := by omega
  let p : ℝ := (ℓ : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hℓ1) hN_pos
  have hq_pos : 0 < 1 - p := by
    dsimp [p]
    rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast hℓN
  have hsum : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((Nat.choose N ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (N - ℓ)) := by
    have hbin : (1 : ℝ) = ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) := by
      have h1 : (p + (1 - p)) ^ N = 1 := by rw [add_sub_cancel, one_pow]
      conv_lhs => rw [← h1, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    conv_lhs => rw [hbin]
    calc (∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k))
        ≤ ∑ _k ∈ Finset.range (N + 1), ((Nat.choose N ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (N - ℓ)) :=
          Finset.sum_le_sum fun k hk => choose_mul_pow_max_term hℓ1 hℓN k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ((m + 2 : ℕ) : ℝ) * ((Nat.choose N ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (N - ℓ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hch_pos : (0 : ℝ) < (Nat.choose N ℓ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hlog := log2_le_log2 (by norm_num : (0 : ℝ) < 1) hsum
  rw [log2_one, log2_mul (by positivity) (by positivity), log2_mul (by positivity) (by positivity),
    log2_mul (ne_of_gt hch_pos) (by positivity), log2_pow, log2_pow] at hlog
  have hH : ((N : ℝ) * binEntropy p) = -((ℓ : ℝ) * log2 p) - (((N - ℓ : ℕ) : ℝ) * log2 (1 - p)) := by
    unfold binEntropy negMulLog2
    simp only [not_le.mpr hp_pos, not_le.mpr hq_pos, ite_false]
    have hq_sub : 1 - p = ((N - ℓ : ℕ) : ℝ) / (N : ℝ) := by
      dsimp [p]; rw [Nat.cast_sub (le_of_lt hℓN)]; field_simp [ne_of_gt hN_pos]
    rw [hq_sub]; dsimp [p]
    field_simp [ne_of_gt hN_pos]
    ring
  change ((N : ℝ) * binEntropy p) - log2 ((m + 2 : ℕ) : ℝ) ≤ log2 (Nat.choose N ℓ : ℝ)
  linarith

/-- Induction bound `(m + 2)^250 <= 2^(m + 1)` for all `m >= 3000` (`n = 4m + 2 >= 12002`). -/
theorem pow_250_le_two_pow_succ {m : ℕ} (hm : 3000 ≤ m) :
    (m + 2) ^ 250 ≤ 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hstep : ∀ n : ℕ, (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := fun n => by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right (2 ^ n) (by decide)
    calc (3000 + 2) ^ 250 ≤ (2 ^ 12) ^ 250 := Nat.pow_le_pow_left (by norm_num) 250
      _ = 2 ^ 3000 := by rw [← pow_mul, show 12 * 250 = 3000 by norm_num]
      _ ≤ 2 ^ (3000 + 1) := hstep 3000
  | succ k hk ih =>
    have hbern : ∀ d : ℕ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → 1 - (d : ℚ) * t ≤ (1 - t) ^ d := by
      intro d t ht0 ht1
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [pow_succ]
        have hnn : 0 ≤ (d : ℚ) * t ^ 2 := by positivity
        have h1 : 1 - ((d + 1 : ℕ) : ℚ) * t ≤ (1 - (d : ℚ) * t) * (1 - t) := by
          push_cast; nlinarith only [hnn]
        exact h1.trans (mul_le_mul_of_nonneg_right ihd (by linarith))
    have hstepQ : ((k + 3 : ℕ) : ℚ) ^ 250 ≤ 2 * ((k + 2 : ℕ) : ℚ) ^ 250 := by
      have hk3_pos : (0 : ℚ) < ((k + 3 : ℕ) : ℚ) := by positivity
      have ht0 : (0 : ℚ) ≤ 1 / ((k + 3 : ℕ) : ℚ) := by positivity
      have ht1 : (1 : ℚ) / ((k + 3 : ℕ) : ℚ) ≤ 1 := by
        rw [div_le_one hk3_pos]; exact_mod_cast (by omega : 1 ≤ k + 3)
      have hb := hbern 250 (1 / ((k + 3 : ℕ) : ℚ)) ht0 ht1
      have hhalf : (1 / 2 : ℚ) ≤ 1 - (250 : ℚ) * (1 / ((k + 3 : ℕ) : ℚ)) := by
        rw [mul_one_div, le_sub_iff_add_le, show (1 / 2 : ℚ) + 250 / ((k + 3 : ℕ) : ℚ) ≤ 1 ↔
          250 / ((k + 3 : ℕ) : ℚ) ≤ 1 / 2 by constructor <;> intro h <;> linarith]
        rw [div_le_iff₀ hk3_pos]
        have hk3 : (500 : ℚ) ≤ ((k + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 500 ≤ k + 3)
        linarith
      have hbase : 1 - 1 / ((k + 3 : ℕ) : ℚ) = ((k + 2 : ℕ) : ℚ) / ((k + 3 : ℕ) : ℚ) := by
        field_simp [ne_of_gt hk3_pos]; push_cast; ring
      have hpow_ge : (1 / 2 : ℚ) ≤ (((k + 2 : ℕ) : ℚ) / ((k + 3 : ℕ) : ℚ)) ^ 250 := by
        rw [← hbase]; exact hhalf.trans hb
      rw [div_pow, le_div_iff₀ (by positivity)] at hpow_ge
      linarith
    have hstepN : (k + 3) ^ 250 ≤ 2 * (k + 2) ^ 250 := by exact_mod_cast hstepQ
    calc (k + 1 + 2) ^ 250 = (k + 3) ^ 250 := by congr 1
      _ ≤ 2 * (k + 2) ^ 250 := hstepN
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 1) := by rw [← pow_succ']

/-- Explicit logarithmic slack bound `log_2(m + 2) <= (m + 1) / 250` for all `m >= 3000`. -/
theorem log2_add_two_le_div_250 {m : ℕ} (hm : 3000 ≤ m) :
    log2 ((m + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 250 := by
  have hR : ((m + 2 : ℕ) : ℝ) ^ 250 ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast pow_250_le_two_pow_succ hm
  have hlog := log2_le_log2 (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ 250) hR
  rw [log2_pow, log2_pow, log2_two, mul_one] at hlog
  push_cast at hlog ⊢
  linarith

/-! ## Section 3: Definition 2.4 and Claim 2.5 via `LRT22` Entropy Subadditivity -/

/-- Explicit exponential slack `2^{-(4m + 2) / 600}` (using floor integer division `n / 600`). -/
noncomputable def slackEps (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((4 * m + 2) / 600)

/-- `0 < slackEps m`. -/
theorem slackEps_pos (m : ℕ) : 0 < slackEps m := by
  unfold slackEps; positivity

/-- **Definition 2.4 (`GoodPartX`):** Partition `t` is `X`-good for `(A, ell_x)` iff
`Pr[X_1 in A | T = t] >= (1 / 70) * Pr[X_0 in A | T = t] - 2^{-n / 600}`. -/
def GoodPartX (m : ℕ) (A : Finset (Finset (Fin (2 * m + 1)))) (ℓx : ℕ) (t : BalancedPart m) : Prop :=
  (1 / 70 : ℝ) * (probX0 A ℓx t : ℝ) - slackEps m ≤ (probX1 A ℓx t : ℝ)

/-- **Definition 2.4 (`GoodPartY`):** Partition `t` is `Y`-good for `(B, ell_y)` iff `t.swap`
is `X`-good for `(B, ell_y)`. -/
def GoodPartY (m : ℕ) (B : Finset (Finset (Fin (2 * m + 1)))) (ℓy : ℕ) (t : BalancedPart m) : Prop :=
  GoodPartX m B ℓy t.swap

open Classical in
/-- **Claim 2.5 (`dy22_claim2_5_good_part_x`):** For `m >= 3000` (`n >= 12002`),
`GoodWeight (2m + 1) ell_x`, and any fixed `zy` with `|zy| = m`, strictly fewer than `1 / 7`
of the `m + 1` pivots `i notin zy` produce a bad partition `not GoodPartX`. -/
theorem dy22_claim2_5_good_part_x {m ℓx : ℕ} (hm : 3000 ≤ m) (hg : GoodWeight (2 * m + 1) ℓx)
    (A : Finset (Finset (Fin (2 * m + 1)))) (zy : Finset (Fin (2 * m + 1))) (hzy : zy.card = m) :
    (((Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ zy} =>
        ¬ GoodPartX m A ℓx (BalancedPart.mkOfZy zy hzy i.1 i.2)).card : ℝ) / ((m + 1 : ℕ) : ℝ)) <
      1 / 7 := by
  rcases goodWeight_odd_bounds hg with ⟨hℓ1, hℓm, h25, _⟩
  let Bad := Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ zy} =>
    ¬ GoodPartX m A ℓx (BalancedPart.mkOfZy zy hzy i.1 i.2)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  by_cases hsmall : (probXOfZy A ℓx zy : ℝ) < slackEps m
  · have hemp : Bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hbad : ¬ GoodPartX m A ℓx (BalancedPart.mkOfZy zy hzy i.1 i.2) := (Finset.mem_filter.mp hi).2
      apply hbad
      unfold GoodPartX
      set t := BalancedPart.mkOfZy zy hzy i.1 i.2
      have hc23 : (probX0 A ℓx t : ℝ) ≤ (25 / 8 : ℝ) * (probX A ℓx t : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr (dy22_claim2_3_ratio hg A t).1
      have hpx_eq : probX A ℓx t = probXOfZy A ℓx zy := rfl
      have hpx1_nn : (0 : ℝ) ≤ (probX1 A ℓx t : ℝ) := by exact_mod_cast (probs_nonneg A ℓx t).2.2.1
      have hu_pos : 0 < slackEps m := slackEps_pos m
      rw [hpx_eq] at hc23
      linarith
    change (Bad.card : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 / 7
    rw [hemp]; simp
  · push Not at hsmall
    let Ahat : Finset (Finset (Fin (2 * m + 1))) := (zyᶜ.powersetCard ℓx).filter (· ∈ A)
    have hch_pos : (0 : ℝ) < (Nat.choose (m + 1) ℓx : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hAhat_ge : slackEps m * (Nat.choose (m + 1) ℓx : ℝ) ≤ (Ahat.card : ℝ) := by
      have hdef : (probXOfZy A ℓx zy : ℝ) = (Ahat.card : ℝ) / (Nat.choose (m + 1) ℓx : ℝ) := by
        unfold probXOfZy; push_cast; rfl
      rw [hdef, le_div_iff₀ hch_pos] at hsmall
      exact hsmall
    have hAhat_pos : (0 : ℝ) < (Ahat.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (slackEps_pos m) hch_pos) hAhat_ge
    have hAhat_ne : Ahat.Nonempty := Finset.card_pos.mp (by exact_mod_cast hAhat_pos)
    have hcard_compl : Fintype.card {i : Fin (2 * m + 1) // i ∉ zy} = m + 1 := by
      have heq : Fintype.card {i : Fin (2 * m + 1) // i ∉ zy} = zyᶜ.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
            invFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Finset.card_compl, Fintype.card_fin, hzy]; omega
    let e : Fin (m + 1) ≃ {i : Fin (2 * m + 1) // i ∉ zy} :=
      (Fintype.equivFinOfCardEq hcard_compl).symm
    let G : Finset (Fin (2 * m + 1)) → (Fin (m + 1) → Bool) := fun s j => decide ((e j).1 ∈ s)
    have hG_inj : Set.InjOn G (Ahat : Set (Finset (Fin (2 * m + 1)))) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have hsub₁ : s₁ ⊆ zyᶜ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs₁).1).1
      have hsub₂ : s₂ ⊆ zyᶜ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs₂).1).1
      ext x
      by_cases hx : x ∈ zy
      · have h1 : x ∉ s₁ := fun h => (Finset.mem_compl.mp (hsub₁ h)) hx
        have h2 : x ∉ s₂ := fun h => (Finset.mem_compl.mp (hsub₂ h)) hx
        simp [h1, h2]
      · have hj := congrFun hEq (e.symm ⟨x, hx⟩)
        dsimp only [G] at hj
        rw [e.apply_symm_apply] at hj
        simpa using hj
    let Sbool : Finset (Fin (m + 1) → Bool) := Ahat.image G
    have hSbool_card : Sbool.card = Ahat.card := Finset.card_image_of_injOn hG_inj
    have hSbool_ne : Sbool.Nonempty := hAhat_ne.image G
    let ν : FinDist (Fin (m + 1) → Bool) := FinDist.uniform Sbool hSbool_ne
    have hent_eq : entropy ν id = log2 (Ahat.card : ℝ) := by
      rw [entropy_id_uniform, hSbool_card]
    have hsubadd : log2 (Ahat.card : ℝ) ≤ ∑ j : Fin (m + 1), entropy ν (fun x => x j) := by
      rw [← hent_eq]
      exact entropy_pi_le_sum (m + 1) ν id
    have hcoord_prob : ∀ j : Fin (m + 1),
        ν.probEvent (fun x => x j = true) =
          ((Ahat.filter fun s => (e j).1 ∈ s).card : ℝ) / (Ahat.card : ℝ) := fun j => by
      dsimp only [ν]
      rw [FinDist.probEvent_uniform, hSbool_card]
      congr 1
      have hbij : (Sbool.filter fun x => x j = true).card =
          (Ahat.filter fun s => (e j).1 ∈ s).card := by
        refine Finset.card_bij (fun x _ => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1))
          ?_ ?_ ?_
        · intro x hx
          have hximg := (Finset.mem_filter.mp hx).1
          have hxj := (Finset.mem_filter.mp hx).2
          have hspec := Classical.choose_spec (Finset.mem_image.mp hximg)
          refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
          have hGeq := congrFun hspec.2 j
          dsimp only [G] at hGeq
          exact of_decide_eq_true (hGeq.trans hxj)
        · intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx₁).1)
          have h2 := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hx₂).1)
          rw [← h1.2, ← h2.2, hEq]
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsA, hse⟩
          have hGs : G s ∈ Sbool.filter (fun x => x j = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem G hsA, by simp [G, hse]⟩
          refine ⟨G s, hGs, ?_⟩
          have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hGs).1)
          exact hG_inj hspec.1 hsA hspec.2
      exact_mod_cast hbij
    have hbad_coord : ∀ j : Fin (m + 1),
        e j ∈ Bad → entropy ν (fun x => x j) ≤ binEntropy (1 / 30 : ℝ) := by
      intro j hj
      rw [entropy_bool_eq_binEntropy, hcoord_prob j]
      have hbad : ¬ GoodPartX m A ℓx (BalancedPart.mkOfZy zy hzy (e j).1 (e j).2) :=
        (Finset.mem_filter.mp hj).2
      unfold GoodPartX at hbad
      push Not at hbad
      set t := BalancedPart.mkOfZy zy hzy (e j).1 (e j).2
      have hrat := pivot_count_div_eq_probX1_mul_ratio hℓ1 hℓm A t
      have hratR : (((Ahat.filter fun s => (e j).1 ∈ s).card : ℝ) / (Nat.choose (m + 1) ℓx : ℝ)) =
          (probX1 A ℓx t : ℝ) * ((ℓx : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have hfilt : ((t.zyᶜ.powersetCard ℓx).filter fun s => t.pivot ∈ s ∧ s ∈ A) =
            Ahat.filter fun s => (e j).1 ∈ s := by
          ext s; simp only [Ahat, t, BalancedPart.mkOfZy, Finset.mem_filter]; tauto
        rw [hfilt] at hrat
        simpa using congrArg ((↑) : ℚ → ℝ) hrat
      have hℓ_lt : (ℓx : ℝ) / ((m + 1 : ℕ) : ℝ) < 17 / 25 := by
        rw [div_lt_iff₀ hm1_pos]
        have h25R : 25 * (ℓx : ℝ) < 17 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h25
        linarith
      have hpx1_lt : (probX1 A ℓx t : ℝ) < (1 / 70 : ℝ) * (probX0 A ℓx t : ℝ) := by
        linarith [slackEps_pos m]
      have hc23 : (probX0 A ℓx t : ℝ) ≤ (25 / 8 : ℝ) * (probXOfZy A ℓx zy : ℝ) := by
        have hq : probX0 A ℓx t ≤ (25 / 8 : ℚ) * probXOfZy A ℓx zy := (dy22_claim2_3_ratio hg A t).1
        have hR : ((probX0 A ℓx t : ℚ) : ℝ) ≤ (((25 / 8 : ℚ) * probXOfZy A ℓx zy : ℚ) : ℝ) :=
          Rat.cast_mono hq
        push_cast at hR
        exact hR
      have hpx0_nn : (0 : ℝ) ≤ (probX0 A ℓx t : ℝ) := by exact_mod_cast (probs_nonneg A ℓx t).2.1
      have hpx1_nn : (0 : ℝ) ≤ (probX1 A ℓx t : ℝ) := by exact_mod_cast (probs_nonneg A ℓx t).2.2.1
      have hℓ_pos : (0 : ℝ) < (ℓx : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos (by exact_mod_cast hℓ1) hm1_pos
      have hprod_lt : (probX1 A ℓx t : ℝ) * ((ℓx : ℝ) / ((m + 1 : ℕ) : ℝ)) <
          (1 / 30 : ℝ) * (probXOfZy A ℓx zy : ℝ) := by
        have h1 : (probX1 A ℓx t : ℝ) * ((ℓx : ℝ) / ((m + 1 : ℕ) : ℝ)) <
            ((1 / 70 : ℝ) * (probX0 A ℓx t : ℝ)) * (17 / 25 : ℝ) := by
          have ha := mul_lt_mul_of_pos_right hpx1_lt hℓ_pos
          have hb := mul_le_mul_of_nonneg_left hℓ_lt.le (by positivity : (0 : ℝ) ≤ (1 / 70 : ℝ) * (probX0 A ℓx t : ℝ))
          exact lt_of_lt_of_le ha hb
        have h2 : ((1 / 70 : ℝ) * (probX0 A ℓx t : ℝ)) * (17 / 25 : ℝ) ≤
            (17 / 560 : ℝ) * (probXOfZy A ℓx zy : ℝ) := by linarith
        have hpx_pos : (0 : ℝ) < (probXOfZy A ℓx zy : ℝ) :=
          lt_of_lt_of_le (slackEps_pos m) hsmall
        linarith
      have hprob_lt : ((Ahat.filter fun s => (e j).1 ∈ s).card : ℝ) / (Ahat.card : ℝ) < 1 / 30 := by
        rw [div_lt_iff₀ hAhat_pos]
        have hdef : (probXOfZy A ℓx zy : ℝ) = (Ahat.card : ℝ) / (Nat.choose (m + 1) ℓx : ℝ) := by
          unfold probXOfZy; push_cast; rfl
        rw [hdef, ← hratR] at hprod_lt
        have hmul := mul_lt_mul_of_pos_right hprod_lt hch_pos
        rw [div_mul_cancel₀ _ (ne_of_gt hch_pos), mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hch_pos)] at hmul
        linarith
      exact binEntropy_monotoneOn_Icc_zero_half
        ⟨by positivity, by linarith⟩ ⟨by norm_num, by norm_num⟩ hprob_lt.le
    have hlb : ((m + 1 : ℕ) : ℝ) * (667 / 750 : ℝ) ≤ log2 (Ahat.card : ℝ) := by
      have hlog_ge := log2_le_log2 (mul_pos (slackEps_pos m) hch_pos) hAhat_ge
      rw [log2_mul (ne_of_gt (slackEps_pos m)) (ne_of_gt hch_pos)] at hlog_ge
      have hlog_u : log2 (slackEps m) = -(((4 * m + 2) / 600 : ℕ) : ℝ) := by
        unfold slackEps
        rw [log2_pow, one_div, log2_inv, log2_two]; ring
      have hdiv_le : (((4 * m + 2) / 600 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 150 := by
        have hnat : 600 * ((4 * m + 2) / 600) ≤ 4 * (m + 1) := by
          have := Nat.mul_div_le (4 * m + 2) 600; omega
        have hR : (600 : ℝ) * (((4 * m + 2) / 600 : ℕ) : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hbin_ge := log2_choose_ge_binEntropy_sub_log2 hℓ1 hℓm
      have hp_lo : (1 / 2 : ℝ) ≤ (ℓx : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm1_pos]
        have hlo : 49 * (2 * m + 1) ≤ 150 * ℓx := hg.1
        have hnat : m + 1 ≤ 2 * ℓx := by omega
        have hR : ((m + 1 : ℕ) : ℝ) ≤ 2 * (ℓx : ℝ) := by exact_mod_cast hnat
        linarith
      have hp_hi : (ℓx : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 17 / 25 := by
        rw [div_le_iff₀ hm1_pos]
        have h25R : 25 * (ℓx : ℝ) ≤ 17 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h25.le
        linarith
      have hH_ge : (9 / 10 : ℝ) ≤ binEntropy ((ℓx : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
        binEntropy_17_div_25_gt.2.2.le.trans
          (binEntropy_antitoneOn_Icc_half_one ⟨hp_lo, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp_hi)
      have hlog_m2 := log2_add_two_le_div_250 hm
      rw [hlog_u] at hlog_ge
      nlinarith only [hlog_ge, hdiv_le, hbin_ge, hH_ge, hlog_m2, hm1_pos]
    by_contra hge
    push Not at hge
    change 1 / 7 ≤ (Bad.card : ℝ) / ((m + 1 : ℕ) : ℝ) at hge
    have hBad_ge : ((m + 1 : ℕ) : ℝ) / 7 ≤ (Bad.card : ℝ) := by
      have := (le_div_iff₀ hm1_pos).mp hge; linarith
    let BadFin : Finset (Fin (m + 1)) := Finset.univ.filter fun j => e j ∈ Bad
    have hBadFin_card : BadFin.card = Bad.card := by
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ hEq; exact e.injective hEq
      · intro i hi
        exact ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩,
          e.apply_symm_apply i⟩
    have hub : (∑ j : Fin (m + 1), entropy ν (fun x => x j)) ≤
        ((m + 1 : ℕ) : ℝ) - (Bad.card : ℝ) * (1 - binEntropy (1 / 30 : ℝ)) := by
      have hpt : ∀ j : Fin (m + 1), entropy ν (fun x => x j) ≤
          if j ∈ BadFin then binEntropy (1 / 30 : ℝ) else 1 := fun j => by
        by_cases hj : j ∈ BadFin
        · simp only [hj, ↓reduceIte]; exact hbad_coord j (Finset.mem_filter.mp hj).2
        · simp only [hj, ↓reduceIte]; exact entropy_bool_le_one ν (fun x => x j)
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
      have hsplit : (∑ j : Fin (m + 1), if j ∈ BadFin then binEntropy (1 / 30 : ℝ) else 1) =
          (BadFin.card : ℝ) * binEntropy (1 / 30 : ℝ) + ((m + 1 - BadFin.card : ℕ) : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        have hfilt : (Finset.univ.filter fun j : Fin (m + 1) => j ∈ BadFin) = BadFin := by
          ext j; simp
        rw [hfilt]
        congr 1
        have hcompl : (Finset.univ.filter fun j : Fin (m + 1) => j ∉ BadFin).card =
            m + 1 - BadFin.card := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
            (fun j => j ∈ BadFin)
          rw [hfilt, Finset.card_univ, Fintype.card_fin] at this
          omega
        exact_mod_cast hcompl
      have hle_m1 : BadFin.card ≤ m + 1 := by
        simpa using (Finset.card_le_univ BadFin)
      have hcast_sub : ((m + 1 - BadFin.card : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (BadFin.card : ℝ) :=
        Nat.cast_sub hle_m1
      rw [hsplit, hcast_sub, hBadFin_card] at hsum_le
      linarith
    have h1mH : 0 ≤ 1 - binEntropy (1 / 30 : ℝ) := by linarith [binEntropy_1_div_30_lt.2.2.1]
    have hub2 : (∑ j : Fin (m + 1), entropy ν (fun x => x j)) <
        ((m + 1 : ℕ) : ℝ) * (373 / 420 : ℝ) := by
      have hstep : ((m + 1 : ℕ) : ℝ) - (Bad.card : ℝ) * (1 - binEntropy (1 / 30 : ℝ)) ≤
          ((m + 1 : ℕ) : ℝ) * ((6 / 7 : ℝ) + (1 / 7 : ℝ) * binEntropy (1 / 30 : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hBad_ge h1mH
        linarith
      have hstrict := mul_lt_mul_of_pos_left binEntropy_1_div_30_lt.2.2.2.1 hm1_pos
      linarith
    have hcontra : ((m + 1 : ℕ) : ℝ) * (667 / 750 : ℝ) < ((m + 1 : ℕ) : ℝ) * (373 / 420 : ℝ) :=
      lt_of_le_of_lt (hlb.trans hsubadd) hub2
    nlinarith only [hcontra, hm1_pos]

open Classical in
/-- **Claim 2.5 (`dy22_claim2_5_good_part_y`, Symmetric `Y`-Side):**
For `m >= 3000`, `GoodWeight (2m + 1) ell_y`, and any fixed `zx` with `|zx| = m`, strictly fewer
than `1 / 7` of the `m + 1` pivots `i notin zx` produce a bad partition `not GoodPartY`. -/
theorem dy22_claim2_5_good_part_y {m ℓy : ℕ} (hm : 3000 ≤ m) (hg : GoodWeight (2 * m + 1) ℓy)
    (B : Finset (Finset (Fin (2 * m + 1)))) (zx : Finset (Fin (2 * m + 1))) (hzx : zx.card = m) :
    (((Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ zx} =>
        ¬ GoodPartY m B ℓy (BalancedPart.mkOfZy zx hzx i.1 i.2).swap).card : ℝ) / ((m + 1 : ℕ) : ℝ)) <
      1 / 7 := by
  have hx := dy22_claim2_5_good_part_x hm hg B zx hzx
  have hfeq : (Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ zx} =>
        ¬ GoodPartY m B ℓy (BalancedPart.mkOfZy zx hzx i.1 i.2).swap) =
      (Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ zx} =>
        ¬ GoodPartX m B ℓy (BalancedPart.mkOfZy zx hzx i.1 i.2)) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, GoodPartY, BalancedPart.swap_swap]
  rw [hfeq]
  exact hx

/-! ## Section 4: Claim 2.6, `[DY22-E1]` Clamp Repair, and Section 2.2 Slice Bound -/

open Classical in
/-- **Claim 2.6 (`dy22_claim2_6_good_expectation`):**
For `m >= 3000` and good weights `ell_x, ell_y`, restricting to simultaneously good partitions
(`GoodPartX` and `GoodPartY`) preserves at least `1 / 10` of the total `probX0 * probY0` mass. -/
theorem dy22_claim2_6_good_expectation {m ℓx ℓy : ℕ} (hm : 3000 ≤ m)
    (hgx : GoodWeight (2 * m + 1) ℓx) (hgy : GoodWeight (2 * m + 1) ℓy)
    (A B : Finset (Finset (Fin (2 * m + 1)))) :
    (1 / 10 : ℝ) * (∑ t : BalancedPart m, (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ)) ≤
      ∑ t : BalancedPart m,
        (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) *
          (if GoodPartX m A ℓx t then (1 : ℝ) else 0) *
          (if GoodPartY m B ℓy t then (1 : ℝ) else 0) := by
  have hhalf : ∀ (ℓ₁ ℓ₂ : ℕ), GoodWeight (2 * m + 1) ℓ₁ →
      ∀ (C D : Finset (Finset (Fin (2 * m + 1)))),
        (∑ t : BalancedPart m,
          (probX0 C ℓ₁ t : ℝ) * (probY0 D ℓ₂ t : ℝ) *
            (if GoodPartX m C ℓ₁ t then (0 : ℝ) else 1)) ≤
        (9 / 20 : ℝ) * (∑ t : BalancedPart m, (probX0 C ℓ₁ t : ℝ) * (probY0 D ℓ₂ t : ℝ)) := by
    intro ℓ₁ ℓ₂ hg₁ C D
    rcases goodWeight_odd_bounds hg₁ with ⟨_, hℓ₁m, _, _⟩
    rw [BalancedPart.sum_balancedPart_zy, BalancedPart.sum_balancedPart_zy, Finset.mul_sum]
    refine Finset.sum_le_sum fun zy _ => ?_
    let cy : ℝ := (((zy.1.powersetCard ℓ₂).filter (· ∈ D)).card : ℝ) / (Nat.choose m ℓ₂ : ℝ)
    let cx : ℝ := (probXOfZy C ℓ₁ zy.1 : ℝ)
    have hcy_nn : 0 ≤ cy := by dsimp [cy]; positivity
    have hcx_nn : 0 ≤ cx := by dsimp [cx]; unfold probXOfZy; positivity
    have hpy0 : ∀ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
        (probY0 D ℓ₂ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ) = cy := fun i => by
      unfold probY0 probX0 BalancedPart.swap BalancedPart.mkOfZy; dsimp only [cy]; push_cast; rfl
    have hpx0_le : ∀ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
        (probX0 C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ) ≤ (25 / 8 : ℝ) * cx := fun i => by
      have hq : probX0 C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) ≤
          (25 / 8 : ℚ) * probXOfZy C ℓ₁ zy.1 :=
        (dy22_claim2_3_ratio hg₁ C (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2)).1
      have hR : ((probX0 C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℚ) : ℝ) ≤
          (((25 / 8 : ℚ) * probXOfZy C ℓ₁ zy.1 : ℚ) : ℝ) := Rat.cast_mono hq
      push_cast at hR
      exact hR
    have havg : (∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
        (probX0 C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * cx := by
      have hq := avg_probX0_given_zy hℓ₁m C zy.1 zy.2
      have hR : (∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
          (probX0 C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ)) / ((m + 1 : ℕ) : ℝ) = cx := by
        simpa [cx] using congrArg ((↑) : ℚ → ℝ) hq
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_eq_iff (ne_of_gt hm1_pos)] at hR
      linarith
    have hc25 := dy22_claim2_5_good_part_x hm hg₁ C zy.1 zy.2
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hbad_sum : (∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
        if GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then (0 : ℝ) else 1) ≤
        ((m + 1 : ℕ) : ℝ) / 7 := by
      have hcard_eq : (∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
          if GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then (0 : ℝ) else 1) =
          ((Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ zy.1} =>
            ¬ GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2)).card : ℝ) := by
        have hite : ∀ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
            (if GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then (0 : ℝ) else 1) =
            if ¬ GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then 1 else 0 := fun i => by
          by_cases h : GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) <;> simp [h]
        rw [Finset.sum_congr rfl fun i _ => hite i, Finset.sum_ite, Finset.sum_const,
          Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
      rw [hcard_eq]
      have := (div_lt_iff₀ hm1_pos).mp hc25
      linarith
    calc (∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
            (probX0 C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ) *
            (probY0 D ℓ₂ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ) *
            (if GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then (0 : ℝ) else 1))
        = ∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
            (probX0 C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ) * cy *
            (if GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then (0 : ℝ) else 1) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hpy0 i]
      _ ≤ ∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
            ((25 / 8 : ℝ) * cx) * cy *
            (if GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then (0 : ℝ) else 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hind_nn : (0 : ℝ) ≤ if GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then 0 else 1 := by
            split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpx0_le i) hcy_nn) hind_nn
      _ = ((25 / 8 : ℝ) * cx * cy) *
            ∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
              if GoodPartX m C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) then (0 : ℝ) else 1 := by
          rw [← Finset.mul_sum]
      _ ≤ ((25 / 8 : ℝ) * cx * cy) * (((m + 1 : ℕ) : ℝ) / 7) :=
          mul_le_mul_of_nonneg_left hbad_sum (by positivity)
      _ = (25 / 56 : ℝ) * (((m + 1 : ℕ) : ℝ) * cx * cy) := by ring
      _ ≤ (9 / 20 : ℝ) * (((m + 1 : ℕ) : ℝ) * cx * cy) := by
          have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * cx * cy := by positivity
          nlinarith only [hnn]
      _ = (9 / 20 : ℝ) * (∑ i : {i : Fin (2 * m + 1) // i ∉ zy.1},
            (probX0 C ℓ₁ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ) *
            (probY0 D ℓ₂ (BalancedPart.mkOfZy zy.1 zy.2 i.1 i.2) : ℝ)) := by
          rw [← havg, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun i _ => by rw [hpy0 i]
  have hbadX := hhalf ℓx ℓy hgx A B
  have hbadY : (∑ t : BalancedPart m,
      (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) *
        (if GoodPartY m B ℓy t then (0 : ℝ) else 1)) ≤
      (9 / 20 : ℝ) * (∑ t : BalancedPart m, (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ)) := by
    have hsw := hhalf ℓy ℓx hgy B A
    have hlhs : (∑ t : BalancedPart m,
        (probX0 B ℓy t : ℝ) * (probY0 A ℓx t : ℝ) * (if GoodPartX m B ℓy t then (0 : ℝ) else 1)) =
        ∑ t : BalancedPart m,
          (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) * (if GoodPartY m B ℓy t then (0 : ℝ) else 1) := by
      refine Fintype.sum_equiv (BalancedPart.swapEquiv m) _ _ fun t => ?_
      dsimp only [BalancedPart.swapEquiv, Equiv.coe_fn_mk]
      have hy : GoodPartY m B ℓy t.swap ↔ GoodPartX m B ℓy t := by simp [GoodPartY]
      have hpy : probY0 A ℓx t = probX0 A ℓx t.swap := rfl
      have hpyB : probY0 B ℓy t.swap = probX0 B ℓy t := by simp [probY0]
      rw [hpy, hpyB]
      by_cases h : GoodPartX m B ℓy t
      · simp [h, hy.mpr h]
      · simp [h, mt hy.mp h]; ring
    have hrhs : (∑ t : BalancedPart m, (probX0 B ℓy t : ℝ) * (probY0 A ℓx t : ℝ)) =
        ∑ t : BalancedPart m, (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) := by
      refine Fintype.sum_equiv (BalancedPart.swapEquiv m) _ _ fun t => ?_
      simp only [BalancedPart.swapEquiv, Equiv.coe_fn_mk, probY0, BalancedPart.swap_swap]
      ring
    rwa [hlhs, hrhs] at hsw
  have hpt_comb : ∀ t : BalancedPart m,
      (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) -
        (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) *
          (if GoodPartX m A ℓx t then (1 : ℝ) else 0) *
          (if GoodPartY m B ℓy t then (1 : ℝ) else 0) ≤
      (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) * (if GoodPartX m A ℓx t then (0 : ℝ) else 1) +
      (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) * (if GoodPartY m B ℓy t then (0 : ℝ) else 1) := by
    intro t
    have hnn : 0 ≤ (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) :=
      mul_nonneg (by exact_mod_cast (probs_nonneg A ℓx t).2.1)
        (by exact_mod_cast (probs_nonneg B ℓy t).2.2.2.2.1)
    by_cases hx : GoodPartX m A ℓx t <;> by_cases hy : GoodPartY m B ℓy t
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]; linarith
  have hsum_comb := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt_comb t
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_comb
  linarith

/-- **`[DY22-E1]` Refutation (Section 2.2 Unclamped Product Gap):**
When `Pr[X_0 in A_k | T] = Pr[Y_0 in B_k | T] = 0` and `u > 0`, the literal unclamped
intermediate inequality `0 >= (a - u)(b - u)` in Section 2.2 is false because `(-u)(-u) = u^2 > 0`. -/
theorem dy22_e1_unclamped_product_refutation {u : ℝ} (hu : 0 < u) :
    ¬ ((0 : ℝ) ≥ (0 - u) * (0 - u)) ∧ (0 - u) * (0 - u) = u ^ 2 := by
  exact ⟨by nlinarith, by ring⟩

/-- **Repaired Clamped Product Lower Bound (`[DY22-E1]`):**
For all nonnegative `a, b, u >= 0`, `max (a - u) 0 * max (b - u) 0 >= a * b - u * (a + b)`,
eliminating the `+ u^2` term that would otherwise diverge upon summing over `|K_att|`. -/
theorem max_sub_zero_mul_ge {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    a * b - u * (a + b) ≤ max (a - u) 0 * max (b - u) 0 := by
  by_cases h1 : u ≤ a
  · by_cases h2 : u ≤ b
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      nlinarith only [sq_nonneg u]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), mul_zero]
      nlinarith only [ha, hb, hu, h1, h2]
  · rw [max_eq_right (by linarith), zero_mul]
    nlinarith only [ha, hb, hu, h1]

/-- **Section 2.2 Slice Density Bound (`dy22_sec2_2_slice_density_bound`):**
For `m >= 3000` (`n = 4m + 2 >= 12002`), good weights `ell_x, ell_y`, and any
`DisjointRectFamily (2m + 1) iota`, the slice density of `union_{k in K} (A_k x B_k)` in
`D_{ell_x, ell_y}` is at most `1400 * 2^{-n / 600}`. -/
theorem dy22_sec2_2_slice_density_bound {m ℓx ℓy : ℕ} {ι : Type*} [DecidableEq ι]
    (hm : 3000 ≤ m) (hgx : GoodWeight (2 * m + 1) ℓx) (hgy : GoodWeight (2 * m + 1) ℓy)
    (F : DisjointRectFamily (2 * m + 1) ι) :
    (∑ k ∈ F.K,
      (((slicePairs (2 * m + 1) ℓx ℓy).filter fun p => p.1 ∈ F.A k ∧ p.2 ∈ F.B k).card : ℝ)) /
      ((slicePairs (2 * m + 1) ℓx ℓy).card : ℝ) ≤
      1400 * slackEps m := by
  classical
  rcases goodWeight_odd_bounds hgx with ⟨_, hℓxm, _, _⟩
  rcases goodWeight_odd_bounds hgy with ⟨_, hℓym, _, _⟩
  have hP_pos : (0 : ℝ) < (Fintype.card (BalancedPart m) : ℝ) := by
    exact_mod_cast BalancedPart.card_balancedPart_pos m
  have hu_nn : 0 ≤ slackEps m := (slackEps_pos m).le
  have hpt : ∀ k ∈ F.K, ∀ t : BalancedPart m,
      (1 / 4900 : ℝ) * (probX0 (F.A k) ℓx t : ℝ) * (probY0 (F.B k) ℓy t : ℝ) *
          (if GoodPartX m (F.A k) ℓx t then (1 : ℝ) else 0) *
          (if GoodPartY m (F.B k) ℓy t then (1 : ℝ) else 0) ≤
        (slackEps m / 70) * ((probX0 (F.A k) ℓx t : ℝ) + (probY0 (F.B k) ℓy t : ℝ)) := by
    intro k hk t
    have hpx0_nn : (0 : ℝ) ≤ (probX0 (F.A k) ℓx t : ℝ) := by exact_mod_cast (probs_nonneg (F.A k) ℓx t).2.1
    have hpy0_nn : (0 : ℝ) ≤ (probY0 (F.B k) ℓy t : ℝ) := by exact_mod_cast (probs_nonneg (F.B k) ℓy t).2.2.2.2.1
    have hpx1_nn : (0 : ℝ) ≤ (probX1 (F.A k) ℓx t : ℝ) := by exact_mod_cast (probs_nonneg (F.A k) ℓx t).2.2.1
    have hpy1_nn : (0 : ℝ) ≤ (probY1 (F.B k) ℓy t : ℝ) := by exact_mod_cast (probs_nonneg (F.B k) ℓy t).2.2.2.2.2
    by_cases hgx_t : GoodPartX m (F.A k) ℓx t
    · by_cases hgy_t : GoodPartY m (F.B k) ℓy t
      · simp only [hgx_t, hgy_t, ↓reduceIte, mul_one]
        have hzero : (probX1 (F.A k) ℓx t : ℝ) * (probY1 (F.B k) ℓy t : ℝ) = 0 := by
          exact_mod_cast probX1_mul_probY1_eq_zero F hk t
        have hm1 : max ((1 / 70 : ℝ) * (probX0 (F.A k) ℓx t : ℝ) - slackEps m) 0 ≤
            (probX1 (F.A k) ℓx t : ℝ) := max_le hgx_t hpx1_nn
        have hm2 : max ((1 / 70 : ℝ) * (probY0 (F.B k) ℓy t : ℝ) - slackEps m) 0 ≤
            (probY1 (F.B k) ℓy t : ℝ) := max_le hgy_t hpy1_nn
        have hprod_le : max ((1 / 70 : ℝ) * (probX0 (F.A k) ℓx t : ℝ) - slackEps m) 0 *
            max ((1 / 70 : ℝ) * (probY0 (F.B k) ℓy t : ℝ) - slackEps m) 0 ≤ 0 :=
          (mul_le_mul hm1 hm2 (le_max_right _ _) hpx1_nn).trans_eq hzero
        have hclamp := max_sub_zero_mul_ge (a := (1 / 70 : ℝ) * (probX0 (F.A k) ℓx t : ℝ))
          (b := (1 / 70 : ℝ) * (probY0 (F.B k) ℓy t : ℝ)) (u := slackEps m)
          (by positivity) (by positivity) hu_nn
        linarith
      · simp only [hgx_t, hgy_t, ↓reduceIte, mul_zero]; positivity
    · simp only [hgx_t, ↓reduceIte, mul_zero, zero_mul]; positivity
  have hsum_k : ∀ k ∈ F.K,
      (1 / 49000 : ℝ) * (∑ t : BalancedPart m, (probX0 (F.A k) ℓx t : ℝ) * (probY0 (F.B k) ℓy t : ℝ)) ≤
        (slackEps m / 70) *
          ((∑ t : BalancedPart m, (probX0 (F.A k) ℓx t : ℝ)) +
           (∑ t : BalancedPart m, (probY0 (F.B k) ℓy t : ℝ))) := by
    intro k hk
    have hc26 := dy22_claim2_6_good_expectation hm hgx hgy (F.A k) (F.B k)
    have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt k hk t
    have hlhs : (∑ t : BalancedPart m,
        (1 / 4900 : ℝ) * (probX0 (F.A k) ℓx t : ℝ) * (probY0 (F.B k) ℓy t : ℝ) *
          (if GoodPartX m (F.A k) ℓx t then (1 : ℝ) else 0) *
          (if GoodPartY m (F.B k) ℓy t then (1 : ℝ) else 0)) =
        (1 / 4900 : ℝ) * ∑ t : BalancedPart m,
          (probX0 (F.A k) ℓx t : ℝ) * (probY0 (F.B k) ℓy t : ℝ) *
            (if GoodPartX m (F.A k) ℓx t then (1 : ℝ) else 0) *
            (if GoodPartY m (F.B k) ℓy t then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    have hrhs : (∑ t : BalancedPart m,
        (slackEps m / 70) * ((probX0 (F.A k) ℓx t : ℝ) + (probY0 (F.B k) ℓy t : ℝ))) =
        (slackEps m / 70) * ((∑ t : BalancedPart m, (probX0 (F.A k) ℓx t : ℝ)) +
          (∑ t : BalancedPart m, (probY0 (F.B k) ℓy t : ℝ))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hlhs, hrhs] at hsum_t
    linarith
  have hsum_all := Finset.sum_le_sum fun k hk => hsum_k k hk
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_all
  have hdiv_all := div_le_div_of_nonneg_right hsum_all hP_pos.le
  rw [mul_div_assoc, mul_div_assoc, add_div] at hdiv_all
  have hmarg : (∑ k ∈ F.K, ∑ t : BalancedPart m, (probX0 (F.A k) ℓx t : ℝ) * (probY0 (F.B k) ℓy t : ℝ)) /
      (Fintype.card (BalancedPart m) : ℝ) =
      (∑ k ∈ F.K,
        (((slicePairs (2 * m + 1) ℓx ℓy).filter fun p => p.1 ∈ F.A k ∧ p.2 ∈ F.B k).card : ℝ)) /
        ((slicePairs (2 * m + 1) ℓx ℓy).card : ℝ) := by
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hq := avg_probX0_mul_probY0_eq_sliceDensity hℓxm hℓym (F.A k) (F.B k)
    simpa using congrArg ((↑) : ℚ → ℝ) hq
  have hc27 := dy22_claim2_7_pointwise_and_avg hℓxm hℓym F
  have hx27 : (∑ k ∈ F.K, ∑ t : BalancedPart m, (probX0 (F.A k) ℓx t : ℝ)) /
      (Fintype.card (BalancedPart m) : ℝ) ≤ 1 := by
    rw [Finset.sum_div]
    exact_mod_cast hc27.2.2.1
  have hy27 : (∑ k ∈ F.K, ∑ t : BalancedPart m, (probY0 (F.B k) ℓy t : ℝ)) /
      (Fintype.card (BalancedPart m) : ℝ) ≤ 1 := by
    rw [Finset.sum_div]
    exact_mod_cast hc27.2.2.2
  rw [hmarg] at hdiv_all
  have hrhs_le : (slackEps m / 70) *
      ((∑ k ∈ F.K, ∑ t : BalancedPart m, (probX0 (F.A k) ℓx t : ℝ)) / (Fintype.card (BalancedPart m) : ℝ) +
       (∑ k ∈ F.K, ∑ t : BalancedPart m, (probY0 (F.B k) ℓy t : ℝ)) / (Fintype.card (BalancedPart m) : ℝ)) ≤
      (2 / 70 : ℝ) * slackEps m := by
    have hsum2 : (∑ k ∈ F.K, ∑ t : BalancedPart m, (probX0 (F.A k) ℓx t : ℝ)) /
        (Fintype.card (BalancedPart m) : ℝ) +
        (∑ k ∈ F.K, ∑ t : BalancedPart m, (probY0 (F.B k) ℓy t : ℝ)) /
        (Fintype.card (BalancedPart m) : ℝ) ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℝ) ≤ slackEps m / 70)
    linarith
  linarith

/-! ## Section 5: Main Lemma and Main Theorem (`ec(D_{2h}) >= 2^{Omega(n)}`) for All Even `n` -/

/-- Odd-half (`h = 2m + 1`, `m >= 3000`, `n >= 12002`) hyperplane intersection bound:
`H.cubePoints.card * 2^(h / 15000) <= 1404 * 3^h`. -/
theorem dy22_hyperplane_disjointness_odd_large {R : Type*} [CommRing R] [DecidableEq R]
    {m : ℕ} (hm : 3000 ≤ m) (H : AffineHyperplane R (2 * (2 * m + 1)))
    (hH : H.ContainedIn (disjointSet (2 * m + 1))) :
    H.cubePoints.card * 2 ^ ((2 * m + 1) / 15000) ≤ 1404 * 3 ^ (2 * m + 1) := by
  let h : ℕ := 2 * m + 1
  let Hgood := H.cubePoints.filter fun z =>
    GoodWeight h (hammingWeight (splitPair z).1) ∧ GoodWeight h (hammingWeight (splitPair z).2)
  let Hbad := H.cubePoints.filter fun z =>
    ¬ (GoodWeight h (hammingWeight (splitPair z).1) ∧ GoodWeight h (hammingWeight (splitPair z).2))
  have hsplit_card : H.cubePoints.card = Hgood.card + Hbad.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hbad_le_badWt : Hbad.card ≤ (badWeightPairs h).card := by
    refine Finset.card_le_card_of_injOn splitPair ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzH, hzBad⟩
      have hzD := hH z ((AffineHyperplane.mem_cubePoints H).mp hzH)
      exact Finset.mem_filter.mpr ⟨mem_disjointPairs.mpr (mem_disjointSet.mp hzD), hzBad⟩
    · intro z₁ _ z₂ _ hEq; exact (splitJoinEquiv h).injective hEq
  have hbad_bound : (Hbad.card : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ (h / 15000) * (3 ^ h : ℝ) := by
    have h1 : (Hbad.card : ℝ) ≤ ((badWeightPairs h).card : ℝ) := by exact_mod_cast hbad_le_badWt
    have h2 : ((badWeightPairs h).card : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ (h / 15000) * (3 ^ h : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (dy22_claim2_1_weight_concentration h)
    exact h1.trans h2
  let Gwt : Finset ℕ := (Finset.range (h + 1)).filter (GoodWeight h)
  let F := H.toDisjointRectFamily hH
  have hslice_bound : ∀ ℓx ∈ Gwt, ∀ ℓy ∈ Gwt,
      ((H.cubePoints.filter fun z =>
        hammingWeight (splitPair z).1 = ℓx ∧ hammingWeight (splitPair z).2 = ℓy).card : ℝ) ≤
      1400 * slackEps m * ((slicePairs h ℓx ℓy).card : ℝ) := by
    intro ℓx hℓx ℓy hℓy
    have hgx : GoodWeight h ℓx := (Finset.mem_filter.mp hℓx).2
    have hgy : GoodWeight h ℓy := (Finset.mem_filter.mp hℓy).2
    let Hslice := H.cubePoints.filter fun z =>
      hammingWeight (splitPair z).1 = ℓx ∧ hammingWeight (splitPair z).2 = ℓy
    let Uslice := F.K.biUnion fun k =>
      (slicePairs h ℓx ℓy).filter fun p => p.1 ∈ F.A k ∧ p.2 ∈ F.B k
    have hbij : Hslice.card = Uslice.card := by
      refine Finset.card_bij
        (fun z _ => (suppSet (splitPair z).1, suppSet (splitPair z).2)) ?_ ?_ ?_
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzH, hwx, hwy⟩
        have hzD := hH z ((AffineHyperplane.mem_cubePoints H).mp hzH)
        have hdisj : Disjoint (suppSet (splitPair z).1) (suppSet (splitPair z).2) :=
          (disjointPair_iff_disjoint_suppSet _ _).mp (mem_disjointSet.mp hzD)
        have hz_eq : joinPair (ofSuppSet (suppSet (splitPair z).1))
            (ofSuppSet (suppSet (splitPair z).2)) = z := by
          have h1 : ofSuppSet (suppSet (splitPair z).1) = (splitPair z).1 := (suppEquiv h).left_inv _
          have h2 : ofSuppSet (suppSet (splitPair z).2) = (splitPair z).2 := (suppEquiv h).left_inv _
          rw [h1, h2]
          exact (splitJoinEquiv h).left_inv z
        have hcont : H.containsBool (joinPair (ofSuppSet (suppSet (splitPair z).1))
            (ofSuppSet (suppSet (splitPair z).2))) := by
          rw [hz_eq]; exact (AffineHyperplane.mem_cubePoints H).mp hzH
        rcases (H.eq1_hyperplane_slice_iff _ _).mp hcont with ⟨k, hk, hxA, hyB⟩
        refine Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨?_, hxA, hyB⟩⟩
        rw [mem_slicePairs]
        exact ⟨by simpa using hwx, by simpa using hwy, hdisj⟩
      · intro z₁ _ z₂ _ hEq
        have h1 : (splitPair z₁).1 = (splitPair z₂).1 := (suppEquiv h).injective (congrArg Prod.fst hEq)
        have h2 : (splitPair z₁).2 = (splitPair z₂).2 := (suppEquiv h).injective (congrArg Prod.snd hEq)
        exact (splitJoinEquiv h).injective (Prod.ext h1 h2)
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpF⟩
        rcases Finset.mem_filter.mp hpF with ⟨hpS, hxA, hyB⟩
        rcases mem_slicePairs.mp hpS with ⟨hcx, hcy, _⟩
        let z := joinPair (ofSuppSet p.1) (ofSuppSet p.2)
        have hsp : splitPair z = (ofSuppSet p.1, ofSuppSet p.2) :=
          (splitJoinEquiv h).apply_symm_apply (ofSuppSet p.1, ofSuppSet p.2)
        refine ⟨z, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨(AffineHyperplane.mem_cubePoints H).mpr ?_, ?_, ?_⟩
          · exact (H.eq1_hyperplane_slice_iff p.1 p.2).mpr ⟨k, hk, hxA, hyB⟩
          · rw [hsp]; simpa using hcx
          · rw [hsp]; simpa using hcy
        · rw [hsp]
          exact Prod.ext ((suppEquiv h).right_inv p.1) ((suppEquiv h).right_inv p.2)
    have hdisj_U : Set.Pairwise (F.K : Set R) fun k₁ k₂ =>
        Disjoint ((slicePairs h ℓx ℓy).filter fun p => p.1 ∈ F.A k₁ ∧ p.2 ∈ F.B k₁)
          ((slicePairs h ℓx ℓy).filter fun p => p.1 ∈ F.A k₂ ∧ p.2 ∈ F.B k₂) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact Finset.disjoint_left.mp (F.disjA hk₁ hk₂ hne)
        (Finset.mem_filter.mp hp₁).2.1 (Finset.mem_filter.mp hp₂).2.1
    have hUcard : Uslice.card = ∑ k ∈ F.K,
        ((slicePairs h ℓx ℓy).filter fun p => p.1 ∈ F.A k ∧ p.2 ∈ F.B k).card :=
      Finset.card_biUnion hdisj_U
    have hsec22 := dy22_sec2_2_slice_density_bound hm hgx hgy F
    by_cases hS0 : (slicePairs h ℓx ℓy).card = 0
    · have hSemp : slicePairs h ℓx ℓy = ∅ := Finset.card_eq_zero.mp hS0
      have hU0 : Uslice.card = 0 := by rw [hUcard]; simp [hSemp]
      change (Hslice.card : ℝ) ≤ 1400 * slackEps m * ((slicePairs h ℓx ℓy).card : ℝ)
      rw [hbij, hU0, hS0]; simp
    · have hSpos : (0 : ℝ) < ((slicePairs h ℓx ℓy).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hS0
      have hmul := (div_le_iff₀ hSpos).mp hsec22
      change (Hslice.card : ℝ) ≤ 1400 * slackEps m * ((slicePairs h ℓx ℓy).card : ℝ)
      rw [hbij, hUcard, Nat.cast_sum]
      exact hmul
  have hgood_part : Hgood.card =
      ∑ p ∈ Gwt ×ˢ Gwt,
        (H.cubePoints.filter fun z =>
          hammingWeight (splitPair z).1 = p.1 ∧ hammingWeight (splitPair z).2 = p.2).card := by
    have hbiu : Hgood = (Gwt ×ˢ Gwt).biUnion fun p =>
        H.cubePoints.filter fun z =>
          hammingWeight (splitPair z).1 = p.1 ∧ hammingWeight (splitPair z).2 = p.2 := by
      ext z
      simp only [Hgood, Gwt, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨hzH, hgx, hgy⟩
        exact ⟨(hammingWeight (splitPair z).1, hammingWeight (splitPair z).2),
          ⟨⟨Nat.lt_succ_of_le (hammingWeight_le _), hgx⟩,
           ⟨Nat.lt_succ_of_le (hammingWeight_le _), hgy⟩⟩, hzH, rfl, rfl⟩
      · rintro ⟨⟨ℓx, ℓy⟩, ⟨⟨_, hgx⟩, ⟨_, hgy⟩⟩, hzH, hwx, hwy⟩
        rw [hwx, hwy]; exact ⟨hzH, hgx, hgy⟩
    have hdisj : Set.Pairwise ((Gwt ×ˢ Gwt : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) fun p₁ p₂ =>
        Disjoint
          (H.cubePoints.filter fun z =>
            hammingWeight (splitPair z).1 = p₁.1 ∧ hammingWeight (splitPair z).2 = p₁.2)
          (H.cubePoints.filter fun z =>
            hammingWeight (splitPair z).1 = p₂.1 ∧ hammingWeight (splitPair z).2 = p₂.2) := by
      intro p₁ _ p₂ _ hne
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases (Finset.mem_filter.mp hz₁).2 with ⟨h1a, h1b⟩
      rcases (Finset.mem_filter.mp hz₂).2 with ⟨h2a, h2b⟩
      exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
    rw [hbiu, Finset.card_biUnion hdisj]
  have hsum_slices : (∑ p ∈ Gwt ×ˢ Gwt, (slicePairs h p.1 p.2).card) ≤ 3 ^ h := by
    have hdisj : Set.Pairwise ((Gwt ×ˢ Gwt : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) fun p₁ p₂ =>
        Disjoint (slicePairs h p₁.1 p₁.2) (slicePairs h p₂.1 p₂.2) := by
      intro p₁ _ p₂ _ hne
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      rcases mem_slicePairs.mp hq₁ with ⟨h1a, h1b, _⟩
      rcases mem_slicePairs.mp hq₂ with ⟨h2a, h2b, _⟩
      exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
    rw [← Finset.card_biUnion hdisj, ← card_disjointPairs h]
    refine Finset.card_le_card_of_injOn (fun q => (ofSuppSet q.1, ofSuppSet q.2)) ?_ ?_
    · intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨p, _, hqp⟩
      dsimp only
      rw [Finset.mem_coe, mem_disjointPairs, disjointPair_ofSuppSet_iff]
      exact (mem_slicePairs.mp hqp).2.2
    · intro q₁ _ q₂ _ hEq
      have h1 := (suppEquiv h).symm.injective (congrArg Prod.fst hEq)
      have h2 := (suppEquiv h).symm.injective (congrArg Prod.snd hEq)
      exact Prod.ext h1 h2
  have hgood_bound : (Hgood.card : ℝ) ≤ 1400 * (1 / 2 : ℝ) ^ (h / 15000) * (3 ^ h : ℝ) := by
    have h1 : (Hgood.card : ℝ) ≤ 1400 * slackEps m * (3 ^ h : ℝ) := by
      rw [hgood_part, Nat.cast_sum]
      calc (∑ p ∈ Gwt ×ˢ Gwt,
              ((H.cubePoints.filter fun z =>
                hammingWeight (splitPair z).1 = p.1 ∧ hammingWeight (splitPair z).2 = p.2).card : ℝ))
          ≤ ∑ p ∈ Gwt ×ˢ Gwt, 1400 * slackEps m * ((slicePairs h p.1 p.2).card : ℝ) :=
            Finset.sum_le_sum fun p hp =>
              hslice_bound p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
        _ = 1400 * slackEps m * (∑ p ∈ Gwt ×ˢ Gwt, ((slicePairs h p.1 p.2).card : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ 1400 * slackEps m * (3 ^ h : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity [slackEps_pos m])
            rw [← Nat.cast_sum]; exact_mod_cast hsum_slices
    have hslack_le : slackEps m ≤ (1 / 2 : ℝ) ^ (h / 15000) := by
      unfold slackEps
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [h]; omega)
    have h2 : 1400 * slackEps m * (3 ^ h : ℝ) ≤ 1400 * (1 / 2 : ℝ) ^ (h / 15000) * (3 ^ h : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hslack_le (by norm_num)) (by positivity)
    exact h1.trans h2
  have htotR : (H.cubePoints.card : ℝ) ≤ 1404 * (1 / 2 : ℝ) ^ (h / 15000) * (3 ^ h : ℝ) := by
    have hsp : (H.cubePoints.card : ℝ) = (Hgood.card : ℝ) + (Hbad.card : ℝ) := by
      exact_mod_cast hsplit_card
    linarith
  have hmulR : (H.cubePoints.card : ℝ) * (2 : ℝ) ^ (h / 15000) ≤ 1404 * (3 ^ h : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right htotR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (h / 15000))
    have hcancel : (1404 * (1 / 2 : ℝ) ^ (h / 15000) * (3 ^ h : ℝ)) * (2 : ℝ) ^ (h / 15000) =
        1404 * (3 ^ h : ℝ) := by
      rw [mul_right_comm, mul_assoc 1404, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow,
        mul_one]
    linarith
  exact_mod_cast hmulR

/-- **Main Lemma (`dy22_hyperplane_disjointness_lemma`, Arbitrary Ring / Field, All Even `n = 2h`):**
For any commutative ring `R` (specializing to any field `F`, `Z`, `Q`, `R`), any `h : Nat`, and
any affine hyperplane `H` contained in `D_{2h}`,
`|H cap {0, 1}^{2h}| * 2^(h / 15000) <= 2808 * 3^h`
(equivalently `|H cap {0, 1}^{2h}| <= 2808 * 2^{-(n / 30000)} * |D_{2h}|`). -/
theorem dy22_hyperplane_disjointness_lemma {R : Type*} [CommRing R] [DecidableEq R] (h : ℕ)
    (H : AffineHyperplane R (2 * h)) (hH : H.ContainedIn (disjointSet h)) :
    H.cubePoints.card * 2 ^ (h / 15000) ≤ 2808 * 3 ^ h ∧
    (H.cubePoints.card : ℝ) ≤ 2808 * (1 / 2 : ℝ) ^ (h / 15000) * ((disjointSet h).card : ℝ) := by
  have hnat : H.cubePoints.card * 2 ^ (h / 15000) ≤ 2808 * 3 ^ h := by
    by_cases hlt : h < 6001
    · have hdiv0 : h / 15000 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0, pow_zero, mul_one]
      have hle : H.cubePoints.card ≤ 3 ^ h := by
        rw [← card_disjointSet h]
        exact Finset.card_le_card (H.cubePoints_subset_of_containedIn hH)
      exact hle.trans (Nat.le_mul_of_pos_left _ (by norm_num))
    · push Not at hlt
      by_cases hodd : h % 2 = 1
      · set m := h / 2
        have hEq : h = 2 * m + 1 := by omega
        have hm : 3000 ≤ m := by omega
        revert H hH
        rw [hEq]
        intro H hH
        exact (dy22_hyperplane_disjointness_odd_large hm H hH).trans
          (Nat.mul_le_mul_right _ (by norm_num))
      · set h' := h - 1
        have hEq : h = h' + 1 := by omega
        set m := h' / 2
        have h'Eq : h' = 2 * m + 1 := by omega
        have hm : 3000 ≤ m := by omega
        have hred : H.cubePoints.card * 2 ^ (h' / 15000) ≤ 1404 * 3 ^ h := by
          revert H hH
          rw [hEq]
          intro H hH
          refine dy22_three_fiber_density_reduction (fun H' hH' => ?_) H hH
          revert H' hH'
          rw [h'Eq]
          intro H' hH'
          exact dy22_hyperplane_disjointness_odd_large hm H' hH'
        have hpow_step : 2 ^ (h / 15000) ≤ 2 * 2 ^ (h' / 15000) := by
          have hexp : h / 15000 ≤ h' / 15000 + 1 := by omega
          calc 2 ^ (h / 15000) ≤ 2 ^ (h' / 15000 + 1) := Nat.pow_le_pow_right (by norm_num) hexp
            _ = 2 * 2 ^ (h' / 15000) := by rw [pow_succ']
        calc H.cubePoints.card * 2 ^ (h / 15000)
            ≤ H.cubePoints.card * (2 * 2 ^ (h' / 15000)) := Nat.mul_le_mul_left _ hpow_step
          _ = 2 * (H.cubePoints.card * 2 ^ (h' / 15000)) := by ring
          _ ≤ 2 * (1404 * 3 ^ h) := Nat.mul_le_mul_left 2 hred
          _ = 2808 * 3 ^ h := by ring
  refine ⟨hnat, ?_⟩
  rw [card_disjointSet]
  have hR : (H.cubePoints.card : ℝ) * (2 : ℝ) ^ (h / 15000) ≤ 2808 * (3 ^ h : ℝ) := by
    exact_mod_cast hnat
  have hmul := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (h / 15000))
  have hcancel : (H.cubePoints.card : ℝ) * (2 : ℝ) ^ (h / 15000) * (1 / 2 : ℝ) ^ (h / 15000) =
      (H.cubePoints.card : ℝ) := by
    rw [mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one]
  have h3R : ((3 ^ h : ℕ) : ℝ) = (3 : ℝ) ^ h := by push_cast; rfl
  rw [h3R]
  linarith

/-- **Main Theorem (`dy22_exact_cover_exponential_lower_bound`, `ec(D_{2h}) >= 2^{Omega(n)}`):**
Over any commutative ring `R` (in particular any field `F`, `R`, or `Z`) and for every `h : Nat`
(`n = 2h`), every exact hyperplane cover `C` of `D_{2h}` satisfies:
1. `1 <= C.length` (finite-`n` clamp `[DY22-P1-1]`),
2. `2^(h / 15000) <= 2808 * C.length`,
3. `(1 / 2808) * 2^(h / 15000) <= C.length`, and
4. `2^(h / 30000) <= C.length` for all `h >= 360000`. -/
theorem dy22_exact_cover_exponential_lower_bound {R : Type*} [CommRing R] [DecidableEq R]
    (h : ℕ) (C : List (AffineHyperplane R (2 * h)))
    (hC : IsExactHyperplaneCover C (disjointSet h)) :
    1 ≤ C.length ∧
    2 ^ (h / 15000) ≤ 2808 * C.length ∧
    (1 / 2808 : ℝ) * (2 : ℝ) ^ (h / 15000) ≤ (C.length : ℝ) ∧
    (360000 ≤ h → 2 ^ (h / 30000) ≤ C.length) := by
  have hge1 : 1 ≤ C.length := exactCover_disjointSet_ge_one hC
  have hcov := exactCover_card_mul_le hC (den := 2 ^ (h / 15000)) (num := 2808 * 3 ^ h)
    (fun H hH => (dy22_hyperplane_disjointness_lemma h H hH).1)
  rw [card_disjointSet] at hcov
  have hmul : 3 ^ h * 2 ^ (h / 15000) ≤ 3 ^ h * (2808 * C.length) := by
    linarith [hcov]
  have hnat : 2 ^ (h / 15000) ≤ 2808 * C.length :=
    Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hR : (1 / 2808 : ℝ) * (2 : ℝ) ^ (h / 15000) ≤ (C.length : ℝ) := by
    have hnatR : (2 : ℝ) ^ (h / 15000) ≤ 2808 * (C.length : ℝ) := by exact_mod_cast hnat
    linarith
  refine ⟨hge1, hnat, hR, fun hh => ?_⟩
  have hdiff : h / 30000 + 12 ≤ h / 15000 := by omega
  have hpow : 2 ^ (h / 30000) * 4096 ≤ 2 ^ (h / 15000) := by
    calc 2 ^ (h / 30000) * 4096 = 2 ^ (h / 30000 + 12) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ (h / 15000) := Nat.pow_le_pow_right (by norm_num) hdiff
  omega

/-- **Arbitrary-Field Specialization of the Main Lemma and Main Theorem (`[Field F]`):**
Explicitly instantiates `dy22_hyperplane_disjointness_lemma` and
`dy22_exact_cover_exponential_lower_bound` over any field `F` (Footnote 1 of DY22). -/
theorem dy22_arbitrary_field_main_theorem (F : Type*) [Field F] [DecidableEq F] (h : ℕ) :
    (∀ H : AffineHyperplane F (2 * h), H.ContainedIn (disjointSet h) →
      H.cubePoints.card * 2 ^ (h / 15000) ≤ 2808 * 3 ^ h) ∧
    (∀ C : List (AffineHyperplane F (2 * h)), IsExactHyperplaneCover C (disjointSet h) →
      1 ≤ C.length ∧ 2 ^ (h / 15000) ≤ 2808 * C.length) :=
  ⟨fun H hH => (dy22_hyperplane_disjointness_lemma h H hH).1,
   fun C hC => ⟨(dy22_exact_cover_exponential_lower_bound h C hC).1,
     (dy22_exact_cover_exponential_lower_bound h C hC).2.1⟩⟩

/-- **Exact Cover vs Monotone Depth-2 Circuit and Symmetric Function Separation (p. 2):**
Over `R` (and `Z`, `Q`), every symmetric Boolean set on `2h` variables admits an exact hyperplane
cover of size `<= 2h + 1`, whereas `disjointnessOrDNF h` (a monotone depth-2 DNF of size `h`) has
`false`-preimage `D_{2h}` requiring exponentially many hyperplanes (`2^(h / 15000) <= 2808 * |C|`). -/
theorem dy22_monotone_dnf_vs_symmetric_separation (R : Type*) [CommRing R] [CharZero R]
    [DecidableEq R] (h : ℕ) :
    (∀ S : Finset (Fin (2 * h) → Bool),
      (∀ x y, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) →
      ∃ C : List (AffineHyperplane R (2 * h)), C.length ≤ 2 * h + 1 ∧ IsExactHyperplaneCover C S) ∧
    (∀ C : List (AffineHyperplane R (2 * h)),
      IsExactHyperplaneCover C (Finset.univ.filter fun z => disjointnessOrDNF h z = false) →
      1 ≤ C.length ∧ 2 ^ (h / 15000) ≤ 2808 * C.length) := by
  refine ⟨fun S hsym => exactCover_symmetric_le_succ S hsym, fun C hC => ?_⟩
  have heq : (Finset.univ.filter fun z : Fin (2 * h) → Bool => disjointnessOrDNF h z = false) =
      disjointSet h := by
    ext z; simp [disjointnessOrDNF_eq_false_iff]
  rw [heq] at hC
  exact ⟨(dy22_exact_cover_exponential_lower_bound h C hC).1,
    (dy22_exact_cover_exponential_lower_bound h C hC).2.1⟩

end PNP.DY22DisjointnessCoveringTheorem
