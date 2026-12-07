/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.RandomKCNFExpansionConcentrationCore
import PNP.ChvatalSzemerediRandomResLB
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Super-Linear-Density Random `k`-CNF Boundary Expansion & Density–Width Trade-Off

Formalizes sub-linear-radius variable-boundary expansion and simultaneous unsatisfiability for
super-linear-density random `k`-CNFs `KCNF n k m` (`m = Δ · n` with growing density `Δ = Δ(n)`),
following Beame–Karp–Pitassi–Saks (2002) and Ben-Sasson–Wigderson (2001):

1. **Uniform Super-Linear Unsatisfiability Concentration (`Section 1`):**
   - Proves `random_kcnf_unsat_uniform_exp_decay`: for EVERY `k ≥ 1` and EVERY `m ≥ 2 ^ k * n`,
     the satisfiable fraction of `KCNF n k m` is at most `2 ^ (- (n / 4))` uniformly in `m` and
     `Δ` (unlike constant-density decay rates whose base depends exponentially on `Δ`).
   - Proves `random_kcnf_unsat_superlinear_rate`: whenever `q * (2 * n * 2 ^ k) ≤ m`, the
     satisfiable fraction decays as `2 ^ (- q * n)`.

2. **Maximal Sub-Linear Expansion Radius & Exact Real-Exponent Asymptotics (`Section 2`):**
   - Defines `natRootFloor e n` (exact integer `e`-th root `⌊n ^ (1 / e)⌋`) and
     `bkpsRadius n k Δ b d T` (the maximal `r ≤ n / k` satisfying
     `T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`).
   - Proves both discrete maximality (`bkpsRadius_maximality`) and exact real-exponent matching
     bounds `bkpsRadius_rpow_upper_bound` and `bkpsRadius_rpow_lower_bound`, establishing
     `bkpsRadius n k Δ b d T = Θ(n / (T * Δ ^ (d / b)))`.

3. **Simultaneous Unsatisfiability & Sub-Linear Boundary Expansion (`Section 3`):**
   - Defines `goodSuperlinearKCNFs n k m r b d` (simultaneously unsatisfiable and
     `(r, d * (k - 2) - 2 * b, d)`-fractional boundary expanders).
   - Proves `bkps_superlinear_simultaneous_concentration`: outside a bad fraction at most
     `(3 * d + 1) / T` (with `2 ≤ T ≤ 2 ^ (n / 4)`), every `F : KCNF n k m` lies in
     `goodSuperlinearKCNFs n k m r b d`, and deduces nonemptiness for `3 * d + 1 < T`.

4. **Explicit Density-vs-Width Trade-Off & Polynomial-Density Regimes (`Section 4`):**
   - Proves `bkps_superlinear_density_width_tradeoff` and `bkps_3cnf_density_width_tradeoff`:
     every `F ∈ goodSuperlinearKCNFs n k m r b d` forces `DAGRes` and `TreeRes` width at least
     `bkpsWidthFloor k r b d = ((d * (k - 2) - 2 * b) * (r / 2 + 1)) / d`
     (`Ω(n / (T * Δ ^ (d / b)))`, and for `k = 3`, `Ω(n / (T * Δ ^ (2 + δ)))`).
   - Instantiates the full polynomial-density width regime `Δ ^ q ≤ n ^ p` for ALL `k ≥ 3` and
     ALL rational exponents `2 * p < q * (k - 2)` (`m ≤ n ^ (k / 2 - ε)`), proving polynomial
     width `Ω(n ^ γ)` with polynomially decaying failure probability `O(n ^ (-γ'))`
     (`bkps_poly_density_width_lb`), and prepares the midpoint parameters for the `DAGRes`
     regime `4 * p < q * (k - 2)` (`m ≤ n ^ ((k + 2) / 4 - ε)`).

## References

- Paul Beame, Richard Karp, Toniann Pitassi, and Michael Saks (2002), *"The Efficiency of
  Resolution and Davis–Putnam Procedures"*, *SIAM Journal on Computing* **31(4)**:1048–1075
  (`doi:10.1137/S0097539700369156`; preliminary version *STOC* 1998).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short Proofs Are Narrow — Resolution Made Simple"*,
  *J. ACM* **48(2)**:149–169 (`doi:10.1145/375827.375835`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKPSDenseRandomKCNFExpansionCore

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB

/-! ## Section 1: Uniform Super-Linear Unsatisfiability Concentration -/

private theorem two_pow_five_lt_exp_four : (32 : ℝ) < Real.exp 4 := by
  have hsum : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have h4 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h4
    norm_num at h4
    linarith
  have hpow : (8 / 3 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hsum 4
  have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp4] at hpow
  norm_num at hpow
  linarith

private theorem four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  have h2 : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
  have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp2] at h2
  norm_num at h2
  exact h2

/-- **Uniform Super-Linear Unsatisfiability Decay (`random_kcnf_unsat_uniform_exp_decay`):**
for EVERY `k ≥ 1` and EVERY clause count `m ≥ n * 2 ^ k` (regardless of how fast `m / n` grows
with `n`), the satisfiable fraction of `KCNF n k m` is at most `2 ^ (- (n / 4))`. -/
theorem random_kcnf_unsat_uniform_exp_decay {n k m : Nat} (hk : 1 ≤ k) (hm : n * 2 ^ k ≤ m) :
    2 ^ (n / 4) * (satKCNFs n k m).card ≤ Fintype.card (KCNF n k m) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.zero_div, Nat.pow_zero, Nat.one_mul]
    exact Finset.card_le_univ _
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  set M : Nat := 2 ^ k
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsat := satKCNFs_card_le n k m
  have hN0 : Fintype.card (KCNF n k m) = ((2 * n) ^ k) ^ m := card_kCNF n k m
  have hfactor : ((2 * n) ^ k) ^ m = M ^ m * (n ^ k) ^ m := by
    rw [Nat.mul_pow, Nat.mul_pow]
  have hsat_split : 2 ^ n * ((M - 1) * n ^ k) ^ m = (2 ^ n * (M - 1) ^ m) * (n ^ k) ^ m := by
    rw [Nat.mul_pow]
    ring
  have hmain_nat : 2 ^ (n / 4) * (2 ^ n * (M - 1) ^ m) ≤ M ^ m := by
    have hR : ((2 ^ (n / 4) * (2 ^ n * (M - 1) ^ m) : Nat) : ℝ) ≤ ((M ^ m : Nat) : ℝ) := by
      have hbase_le : ((M - 1 : Nat) : ℝ) / (M : ℝ) ≤ Real.exp (- (1 / (M : ℝ))) := by
        have h1 : ((M - 1 : Nat) : ℝ) / (M : ℝ) = 1 - 1 / (M : ℝ) := by
          rw [Nat.cast_sub hM1, Nat.cast_one]
          field_simp [hMpos.ne']
        rw [h1]
        have he := Real.add_one_le_exp (- (1 / (M : ℝ)))
        linarith
      have hnn : (0 : ℝ) ≤ ((M - 1 : Nat) : ℝ) / (M : ℝ) := by positivity
      have hpow_le : (((M - 1 : Nat) : ℝ) / (M : ℝ)) ^ m ≤ Real.exp (- ((m : ℝ) / (M : ℝ))) := by
        calc (((M - 1 : Nat) : ℝ) / (M : ℝ)) ^ m
            ≤ (Real.exp (- (1 / (M : ℝ)))) ^ m := pow_le_pow_left₀ hnn hbase_le m
          _ = Real.exp ((m : ℝ) * (- (1 / (M : ℝ)))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (- ((m : ℝ) / (M : ℝ))) := by congr 1; ring
      have hn_le_div : (n : ℝ) ≤ (m : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]
        exact_mod_cast hm
      have hexp_n : Real.exp (- ((m : ℝ) / (M : ℝ))) ≤ Real.exp (- (n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hcomb_pow : (((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ)) ^ 4 ≤ (Real.exp (n : ℝ)) ^ 4 := by
        have h4div : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
        have hexp_4n : (Real.exp (n : ℝ)) ^ 4 = (Real.exp 4) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1
          ring
        have h2_5 : (((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ)) ^ 4 ≤ (32 : ℝ) ^ n := by
          have hnat : (2 ^ (n / 4) * 2 ^ n) ^ 4 ≤ 32 ^ n := by
            calc (2 ^ (n / 4) * 2 ^ n) ^ 4
                = 2 ^ (4 * (n / 4)) * 2 ^ (4 * n) := by
                  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
                  ring_nf
              _ ≤ 2 ^ n * 2 ^ (4 * n) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h4div)
              _ = 2 ^ (5 * n) := by rw [← Nat.pow_add]; congr 1; omega
              _ = (2 ^ 5) ^ n := Nat.pow_mul 2 5 n
              _ = 32 ^ n := by norm_num
          exact_mod_cast hnat
        calc (((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ)) ^ 4
            ≤ (32 : ℝ) ^ n := h2_5
          _ ≤ (Real.exp 4) ^ n := pow_le_pow_left₀ (by norm_num) two_pow_five_lt_exp_four.le n
          _ = (Real.exp (n : ℝ)) ^ 4 := hexp_4n.symm
      have h2_le_exp : ((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ) ≤ Real.exp (n : ℝ) := by
        by_contra hgt
        have hlt : Real.exp (n : ℝ) < ((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ) := lt_of_not_ge hgt
        have hlt4 : (Real.exp (n : ℝ)) ^ 4 < (((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ)) ^ 4 :=
          pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide)
        linarith
      have hdiv_le : ((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ) * (((M - 1 : Nat) : ℝ) / (M : ℝ)) ^ m ≤ 1 := by
        calc ((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ) * (((M - 1 : Nat) : ℝ) / (M : ℝ)) ^ m
            ≤ Real.exp (n : ℝ) * Real.exp (- (n : ℝ)) :=
              mul_le_mul h2_le_exp (le_trans hpow_le hexp_n) (by positivity) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos hMpos m
      rw [div_pow] at hdiv_le
      have hmul := (mul_le_mul_iff_left₀ hMpow_pos).mpr hdiv_le
      have hsimp : ((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ) * (((M - 1 : Nat) : ℝ) ^ m / (M : ℝ) ^ m) *
          (M : ℝ) ^ m = ((2 ^ (n / 4) * 2 ^ n : Nat) : ℝ) * ((M - 1 : Nat) : ℝ) ^ m := by
        field_simp [hMpow_pos.ne']
      rw [hsimp, one_mul] at hmul
      push_cast
      push_cast at hmul
      linarith
    exact_mod_cast hR
  calc 2 ^ (n / 4) * (satKCNFs n k m).card
      ≤ 2 ^ (n / 4) * (2 ^ n * ((M - 1) * n ^ k) ^ m) := Nat.mul_le_mul_left _ hsat
    _ = (2 ^ (n / 4) * (2 ^ n * (M - 1) ^ m)) * (n ^ k) ^ m := by rw [hsat_split]; ring
    _ ≤ M ^ m * (n ^ k) ^ m := Nat.mul_le_mul_right _ hmain_nat
    _ = Fintype.card (KCNF n k m) := by rw [hN0, hfactor]

/-- **Accelerating Super-Linear Unsatisfiability Decay (`random_kcnf_unsat_superlinear_rate`):**
whenever `1 ≤ k`, `1 ≤ q`, and `q * (2 * n * 2 ^ k) ≤ m`, the satisfiable fraction of `KCNF n k m`
decays as `2 ^ (- q * n)`. -/
theorem random_kcnf_unsat_superlinear_rate {n k m q : Nat} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hm : q * (2 * n * 2 ^ k) ≤ m) :
    2 ^ (q * n) * (satKCNFs n k m).card ≤ Fintype.card (KCNF n k m) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
    exact Finset.card_le_univ _
  set M : Nat := 2 ^ k
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsat := satKCNFs_card_le n k m
  have hN0 : Fintype.card (KCNF n k m) = ((2 * n) ^ k) ^ m := card_kCNF n k m
  have hfactor : ((2 * n) ^ k) ^ m = M ^ m * (n ^ k) ^ m := by
    rw [Nat.mul_pow, Nat.mul_pow]
  have hsat_split : 2 ^ n * ((M - 1) * n ^ k) ^ m = (2 ^ n * (M - 1) ^ m) * (n ^ k) ^ m := by
    rw [Nat.mul_pow]
    ring
  have hmain_nat : 2 ^ (q * n) * (2 ^ n * (M - 1) ^ m) ≤ M ^ m := by
    have hR : ((2 ^ (q * n) * (2 ^ n * (M - 1) ^ m) : Nat) : ℝ) ≤ ((M ^ m : Nat) : ℝ) := by
      have hbase_le : ((M - 1 : Nat) : ℝ) / (M : ℝ) ≤ Real.exp (- (1 / (M : ℝ))) := by
        have h1 : ((M - 1 : Nat) : ℝ) / (M : ℝ) = 1 - 1 / (M : ℝ) := by
          rw [Nat.cast_sub hM1, Nat.cast_one]
          field_simp [hMpos.ne']
        rw [h1]
        have he := Real.add_one_le_exp (- (1 / (M : ℝ)))
        linarith
      have hnn : (0 : ℝ) ≤ ((M - 1 : Nat) : ℝ) / (M : ℝ) := by positivity
      have hpow_le : (((M - 1 : Nat) : ℝ) / (M : ℝ)) ^ m ≤ Real.exp (- ((m : ℝ) / (M : ℝ))) := by
        calc (((M - 1 : Nat) : ℝ) / (M : ℝ)) ^ m
            ≤ (Real.exp (- (1 / (M : ℝ)))) ^ m := pow_le_pow_left₀ hnn hbase_le m
          _ = Real.exp ((m : ℝ) * (- (1 / (M : ℝ)))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (- ((m : ℝ) / (M : ℝ))) := by congr 1; ring
      have h2qn : (2 * (q * n) : ℝ) ≤ (m : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]
        have hnat : 2 * (q * n) * M ≤ m := by
          calc 2 * (q * n) * M = q * (2 * n * 2 ^ k) := by dsimp only [M]; ring
            _ ≤ m := hm
        exact_mod_cast hnat
      have hexp_qn : Real.exp (- ((m : ℝ) / (M : ℝ))) ≤ Real.exp (- (2 * (q * n) : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2_le_exp : ((2 ^ (q * n) * 2 ^ n : Nat) : ℝ) ≤ Real.exp (2 * (q * n) : ℝ) := by
        have hqn_le : q * n + n ≤ 2 * (q * n) := by
          have : n ≤ q * n := Nat.le_mul_of_pos_left n hq
          omega
        have hnat : 2 ^ (q * n) * 2 ^ n ≤ 4 ^ (q * n) := by
          calc 2 ^ (q * n) * 2 ^ n = 2 ^ (q * n + n) := (Nat.pow_add 2 _ _).symm
            _ ≤ 2 ^ (2 * (q * n)) := Nat.pow_le_pow_right (by omega) hqn_le
            _ = (2 ^ 2) ^ (q * n) := Nat.pow_mul 2 2 (q * n)
            _ = 4 ^ (q * n) := by norm_num
        have h4 : ((2 ^ (q * n) * 2 ^ n : Nat) : ℝ) ≤ (4 : ℝ) ^ (q * n) := by exact_mod_cast hnat
        calc ((2 ^ (q * n) * 2 ^ n : Nat) : ℝ)
            ≤ (4 : ℝ) ^ (q * n) := h4
          _ ≤ (Real.exp 2) ^ (q * n) := pow_le_pow_left₀ (by norm_num) four_lt_exp_two.le (q * n)
          _ = Real.exp (((q * n : Nat) : ℝ) * 2) := (Real.exp_nat_mul 2 (q * n)).symm
          _ = Real.exp (2 * (q * n) : ℝ) := by push_cast; congr 1; ring
      have hdiv_le : ((2 ^ (q * n) * 2 ^ n : Nat) : ℝ) *
          (((M - 1 : Nat) : ℝ) / (M : ℝ)) ^ m ≤ 1 := by
        calc ((2 ^ (q * n) * 2 ^ n : Nat) : ℝ) * (((M - 1 : Nat) : ℝ) / (M : ℝ)) ^ m
            ≤ Real.exp (2 * (q * n) : ℝ) * Real.exp (- (2 * (q * n) : ℝ)) :=
              mul_le_mul h2_le_exp (le_trans hpow_le hexp_qn) (by positivity) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos hMpos m
      rw [div_pow] at hdiv_le
      have hmul := (mul_le_mul_iff_left₀ hMpow_pos).mpr hdiv_le
      have hsimp : ((2 ^ (q * n) * 2 ^ n : Nat) : ℝ) * (((M - 1 : Nat) : ℝ) ^ m / (M : ℝ) ^ m) *
          (M : ℝ) ^ m = ((2 ^ (q * n) * 2 ^ n : Nat) : ℝ) * ((M - 1 : Nat) : ℝ) ^ m := by
        field_simp [hMpow_pos.ne']
      rw [hsimp, one_mul] at hmul
      push_cast
      push_cast at hmul
      linarith
    exact_mod_cast hR
  calc 2 ^ (q * n) * (satKCNFs n k m).card
      ≤ 2 ^ (q * n) * (2 ^ n * ((M - 1) * n ^ k) ^ m) := Nat.mul_le_mul_left _ hsat
    _ = (2 ^ (q * n) * (2 ^ n * (M - 1) ^ m)) * (n ^ k) ^ m := by rw [hsat_split]; ring
    _ ≤ M ^ m * (n ^ k) ^ m := Nat.mul_le_mul_right _ hmain_nat
    _ = Fintype.card (KCNF n k m) := by rw [hN0, hfactor]

/-! ## Section 2: Integer Root Floor, Maximal Sub-Linear Expansion Radius, & Exact Asymptotics -/

/-- Exact integer `e`-th root floor `⌊n ^ (1 / e)⌋`: the largest `x ≤ n` satisfying `x ^ e ≤ n`
(returning `0` when `e = 0`). -/
def natRootFloor (e n : Nat) : Nat :=
  if he : 1 ≤ e then
    let S : Finset Nat := (Finset.range (n + 1)).filter (fun x => x ^ e ≤ n)
    S.max' ⟨0, by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos n, by rw [Nat.zero_pow he]; exact Nat.zero_le n⟩⟩
  else 0

/-- `natRootFloor e n` always satisfies `(natRootFloor e n) ^ e ≤ n` for `1 ≤ e`. -/
theorem natRootFloor_pow_le {e n : Nat} (he : 1 ≤ e) :
    (natRootFloor e n) ^ e ≤ n := by
  dsimp only [natRootFloor]
  simp only [he, ↓reduceDIte]
  let S : Finset Nat := (Finset.range (n + 1)).filter (fun x => x ^ e ≤ n)
  exact (Finset.mem_filter.mp (Finset.max'_mem S _)).2

/-- `natRootFloor e n` satisfies the tight upper bound `n < (natRootFloor e n + 1) ^ e` for `1 ≤ e`. -/
theorem lt_succ_natRootFloor_pow {e n : Nat} (he : 1 ≤ e) :
    n < (natRootFloor e n + 1) ^ e := by
  dsimp only [natRootFloor]
  simp only [he, ↓reduceDIte]
  let S : Finset Nat := (Finset.range (n + 1)).filter (fun x => x ^ e ≤ n)
  let hne : S.Nonempty := ⟨0, by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos n, by rw [Nat.zero_pow he]; exact Nat.zero_le n⟩⟩
  let y : Nat := S.max' hne
  change n < (y + 1) ^ e
  by_contra hle
  have hle' : (y + 1) ^ e ≤ n := Nat.le_of_not_lt hle
  have hy1_le_n : y + 1 ≤ n := le_trans (Nat.le_self_pow (by omega) (y + 1)) hle'
  have hy1S : y + 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hy1_le_n, hle'⟩
  have hmax := Finset.le_max' S (y + 1) hy1S
  change y + 1 ≤ y at hmax
  omega

/-- Monotonicity of `natRootFloor`: whenever `x ^ e ≤ n` and `1 ≤ e`, `x ≤ natRootFloor e n`. -/
theorem le_natRootFloor_of_pow_le {e n x : Nat} (he : 1 ≤ e) (hx : x ^ e ≤ n) :
    x ≤ natRootFloor e n := by
  by_contra hlt
  have hsucc : natRootFloor e n + 1 ≤ x := by omega
  have h1 := lt_succ_natRootFloor_pow (e := e) (n := n) he
  have h2 : (natRootFloor e n + 1) ^ e ≤ x ^ e := Nat.pow_le_pow_left hsucc e
  omega

/-- Real-exponent characterization of `natRootFloor e n`: for `1 ≤ e`,
`(n : ℝ) ^ (1 / (e : ℝ)) < (natRootFloor e n + 1 : ℝ)` and
`(natRootFloor e n : ℝ) ≤ (n : ℝ) ^ (1 / (e : ℝ))`. -/
theorem natRootFloor_rpow_bounds {e n : Nat} (he : 1 ≤ e) :
    (natRootFloor e n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) ∧
    (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) < (natRootFloor e n + 1 : ℝ) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (e : ℝ) := by positivity
  constructor
  · have hpow : ((natRootFloor e n : ℝ)) ^ (e : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast natRootFloor_pow_le he
    calc (natRootFloor e n : ℝ)
        = ((natRootFloor e n : ℝ) ^ (e : ℝ)) ^ ((1 : ℝ) / (e : ℝ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]
          have h1 : (e : ℝ) * ((1 : ℝ) / (e : ℝ)) = 1 := by field_simp [he_pos.ne']
          rw [h1, Real.rpow_one]
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow hinv_pos.le
  · have hpow : (n : ℝ) < ((natRootFloor e n + 1 : Nat) : ℝ) ^ (e : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast lt_succ_natRootFloor_pow he
    have hlt := Real.rpow_lt_rpow (Nat.cast_nonneg n) hpow hinv_pos
    rw [← Real.rpow_mul (by positivity)] at hlt
    have h1 : (e : ℝ) * ((1 : ℝ) / (e : ℝ)) = 1 := by field_simp [he_pos.ne']
    rw [h1, Real.rpow_one] at hlt
    push_cast at hlt
    exact hlt

/-- Maximal discrete sub-linear expansion radius `bkpsRadius n k Δ b d T`: the largest
`r ≤ n / k` satisfying `T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b` (returning `0` if
`b = 0`). -/
def bkpsRadius (n k Δ b d T : Nat) : Nat :=
  if hb : 1 ≤ b then
    let A : Nat := T ^ b * (expConcBase k * Δ) ^ d
    let S : Finset Nat := (Finset.range (n / k + 1)).filter (fun r => A * r ^ b ≤ n ^ b)
    S.max' ⟨0, by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos _, by rw [Nat.zero_pow hb, Nat.mul_zero]; exact Nat.zero_le _⟩⟩
  else 0

/-- `bkpsRadius n k Δ b d T ≤ n / k` whenever `1 ≤ b`. -/
theorem bkpsRadius_le_div_k {n k Δ b d T : Nat} (hb : 1 ≤ b) :
    bkpsRadius n k Δ b d T ≤ n / k := by
  dsimp only [bkpsRadius]
  simp only [hb, ↓reduceDIte]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)

/-- `k * bkpsRadius n k Δ b d T ≤ n` whenever `1 ≤ b`. -/
theorem bkpsRadius_mul_k_le {n k Δ b d T : Nat} (hb : 1 ≤ b) :
    k * bkpsRadius n k Δ b d T ≤ n :=
  le_trans (Nat.mul_le_mul_left k (bkpsRadius_le_div_k hb)) (Nat.mul_div_le n k)

/-- `bkpsRadius n k Δ b d T` satisfies the parametric concentration condition
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b` whenever `1 ≤ b`. -/
theorem bkpsRadius_pow_cond {n k Δ b d T : Nat} (hb : 1 ≤ b) :
    T ^ b * (expConcBase k * Δ) ^ d * (bkpsRadius n k Δ b d T) ^ b ≤ n ^ b := by
  dsimp only [bkpsRadius]
  simp only [hb, ↓reduceDIte]
  let A : Nat := T ^ b * (expConcBase k * Δ) ^ d
  let S : Finset Nat := (Finset.range (n / k + 1)).filter (fun r => A * r ^ b ≤ n ^ b)
  exact (Finset.mem_filter.mp (Finset.max'_mem S _)).2

/-- Maximality of `bkpsRadius`: any `r ≤ n / k` satisfying the parametric concentration condition
is at most `bkpsRadius n k Δ b d T`. -/
theorem le_bkpsRadius_of_pow_cond {n k Δ b d T r : Nat} (hb : 1 ≤ b) (hrk : r ≤ n / k)
    (hcond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    r ≤ bkpsRadius n k Δ b d T := by
  dsimp only [bkpsRadius]
  simp only [hb, ↓reduceDIte]
  exact Finset.le_max' _ r (by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hrk, hcond⟩)

/-- Sharp successor maximality of `bkpsRadius`: either `bkpsRadius = n / k` or its successor
strictly exceeds the parametric concentration threshold. -/
theorem bkpsRadius_maximality {n k Δ b d T : Nat} (hb : 1 ≤ b) :
    bkpsRadius n k Δ b d T = n / k ∨
      n ^ b < T ^ b * (expConcBase k * Δ) ^ d * (bkpsRadius n k Δ b d T + 1) ^ b := by
  by_cases htop : bkpsRadius n k Δ b d T = n / k
  · exact Or.inl htop
  · right
    have hlt_nk : bkpsRadius n k Δ b d T < n / k :=
      Nat.lt_of_le_of_ne (bkpsRadius_le_div_k hb) htop
    by_contra hle
    have hle' : T ^ b * (expConcBase k * Δ) ^ d * (bkpsRadius n k Δ b d T + 1) ^ b ≤ n ^ b :=
      Nat.le_of_not_lt hle
    have hge := le_bkpsRadius_of_pow_cond hb (Nat.succ_le_of_lt hlt_nk) hle'
    omega

/-- **Exact Real-Exponent Upper & Lower Bounds on `bkpsRadius` (`bkpsRadius_rpow_asymptotics`):**
for `3 ≤ k`, `1 ≤ Δ`, `1 ≤ b`, `1 ≤ T`, writing `r := bkpsRadius n k Δ b d T` and
`R_exact := n / (T * (expConcBase k * Δ) ^ (d / b))`, we have `r ≤ R_exact` always, and either
`r = n / k` or `R_exact < r + 1`. Thus `r = Θ(n / (T * Δ ^ (d / b)))`. -/
theorem bkpsRadius_rpow_asymptotics {n k Δ b d T : Nat} (hk : 3 ≤ k) (hΔ : 1 ≤ Δ)
    (hb : 1 ≤ b) (hT : 1 ≤ T) :
    let r := bkpsRadius n k Δ b d T
    let denom : ℝ := (T : ℝ) * (((expConcBase k * Δ : Nat) : ℝ) ^ ((d : ℝ) / (b : ℝ)))
    (r : ℝ) ≤ (n : ℝ) / denom ∧
      (r = n / k ∨ (n : ℝ) / denom < (r + 1 : ℝ)) := by
  intro r denom
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hK1 : 1 ≤ expConcBase k * Δ := by
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have h2 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    dsimp only [expConcBase]
    exact Nat.mul_pos (Nat.mul_pos (by omega) h2) hΔ
  have hK_pos : (0 : ℝ) < ((expConcBase k * Δ : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < expConcBase k * Δ)
  have hden_pos : (0 : ℝ) < denom := mul_pos hT_pos (Real.rpow_pos_of_pos hK_pos _)
  have hden_pow : denom ^ b = (T : ℝ) ^ b * ((expConcBase k * Δ : Nat) : ℝ) ^ d := by
    dsimp only [denom]
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
    have hdiv : (d : ℝ) / (b : ℝ) * (b : ℝ) = (d : ℝ) := div_mul_cancel₀ _ hb_pos.ne'
    rw [hdiv, Real.rpow_natCast]
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hcond : (T : ℝ) ^ b * ((expConcBase k * Δ : Nat) : ℝ) ^ d * (r : ℝ) ^ b ≤ (n : ℝ) ^ b := by
      exact_mod_cast bkpsRadius_pow_cond (n := n) (k := k) (Δ := Δ) (b := b) (d := d) (T := T) hb
    have hpow : ((r : ℝ) * denom) ^ b ≤ (n : ℝ) ^ b := by
      rw [mul_pow, hden_pow]
      linarith
    by_contra hgt
    have hlt : (n : ℝ) < (r : ℝ) * denom := lt_of_not_ge hgt
    have hlt_b : (n : ℝ) ^ b < ((r : ℝ) * denom) ^ b :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg n) (by omega)
    linarith
  · rcases bkpsRadius_maximality (n := n) (k := k) (Δ := Δ) (b := b) (d := d) (T := T) hb with htop | hgt
    · exact Or.inl htop
    · right
      rw [div_lt_iff₀ hden_pos]
      have hgtR : (n : ℝ) ^ b < (T : ℝ) ^ b * ((expConcBase k * Δ : Nat) : ℝ) ^ d *
          ((r + 1 : Nat) : ℝ) ^ b := by exact_mod_cast hgt
      have hpow : (n : ℝ) ^ b < (((r + 1 : Nat) : ℝ) * denom) ^ b := by
        rw [mul_pow, hden_pow]
        linarith
      by_contra hle
      have hle' : ((r + 1 : Nat) : ℝ) * denom ≤ (n : ℝ) := by
        push_cast
        linarith
      have hle_b : (((r + 1 : Nat) : ℝ) * denom) ^ b ≤ (n : ℝ) ^ b :=
        pow_le_pow_left₀ (by positivity) hle' b
      linarith

/-! ## Section 3: Simultaneous Super-Linear Unsatisfiability & Boundary Expansion -/

/-- The simultaneous good event of `KCNF n k m` formulas that are **unsatisfiable** AND
`(r, d * (k - 2) - 2 * b, d)`-fractional boundary expanders. -/
noncomputable def goodSuperlinearKCNFs (n k m r b d : Nat) : Finset (KCNF n k m) := by
  classical
  exact (Finset.univ : Finset (KCNF n k m)).filter (fun F =>
    F.toCNF.Unsatisfiable ∧ IsFracBoundaryExpander (kcnfMatrix F) r (d * (k - 2) - 2 * b) d)

/-- **BKPS Super-Linear Simultaneous Expansion & Unsatisfiability Concentration
(`bkps_superlinear_simultaneous_concentration`):**
for EVERY `k ≥ 3`, growing density `Δ ≥ 1`, clause count `n * 2 ^ k ≤ m ≤ Δ * n`, rational
expansion slack `2 * b < d * (k - 2)` (`d / b = 2 / (k - 2) + δ`), failure denominator
`2 ≤ T ≤ 2 ^ (n / 4)`, and sub-linear radius `r` satisfying `k * r ≤ n` and
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`:
1. Every `F ∈ goodSuperlinearKCNFs n k m r b d` is unsatisfiable and an
   `(r, d * (k - 2) - 2 * b, d)`-fractional boundary expander;
2. `(satKCNFs n k m).card * 2 ^ (n / 4) ≤ Fintype.card (KCNF n k m)`;
3. `(badVertexExpKCNFs n k m r b d).card * T ≤ 3 * d * Fintype.card (KCNF n k m)`;
4. `(Finset.univ \ goodSuperlinearKCNFs n k m r b d).card * T ≤ (3 * d + 1) * Fintype.card (KCNF n k m)`. -/
theorem bkps_superlinear_simultaneous_concentration {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hT : 2 ≤ T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hkr : k * r ≤ n) (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (∀ F ∈ goodSuperlinearKCNFs n k m r b d,
      F.toCNF.Unsatisfiable ∧
      IsFracBoundaryExpander (kcnfMatrix F) r (d * (k - 2) - 2 * b) d) ∧
    (satKCNFs n k m).card * 2 ^ (n / 4) ≤ Fintype.card (KCNF n k m) ∧
    (badVertexExpKCNFs n k m r b d).card * T ≤ 3 * d * Fintype.card (KCNF n k m) ∧
    (Finset.univ \ goodSuperlinearKCNFs n k m r b d).card * T ≤
      (3 * d + 1) * Fintype.card (KCNF n k m) := by
  classical
  have hmem : ∀ F ∈ goodSuperlinearKCNFs n k m r b d,
      F.toCNF.Unsatisfiable ∧
      IsFracBoundaryExpander (kcnfMatrix F) r (d * (k - 2) - 2 * b) d := by
    intro F hF
    simp only [goodSuperlinearKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    exact hF
  have hsat : (satKCNFs n k m).card * 2 ^ (n / 4) ≤ Fintype.card (KCNF n k m) := by
    rw [Nat.mul_comm]
    exact random_kcnf_unsat_uniform_exp_decay (by omega) hm_lo
  have hbad : (badVertexExpKCNFs n k m r b d).card * T ≤ 3 * d * Fintype.card (KCNF n k m) :=
    badVertexExpKCNFs_card_parametric hk hn hΔ hm_hi hb1 hd1 hb hT hkr hr_cond
  refine ⟨hmem, hsat, hbad, ?_⟩
  have hcov : Finset.univ \ goodSuperlinearKCNFs n k m r b d ⊆
      satKCNFs n k m ∪ badVertexExpKCNFs n k m r b d := by
    intro F hF
    have hnot : ¬ (F.toCNF.Unsatisfiable ∧
        IsFracBoundaryExpander (kcnfMatrix F) r (d * (k - 2) - 2 * b) d) := by
      simpa [goodSuperlinearKCNFs] using (Finset.mem_sdiff.mp hF).2
    by_cases hsatF : F ∈ satKCNFs n k m
    · exact Finset.mem_union_left _ hsatF
    · refine Finset.mem_union_right _ ?_
      have hunsat : F.toCNF.Unsatisfiable := by
        intro α
        by_contra htf
        apply hsatF
        simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨α, Bool.eq_true_of_not_eq_false htf⟩
      by_contra hnot_bad
      exact hnot ⟨hunsat, badVertexExpKCNFs_complement_fracBoundaryExpander hk hd1 hb hnot_bad⟩
  have hcard_le : (Finset.univ \ goodSuperlinearKCNFs n k m r b d).card ≤
      (satKCNFs n k m).card + (badVertexExpKCNFs n k m r b d).card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hsat_T : (satKCNFs n k m).card * T ≤ Fintype.card (KCNF n k m) :=
    le_trans (Nat.mul_le_mul_left _ hT_sat) hsat
  calc (Finset.univ \ goodSuperlinearKCNFs n k m r b d).card * T
      ≤ ((satKCNFs n k m).card + (badVertexExpKCNFs n k m r b d).card) * T :=
        Nat.mul_le_mul_right T hcard_le
    _ = (satKCNFs n k m).card * T + (badVertexExpKCNFs n k m r b d).card * T := Nat.add_mul _ _ _
    _ ≤ Fintype.card (KCNF n k m) + 3 * d * Fintype.card (KCNF n k m) := Nat.add_le_add hsat_T hbad
    _ = (3 * d + 1) * Fintype.card (KCNF n k m) := by ring

/-- Nonemptiness of `goodSuperlinearKCNFs n k m r b d` whenever `3 * d + 1 < T`. -/
theorem goodSuperlinearKCNFs_nonempty {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hT_gt : 3 * d + 1 < T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hkr : k * r ≤ n) (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (goodSuperlinearKCNFs n k m r b d).Nonempty := by
  have hT2 : 2 ≤ T := by omega
  have hcomp := (bkps_superlinear_simultaneous_concentration hk hn hΔ hm_lo hm_hi hb1 hd1 hb hT2
    hT_sat hkr hr_cond).2.2.2
  have hN0_pos : 0 < Fintype.card (KCNF n k m) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Fintype.card_pos_iff.mpr ⟨fun _ _ => ⟨⟨0, hn⟩, true⟩⟩
  have hlt : (Finset.univ \ goodSuperlinearKCNFs n k m r b d).card < Fintype.card (KCNF n k m) := by
    nlinarith only [hcomp, hT_gt, hN0_pos]
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Finset.sdiff_empty, Finset.card_univ] at hlt
  exact Nat.lt_irrefl _ hlt

/-! ## Section 4: Density-vs-Width Trade-Off & Polynomial-Density Midpoint Regimes -/

/-- Explicit Resolution width lower bound implied by `(r, d * (k - 2) - 2 * b, d)`-fractional
boundary expansion: `((d * (k - 2) - 2 * b) * (r / 2 + 1)) / d`. -/
def bkpsWidthFloor (k r b d : Nat) : Nat :=
  ((d * (k - 2) - 2 * b) * (r / 2 + 1)) / d

/-- **BKPS Super-Linear Density-vs-Width Trade-Off (`bkps_superlinear_density_width_tradeoff`):**
for any `k ≥ 3`, growing density `Δ ≥ 1`, `n * 2 ^ k ≤ m ≤ Δ * n`, rational slack
`2 * b < d * (k - 2)`, `2 ≤ T ≤ 2 ^ (n / 4)`, and radius `r ≥ 2` satisfying `k * r ≤ n` and
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`, outside a bad fraction at most `(3 * d + 1) / T`,
every `F ∈ goodSuperlinearKCNFs n k m r b d` is unsatisfiable and forces `DAGRes` and `TreeRes`
width at least `bkpsWidthFloor k r b d = Ω(n / (T * Δ ^ (d / b)))`. -/
theorem bkps_superlinear_density_width_tradeoff {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hT : 2 ≤ T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hkr : k * r ≤ n) (hr2 : 2 ≤ r)
    (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (Finset.univ \ goodSuperlinearKCNFs n k m r b d).card * T ≤
      (3 * d + 1) * Fintype.card (KCNF n k m) ∧
    ∀ F ∈ goodSuperlinearKCNFs n k m r b d,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF, bkpsWidthFloor k r b d ≤ π.width) ∧
      (∀ t : TreeResProof F.toCNF, bkpsWidthFloor k r b d ≤ treeResWidth t.tree) := by
  obtain ⟨hmem, _, _, hcomp⟩ := bkps_superlinear_simultaneous_concentration hk hn hΔ hm_lo hm_hi
    hb1 hd1 hb hT hT_sat hkr hr_cond
  refine ⟨hcomp, fun F hF => ?_⟩
  obtain ⟨hunsat, hexp⟩ := hmem F hF
  have hcNum : 1 ≤ d * (k - 2) - 2 * b := by omega
  obtain ⟨hdag, htree⟩ := kcnf_fracBoundaryExpander_width_and_size_lb F hcNum hd1 hr2 hexp
  exact ⟨hunsat, fun π => (hdag π).1, fun t => (htree t).1⟩

/-- **Explicit Random `3`-CNF Super-Linear Density-vs-Width Trade-Off
(`bkps_3cnf_density_width_tradeoff`):** for `k = 3`, any rational slack `2 * b < d`
(`d / b = 2 + δ`), growing density `Δ ≥ 8`, `m = Δ * n`, and `r := bkpsRadius n 3 Δ b d T`,
every `F ∈ goodSuperlinearKCNFs n 3 (Δ * n) r b d` forces `DAGRes` width at least
`((d - 2 * b) * (r / 2 + 1)) / d = Ω(n / (T * Δ ^ (2 + δ)))`. -/
theorem bkps_3cnf_density_width_tradeoff {n Δ b d T : Nat}
    (hn : 1 ≤ n) (hΔ : 8 ≤ Δ)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d)
    (hT : 2 ≤ T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hr2 : 2 ≤ bkpsRadius n 3 Δ b d T) :
    let r := bkpsRadius n 3 Δ b d T
    (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) r b d).card * T ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
    ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) r b d,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF, ((d - 2 * b) * (r / 2 + 1)) / d ≤ π.width) ∧
      (∀ t : TreeResProof F.toCNF, ((d - 2 * b) * (r / 2 + 1)) / d ≤ treeResWidth t.tree) := by
  intro r
  have hm_lo : n * 2 ^ 3 ≤ Δ * n := by
    calc n * 2 ^ 3 = 8 * n := by ring
      _ ≤ Δ * n := Nat.mul_le_mul_right n hΔ
  have hmain := bkps_superlinear_density_width_tradeoff (n := n) (k := 3) (m := Δ * n) (r := r)
    (b := b) (d := d) (T := T) (Δ := Δ) (by omega) hn (by omega) hm_lo (le_refl _) hb1 hd1
    (by omega) hT hT_sat (bkpsRadius_mul_k_le hb1) hr2 (bkpsRadius_pow_cond hb1)
  simpa [bkpsWidthFloor] using hmain

/-- Midpoint numerator `b := 2 * p + q * (k - 2)` for the polynomial-density width / `TreeRes`
regime `Δ ^ q ≤ n ^ p` with `2 * p < q * (k - 2)` (`m = Δ * n ≤ n ^ (k / 2 - ε)`). -/
def bkpsWidthParamB (k p q : Nat) : Nat :=
  2 * p + q * (k - 2)

/-- Midpoint denominator `d := 4 * q` for the polynomial-density width / `TreeRes` regime. -/
def bkpsWidthParamD (q : Nat) : Nat :=
  4 * q

/-- Exact slack gap `q * (k - 2) - 2 * p` for the width / `TreeRes` regime. -/
def bkpsWidthGap (k p q : Nat) : Nat :=
  q * (k - 2) - 2 * p

/-- Midpoint numerator `b := 4 * p + q * (k - 2)` for the polynomial-density `DAGRes` regime
`Δ ^ q ≤ n ^ p` with `4 * p < q * (k - 2)` (`m = Δ * n ≤ n ^ ((k + 2) / 4 - ε)`). -/
def bkpsDAGParamB (k p q : Nat) : Nat :=
  4 * p + q * (k - 2)

/-- Midpoint denominator `d := 4 * q` for the polynomial-density `DAGRes` regime. -/
def bkpsDAGParamD (q : Nat) : Nat :=
  4 * q

/-- Exact slack gap `q * (k - 2) - 4 * p` for the `DAGRes` regime. -/
def bkpsDAGGap (k p q : Nat) : Nat :=
  q * (k - 2) - 4 * p

/-- Algebraic verification of the width midpoint parameters `bkpsWidthParamB` / `bkpsWidthParamD`:
whenever `3 ≤ k`, `1 ≤ q`, and `2 * p < q * (k - 2)`, we have `1 ≤ b`, `1 ≤ d`,
`2 * b < d * (k - 2)`, `d * (k - 2) - 2 * b = 2 * bkpsWidthGap k p q`, and
`q * b - p * d = q * bkpsWidthGap k p q`. -/
theorem bkpsWidthParams_spec {k p q : Nat} (hk : 3 ≤ k) (hq : 1 ≤ q)
    (hpq : 2 * p < q * (k - 2)) :
    let b := bkpsWidthParamB k p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap k p q
    1 ≤ b ∧ 1 ≤ d ∧ 1 ≤ g ∧ 2 * b < d * (k - 2) ∧
      d * (k - 2) - 2 * b = 2 * g ∧ q * b = p * d + q * g := by
  intro b d g
  have hqk : 1 ≤ q * (k - 2) := Nat.mul_pos hq (by omega)
  dsimp only [b, d, g, bkpsWidthParamB, bkpsWidthParamD, bkpsWidthGap]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have h1 : 4 * q * (k - 2) = 4 * (q * (k - 2)) := by ring
    omega
  · have h1 : 4 * q * (k - 2) = 4 * (q * (k - 2)) := by ring
    omega
  · have hsub : q * (k - 2) = 2 * p + (q * (k - 2) - 2 * p) := (Nat.add_sub_of_le hpq.le).symm
    calc q * (2 * p + q * (k - 2))
        = q * (2 * p + (2 * p + (q * (k - 2) - 2 * p))) := by rw [← hsub]
      _ = p * (4 * q) + q * (q * (k - 2) - 2 * p) := by ring

/-- Algebraic verification of the `DAGRes` midpoint parameters `bkpsDAGParamB` / `bkpsDAGParamD`:
whenever `3 ≤ k`, `1 ≤ q`, and `4 * p < q * (k - 2)`, we have `1 ≤ b`, `1 ≤ d`, `1 ≤ g`,
`2 * b < d * (k - 2)`, `d * (k - 2) - 2 * b = 2 * g`, and
`2 * (q * b) = 2 * (p * d) + q * (b + g)`. -/
theorem bkpsDAGParams_spec {k p q : Nat} (hk : 3 ≤ k) (hq : 1 ≤ q)
    (hpq : 4 * p < q * (k - 2)) :
    let b := bkpsDAGParamB k p q
    let d := bkpsDAGParamD q
    let g := bkpsDAGGap k p q
    1 ≤ b ∧ 1 ≤ d ∧ 1 ≤ g ∧ 2 * b < d * (k - 2) ∧
      d * (k - 2) - 2 * b = 2 * g ∧ 2 * (q * b) = 2 * (p * d) + q * (b + g) := by
  intro b d g
  have hqk : 1 ≤ q * (k - 2) := Nat.mul_pos hq (by omega)
  dsimp only [b, d, g, bkpsDAGParamB, bkpsDAGParamD, bkpsDAGGap]
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have h1 : 4 * q * (k - 2) = 4 * (q * (k - 2)) := by ring
    omega
  · have h1 : 4 * q * (k - 2) = 4 * (q * (k - 2)) := by ring
    omega
  · have hsub : q * (k - 2) = 4 * p + (q * (k - 2) - 4 * p) := (Nat.add_sub_of_le hpq.le).symm
    calc 2 * (q * (4 * p + q * (k - 2)))
        = 2 * (q * (4 * p + (4 * p + (q * (k - 2) - 4 * p)))) := by rw [← hsub]
      _ = 2 * (p * (4 * q)) + q * (4 * p + (4 * p + (q * (k - 2) - 4 * p)) +
            (q * (k - 2) - 4 * p)) := by ring
      _ = 2 * (p * (4 * q)) + q * (4 * p + q * (k - 2) + (q * (k - 2) - 4 * p)) := by rw [← hsub]

/-- Helper: if `x ^ e ≤ y ^ e` for `1 ≤ e`, then `x ≤ y`. -/
theorem nat_le_of_pow_le_pow {x y e : Nat} (he : 1 ≤ e) (h : x ^ e ≤ y ^ e) : x ≤ y := by
  by_contra hlt
  have hgt : y < x := Nat.lt_of_not_ge hlt
  exact absurd (Nat.pow_lt_pow_left hgt (by omega)) (Nat.not_lt_of_ge h)

/-- Helper: elementary exponential-dominates-linear bound `n ≤ 2 ^ (n / 4)` for `n ≥ 32`. -/
theorem nat_le_two_pow_div_four {n : Nat} (hn : 32 ≤ n) : n ≤ 2 ^ (n / 4) := by
  have hpow : ∀ t : Nat, 8 ≤ t → 4 * t + 3 ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
        rw [Nat.pow_succ]
        omega
  exact le_trans (by omega : n ≤ 4 * (n / 4) + 3) (hpow (n / 4) (by omega))

/-- **Polynomial-Density Width Radius Bound (`bkps_poly_width_radius_valid`):**
for `3 ≤ k`, `1 ≤ q`, `2 * p < q * (k - 2)`, let `b := bkpsWidthParamB k p q`,
`d := bkpsWidthParamD q`, `g := bkpsWidthGap k p q`, and `y := natRootFloor (3 * b) n`.
Whenever `Δ ^ q ≤ n ^ p` and `max (expConcBase k ^ d) (max k 2) ≤ y`, taking `T := y` and
`R := y ^ (3 * g - 2)` satisfies `2 ≤ T`, `T ≤ 2 ^ (n / 4)`, `k * R ≤ n`, `2 ≤ R`, and
`T ^ b * (expConcBase k * Δ) ^ d * R ^ b ≤ n ^ b`. -/
theorem bkps_poly_width_radius_valid {n k Δ p q : Nat}
    (hk : 3 ≤ k) (hq : 1 ≤ q) (hpq : 2 * p < q * (k - 2)) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : max (expConcBase k ^ bkpsWidthParamD q) (max k 2) ≤
      natRootFloor (3 * bkpsWidthParamB k p q) n) :
    let b := bkpsWidthParamB k p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap k p q
    let y := natRootFloor (3 * b) n
    let R := y ^ (3 * g - 2)
    2 ≤ y ∧ y ≤ 2 ^ (n / 4) ∧ 2 ≤ R ∧ k * R ≤ n ∧
      y ^ b * (expConcBase k * Δ) ^ d * R ^ b ≤ n ^ b := by
  intro b d g y R
  obtain ⟨hb1, hd1, hg1, h2b, _, hqb_eq⟩ := bkpsWidthParams_spec hk hq hpq
  have hy_C : expConcBase k ^ d ≤ y := le_trans (le_max_left _ _) hy_lo
  have hy_k : k ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy_lo
  have hy2 : 2 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy_lo
  have hy3b : y ^ (3 * b) ≤ n := natRootFloor_pow_le (by omega)
  have hn_ge : 32 ≤ n := by
    have h2_3 : 2 ^ 3 ≤ y ^ (3 * b) := by
      calc 2 ^ 3 ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ y ^ (3 * b) := Nat.pow_le_pow_left hy2 (3 * b)
    have hy_3 : 3 ≤ y := le_trans hk hy_k
    have h3_3 : 3 ^ 3 ≤ y ^ (3 * b) := by
      calc 3 ^ 3 ≤ 3 ^ (3 * b) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ y ^ (3 * b) := Nat.pow_le_pow_left hy_3 (3 * b)
    have hC_ge : 27 ≤ expConcBase k ^ d := by
      have h1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
      have h3 : 27 ≤ 3 ^ k := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
      have hbase : 27 ≤ expConcBase k := by
        dsimp only [expConcBase]
        nlinarith
      exact le_trans hbase (Nat.le_self_pow (by omega) _)
    have hy27 : 27 ≤ y := le_trans hC_ge hy_C
    have hy_le_n : y ≤ n := le_trans (Nat.le_self_pow (by omega) y) hy3b
    have h27_3 : 27 ^ 3 ≤ y ^ (3 * b) := by
      calc 27 ^ 3 ≤ 27 ^ (3 * b) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ y ^ (3 * b) := Nat.pow_le_pow_left hy27 (3 * b)
    omega
  have hy_le_n : y ≤ n := le_trans (Nat.le_self_pow (by omega) y) hy3b
  have hy_sat : y ≤ 2 ^ (n / 4) := le_trans hy_le_n (nat_le_two_pow_div_four hn_ge)
  have hR2 : 2 ≤ R := by
    dsimp only [R]
    calc 2 ≤ y := hy2
      _ ≤ y ^ (3 * g - 2) := Nat.le_self_pow (by omega) y
  have hg_le_b : g ≤ b := by
    dsimp only [g, b, bkpsWidthGap, bkpsWidthParamB, bkpsWidthParamD]
    omega
  have hkR : k * R ≤ n := by
    have hpow_le : 1 + (3 * g - 2) ≤ 3 * b := by omega
    calc k * R ≤ y * y ^ (3 * g - 2) := Nat.mul_le_mul_right R hy_k
      _ = y ^ (1 + (3 * g - 2)) := by rw [Nat.pow_add, Nat.pow_one]
      _ ≤ y ^ (3 * b) := Nat.pow_le_pow_right (by omega) hpow_le
      _ ≤ n := hy3b
  have hcore : y ^ b * expConcBase k ^ d * R ^ b ≤ n ^ g := by
    have hC_yb : expConcBase k ^ d ≤ y ^ b := le_trans hy_C (Nat.le_self_pow (by omega) y)
    have hexp_eq : b + b + (3 * g - 2) * b = 3 * b * g := by
      have h1 : 2 + (3 * g - 2) = 3 * g := by omega
      calc b + b + (3 * g - 2) * b = (2 + (3 * g - 2)) * b := by ring
        _ = (3 * g) * b := by rw [h1]
        _ = 3 * b * g := by ring
    calc y ^ b * expConcBase k ^ d * R ^ b
        ≤ y ^ b * y ^ b * (y ^ (3 * g - 2)) ^ b := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC_yb)
      _ = y ^ (b + b + (3 * g - 2) * b) := by
          rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      _ = y ^ (3 * b * g) := by rw [hexp_eq]
      _ = (y ^ (3 * b)) ^ g := Nat.pow_mul y (3 * b) g
      _ ≤ n ^ g := Nat.pow_le_pow_left hy3b g
  have hpow_q : (y ^ b * (expConcBase k * Δ) ^ d * R ^ b) ^ q ≤ (n ^ b) ^ q := by
    calc (y ^ b * (expConcBase k * Δ) ^ d * R ^ b) ^ q
        = (y ^ b * expConcBase k ^ d * R ^ b) ^ q * (Δ ^ q) ^ d := by
          rw [Nat.mul_pow (expConcBase k) Δ d, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
            Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
          ring
      _ ≤ (n ^ g) ^ q * (n ^ p) ^ d :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hcore q) (Nat.pow_le_pow_left hΔ_poly d)
      _ = n ^ (p * d + q * g) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
          congr 1
          ring
      _ = n ^ (q * b) := by rw [hqb_eq]
      _ = (n ^ b) ^ q := by rw [Nat.mul_comm, Nat.pow_mul]
  exact ⟨hy2, hy_sat, hR2, hkR, nat_le_of_pow_le_pow hq hpow_q⟩

/-- **Polynomial-Density Random `k`-CNF Width Lower Bound (`bkps_poly_density_width_lb`):**
for EVERY `k ≥ 3` and EVERY rational density exponent `2 * p < q * (k - 2)`
(`Δ ^ q ≤ n ^ p`, i.e., `m = Δ · n ≤ n ^ (k / 2 - ε)`), setting `b := bkpsWidthParamB k p q`,
`d := bkpsWidthParamD q`, `g := bkpsWidthGap k p q`, `y := natRootFloor (3 * b) n ≈ n ^ (1 / (3b))`,
and `R := y ^ (3 * g - 2)`:
for all `n` large enough that `max (expConcBase k ^ d) (max k 2) ≤ y` and all `m` with
`n * 2 ^ k ≤ m ≤ Δ * n`, outside a bad fraction at most `(3 * d + 1) / y = O(n ^ (- 1 / (3b)))`,
every `F ∈ goodSuperlinearKCNFs n k m R b d` is unsatisfiable and forces `DAGRes` and `TreeRes`
width at least `bkpsWidthFloor k R b d ≥ (g * R) / (4 * q)` (`Ω(n ^ ((3 * g - 2) / (3 * b)))`). -/
theorem bkps_poly_density_width_lb {n k m Δ p q : Nat}
    (hk : 3 ≤ k) (hq : 1 ≤ q) (hΔ1 : 1 ≤ Δ)
    (hpq : 2 * p < q * (k - 2)) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hy_lo : max (expConcBase k ^ bkpsWidthParamD q) (max k 2) ≤
      natRootFloor (3 * bkpsWidthParamB k p q) n) :
    let b := bkpsWidthParamB k p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap k p q
    let y := natRootFloor (3 * b) n
    let R := y ^ (3 * g - 2)
    (Finset.univ \ goodSuperlinearKCNFs n k m R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n k m) ∧
    ∀ F ∈ goodSuperlinearKCNFs n k m R b d,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF, (g * R) / (4 * q) ≤ π.width) ∧
      (∀ t : TreeResProof F.toCNF, (g * R) / (4 * q) ≤ treeResWidth t.tree) := by
  intro b d g y R
  obtain ⟨hb1, hd1, hg1, h2b, hdiff, _⟩ := bkpsWidthParams_spec hk hq hpq
  obtain ⟨hy2, hy_sat, hR2, hkR, hr_cond⟩ :=
    bkps_poly_width_radius_valid hk hq hpq hΔ_poly hy_lo
  have hn1 : 1 ≤ n := by
    have hR1 : 0 < R := Nat.lt_of_lt_of_le (by decide : 0 < 2) hR2
    exact le_trans (Nat.mul_pos (by omega : 0 < k) hR1) hkR
  obtain ⟨hcomp, hgood⟩ := bkps_superlinear_density_width_tradeoff hk hn1 hΔ1 hm_lo hm_hi
    hb1 hd1 h2b hy2 hy_sat hkR hR2 hr_cond
  refine ⟨hcomp, fun F hF => ?_⟩
  obtain ⟨hunsat, hdag, htree⟩ := hgood F hF
  have hw_ge : (g * R) / (4 * q) ≤ bkpsWidthFloor k R b d := by
    dsimp only [bkpsWidthFloor]
    rw [hdiff]
    have hR_le : R ≤ 2 * (R / 2 + 1) := by omega
    have hnum : g * R ≤ 2 * g * (R / 2 + 1) := by
      calc g * R ≤ g * (2 * (R / 2 + 1)) := Nat.mul_le_mul_left g hR_le
        _ = 2 * g * (R / 2 + 1) := by ring
    dsimp only [d, bkpsWidthParamD]
    exact Nat.div_le_div_right hnum
  exact ⟨hunsat, fun π => le_trans hw_ge (hdag π), fun t => le_trans hw_ge (htree t)⟩

end PNP.BKPSDenseRandomKCNFExpansionCore
