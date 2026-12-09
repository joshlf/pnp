/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.GKKRWHypercontractivityKKLCore
import PNP.LPV22RegularROBPFirstLevelCore

/-!
# Unbounded-Width Regular ROBP Fourier Growth (`Thms 21, 6`, `Prop 7`) & Sudden-Reject Bounds (`LPV '22`)

This module formalizes Section 2 (Lemma 22, Lemma 23, Theorem 21, Theorem 6, and Proposition 7) of
Chin Ho Lee, Edward Pyne, and Salil Vadhan, *Fourier Growth of Regular Branching Programs*,
*APPROX/RANDOM 2022*, LIPIcs Vol. 245, pp. 2:1–2:21
(`doi:10.4230/LIPIcs.APPROX/RANDOM.2022.2`, ECCC TR22-034), together with the supporting OA lemmas
of Lee (*CCC 2019*, `doi:10.4230/LIPIcs.CCC.2019.7`), Bogdanov–Hoza–Prakriya–Pyne (*ECCC TR21-143*,
Claim 2.1), and Błasiok–Ivanov–Jin–Lee–Servedio–Viola (*APPROX/RANDOM 2021*,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2021.53`, Theorem 24):

1. **Level-`k` Inequality (`Lemma 22`) & Analytic Monotonicity (`Section 1`):**
   - Bridges `PNP.GKKRWHypercontractivityKKLCore.kkl_level_k_bound` directly to
     `PNP.RazTalAC0FourierTailCore.fourierL1Level`, deriving the exact `L₁` level-`k` bound
     `L_{1, k}(f) ≤ √C(n, k) · μ · (12 · log(2 / μ^{1/k}))^{k/2}` (`lpv22_lemma22_level_k_ineq`)
     and the linear-factor form `L_{1, k}(f) ≤ μ · (6 n)^k` (`lpv22_lemma22_poly_n`).
   - Proves strict monotonicity of `x ↦ x · (log(2 / x^{1/k}))^p` on `(0, 1]` for `0 < p ≤ k / 2`
     via derivative sign (`x_mul_log_rpow_mono`).
2. **Sudden-Reject Reachability (`Lemma 23`, `BHPP '21` Claim 2.1) & Regular Approximator (`Section 2`):**
   - Proves the inductive regular-ROBP sudden-reject reachability bound `≤ s · ε`
     (`lpv22_lemma23_sudden_reject_bound`).
   - Constructs the width-`((n + 1) * W)` regular sudden-reject approximator `suddenRejectROBP M q`
     via an explicit layer-wise source-swap involution (`srStateEquiv`), proving it preserves
     `IsRegularROBP` and `robpAcceptCount`, bounds `μ(M - B') ≤ s · q`, and forces every
     sudden-rejected or dummy state's Claim 19 contribution to vanish because its suffix function
     is identically zero (`suddenRejectROBP_inactive_term_zero`), together with an explicit witness
     showing a sudden-rejected state may retain positive reaching probability while its suffix
     vanishes (`lpv22_sudden_reject_pos_reach_zero_suffix_witness`).
3. **Unbounded-Width Fourier Growth (`Theorem 21` & `Theorem 6`, `Section 3`):**
   - Proves Theorem 21 (`lpv22_theorem21_unbounded_width_fourier`) cleanly handling `μbar = 0`, `k = 1`,
     `k > n`, `s ≥ n`, and `1 ≤ s < n` without division-by-zero at `n = 1`.
   - Proves the repaired max-power inequality `(a + b)^p ≤ 2^p · max(a^p, b^p)` (alongside the
     explicit `k = 5, a = b = 1` counterexample to factor `2` without exponent `(k - 1) / 2`) and
     combines Theorems 20 and 21 into the full dual Theorem 6 (`lpv22_theorem6_dual_fourier_growth`).
4. **Tightness (`Proposition 7`, `BIJLSV '21` Theorem 24) & Lucas Mod-2 Periodicity (`Section 4`):**
   - Derives O'Donnell's reverse-Hölder bound `𝔼[|e_k|] ≥ 3^{-k} √C(n, k)` directly from live
     `PNP.GKKRWHypercontractivityKKLCore.hypercontractive_bonami_beckner` (`m = 2`, `ρ = 1 / √3`).
   - Combines live `PNP.ForrelationQuantumQueryCore.symm_hoeffding_tail`, periodic mod-`2m`
     state-permutation counter ROBPs (`modCounterPermROBP`), and `s`-subset averaging to prove
     Proposition 7 (`lpv22_proposition7_tightness`), plus the Lucas mod-2 periodicity bridge showing
     every periodic function of Hamming weight `mod 2^r` is a degree-`< 2^r` symmetric `𝔽₂`-polynomial.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LPV22UnboundedWidthFourierCore

open scoped BigOperators Classical
open Finset PNP.ForrelationQuantumQueryCore PNP.RazTalAC0FourierTailCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore
open PNP.GKKRWHypercontractivityKKLCore
open PNP.LPV22RegularROBPFirstLevelCore

/-! ## Section 1: Level-`k` Inequality (`Lemma 22`) & Analytic Monotonicity -/

section Lemma22AndAnalyticHelpers

/-- Indicator encoding `Finset (Fin n) ≃ (Fin n → Bool)` bridging `RazTal` and `GKKRW` characters. -/
def finsetToVec {n : Nat} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

/-- Inverse decoding `(Fin n → Bool) → Finset (Fin n)`. -/
def vecToFinset {n : Nat} (s : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => s i = true

/-- Canonical equivalence `Finset (Fin n) ≃ (Fin n → Bool)`. -/
def finsetVecEquiv (n : Nat) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun := finsetToVec
  invFun := vecToFinset
  left_inv := fun S => by
    ext i; simp [finsetToVec, vecToFinset]
  right_inv := fun s => by
    funext i; cases h : s i <;> simp [finsetToVec, vecToFinset, h]

/-- `wt (finsetToVec S) = S.card`. -/
theorem wt_finsetToVec {n : Nat} (S : Finset (Fin n)) : wt (finsetToVec S) = S.card := by
  unfold wt finsetToVec
  simp [Finset.sum_boole]

/-- `GKKRW.chi (finsetToVec S) x = RazTal.fourierChar S x`. -/
theorem chi_finsetToVec_eq_fourierChar {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi (finsetToVec S) x = fourierChar S x := by
  unfold chi finsetToVec fourierChar
  have hrew : ∀ i : Fin n,
      sgn (decide (i ∈ S) && x i) = if i ∈ S then boolSign (x i) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · cases hx : x i <;> simp [hi, hx, sgn, boolSign]
    · simp [hi, sgn]
  simp_rw [hrew]
  rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Exact bridge between squared `RazTal.fourierCoeff` level sums and `GKKRW.levelWeight`. -/
theorem sum_sq_fourierCoeff_eq_levelWeight {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
        fourierCoeff (fun x => boolToReal (f x)) S ^ 2) =
      levelWeight (Finset.univ.filter fun x => f x = true) k / ((2 : ℝ) ^ n) ^ 2 := by
  let A : Finset (Fin n → Bool) := Finset.univ.filter fun x => f x = true
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff (fun x => boolToReal (f x)) S =
        (∑ x ∈ A, chi (finsetToVec S) x) / (2 : ℝ) ^ n := by
    intro S
    unfold fourierCoeff uniformExpect
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_fun]
    rw [hcard, div_eq_inv_mul]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [chi_finsetToVec_eq_fourierChar]
    cases hf : f x <;> simp [hf, boolToReal]
  simp_rw [hcoeff, div_pow, ← Finset.sum_div]
  congr 1
  unfold levelWeight
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun S _ => finsetToVec S) ?_ ?_ ?_ ?_
  · intro S hS
    have hcard : S.card = k := (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [wt_finsetToVec, hcard]⟩
  · intro S₁ _ S₂ _ h
    exact (finsetVecEquiv n).injective h
  · intro s hs
    have hwt : wt s = k := (Finset.mem_filter.mp hs).2
    refine ⟨vecToFinset s, ?_, (finsetVecEquiv n).apply_symm_apply s⟩
    have hcard : (vecToFinset s).card = k := by
      rw [← wt_finsetToVec, show finsetToVec (vecToFinset s) = s from
        (finsetVecEquiv n).apply_symm_apply s, hwt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩
  · intro _ _; rfl

/-- Elementary binomial upper bound `C(n, k) ≤ (e · n / k)^k` for `1 ≤ k`, proved directly from
the exponential series lower bound `k^k / k! ≤ e^k`. -/
theorem choose_le_exp_div_pow (n k : Nat) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hterm := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    exact hterm
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at h2
  have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr h1
  have hpow_eq : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k =
      (Real.exp 1) ^ k * ((n : ℝ) ^ k / (k : ℝ) ^ k) := by
    rw [div_pow, mul_pow]; ring
  rw [hpow_eq]
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := hchoose_le
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ k / (k : ℝ) ^ k) := by
        have hkpow_ne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero k hkpos.ne'
        field_simp [hkpow_ne, hfact_pos.ne']
    _ ≤ (Real.exp 1) ^ k * ((n : ℝ) ^ k / (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Cardinality of `{S : Finset (Fin n) | S.card = k}` equals `n.choose k`. -/
theorem card_filter_card_eq_choose (n k : Nat) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)).card = n.choose k := by
  have huniv : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset := by
    ext S; simp
  rw [huniv, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- **Lemma 22 (`lpv22_lemma22_level_k_ineq`, `Lee '19` / `LPV '22`):**
For every Boolean function `f : (Fin n → Bool) → Bool` with `μ = Pr[f = 1] > 0` and every `1 ≤ k`,
`L_{1, k}(f) ≤ √C(n, k) · μ · (12 · log(2 / μ^{1/k}))^{k/2}`. -/
theorem lpv22_lemma22_level_k_ineq {n k : Nat} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool)
    (hpos : 0 < uniformExpect (fun x => boolToReal (f x))) :
    let μ := uniformExpect (fun x => boolToReal (f x))
    fourierL1Level (fun x => boolToReal (f x)) k ≤
      Real.sqrt (n.choose k : ℝ) * μ *
        (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2) := by
  intro μ
  let A : Finset (Fin n → Bool) := Finset.univ.filter fun x => f x = true
  have hμ_eq : μ = (A.card : ℝ) / (2 : ℝ) ^ n := by
    change uniformExpect (fun x => boolToReal (f x)) = _
    unfold uniformExpect
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_fun]
    rw [hcard, div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [A]
    cases hf : f x <;> simp [hf, boolToReal]
  have hμ_le_one : μ ≤ 1 := by
    have h1 : uniformExpect (fun _ : Fin n → Bool => (1 : ℝ)) = 1 := uniformExpect_const 1
    rw [← h1]
    exact uniformExpect_mono fun x => boolToReal_le_one (f x)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
    change 0 < μ at hpos
    rw [hμ_eq, div_pos_iff_of_pos_right h2n_pos] at hpos
    exact hpos
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hinv_ge_one : (1 : ℝ) ≤ 1 / μ := by
    rw [one_le_div hpos]; exact hμ_le_one
  have hlog_nonneg : 0 ≤ Real.log (1 / μ) := Real.log_nonneg hinv_ge_one
  let C : Nat := Nat.ceil (Real.log (1 / μ) / Real.log 2)
  have hC_ge : Real.log (1 / μ) / Real.log 2 ≤ (C : ℝ) := Nat.le_ceil _
  have hC_le : (C : ℝ) ≤ Real.log (1 / μ) / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hlog_nonneg hlog2_pos.le)).le
  have hdens : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * (A.card : ℝ) := by
    have hlog_ineq : Real.log (1 / μ) ≤ Real.log ((2 : ℝ) ^ C) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog2_pos).mp hC_ge
    have h1 : 1 / μ ≤ (2 : ℝ) ^ C :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ineq
    rw [hμ_eq, one_div_div, div_le_iff₀ hA_pos] at h1
    exact h1
  have hkkl := kkl_level_k_bound A k C hk hdens
  have hL2 :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff (fun x => boolToReal (f x)) S ^ 2) ≤
        μ ^ 2 * (2 * (2 * (C : ℝ) / (k : ℝ) + 1)) ^ k := by
    rw [sum_sq_fourierCoeff_eq_levelWeight f k]
    rw [hμ_eq, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hkkl (by positivity)
  have hlog_arg_eq : Real.log (2 / μ ^ ((k : ℝ)⁻¹)) = Real.log 2 + Real.log (1 / μ) / (k : ℝ) := by
    have hpow_pos : (0 : ℝ) < μ ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hpos _
    rw [Real.log_div (by norm_num) hpow_pos.ne', Real.log_rpow hpos, Real.log_div (by norm_num) hpos.ne',
      Real.log_one, zero_sub]
    ring
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase_le : 2 * (2 * (C : ℝ) / (k : ℝ) + 1) ≤ 12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹)) := by
    rw [hlog_arg_eq]
    have hdiv1 : (C : ℝ) / (k : ℝ) ≤ (Real.log (1 / μ) / Real.log 2 + 1) / (k : ℝ) :=
      div_le_div_of_nonneg_right hC_le (by positivity)
    have hdiv2 : Real.log (1 / μ) / Real.log 2 ≤ 2 * Real.log (1 / μ) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hdiv3 : Real.log (1 / μ) / Real.log 2 / (k : ℝ) ≤ 2 * (Real.log (1 / μ) / (k : ℝ)) := by
      rw [show 2 * (Real.log (1 / μ) / (k : ℝ)) = (2 * Real.log (1 / μ)) / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right hdiv2 (by positivity)
    have h1k : (1 : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk_r
    have hsplit : (Real.log (1 / μ) / Real.log 2 + 1) / (k : ℝ) =
        Real.log (1 / μ) / Real.log 2 / (k : ℝ) + 1 / (k : ℝ) := add_div _ _ _
    have hck : (C : ℝ) / (k : ℝ) ≤ 2 * (Real.log (1 / μ) / (k : ℝ)) + 1 := by linarith
    have h2ck : 2 * (C : ℝ) / (k : ℝ) = 2 * ((C : ℝ) / (k : ℝ)) := mul_div_assoc _ _ _
    have hlk_nn : 0 ≤ Real.log (1 / μ) / (k : ℝ) := div_nonneg hlog_nonneg (by positivity)
    linarith
  have hlog_arg_pos : 0 < Real.log (2 / μ ^ ((k : ℝ)⁻¹)) := by
    rw [hlog_arg_eq]
    have : 0 ≤ Real.log (1 / μ) / (k : ℝ) := div_nonneg hlog_nonneg (by positivity)
    linarith
  have hpow_le : (2 * (2 * (C : ℝ) / (k : ℝ) + 1)) ^ k ≤
      (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase_le k
  have hcs := sq_sum_le_card_mul_sum_sq
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k))
    (fun S => |fourierCoeff (fun x => boolToReal (f x)) S|)
  have hcs' : fourierL1Level (fun x => boolToReal (f x)) k ^ 2 ≤
      (n.choose k : ℝ) * (μ ^ 2 * (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ k) := by
    rw [card_filter_card_eq_choose] at hcs
    have hsq_abs : (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
        |fourierCoeff (fun x => boolToReal (f x)) S| ^ 2) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff (fun x => boolToReal (f x)) S ^ 2 :=
      Finset.sum_congr rfl fun _ _ => sq_abs _
    rw [hsq_abs] at hcs
    refine le_trans hcs ?_
    exact mul_le_mul_of_nonneg_left (le_trans hL2 (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)))
      (Nat.cast_nonneg _)
  have hRHS_nonneg : 0 ≤ Real.sqrt (n.choose k : ℝ) * μ *
      (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2) := by
    positivity
  have hRHS_sq : (Real.sqrt (n.choose k : ℝ) * μ *
      (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2)) ^ 2 =
      (n.choose k : ℝ) * (μ ^ 2 * (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ k) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hrpow_sq : ((12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2)) ^ 2 =
        (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ k := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      have hexp : (k : ℝ) / 2 * (2 : Nat) = (k : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    rw [hrpow_sq]; ring
  rw [← hRHS_sq] at hcs'
  have hsqrt := Real.sqrt_le_sqrt hcs'
  rwa [Real.sqrt_sq (fourierL1Level_nonneg _ _), Real.sqrt_sq hRHS_nonneg] at hsqrt

/-- When `μ(f) = 0` for a Boolean function `f`, `L_{1, k}(f) = 0` for every `k`. -/
theorem fourierL1Level_eq_zero_of_prob_zero {n : Nat} (f : (Fin n → Bool) → Bool)
    (h0 : uniformExpect (fun x => boolToReal (f x)) = 0) (k : Nat) :
    fourierL1Level (fun x => boolToReal (f x)) k = 0 := by
  have hall : ∀ x : Fin n → Bool, boolToReal (f x) = 0 := by
    intro x
    unfold uniformExpect at h0
    have hpos : (Fintype.card (Fin n → Bool) : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum0 : ∑ y : Fin n → Bool, boolToReal (f y) = 0 := (mul_eq_zero.mp h0).resolve_left hpos
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => boolToReal_nonneg (f y))).mp hsum0 x
      (Finset.mem_univ x)
  unfold fourierL1Level
  refine Finset.sum_eq_zero fun S _ => ?_
  have hcoeff0 : fourierCoeff (fun x => boolToReal (f x)) S = 0 := by
    unfold fourierCoeff uniformExpect
    simp [hall]
  simp [hcoeff0]

/-- Exponential-absorbed form of Lemma 22:
`L_{1, k}(f) ≤ μ · (36 · (n / k) · log(2 / μ^{1/k}))^{k/2}` for `1 ≤ k` and `μ > 0`. -/
theorem lpv22_lemma22_scaled {n k : Nat} (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool)
    (hpos : 0 < uniformExpect (fun x => boolToReal (f x))) :
    let μ := uniformExpect (fun x => boolToReal (f x))
    fourierL1Level (fun x => boolToReal (f x)) k ≤
      μ * (36 * ((n : ℝ) / (k : ℝ)) * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2) := by
  intro μ
  have h22 := lpv22_lemma22_level_k_ineq hk f hpos
  have hμ_le_one : μ ≤ 1 := by
    have h1 : uniformExpect (fun _ : Fin n → Bool => (1 : ℝ)) = 1 := uniformExpect_const 1
    rw [← h1]
    exact uniformExpect_mono fun x => boolToReal_le_one (f x)
  have hlog_pos : 0 < Real.log (2 / μ ^ ((k : ℝ)⁻¹)) := by
    have hpow_pos : (0 : ℝ) < μ ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hpos _
    have hpow_le : μ ^ ((k : ℝ)⁻¹) ≤ 1 := Real.rpow_le_one hpos.le hμ_le_one (by positivity)
    have hgt1 : 1 < 2 / μ ^ ((k : ℝ)⁻¹) := by
      rw [one_lt_div hpow_pos]; linarith
    exact Real.log_pos hgt1
  have hchoose := choose_le_exp_div_pow n k hk
  have he_lt_3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hchoose3 : (n.choose k : ℝ) ≤ (3 * ((n : ℝ) / (k : ℝ))) ^ k := by
    refine le_trans hchoose (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right he_lt_3 (by positivity)
  have hsqrt_le : Real.sqrt (n.choose k : ℝ) ≤ (3 * ((n : ℝ) / (k : ℝ))) ^ ((k : ℝ) / 2) := by
    have h1 := Real.sqrt_le_sqrt hchoose3
    rw [Real.sqrt_eq_rpow (n.choose k : ℝ), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)] at h1
    simpa [Real.sqrt_eq_rpow, div_eq_mul_inv] using h1
  calc
    fourierL1Level (fun x => boolToReal (f x)) k
      ≤ Real.sqrt (n.choose k : ℝ) * μ * (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2) := h22
    _ ≤ (3 * ((n : ℝ) / (k : ℝ))) ^ ((k : ℝ) / 2) * μ *
          (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2) := by gcongr
    _ = μ * ((3 * ((n : ℝ) / (k : ℝ))) ^ ((k : ℝ) / 2) *
          (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2)) := by ring
    _ = μ * ((3 * ((n : ℝ) / (k : ℝ))) * (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹)))) ^ ((k : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
    _ = μ * (36 * ((n : ℝ) / (k : ℝ)) * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2) := by
        congr 2; ring

/-- Second inequality of Lemma 22: for every Boolean `f` on `n ≥ 1` bits and `1 ≤ k`,
`L_{1, k}(f) ≤ μ(f) · (6 n)^k`. -/
theorem lpv22_lemma22_poly_n {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (f : (Fin n → Bool) → Bool) :
    fourierL1Level (fun x => boolToReal (f x)) k ≤
      uniformExpect (fun x => boolToReal (f x)) * (6 * (n : ℝ)) ^ k := by
  set μ := uniformExpect (fun x => boolToReal (f x)) with hμ
  have hμ0 : 0 ≤ μ := by
    have h0 : uniformExpect (fun _ : Fin n → Bool => (0 : ℝ)) = 0 := uniformExpect_const 0
    rw [hμ, ← h0]
    exact uniformExpect_mono fun x => boolToReal_nonneg (f x)
  rcases hμ0.eq_or_lt with hzero | hpos
  · rw [fourierL1Level_eq_zero_of_prob_zero f hzero.symm k, ← hzero, zero_mul]
  · have h22 := lpv22_lemma22_level_k_ineq hk f hpos
    -- Lower bound `μ ≥ 2^{-n}` since `f` is Boolean and non-identically zero.
    have hμ_ge : ((2 : ℝ) ^ n)⁻¹ ≤ μ := by
      let A := Finset.univ.filter fun x : Fin n → Bool => f x = true
      have hμ_eq : μ = (A.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
        rw [hμ]; unfold uniformExpect
        have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
          simp [Fintype.card_fun]
        rw [hcard, mul_comm]
        congr 1
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [A]
        cases hf : f x <;> simp [hf, boolToReal]
      have hA_ne : A.card ≠ 0 := by
        intro hc
        rw [hμ_eq, hc, Nat.cast_zero, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hA_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA_ne
      rw [hμ_eq]
      nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ by positivity]
    have hlog_le : Real.log (2 / μ ^ ((k : ℝ)⁻¹)) ≤ 2 * (n : ℝ) := by
      have hpow_pos : (0 : ℝ) < μ ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hpos _
      rw [Real.log_div (by norm_num) hpow_pos.ne', Real.log_rpow hpos]
      have hinv_le : 1 / μ ≤ (2 : ℝ) ^ n := by
        rw [one_div]; exact (inv_le_comm₀ hpos (by positivity)).mpr hμ_ge
      have hlog_inv : -Real.log μ ≤ (n : ℝ) * Real.log 2 := by
        have h1 := Real.log_le_log (by positivity) hinv_le
        rw [Real.log_div (by norm_num) hpos.ne', Real.log_one, zero_sub, Real.log_pow] at h1
        exact h1
      have hlog2_lt_1 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : -(((k : ℝ)⁻¹) * Real.log μ) = (k : ℝ)⁻¹ * (-Real.log μ) := by ring
      have h2 : (k : ℝ)⁻¹ * (-Real.log μ) ≤ 1 * ((n : ℝ) * Real.log 2) := by
        apply mul_le_mul (inv_le_one_of_one_le₀ hk_r) hlog_inv
        · have hμ1 : μ ≤ 1 := by
            have h1 : uniformExpect (fun _ : Fin n → Bool => (1 : ℝ)) = 1 := uniformExpect_const 1
            rw [hμ, ← h1]; exact uniformExpect_mono fun x => boolToReal_le_one (f x)
          linarith [Real.log_nonpos hpos.le hμ1]
        · norm_num
      nlinarith
    have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      have hnat : n.choose k ≤ n ^ k := by
        calc n.choose k ≤ n.descFactorial k := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
          _ ≤ n ^ k := Nat.descFactorial_le_pow n k
      exact_mod_cast hnat
    have hsqrt_le : Real.sqrt (n.choose k : ℝ) ≤ (n : ℝ) ^ ((k : ℝ) / 2) := by
      have h1 := Real.sqrt_le_sqrt hchoose_le
      rw [Real.sqrt_eq_rpow (n.choose k : ℝ), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg n)] at h1
      simpa [Real.sqrt_eq_rpow, div_eq_mul_inv] using h1
    have hlog_pos : 0 ≤ Real.log (2 / μ ^ ((k : ℝ)⁻¹)) := by
      have hpow_pos : (0 : ℝ) < μ ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hpos _
      have hμ1 : μ ≤ 1 := by
        have h1 : uniformExpect (fun _ : Fin n → Bool => (1 : ℝ)) = 1 := uniformExpect_const 1
        rw [hμ, ← h1]; exact uniformExpect_mono fun x => boolToReal_le_one (f x)
      have hpow_le : μ ^ ((k : ℝ)⁻¹) ≤ 1 := Real.rpow_le_one hpos.le hμ1 (by positivity)
      exact Real.log_nonneg ((one_le_div hpow_pos).mpr (by linarith))
    have hlog_pow : (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2) ≤
        (36 * (n : ℝ)) ^ ((k : ℝ) / 2) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      linarith
    calc
      fourierL1Level (fun x => boolToReal (f x)) k
        ≤ Real.sqrt (n.choose k : ℝ) * μ *
            (12 * Real.log (2 / μ ^ ((k : ℝ)⁻¹))) ^ ((k : ℝ) / 2) := h22
      _ ≤ (n : ℝ) ^ ((k : ℝ) / 2) * μ * (36 * (n : ℝ)) ^ ((k : ℝ) / 2) := by gcongr
      _ = μ * ((n : ℝ) ^ ((k : ℝ) / 2) * (36 * (n : ℝ)) ^ ((k : ℝ) / 2)) := by ring
      _ = μ * ((n : ℝ) * (36 * (n : ℝ))) ^ ((k : ℝ) / 2) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg n) (by positivity)]
      _ = μ * ((6 * (n : ℝ)) ^ 2) ^ ((k : ℝ) / 2) := by congr 2; ring
      _ = μ * (6 * (n : ℝ)) ^ k := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          have hexp : (2 : Nat) * ((k : ℝ) / 2) = (k : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast]

/-- **Monotonicity of `x ↦ x · (log(2 / x^{1/k}))^p` on `(0, 1]` (`x_mul_log_rpow_mono`):**
For every `k ≥ 1`, `0 ≤ p ≤ k / 2`, and `0 < a ≤ b ≤ 1`,
`a · (log(2 / a^{1/k}))^p ≤ b · (log(2 / b^{1/k}))^p`.
Used both in Theorem 21 (`p = k / 2`) and Theorem 6 (`p = (k - 1) / 2`). -/
theorem x_mul_log_rpow_mono {k : Nat} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p)
    (hpk : p ≤ (k : ℝ) / 2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * (Real.log (2 / a ^ ((k : ℝ)⁻¹))) ^ p ≤ b * (Real.log (2 / b ^ ((k : ℝ)⁻¹))) ^ p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp [Real.rpow_zero, hab]
  · let u : ℝ → ℝ := fun x => Real.log 2 - (k : ℝ)⁻¹ * Real.log x
    have hu_eq : ∀ x, 0 < x → Real.log (2 / x ^ ((k : ℝ)⁻¹)) = u x := by
      intro x hx
      have hpow : 0 < x ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hx _
      rw [Real.log_div (by norm_num) hpow.ne', Real.log_rpow hx]
    rw [hu_eq a ha, hu_eq b (lt_of_lt_of_le ha hab)]
    let φ : ℝ → ℝ := fun x => x * (u x) ^ p
    have hu_ge : ∀ x ∈ Set.Icc a b, Real.log 2 ≤ u x := by
      intro x ⟨hx1, hx2⟩
      have hxpos : 0 < x := lt_of_lt_of_le ha hx1
      have hxle : x ≤ 1 := le_trans hx2 hb
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hxle
      have hmul : (k : ℝ)⁻¹ * Real.log x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog
      dsimp only [u]; linarith
    have hu_pos : ∀ x ∈ Set.Icc a b, 0 < u x := fun x hx =>
      lt_of_lt_of_le (Real.log_pos (by norm_num)) (hu_ge x hx)
    have hderiv : ∀ x ∈ Set.Icc a b,
        HasDerivAt φ ((u x) ^ p + x * (p * (u x) ^ (p - 1) * (-(k : ℝ)⁻¹ * x⁻¹))) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      have hdu : HasDerivAt u (-(k : ℝ)⁻¹ * x⁻¹) x := by
        have h1 : HasDerivAt (fun _ : ℝ => Real.log 2) 0 x := hasDerivAt_const x _
        have h2 : HasDerivAt (fun y : ℝ => (k : ℝ)⁻¹ * Real.log y) ((k : ℝ)⁻¹ * x⁻¹) x :=
          (Real.hasDerivAt_log hxpos.ne').const_mul _
        exact (h1.sub h2).congr_deriv (by ring)
      have hdpow : HasDerivAt (fun y => (u y) ^ p)
          (p * (u x) ^ (p - 1) * (-(k : ℝ)⁻¹ * x⁻¹)) x := by
        have h := hdu.rpow_const (p := p) (Or.inl (hu_pos x hx).ne')
        exact h.congr_deriv (by ring)
      exact ((hasDerivAt_id x).mul hdpow).congr_deriv (by dsimp only [id]; ring)
    have hmono : MonotoneOn φ (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxIcc : x ∈ Set.Icc a b := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le ha hxIcc.1
        rw [(hderiv x hxIcc).deriv]
        have hux_pos : 0 < u x := hu_pos x hxIcc
        have hux_gt_half : (1 / 2 : ℝ) < u x := by
          have h2 := Real.log_two_gt_d9
          have hge := hu_ge x hxIcc
          linarith
        have hpk_le : p * (k : ℝ)⁻¹ ≤ 1 / 2 := by
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          rw [mul_inv_le_iff₀ hkpos]
          linarith
        have hsimp : (u x) ^ p + x * (p * (u x) ^ (p - 1) * (-(k : ℝ)⁻¹ * x⁻¹)) =
            (u x) ^ (p - 1) * (u x - p * (k : ℝ)⁻¹) := by
          have hpow_split : (u x) ^ p = (u x) ^ (p - 1) * u x := by
            rw [← Real.rpow_add_one hux_pos.ne', sub_add_cancel]
          rw [hpow_split]
          have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
          calc
            (u x) ^ (p - 1) * u x + x * (p * (u x) ^ (p - 1) * (-(k : ℝ)⁻¹ * x⁻¹))
              = (u x) ^ (p - 1) * u x - (u x) ^ (p - 1) * (p * (k : ℝ)⁻¹) * (x * x⁻¹) := by ring
            _ = (u x) ^ (p - 1) * (u x - p * (k : ℝ)⁻¹) := by rw [hxx]; ring
        rw [hsimp]
        exact mul_nonneg (Real.rpow_nonneg hux_pos.le _) (by linarith)
    exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

end Lemma22AndAnalyticHelpers

/-! ## Section 2: Sudden-Reject Reachability (`Lemma 23`, `BHPP '21`) & Regular Approximator -/

section SuddenRejectAndLemma23

/-- Indicator of whether input prefix `x : Fin t → Bool` reaches state `v` at layer `t` after
passing through at least one low-probability state `u` (`μ(M_{→(j, u)}) ≤ ε`) at some layer
`j ≤ t`. -/
noncomputable def hitsLowProbAndReaches {W n : Nat} (M : ROBP W n) (ε : ℝ) (t : Nat) (ht : t ≤ n)
    (v : Fin W) (x : Fin t → Bool) : Bool :=
  decide (robpRunFrom M M.start 0 t (by omega) x = v ∧
    ∃ j : Fin (t + 1),
      robpReachProb M j.1 (by omega)
        (robpRunFrom M M.start 0 j.1 (by omega) (fun i => x ⟨i.1, by omega⟩)) ≤ ε)

/-- **Lemma 23 (Statewise `BHPP '21` Claim 2.1, `lpv22_lemma23_sudden_reject_state`):**
In any regular ROBP `M : ROBP W n`, for every layer `t ≤ n`, state `v : Fin W`, and `ε ≥ 0`,
the probability of reaching `v` at layer `t` via at least one state of reaching probability `≤ ε`
is at most `ε`. -/
theorem lpv22_lemma23_sudden_reject_state {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (t : Nat) (ht : t ≤ n) (v : Fin W),
      uniformExpect (fun x : Fin t → Bool => boolToReal (hitsLowProbAndReaches M ε t ht v x)) ≤ ε := by
  intro t
  induction t with
  | zero =>
      intro ht v
      by_cases hlow : robpReachProb M 0 ht v ≤ ε
      · refine le_trans ?_ hlow
        unfold robpReachProb robpProbReal
        refine uniformExpect_mono fun x => ?_
        unfold hitsLowProbAndReaches robpEvalReal
        rw [robpEval_robpPrefix]
        by_cases hreach : robpRunFrom M M.start 0 0 (by omega) x = v
        · simp only [hreach, decide_true, boolToReal, ↓reduceIte]
          split_ifs <;> norm_num
        · simp [hreach, boolToReal]
      · have hzero : ∀ x : Fin 0 → Bool, boolToReal (hitsLowProbAndReaches M ε 0 ht v x) = 0 := by
          intro x
          unfold hitsLowProbAndReaches
          have hfalse : ¬ (robpRunFrom M M.start 0 0 (by omega) x = v ∧
              ∃ j : Fin 1, robpReachProb M j.1 (by omega)
                (robpRunFrom M M.start 0 j.1 (by omega) (fun i => x ⟨i.1, by omega⟩)) ≤ ε) := by
            rintro ⟨hr, ⟨j, hj⟩⟩
            have hj0 : j = ⟨0, by decide⟩ := Subsingleton.elim _ _
            subst hj0
            have hrun_eq : robpRunFrom M M.start 0 0 (by omega) (fun i => x ⟨i.1, by omega⟩) = v := by
              simpa [robpRunFrom] using hr
            rw [hrun_eq] at hj
            exact hlow hj
          simp only [hfalse, decide_false, boolToReal, Bool.false_eq_true, ↓reduceIte]
        simp_rw [hzero]
        rw [uniformExpect_const 0]
        exact hε
  | succ t ih =>
      intro ht v
      by_cases hlow : robpReachProb M (t + 1) ht v ≤ ε
      · refine le_trans ?_ hlow
        unfold robpReachProb robpProbReal
        refine uniformExpect_mono fun x => ?_
        unfold hitsLowProbAndReaches robpEvalReal
        rw [robpEval_robpPrefix]
        by_cases hreach : robpRunFrom M M.start 0 (t + 1) (by omega) x = v
        · simp only [hreach, decide_true, boolToReal, ↓reduceIte]
          split_ifs <;> norm_num
        · simp [hreach, boolToReal]
      · let i : Fin n := ⟨t, by omega⟩
        let e : (Fin (t + 1) → Bool) ≃ (Fin t → Bool) × Bool :=
          { toFun := fun x => (fun j => x ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, x ⟨t, Nat.lt_succ_self t⟩)
            invFun := fun p j => if h : j.1 < t then p.1 ⟨j.1, h⟩ else p.2
            left_inv := fun x => by
              funext j
              by_cases h : j.1 < t
              · simp [h]
              · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
            right_inv := fun ⟨y, b⟩ => by
              apply Prod.ext
              · funext j; simp [j.isLt]
              · simp }
        -- Since `(t + 1, v) ∉ V^ε`, hitting `V^ε` by layer `t + 1` while reaching `v` means hitting
        -- `V^ε` by layer `t` at some predecessor `(u, b)` with `M.step i u b = v`.
        have hpoint : ∀ (y : Fin t → Bool) (b : Bool),
            boolToReal (hitsLowProbAndReaches M ε (t + 1) ht v (e.symm (y, b))) =
              ∑ u : Fin W,
                boolToReal (hitsLowProbAndReaches M ε t (by omega) u y) *
                (if M.step i u b = v then (1 : ℝ) else 0) := by
          intro y b
          set u₀ := robpRunFrom M M.start 0 t (by omega) y with hu₀
          have hrun_full : robpRunFrom M M.start 0 (t + 1) (by omega) (e.symm (y, b)) =
              M.step i u₀ b := by
            dsimp only [robpRunFrom]
            have hidx : (⟨0 + t, by omega⟩ : Fin n) = i := Fin.ext (Nat.zero_add t)
            have hlast : e.symm (y, b) ⟨t, Nat.lt_succ_self t⟩ = b := by simp [e]
            have hinit : (fun j : Fin t => e.symm (y, b) ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) = y := by
              funext j; simp [e, j.isLt]
            rw [hidx, hlast, hinit, ← hu₀]
          rw [Finset.sum_eq_single u₀]
          · unfold hitsLowProbAndReaches
            rw [hrun_full, ← hu₀]
            have hiff :
                (M.step i u₀ b = v ∧
                  ∃ j : Fin (t + 2), robpReachProb M j.1 (by omega)
                    (robpRunFrom M M.start 0 j.1 (by omega)
                      (fun r => e.symm (y, b) ⟨r.1, by omega⟩)) ≤ ε) ↔
                ((u₀ = u₀ ∧
                  ∃ j : Fin (t + 1), robpReachProb M j.1 (by omega)
                    (robpRunFrom M M.start 0 j.1 (by omega) (fun r => y ⟨r.1, by omega⟩)) ≤ ε) ∧
                  M.step i u₀ b = v) := by
              constructor
              · rintro ⟨hstep, ⟨j, hj⟩⟩
                refine ⟨⟨rfl, ?_⟩, hstep⟩
                by_cases hjt : j.1 < t + 1
                · refine ⟨⟨j.1, hjt⟩, ?_⟩
                  have hpre : (fun r : Fin j.1 => e.symm (y, b) ⟨r.1, by omega⟩) =
                      fun r : Fin j.1 => y ⟨r.1, by omega⟩ := by
                    funext r; simp [e, show r.1 < t by omega]
                  simpa only [hpre] using hj
                · have hj_eq : j.1 = t + 1 := by omega
                  have hrun_j :
                      robpRunFrom M M.start 0 j.1 (by omega)
                        (fun r => e.symm (y, b) ⟨r.1, by omega⟩) = v := by
                    have hcast : ∀ (m : Nat) (hm : m = t + 1) (hle : 0 + m ≤ n)
                        (bits : Fin m → Bool),
                        (∀ r : Fin m, bits r = e.symm (y, b) ⟨r.1, by omega⟩) →
                        robpRunFrom M M.start 0 m hle bits = M.step i u₀ b := by
                      intro m hm hle bits hbits; subst hm
                      have hfe : bits = e.symm (y, b) := funext fun r => hbits r
                      rw [hfe]; exact hrun_full
                    exact (hcast j.1 hj_eq (by omega) _ (fun _ => rfl)).trans hstep
                  have hprob_eq : robpReachProb M j.1 (by omega) v = robpReachProb M (t + 1) ht v := by
                    have hcastp : ∀ (m : Nat) (hm : m = t + 1) (hle : m ≤ n),
                        robpReachProb M m hle v = robpReachProb M (t + 1) ht v := by
                      intro m hm hle; subst hm; rfl
                    exact hcastp j.1 hj_eq (by omega)
                  rw [hrun_j, hprob_eq] at hj
                  exact absurd hj hlow
              · rintro ⟨⟨_, ⟨j, hj⟩⟩, hstep⟩
                refine ⟨hstep, ⟨⟨j.1, by omega⟩, ?_⟩⟩
                have hpre : (fun r : Fin j.1 => e.symm (y, b) ⟨r.1, by omega⟩) =
                    fun r : Fin j.1 => y ⟨r.1, by omega⟩ := by
                  funext r; simp [e, show r.1 < t by omega]
                simpa only [hpre] using hj
            by_cases hstep : M.step i u₀ b = v
            · by_cases hex : ∃ j : Fin (t + 1), robpReachProb M j.1 (by omega)
                  (robpRunFrom M M.start 0 j.1 (by omega) (fun r => y ⟨r.1, by omega⟩)) ≤ ε
              · have hlhs := hiff.mpr ⟨⟨rfl, hex⟩, hstep⟩
                simp [hlhs, hstep, hex, boolToReal]
              · have hlhs : ¬ (M.step i u₀ b = v ∧ ∃ j : Fin (t + 2), robpReachProb M j.1 (by omega)
                    (robpRunFrom M M.start 0 j.1 (by omega)
                      (fun r => e.symm (y, b) ⟨r.1, by omega⟩)) ≤ ε) :=
                  fun h => hex (hiff.mp h).1.2
                have hd1 : decide (M.step i u₀ b = v ∧ ∃ j : Fin (t + 2), robpReachProb M j.1 (by omega)
                    (robpRunFrom M M.start 0 j.1 (by omega)
                      (fun r => e.symm (y, b) ⟨r.1, by omega⟩)) ≤ ε) = false := decide_eq_false hlhs
                have hd2 : decide (u₀ = u₀ ∧ ∃ j : Fin (t + 1), robpReachProb M j.1 (by omega)
                    (robpRunFrom M M.start 0 j.1 (by omega) (fun r => y ⟨r.1, by omega⟩)) ≤ ε) = false :=
                  decide_eq_false (fun h => hex h.2)
                rw [hd1, hd2]
                simp [boolToReal]
            · have hlhs : ¬ (M.step i u₀ b = v ∧ ∃ j : Fin (t + 2), robpReachProb M j.1 (by omega)
                  (robpRunFrom M M.start 0 j.1 (by omega)
                    (fun r => e.symm (y, b) ⟨r.1, by omega⟩)) ≤ ε) := fun h => hstep h.1
              simp [hlhs, hstep, boolToReal]
          · intro u _ hu
            unfold hitsLowProbAndReaches
            rw [← hu₀]
            have hne : u₀ ≠ u := hu.symm
            simp [hne, boolToReal]
          · intro hm; exact absurd (Finset.mem_univ u₀) hm
        -- Sum over `Fin (t + 1) → Bool` via `e` and apply IH + `IsRegularROBP M`.
        unfold uniformExpect
        have hsum :
            (∑ x : Fin (t + 1) → Bool, boolToReal (hitsLowProbAndReaches M ε (t + 1) ht v x)) =
            ∑ u : Fin W,
              (∑ y : Fin t → Bool, boolToReal (hitsLowProbAndReaches M ε t (by omega) u y)) *
              ((if M.step i u false = v then (1 : ℝ) else 0) +
               (if M.step i u true = v then (1 : ℝ) else 0)) := by
          rw [Fintype.sum_equiv e
            (fun x => boolToReal (hitsLowProbAndReaches M ε (t + 1) ht v x))
            (fun p => boolToReal (hitsLowProbAndReaches M ε (t + 1) ht v (e.symm p)))
            (fun x => by rw [e.symm_apply_apply])]
          simp_rw [Fintype.sum_prod_type, hpoint]
          have hcomm1 : ∀ y : Fin t → Bool,
              (∑ b : Bool, ∑ u : Fin W,
                boolToReal (hitsLowProbAndReaches M ε t (by omega) u y) *
                  (if M.step i u b = v then (1 : ℝ) else 0)) =
              ∑ u : Fin W, ∑ b : Bool,
                boolToReal (hitsLowProbAndReaches M ε t (by omega) u y) *
                  (if M.step i u b = v then (1 : ℝ) else 0) :=
            fun y => Finset.sum_comm
          simp_rw [hcomm1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp_rw [Fintype.sum_bool, ← mul_add]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hsum]
        have hcard : (Fintype.card (Fin (t + 1) → Bool) : ℝ) =
            2 * (Fintype.card (Fin t → Bool) : ℝ) := by
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast; rw [pow_succ']
        rw [hcard, mul_inv, mul_assoc, Finset.mul_sum]
        have hle_sum :
            (∑ u : Fin W,
                ((Fintype.card (Fin t → Bool) : ℝ)⁻¹ *
                  ∑ y : Fin t → Bool, boolToReal (hitsLowProbAndReaches M ε t (by omega) u y)) *
                ((if M.step i u false = v then (1 : ℝ) else 0) +
                 (if M.step i u true = v then (1 : ℝ) else 0))) ≤
            ∑ u : Fin W, ε * ((if M.step i u false = v then (1 : ℝ) else 0) +
                              (if M.step i u true = v then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          refine mul_le_mul_of_nonneg_right (ih (by omega) u) ?_
          split_ifs <;> norm_num
        have hrew_sum :
            (∑ u : Fin W, (Fintype.card (Fin t → Bool) : ℝ)⁻¹ *
              ((∑ y : Fin t → Bool, boolToReal (hitsLowProbAndReaches M ε t (by omega) u y)) *
                ((if M.step i u false = v then (1 : ℝ) else 0) +
                 (if M.step i u true = v then (1 : ℝ) else 0)))) =
            ∑ u : Fin W,
              ((Fintype.card (Fin t → Bool) : ℝ)⁻¹ *
                ∑ y : Fin t → Bool, boolToReal (hitsLowProbAndReaches M ε t (by omega) u y)) *
              ((if M.step i u false = v then (1 : ℝ) else 0) +
               (if M.step i u true = v then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun u _ => by ring
        rw [hrew_sum]
        have hdeg : (∑ u : Fin W, ((if M.step i u false = v then (1 : ℝ) else 0) +
            (if M.step i u true = v then (1 : ℝ) else 0))) = 2 := by
          have h := hreg i v
          unfold robpInDegree at h
          have hr : ((Finset.univ.filter fun u : Fin W => M.step i u false = v).card : ℝ) +
              ((Finset.univ.filter fun u : Fin W => M.step i u true = v).card : ℝ) = 2 := by
            exact_mod_cast h
          rw [Finset.sum_add_distrib]
          simpa [Finset.sum_boole] using hr
        calc
          (2 : ℝ)⁻¹ * ∑ u : Fin W,
              ((Fintype.card (Fin t → Bool) : ℝ)⁻¹ *
                ∑ y : Fin t → Bool, boolToReal (hitsLowProbAndReaches M ε t (by omega) u y)) *
              ((if M.step i u false = v then (1 : ℝ) else 0) +
               (if M.step i u true = v then (1 : ℝ) else 0))
            ≤ (2 : ℝ)⁻¹ * ∑ u : Fin W, ε *
                ((if M.step i u false = v then (1 : ℝ) else 0) +
                 (if M.step i u true = v then (1 : ℝ) else 0)) :=
              mul_le_mul_of_nonneg_left hle_sum (by norm_num)
          _ = (2 : ℝ)⁻¹ * (ε * 2) := by rw [← Finset.mul_sum, hdeg]
          _ = ε := by ring

/-- **Lemma 23 (`lpv22_lemma23_sudden_reject_bound`, `BHPP '21` Claim 2.1 / `LPV '22`):**
In any regular ROBP `M : ROBP W n` with `s = robpAcceptCount M` accepting states and any `ε ≥ 0`,
the probability that `M` accepts an input that visited at least one state of reaching probability
`≤ ε` is at most `s · ε`. -/
theorem lpv22_lemma23_sudden_reject_bound {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    {ε : ℝ} (hε : 0 ≤ ε) :
    uniformExpect (fun x : Fin n → Bool =>
        if robpEval M x = true ∧
          ∃ j : Fin (n + 1),
            robpReachProb M j.1 (by omega)
              (robpRunFrom M M.start 0 j.1 (by omega) (fun i => x ⟨i.1, by omega⟩)) ≤ ε
        then (1 : ℝ) else 0) ≤ (robpAcceptCount M : ℝ) * ε := by
  let S := Finset.univ.filter fun v : Fin W => M.acc v = true
  have hpoint : ∀ x : Fin n → Bool,
      (if robpEval M x = true ∧
        ∃ j : Fin (n + 1),
          robpReachProb M j.1 (by omega)
            (robpRunFrom M M.start 0 j.1 (by omega) (fun i => x ⟨i.1, by omega⟩)) ≤ ε
      then (1 : ℝ) else 0) =
      ∑ v ∈ S, boolToReal (hitsLowProbAndReaches M ε n le_rfl v x) := by
    intro x
    set v₀ := robpRunFrom M M.start 0 n (by omega) x with hv₀
    by_cases hacc : M.acc v₀ = true
    · rw [Finset.sum_eq_single v₀]
      · unfold hitsLowProbAndReaches robpEval
        rw [← hv₀, hacc]
        by_cases hex : ∃ j : Fin (n + 1),
            robpReachProb M j.1 (by omega)
              (robpRunFrom M M.start 0 j.1 (by omega) (fun i => x ⟨i.1, by omega⟩)) ≤ ε
        · simp [hex, boolToReal]
        · simp [hex, boolToReal]
      · intro v _ hv
        unfold hitsLowProbAndReaches
        rw [← hv₀]
        have hne : v₀ ≠ v := hv.symm
        simp [hne, boolToReal]
      · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hacc⟩) hm
    · have hzero : ∀ v ∈ S, boolToReal (hitsLowProbAndReaches M ε n le_rfl v x) = 0 := by
        intro v hv
        have hvv : M.acc v = true := (Finset.mem_filter.mp hv).2
        have hne : v₀ ≠ v := fun heq => hacc (heq ▸ hvv)
        unfold hitsLowProbAndReaches
        rw [← hv₀]
        simp [hne, boolToReal]
      rw [Finset.sum_eq_zero hzero]
      have hfalse : robpEval M x ≠ true := by
        unfold robpEval; rw [← hv₀]; exact hacc
      simp [hfalse]
  simp_rw [hpoint]
  unfold uniformExpect
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    ∑ v ∈ S, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
        ∑ x : Fin n → Bool, boolToReal (hitsLowProbAndReaches M ε n le_rfl v x)
      ≤ ∑ _v ∈ S, ε :=
        Finset.sum_le_sum fun v _ => lpv22_lemma23_sudden_reject_state M hreg hε n le_rfl v
    _ = (robpAcceptCount M : ℝ) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]; rfl

/-- Explicit state bijection `Fin W ⊕ (Fin n × Fin W) ≃ Fin ((n + 1) * W)` separating original
states (`Sum.inl u`) from per-layer dedicated dummy sink states (`Sum.inr (t, u)`). -/
def srStateEquiv (W n : Nat) (hW : 0 < W) :
    Fin W ⊕ (Fin n × Fin W) ≃ Fin ((n + 1) * W) where
  toFun
    | Sum.inl u => ⟨u.1, by nlinarith [u.isLt]⟩
    | Sum.inr (t, u) => ⟨(t.1 + 1) * W + u.1, by nlinarith [t.isLt, u.isLt]⟩
  invFun s :=
    if h : s.1 < W then Sum.inl ⟨s.1, h⟩
    else Sum.inr (⟨s.1 / W - 1, by
        have h1 : s.1 / W < n + 1 := Nat.div_lt_of_lt_mul (by linarith [s.isLt])
        have h2 : 1 ≤ s.1 / W := (Nat.le_div_iff_mul_le hW).mpr (by omega)
        omega⟩,
      ⟨s.1 % W, Nat.mod_lt s.1 hW⟩)
  left_inv x := by
    cases x with
    | inl u => simp [u.isLt]
    | inr tu =>
        rcases tu with ⟨t, u⟩
        have hge : ¬ ((t.1 + 1) * W + u.1 < W) := by nlinarith [u.isLt]
        simp only [hge, ↓reduceDIte]
        have hdiv : ((t.1 + 1) * W + u.1) / W = t.1 + 1 := by
          rw [Nat.mul_comm (t.1 + 1) W, Nat.mul_add_div hW, Nat.div_eq_of_lt u.isLt, add_zero]
        have hmod : ((t.1 + 1) * W + u.1) % W = u.1 := by
          rw [Nat.mul_comm (t.1 + 1) W, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
        congr 1; ext <;> [simp [hdiv]; exact hmod]
  right_inv s := by
    by_cases h : s.1 < W
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have hge1 : 1 ≤ s.1 / W := (Nat.le_div_iff_mul_le hW).mpr (by omega)
      have hsub : s.1 / W - 1 + 1 = s.1 / W := by omega
      rw [hsub, mul_comm, Nat.div_add_mod]

/-- Base (un-swapped) layer transition on `Fin W ⊕ (Fin n × Fin W)`: original states evolve by `M`,
while every dummy sink state loops to itself on both bits. -/
def srBaseStep {W n : Nat} (M : ROBP W n) (i : Fin n) (s : Fin W ⊕ (Fin n × Fin W)) (b : Bool) :
    Fin W ⊕ (Fin n × Fin W) :=
  match s with
  | Sum.inl u => Sum.inl (M.step i u b)
  | Sum.inr tu => Sum.inr tu

/-- Layer-`i` involution on `Fin W ⊕ (Fin n × Fin W)` swapping `Sum.inl u` with `Sum.inr (i, u)`
iff `μ(M_{→(i, u)}) ≤ q`, and fixing all other states. -/
noncomputable def srSwapLayer {W n : Nat} (M : ROBP W n) (q : ℝ) (i : Fin n) :
    Equiv.Perm (Fin W ⊕ (Fin n × Fin W)) where
  toFun s :=
    match s with
    | Sum.inl u =>
        if robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q then Sum.inr (i, u) else Sum.inl u
    | Sum.inr (t, u) =>
        if t = i ∧ robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q then Sum.inl u else Sum.inr (t, u)
  invFun s :=
    match s with
    | Sum.inl u =>
        if robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q then Sum.inr (i, u) else Sum.inl u
    | Sum.inr (t, u) =>
        if t = i ∧ robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q then Sum.inl u else Sum.inr (t, u)
  left_inv s := by
    cases s with
    | inl u =>
        by_cases h : robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q <;> simp [h]
    | inr tu =>
        rcases tu with ⟨t, u⟩
        by_cases ht : t = i
        · subst ht
          by_cases h : robpReachProb M t.1 (Nat.le_of_lt t.isLt) u ≤ q <;> simp [h]
        · simp [ht]
  right_inv s := by
    cases s with
    | inl u =>
        by_cases h : robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q <;> simp [h]
    | inr tu =>
        rcases tu with ⟨t, u⟩
        by_cases ht : t = i
        · subst ht
          by_cases h : robpReachProb M t.1 (Nat.le_of_lt t.isLt) u ≤ q <;> simp [h]
        · simp [ht]

/-- **Regular Sudden-Reject Approximator (`suddenRejectROBP M q`, `BHPP '21` / `LPV '22`):**
Width-`((n + 1) * W)` regular ROBP obtained from `M : ROBP W n` by adding one dedicated dummy sink
chain per `(layer, state)` pair `(t, u)` and swapping outgoing edges of `orig u` and `dummy (i, u)`
at layer `i` whenever `μ(M_{→(i, u)}) ≤ q`. -/
noncomputable def suddenRejectROBP {W n : Nat} (M : ROBP W n) (q : ℝ) :
    ROBP ((n + 1) * W) n where
  start := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt) (Sum.inl M.start)
  step := fun i s b =>
    let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
    e (srBaseStep M i (srSwapLayer M q i (e.symm s)) b)
  acc := fun s =>
    let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
    match e.symm s with
    | Sum.inl u => M.acc u
    | Sum.inr _ => false

/-- `suddenRejectROBP M q` strictly preserves `IsRegularROBP`. -/
theorem suddenRejectROBP_isRegularROBP {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    (q : ℝ) : IsRegularROBP (suddenRejectROBP M q) := by
  intro i v
  let hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  let e := srStateEquiv W n hW
  let perm := e.symm.trans (srSwapLayer M q i)
  have hcard : ∀ b : Bool,
      (Finset.univ.filter fun u : Fin ((n + 1) * W) => (suddenRejectROBP M q).step i u b = v).card =
      (Finset.univ.filter fun s : Fin W ⊕ (Fin n × Fin W) => srBaseStep M i s b = e.symm v).card := by
    intro b
    refine Finset.card_bij (fun u _ => perm u) ?_ ?_ ?_
    · intro u hu
      have hstep : e (srBaseStep M i (perm u) b) = v := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hstep, e.symm_apply_apply]⟩
    · intro u₁ _ u₂ _ h; exact perm.injective h
    · intro s hs
      have hstep : srBaseStep M i s b = e.symm v := (Finset.mem_filter.mp hs).2
      refine ⟨perm.symm s, ?_, perm.apply_symm_apply s⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change e (srBaseStep M i (perm (perm.symm s)) b) = v
      rw [perm.apply_symm_apply, hstep, e.apply_symm_apply]
  unfold robpInDegree
  rw [hcard false, hcard true]
  cases hv : e.symm v with
  | inl v₀ =>
      have hfilt : ∀ b : Bool,
          (Finset.univ.filter fun s : Fin W ⊕ (Fin n × Fin W) => srBaseStep M i s b = Sum.inl v₀).card =
          (Finset.univ.filter fun u : Fin W => M.step i u b = v₀).card := by
        intro b
        refine (Finset.card_bij (fun u _ => Sum.inl u) ?_ ?_ ?_).symm
        · intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Sum.inl (Finset.mem_filter.mp hu).2⟩
        · intro u₁ _ u₂ _ h; exact Sum.inl.inj h
        · intro s hs
          cases s with
          | inl u =>
              have hu : M.step i u b = v₀ := Sum.inl.inj (Finset.mem_filter.mp hs).2
              exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
          | inr tu =>
              have hbot := (Finset.mem_filter.mp hs).2
              dsimp [srBaseStep] at hbot
              cases hbot
      rw [hfilt false, hfilt true]
      exact hreg i v₀
  | inr tu =>
      have hfilt : ∀ b : Bool,
          (Finset.univ.filter fun s : Fin W ⊕ (Fin n × Fin W) => srBaseStep M i s b = Sum.inr tu).card = 1 := by
        intro b
        have hsing : (Finset.univ.filter fun s : Fin W ⊕ (Fin n × Fin W) =>
            srBaseStep M i s b = Sum.inr tu) = {Sum.inr tu} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          cases s with
          | inl u => simp [srBaseStep]
          | inr tu' => simp [srBaseStep]
        rw [hsing, Finset.card_singleton]
      rw [hfilt false, hfilt true]

/-- `suddenRejectROBP M q` preserves the exact accepting-state count `robpAcceptCount`. -/
theorem suddenRejectROBP_acceptCount {W n : Nat} (M : ROBP W n) (q : ℝ) :
    robpAcceptCount (suddenRejectROBP M q) = robpAcceptCount M := by
  let hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  let e := srStateEquiv W n hW
  unfold robpAcceptCount
  refine (Finset.card_bij (fun u _ => e (Sum.inl u)) ?_ ?_ ?_).symm
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [suddenRejectROBP]
    rw [e.symm_apply_apply]
    exact (Finset.mem_filter.mp hu).2
  · intro u₁ _ u₂ _ h; exact Sum.inl.inj (e.injective h)
  · intro s hs
    have hacc := (Finset.mem_filter.mp hs).2
    dsimp [suddenRejectROBP] at hacc
    cases hdec : e.symm s with
    | inl u =>
        rw [hdec] at hacc
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩, ?_⟩
        rw [← hdec, e.apply_symm_apply]
    | inr tu =>
        rw [hdec] at hacc
        cases hacc

/-- Once execution of `suddenRejectROBP M q` enters a dummy state `dummy(t, u)` at layer `k > t`,
it stays trapped in `dummy(t, u)` forever. -/
theorem suddenRejectROBP_dummy_trapped {W n : Nat} (M : ROBP W n) (q : ℝ)
    (t : Fin n) (u : Fin W) (k : Nat) (hkt : t.1 < k) :
    ∀ (m : Nat) (hm : k + m ≤ n) (bits : Fin m → Bool),
      let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
      robpRunFrom (suddenRejectROBP M q) (e (Sum.inr (t, u))) k m hm bits = e (Sum.inr (t, u)) := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
      intro hm bits
      let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
      dsimp only [robpRunFrom]
      rw [ih (by omega)]
      dsimp only [suddenRejectROBP]
      rw [e.symm_apply_apply]
      have hne : t ≠ ⟨k + m, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [srSwapLayer, srBaseStep, hne]

/-- **Suffix-Zero Property (`suddenRejectROBP_dummy_suffix_zero`):**
For every `t < k ≤ n`, the suffix subprogram from `dummy(t, u)` at layer `k` is identically `false`. -/
theorem suddenRejectROBP_dummy_suffix_zero {W n : Nat} (M : ROBP W n) (q : ℝ)
    (t : Fin n) (u : Fin W) (k : Nat) (hk : k ≤ n) (hkt : t.1 < k)
    (y : Fin (n - k) → Bool) :
    let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
    robpEval (robpSuffix (suddenRejectROBP M q) k hk (e (Sum.inr (t, u)))) y = false := by
  intro e
  rw [robpEval_robpSuffix, suddenRejectROBP_dummy_trapped M q t u k hkt (n - k) (by omega) y]
  dsimp only [suddenRejectROBP]
  rw [e.symm_apply_apply]

/-- **Suffix-Zero Property for Sudden-Rejected Original States (`suddenRejectROBP_lowProb_suffix_zero`):**
If `(i, u)` has `μ(M_{→(i, u)}) ≤ q`, then BOTH outgoing edges of `orig u` at layer `i` enter
`dummy(i, u)`, so `B'_{orig u →} ≡ false` identically (even when `μ(B'_{→ orig u}) > 0`!). -/
theorem suddenRejectROBP_lowProb_suffix_zero {W n : Nat} (M : ROBP W n) (q : ℝ)
    (i : Fin n) (u : Fin W) (hlow : robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q)
    (y : Fin (n - i.1) → Bool) :
    let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
    robpEval (robpSuffix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) (e (Sum.inl u))) y = false := by
  intro e
  rw [robpEval_robpSuffix]
  let m : Nat := n - (i.1 + 1)
  have hm_eq : n - i.1 = 1 + m := by omega
  have h1 : ∀ (k : Nat) (hk : k = n - i.1) (bits : Fin k → Bool),
      robpRunFrom (suddenRejectROBP M q) (e (Sum.inl u)) i.1 k (by omega) bits =
        robpRunFrom (suddenRejectROBP M q) (e (Sum.inl u)) i.1 (n - i.1) (by omega)
          (fun j => bits ⟨j.1, by omega⟩) := by
    intro k hk bits; subst hk; rfl
  rw [← h1 (1 + m) hm_eq.symm (fun j => y ⟨j.1, by omega⟩),
    robpRunFrom_add (suddenRejectROBP M q) (e (Sum.inl u)) i.1 1 m (by omega)]
  have hstep1 : robpRunFrom (suddenRejectROBP M q) (e (Sum.inl u)) i.1 1 (by omega)
      (splitAddBits (a := 1) (b := m) (fun j => y ⟨j.1, by omega⟩)).1 =
      e (Sum.inr (i, u)) := by
    dsimp only [robpRunFrom, splitAddBits]
    have hidx : (⟨i.1 + 0, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_zero i.1)
    rw [hidx]
    dsimp only [suddenRejectROBP]
    rw [e.symm_apply_apply]
    simp [srSwapLayer, srBaseStep, hlow]; rfl
  rw [hstep1, suddenRejectROBP_dummy_trapped M q i u (i.1 + 1) (Nat.lt_succ_self i.1) m (by omega)]
  dsimp only [suddenRejectROBP]
  rw [e.symm_apply_apply]

/-- Running `suddenRejectROBP M q` from `start` for `k ≤ n` steps stays on `orig` states (matching
`M`) as long as no state at any layer `j < k` was sudden-rejected, and otherwise lands in
`dummy(t, u)` for some `t < k`. -/
theorem suddenRejectROBP_run_dichotomy {W n : Nat} (M : ROBP W n) (q : ℝ) :
    ∀ (k : Nat) (hk : k ≤ n) (x : Fin k → Bool),
      let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
      (∀ j : Fin k, q < robpReachProb M j.1 (by omega)
          (robpRunFrom M M.start 0 j.1 (by omega) (fun r => x ⟨r.1, by omega⟩))) →
        robpRunFrom (suddenRejectROBP M q) (suddenRejectROBP M q).start 0 k (by omega) x =
          e (Sum.inl (robpRunFrom M M.start 0 k (by omega) x)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
      intro hk x e hall
      dsimp only [robpRunFrom]
      have hprev := ih (by omega) (fun r => x ⟨r.1, Nat.lt_succ_of_lt r.isLt⟩)
        (fun j => hall ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩)
      rw [hprev]
      have hgt := hall ⟨k, Nat.lt_succ_self k⟩
      have hidx : (⟨0 + k, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (Nat.zero_add k)
      rw [hidx]
      dsimp only [suddenRejectROBP]
      rw [e.symm_apply_apply]
      have hnotle : ¬ robpReachProb M k (by omega)
          (robpRunFrom M M.start 0 k (by omega) (fun r => x ⟨r.1, Nat.lt_succ_of_lt r.isLt⟩)) ≤ q :=
        not_le.mpr hgt
      simp [srSwapLayer, srBaseStep, hnotle]; rfl

/-- At layer `k ≤ n`, `suddenRejectROBP M q` NEVER reaches `dummy(t, u)` for `t ≥ k`. -/
theorem suddenRejectROBP_run_ne_future_dummy {W n : Nat} (M : ROBP W n) (q : ℝ) :
    ∀ (k : Nat) (hk : k ≤ n) (x : Fin k → Bool) (t : Fin n) (u : Fin W),
      k ≤ t.1 →
      let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
      robpRunFrom (suddenRejectROBP M q) (suddenRejectROBP M q).start 0 k (by omega) x ≠
        e (Sum.inr (t, u)) := by
  intro k
  induction k with
  | zero =>
      intro _ _ t u _ e h
      dsimp only [robpRunFrom, suddenRejectROBP] at h
      have hsum := e.injective h
      cases hsum
  | succ k ih =>
      intro hk x t u hkt e h
      dsimp only [robpRunFrom] at h
      set prev := robpRunFrom (suddenRejectROBP M q) (suddenRejectROBP M q).start 0 k (by omega)
        (fun r => x ⟨r.1, Nat.lt_succ_of_lt r.isLt⟩) with hprev
      have hne_prev : ∀ u', prev ≠ e (Sum.inr (t, u')) :=
        fun u' => ih (by omega) _ t u' (by omega)
      dsimp only [suddenRejectROBP] at h
      have hinj := e.injective h
      cases hdec : e.symm prev with
      | inl w =>
          rw [hdec] at hinj
          simp only [srSwapLayer, srBaseStep, Equiv.coe_fn_mk] at hinj
          split_ifs at hinj with hlow
          have ht_eq : (⟨0 + k, by omega⟩ : Fin n) = t := (Prod.mk.inj (Sum.inr.inj hinj)).1
          have := congrArg Fin.val ht_eq; dsimp at this; omega
      | inr tw =>
          rcases tw with ⟨t', w⟩
          rw [hdec] at hinj
          simp only [srSwapLayer, srBaseStep, Equiv.coe_fn_mk] at hinj
          split_ifs at hinj with hcond
          have hpair := Sum.inr.inj hinj
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact hne_prev w (by rw [← hdec, e.apply_symm_apply])

/-- If an input hits some low-probability state `(j, u)` (`j < n`, `μ(M_{→(j, u)}) ≤ q`), then
`suddenRejectROBP M q` rejects it (`robpEval = false`). -/
theorem suddenRejectROBP_eval_false_of_hit {W n : Nat} (M : ROBP W n) (q : ℝ) (x : Fin n → Bool)
    (j : Fin n)
    (hlow : robpReachProb M j.1 (Nat.le_of_lt j.isLt)
      (robpRunFrom M M.start 0 j.1 (by omega) (fun r => x ⟨r.1, by omega⟩)) ≤ q) :
    robpEval (suddenRejectROBP M q) x = false := by
  let e := srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt)
  -- Pick the earliest layer `j₀ ≤ j` where `M`'s run hits `V^q`.
  let badPred (m : Nat) : Prop := ∃ hm : m < n,
    robpReachProb M m (Nat.le_of_lt hm)
      (robpRunFrom M M.start 0 m (by omega) (fun r => x ⟨r.1, by omega⟩)) ≤ q
  have hex : ∃ m, badPred m := ⟨j.1, j.isLt, hlow⟩
  let j₀ := Nat.find hex
  have hj₀_spec : badPred j₀ := Nat.find_spec hex
  obtain ⟨hj₀_lt, hj₀_low⟩ := hj₀_spec
  have hbefore : ∀ r : Fin j₀,
      q < robpReachProb M r.1 (by omega)
        (robpRunFrom M M.start 0 r.1 (by omega) (fun i => x ⟨i.1, by omega⟩)) := by
    intro r
    have hnot : ¬ badPred r.1 := Nat.find_min hex r.isLt
    by_contra hle
    exact hnot ⟨by omega, not_lt.mp hle⟩
  have hrun_j0 := suddenRejectROBP_run_dichotomy M q j₀ (Nat.le_of_lt hj₀_lt)
    (fun r => x ⟨r.1, by omega⟩) hbefore
  unfold robpEval
  rw [robpRunFrom_splitAt (suddenRejectROBP M q) j₀ (Nat.le_of_lt hj₀_lt) x, hrun_j0]
  have hsuf := suddenRejectROBP_lowProb_suffix_zero M q ⟨j₀, hj₀_lt⟩
    (robpRunFrom M M.start 0 j₀ (by omega) (fun r => x ⟨r.1, by omega⟩)) hj₀_low
    (fun r => x ⟨j₀ + r.1, by have hr := r.isLt; dsimp only at hr; omega⟩)
  dsimp only at hsuf
  rw [robpEval_robpSuffix] at hsuf
  exact hsuf

/-- Exact characterization of `suddenRejectROBP M q` evaluation: accepts iff `M` accepts and
never visits a state of reaching probability `≤ q` at any layer `j < n`. -/
theorem suddenRejectROBP_eval_iff {W n : Nat} (M : ROBP W n) (q : ℝ) (x : Fin n → Bool) :
    robpEval (suddenRejectROBP M q) x = true ↔
      robpEval M x = true ∧
      ∀ j : Fin n, q < robpReachProb M j.1 (Nat.le_of_lt j.isLt)
        (robpRunFrom M M.start 0 j.1 (by omega) (fun r => x ⟨r.1, by omega⟩)) := by
  constructor
  · intro htrue
    have hall : ∀ j : Fin n, q < robpReachProb M j.1 (Nat.le_of_lt j.isLt)
        (robpRunFrom M M.start 0 j.1 (by omega) (fun r => x ⟨r.1, by omega⟩)) := by
      intro j
      by_contra hle
      have hf := suddenRejectROBP_eval_false_of_hit M q x j (not_lt.mp hle)
      rw [hf] at htrue; cases htrue
    have hrun := suddenRejectROBP_run_dichotomy M q n le_rfl x hall
    unfold robpEval at htrue
    rw [hrun] at htrue
    dsimp only [suddenRejectROBP] at htrue
    rw [(srStateEquiv W n _).symm_apply_apply] at htrue
    exact ⟨htrue, hall⟩
  · rintro ⟨hM, hall⟩
    have hrun := suddenRejectROBP_run_dichotomy M q n le_rfl x hall
    unfold robpEval
    rw [hrun]
    dsimp only [suddenRejectROBP]
    rw [(srStateEquiv W n _).symm_apply_apply]
    exact hM

/-- Pointwise dominance `B'(x) ≤ B(x)` and Boolean difference `B - B'`. -/
theorem suddenRejectROBP_evalReal_sub_eq {W n : Nat} (M : ROBP W n) (q : ℝ) (x : Fin n → Bool) :
    robpEvalReal M x - robpEvalReal (suddenRejectROBP M q) x =
      boolToReal (robpEval M x && !robpEval (suddenRejectROBP M q) x) := by
  unfold robpEvalReal
  cases hB' : robpEval (suddenRejectROBP M q) x
  · cases hB : robpEval M x <;> norm_num [boolToReal]
  · have hB : robpEval M x = true := ((suddenRejectROBP_eval_iff M q x).mp hB').1
    simp [hB, boolToReal]

/-- Approximation error bound `μ(M - B') ≤ s · q` directly from Lemma 23. -/
theorem suddenRejectROBP_diff_prob_le {W n : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    {q : ℝ} (hq : 0 ≤ q) :
    uniformExpect (fun x => boolToReal (robpEval M x && !robpEval (suddenRejectROBP M q) x)) ≤
      (robpAcceptCount M : ℝ) * q := by
  refine le_trans ?_ (lpv22_lemma23_sudden_reject_bound M hreg hq)
  refine uniformExpect_mono fun x => ?_
  by_cases hdiff : (robpEval M x && !robpEval (suddenRejectROBP M q) x) = true
  · have hM : robpEval M x = true := (Bool.and_eq_true _ _).mp hdiff |>.1
    have hnotB' : robpEval (suddenRejectROBP M q) x ≠ true := by
      have h2 := (Bool.and_eq_true _ _).mp hdiff |>.2
      intro ht; rw [ht] at h2; cases h2
    have hex : ∃ j : Fin n, robpReachProb M j.1 (Nat.le_of_lt j.isLt)
        (robpRunFrom M M.start 0 j.1 (by omega) (fun r => x ⟨r.1, by omega⟩)) ≤ q := by
      by_contra hno
      push Not at hno
      exact hnotB' ((suddenRejectROBP_eval_iff M q x).mpr ⟨hM, hno⟩)
    obtain ⟨j, hj⟩ := hex
    have hex' : robpEval M x = true ∧ ∃ j' : Fin (n + 1),
        robpReachProb M j'.1 (by omega)
          (robpRunFrom M M.start 0 j'.1 (by omega) (fun i => x ⟨i.1, by omega⟩)) ≤ q :=
      ⟨hM, ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
    rw [hdiff]; simp only [hex', ↓reduceIte]; rfl
  · have hf : (robpEval M x && !robpEval (suddenRejectROBP M q) x) = false :=
      Bool.eq_false_iff.mpr hdiff
    simp only [hf, boolToReal, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num

/-- **Active-State Support & Suffix-Zero Theorem (`suddenRejectROBP_inactive_term_zero`):**
At every layer `i : Fin n` and every state `v : Fin ((n + 1) * W)` of `B' = suddenRejectROBP M q`
with `B'' = localMonotonize B'`, unless `v = orig u` with `q < μ(M_{→(i, u)})`, the Claim 19
product `L_{1, k}(B'_{→v}) · (B''_{v→})^({0})` vanishes identically (either because
`μ(B'_{→v}) = 0` or because `B'_{v→} ≡ 0`). -/
theorem suddenRejectROBP_inactive_term_zero {W n : Nat} (M : ROBP W n) (q : ℝ) (i : Fin n)
    (k : Nat) (v : Fin ((n + 1) * W))
    (hinact : ∀ u : Fin W,
      srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt) (Sum.inl u) = v →
        robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q) :
    fourierL1Level (robpEvalReal (robpPrefix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v)) k *
      fourierCoeff (robpEvalReal (robpSuffix (localMonotonize (suddenRejectROBP M q))
        i.1 (Nat.le_of_lt i.isLt) v)) {⟨0, by omega⟩} = 0 := by
  let hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  let e := srStateEquiv W n hW
  rw [localMonotonize_suffix_level1_eq_abs]
  cases hdec : e.symm v with
  | inl u =>
      have hv : e (Sum.inl u) = v := by rw [← hdec, e.apply_symm_apply]
      have hlow := hinact u hv
      have hsuf0 : ∀ y : Fin (n - i.1) → Bool,
          robpEvalReal (robpSuffix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v) y = 0 := by
        intro y
        rw [← hv]
        unfold robpEvalReal
        rw [suddenRejectROBP_lowProb_suffix_zero M q i u hlow y]
        rfl
      have hcoeff0 :
          fourierCoeff (robpEvalReal (robpSuffix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v))
            {⟨0, by omega⟩} = 0 := by
        unfold fourierCoeff uniformExpect
        simp [hsuf0]
      rw [hcoeff0, abs_zero, mul_zero]
  | inr tu =>
      rcases tu with ⟨t, u⟩
      have hv : e (Sum.inr (t, u)) = v := by rw [← hdec, e.apply_symm_apply]
      by_cases hti : t.1 < i.1
      · have hsuf0 : ∀ y : Fin (n - i.1) → Bool,
            robpEvalReal (robpSuffix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v) y = 0 := by
          intro y
          rw [← hv]
          unfold robpEvalReal
          rw [suddenRejectROBP_dummy_suffix_zero M q t u i.1 (Nat.le_of_lt i.isLt) hti y]
          rfl
        have hcoeff0 :
            fourierCoeff (robpEvalReal (robpSuffix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v))
              {⟨0, by omega⟩} = 0 := by
          unfold fourierCoeff uniformExpect
          simp [hsuf0]
        rw [hcoeff0, abs_zero, mul_zero]
      · have hprob0 :
            uniformExpect (fun x => boolToReal
              (robpEval (robpPrefix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v) x)) = 0 := by
          unfold uniformExpect
          have hall : ∀ x : Fin i.1 → Bool,
              boolToReal (robpEval (robpPrefix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v) x) = 0 := by
            intro x
            rw [robpEval_robpPrefix, ← hv]
            have hne := suddenRejectROBP_run_ne_future_dummy M q i.1 (Nat.le_of_lt i.isLt) x t u
              (by omega)
            change robpRunFrom (suddenRejectROBP M q) (suddenRejectROBP M q).start 0 i.1 _ x ≠
              e (Sum.inr (t, u)) at hne
            simp [hne, boolToReal]
          simp [hall]
        have hL0 := fourierL1Level_eq_zero_of_prob_zero
          (robpEval (robpPrefix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v)) hprob0 k
        unfold robpEvalReal
        rw [hL0, zero_mul]

/-- Cardinality bound on active states at any layer `i : Fin n`:
`|{u : Fin W | q < μ(M_{→(i, u)})}| · q ≤ 1` for `0 < q`. -/
theorem active_state_card_mul_q_le_one {W n : Nat} (M : ROBP W n) (i : Fin n)
    {q : ℝ} (_hq : 0 < q) :
    ((Finset.univ.filter fun u : Fin W => q < robpReachProb M i.1 (Nat.le_of_lt i.isLt) u).card : ℝ) *
      q ≤ 1 := by
  let A := Finset.univ.filter fun u : Fin W => q < robpReachProb M i.1 (Nat.le_of_lt i.isLt) u
  calc
    (A.card : ℝ) * q = ∑ _u ∈ A, q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ A, robpReachProb M i.1 (Nat.le_of_lt i.isLt) u :=
        Finset.sum_le_sum fun u hu => le_of_lt (Finset.mem_filter.mp hu).2
    _ ≤ ∑ u : Fin W, robpReachProb M i.1 (Nat.le_of_lt i.isLt) u :=
        Finset.sum_le_univ_sum_of_nonneg fun u => robpProbReal_nonneg _
    _ = 1 := sum_robpReachProb_eq_one M i.1 (Nat.le_of_lt i.isLt)

/-- **Sudden-Reject Positive-Reach / Zero-Suffix Witness (`lpv22_sudden_reject_pos_reach_zero_suffix_witness`):**
In `andPermROBP 4` (width `4`, length `3`) at threshold `q = 1 / 4`, state `2` at layer `2` has
reaching probability `1 / 4 ≤ q` in `M` AND retains positive reaching probability `1 / 4 > 0` in
`suddenRejectROBP M q` (showing outgoing-edge rewiring does not zero out incoming reaching
probability), while its suffix acceptance probability in `suddenRejectROBP M q` is identically `0`. -/
theorem lpv22_sudden_reject_pos_reach_zero_suffix_witness :
    let M := andPermROBP 4 (by decide)
    let B' := suddenRejectROBP M (1 / 4 : ℝ)
    let e := srStateEquiv 4 3 (by decide)
    let v : Fin ((3 + 1) * 4) := e (Sum.inl ⟨2, by decide⟩)
    robpReachProb M 2 (by decide) ⟨2, by decide⟩ ≤ (1 / 4 : ℝ) ∧
    0 < robpReachProb B' 2 (by decide) v ∧
    robpSuffixProb B' 2 (by decide) v = 0 := by
  intro M B' e v
  have hreach_0 : robpReachProb M 0 (by decide) ⟨0, by decide⟩ = 1 := by
    unfold robpReachProb robpProbReal robpEvalReal uniformExpect
    simp [robpEval_robpPrefix, robpRunFrom, M, andPermROBP, boolToReal]
  have hreach_1_0 : robpReachProb M 1 (by decide) ⟨0, by decide⟩ = 1 / 2 := by
    unfold robpReachProb robpProbReal robpEvalReal uniformExpect
    have hsum : (∑ x : Fin 1 → Bool, boolToReal (robpEval (robpPrefix M 1 (by decide) ⟨0, by decide⟩) x)) = 1 := by
      let he1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [Fintype.sum_equiv he1 _
        (fun b => boolToReal (robpEval (robpPrefix M 1 (by decide) ⟨0, by decide⟩) (fun _ => b)))
        (fun x => by congr 2; funext i; fin_cases i; rfl)]
      rw [Fintype.sum_bool]
      simp [robpEval_robpPrefix, robpRunFrom, M, andPermROBP, boolToReal]
    rw [hsum]; norm_num [Fintype.card_fun]
  have hreach_1_1 : robpReachProb M 1 (by decide) ⟨1, by decide⟩ = 1 / 2 := by
    unfold robpReachProb robpProbReal robpEvalReal uniformExpect
    have hsum : (∑ x : Fin 1 → Bool, boolToReal (robpEval (robpPrefix M 1 (by decide) ⟨1, by decide⟩) x)) = 1 := by
      let he1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [Fintype.sum_equiv he1 _
        (fun b => boolToReal (robpEval (robpPrefix M 1 (by decide) ⟨1, by decide⟩) (fun _ => b)))
        (fun x => by congr 2; funext i; fin_cases i; rfl)]
      rw [Fintype.sum_bool]
      simp [robpEval_robpPrefix, robpRunFrom, M, andPermROBP, boolToReal]
    rw [hsum]; norm_num [Fintype.card_fun]
  have hreach_2_2 : robpReachProb M 2 (by decide) ⟨2, by decide⟩ = 1 / 4 := by
    unfold robpReachProb robpProbReal robpEvalReal uniformExpect
    have hsum : (∑ x : Fin 2 → Bool, boolToReal (robpEval (robpPrefix M 2 (by decide) ⟨2, by decide⟩) x)) = 1 := by
      rw [Finset.sum_eq_single (fun _ : Fin 2 => false)]
      · simp [robpEval_robpPrefix, robpRunFrom, M, andPermROBP, boolToReal]
      · intro x _ hx
        have hrun : robpRunFrom M M.start 0 2 (by omega) x ≠ ⟨2, by decide⟩ := by
          intro heq
          apply hx
          cases h0 : x 0 <;> cases h1 : x 1
          · funext i; fin_cases i <;> assumption
          · simp [robpRunFrom, M, andPermROBP, h0, h1] at heq
          · simp [robpRunFrom, M, andPermROBP, h0, h1] at heq
          · simp [robpRunFrom, M, andPermROBP, h0, h1] at heq
        simp only [robpEval_robpPrefix, hrun, decide_false, boolToReal, Bool.false_eq_true, ↓reduceIte]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]; norm_num [Fintype.card_fun]
  refine ⟨by rw [hreach_2_2], ?_, ?_⟩
  · -- Input `(false, false)` stays above `1 / 4` at layers `0` (`1`) and `1` (`1 / 2`), so it
    -- reaches `v = orig 2` at layer `2` in `B'`.
    have hall : ∀ j : Fin 2, (1 / 4 : ℝ) < robpReachProb M j.1 (by omega)
        (robpRunFrom M M.start 0 j.1 (by omega) (fun _ => false)) := by
      intro j; fin_cases j
      · change (1 / 4 : ℝ) < robpReachProb M 0 (by decide) ⟨0, by decide⟩
        rw [hreach_0]; norm_num
      · change (1 / 4 : ℝ) < robpReachProb M 1 (by decide) ⟨1, by decide⟩
        rw [hreach_1_1]; norm_num
    have hhit : robpEval (robpPrefix B' 2 (by decide) v) (fun _ => false) = true := by
      rw [robpEval_robpPrefix]
      have hdich := suddenRejectROBP_run_dichotomy M (1 / 4 : ℝ) 2 (by decide) (fun _ => false) hall
      have hff : robpRunFrom M M.start 0 2 (by omega) (fun _ => false) = ⟨2, by decide⟩ := by
        decide
      rw [hdich, hff]
      simp [v, e]
    unfold robpReachProb robpProbReal robpEvalReal uniformExpect
    have hsum_pos : (0 : ℝ) < ∑ x : Fin 2 → Bool,
        boolToReal (robpEval (robpPrefix B' 2 (by decide) v) x) := by
      have hterm : boolToReal (robpEval (robpPrefix B' 2 (by decide) v) (fun _ => false)) = 1 := by
        rw [hhit]; rfl
      calc
        (0 : ℝ) < 1 := by norm_num
        _ = boolToReal (robpEval (robpPrefix B' 2 (by decide) v) (fun _ => false)) := hterm.symm
        _ ≤ ∑ x : Fin 2 → Bool, boolToReal (robpEval (robpPrefix B' 2 (by decide) v) x) :=
            Finset.single_le_sum (fun x _ => boolToReal_nonneg _) (Finset.mem_univ _)
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hsum_pos
  · unfold robpSuffixProb robpProbReal robpEvalReal uniformExpect
    have hall0 : ∀ y : Fin (3 - 2) → Bool,
        boolToReal (robpEval (robpSuffix B' 2 (by decide) v) y) = 0 := by
      intro y
      have hf := suddenRejectROBP_lowProb_suffix_zero M (1 / 4 : ℝ) ⟨2, by decide⟩ ⟨2, by decide⟩
        (by rw [hreach_2_2]) y
      change robpEval (robpSuffix B' 2 (by decide) v) y = false at hf
      rw [hf]; rfl
    simp [hall0]

end SuddenRejectAndLemma23

/-! ## Section 3: Unbounded-Width Fourier Growth (`Theorem 21` & `Theorem 6`) -/

section Theorems21And6

/-- Explicit universal constant for Theorem 21
(`L_{1, k}(B) ≤ s μbar · (C₂₁ · (n/k) · (1 + log(4n/μbar)/k))^{(k-1)/2}`). -/
def lpv22Thm21Const : ℝ := 300000

/-- Explicit universal constant for Theorem 6 (`L_{1, k}(B) ≤ s · (C₆ · (n log n) / k)^{(k-1)/2}`). -/
def lpv22Thm6Const : ℝ := 2400000

private theorem lpv22_thm21_case_large_s {W n k' : Nat} (M : ROBP W n)
    (hn : 1 ≤ n) (hk'_pos : 1 ≤ k') (hsn : n ≤ robpAcceptCount M)
    {μbar : ℝ} (hμbar_eq : μbar = 1 - robpProbReal M) (hμbar_pos : 0 < μbar) (hμbar_le : μbar ≤ 1) :
    fourierL1Level (robpEvalReal M) (k' + 1) ≤
      (robpAcceptCount M : ℝ) * μbar *
        (lpv22Thm21Const * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) ^ ((k' : ℝ) / 2) := by
  let s := robpAcceptCount M
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_r : (1 : ℝ) ≤ ((k' + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k' + 1)
  have hk'_r : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
  have hsn_r : (n : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsn
  let negM : (Fin n → Bool) → Bool := fun x => !robpEval M x
  have hneg_eval : (fun x => boolToReal (negM x)) = fun x => 1 - robpEvalReal M x := by
    funext x; dsimp [negM, robpEvalReal]; cases robpEval M x <;> norm_num [boolToReal]
  have hneg_prob : uniformExpect (fun x => boolToReal (negM x)) = μbar := by
    rw [hneg_eval, hμbar_eq]; unfold robpProbReal uniformExpect
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpos : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hpos]
  have hL_eq : fourierL1Level (robpEvalReal M) (k' + 1) =
      fourierL1Level (fun x => boolToReal (negM x)) (k' + 1) := by
    rw [hneg_eval, fourierL1Level_one_sub _ (by omega)]
  rw [hL_eq]
  have h22 := lpv22_lemma22_scaled (by omega : 1 ≤ k' + 1) negM (by rwa [hneg_prob])
  dsimp only at h22; rw [hneg_prob] at h22
  have hlog_le : Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹)) ≤
      1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ) := by
    have hpow_pos : 0 < μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹) := Real.rpow_pos_of_pos hμbar_pos _
    rw [Real.log_div (by norm_num) hpow_pos.ne', Real.log_rpow hμbar_pos]
    have hlog2_lt : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have h1 : -Real.log μbar ≤ Real.log (4 * (n : ℝ) / μbar) := by
      rw [Real.log_div (by positivity) hμbar_pos.ne']
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (n : ℝ) by linarith)]
    have h2 : -(((k' + 1 : Nat) : ℝ)⁻¹ * Real.log μbar) =
        (-Real.log μbar) / ((k' + 1 : Nat) : ℝ) := by ring
    have h3 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((k' + 1 : Nat) : ℝ))
    linarith
  have hlog_pos : 0 ≤ Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹)) := by
    have hpow_pos : 0 < μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹) := Real.rpow_pos_of_pos hμbar_pos _
    have hpow_le : μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one hμbar_pos.le hμbar_le (by positivity)
    exact Real.log_nonneg ((one_le_div hpow_pos).mpr (by linarith))
  have hμbar_ge : ((2 : ℝ) ^ n)⁻¹ ≤ μbar := by
    let A := Finset.univ.filter fun x : Fin n → Bool => negM x = true
    have hμ_eq : μbar = (A.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
      rw [← hneg_prob]; unfold uniformExpect
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp [Fintype.card_fun]
      rw [hcard, mul_comm]; congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A]; cases hnx : negM x <;> simp [hnx, boolToReal]
    have hA_ne : A.card ≠ 0 := by
      intro hc; rw [hμ_eq, hc, Nat.cast_zero, zero_mul] at hμbar_pos; exact lt_irrefl 0 hμbar_pos
    have hA_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA_ne
    rw [hμ_eq]; nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ by positivity]
  have hlog_ub : Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹)) ≤ 2 * (n : ℝ) := by
    have hpow_pos : 0 < μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹) := Real.rpow_pos_of_pos hμbar_pos _
    rw [Real.log_div (by norm_num) hpow_pos.ne', Real.log_rpow hμbar_pos]
    have hinv_le : 1 / μbar ≤ (2 : ℝ) ^ n := by
      rw [one_div]; exact (inv_le_comm₀ hμbar_pos (by positivity)).mpr hμbar_ge
    have hlog_inv : -Real.log μbar ≤ (n : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hinv_le
      rw [Real.log_div (by norm_num) hμbar_pos.ne', Real.log_one, zero_sub, Real.log_pow] at h1
      exact h1
    have hlog2_lt : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have hdiv : (((k' + 1 : Nat) : ℝ)⁻¹) * (-Real.log μbar) ≤ (n : ℝ) * Real.log 2 := by
      calc (((k' + 1 : Nat) : ℝ)⁻¹) * (-Real.log μbar)
          ≤ 1 * ((n : ℝ) * Real.log 2) :=
            mul_le_mul (inv_le_one_of_one_le₀ hk_r) hlog_inv
              (by linarith [Real.log_nonpos hμbar_pos.le hμbar_le]) (by norm_num)
        _ = (n : ℝ) * Real.log 2 := one_mul _
    nlinarith
  have hsplit_exp : ((k' + 1 : Nat) : ℝ) / 2 = (1 / 2 : ℝ) + (k' : ℝ) / 2 := by push_cast; ring
  have hextra : (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
      Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹))) ^ (1 / 2 : ℝ) ≤ 9 * (s : ℝ) := by
    have h1 : 36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
        Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹)) ≤ 81 * (s : ℝ) ^ 2 := by
      have hnk : (n : ℝ) / ((k' + 1 : Nat) : ℝ) ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) hk_r
      have hprod : 36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹)) ≤ 36 * (n : ℝ) * (2 * (n : ℝ)) := by gcongr
      nlinarith
    calc
      (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹))) ^ (1 / 2 : ℝ)
        ≤ ((9 * (s : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 9 * (s : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have h9_le : (9 : ℝ) ≤ (81 : ℝ) ^ ((k' : ℝ) / 2) := by
    calc (9 : ℝ) = (81 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (81 : ℝ) = 9 ^ 2 by norm_num, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (81 : ℝ) ^ ((k' : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog4n_nn : 0 ≤ Real.log (4 * (n : ℝ) / μbar) :=
    Real.log_nonneg (by rw [one_le_div hμbar_pos]; nlinarith)
  calc
    fourierL1Level (fun x => boolToReal (negM x)) (k' + 1)
      ≤ μbar * (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹))) ^ ((1 / 2 : ℝ) + (k' : ℝ) / 2) := by
        rw [← hsplit_exp]; exact h22
    _ = μbar * ((36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹))) ^ (1 / 2 : ℝ) *
        (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          Real.log (2 / μbar ^ (((k' + 1 : Nat) : ℝ)⁻¹))) ^ ((k' : ℝ) / 2)) := by
        rw [Real.rpow_add' (by positivity) (by positivity)]
    _ ≤ μbar * ((9 * (s : ℝ)) * (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) ^ ((k' : ℝ) / 2)) := by
        gcongr
    _ ≤ (s : ℝ) * μbar * ((81 : ℝ) ^ ((k' : ℝ) / 2) *
        (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) ^ ((k' : ℝ) / 2)) := by
        have hmul := mul_le_mul_of_nonneg_right h9_le (by positivity :
          0 ≤ (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
            (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) ^ ((k' : ℝ) / 2))
        nlinarith [mul_nonneg (Nat.cast_nonneg s) hμbar_pos.le]
    _ = (s : ℝ) * μbar * (2916 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) ^ ((k' : ℝ) / 2) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        congr 2; ring
    _ ≤ (s : ℝ) * μbar * (lpv22Thm21Const * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) ^ ((k' : ℝ) / 2) := by
        unfold lpv22Thm21Const; gcongr; norm_num

private theorem lpv22_thm21_inv_sq_bound {n k' s : Nat} (hn : 1 ≤ n) (hk'_pos : 1 ≤ k') (hs_pos : 1 ≤ s)
    {μbar M_log q : ℝ} (hμbar_pos : 0 < μbar) (hM_ge : 1 ≤ M_log)
    (hM_le_arg : M_log ≤ 4 * (n : ℝ) * (s : ℝ) / μbar)
    (hsq_eq : (s : ℝ) * q = μbar * Real.sqrt ((k' : ℝ) / ((n : ℝ) * M_log))) :
    1 / ((s : ℝ) * q) ≤ (4 * (n : ℝ) * (s : ℝ) / μbar) ^ 2 := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk'_r : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  rw [hsq_eq, one_div, mul_inv_rev, ← Real.sqrt_inv, inv_div]
  have hrt_le : Real.sqrt ((n : ℝ) * M_log / (k' : ℝ)) ≤ (n : ℝ) * M_log := by
    have hge1 : 1 ≤ (n : ℝ) * M_log := by nlinarith
    have hsq : (n : ℝ) * M_log / (k' : ℝ) ≤ ((n : ℝ) * M_log) ^ 2 :=
      le_trans (div_le_self (by positivity) hk'_r) (by nlinarith)
    exact le_trans (Real.sqrt_le_sqrt hsq) (Real.sqrt_sq (by positivity)).le
  have hprod : Real.sqrt ((n : ℝ) * M_log / (k' : ℝ)) * μbar⁻¹ ≤
      (n : ℝ) * (4 * (n : ℝ) * (s : ℝ) / μbar) * μbar⁻¹ :=
    mul_le_mul_of_nonneg_right
      (le_trans hrt_le (mul_le_mul_of_nonneg_left hM_le_arg (Nat.cast_nonneg n))) (by positivity)
  refine le_trans hprod ?_
  rw [div_pow, show (n : ℝ) * (4 * (n : ℝ) * (s : ℝ) / μbar) * μbar⁻¹ =
    (4 * (n : ℝ) ^ 2 * (s : ℝ)) / μbar ^ 2 by ring]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have : (4 * (n : ℝ) * (s : ℝ)) ^ 2 = 16 * (n : ℝ) ^ 2 * (s : ℝ) ^ 2 := by ring
  rw [this]; nlinarith

private theorem lpv22_thm21_partA_diff {W n k' : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    (hn : 1 ≤ n) (hk'_pos : 1 ≤ k') (hs_pos : 1 ≤ robpAcceptCount M)
    {μbar M_log q U : ℝ} (hμbar_pos : 0 < μbar) (hμbar_le : μbar ≤ 1)
    (hM_eq : M_log = Real.log (4 * (n : ℝ) * (robpAcceptCount M : ℝ) / μbar))
    (hM_ge : 1 ≤ M_log) (hM_le_arg : M_log ≤ 4 * (n : ℝ) * (robpAcceptCount M : ℝ) / μbar)
    (hq_pos : 0 < q) (hsq_eq : (robpAcceptCount M : ℝ) * q = μbar * Real.sqrt ((k' : ℝ) / ((n : ℝ) * M_log)))
    (hsq_le_one : (robpAcceptCount M : ℝ) * q ≤ 1)
    (hU_eq : U = ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ)))
    (hlog_comp : 1 + M_log / (k' : ℝ) ≤ 4 * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) :
    fourierL1Level (fun x => boolToReal (robpEval M x && !robpEval (suddenRejectROBP M q) x)) (k' + 1) ≤
      12 * (robpAcceptCount M : ℝ) * μbar * (1152 * U) ^ ((k' : ℝ) / 2) := by
  let s := robpAcceptCount M
  let diffFn : (Fin n → Bool) → Bool := fun x => robpEval M x && !robpEval (suddenRejectROBP M q) x
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk'_r : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hsq_pos : 0 < (s : ℝ) * q := by positivity
  have hlog4n_nn : 0 ≤ Real.log (4 * (n : ℝ) / μbar) :=
    Real.log_nonneg (by rw [one_le_div hμbar_pos]; nlinarith)
  have hU_pos : 0 < U := by rw [hU_eq]; positivity
  set μd := uniformExpect (fun x => boolToReal (diffFn x)) with hμd
  have hμd0 : 0 ≤ μd := by
    have h0 : uniformExpect (fun _ : Fin n → Bool => (0 : ℝ)) = 0 := uniformExpect_const 0
    rw [hμd, ← h0]; exact uniformExpect_mono fun x => boolToReal_nonneg _
  rcases hμd0.eq_or_lt with hzero | hμd_pos
  · rw [fourierL1Level_eq_zero_of_prob_zero diffFn hzero.symm (k' + 1)]
    positivity
  · have hμd_le : μd ≤ (s : ℝ) * q := suddenRejectROBP_diff_prob_le M hreg hq_pos.le
    have h22 := lpv22_lemma22_scaled (by omega : 1 ≤ k' + 1) diffFn hμd_pos
    dsimp only at h22; rw [← hμd] at h22
    have hmono := x_mul_log_rpow_mono (k := k' + 1) (by omega)
      (p := ((k' + 1 : Nat) : ℝ) / 2) (by positivity) le_rfl hμd_pos hμd_le hsq_le_one
    have h1 : fourierL1Level (fun x => boolToReal (diffFn x)) (k' + 1) ≤
        (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ))) ^ (((k' + 1 : Nat) : ℝ) / 2) *
        (((s : ℝ) * q) * (Real.log (2 / ((s : ℝ) * q) ^ (((k' + 1 : Nat) : ℝ)⁻¹))) ^
          (((k' + 1 : Nat) : ℝ) / 2)) := by
      have hlog0 : 0 ≤ Real.log (2 / μd ^ (((k' + 1 : Nat) : ℝ)⁻¹)) := by
        have hp : 0 < μd ^ (((k' + 1 : Nat) : ℝ)⁻¹) := Real.rpow_pos_of_pos hμd_pos _
        have hle : μd ^ (((k' + 1 : Nat) : ℝ)⁻¹) ≤ 1 :=
          Real.rpow_le_one hμd_pos.le (le_trans hμd_le hsq_le_one) (by positivity)
        exact Real.log_nonneg ((one_le_div hp).mpr (by linarith))
      rw [Real.mul_rpow (by positivity) hlog0] at h22
      calc fourierL1Level (fun x => boolToReal (diffFn x)) (k' + 1)
          ≤ (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ))) ^ (((k' + 1 : Nat) : ℝ) / 2) *
              (μd * (Real.log (2 / μd ^ (((k' + 1 : Nat) : ℝ)⁻¹))) ^
                (((k' + 1 : Nat) : ℝ) / 2)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
    have hinv_le := lpv22_thm21_inv_sq_bound hn hk'_pos hs_pos hμbar_pos hM_ge hM_le_arg hsq_eq
    have hlog_sq : Real.log (2 / ((s : ℝ) * q) ^ (((k' + 1 : Nat) : ℝ)⁻¹)) ≤
        2 * (1 + M_log / (k' : ℝ)) := by
      have hp : 0 < ((s : ℝ) * q) ^ (((k' + 1 : Nat) : ℝ)⁻¹) := Real.rpow_pos_of_pos hsq_pos _
      rw [Real.log_div (by norm_num) hp.ne', Real.log_rpow hsq_pos]
      have hlog_inv : -Real.log ((s : ℝ) * q) ≤ 2 * M_log := by
        have h := Real.log_le_log (by positivity) hinv_le
        rw [Real.log_div (by norm_num) hsq_pos.ne', Real.log_one, zero_sub, Real.log_pow,
          ← hM_eq] at h
        push_cast at h; exact h
      have hlog2_lt : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      have hinv_k : (((k' + 1 : Nat) : ℝ)⁻¹) ≤ (k' : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by push_cast; linarith)
      have hneg0 : 0 ≤ -Real.log ((s : ℝ) * q) := by
        linarith [Real.log_nonpos hsq_pos.le hsq_le_one]
      have hterm : -(((k' + 1 : Nat) : ℝ)⁻¹ * Real.log ((s : ℝ) * q)) ≤ 2 * (M_log / (k' : ℝ)) := by
        calc -(((k' + 1 : Nat) : ℝ)⁻¹ * Real.log ((s : ℝ) * q))
            = (((k' + 1 : Nat) : ℝ)⁻¹) * (-Real.log ((s : ℝ) * q)) := by ring
          _ ≤ (k' : ℝ)⁻¹ * (2 * M_log) := mul_le_mul hinv_k hlog_inv hneg0 (by positivity)
          _ = 2 * (M_log / (k' : ℝ)) := by ring
      linarith
    have hlog_sq_pos : 0 ≤ Real.log (2 / ((s : ℝ) * q) ^ (((k' + 1 : Nat) : ℝ)⁻¹)) := by
      have hp : 0 < ((s : ℝ) * q) ^ (((k' + 1 : Nat) : ℝ)⁻¹) := Real.rpow_pos_of_pos hsq_pos _
      have hle : ((s : ℝ) * q) ^ (((k' + 1 : Nat) : ℝ)⁻¹) ≤ 1 :=
        Real.rpow_le_one hsq_pos.le hsq_le_one (by positivity)
      exact Real.log_nonneg ((one_le_div hp).mpr (by linarith))
    have h2 : fourierL1Level (fun x => boolToReal (diffFn x)) (k' + 1) ≤
        ((s : ℝ) * q) * (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          (2 * (1 + M_log / (k' : ℝ)))) ^ (((k' + 1 : Nat) : ℝ) / 2) := by
      refine le_trans h1 ?_
      have hle_pow := Real.rpow_le_rpow hlog_sq_pos hlog_sq
        (show (0 : ℝ) ≤ ((k' + 1 : Nat) : ℝ) / 2 by positivity)
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hle_pow hsq_pos.le)
        (show (0 : ℝ) ≤ (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ))) ^ (((k' + 1 : Nat) : ℝ) / 2) by positivity)
      refine le_trans hmul ?_
      rw [Real.mul_rpow (show (0 : ℝ) ≤ 36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) by positivity) (by positivity)]
      linarith
    have hsplit_exp : ((k' + 1 : Nat) : ℝ) / 2 = (1 / 2 : ℝ) + (k' : ℝ) / 2 := by push_cast; ring
    have hpref : ((s : ℝ) * q) *
        (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ)))) ^ (1 / 2 : ℝ) ≤
        12 * (s : ℝ) * μbar := by
      rw [hsq_eq, ← Real.sqrt_eq_rpow]
      have hnk_le : (n : ℝ) / ((k' + 1 : Nat) : ℝ) ≤ (n : ℝ) / (k' : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by push_cast; linarith)
      have hinside : 36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ))) ≤
          72 * ((n : ℝ) / (k' : ℝ)) * (1 + M_log / (k' : ℝ)) := by
        have : 0 ≤ 1 + M_log / (k' : ℝ) := by positivity
        nlinarith
      have hprod_sqrt :
          Real.sqrt ((k' : ℝ) / ((n : ℝ) * M_log)) *
          Real.sqrt (72 * ((n : ℝ) / (k' : ℝ)) * (1 + M_log / (k' : ℝ))) ≤ 12 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hcancel : (k' : ℝ) / ((n : ℝ) * M_log) *
            (72 * ((n : ℝ) / (k' : ℝ)) * (1 + M_log / (k' : ℝ))) =
            72 * (1 / M_log + 1 / (k' : ℝ)) := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hk'0 : (k' : ℝ) ≠ 0 := by positivity
          have hM0 : M_log ≠ 0 := by positivity
          field_simp [hn0, hk'0, hM0]
        rw [hcancel]
        have h1M : 1 / M_log ≤ 1 := by rw [div_le_one (by positivity)]; exact hM_ge
        have h1k : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk'_r
        calc Real.sqrt (72 * (1 / M_log + 1 / (k' : ℝ)))
            ≤ Real.sqrt (12 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 12 := Real.sqrt_sq (by norm_num)
      have hstep := le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside)
        (Real.sqrt_nonneg _)) hprod_sqrt
      nlinarith [mul_nonneg hμbar_pos.le (show (0 : ℝ) ≤ (s : ℝ) - 1 by linarith)]
    have hbase_U : 36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ))) ≤
        1152 * U := by
      have h1 := mul_le_mul_of_nonneg_left hlog_comp
        (show (0 : ℝ) ≤ 72 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) by positivity)
      have h2 : 36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ))) =
          72 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (1 + M_log / (k' : ℝ)) := by ring
      have h3 : 72 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          (4 * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) = 288 * U := by
        rw [hU_eq]; ring
      linarith [hU_pos]
    calc
      fourierL1Level (fun x => boolToReal (diffFn x)) (k' + 1)
        ≤ ((s : ℝ) * q) *
            ((36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ)))) ^ (1 / 2 : ℝ) *
             (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ)))) ^ ((k' : ℝ) / 2)) := by
          rw [← Real.rpow_add' (by positivity) (by positivity), ← hsplit_exp]; exact h2
      _ = (((s : ℝ) * q) *
            (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ)))) ^ (1 / 2 : ℝ)) *
          (36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ)))) ^ ((k' : ℝ) / 2) := by
          ring
      _ ≤ (12 * (s : ℝ) * μbar) * (1152 * U) ^ ((k' : ℝ) / 2) := by
          have hb0 : 0 ≤ 36 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (2 * (1 + M_log / (k' : ℝ))) := by
            positivity
          exact mul_le_mul hpref
            (Real.rpow_le_rpow hb0 hbase_U (by positivity))
            (Real.rpow_nonneg hb0 _)
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg s)) hμbar_pos.le)

private theorem lpv22_thm21_partB_term {W n k' : Nat} (M : ROBP W n) (hk'_pos : 1 ≤ k')
    {q τ U : ℝ} (hτ_pos : 0 < τ) (hτ_le_one : τ ≤ 1) (hU_pos : 0 < U)
    (hlog_τ_pos : 0 ≤ Real.log (2 / τ ^ ((k' : ℝ)⁻¹)))
    (hfactor_le : (36 * ((n : ℝ) / (k' : ℝ)) * Real.log (2 / τ ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2) ≤
      (1152 * U) ^ ((k' : ℝ) / 2))
    (i : Fin n) (activeSet : Finset (Fin ((n + 1) * W)))
    (hinact_all : ∀ v, v ∉ activeSet → ∀ u : Fin W,
      srStateEquiv W n (Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt) (Sum.inl u) = v →
        robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q)
    (v : Fin ((n + 1) * W)) :
    fourierL1Level (robpEvalReal (robpPrefix (suddenRejectROBP M q) i.1 (Nat.le_of_lt i.isLt) v)) k' *
      fourierCoeff (robpEvalReal (robpSuffix (localMonotonize (suddenRejectROBP M q))
        i.1 (Nat.le_of_lt i.isLt) v)) {⟨0, by omega⟩} ≤
    (1152 * U) ^ ((k' : ℝ) / 2) *
      ((if v ∈ activeSet then τ else 0) +
       robpReachProb (localMonotonize (suddenRejectROBP M q)) i.1 (Nat.le_of_lt i.isLt) v *
         fourierCoeff (robpEvalReal (robpSuffix (localMonotonize (suddenRejectROBP M q))
           i.1 (Nat.le_of_lt i.isLt) v)) {⟨0, by omega⟩}) := by
  let B' := suddenRejectROBP M q
  let B'' := localMonotonize B'
  by_cases hact : v ∈ activeSet
  · set μv := robpReachProb B' i.1 (Nat.le_of_lt i.isLt) v with hμv
    have hμv_eq'' : μv = robpReachProb B'' i.1 (Nat.le_of_lt i.isLt) v :=
      (localMonotonize_reachProb_eq B' i.1 (Nat.le_of_lt i.isLt) v).symm
    have hsuf_nonneg := localMonotonize_suffix_level1_nonneg B' i v
    have hsuf_le1 : fourierCoeff (robpEvalReal (robpSuffix B'' i.1 (Nat.le_of_lt i.isLt) v))
        {⟨0, by omega⟩} ≤ 1 :=
      le_trans (le_abs_self _) (abs_fourierCoeff_le_one (fun z => abs_boolToReal_le_one _) _)
    have hμv0 : 0 ≤ μv := robpProbReal_nonneg _
    rcases hμv0.eq_or_lt with hzero | hμv_pos
    · have hL0 := fourierL1Level_eq_zero_of_prob_zero
        (robpEval (robpPrefix B' i.1 (Nat.le_of_lt i.isLt) v)) hzero.symm k'
      change fourierL1Level (fun x => boolToReal (robpEval (robpPrefix B' i.1 (Nat.le_of_lt i.isLt) v) x)) k' * _ ≤ _
      rw [hL0, zero_mul]
      refine mul_nonneg (by positivity) (add_nonneg ?_ (mul_nonneg (robpProbReal_nonneg _) hsuf_nonneg))
      simp [hact, hτ_pos.le]
    · have h22 := lpv22_lemma22_scaled hk'_pos
        (robpEval (robpPrefix B' i.1 (Nat.le_of_lt i.isLt) v)) hμv_pos
      dsimp only at h22
      have hi_le_n : (i.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt i.isLt
      have hlog_v0 : 0 ≤ Real.log (2 / μv ^ ((k' : ℝ)⁻¹)) := by
        have hp : 0 < μv ^ ((k' : ℝ)⁻¹) := Real.rpow_pos_of_pos hμv_pos _
        have hle : μv ^ ((k' : ℝ)⁻¹) ≤ 1 :=
          Real.rpow_le_one hμv_pos.le (robpProbReal_le_one _) (by positivity)
        exact Real.log_nonneg ((one_le_div hp).mpr (by linarith))
      have h22' : fourierL1Level (robpEvalReal (robpPrefix B' i.1 (Nat.le_of_lt i.isLt) v)) k' ≤
          (36 * ((n : ℝ) / (k' : ℝ))) ^ ((k' : ℝ) / 2) *
          (μv * (Real.log (2 / μv ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2)) := by
        have hbase_le : 36 * ((i.1 : ℝ) / (k' : ℝ)) * Real.log (2 / μv ^ ((k' : ℝ)⁻¹)) ≤
            36 * ((n : ℝ) / (k' : ℝ)) * Real.log (2 / μv ^ ((k' : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi_le_n (by positivity))
              (by norm_num)) hlog_v0
        have hrpow_le := Real.rpow_le_rpow
          (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg i.1) (Nat.cast_nonneg k'))) hlog_v0)
          hbase_le (show (0 : ℝ) ≤ (k' : ℝ) / 2 by positivity)
        calc fourierL1Level (robpEvalReal (robpPrefix B' i.1 (Nat.le_of_lt i.isLt) v)) k'
            ≤ μv * (36 * ((i.1 : ℝ) / (k' : ℝ)) *
                Real.log (2 / μv ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2) := h22
          _ ≤ μv * (36 * ((n : ℝ) / (k' : ℝ)) *
                Real.log (2 / μv ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hrpow_le hμv_pos.le
          _ = (36 * ((n : ℝ) / (k' : ℝ))) ^ ((k' : ℝ) / 2) *
                (μv * (Real.log (2 / μv ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2)) := by
              rw [Real.mul_rpow (by positivity) hlog_v0]; ring
      by_cases hlt : μv < τ
      · have hmono := x_mul_log_rpow_mono hk'_pos (p := (k' : ℝ) / 2)
          (by positivity) le_rfl hμv_pos hlt.le hτ_le_one
        have hL_le : fourierL1Level (robpEvalReal (robpPrefix B' i.1 (Nat.le_of_lt i.isLt) v)) k' ≤
            (1152 * U) ^ ((k' : ℝ) / 2) * τ := by
          calc _ ≤ (36 * ((n : ℝ) / (k' : ℝ))) ^ ((k' : ℝ) / 2) *
                  (τ * (Real.log (2 / τ ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2)) :=
                le_trans h22' (mul_le_mul_of_nonneg_left hmono (by positivity))
            _ = (36 * ((n : ℝ) / (k' : ℝ)) * Real.log (2 / τ ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2) * τ := by
                rw [Real.mul_rpow (by positivity) hlog_τ_pos]; ring
            _ ≤ (1152 * U) ^ ((k' : ℝ) / 2) * τ := mul_le_mul_of_nonneg_right hfactor_le hτ_pos.le
        have hmul := mul_le_mul hL_le hsuf_le1 hsuf_nonneg (by positivity)
        simp only [hact, ↓reduceIte, mul_one] at hmul ⊢
        have h2nonneg : 0 ≤ (1152 * U) ^ ((k' : ℝ) / 2) *
            (robpReachProb B'' i.1 (Nat.le_of_lt i.isLt) v *
              fourierCoeff (robpEvalReal (robpSuffix B'' i.1 (Nat.le_of_lt i.isLt) v))
                {⟨0, by omega⟩}) :=
          mul_nonneg (by positivity) (mul_nonneg (robpProbReal_nonneg _) hsuf_nonneg)
        linarith
      · push Not at hlt
        have hlog_v_le : Real.log (2 / μv ^ ((k' : ℝ)⁻¹)) ≤ Real.log (2 / τ ^ ((k' : ℝ)⁻¹)) := by
          have hpow_le := Real.rpow_le_rpow hτ_pos.le hlt (show (0 : ℝ) ≤ (k' : ℝ)⁻¹ by positivity)
          exact Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hτ_pos _) hpow_le)
        have hL_le : fourierL1Level (robpEvalReal (robpPrefix B' i.1 (Nat.le_of_lt i.isLt) v)) k' ≤
            (1152 * U) ^ ((k' : ℝ) / 2) * robpReachProb B'' i.1 (Nat.le_of_lt i.isLt) v := by
          rw [← hμv_eq'']
          have hpow_le := Real.rpow_le_rpow hlog_v0 hlog_v_le (show (0 : ℝ) ≤ (k' : ℝ) / 2 by positivity)
          calc _ ≤ (36 * ((n : ℝ) / (k' : ℝ))) ^ ((k' : ℝ) / 2) *
                  (μv * (Real.log (2 / τ ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2)) :=
                le_trans h22' (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow_le hμv_pos.le) (by positivity))
            _ = (36 * ((n : ℝ) / (k' : ℝ)) * Real.log (2 / τ ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2) * μv := by
                rw [Real.mul_rpow (by positivity) hlog_τ_pos]; ring
            _ ≤ (1152 * U) ^ ((k' : ℝ) / 2) * μv := mul_le_mul_of_nonneg_right hfactor_le hμv_pos.le
        have hmul := mul_le_mul_of_nonneg_right hL_le hsuf_nonneg
        simp only [hact, ↓reduceIte]
        have hτ_term : 0 ≤ (1152 * U) ^ ((k' : ℝ) / 2) * τ := by positivity
        linarith
  · have hzero := suddenRejectROBP_inactive_term_zero M q i k' v (hinact_all v hact)
    rw [hzero]
    refine mul_nonneg (by positivity) (add_nonneg ?_
      (mul_nonneg (robpProbReal_nonneg _) (localMonotonize_suffix_level1_nonneg B' i v)))
    simp [hact]

private theorem lpv22_thm21_tau_factor_le {n k' s : Nat}
    (hn : 1 ≤ n) (hk'_pos : 1 ≤ k') (hs_pos : 1 ≤ s)
    {μbar M_log q U : ℝ} (hμbar_pos : 0 < μbar) (hμbar_le : μbar ≤ 1)
    (hM_eq : M_log = Real.log (4 * (n : ℝ) * (s : ℝ) / μbar))
    (hM_ge : 1 ≤ M_log) (hM_le_arg : M_log ≤ 4 * (n : ℝ) * (s : ℝ) / μbar)
    (hq_pos : 0 < q) (hsq_eq : (s : ℝ) * q = μbar * Real.sqrt ((k' : ℝ) / ((n : ℝ) * M_log)))
    (hsq_le_μbar : (s : ℝ) * q ≤ μbar)
    (hU_eq : U = ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ)))
    (hnk'_le : (n : ℝ) / (k' : ℝ) ≤ 2 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)))
    (hlog_comp : 1 + M_log / (k' : ℝ) ≤ 4 * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) :
    let τ : ℝ := q * μbar / (n : ℝ)
    0 < τ ∧ τ ≤ 1 ∧ 0 ≤ Real.log (2 / τ ^ ((k' : ℝ)⁻¹)) ∧
    (36 * ((n : ℝ) / (k' : ℝ)) * Real.log (2 / τ ^ ((k' : ℝ)⁻¹))) ^ ((k' : ℝ) / 2) ≤
      (1152 * U) ^ ((k' : ℝ) / 2) := by
  intro τ
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk'_r : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hsq_le_one : (s : ℝ) * q ≤ 1 := le_trans hsq_le_μbar hμbar_le
  have hlog4n_nn : 0 ≤ Real.log (4 * (n : ℝ) / μbar) :=
    Real.log_nonneg (by rw [one_le_div hμbar_pos]; nlinarith)
  have hτ_pos : 0 < τ := by positivity
  have hτ_le_one : τ ≤ 1 := by
    have hq_le : q ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hs_r hq_pos.le]
    rw [div_le_one (by positivity)]; nlinarith
  have hinv_τ : 1 / τ ≤ (4 * (n : ℝ) * (s : ℝ) / μbar) ^ 4 := by
    have h1 := lpv22_thm21_inv_sq_bound hn hk'_pos hs_pos hμbar_pos hM_ge hM_le_arg hsq_eq
    have hq_inv : 1 / q ≤ (4 * (n : ℝ) * (s : ℝ) / μbar) ^ 2 * (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg s)
      have hcancel : 1 / ((s : ℝ) * q) * (s : ℝ) = 1 / q := by
        field_simp [show (s : ℝ) ≠ 0 by positivity, hq_pos.ne']
      rwa [hcancel] at hmul
    have hτ_eq : 1 / τ = (1 / q) * ((n : ℝ) / μbar) := by
      dsimp only [τ]; field_simp [hq_pos.ne', hμbar_pos.ne', show (n : ℝ) ≠ 0 by positivity]
    rw [hτ_eq]
    calc (1 / q) * ((n : ℝ) / μbar)
        ≤ ((4 * (n : ℝ) * (s : ℝ) / μbar) ^ 2 * (s : ℝ)) * ((n : ℝ) / μbar) :=
          mul_le_mul_of_nonneg_right hq_inv (by positivity)
      _ ≤ (4 * (n : ℝ) * (s : ℝ) / μbar) ^ 2 * (4 * (n : ℝ) * (s : ℝ) / μbar) ^ 2 := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [div_pow, show (s : ℝ) * ((n : ℝ) / μbar) = (n : ℝ) * (s : ℝ) / μbar by ring]
          rw [div_le_div_iff₀ hμbar_pos (sq_pos_of_pos hμbar_pos)]
          have : (4 * (n : ℝ) * (s : ℝ)) ^ 2 = 16 * ((n : ℝ) * (s : ℝ)) ^ 2 := by ring
          rw [this]
          have hμ2 : μbar ^ 2 ≤ μbar := by nlinarith
          have hns1 : 1 ≤ (n : ℝ) * (s : ℝ) := by nlinarith
          have hns : (n : ℝ) * (s : ℝ) ≤ 16 * ((n : ℝ) * (s : ℝ)) ^ 2 := by nlinarith
          exact mul_le_mul hns hμ2 (sq_nonneg _) (by positivity)
      _ = (4 * (n : ℝ) * (s : ℝ) / μbar) ^ 4 := by ring
  have hlog_τ : Real.log (2 / τ ^ ((k' : ℝ)⁻¹)) ≤ 4 * (1 + M_log / (k' : ℝ)) := by
    have hp : 0 < τ ^ ((k' : ℝ)⁻¹) := Real.rpow_pos_of_pos hτ_pos _
    rw [Real.log_div (by norm_num) hp.ne', Real.log_rpow hτ_pos]
    have hlog_inv : -Real.log τ ≤ 4 * M_log := by
      have h := Real.log_le_log (by positivity) hinv_τ
      rw [Real.log_div (by norm_num) hτ_pos.ne', Real.log_one, zero_sub, Real.log_pow, ← hM_eq] at h
      push_cast at h; exact h
    have hlog2_lt : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have hterm : -((k' : ℝ)⁻¹ * Real.log τ) ≤ 4 * (M_log / (k' : ℝ)) := by
      have h1 : -((k' : ℝ)⁻¹ * Real.log τ) = (-Real.log τ) / (k' : ℝ) := by ring
      have h2 := div_le_div_of_nonneg_right hlog_inv (show (0 : ℝ) ≤ (k' : ℝ) by positivity)
      rw [show 4 * M_log / (k' : ℝ) = 4 * (M_log / (k' : ℝ)) by ring] at h2
      linarith
    linarith
  have hlog_τ_pos : 0 ≤ Real.log (2 / τ ^ ((k' : ℝ)⁻¹)) := by
    have hp : 0 < τ ^ ((k' : ℝ)⁻¹) := Real.rpow_pos_of_pos hτ_pos _
    have hle : τ ^ ((k' : ℝ)⁻¹) ≤ 1 := Real.rpow_le_one hτ_pos.le hτ_le_one (by positivity)
    exact Real.log_nonneg ((one_le_div hp).mpr (by linarith))
  refine ⟨hτ_pos, hτ_le_one, hlog_τ_pos, ?_⟩
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [hU_eq]
  have hstep1 : 36 * ((n : ℝ) / (k' : ℝ)) * Real.log (2 / τ ^ ((k' : ℝ)⁻¹)) ≤
      36 * (2 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ))) * (4 * (1 + M_log / (k' : ℝ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnk'_le (by norm_num)) hlog_τ hlog_τ_pos (by positivity)
  have hstep2 : 36 * (2 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ))) * (4 * (1 + M_log / (k' : ℝ))) ≤
      36 * (2 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ))) *
        (4 * (4 * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_comp (by norm_num)) (by positivity)
  have hstep3 : 36 * (2 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ))) *
      (4 * (4 * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ)))) =
      1152 * (((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
        (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) := by ring
  linarith

private theorem lpv22_thm21_partB_main {W n k' : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    (hn : 1 ≤ n) (hk'_pos : 1 ≤ k') (hs_pos : 1 ≤ robpAcceptCount M)
    {μbar M_log q U : ℝ} (hμbar_eq : μbar = 1 - robpProbReal M)
    (hμbar_pos : 0 < μbar) (hμbar_le : μbar ≤ 1)
    (hM_eq : M_log = Real.log (4 * (n : ℝ) * (robpAcceptCount M : ℝ) / μbar))
    (hM_ge : 1 ≤ M_log) (hM_le_arg : M_log ≤ 4 * (n : ℝ) * (robpAcceptCount M : ℝ) / μbar)
    (hq_pos : 0 < q) (hsq_eq : (robpAcceptCount M : ℝ) * q = μbar * Real.sqrt ((k' : ℝ) / ((n : ℝ) * M_log)))
    (hsq_le_μbar : (robpAcceptCount M : ℝ) * q ≤ μbar)
    (hU_eq : U = ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ)))
    (hnk'_le : (n : ℝ) / (k' : ℝ) ≤ 2 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)))
    (hlog_comp : 1 + M_log / (k' : ℝ) ≤ 4 * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) :
    fourierL1Level (robpEvalReal (suddenRejectROBP M q)) (k' + 1) ≤
      3 * (robpAcceptCount M : ℝ) * μbar * (1152 * U) ^ ((k' : ℝ) / 2) := by
  let s := robpAcceptCount M
  let B' := suddenRejectROBP M q
  let B'' := localMonotonize B'
  have hreg_B' : IsRegularROBP B' := suddenRejectROBP_isRegularROBP M hreg q
  have hreg_B'' : IsRegularROBP B'' := localMonotonize_isRegularROBP B' hreg_B'
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hlog4n_nn : 0 ≤ Real.log (4 * (n : ℝ) / μbar) :=
    Real.log_nonneg (by rw [one_le_div hμbar_pos]; nlinarith)
  have hU_pos : 0 < U := by rw [hU_eq]; positivity
  let hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  let e := srStateEquiv W n hW
  let τ : ℝ := q * μbar / (n : ℝ)
  obtain ⟨hτ_pos, hτ_le_one, hlog_τ_pos, hfactor_le⟩ :=
    lpv22_thm21_tau_factor_le hn hk'_pos hs_pos hμbar_pos hμbar_le hM_eq hM_ge hM_le_arg hq_pos
      hsq_eq hsq_le_μbar hU_eq hnk'_le hlog_comp
  have hclaim := lpv22_claim19_level_reduction B' k'
  let activeSet (i : Fin n) : Finset (Fin ((n + 1) * W)) :=
    (Finset.univ.filter fun u : Fin W => q < robpReachProb M i.1 (Nat.le_of_lt i.isLt) u).image
      (fun u => e (Sum.inl u))
  have hinact_all : ∀ (i : Fin n) (v : Fin ((n + 1) * W)), v ∉ activeSet i →
      ∀ u : Fin W, e (Sum.inl u) = v → robpReachProb M i.1 (Nat.le_of_lt i.isLt) u ≤ q := by
    intro i v hnot u huv; by_contra hgt
    exact hnot (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, not_le.mp hgt⟩, huv⟩)
  have hterm_le : ∀ (i : Fin n) (v : Fin ((n + 1) * W)),
      fourierL1Level (robpEvalReal (robpPrefix B' i.1 (Nat.le_of_lt i.isLt) v)) k' *
        fourierCoeff (robpEvalReal (robpSuffix B'' i.1 (Nat.le_of_lt i.isLt) v)) {⟨0, by omega⟩} ≤
      (1152 * U) ^ ((k' : ℝ) / 2) *
        ((if v ∈ activeSet i then τ else 0) +
         robpReachProb B'' i.1 (Nat.le_of_lt i.isLt) v *
           fourierCoeff (robpEvalReal (robpSuffix B'' i.1 (Nat.le_of_lt i.isLt) v))
             {⟨0, by omega⟩}) :=
    fun i v => lpv22_thm21_partB_term M hk'_pos hτ_pos hτ_le_one hU_pos hlog_τ_pos hfactor_le
      i (activeSet i) (hinact_all i) v
  have hsum_active : ∑ i : Fin n, ∑ v : Fin ((n + 1) * W),
      (if v ∈ activeSet i then τ else 0) ≤ μbar := by
    have hlayer : ∀ i : Fin n,
        (∑ v : Fin ((n + 1) * W), if v ∈ activeSet i then τ else 0) ≤ μbar / (n : ℝ) := by
      intro i
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (activeSet i).card ≤
          (Finset.univ.filter fun u : Fin W => q < robpReachProb M i.1 (Nat.le_of_lt i.isLt) u).card :=
        Finset.card_image_le
      have hcard_r : ((activeSet i).card : ℝ) * q ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hq_pos.le)
          (active_state_card_mul_q_le_one M i hq_pos)
      dsimp only [τ]
      rw [show ((activeSet i).card : ℝ) * (q * μbar / (n : ℝ)) =
        (((activeSet i).card : ℝ) * q) * (μbar / (n : ℝ)) by ring]
      exact le_trans (mul_le_mul_of_nonneg_right hcard_r (by positivity)) (one_mul _).le
    calc ∑ i : Fin n, ∑ v : Fin ((n + 1) * W), (if v ∈ activeSet i then τ else 0)
        ≤ ∑ _i : Fin n, (μbar / (n : ℝ)) := Finset.sum_le_sum fun i _ => hlayer i
      _ = (n : ℝ) * (μbar / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = μbar := by field_simp [show (n : ℝ) ≠ 0 by positivity]
  have hsum_L1 : ∑ i : Fin n, ∑ v : Fin ((n + 1) * W),
      robpReachProb B'' i.1 (Nat.le_of_lt i.isLt) v *
        fourierCoeff (robpEvalReal (robpSuffix B'' i.1 (Nat.le_of_lt i.isLt) v)) {⟨0, by omega⟩} ≤
      2 * (s : ℝ) * μbar := by
    rw [← localMonotonize_fourierL1Level_one_eq B']
    have h18 := lpv22_lemma18_width_independent B'' hreg_B''
    rw [localMonotonize_acceptCount_eq B', suddenRejectROBP_acceptCount M q,
      localMonotonize_prob_eq B'] at h18
    have hrej : 1 - robpProbReal B' ≤ 2 * μbar := by
      have hdiff_exp : robpProbReal M - robpProbReal B' =
          uniformExpect (fun x => boolToReal (robpEval M x && !robpEval B' x)) := by
        unfold robpProbReal uniformExpect
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun x _ => suddenRejectROBP_evalReal_sub_eq M q x
      have hle := suddenRejectROBP_diff_prob_le M hreg hq_pos.le
      linarith
    calc fourierL1Level (robpEvalReal B'') 1
        ≤ (s : ℝ) * (1 - robpProbReal B') := h18
      _ ≤ (s : ℝ) * (2 * μbar) := mul_le_mul_of_nonneg_left hrej (Nat.cast_nonneg s)
      _ = 2 * (s : ℝ) * μbar := by ring
  calc
    fourierL1Level (robpEvalReal B') (k' + 1)
      ≤ ∑ i : Fin n, ∑ v : Fin ((n + 1) * W),
          (1152 * U) ^ ((k' : ℝ) / 2) *
            ((if v ∈ activeSet i then τ else 0) +
             robpReachProb B'' i.1 (Nat.le_of_lt i.isLt) v *
               fourierCoeff (robpEvalReal (robpSuffix B'' i.1 (Nat.le_of_lt i.isLt) v))
                 {⟨0, by omega⟩}) :=
        le_trans hclaim (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => hterm_le i v)
    _ = (1152 * U) ^ ((k' : ℝ) / 2) *
          ((∑ i : Fin n, ∑ v : Fin ((n + 1) * W), if v ∈ activeSet i then τ else 0) +
           (∑ i : Fin n, ∑ v : Fin ((n + 1) * W),
             robpReachProb B'' i.1 (Nat.le_of_lt i.isLt) v *
               fourierCoeff (robpEvalReal (robpSuffix B'' i.1 (Nat.le_of_lt i.isLt) v))
                 {⟨0, by omega⟩})) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1152 * U) ^ ((k' : ℝ) / 2) * (μbar + 2 * (s : ℝ) * μbar) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum_active hsum_L1) (by positivity)
    _ ≤ (1152 * U) ^ ((k' : ℝ) / 2) * (3 * (s : ℝ) * μbar) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hμbar_pos.le (show (0 : ℝ) ≤ (s : ℝ) - 1 by linarith)])
          (by positivity)
    _ = 3 * (s : ℝ) * μbar * (1152 * U) ^ ((k' : ℝ) / 2) := by ring

/-- **Theorem 21 (`lpv22_theorem21_unbounded_width_fourier`, `LPV '22`):**
For every regular ROBP `M : ROBP W n` with `s = robpAcceptCount M` accepting states, `1 ≤ n`,
`1 ≤ k`, and `μbar = 1 - robpProbReal M > 0`,
`L_{1, k}(M) ≤ s · μbar · (300000 · (n / k) · (1 + log(4 n / μbar) / k))^{(k - 1) / 2}`.
When `μbar = 0`, `M` is constantly `1` so `L_{1, k}(M) = 0`. -/
theorem lpv22_theorem21_unbounded_width_fourier {W n k : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hμbar : 0 < 1 - robpProbReal M) :
    let s := robpAcceptCount M
    let μbar := 1 - robpProbReal M
    fourierL1Level (robpEvalReal M) k ≤
      (s : ℝ) * μbar *
        (lpv22Thm21Const * ((n : ℝ) / (k : ℝ)) *
          (1 + Real.log (4 * (n : ℝ) / μbar) / (k : ℝ))) ^ (((k - 1 : Nat) : ℝ) / 2) := by
  intro s μbar
  have hμbar_pos : 0 < μbar := hμbar
  have hμbar_le : μbar ≤ 1 := by linarith [robpProbReal_nonneg M]
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog4n_ge : 1 ≤ Real.log (4 * (n : ℝ) / μbar) := by
    have h4 : (4 : ℝ) ≤ 4 * (n : ℝ) / μbar := by rw [le_div_iff₀ hμbar_pos]; nlinarith
    have hlog4 : Real.log 4 ≤ Real.log (4 * (n : ℝ) / μbar) := Real.log_le_log (by norm_num) h4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  -- Case 1: `k = 1` (immediately from Lemma 18!).
  rcases eq_or_lt_of_le hk with rfl | hk_gt1
  · simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    exact lpv22_lemma18_width_independent M hreg
  -- Case 2: `s = 0` (`M ≡ 0`).
  by_cases hs0 : s = 0
  · have hprob0 : uniformExpect (fun x => boolToReal (robpEval M x)) = 0 := by
      unfold uniformExpect
      have hall : ∀ x : Fin n → Bool, boolToReal (robpEval M x) = 0 := by
        intro x; unfold robpEval
        have hf : M.acc (robpRunFrom M M.start 0 n (by omega) x) = false := by
          by_contra hne
          have ht := Bool.eq_true_of_not_eq_false hne
          have hpos : 0 < robpAcceptCount M := Finset.card_pos.mpr
            ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
          exact absurd hs0 (Nat.ne_of_gt hpos)
        simp [hf, boolToReal]
      simp [hall]
    have hL0 := fourierL1Level_eq_zero_of_prob_zero (robpEval M) hprob0 k
    unfold robpEvalReal
    rw [hL0, hs0, Nat.cast_zero, zero_mul, zero_mul]
  -- Case 3: `k > n` (`L_{1, k} = 0`).
  by_cases hkn : n < k
  · have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k) = ∅ := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hcard
      have hle : S.card ≤ n := le_trans (Finset.card_le_univ S) (by simp)
      omega
    unfold fourierL1Level; rw [hfilt, Finset.sum_empty]
    unfold lpv22Thm21Const; positivity
  -- Now `k = k' + 1` with `1 ≤ k' < n` and `1 ≤ s`.
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk'_pos : 1 ≤ k' := by omega
  have hk'_lt_n : k' < n := by omega
  have hk'_r : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
  have hk1_sub : ((k' + 1 - 1 : Nat) : ℝ) / 2 = (k' : ℝ) / 2 := by simp
  rw [hk1_sub]
  -- Case 4: `n ≤ s` (directly from Lemma 22 on `1 - M`).
  by_cases hsn : n ≤ s
  · exact lpv22_thm21_case_large_s M hn hk'_pos hsn rfl hμbar_pos hμbar_le
  -- Case 5 (Main case): `1 ≤ k' < n` and `1 ≤ s < n`.
  push Not at hsn
  have hsn_r : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hsn
  let M_log : ℝ := Real.log (4 * (n : ℝ) * (s : ℝ) / μbar)
  have hM_ge : 1 ≤ M_log := by
    have h4 : (4 : ℝ) ≤ 4 * (n : ℝ) * (s : ℝ) / μbar := by rw [le_div_iff₀ hμbar_pos]; nlinarith
    have hlog4 : Real.log 4 ≤ M_log := Real.log_le_log (by norm_num) h4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hM_le_2 : M_log ≤ 2 * Real.log (4 * (n : ℝ) / μbar) := by
    have h1 : 4 * (n : ℝ) * (s : ℝ) / μbar ≤ (4 * (n : ℝ) / μbar) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hμbar_pos (sq_pos_of_pos hμbar_pos)]
      have hsq : (4 * (n : ℝ)) ^ 2 = 16 * (n : ℝ) ^ 2 := by ring
      rw [hsq]
      have hμ2 : μbar ^ 2 ≤ μbar := by nlinarith
      have hns : 4 * (n : ℝ) * (s : ℝ) ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hM_le_arg : M_log ≤ 4 * (n : ℝ) * (s : ℝ) / μbar :=
    le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  let q : ℝ := (μbar / (s : ℝ)) * Real.sqrt ((k' : ℝ) / ((n : ℝ) * M_log))
  have hq_pos : 0 < q := by positivity
  have hsq_eq : (s : ℝ) * q = μbar * Real.sqrt ((k' : ℝ) / ((n : ℝ) * M_log)) := by
    dsimp only [q]; field_simp [show (s : ℝ) ≠ 0 by positivity]
  have hsq_le_μbar : (s : ℝ) * q ≤ μbar := by
    rw [hsq_eq]
    have hfrac : (k' : ℝ) / ((n : ℝ) * M_log) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hkn_r : (k' : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hk'_lt_n
      nlinarith
    have hrt : Real.sqrt ((k' : ℝ) / ((n : ℝ) * M_log)) ≤ 1 :=
      le_trans (Real.sqrt_le_sqrt hfrac) (by norm_num)
    nlinarith
  let U : ℝ := ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
      (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))
  have hU_pos : 0 < U := by positivity
  have hratio_k : ((k' + 1 : Nat) : ℝ) ≤ 2 * (k' : ℝ) := by push_cast; linarith
  have hnk'_le : (n : ℝ) / (k' : ℝ) ≤ 2 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) := by
    rw [div_le_iff₀ (by positivity), show 2 * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) * (k' : ℝ) =
      (n : ℝ) * (2 * (k' : ℝ) / ((k' + 1 : Nat) : ℝ)) by ring]
    have hge1 : 1 ≤ 2 * (k' : ℝ) / ((k' + 1 : Nat) : ℝ) := by
      rw [one_le_div (by positivity)]; exact hratio_k
    nlinarith
  have hlog_comp : 1 + M_log / (k' : ℝ) ≤ 4 * (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ)) := by
    have h1 : M_log / (k' : ℝ) ≤ (2 * Real.log (4 * (n : ℝ) / μbar)) / (k' : ℝ) :=
      div_le_div_of_nonneg_right hM_le_2 (by positivity)
    have h2 : (2 * Real.log (4 * (n : ℝ) / μbar)) / (k' : ℝ) ≤
        4 * (Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ)) := by
      have hdiv_ge : 1 / ((k' + 1 : Nat) : ℝ) * 2 ≥ 1 / (k' : ℝ) := by
        rw [one_div, one_div, ge_iff_le, inv_le_iff_one_le_mul₀ (by positivity)]
        have : ((k' + 1 : Nat) : ℝ)⁻¹ * 2 * (k' : ℝ) = (2 * (k' : ℝ)) / ((k' + 1 : Nat) : ℝ) := by ring
        rw [this, one_le_div (by positivity)]; exact hratio_k
      calc (2 * Real.log (4 * (n : ℝ) / μbar)) / (k' : ℝ)
          = 2 * Real.log (4 * (n : ℝ) / μbar) * (1 / (k' : ℝ)) := by ring
        _ ≤ 2 * Real.log (4 * (n : ℝ) / μbar) * (1 / ((k' + 1 : Nat) : ℝ) * 2) :=
            mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
        _ = 4 * (Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ)) := by ring
    linarith
  have hsplit_B : robpEvalReal M = fun x =>
      boolToReal (robpEval M x && !robpEval (suddenRejectROBP M q) x) +
      robpEvalReal (suddenRejectROBP M q) x := by
    funext x; have h := suddenRejectROBP_evalReal_sub_eq M q x; linarith
  have htri : fourierL1Level (robpEvalReal M) (k' + 1) ≤
      fourierL1Level (fun x => boolToReal (robpEval M x && !robpEval (suddenRejectROBP M q) x)) (k' + 1) +
      fourierL1Level (robpEvalReal (suddenRejectROBP M q)) (k' + 1) := by
    rw [hsplit_B]; exact fourierL1Level_add_le _ _ _
  have hdiff_bound := lpv22_thm21_partA_diff M hreg hn hk'_pos hs_pos hμbar_pos hμbar_le rfl
    hM_ge hM_le_arg hq_pos hsq_eq (le_trans hsq_le_μbar hμbar_le) rfl hlog_comp
  have hB'_bound := lpv22_thm21_partB_main M hreg hn hk'_pos hs_pos rfl hμbar_pos hμbar_le rfl
    hM_ge hM_le_arg hq_pos hsq_eq hsq_le_μbar rfl hnk'_le hlog_comp
  have h15_le : (15 : ℝ) ≤ (225 : ℝ) ^ ((k' : ℝ) / 2) := by
    calc (15 : ℝ) = (225 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (225 : ℝ) = 15 ^ 2 by norm_num, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (225 : ℝ) ^ ((k' : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    fourierL1Level (robpEvalReal M) (k' + 1)
      ≤ 12 * (s : ℝ) * μbar * (1152 * U) ^ ((k' : ℝ) / 2) +
        3 * (s : ℝ) * μbar * (1152 * U) ^ ((k' : ℝ) / 2) :=
        le_trans htri (add_le_add hdiff_bound hB'_bound)
    _ = (s : ℝ) * μbar * (15 * (1152 * U) ^ ((k' : ℝ) / 2)) := by ring
    _ ≤ (s : ℝ) * μbar * ((225 : ℝ) ^ ((k' : ℝ) / 2) * (1152 * U) ^ ((k' : ℝ) / 2)) := by gcongr
    _ = (s : ℝ) * μbar * (259200 * U) ^ ((k' : ℝ) / 2) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        congr 2; ring
    _ ≤ (s : ℝ) * μbar * (lpv22Thm21Const * ((n : ℝ) / ((k' + 1 : Nat) : ℝ)) *
          (1 + Real.log (4 * (n : ℝ) / μbar) / ((k' + 1 : Nat) : ℝ))) ^ ((k' : ℝ) / 2) := by
        unfold lpv22Thm21Const; dsimp only [U]
        rw [← mul_assoc (259200 : ℝ)]
        gcongr; norm_num

/-- **Repaired Sum-Power Inequality (`add_rpow_le_two_rpow_max`):**
For all `a, b ≥ 0` and `p ≥ 0`, `(a + b)^p ≤ 2^p · max (a^p) (b^p)` (repairing the missing
exponent on `2` in `LPV '22` Proof of Theorem 6). -/
theorem add_rpow_le_two_rpow_max {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * max (a ^ p) (b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have h2 : (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by linarith) h1 hp
  rw [Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))] at h2
  refine le_trans h2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact le_max_right _ _
  · rw [max_eq_left hba]; exact le_max_left _ _

/-- **Explicit Counterexample to Missing Exponent on Factor `2` (`lpv22_erratum_f_lpv_2_counterexample`):**
At `k = 5`, `a = b = 1`, `(a + b)^{(k - 1) / 2} = 4 > 2 = 2 · max(a^{(k - 1)/2}, b^{(k - 1)/2})`. -/
theorem lpv22_erratum_f_lpv_2_counterexample :
    (2 : ℝ) * max ((1 : ℝ) ^ (((5 - 1 : Nat) : ℝ) / 2)) ((1 : ℝ) ^ (((5 - 1 : Nat) : ℝ) / 2)) <
      (1 + 1 : ℝ) ^ (((5 - 1 : Nat) : ℝ) / 2) := by
  have hexp : (((5 - 1 : Nat) : ℝ) / 2) = (2 : Nat) := by norm_num
  rw [hexp, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

/-- **Theorem 6 (Unbounded-Width Half, `lpv22_theorem6_unbounded_width`):**
For every regular ROBP `M : ROBP W n` with `s = robpAcceptCount M`, `2 ≤ n`, and `1 ≤ k`,
`L_{1, k}(M) ≤ s · (2400000 · (n · log n / k))^{(k - 1) / 2}`. -/
theorem lpv22_theorem6_unbounded_width {W n k : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    (hn : 2 ≤ n) (hk : 1 ≤ k) :
    fourierL1Level (robpEvalReal M) k ≤
      (robpAcceptCount M : ℝ) *
        (lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ))) ^ (((k - 1 : Nat) : ℝ) / 2) := by
  set μbar := 1 - robpProbReal M with hμbar_def
  have hμbar0 : 0 ≤ μbar := sub_nonneg.mpr (robpProbReal_le_one M)
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rcases hμbar0.eq_or_lt with hzero | hpos
  · -- `μbar = 0`, so `M ≡ 1` and `L_{1, k}(M) = 0`.
    have hneg0 : uniformExpect (fun x => boolToReal (!robpEval M x)) = 0 := by
      have heq : (fun x => boolToReal (!robpEval M x)) = fun x => 1 - robpEvalReal M x := by
        funext x; dsimp [robpEvalReal]; cases robpEval M x <;> norm_num [boolToReal]
      rw [heq]
      have havg : uniformExpect (fun x : Fin n → Bool => 1 - robpEvalReal M x) = μbar := by
        rw [hμbar_def]; unfold robpProbReal uniformExpect
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hp : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hp]
      rw [havg, ← hzero]
    have hL0 := fourierL1Level_eq_zero_of_prob_zero (fun x => !robpEval M x) hneg0 k
    have heq : (fun x => boolToReal (!robpEval M x)) = fun x => 1 - robpEvalReal M x := by
      funext x; dsimp [robpEvalReal]; cases robpEval M x <;> norm_num [boolToReal]
    rw [heq, fourierL1Level_one_sub _ hk] at hL0
    rw [hL0]
    unfold lpv22Thm6Const; positivity
  · have h21 := lpv22_theorem21_unbounded_width_fourier M hreg (by omega) hk hpos
    have hμbar_le : μbar ≤ 1 := by rw [hμbar_def]; linarith [robpProbReal_nonneg M]
    set p : ℝ := ((k - 1 : Nat) : ℝ) / 2 with hp_def
    have hp0 : 0 ≤ p := by positivity
    have hpk : p ≤ (k : ℝ) / 2 := by
      rw [hp_def]
      have : ((k - 1 : Nat) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    -- Decompose `1 + log(4n/μbar)/k ≤ (4 log n) + log(2 / μbar^{1/k})`.
    have hsplit : 1 + Real.log (4 * (n : ℝ) / μbar) / (k : ℝ) ≤
        (4 * Real.log (n : ℝ)) + Real.log (2 / μbar ^ ((k : ℝ)⁻¹)) := by
      have hpow_pos : 0 < μbar ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hpos _
      rw [Real.log_div (by norm_num) hpow_pos.ne', Real.log_rpow hpos,
        Real.log_div (by positivity) hpos.ne', Real.log_mul (by norm_num) (by positivity)]
      have hlog4 : Real.log 4 ≤ 2 * Real.log (n : ℝ) := by
        have h1 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        have h2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_r
        linarith
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hdiv_le : (Real.log 4 + Real.log (n : ℝ)) / (k : ℝ) ≤ 3 * Real.log (n : ℝ) := by
        calc (Real.log 4 + Real.log (n : ℝ)) / (k : ℝ)
            ≤ Real.log 4 + Real.log (n : ℝ) := div_le_self (by positivity) hk_r
          _ ≤ 3 * Real.log (n : ℝ) := by linarith
      have h1_le : (1 : ℝ) ≤ Real.log (n : ℝ) + Real.log 2 := by
        have h2 := Real.log_two_gt_d9
        have hn2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_r
        linarith
      have hrew : (Real.log 4 + Real.log (n : ℝ) - Real.log μbar) / (k : ℝ) =
          (Real.log 4 + Real.log (n : ℝ)) / (k : ℝ) - (k : ℝ)⁻¹ * Real.log μbar := by ring
      rw [hrew]; linarith
    have hlog_μ0 : 0 ≤ Real.log (2 / μbar ^ ((k : ℝ)⁻¹)) := by
      have hp : 0 < μbar ^ ((k : ℝ)⁻¹) := Real.rpow_pos_of_pos hpos _
      have hle : μbar ^ ((k : ℝ)⁻¹) ≤ 1 := Real.rpow_le_one hpos.le hμbar_le (by positivity)
      exact Real.log_nonneg ((one_le_div hp).mpr (by linarith))
    -- Apply repaired `add_rpow_le_two_rpow_max` (`[F-LPV-2]`) + monotonicity at `μbar ≤ 1`.
    have hlog4n_nn : 0 ≤ Real.log (4 * (n : ℝ) / μbar) := by
      apply Real.log_nonneg
      rw [one_le_div hpos]; nlinarith
    have hμbar_elim : μbar * (1 + Real.log (4 * (n : ℝ) / μbar) / (k : ℝ)) ^ p ≤
        (8 * Real.log (n : ℝ)) ^ p := by
      have h1 := Real.rpow_le_rpow (by positivity) hsplit hp0
      have h2 := add_rpow_le_two_rpow_max (by positivity : (0 : ℝ) ≤ 4 * Real.log (n : ℝ))
        hlog_μ0 hp0
      have hbranch1 : μbar * (4 * Real.log (n : ℝ)) ^ p ≤ (4 * Real.log (n : ℝ)) ^ p :=
        le_trans (mul_le_mul_of_nonneg_right hμbar_le (by positivity)) (one_mul _).le
      have hbranch2 : μbar * (Real.log (2 / μbar ^ ((k : ℝ)⁻¹))) ^ p ≤ (4 * Real.log (n : ℝ)) ^ p := by
        have hm := x_mul_log_rpow_mono hk hp0 hpk hpos hμbar_le le_rfl
        simp only [Real.one_rpow, div_one, one_mul] at hm
        have hlog2_le : Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
          have := Real.log_le_log (by norm_num) hn_r; linarith
        exact le_trans hm (Real.rpow_le_rpow (Real.log_nonneg (by norm_num)) hlog2_le hp0)
      have hmax_le : μbar * max ((4 * Real.log (n : ℝ)) ^ p) ((Real.log (2 / μbar ^ ((k : ℝ)⁻¹))) ^ p) ≤
          (4 * Real.log (n : ℝ)) ^ p := by
        rw [mul_max_of_nonneg _ _ hpos.le]
        exact max_le hbranch1 hbranch2
      calc
        μbar * (1 + Real.log (4 * (n : ℝ) / μbar) / (k : ℝ)) ^ p
          ≤ μbar * ((2 : ℝ) ^ p * max ((4 * Real.log (n : ℝ)) ^ p)
              ((Real.log (2 / μbar ^ ((k : ℝ)⁻¹))) ^ p)) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) hpos.le
        _ = (2 : ℝ) ^ p * (μbar * max ((4 * Real.log (n : ℝ)) ^ p)
              ((Real.log (2 / μbar ^ ((k : ℝ)⁻¹))) ^ p)) := by ring
        _ ≤ (2 : ℝ) ^ p * (4 * Real.log (n : ℝ)) ^ p :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ = (8 * Real.log (n : ℝ)) ^ p := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            congr 1; ring
    have hsplit_21 :
        (lpv22Thm21Const * ((n : ℝ) / (k : ℝ)) *
          (1 + Real.log (4 * (n : ℝ) / μbar) / (k : ℝ))) ^ p =
        (lpv22Thm21Const * ((n : ℝ) / (k : ℝ))) ^ p *
          (1 + Real.log (4 * (n : ℝ) / μbar) / (k : ℝ)) ^ p :=
      Real.mul_rpow (by unfold lpv22Thm21Const; positivity) (by positivity)
    have hcoeff_nn : 0 ≤ (robpAcceptCount M : ℝ) * (lpv22Thm21Const * ((n : ℝ) / (k : ℝ))) ^ p := by
      unfold lpv22Thm21Const; positivity
    calc
      fourierL1Level (robpEvalReal M) k
        ≤ (robpAcceptCount M : ℝ) * (lpv22Thm21Const * ((n : ℝ) / (k : ℝ))) ^ p *
            (μbar * (1 + Real.log (4 * (n : ℝ) / μbar) / (k : ℝ)) ^ p) := by
          dsimp only at h21
          rw [← hμbar_def, hsplit_21] at h21
          linarith
      _ ≤ (robpAcceptCount M : ℝ) * (lpv22Thm21Const * ((n : ℝ) / (k : ℝ))) ^ p *
            (8 * Real.log (n : ℝ)) ^ p :=
          mul_le_mul_of_nonneg_left hμbar_elim hcoeff_nn
      _ = (robpAcceptCount M : ℝ) *
            (lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ))) ^ p := by
          rw [mul_assoc, ← Real.mul_rpow (by unfold lpv22Thm21Const; positivity) (by positivity)]
          congr 2; unfold lpv22Thm21Const lpv22Thm6Const; ring

/-- **Theorem 6 (`lpv22_theorem6_dual_fourier_growth`, Main Dual Bound of `LPV '22`):**
For every regular ROBP `M : ROBP W n` with `s = robpAcceptCount M` accepting states, `2 ≤ n`, and
`1 ≤ k`,
`L_{1, k}(M) ≤ min (Pr[M(U_n) = 1] · (W - 1)^k) (s · (2400000 · (n · log n / k))^{(k - 1) / 2})`. -/
theorem lpv22_theorem6_dual_fourier_growth {W n k : Nat} (M : ROBP W n) (hreg : IsRegularROBP M)
    (hn : 2 ≤ n) (hk : 1 ≤ k) :
    fourierL1Level (robpEvalReal M) k ≤
      min (robpProbReal M * ((W - 1 : Nat) : ℝ) ^ k)
          ((robpAcceptCount M : ℝ) *
            (lpv22Thm6Const * ((n : ℝ) * Real.log (n : ℝ) / (k : ℝ))) ^
              (((k - 1 : Nat) : ℝ) / 2)) :=
  le_min (lpv22_theorem20_bounded_width_fourier M hreg k)
    (lpv22_theorem6_unbounded_width M hreg hn hk)

end Theorems21And6

/-! ## Section 4: Proposition 7 Tightness (`BIJLSV '21` Thm 24) & Lucas Mod-2 Periodicity -/

section Proposition7AndLucas

/-- Homogeneous degree-`k` elementary symmetric character polynomial `e_k(x) = ∑_{|S| = k} χ_S(x)`. -/
def elemSymmChar (n k : Nat) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k), fourierChar S x

/-- Exact second moment `𝔼[e_k^2] = C(n, k)` by character orthogonality. -/
theorem elemSymmChar_sq_expect (n k : Nat) :
    uniformExpect (fun x => elemSymmChar n k x ^ 2) = (n.choose k : ℝ) := by
  let L := (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card = k
  have h1 : ∀ x : Fin n → Bool, elemSymmChar n k x ^ 2 =
      ∑ S ∈ L, ∑ T ∈ L, fourierChar S x * fourierChar T x := by
    intro x; unfold elemSymmChar
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => Finset.mul_sum _ _ _
  simp_rw [h1]
  unfold uniformExpect
  rw [Finset.sum_comm, Finset.mul_sum]
  have hinner : ∀ S ∈ L,
      (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
        ∑ x : Fin n → Bool, ∑ T ∈ L, fourierChar S x * fourierChar T x = 1 := by
    intro S hS
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_eq_single S]
    · have h := fourierChar_orthog S S
      simp only [↓reduceIte] at h
      exact h
    · intro T _ hTS
      have h := fourierChar_orthog S T
      simp only [hTS.symm, ↓reduceIte] at h
      exact h
    · intro hm; exact absurd hS hm
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_filter_card_eq_choose n k

/-- **Hypercontractive Fourth-Moment Bound (`elemSymmChar_fourth_expect_le`):**
Directly from live `GKKRWHypercontractivityKKLCore.hypercontractive_bonami_beckner` (`m = 2`,
`ρ = 1 / √3`), `𝔼[e_k^4] ≤ 9^k · C(n, k)^2`. -/
theorem elemSymmChar_fourth_expect_le (n k : Nat) :
    uniformExpect (fun x => elemSymmChar n k x ^ 4) ≤ (9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2 := by
  let c : (Fin n → Bool) → ℝ := fun s => if wt s = k then 1 else 0
  let ρ : ℝ := (Real.sqrt 3)⁻¹
  have hρ_sq : ρ ^ 2 = (3 : ℝ)⁻¹ := by
    dsimp only [ρ]; rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hρm : ρ ^ 2 * (2 * (2 : Nat) - 1 : ℝ) ≤ 1 := by
    rw [hρ_sq]; norm_num
  have hbb := hypercontractive_bonami_beckner 2 (by decide) ρ hρm n c
  -- Relate `noiseEval ρ c x` to `ρ^k * elemSymmChar n k x`.
  have hnoise : ∀ x : Fin n → Bool, noiseEval ρ c x = ρ ^ k * elemSymmChar n k x := by
    intro x
    unfold noiseEval elemSymmChar
    rw [Finset.mul_sum]
    have hsum_c : (∑ s : Fin n → Bool, ρ ^ wt s * c s * chi s x) =
        ∑ s ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun s => wt s = k),
          ρ ^ k * chi s x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [c]
      split_ifs with hwt
      · rw [hwt, mul_one]
      · ring
    rw [hsum_c]
    refine (Finset.sum_bij (fun S _ => finsetToVec S) ?_ ?_ ?_ ?_).symm
    · intro S hS
      have hc : S.card = k := (Finset.mem_filter.mp hS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [wt_finsetToVec, hc]⟩
    · intro S₁ _ S₂ _ h; exact (finsetVecEquiv n).injective h
    · intro s hs
      have hw : wt s = k := (Finset.mem_filter.mp hs).2
      refine ⟨vecToFinset s, ?_, (finsetVecEquiv n).apply_symm_apply s⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← wt_finsetToVec, show finsetToVec (vecToFinset s) = s from
          (finsetVecEquiv n).apply_symm_apply s, hw]⟩
    · intro S _; rw [chi_finsetToVec_eq_fourierChar]
  have hcsq : ∑ s : Fin n → Bool, c s ^ 2 = (n.choose k : ℝ) := by
    have h1 : (∑ s : Fin n → Bool, c s ^ 2) =
        ((Finset.univ : Finset (Fin n → Bool)).filter (fun s => wt s = k)).card := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [c]; split_ifs <;> norm_num
    rw [h1]
    have hcard : ((Finset.univ : Finset (Fin n → Bool)).filter (fun s => wt s = k)).card =
        ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)).card := by
      refine (Finset.card_bij (fun S _ => finsetToVec S) ?_ ?_ ?_).symm
      · intro S hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [wt_finsetToVec, (Finset.mem_filter.mp hS).2]⟩
      · intro S₁ _ S₂ _ h; exact (finsetVecEquiv n).injective h
      · intro s hs
        refine ⟨vecToFinset s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← wt_finsetToVec, show finsetToVec (vecToFinset s) = s from
            (finsetVecEquiv n).apply_symm_apply s, (Finset.mem_filter.mp hs).2]⟩,
          (finsetVecEquiv n).apply_symm_apply s⟩
    rw [hcard, card_filter_card_eq_choose]
  simp_rw [hnoise, mul_pow, ← Finset.mul_sum] at hbb
  rw [hcsq] at hbb
  have hρ4 : (ρ ^ k) ^ (2 * 2) = ((9 : ℝ) ^ k)⁻¹ := by
    calc (ρ ^ k) ^ (2 * 2) = ((ρ ^ 2) ^ 2) ^ k := by ring
      _ = (((3 : ℝ)⁻¹) ^ 2) ^ k := by rw [hρ_sq]
      _ = ((9 : ℝ)⁻¹) ^ k := by norm_num
      _ = ((9 : ℝ) ^ k)⁻¹ := inv_pow _ k
  rw [hρ4] at hbb
  unfold uniformExpect
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp [Fintype.card_fun]
  rw [hcard]
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ k := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbb h9pos.le) (inv_nonneg.mpr h2pos.le)
  have hL : ((2 : ℝ) ^ n)⁻¹ * ((9 : ℝ) ^ k * (((9 : ℝ) ^ k)⁻¹ * ∑ x : Fin n → Bool, elemSymmChar n k x ^ 4)) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, elemSymmChar n k x ^ 4 := by
    field_simp [h9pos.ne']
  have hR : ((2 : ℝ) ^ n)⁻¹ * ((9 : ℝ) ^ k * ((2 : ℝ) ^ n * (n.choose k : ℝ) ^ 2)) =
      (9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2 := by
    field_simp [h2pos.ne']
  linarith

/-- **Reverse-Hölder `(L₁ vs. L₂)` Lower Bound (`elemSymmChar_abs_expect_ge`, O'Donnell Thm 9.22):**
`3^{-k} · √C(n, k) ≤ 𝔼[|e_k|]`, proved by double Cauchy–Schwarz from `elemSymmChar_fourth_expect_le`. -/
theorem elemSymmChar_abs_expect_ge (n k : Nat) :
    ((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ) ≤
      uniformExpect (fun x => |elemSymmChar n k x|) := by
  let N : ℝ := (Fintype.card (Fin n → Bool) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  -- Double Cauchy–Schwarz: `(𝔼[f^2])^3 ≤ (𝔼[|f|])^2 · 𝔼[f^4]`.
  have hCS_pair : ∀ (a b : (Fin n → Bool) → ℝ),
      (uniformExpect (fun x => a x * b x)) ^ 2 ≤
        uniformExpect (fun x => a x ^ 2) * uniformExpect (fun x => b x ^ 2) := by
    intro a b
    unfold uniformExpect
    have hsum : (∑ x : Fin n → Bool, a x * b x) ^ 2 ≤
        (∑ x : Fin n → Bool, a x ^ 2) * (∑ x : Fin n → Bool, b x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (N⁻¹))
    calc (N⁻¹ * ∑ x, a x * b x) ^ 2 = N⁻¹ ^ 2 * (∑ x, a x * b x) ^ 2 := by ring
      _ ≤ N⁻¹ ^ 2 * ((∑ x, a x ^ 2) * (∑ x, b x ^ 2)) := hmul
      _ = (N⁻¹ * ∑ x, a x ^ 2) * (N⁻¹ * ∑ x, b x ^ 2) := by ring
  let f := elemSymmChar n k
  have h1 : (uniformExpect (fun x => f x ^ 2)) ^ 2 ≤
      uniformExpect (fun x => |f x|) * uniformExpect (fun x => |f x| ^ 3) := by
    have h := hCS_pair (fun x => Real.sqrt |f x|) (fun x => Real.sqrt |f x| * |f x|)
    have hlhs : (fun x => Real.sqrt |f x| * (Real.sqrt |f x| * |f x|)) = fun x => f x ^ 2 := by
      funext x
      have hsq : Real.sqrt |f x| * Real.sqrt |f x| = |f x| := Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |f x| * (Real.sqrt |f x| * |f x|)
          = (Real.sqrt |f x| * Real.sqrt |f x|) * |f x| := by ring
        _ = |f x| * |f x| := by rw [hsq]
        _ = f x ^ 2 := by rw [← sq, sq_abs]
    have hr1 : (fun x => Real.sqrt |f x| ^ 2) = fun x => |f x| := by
      funext x; exact Real.sq_sqrt (abs_nonneg _)
    have hr2 : (fun x => (Real.sqrt |f x| * |f x|) ^ 2) = fun x => |f x| ^ 3 := by
      funext x; rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    rwa [hlhs, hr1, hr2] at h
  have h2 : (uniformExpect (fun x => |f x| ^ 3)) ^ 2 ≤
      uniformExpect (fun x => f x ^ 2) * uniformExpect (fun x => f x ^ 4) := by
    have h := hCS_pair (fun x => |f x|) (fun x => f x ^ 2)
    have hlhs : (fun x => |f x| * f x ^ 2) = fun x => |f x| ^ 3 := by
      funext x; rw [← sq_abs (f x)]; ring
    have hr1 : (fun x => |f x| ^ 2) = fun x => f x ^ 2 := by funext x; exact sq_abs _
    have hr2 : (fun x => (f x ^ 2) ^ 2) = fun x => f x ^ 4 := by funext x; ring
    rwa [hlhs, hr1, hr2] at h
  have hE1_nonneg : 0 ≤ uniformExpect (fun x => |f x|) := by
    have h0 : uniformExpect (fun _ : Fin n → Bool => (0 : ℝ)) = 0 := uniformExpect_const 0
    rw [← h0]; exact uniformExpect_mono fun x => abs_nonneg _
  have hE2_eq : uniformExpect (fun x => f x ^ 2) = (n.choose k : ℝ) := elemSymmChar_sq_expect n k
  have hE4_le : uniformExpect (fun x => f x ^ 4) ≤ (9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2 :=
    elemSymmChar_fourth_expect_le n k
  by_cases hC0 : n.choose k = 0
  · simp only [hC0, Nat.cast_zero, Real.sqrt_zero, mul_zero]; exact hE1_nonneg
  · have hCpos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
    have hE2_pow4 : (uniformExpect (fun x => f x ^ 2)) ^ 4 ≤
        (uniformExpect (fun x => |f x|)) ^ 2 *
          (uniformExpect (fun x => f x ^ 2) * uniformExpect (fun x => f x ^ 4)) := by
      calc (uniformExpect (fun x => f x ^ 2)) ^ 4
          = ((uniformExpect (fun x => f x ^ 2)) ^ 2) ^ 2 := by ring
        _ ≤ (uniformExpect (fun x => |f x|) * uniformExpect (fun x => |f x| ^ 3)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = (uniformExpect (fun x => |f x|)) ^ 2 * (uniformExpect (fun x => |f x| ^ 3)) ^ 2 := by ring
        _ ≤ (uniformExpect (fun x => |f x|)) ^ 2 *
              (uniformExpect (fun x => f x ^ 2) * uniformExpect (fun x => f x ^ 4)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    rw [hE2_eq] at hE2_pow4
    have hE3 : (n.choose k : ℝ) ^ 3 ≤
        (uniformExpect (fun x => |f x|)) ^ 2 * ((9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2) := by
      have hstep : (n.choose k : ℝ) ^ 4 ≤
          (uniformExpect (fun x => |f x|)) ^ 2 * ((n.choose k : ℝ) * ((9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2)) :=
        le_trans hE2_pow4 (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hE4_le hCpos.le) (sq_nonneg _))
      nlinarith [pow_pos hCpos 2]
    have hsq_lb : (((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ)) ^ 2 ≤
        (uniformExpect (fun x => |f x|)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCpos.le, inv_pow, ← pow_mul, show 3 ^ (k * 2) = (9 : ℝ) ^ k by
        rw [mul_comm, pow_mul]; norm_num]
      have hdiv := div_le_div_of_nonneg_right hE3 (show (0 : ℝ) ≤ (9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2 by positivity)
      have h9ne : (9 : ℝ) ^ k ≠ 0 := by positivity
      have hCne : (n.choose k : ℝ) ≠ 0 := hCpos.ne'
      have hL : (n.choose k : ℝ) ^ 3 / ((9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2) =
          ((9 : ℝ) ^ k)⁻¹ * (n.choose k : ℝ) := by field_simp [h9ne, hCne]
      have hR : (uniformExpect (fun x => |f x|)) ^ 2 * ((9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2) /
          ((9 : ℝ) ^ k * (n.choose k : ℝ) ^ 2) = (uniformExpect (fun x => |f x|)) ^ 2 := by
        field_simp [h9ne, hCne]
      linarith
    have hrt := Real.sqrt_le_sqrt hsq_lb
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hE1_nonneg] at hrt

/-- `e_k(x)` depends only on the Hamming weight `wt x` of `x : Fin n → Bool`. -/
theorem elemSymmChar_eq_of_wt_eq {n k : Nat} {x y : Fin n → Bool} (hwt : wt x = wt y) :
    elemSymmChar n k x = elemSymmChar n k y := by
  -- Any two Boolean vectors of equal Hamming weight are related by a coordinate permutation.
  let Sx := Finset.univ.filter fun i : Fin n => x i = true
  let Sy := Finset.univ.filter fun i : Fin n => y i = true
  have hcard : Sx.card = Sy.card := by
    have hx : Sx.card = wt x := by unfold Sx wt; simp [Finset.sum_boole]
    have hy : Sy.card = wt y := by unfold Sy wt; simp [Finset.sum_boole]
    omega
  have hcard_c : (Finset.univ \ Sx).card = (Finset.univ \ Sy).card := by
    simp [Finset.card_sdiff, Finset.inter_univ, hcard]
  let e1 := Finset.equivOfCardEq hcard
  let e2 := Finset.equivOfCardEq hcard_c
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i =>
        if h : i ∈ Sx then (e1 ⟨i, h⟩).1
        else (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).1
      invFun := fun j =>
        if h : j ∈ Sy then (e1.symm ⟨j, h⟩).1
        else (e2.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩).1
      left_inv := fun i => by
        by_cases h : i ∈ Sx
        · simp only [h, ↓reduceDIte, (e1 ⟨i, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnot : (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).1 ∉ Sy :=
            (Finset.mem_sdiff.mp (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).2).2
          simp only [h, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun j => by
        by_cases h : j ∈ Sy
        · simp only [h, ↓reduceDIte, (e1.symm ⟨j, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnot : (e2.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩).1 ∉ Sx :=
            (Finset.mem_sdiff.mp (e2.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩⟩).2).2
          simp only [h, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have hy_eq : ∀ i : Fin n, y (π i) = x i := by
    intro i
    by_cases h : i ∈ Sx
    · have hx : x i = true := (Finset.mem_filter.mp h).2
      have hπ : π i ∈ Sy := by simp only [π, Equiv.coe_fn_mk, h, ↓reduceDIte]; exact (e1 ⟨i, h⟩).2
      rw [hx, (Finset.mem_filter.mp hπ).2]
    · have hx : x i = false := Bool.eq_false_iff.mpr fun ht => h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩)
      have hπ : π i ∉ Sy := by
        simp only [π, Equiv.coe_fn_mk, h, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (e2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩).2).2
      have hy : y (π i) = false := Bool.eq_false_iff.mpr fun ht => hπ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      rw [hx, hy]
  unfold elemSymmChar
  refine Finset.sum_bij (fun S _ => S.map π.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.card_map, (Finset.mem_filter.mp hS).2]⟩
  · intro S₁ _ S₂ _ h; exact Finset.map_injective _ h
  · intro T hT
    refine ⟨T.map π.symm.toEmbedding, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.card_map, (Finset.mem_filter.mp hT).2]⟩
    · ext j
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
      · intro hj; exact ⟨π.symm j, ⟨j, hj, rfl⟩, π.apply_symm_apply j⟩
  · intro S _
    unfold fourierChar
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hy_eq i]

/-- State-permutation counter ROBP of width `W` (`1 ≤ W`) tracking Hamming weight `wt x mod W`. -/
def modCounterPermROBP (W n : Nat) (hW : 1 ≤ W) (acc : Fin W → Bool) : ROBP W n where
  start := ⟨0, by omega⟩
  step := fun _ u b => if b then ⟨(u.1 + 1) % W, Nat.mod_lt _ (by omega)⟩ else u
  acc := acc

/-- `modCounterPermROBP W n hW acc` is a state-permutation ROBP. -/
theorem modCounterPermROBP_isStatePermROBP (W n : Nat) (hW : 1 ≤ W) (acc : Fin W → Bool) :
    IsStatePermROBP (modCounterPermROBP W n hW acc) := by
  intro _ b
  cases b with
  | false => dsimp [modCounterPermROBP]; exact Function.bijective_id
  | true =>
      dsimp [modCounterPermROBP]
      refine ⟨fun u₁ u₂ h => ?_, fun v => ?_⟩
      · have hval : (u₁.1 + 1) % W = (u₂.1 + 1) % W := congrArg Fin.val h
        apply Fin.ext
        by_cases h1 : u₁.1 + 1 < W <;> by_cases h2 : u₂.1 + 1 < W
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
        · have heq2 : u₂.1 + 1 = W := by omega
          rw [Nat.mod_eq_of_lt h1, heq2, Nat.mod_self] at hval; omega
        · have heq1 : u₁.1 + 1 = W := by omega
          rw [heq1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
        · omega
      · refine ⟨⟨(v.1 + W - 1) % W, Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
        dsimp only
        by_cases hv : v.1 = 0
        · rw [hv, zero_add, Nat.mod_eq_of_lt (by omega : W - 1 < W)]
          have : W - 1 + 1 = W := by omega
          rw [this, Nat.mod_self]
        · have hmod : (v.1 + W - 1) % W = v.1 - 1 := by
            have : v.1 + W - 1 = (v.1 - 1) + W := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have : v.1 - 1 + 1 = v.1 := by omega
          rw [this, Nat.mod_eq_of_lt v.isLt]

/-- Exact state value of `modCounterPermROBP W n hW acc`: equals `wt x % W`. -/
theorem modCounterPermROBP_run_val (W n : Nat) (hW : 1 ≤ W) (acc : Fin W → Bool) :
    ∀ (m : Nat) (hm : 0 + m ≤ n) (bits : Fin m → Bool),
      (robpRunFrom (modCounterPermROBP W n hW acc) ⟨0, by omega⟩ 0 m hm bits).1 =
        wt bits % W := by
  intro m
  induction m with
  | zero => intro _ _; simp [robpRunFrom, wt]
  | succ m ih =>
      intro hm bits
      have hih := ih (by omega) (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      set r := robpRunFrom (modCounterPermROBP W n hW acc) ⟨0, by omega⟩ 0 m (by omega)
        (fun i => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) with hr
      have hstep : robpRunFrom (modCounterPermROBP W n hW acc) ⟨0, by omega⟩ 0 (m + 1) hm bits =
          (modCounterPermROBP W n hW acc).step ⟨0 + m, by omega⟩ r (bits ⟨m, Nat.lt_succ_self m⟩) := rfl
      rw [hstep]
      have hwt_split : wt bits = wt (fun i : Fin m => bits ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) +
          (if bits ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) := by
        unfold wt; rw [Fin.sum_univ_castSucc]; rfl
      rw [hwt_split]
      cases hb : bits ⟨m, Nat.lt_succ_self m⟩
      · dsimp [modCounterPermROBP]; simp [hih]
      · dsimp [modCounterPermROBP]; simp only [↓reduceIte, hih, Nat.mod_add_mod]

/-- Exact evaluation of `modCounterPermROBP W n hW acc`. -/
theorem modCounterPermROBP_eval (W n : Nat) (hW : 1 ≤ W) (acc : Fin W → Bool) (x : Fin n → Bool) :
    robpEval (modCounterPermROBP W n hW acc) x = acc ⟨wt x % W, Nat.mod_lt _ (by omega)⟩ := by
  unfold robpEval
  dsimp only [modCounterPermROBP]
  congr 1
  exact Fin.ext (modCounterPermROBP_run_val W n hW acc n (by omega) x)

/-- Symmetrized value `ẽ_k(w)` of `elemSymmChar n k` at Hamming weight `w ≤ n`. -/
def symmElemVal (n k w : Nat) : ℝ :=
  elemSymmChar n k (fun i => decide (i.1 < w))

/-- `elemSymmChar n k x = symmElemVal n k (wt x)`. -/
theorem elemSymmChar_eq_symmElemVal (n k : Nat) (x : Fin n → Bool) :
    elemSymmChar n k x = symmElemVal n k (wt x) := by
  apply elemSymmChar_eq_of_wt_eq
  have hwt_le : wt x ≤ n := by
    unfold wt
    calc ∑ i : Fin n, (if x i then 1 else 0) ≤ ∑ _i : Fin n, 1 :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> omega
      _ = n := by simp
  have hfilt : (Finset.univ.filter fun i : Fin n => i.1 < wt x).card = wt x := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (wt x))))
      (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_).trans (by simp)
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := wt x)) h)
    · intro j _
      exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  have hwt_rhs : wt (fun i : Fin n => decide (i.1 < wt x)) =
      (Finset.univ.filter fun i : Fin n => i.1 < wt x).card := by
    unfold wt; simp [Finset.sum_boole]
  rw [hwt_rhs, hfilt]

/-- **BIJLSV '21 Theorem 24 (`bijlsv21_theorem24_symm_periodic_lb`):**
For all `1 ≤ k ≤ n` and `m = 4 * (Nat.sqrt (k * n) + Nat.sqrt n + 1)`, there exists a width-`2m`
state-permutation counter ROBP `B` (`modCounterPermROBP (2 * m) n`) whose signed level-`k` Fourier
sum satisfies `∑_{|S| = k} B̂(S) ≥ (1 / 4) · 3^{-k} · √C(n, k)`. -/
theorem bijlsv21_theorem24_symm_periodic_lb {n k : Nat} (hk : 1 ≤ k) (hkn : k ≤ n) :
    let m := 4 * (Nat.sqrt (k * n) + Nat.sqrt n + 1)
    ∃ acc : Fin (2 * m) → Bool,
      let B := modCounterPermROBP (2 * m) n (by omega) acc
      (1 / 4 : ℝ) * ((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ) ≤
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
          fourierCoeff (robpEvalReal B) S := by
  intro m
  have hm_ge4 : 4 ≤ m := by dsimp only [m]; omega
  -- For each residue `r ∈ Fin (2 * m)`, choose the unique integer `z_r ∈ [n/2 - m, n/2 + m)`
  -- congruent to `r (mod 2m)` and set `acc r = true` iff `0 ≤ symmElemVal n k z_r`.
  let base : ℤ := (n / 2 : Nat) - (m : ℤ)
  let liftInt (r : Fin (2 * m)) : ℤ := base + (((r.1 : ℤ) - base) % (2 * (m : ℤ)))
  let acc : Fin (2 * m) → Bool := fun r => decide (0 ≤ symmElemVal n k (liftInt r).toNat)
  refine ⟨acc, ?_⟩
  let B := modCounterPermROBP (2 * m) n (by omega) acc
  -- Check that on the central band `|2 * wt x - n| < 2 * m`, `liftInt (wt x % 2m) = wt x`.
  have hagree : ∀ x : Fin n → Bool, |(∑ i : Fin n, boolSign (x i))| ≤ (m : ℝ) →
      (2 * robpEvalReal B x - 1) * elemSymmChar n k x = |elemSymmChar n k x| := by
    intro x hband
    -- Relate `∑ i, boolSign (x i)` to `n - 2 * wt x`.
    have hsum_sign : ∑ i : Fin n, boolSign (x i) = (n : ℝ) - 2 * (wt x : ℝ) := by
      unfold wt
      rw [Nat.cast_sum]
      have hn_sum : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      rw [hn_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> norm_num [boolSign]
    rw [hsum_sign] at hband
    have hlo : base ≤ (wt x : ℤ) := by
      have h1 : (n : ℝ) - 2 * (wt x : ℝ) ≤ (m : ℝ) := (abs_le.mp hband).2
      have h2 : (n : ℤ) - 2 * (wt x : ℤ) ≤ (m : ℤ) := by exact_mod_cast h1
      dsimp only [base]; omega
    have hhi : (wt x : ℤ) < base + 2 * (m : ℤ) := by
      have h1 : -(m : ℝ) ≤ (n : ℝ) - 2 * (wt x : ℝ) := (abs_le.mp hband).1
      have h2 : -(m : ℤ) ≤ (n : ℤ) - 2 * (wt x : ℤ) := by exact_mod_cast h1
      dsimp only [base]; omega
    have hlift : liftInt ⟨wt x % (2 * m), Nat.mod_lt _ (by omega)⟩ = (wt x : ℤ) := by
      dsimp only [liftInt]
      have hmod1 : (((wt x % (2 * m) : Nat) : ℤ) - base) % (2 * (m : ℤ)) =
          ((wt x : ℤ) - base) % (2 * (m : ℤ)) := by
        have hcast : ((wt x % (2 * m) : Nat) : ℤ) = (wt x : ℤ) % (2 * (m : ℤ)) := by
          push_cast; rfl
        rw [hcast, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      rw [hmod1, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    have hev : robpEval B x = decide (0 ≤ elemSymmChar n k x) := by
      rw [modCounterPermROBP_eval]
      dsimp only [acc]
      rw [hlift, Int.toNat_natCast, elemSymmChar_eq_symmElemVal]
    unfold robpEvalReal
    rw [hev]
    by_cases h0 : 0 ≤ elemSymmChar n k x
    · simp only [h0, decide_true, boolToReal, ↓reduceIte, abs_of_nonneg h0]; ring
    · simp only [h0, decide_false, boolToReal, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_sub,
        neg_one_mul]
      exact (abs_of_neg (not_le.mp h0)).symm
  -- Signed level-`k` sum of `2 B - 1` equals `𝔼[(2B - 1) · e_k]`.
  have hM_eq : 2 * (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
        fourierCoeff (robpEvalReal B) S) =
      uniformExpect (fun x => (2 * robpEvalReal B x - 1) * elemSymmChar n k x) := by
    let L := (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card = k
    have hne : ∀ S ∈ L, S ≠ ∅ := by
      intro S hS hempty; subst hempty
      have hc := (Finset.mem_filter.mp hS).2; simp at hc; omega
    have hcoeff : ∀ S ∈ L, 2 * fourierCoeff (robpEvalReal B) S =
        fourierCoeff (fun x => 2 * robpEvalReal B x - 1) S := by
      intro S hS
      rw [fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_const_eq_zero 1 (hne S hS), sub_zero]
    rw [Finset.mul_sum, Finset.sum_congr rfl hcoeff]
    unfold fourierCoeff elemSymmChar uniformExpect
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  -- Split `𝔼[(2B - 1) · e_k] = 𝔼[|e_k|] - 𝔼[|e_k| - (2B - 1) e_k]`.
  let bad (x : Fin n → Bool) : Prop := (m : ℝ) < |∑ i : Fin n, boolSign (x i)|
  have herr_point : ∀ x : Fin n → Bool,
      |elemSymmChar n k x| - (2 * robpEvalReal B x - 1) * elemSymmChar n k x ≤
        (if bad x then (2 : ℝ) else 0) * |elemSymmChar n k x| := by
    intro x
    by_cases hb : bad x
    · simp only [hb, ↓reduceIte]
      have habs : |(2 * robpEvalReal B x - 1) * elemSymmChar n k x| ≤ |elemSymmChar n k x| := by
        rw [abs_mul]
        have h2b : |2 * robpEvalReal B x - 1| = 1 := by
          unfold robpEvalReal; cases robpEval B x <;> norm_num [boolToReal]
        rw [h2b, one_mul]
      linarith [neg_abs_le ((2 * robpEvalReal B x - 1) * elemSymmChar n k x)]
    · simp only [hb, ↓reduceIte, zero_mul]
      rw [hagree x (not_lt.mp hb), sub_self]
  -- Bound the tail error by Cauchy–Schwarz + live `symm_hoeffding_tail`.
  have herr_cs : uniformExpect (fun x => (if bad x then (2 : ℝ) else 0) * |elemSymmChar n k x|) ≤
      2 * Real.sqrt (uniformExpect (fun x => if bad x then (1 : ℝ) else 0)) *
        Real.sqrt (n.choose k : ℝ) := by
    have hCS : (uniformExpect (fun x => (if bad x then (1 : ℝ) else 0) * |elemSymmChar n k x|)) ^ 2 ≤
        uniformExpect (fun x => (if bad x then (1 : ℝ) else 0) ^ 2) *
        uniformExpect (fun x => |elemSymmChar n k x| ^ 2) := by
      unfold uniformExpect
      have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x : Fin n → Bool => if bad x then (1 : ℝ) else 0)
        (fun x : Fin n → Bool => |elemSymmChar n k x|)
      let N : ℝ := (Fintype.card (Fin n → Bool) : ℝ)
      have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg N⁻¹)
      calc (N⁻¹ * ∑ x, (if bad x then (1 : ℝ) else 0) * |elemSymmChar n k x|) ^ 2
          = N⁻¹ ^ 2 * (∑ x, (if bad x then (1 : ℝ) else 0) * |elemSymmChar n k x|) ^ 2 := by ring
        _ ≤ N⁻¹ ^ 2 * ((∑ x, (if bad x then (1 : ℝ) else 0) ^ 2) *
              (∑ x, |elemSymmChar n k x| ^ 2)) := hmul
        _ = (N⁻¹ * ∑ x, (if bad x then (1 : ℝ) else 0) ^ 2) *
              (N⁻¹ * ∑ x, |elemSymmChar n k x| ^ 2) := by ring
    have hsq1 : (fun x : Fin n → Bool => (if bad x then (1 : ℝ) else 0) ^ 2) =
        fun x => if bad x then (1 : ℝ) else 0 := by
      funext x; split_ifs <;> norm_num
    have hsq2 : (fun x : Fin n → Bool => |elemSymmChar n k x| ^ 2) =
        fun x => elemSymmChar n k x ^ 2 := by
      funext x; exact sq_abs _
    rw [hsq1, hsq2, elemSymmChar_sq_expect] at hCS
    have h0exp : uniformExpect (fun _ : Fin n → Bool => (0 : ℝ)) = 0 := uniformExpect_const 0
    have hE1_nn : 0 ≤ uniformExpect (fun x => (if bad x then (1 : ℝ) else 0) * |elemSymmChar n k x|) :=
      calc (0 : ℝ) = uniformExpect (fun _ : Fin n → Bool => (0 : ℝ)) := h0exp.symm
        _ ≤ _ := uniformExpect_mono fun x => mul_nonneg (by split_ifs <;> norm_num) (abs_nonneg _)
    have hbad_nn : 0 ≤ uniformExpect (fun x => if bad x then (1 : ℝ) else 0) :=
      calc (0 : ℝ) = uniformExpect (fun _ : Fin n → Bool => (0 : ℝ)) := h0exp.symm
        _ ≤ _ := uniformExpect_mono fun x => by split_ifs <;> norm_num
    have hrt := Real.sqrt_le_sqrt hCS
    rw [Real.sqrt_sq hE1_nn, Real.sqrt_mul hbad_nn] at hrt
    have h2eq : uniformExpect (fun x => (if bad x then (2 : ℝ) else 0) * |elemSymmChar n k x|) =
        2 * uniformExpect (fun x => (if bad x then (1 : ℝ) else 0) * |elemSymmChar n k x|) := by
      unfold uniformExpect
      have hterm : ∀ x : Fin n → Bool,
          (if bad x then (2 : ℝ) else 0) * |elemSymmChar n k x| =
            2 * ((if bad x then (1 : ℝ) else 0) * |elemSymmChar n k x|) := by
        intro x; split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
    linarith
  -- Apply live `ForrelationQuantumQueryCore.symm_hoeffding_tail` to bound `Pr[bad x]`.
  have hhoeff : uniformExpect (fun x : Fin n → Bool => if bad x then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(m : ℝ) ^ 2 / (2 * (n : ℝ))) := by
    have h := symm_hoeffding_tail (Ω := Bool) (m := n) (by omega)
      Bool.not Bool.not_not (fun _ b => boolSign b)
      (fun _ b => boolSign_not b) (B := 1) (by norm_num) (fun _ b => by simp [abs_boolSign])
      (a := (m : ℝ)) (by positivity)
    simpa [bad] using h
  -- Show `m^2 / (2n) ≥ 8 * k + 8`, so `2 * √(2 * exp(-(8k+8))) ≤ (1/2) * 3^{-k}`.
  have hm_sq : 16 * (k + 1) * n ≤ m ^ 2 := by
    have hsq_kn : k * n < (Nat.sqrt (k * n) + 1) * (Nat.sqrt (k * n) + 1) := Nat.lt_succ_sqrt (k * n)
    have hsq_n : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hsum_sq : (k + 1) * n ≤ (Nat.sqrt (k * n) + Nat.sqrt n + 1) ^ 2 := by
      nlinarith [Nat.zero_le (Nat.sqrt (k * n)), Nat.zero_le (Nat.sqrt n)]
    have hm_def : m = 4 * (Nat.sqrt (k * n) + Nat.sqrt n + 1) := rfl
    rw [hm_def]
    nlinarith
  have htail_small : 2 * Real.sqrt (uniformExpect (fun x => if bad x then (1 : ℝ) else 0)) ≤
      (1 / 2 : ℝ) * ((3 : ℝ) ^ k)⁻¹ := by
    have hexp_le : -(m : ℝ) ^ 2 / (2 * (n : ℝ)) ≤ -(8 * (k : ℝ) + 8) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hm_r : 16 * ((k : ℝ) + 1) * (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hm_sq
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hprob_le : uniformExpect (fun x => if bad x then (1 : ℝ) else 0) ≤
        2 * Real.exp (-(8 * (k : ℝ) + 8)) :=
      le_trans hhoeff (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
    -- Compare `2 * exp(-(8k + 8)) ≤ (1 / 16) * (9 ^ k)⁻¹`.
    have he_gt_2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp8 : (32 : ℝ) ≤ Real.exp 8 := by
      calc (32 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he_gt_2 8
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp8k : (9 : ℝ) ^ k ≤ Real.exp (8 * (k : ℝ)) := by
      have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith
      calc (9 : ℝ) ^ k ≤ (Real.exp 8) ^ k := pow_le_pow_left₀ (by norm_num) h9 k
        _ = Real.exp (8 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hprob_le2 : uniformExpect (fun x => if bad x then (1 : ℝ) else 0) ≤
        ((1 / 4 : ℝ) * ((3 : ℝ) ^ k)⁻¹) ^ 2 := by
      have hprod_ge : 32 * (9 : ℝ) ^ k ≤ Real.exp (8 * (k : ℝ) + 8) := by
        rw [Real.exp_add]
        nlinarith [Real.exp_pos (8 * (k : ℝ)), Real.exp_pos 8]
      have hinv : Real.exp (-(8 * (k : ℝ) + 8)) ≤ (32 * (9 : ℝ) ^ k)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) hprod_ge
      have hsq_eq : ((1 / 4 : ℝ) * ((3 : ℝ) ^ k)⁻¹) ^ 2 = (16 * (9 : ℝ) ^ k)⁻¹ := by
        rw [mul_pow, inv_pow, ← pow_mul, show (3 : ℝ) ^ (k * 2) = (9 : ℝ) ^ k by
          rw [mul_comm, pow_mul]; norm_num]
        ring
      rw [hsq_eq]
      calc uniformExpect (fun x => if bad x then (1 : ℝ) else 0)
          ≤ 2 * Real.exp (-(8 * (k : ℝ) + 8)) := hprob_le
        _ ≤ 2 * (32 * (9 : ℝ) ^ k)⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = (16 * (9 : ℝ) ^ k)⁻¹ := by ring
    have hrt := Real.sqrt_le_sqrt hprob_le2
    rw [Real.sqrt_sq (by positivity)] at hrt
    linarith
  have hmain : uniformExpect (fun x => |elemSymmChar n k x|) -
      uniformExpect (fun x => (2 * robpEvalReal B x - 1) * elemSymmChar n k x) ≤
      (1 / 2 : ℝ) * ((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ) := by
    have hdiff : uniformExpect (fun x => |elemSymmChar n k x|) -
        uniformExpect (fun x => (2 * robpEvalReal B x - 1) * elemSymmChar n k x) =
        uniformExpect (fun x => |elemSymmChar n k x| - (2 * robpEvalReal B x - 1) * elemSymmChar n k x) := by
      unfold uniformExpect; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff]
    calc _ ≤ uniformExpect (fun x => (if bad x then (2 : ℝ) else 0) * |elemSymmChar n k x|) :=
          uniformExpect_mono herr_point
      _ ≤ 2 * Real.sqrt (uniformExpect (fun x => if bad x then (1 : ℝ) else 0)) *
            Real.sqrt (n.choose k : ℝ) := herr_cs
      _ ≤ (1 / 2 : ℝ) * ((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ) :=
          mul_le_mul_of_nonneg_right htail_small (Real.sqrt_nonneg _)
  have hlb := elemSymmChar_abs_expect_ge n k
  linarith

/-- Exact `s`-subset averaging lemma: given `f : α → ℝ` on a finite set `U` with `1 ≤ s ≤ U.card`,
there exists `A ⊆ U` of cardinality `s` with `(s / U.card) · ∑_{v ∈ U} f v ≤ ∑_{v ∈ A} f v`. -/
theorem exists_subset_sum_ge_avg {α : Type} [DecidableEq α] (U : Finset α) (f : α → ℝ)
    {s : Nat} (hs1 : 1 ≤ s) (hsU : s ≤ U.card) :
    ∃ A ⊆ U, A.card = s ∧ ((s : ℝ) / (U.card : ℝ)) * (∑ v ∈ U, f v) ≤ ∑ v ∈ A, f v := by
  let P := U.powersetCard s
  have hP_pos : 0 < P.card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hsU
  -- Double counting: `∑_{A ∈ P} ∑_{v ∈ A} f v = C(U.card - 1, s - 1) * ∑_{v ∈ U} f v`.
  have hdouble : ∑ A ∈ P, ∑ v ∈ A, f v = ((U.card - 1).choose (s - 1) : ℝ) * ∑ v ∈ U, f v := by
    have h1 : ∑ A ∈ P, ∑ v ∈ A, f v =
        ∑ v ∈ U, ∑ A ∈ P, if v ∈ A then f v else 0 := by
      have hrew : ∀ A ∈ P, ∑ v ∈ A, f v = ∑ v ∈ U, if v ∈ A then f v else 0 := by
        intro A hA
        have hsub : A ⊆ U := (Finset.mem_powersetCard.mp hA).1
        rw [← Finset.sum_filter]
        congr 1; ext v; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hcard_v : (P.filter fun A => v ∈ A).card = (U.card - 1).choose (s - 1) := by
      have hbij : (P.filter fun A => v ∈ A).card = ((U.erase v).powersetCard (s - 1)).card := by
        refine Finset.card_bij (fun A _ => A.erase v) ?_ ?_ ?_
        · intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hAP, hvA⟩
          rcases Finset.mem_powersetCard.mp hAP with ⟨hAU, hAc⟩
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v hAU, ?_⟩
          rw [Finset.card_erase_of_mem hvA, hAc]
        · intro A₁ hA₁ A₂ hA₂ heq
          have hv1 : v ∈ A₁ := (Finset.mem_filter.mp hA₁).2
          have hv2 : v ∈ A₂ := (Finset.mem_filter.mp hA₂).2
          rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
        · intro B hB
          rcases Finset.mem_powersetCard.mp hB with ⟨hBU, hBc⟩
          have hvB : v ∉ B := fun hm => (Finset.mem_erase.mp (hBU hm)).1 rfl
          refine ⟨insert v B, ?_, Finset.erase_insert hvB⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self v B⟩
          · exact Finset.insert_subset hv (le_trans hBU (Finset.erase_subset v U))
          · rw [Finset.card_insert_of_notMem hvB, hBc]; omega
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_v]
  -- By pigeonhole, some `A ∈ P` achieves at least the average.
  by_contra hno
  push Not at hno
  have hlt : ∑ A ∈ P, ∑ v ∈ A, f v <
      ∑ _A ∈ P, ((s : ℝ) / (U.card : ℝ)) * (∑ v ∈ U, f v) :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hP_pos) fun A hA =>
      hno A (Finset.mem_powersetCard.mp hA).1 (Finset.mem_powersetCard.mp hA).2
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hdouble] at hlt
  have hid : U.card * (U.card - 1).choose (s - 1) = s * U.card.choose s := by
    have h1 := Nat.add_one_mul_choose_eq (U.card - 1) (s - 1)
    have hU1 : U.card - 1 + 1 = U.card := by omega
    have hs1' : s - 1 + 1 = s := by omega
    rw [hU1, hs1'] at h1
    linarith
  have hid_r : (U.card : ℝ) * ((U.card - 1).choose (s - 1) : ℝ) =
      (s : ℝ) * (U.card.choose s : ℝ) := by exact_mod_cast hid
  have hU_ne : (U.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : U.card ≠ 0)
  have hratio : ((U.card - 1).choose (s - 1) : ℝ) = (U.card.choose s : ℝ) * ((s : ℝ) / (U.card : ℝ)) := by
    field_simp [hU_ne]; linarith
  rw [hratio] at hlt
  linarith

/-- **Proposition 7 (`lpv22_proposition7_tightness`, `LPV '22`):**
For all `1 ≤ k ≤ n` and `1 ≤ s ≤ 4 * (Nat.sqrt (k * n) + Nat.sqrt n + 1)`, there exists a
state-permutation ROBP `B : ROBP (2 * m) n` of width `2 * m = Θ(√(k n))` with exactly `s`
accept states such that
`L_{1, k}(B) ≥ (s / (2 m)) · (1 / 4) · 3^{-k} · √C(n, k) = Ω_k(1) · s · n^{(k - 1) / 2}`. -/
theorem lpv22_proposition7_tightness {n k s : Nat} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs1 : 1 ≤ s) (hsm : s ≤ 4 * (Nat.sqrt (k * n) + Nat.sqrt n + 1)) :
    let m := 4 * (Nat.sqrt (k * n) + Nat.sqrt n + 1)
    ∃ B : ROBP (2 * m) n,
      IsStatePermROBP B ∧
      robpAcceptCount B = s ∧
      ((s : ℝ) / (2 * (m : ℝ))) * ((1 / 4 : ℝ) * ((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ)) ≤
        fourierL1Level (robpEvalReal B) k := by
  intro m
  obtain ⟨acc, hlb⟩ := bijlsv21_theorem24_symm_periodic_lb hk hkn
  let B0 := modCounterPermROBP (2 * m) n (by omega) acc
  let S_pos := Finset.univ.filter fun v : Fin (2 * m) => acc v = true
  let S_neg := Finset.univ.filter fun v : Fin (2 * m) => acc v = false
  let L := (Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card = k
  let g (v : Fin (2 * m)) : ℝ := ∑ S ∈ L, fourierCoeff (robpEvalReal (robpPrefix B0 n le_rfl v)) S
  -- Linearity of `M_k` over accepting states.
  have hMk_sum : ∀ A : Finset (Fin (2 * m)),
      (∑ S ∈ L, fourierCoeff (robpEvalReal (robpWithAcc B0 (fun v => decide (v ∈ A)))) S) =
        ∑ v ∈ A, g v := by
    intro A
    let BA := robpWithAcc B0 (fun v => decide (v ∈ A))
    have hfun : robpEvalReal BA = fun x => ∑ v ∈ A, robpEvalReal (robpPrefix B0 n le_rfl v) x := by
      funext x
      rw [robpEvalReal_eq_sum_accept_prefix BA x]
      have hfilt : (Finset.univ.filter fun s : Fin (2 * m) => BA.acc s = true) = A := by
        ext s; simp [BA, robpWithAcc]
      rw [hfilt]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold robpEvalReal
      rw [robpEval_robpPrefix, robpEval_robpPrefix]
      dsimp only [BA]
      rw [robpRunFrom_robpWithAcc]
      rfl
    have hcoeff : ∀ S : Finset (Fin n),
        fourierCoeff (robpEvalReal BA) S =
          ∑ v ∈ A, fourierCoeff (robpEvalReal (robpPrefix B0 n le_rfl v)) S := by
      intro S
      rw [hfun]
      unfold fourierCoeff uniformExpect
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
    change ∑ S ∈ L, fourierCoeff (robpEvalReal BA) S = _
    simp_rw [hcoeff]
    rw [Finset.sum_comm]
  have hSpos_eq : ∑ v ∈ S_pos, g v = ∑ S ∈ L, fourierCoeff (robpEvalReal B0) S := by
    have h := hMk_sum S_pos
    have heval : robpEvalReal (robpWithAcc B0 (fun v => decide (v ∈ S_pos))) = robpEvalReal B0 := by
      funext x; unfold robpEvalReal robpEval; rw [robpRunFrom_robpWithAcc]
      dsimp [robpWithAcc, S_pos, B0, modCounterPermROBP]; simp
    rw [heval] at h
    exact h.symm
  have htotal0 : ∑ v : Fin (2 * m), g v = 0 := by
    have h1 : ∑ v ∈ (Finset.univ : Finset (Fin (2 * m))), g v =
        ∑ S ∈ L, fourierCoeff (robpEvalReal (robpWithAcc B0 (fun _ => true))) S := by
      have h := hMk_sum Finset.univ
      simpa using h.symm
    rw [h1]
    refine Finset.sum_eq_zero fun S hS => ?_
    have hne : S ≠ ∅ := by
      intro hempty; subst hempty
      have hc := (Finset.mem_filter.mp hS).2; simp at hc; omega
    have hconst : robpEvalReal (robpWithAcc B0 (fun _ => true)) = fun _ => (1 : ℝ) := by
      funext x; simp [robpEvalReal, robpEval, robpWithAcc, boolToReal]
    rw [hconst]
    exact fourierCoeff_const_eq_zero 1 hne
  have hSneg_eq : ∑ v ∈ S_neg, (-g v) = ∑ S ∈ L, fourierCoeff (robpEvalReal B0) S := by
    have hdisj : Disjoint S_pos S_neg := by
      rw [Finset.disjoint_filter]; intro v _ h1 h2; rw [h1] at h2; cases h2
    have hunion : S_pos ∪ S_neg = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S_pos, S_neg]
      cases acc v <;> simp
    have hsum := Finset.sum_union hdisj (f := g)
    rw [hunion, htotal0, hSpos_eq] at hsum
    rw [Finset.sum_neg_distrib]
    linarith
  have hcards : S_pos.card + S_neg.card = 2 * m := by
    have hdisj : Disjoint S_pos S_neg := by
      rw [Finset.disjoint_filter]; intro v _ h1 h2; rw [h1] at h2; cases h2
    have hunion : S_pos ∪ S_neg = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S_pos, S_neg]
      cases acc v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- Pick whichever of `S_pos` or `S_neg` has cardinality `≥ m ≥ s`.
  by_cases hpos_big : m ≤ S_pos.card
  · obtain ⟨A, hAsub, hAcard, hAsum⟩ := exists_subset_sum_ge_avg S_pos g hs1 (le_trans hsm hpos_big)
    let BA := robpWithAcc B0 (fun v => decide (v ∈ A))
    refine ⟨BA, isStatePermROBP_robpWithAcc (modCounterPermROBP_isStatePermROBP _ _ _ _) _, ?_, ?_⟩
    · unfold robpAcceptCount BA robpWithAcc; dsimp only
      have hf : (Finset.univ.filter fun v : Fin (2 * m) => decide (v ∈ A) = true) = A := by
        ext v; simp
      rw [hf, hAcard]
    · have hU_le : (S_pos.card : ℝ) ≤ 2 * (m : ℝ) := by
        have : S_pos.card ≤ 2 * m := by omega
        exact_mod_cast this
      have hU_pos : (0 : ℝ) < (S_pos.card : ℝ) := by exact_mod_cast (by omega : 0 < S_pos.card)
      have hL1_ge : ∑ v ∈ A, g v ≤ fourierL1Level (robpEvalReal BA) k := by
        rw [← hMk_sum A]
        exact Finset.sum_le_sum fun S _ => le_abs_self _
      have hsum_pos : 0 ≤ ∑ v ∈ S_pos, g v := by rw [hSpos_eq]; exact le_trans (by positivity) hlb
      calc
        ((s : ℝ) / (2 * (m : ℝ))) * ((1 / 4 : ℝ) * ((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ))
          ≤ ((s : ℝ) / (S_pos.card : ℝ)) * (∑ v ∈ S_pos, g v) := by
            apply mul_le_mul
            · exact div_le_div_of_nonneg_left (Nat.cast_nonneg s) hU_pos hU_le
            · rwa [hSpos_eq]
            · positivity
            · positivity
        _ ≤ ∑ v ∈ A, g v := hAsum
        _ ≤ fourierL1Level (robpEvalReal BA) k := hL1_ge
  · have hneg_big : m ≤ S_neg.card := by omega
    obtain ⟨A, hAsub, hAcard, hAsum⟩ :=
      exists_subset_sum_ge_avg S_neg (fun v => -g v) hs1 (le_trans hsm hneg_big)
    let BA := robpWithAcc B0 (fun v => decide (v ∈ A))
    refine ⟨BA, isStatePermROBP_robpWithAcc (modCounterPermROBP_isStatePermROBP _ _ _ _) _, ?_, ?_⟩
    · unfold robpAcceptCount BA robpWithAcc; dsimp only
      have hf : (Finset.univ.filter fun v : Fin (2 * m) => decide (v ∈ A) = true) = A := by
        ext v; simp
      rw [hf, hAcard]
    · have hU_le : (S_neg.card : ℝ) ≤ 2 * (m : ℝ) := by
        have : S_neg.card ≤ 2 * m := by omega
        exact_mod_cast this
      have hU_pos : (0 : ℝ) < (S_neg.card : ℝ) := by exact_mod_cast (by omega : 0 < S_neg.card)
      have hL1_ge : ∑ v ∈ A, (-g v) ≤ fourierL1Level (robpEvalReal BA) k := by
        rw [Finset.sum_neg_distrib, ← hMk_sum A]
        have h1 : -(∑ S ∈ L, fourierCoeff (robpEvalReal BA) S) ≤
            |∑ S ∈ L, fourierCoeff (robpEvalReal BA) S| := neg_le_abs _
        exact le_trans h1 (Finset.abs_sum_le_sum_abs _ _)
      calc
        ((s : ℝ) / (2 * (m : ℝ))) * ((1 / 4 : ℝ) * ((3 : ℝ) ^ k)⁻¹ * Real.sqrt (n.choose k : ℝ))
          ≤ ((s : ℝ) / (S_neg.card : ℝ)) * (∑ v ∈ S_neg, (-g v)) := by
            apply mul_le_mul
            · exact div_le_div_of_nonneg_left (Nat.cast_nonneg s) hU_pos hU_le
            · rwa [hSneg_eq]
            · positivity
            · positivity
        _ ≤ ∑ v ∈ A, (-g v) := hAsum
        _ ≤ fourierL1Level (robpEvalReal BA) k := hL1_ge

/-- Lucas's theorem modulo `2` (`choose_two_mul_mod_two`): exact base-`2` digit factorization of
binomial coefficients modulo `2`. -/
theorem choose_two_mul_mod_two :
    ∀ a b : Nat,
      (2 * a).choose (2 * b) % 2 = a.choose b % 2 ∧
      (2 * a).choose (2 * b + 1) % 2 = 0 ∧
      (2 * a + 1).choose (2 * b) % 2 = a.choose b % 2 ∧
      (2 * a + 1).choose (2 * b + 1) % 2 = a.choose b % 2 := by
  intro a
  induction a with
  | zero =>
      intro b
      cases b with
      | zero => decide
      | succ b =>
          simp [Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (b + 1)),
            Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * (b + 1)),
            Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * (b + 1) + 1)]
  | succ a ih =>
      intro b
      have h1 : (2 * (a + 1)).choose (2 * b) % 2 = (a + 1).choose b % 2 := by
        cases b with
        | zero => simp
        | succ b =>
            have h0 := (ih b)
            have h1' := (ih (b + 1))
            have hpas : (2 * (a + 1)).choose (2 * (b + 1)) =
                (2 * a).choose (2 * b) + 2 * (2 * a).choose (2 * b + 1) +
                (2 * a).choose (2 * (b + 1)) := by
              rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega,
                show 2 * (b + 1) = (2 * b + 1) + 1 by omega, Nat.choose_succ_succ,
                Nat.choose_succ_succ (2 * a) (2 * b), Nat.choose_succ_succ (2 * a) (2 * b + 1)]
              ring
            rw [hpas, Nat.choose_succ_succ]
            simp only [Nat.succ_eq_add_one] at *
            omega
      have h2 : (2 * (a + 1)).choose (2 * b + 1) % 2 = 0 := by
        have h0 := ih b
        have hpas : (2 * (a + 1)).choose (2 * b + 1) =
            (2 * a + 1).choose (2 * b) + (2 * a + 1).choose (2 * b + 1) := by
          rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, Nat.choose_succ_succ]
        rw [hpas]; omega
      have h3 : (2 * (a + 1) + 1).choose (2 * b) % 2 = (a + 1).choose b % 2 := by
        cases b with
        | zero => simp
        | succ b =>
            have h2' : (2 * (a + 1)).choose (2 * b + 1) % 2 = 0 := by
              have h0 := ih b
              have hpas : (2 * (a + 1)).choose (2 * b + 1) =
                  (2 * a + 1).choose (2 * b) + (2 * a + 1).choose (2 * b + 1) := by
                rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, Nat.choose_succ_succ]
              rw [hpas]; omega
            rw [show 2 * (b + 1) = (2 * b + 1) + 1 by omega, Nat.choose_succ_succ]
            simp only [Nat.succ_eq_add_one] at *
            rw [show 2 * b + 1 + 1 = 2 * (b + 1) by omega]
            omega
      have h4 : (2 * (a + 1) + 1).choose (2 * b + 1) % 2 = (a + 1).choose b % 2 := by
        rw [Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one] at *
        omega
      exact ⟨h1, h2, h3, h4⟩

/-- **Lucas Mod-2 Periodicity (`choose_mod_two_periodic`):**
For every `r : Nat`, every `j < 2^r`, and every `w : Nat`,
`C(w, j) % 2 = C(w % 2^r, j) % 2`. -/
theorem choose_mod_two_periodic :
    ∀ (r w j : Nat), j < 2 ^ r → w.choose j % 2 = (w % 2 ^ r).choose j % 2 := by
  intro r
  induction r with
  | zero =>
      intro w j hj
      have hj0 : j = 0 := by omega
      subst hj0; simp
  | succ r ih =>
      intro w j hj
      have hjdiv : j / 2 < 2 ^ r := by
        rw [pow_succ'] at hj; omega
      have hstep : ∀ u : Nat, u.choose j % 2 =
          if j % 2 = 1 ∧ u % 2 = 0 then 0 else (u / 2).choose (j / 2) % 2 := by
        intro u
        have huc := choose_two_mul_mod_two (u / 2) (j / 2)
        have hu : u = 2 * (u / 2) + u % 2 := (Nat.div_add_mod u 2).symm
        have hj' : j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
        rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
          rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
        · rw [hu0] at hu; rw [hj0] at hj'; simp only [add_zero] at hu hj'
          rw [hu0, hj0]; conv_lhs => rw [hu, hj']
          simpa using huc.1
        · rw [hu0] at hu; rw [hj1] at hj'; simp only [add_zero] at hu
          rw [hu0, hj1]; conv_lhs => rw [hu, hj']
          simpa using huc.2.1
        · rw [hu1] at hu; rw [hj0] at hj'; simp only [add_zero] at hj'
          rw [hu1, hj0]; conv_lhs => rw [hu, hj']
          simpa using huc.2.2.1
        · rw [hu1] at hu; rw [hj1] at hj'
          rw [hu1, hj1]; conv_lhs => rw [hu, hj']
          simpa using huc.2.2.2
      rw [hstep w, hstep (w % 2 ^ (r + 1))]
      have hmod2 : (w % 2 ^ (r + 1)) % 2 = w % 2 := by
        rw [pow_succ, Nat.mod_mul_left_mod]
      have hdiv2 : (w % 2 ^ (r + 1)) / 2 = (w / 2) % 2 ^ r := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [hmod2, hdiv2, ih (w / 2) (j / 2) hjdiv]

/-- **Periodic Functions of Hamming Weight Mod `2^r` are Degree-`< 2^r` Symmetric `𝔽₂`-Polynomials:**
Every periodic Boolean function `f : Fin (2^r) → Bool` has an exact degree-`< 2^r` elementary
symmetric `𝔽₂`-polynomial representation `∑_{j < 2^r} coeffs j · C(w, j) (mod 2) = f(w % 2^r)`. -/
theorem periodic_mod_two_pow_symm_f2_poly (r : Nat) (f : Fin (2 ^ r) → Bool) :
    ∃ coeffs : Fin (2 ^ r) → Bool,
      ∀ w : Nat,
        (∑ j : Fin (2 ^ r), if coeffs j then w.choose j.1 % 2 else 0) % 2 =
          if f ⟨w % 2 ^ r, Nat.mod_lt w (Nat.two_pow_pos r)⟩ then 1 else 0 := by
  -- Construct `coeffs` by forward substitution on the unit-lower-triangular matrix `C(i, j) mod 2`.
  let build : ∀ (m : Nat) (hm : m ≤ 2 ^ r), { c : Fin m → Bool //
      ∀ i : Fin m, (∑ j : Fin m, if c j then i.1.choose j.1 % 2 else 0) % 2 =
        if f ⟨i.1, by omega⟩ then 1 else 0 } := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
        intro hm
        obtain ⟨c, hc⟩ := ih (by omega)
        let prevSum : Nat := (∑ j : Fin m, if c j then m.choose j.1 % 2 else 0) % 2
        let target : Nat := if f ⟨m, by omega⟩ then 1 else 0
        let lastBit : Bool := decide (prevSum ≠ target)
        let c' : Fin (m + 1) → Bool := fun j =>
          if h : j.1 < m then c ⟨j.1, h⟩ else lastBit
        refine ⟨c', fun i => ?_⟩
        rw [Fin.sum_univ_castSucc]
        have hinit : (∑ j : Fin m, if c' j.castSucc then i.1.choose j.castSucc.1 % 2 else 0) =
            ∑ j : Fin m, if c j then i.1.choose j.1 % 2 else 0 :=
          Finset.sum_congr rfl fun j _ => by simp [c', j.isLt]
        rw [hinit]
        by_cases him : i.1 < m
        · have hlast0 : i.1.choose (Fin.last m).1 = 0 := Nat.choose_eq_zero_of_lt him
          simp only [hlast0, Nat.zero_mod, ite_self, add_zero]
          exact hc ⟨i.1, him⟩
        · have hieq : i.1 = m := by omega
          have hdiag : i.1.choose (Fin.last m).1 % 2 = 1 := by simp [hieq]
          have hclast : c' (Fin.last m) = lastBit := by simp [c']
          have hfi : (⟨i.1, by omega⟩ : Fin (2 ^ r)) = ⟨m, by omega⟩ := Fin.ext hieq
          have hsum_eq : (∑ j : Fin m, if c j then i.1.choose j.1 % 2 else 0) =
              ∑ j : Fin m, if c j then m.choose j.1 % 2 else 0 := by simp only [hieq]
          rw [hdiag, hclast, hsum_eq, hfi]
          have hps : (∑ j : Fin m, if c j then m.choose j.1 % 2 else 0) % 2 = prevSum := rfl
          have hlt2 : prevSum < 2 := Nat.mod_lt _ (by decide)
          have hps01 : prevSum = 0 ∨ prevSum = 1 := by omega
          rw [Nat.add_mod, hps]
          rcases hps01 with hp0 | hp1
          · cases hfm : f ⟨m, by omega⟩ <;> simp [target, lastBit, hfm, hp0]
          · cases hfm : f ⟨m, by omega⟩ <;> simp [target, lastBit, hfm, hp1]
  obtain ⟨coeffs, hcoeffs⟩ := build (2 ^ r) le_rfl
  refine ⟨coeffs, fun w => ?_⟩
  have hper : (∑ j : Fin (2 ^ r), if coeffs j then w.choose j.1 % 2 else 0) =
      ∑ j : Fin (2 ^ r), if coeffs j then (w % 2 ^ r).choose j.1 % 2 else 0 :=
    Finset.sum_congr rfl fun j _ => by rw [choose_mod_two_periodic r w j.1 j.isLt]
  rw [hper]
  exact hcoeffs ⟨w % 2 ^ r, Nat.mod_lt w (Nat.two_pow_pos r)⟩

/-- Concrete `decide` witness certifying `modCounterPermROBP 4 3` parity counting and Lucas's
theorem mod 2 periodicity. -/
theorem lpv22_unbounded_concrete_decide_witness :
    robpEval (modCounterPermROBP 4 3 (by decide) (fun r => decide (r.1 = 2)))
      (fun i => decide (i.1 ≠ 0)) = true ∧
    robpEval (modCounterPermROBP 4 3 (by decide) (fun r => decide (r.1 = 2)))
      (fun _ => true) = false ∧
    (13 : Nat).choose 3 % 2 = (13 % 4).choose 3 % 2 ∧
    (15 : Nat).choose 2 % 2 = (15 % 4).choose 2 % 2 := by
  decide

end Proposition7AndLucas

end PNP.LPV22UnboundedWidthFourierCore
