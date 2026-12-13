/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KNPW17UniversalRelationSketchCore
import PNP.KNPW17OneWayUnivRelLBCore

/-!
# KNPW17 Theorem 2–3, `FindDuplicate`, `support-finding_k`, & `ℓ_p`-Sampling Lower Bounds

This module completes the one-way communication and one-pass streaming lower bounds for
Michael Kapralov, Jelani Nelson, Jakub Pachocki, Zhengyu Wang, David P. Woodruff, and
Mobin Yahyazadeh, *"Optimal Lower Bounds for Universal Relation, and for Samplers and Finding
Duplicates in Streams"* (`https://arxiv.org/abs/1704.00633`, *FOCS 2017*,
`doi:10.1109/FOCS.2017.50`):

1. **Repaired `Theorem 2` (`[KNPW17-E3]`, `§3.1`):**
   - Proves `R^{→,pub}_δ(URSubsetSizeRel n) ≥ (1 / 2048) log₂(1/δ) log₂²(n / log₂(1/δ))` for
     `64 ≤ log₂(1/δ) ≤ n / 64`, propagating via `URSubsetRel` and `URRel`. Uses the repaired
     `1/9` safe factor (`(307/504)*(11/24) - 1/6 = 1361/12096 ≥ 1/9`). Note (`[KNPW17-LOC]`): placed
     in Section 1 here to keep `KNPW17OneWayUnivRelLBCore.lean` under the `3,500`-line limit.
2. **Repaired `Theorem 3` (`[KNPW17-E4]`, `§3.2`):**
   - Formalizes subsampling-slice survival Chebyshev bound (`Pr[|S_{r-1}| ≥ k] ≥ 9/10`),
     unconditional `(encKRec, decKRec)`, and round extraction (`≥ (9/20)(1 - δ) k`) yielding
     `R^{→,pub}_δ(URSubsetSizeKRel n k) ≥ (1 / 200) (1 - δ) k log₂²(n / k)` for `1 ≤ k ≤ n/1024`.
3. **Streaming Lower Bounds (`Claims 1–3` & `[KNPW17-E7]`):**
   - Proves `FindDuplicate(n)` space lower bound with distinct `Nodup` padding plus the `n = 3`
     unguarded counterexample; strict `{0, 1}^n` turnstile reductions for `support-finding_k`
     (`Claim 2`) and `ℓ_p`-sampling`_k` (`p ≥ 0`, `Claim 3`, excluding `[JST11]` UB and `Lemma 8`).
4. **Main Theorem 1 (`Θ(min{n, t log₂²(n/t)})`):**
   - Packages the `Appendix A.1` upper bound with `Theorem 2`, `Theorem 3`, and the `k ≥ n/1024`
     linear `Ω(n)` regime into `knpw17_main_theorem1_tight_ur_k`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KNPW17StreamingDuplicateSamplerTheorem

open Finset Real
open PNP.FiniteSearch (Assignment)
open PNP.KNPW17UniversalRelationSketchCore
open PNP.KNPW17OneWayUnivRelLBCore
open PNP.MNSW98RoundEliminationCore (unifDist entropy)
open PNP.ST13DiscreteGridIsoperimetricCore
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore

/-! ## Section 1: KNPW17 Theorem 2 Lower Bound (`≥ (1/2048) t log₂²(n/t)`, `[KNPW17-E3]`) -/

/-- Auxiliary binary-ceiling inequality: `2 * k + 2 ≤ 2 ^ (k - 2)` for every `6 ≤ k`. -/
theorem two_mul_add_two_le_pow_sub_two : ∀ k : Nat, 6 ≤ k → 2 * k + 2 ≤ 2 ^ (k - 2)
  | 0, hk => by omega
  | k + 1, hk => by
      by_cases hk6 : k + 1 = 6
      · rw [hk6]; decide
      · have ih := two_mul_add_two_le_pow_sub_two k (by omega)
        have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
        rw [hsub, pow_succ]
        omega

/-- Auxiliary `nr r` positivity: `4 * K * 2^(r / K) ≤ m` with `3 ≤ K` implies
`12 ≤ ⌊m * 2^(-r / K)⌋₊`. -/
theorem knpw17_nr_ge_twelve {m K r : Nat} (hK : 3 ≤ K)
    (hm_bd : 4 * (K : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) ≤ (m : ℝ)) :
    12 ≤ Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ))) := by
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hneg_eq : (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) = ((2 : ℝ) ^ ((r : ℝ) / (K : ℝ)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have hge12 : (12 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) := by
    have h4K : (12 : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast (by omega : 12 ≤ 4 * K)
    rw [hneg_eq, ← div_eq_mul_inv, le_div_iff₀ h2pow_pos]
    exact (mul_le_mul_of_nonneg_right h4K h2pow_pos.le).trans hm_bd
  exact Nat.le_floor hge12

/-- Helper bounding `m = ⌊√(n t')⌋` and `K = ⌊t' / 16⌋` for `Theorem 2`. -/
theorem knpw17_t2_mK_bounds {n : Nat} {t' : ℝ} (ht' : 63 ≤ t') (hnt' : 64 * t' ≤ (n : ℝ)) :
    let m := Nat.floor (Real.sqrt ((n : ℝ) * t'))
    let K := Nat.floor (t' / 16)
    504 ≤ m ∧ 2 * m ≤ n ∧ m < n ∧ (503 / 504 : ℝ) * Real.sqrt ((n : ℝ) * t') ≤ (m : ℝ) ∧
    (m : ℝ) ≤ Real.sqrt ((n : ℝ) * t') ∧
    3 ≤ K ∧ (K : ℝ) ≤ t' / 16 ∧ (3 / 64 : ℝ) * t' ≤ (K : ℝ) := by
  intro m K
  have h504_sq : (504 : ℝ) ^ 2 ≤ (n : ℝ) * t' := by nlinarith
  have hm_ge504 : 504 ≤ m := Nat.le_floor (Real.le_sqrt_of_sq_le h504_sq)
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt ((n : ℝ) * t') := Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt_le_n8 : Real.sqrt ((n : ℝ) * t') ≤ (n : ℝ) / 8 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hm_le_n8 : (m : ℝ) ≤ (n : ℝ) / 8 := hm_le_sqrt.trans hsqrt_le_n8
  have h2m_le_n : 2 * m ≤ n := by exact_mod_cast (by linarith : 2 * (m : ℝ) ≤ (n : ℝ))
  have hm_lt_n : m < n := by omega
  have h504_sqrt : (504 : ℝ) ≤ Real.sqrt ((n : ℝ) * t') := Real.le_sqrt_of_sq_le h504_sq
  have hm_gt_step : Real.sqrt ((n : ℝ) * t') - 1 < (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt ((n : ℝ) * t'))]
  have hm_frac : (503 / 504 : ℝ) * Real.sqrt ((n : ℝ) * t') ≤ (m : ℝ) := by linarith
  have hK_ge3 : 3 ≤ K := Nat.le_floor (by linarith)
  have hK_ub : (K : ℝ) ≤ t' / 16 := Nat.floor_le (by linarith)
  have hK_lb_step : t' / 16 - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one (t' / 16)]
  have hK_lb : (3 / 64 : ℝ) * t' ≤ (K : ℝ) := by
    by_cases ht64 : t' < 64
    · have h3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
      linarith
    · linarith
  exact ⟨hm_ge504, h2m_le_n, hm_lt_n, hm_frac, hm_le_sqrt, hK_ge3, hK_ub, hK_lb⟩

/-- Helper bounding `R = ⌊K log₂(m / (4K))⌋` and the `(1/12)` / `(1/6)` / `(11/24)` / `(1/9)`
constants on opaque `(m, K, R, logN)` parameters for `Theorem 2`. -/
theorem knpw17_t2_R_and_ratio {n m K R : Nat} {t' : ℝ}
    (ht' : 63 ≤ t') (hnt' : 64 * t' ≤ (n : ℝ))
    (hm_ge504 : 504 ≤ m) (hm_lt_n : m < n) (hm_frac : (503 / 504 : ℝ) * Real.sqrt ((n : ℝ) * t') ≤ (m : ℝ))
    (hm_le_sqrt : (m : ℝ) ≤ Real.sqrt ((n : ℝ) * t')) (_h2m_le_n : 2 * m ≤ n)
    (hK_ge3 : 3 ≤ K) (hK_ub : (K : ℝ) ≤ t' / 16) (hK_lb : (3 / 64 : ℝ) * t' ≤ (K : ℝ))
    (hR_def : R = Nat.floor ((K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2))) :
    let logN := Real.log ((n : ℝ) / t') / Real.log 2
    4 * (K : ℝ) * (2 : ℝ) ^ ((R : ℝ) / (K : ℝ)) ≤ (m : ℝ) ∧
    12 ≤ R ∧ R ≤ m ∧ (3 / 128 : ℝ) * t' * logN ≤ (R : ℝ) ∧
    (Nat.clog 2 (R + 1) : ℝ) + 1 ≤ (1 / 12 : ℝ) * (R : ℝ) * logN ∧
    (R : ℝ) ≤ (1 / 6 : ℝ) * (R : ℝ) * logN ∧
    (11 / 24 : ℝ) * logN ≤ Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2 ∧
    (1 / 9 : ℝ) ≤ (1 - (6 * (K : ℝ) + 1) / t') * (11 / 24 : ℝ) - 1 / 6 := by
  intro logN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht'_pos : 0 < t' := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsqrt_ratio : Real.sqrt ((n : ℝ) * t') / t' = Real.sqrt ((n : ℝ) / t') := by
    rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]
    have hsq_pos : 0 < Real.sqrt t' := Real.sqrt_pos.mpr ht'_pos
    have hsq : Real.sqrt t' * Real.sqrt t' = t' := Real.mul_self_sqrt ht'_pos.le
    field_simp [hsq_pos.ne']
    nlinarith
  have hsqrt_nt_pos : 0 < Real.sqrt ((n : ℝ) / t') := Real.sqrt_pos.mpr (by positivity)
  have hm4K_ge : (7 / 2 : ℝ) * Real.sqrt ((n : ℝ) / t') ≤ (m : ℝ) / (4 * (K : ℝ)) := by
    have h1 : (7 / 2 : ℝ) * Real.sqrt ((n : ℝ) / t') ≤
        ((503 / 504 : ℝ) * Real.sqrt ((n : ℝ) * t')) / (t' / 4) := by
      have heq : ((503 / 504 : ℝ) * Real.sqrt ((n : ℝ) * t')) / (t' / 4) =
          ((503 / 504 : ℝ) * 4) * Real.sqrt ((n : ℝ) / t') := by
        rw [← hsqrt_ratio]; field_simp [ht'_pos.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right (by norm_num) hsqrt_nt_pos.le
    have h2 : ((503 / 504 : ℝ) * Real.sqrt ((n : ℝ) * t')) / (t' / 4) ≤
        (m : ℝ) / (4 * (K : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul hm_frac (by linarith) (by positivity) hm_pos_r.le
    exact h1.trans h2
  have hm4K_pos : 0 < (m : ℝ) / (4 * (K : ℝ)) := lt_of_lt_of_le (by positivity) hm4K_ge
  have hlogN_ge6 : 6 ≤ logN := by
    dsimp only [logN]
    rw [le_div_iff₀ hlog2_pos]
    have hnt64 : (2 : ℝ) ^ 6 ≤ (n : ℝ) / t' := by
      rw [le_div_iff₀ ht'_pos]; linarith
    have hl := Real.log_le_log (by positivity) hnt64
    rwa [Real.log_pow] at hl
  have hlog_m4K_lb : (1 / 2 : ℝ) * logN + 3 / 2 ≤ Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2 := by
    have hsq_lt : (2 : ℝ) ^ 3 * ((n : ℝ) / t') ≤ ((7 / 2 : ℝ) * Real.sqrt ((n : ℝ) / t')) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hlog_sq := Real.log_le_log (by positivity) hsq_lt
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_sq
    push_cast at hlog_sq
    have hlog_m := Real.log_le_log (by positivity) hm4K_ge
    dsimp only [logN]
    rw [le_div_iff₀ hlog2_pos, add_mul, mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne']
    linarith
  have hKlog_ge : (1 / 2 : ℝ) * (K : ℝ) * logN + (3 / 2 : ℝ) * (K : ℝ) ≤
      (K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2) := by
    have hm := mul_le_mul_of_nonneg_left hlog_m4K_lb hK_pos.le
    linarith
  have hKlog_nn : 0 ≤ (K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2) := by
    have hK0 : 0 ≤ (K : ℝ) := hK_pos.le
    have h1 : 0 ≤ (1 / 2 : ℝ) * (K : ℝ) * logN := by positivity
    linarith
  have hR_le : (R : ℝ) ≤ (K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2) := by
    rw [hR_def]; exact Nat.floor_le hKlog_nn
  have hR_gt : (K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2) - 1 < (R : ℝ) := by
    rw [hR_def]
    linarith [Nat.lt_floor_add_one ((K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2))]
  have hR_ge12 : 12 ≤ R := by
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
    have h1 : (1 / 2 : ℝ) * 3 * 6 ≤ (1 / 2 : ℝ) * (K : ℝ) * logN := by
      have h1a : (1 / 2 : ℝ) * 3 ≤ (1 / 2 : ℝ) * (K : ℝ) := by linarith
      exact mul_le_mul h1a hlogN_ge6 (by norm_num) (by positivity)
    have hR12 : (12 : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast hR12
  have hR_lb_t : (3 / 128 : ℝ) * t' * logN ≤ (R : ℝ) := by
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
    have hprod : (3 / 128 : ℝ) * t' * logN ≤ (1 / 2 : ℝ) * (K : ℝ) * logN := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hR_bd_m : 4 * (K : ℝ) * (2 : ℝ) ^ ((R : ℝ) / (K : ℝ)) ≤ (m : ℝ) := by
    have hRK_le : (R : ℝ) / (K : ℝ) ≤ Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2 := by
      rw [div_le_iff₀ hK_pos]; linarith
    have hexp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hRK_le
    have hpow_eq : (2 : ℝ) ^ (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2) =
        (m : ℝ) / (4 * (K : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [show Real.log 2 * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2) =
        Real.log ((m : ℝ) / (4 * (K : ℝ))) from by field_simp [hlog2_pos.ne']]
      exact Real.exp_log hm4K_pos
    rw [hpow_eq] at hexp
    have hm1 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 4 * (K : ℝ) by positivity)
    have hK_ne : (4 * (K : ℝ)) ≠ 0 := by positivity
    rwa [mul_div_cancel₀ _ hK_ne] at hm1
  have hR_le_m : R ≤ m := by
    have hlog_u := Real.log_le_sub_one_of_pos hm4K_pos
    have h23 := two_thirds_le_log_two
    have hu_le : Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2 ≤
        (3 / 2 : ℝ) * ((m : ℝ) / (4 * (K : ℝ))) := by
      rw [div_le_iff₀ hlog2_pos]
      have h1 : Real.log ((m : ℝ) / (4 * (K : ℝ))) ≤ (m : ℝ) / (4 * (K : ℝ)) := by linarith
      have h2 : (m : ℝ) / (4 * (K : ℝ)) ≤ ((3 / 2 : ℝ) * ((m : ℝ) / (4 * (K : ℝ)))) * (2 / 3 : ℝ) := by
        linarith
      have h3 : ((3 / 2 : ℝ) * ((m : ℝ) / (4 * (K : ℝ)))) * (2 / 3 : ℝ) ≤
          ((3 / 2 : ℝ) * ((m : ℝ) / (4 * (K : ℝ)))) * Real.log 2 :=
        mul_le_mul_of_nonneg_left h23 (by positivity)
      linarith
    have hKm : (K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2) ≤ (m : ℝ) := by
      calc
        (K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2)
            ≤ (K : ℝ) * ((3 / 2 : ℝ) * ((m : ℝ) / (4 * (K : ℝ)))) :=
              mul_le_mul_of_nonneg_left hu_le hK_pos.le
        _ = (3 / 8 : ℝ) * (m : ℝ) := by field_simp [hK_pos.ne']; ring
        _ ≤ (m : ℝ) := by linarith [hm_pos_r]
    exact_mod_cast hR_le.trans hKm
  have hclog_le : (Nat.clog 2 (R + 1) : ℝ) + 1 ≤ (1 / 12 : ℝ) * (R : ℝ) * logN := by
    have hk6 : 6 ≤ R / 2 := by omega
    have hpow := two_mul_add_two_le_pow_sub_two (R / 2) hk6
    have hR1 : R + 1 ≤ 2 ^ (R / 2 - 2) := by omega
    have hclog_nat : Nat.clog 2 (R + 1) + 1 ≤ R / 2 := by
      have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hR1
      omega
    have hclog_r : (Nat.clog 2 (R + 1) : ℝ) + 1 ≤ (R : ℝ) / 2 := by
      have hcast : ((Nat.clog 2 (R + 1) + 1 : Nat) : ℝ) ≤ ((R / 2 : Nat) : ℝ) := by
        exact_mod_cast hclog_nat
      have hdiv2 : ((R / 2 : Nat) : ℝ) ≤ (R : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : (R / 2) * 2 ≤ R)
      push_cast at hcast; linarith
    have hRnn : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
    have hmul : (R : ℝ) / 2 ≤ (1 / 12 : ℝ) * (R : ℝ) * logN := by
      have h1 : (R : ℝ) / 2 = (1 / 12 : ℝ) * (R : ℝ) * 6 := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hlogN_ge6 (by positivity)
    linarith
  have hR_le_sixth : (R : ℝ) ≤ (1 / 6 : ℝ) * (R : ℝ) * logN := by
    have hRnn : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
    have h1 : (R : ℝ) = (1 / 6 : ℝ) * (R : ℝ) * 6 := by ring
    conv_lhs => rw [h1]
    exact mul_le_mul_of_nonneg_left hlogN_ge6 (by positivity)
  have hlog_nm : (11 / 24 : ℝ) * logN ≤ Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2 := by
    have hnm_eq : (((n - m : Nat) : ℝ) / (m : ℝ)) = (n : ℝ) / (m : ℝ) - 1 := by
      rw [Nat.cast_sub (le_of_lt hm_lt_n)]; field_simp [hm_pos_r.ne']
    have hnm_ge8 : (m : ℝ) ≤ (n : ℝ) / 8 :=
      hm_le_sqrt.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    have h78 : (7 / 8 : ℝ) * Real.sqrt ((n : ℝ) / t') ≤ (((n - m : Nat) : ℝ) / (m : ℝ)) := by
      have hnm_ge : (7 / 8 : ℝ) * ((n : ℝ) / (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) - 1 := by
        rw [le_sub_iff_add_le]
        have hdiv : 1 ≤ (1 / 8 : ℝ) * ((n : ℝ) / (m : ℝ)) := by
          rw [mul_div_assoc', one_le_div hm_pos_r]; linarith
        linarith
      have hm_ratio : Real.sqrt ((n : ℝ) / t') ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos_r]
        calc
          Real.sqrt ((n : ℝ) / t') * (m : ℝ)
              ≤ Real.sqrt ((n : ℝ) / t') * Real.sqrt ((n : ℝ) * t') :=
                mul_le_mul_of_nonneg_left hm_le_sqrt hsqrt_nt_pos.le
          _ = Real.sqrt (((n : ℝ) / t') * ((n : ℝ) * t')) :=
                (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt ((n : ℝ) * (n : ℝ)) := by
                congr 1; field_simp [ht'_pos.ne']
          _ = (n : ℝ) := Real.sqrt_mul_self hn_pos.le
      rw [hnm_eq]; linarith
    have hnm_pos : 0 < (((n - m : Nat) : ℝ) / (m : ℝ)) := by
      have : 0 < n - m := by omega
      positivity
    have hpow24 : ((n : ℝ) / t') ^ 11 ≤ (((n - m : Nat) : ℝ) / (m : ℝ)) ^ 24 := by
      have h78_pow : ((7 / 8 : ℝ) * Real.sqrt ((n : ℝ) / t')) ^ 24 ≤
          (((n - m : Nat) : ℝ) / (m : ℝ)) ^ 24 :=
        pow_le_pow_left₀ (by positivity) h78 24
      have h24 : (7 / 8 : ℝ) ^ 24 * ((n : ℝ) / t') ^ 12 =
          ((7 / 8 : ℝ) * Real.sqrt ((n : ℝ) / t')) ^ 24 := by
        calc
          (7 / 8 : ℝ) ^ 24 * ((n : ℝ) / t') ^ 12
              = ((7 / 8 : ℝ) ^ 2) ^ 12 * ((n : ℝ) / t') ^ 12 := by ring
          _ = ((7 / 8 : ℝ) ^ 2 * ((n : ℝ) / t')) ^ 12 := by rw [← mul_pow]
          _ = ((7 / 8 : ℝ) ^ 2 * (Real.sqrt ((n : ℝ) / t')) ^ 2) ^ 12 := by
                rw [Real.sq_sqrt (by positivity)]
          _ = ((7 / 8 : ℝ) * Real.sqrt ((n : ℝ) / t')) ^ 24 := by ring
      have hdec : (1 / 64 : ℝ) ≤ (7 / 8 : ℝ) ^ 24 := by
        have h4 : (1 / 2 : ℝ) ≤ (7 / 8 : ℝ) ^ 4 := by norm_num
        have h46 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2) h4 6
        rw [← pow_mul] at h46
        norm_num at h46 ⊢
      have hnt'_ge64 : (64 : ℝ) ≤ (n : ℝ) / t' := (le_div_iff₀ ht'_pos).mpr hnt'
      have hinv_le : 1 ≤ ((n : ℝ) / t') * (7 / 8 : ℝ) ^ 24 := by
        calc
          (1 : ℝ) = 64 * (1 / 64) := by norm_num
          _ ≤ ((n : ℝ) / t') * (7 / 8 : ℝ) ^ 24 := mul_le_mul hnt'_ge64 hdec (by positivity) (by positivity)
      have h12 : ((n : ℝ) / t') ^ 11 ≤ (7 / 8 : ℝ) ^ 24 * ((n : ℝ) / t') ^ 12 := by
        calc
          ((n : ℝ) / t') ^ 11 = 1 * ((n : ℝ) / t') ^ 11 := (one_mul _).symm
          _ ≤ (((n : ℝ) / t') * (7 / 8 : ℝ) ^ 24) * ((n : ℝ) / t') ^ 11 :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
          _ = (7 / 8 : ℝ) ^ 24 * ((n : ℝ) / t') ^ 12 := by ring
      linarith
    have hlog_pow := Real.log_le_log (by positivity) hpow24
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    dsimp only [logN]
    rw [le_div_iff₀ hlog2_pos, mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne']
    linarith
  have h19 : (1 / 9 : ℝ) ≤ (1 - (6 * (K : ℝ) + 1) / t') * (11 / 24 : ℝ) - 1 / 6 := by
    have hfrac : (6 * (K : ℝ) + 1) / t' ≤ 3 / 8 + 1 / 63 := by
      rw [div_le_iff₀ ht'_pos]
      have h1 : 1 ≤ (1 / 63 : ℝ) * t' := by linarith
      linarith
    linarith
  exact ⟨hR_bd_m, hR_ge12, hR_le_m, hR_lb_t, hclog_le, hR_le_sixth, hlog_nm, h19⟩

/-- Helper bounding partial binary polynomial sums strictly below `2 ^ k`. -/
theorem sum_bool_pow_lt (k : Nat) (b : Nat → Bool) :
    (∑ i ∈ Finset.range k, if b i then 2 ^ i else 0) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      split_ifs <;> omega

/-- Helper encoding a `R`-bit function `Nat → Bool` as `Fin (2 ^ R)`. -/
def bitsFunToFin (R : Nat) (b : Nat → Bool) : Fin (2 ^ R) :=
  ⟨∑ j ∈ Finset.range R, if b j then 2 ^ j else 0, sum_bool_pow_lt R b⟩

/-- Extract bit `j < R` from `bitsFunToFin R b`. -/
theorem bitsFunToFin_bit (R : Nat) (b : Nat → Bool) (j : Nat) (hj : j < R) :
    ((bitsFunToFin R b).1 / 2 ^ j) % 2 = if b j then 1 else 0 := by
  have hsplit : ∑ i ∈ Finset.range R, (if b i then 2 ^ i else 0) =
      ((∑ i ∈ Finset.range j, if b i then 2 ^ i else 0) +
        (if b j then 2 ^ j else 0)) +
      ∑ i ∈ Finset.Ico (j + 1) R, if b i then 2 ^ i else 0 := by
    have h1 : Finset.range R = Finset.range (j + 1) ∪ Finset.Ico (j + 1) R := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) R) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    conv_lhs => rw [h1, Finset.sum_union hd, Finset.sum_range_succ]
  have hlo : (∑ i ∈ Finset.range j, if b i then 2 ^ i else 0) < 2 ^ j :=
    sum_bool_pow_lt j b
  have hhi : ∃ q : Nat,
      (∑ i ∈ Finset.Ico (j + 1) R, if b i then 2 ^ i else 0) = 2 ^ (j + 1) * q := by
    refine Finset.dvd_sum fun i hi => ?_
    have hji : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    split_ifs
    · exact Nat.pow_dvd_pow 2 hji
    · exact dvd_zero _
  obtain ⟨q, hq⟩ := hhi
  dsimp only [bitsFunToFin]
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.range j, if b i then 2 ^ i else 0
  have hpow_pos : 0 < 2 ^ j := pow_pos (by decide) j
  cases hb : b j
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [show lo + 2 ^ (j + 1) * q = lo + 2 ^ j * (2 * q) from by rw [Nat.pow_succ']; ring]
    rw [Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo, Nat.zero_add]
    simp
  · simp only [↓reduceIte]
    rw [show lo + 2 ^ j + 2 ^ (j + 1) * q = lo + 2 ^ j * (2 * q + 1) from by rw [Nat.pow_succ']; ring]
    rw [Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo, Nat.zero_add]
    simp

/-- Decode a `Fin (2 ^ R)` word back into `Nat → Bool`. -/
def finToBitsFun (v : Nat) : Nat → Bool := fun j => decide ((v / 2 ^ j) % 2 = 1)

/-- Roundtrip property of `finToBitsFun (bitsFunToFin R b).1` when `b j = false` for `R ≤ j`. -/
theorem finToBitsFun_bitsFunToFin {R : Nat} {b : Nat → Bool} (hb : ∀ j, R ≤ j → b j = false) :
    finToBitsFun (bitsFunToFin R b).1 = b := by
  funext j
  by_cases hj : j < R
  · have h := bitsFunToFin_bit R b j hj
    dsimp only [finToBitsFun]
    rw [h]
    cases b j <;> decide
  · have hb_lt : (bitsFunToFin R b).1 < 2 ^ j :=
      lt_of_lt_of_le (bitsFunToFin R b).isLt (Nat.pow_le_pow_right (by decide) (by omega))
    dsimp only [finToBitsFun]
    rw [Nat.div_eq_of_lt hb_lt, hb j (by omega)]
    decide

/-- Source-coding + binomial-saving expectation inequality for `Theorem 2`:
`expA * log₂((n - m)/m) ≤ P.msgBits + R + Nat.clog 2 (R + 1) + 1`. -/
theorem knpw17_t2_source_coding_expect_gap {n m K R : Nat}
    (hm_pos : 1 ≤ m) (hm_lt_n : m < n) (h2m_le_n : 2 * m ≤ n) (hK : 3 ≤ K)
    (hR_bd_m : 4 * (K : ℝ) * (2 : ℝ) ^ ((R : ℝ) / (K : ℝ)) ≤ (m : ℝ))
    (P : UnifOneWayRandRelProtocol (Assignment n) (Assignment n × Nat) (Fin n)) :
    let nr : Nat → Nat := fun i => Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
    let SubM := {S : Finset (Fin n) // S.card = m}
    let Om := Fin P.numCoins × Equiv.Perm (Fin n)
    let seeds := Fintype.card Om
    let qOn : Om → SubM → Finset (Fin n) → Fin n := fun om S0 C =>
      P.bob om.1 (P.alice om.1 (indAssign S0.1)) (indAssign C, m)
    let expA : ℝ := ∑ S0 : SubM, (1 / (Nat.choose n m : ℝ)) *
      ((1 / (seeds : ℝ)) * ∑ om : Om, ((encTrace (qOn om S0) om.2 nr S0.1 R).2.1.card : ℝ))
    expA * (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2) ≤
      (P.msgBits : ℝ) + (R : ℝ) + (Nat.clog 2 (R + 1) : ℝ) + 1 := by
  classical
  have : Nonempty (Fin P.numCoins) := Fin.pos_iff_nonempty.mp P.numCoins_pos
  intro nr SubM Om seeds qOn expA
  have hm_le_n : m ≤ n := Nat.le_of_lt hm_lt_n
  have hnr0 : nr 0 = m := by simp [nr]
  have hstep : ∀ j < R, nr (j + 1) + 2 ≤ nr j := fun j hj =>
    knpw17_nr_step_gap hK (by omega : 0 < m) hR_bd_m hj
  have hseeds_pos : 0 < seeds := Fintype.card_pos
  let eqOm : Fin seeds ≃ Om := (Fintype.equivFin Om).symm
  let μ : Fin seeds → ℝ := fun _ => (seeds : ℝ)⁻¹
  have hμ_nn : ∀ i, 0 ≤ μ i := fun _ => by positivity
  have hμ_sum : ∑ i, μ i = 1 := by
    simp [μ, Finset.sum_const, nsmul_eq_mul, (by positivity : (seeds : ℝ) ≠ 0)]
  let qDec : Fin P.numCoins → Fin (2 ^ P.msgBits) → Finset (Fin n) → Fin n := fun x M C =>
    P.bob x M (indAssign C, m)
  let msg : Fin seeds → SubM → Fin (2 ^ P.msgBits) := fun i S0 =>
    P.alice (eqOm i).1 (indAssign S0.1)
  let B : Fin seeds → SubM → Finset (Fin n) := fun i S0 =>
    S0.1 \ (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.1
  let b : Fin seeds → SubM → Fin (2 ^ R) := fun i S0 =>
    bitsFunToFin R (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.2
  let dec : Fin seeds → Fin (2 ^ P.msgBits) → Finset (Fin n) → Fin (2 ^ R) → Finset (Fin n) :=
    fun i M Bf bfin =>
      Bf ∪ (decTrace (qDec (eqOm i).1 M) (eqOm i).2 nr m Bf (finToBitsFun bfin.1) R).2
  have hB_le : ∀ i S0, (B i S0).card ≤ m := fun i S0 => by
    calc (B i S0).card ≤ S0.1.card := Finset.card_le_card Finset.sdiff_subset
      _ = m := S0.2
  have hB_ge : ∀ i S0, m - R ≤ (B i S0).card := fun i S0 => by
    have hinv := encTrace_invariants (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 (hnr0.trans S0.2.symm)
      hstep R le_rfl
    have hA_le_R : (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.1.card ≤ R := by
      calc (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.1.card
          = ∑ j ∈ Finset.range R,
              if (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.2 j then 1 else 0 :=
            hinv.2.2.2.2.1
        _ ≤ ∑ _j ∈ Finset.range R, (1 : Nat) := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
        _ = R := by simp
    have hBc : (B i S0).card =
        m - (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.1.card := by
      rw [Finset.card_sdiff_of_subset hinv.2.1, S0.2]
    omega
  have hdec : ∀ i S0, dec i (msg i S0) (B i S0) (b i S0) = S0.1 := fun i S0 => by
    dsimp only [dec, msg, B, b]
    have hinv := encTrace_invariants (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 (hnr0.trans S0.2.symm)
      hstep R le_rfl
    have hq_eq : qDec (eqOm i).1 (P.alice (eqOm i).1 (indAssign S0.1)) = qOn (eqOm i) S0 := rfl
    have hbf : finToBitsFun (bitsFunToFin R (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.2).1 =
        (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.2 :=
      finToBitsFun_bitsFunToFin hinv.2.2.2.2.2
    have hm_sub : B i S0 ∪
        (decTrace (qOn (eqOm i) S0) (eqOm i).2 nr m (B i S0)
          (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.2 R).2 =
        B i S0 ∪
        (decTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1.card (B i S0)
          (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.2 R).2 :=
      congrArg (fun k => B i S0 ∪
        (decTrace (qOn (eqOm i) S0) (eqOm i).2 nr k (B i S0)
          (encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.2 R).2) S0.2.symm
    rw [hq_eq, hbf, hm_sub]
    exact (knpw17_lemma3_enc_dec_exact (qOn (eqOm i) S0) (eqOm i).2 nr S0.1
      (hnr0.trans S0.2.symm) hstep).2
  have hlem2 := knpw17_lemma2_source_coding_lb hm_le_n μ hμ_nn hμ_sum msg B b hB_le hB_ge dec hdec
  dsimp only at hlem2
  have hSubM_card : Fintype.card SubM = Nat.choose n m := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun S : Finset (Fin n) => S.card = m) =
        (Finset.univ : Finset (Fin n)).powersetCard m := by ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcho_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le_n)
  let μProd : Fin seeds × SubM → ℝ := fun p => μ p.1 * (1 / (Nat.choose n m : ℝ))
  have hμProd_nn : ∀ p, 0 ≤ μProd p := fun p => mul_nonneg (hμ_nn p.1) (by positivity)
  have hμProd_sum : ∑ p : Fin seeds × SubM, μProd p = 1 := by
    dsimp only [μProd]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, hSubM_card, nsmul_eq_mul]
    have hterm : ∀ x : Fin seeds,
        (Nat.choose n m : ℝ) * (μ x * (1 / (Nat.choose n m : ℝ))) = μ x := fun x => by
      field_simp [hcho_pos.ne']
    simp_rw [hterm, hμ_sum]
  have hexpA_swap : expA = ∑ S0 : SubM, (1 / (Nat.choose n m : ℝ)) *
      ((1 / (seeds : ℝ)) * ∑ i : Fin seeds,
        ((encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.1.card : ℝ)) := by
    dsimp only [expA]
    refine Finset.sum_congr rfl fun S0 _ => ?_
    congr 2
    exact (Fintype.sum_equiv eqOm
      (fun i => ((encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.1.card : ℝ))
      (fun om => ((encTrace (qOn om S0) om.2 nr S0.1 R).2.1.card : ℝ)) fun _ => rfl).symm
  have hd_eq : ∑ p : Fin seeds × SubM, μProd p * ((B p.1 p.2).card : ℝ) = (m : ℝ) - expA := by
    have hcard_B : ∀ i S0, ((B i S0).card : ℝ) =
        (m : ℝ) - ((encTrace (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 R).2.1.card : ℝ) := by
      intro i S0
      have hinv := encTrace_invariants (qOn (eqOm i) S0) (eqOm i).2 nr S0.1 (hnr0.trans S0.2.symm)
        hstep R le_rfl
      rw [Finset.card_sdiff_of_subset hinv.2.1, S0.2,
        Nat.cast_sub ((Finset.card_le_card hinv.2.1).trans S0.2.le)]
    calc
      ∑ p : Fin seeds × SubM, μProd p * ((B p.1 p.2).card : ℝ)
          = ∑ p : Fin seeds × SubM, (μProd p * (m : ℝ) -
              μProd p * ((encTrace (qOn (eqOm p.1) p.2) (eqOm p.1).2 nr p.2.1 R).2.1.card : ℝ)) := by
            refine Finset.sum_congr rfl fun p _ => ?_; rw [hcard_B p.1 p.2]; ring
      _ = (∑ p : Fin seeds × SubM, μProd p) * (m : ℝ) -
            ∑ p : Fin seeds × SubM,
              μProd p * ((encTrace (qOn (eqOm p.1) p.2) (eqOm p.1).2 nr p.2.1 R).2.1.card : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (m : ℝ) - expA := by
            rw [hμProd_sum, one_mul, hexpA_swap]; congr 1
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun S0 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [μProd, μ]; ring
  have hlem4 := knpw17_lemma4_bits_saving hm_pos hm_lt_n h2m_le_n μProd hμProd_nn hμProd_sum
    (fun p => (B p.1 p.2).card) (fun p => hB_le p.1 p.2) hd_eq.le
  have hdiff_eq :
      (∑ x : Fin seeds, μ x * ((1 / (Nat.choose n m : ℝ)) *
          ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2)) +
        ∑ p : Fin seeds × SubM, μProd p *
          ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B p.1 p.2).card : ℝ)) / Real.log 2) =
        Real.log (Nat.choose n m : ℝ) / Real.log 2 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Fin seeds,
        μ x * ((1 / (Nat.choose n m : ℝ)) *
            ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2) +
          ∑ S : SubM, μProd (x, S) *
            ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B x S).card : ℝ)) / Real.log 2) =
          μ x * (Real.log (Nat.choose n m : ℝ) / Real.log 2) := fun x => by
      dsimp only [μProd]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ S : SubM,
          μ x * ((1 / (Nat.choose n m : ℝ)) * (Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2)) +
            μ x * (1 / (Nat.choose n m : ℝ)) *
              ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B x S).card : ℝ)) / Real.log 2) =
            μ x * ((1 / (Nat.choose n m : ℝ)) * (Real.log (Nat.choose n m : ℝ) / Real.log 2)) := fun S => by
        ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, hSubM_card, nsmul_eq_mul]
      field_simp [hcho_pos.ne']
    calc
      (∑ x : Fin seeds, μ x * ((1 / (Nat.choose n m : ℝ)) *
          ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2)) +
        ∑ x : Fin seeds, ∑ S : SubM, μProd (x, S) *
          ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B x S).card : ℝ)) / Real.log 2)
          = ∑ x : Fin seeds, (μ x * ((1 / (Nat.choose n m : ℝ)) *
              ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2) +
            ∑ S : SubM, μProd (x, S) *
              ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B x S).card : ℝ)) / Real.log 2)) :=
            Finset.sum_add_distrib.symm
      _ = ∑ x : Fin seeds, μ x * (Real.log (Nat.choose n m : ℝ) / Real.log 2) :=
          Finset.sum_congr rfl fun x _ => h1 x
      _ = Real.log (Nat.choose n m : ℝ) / Real.log 2 := by rw [← Finset.sum_mul, hμ_sum, one_mul]
  linarith [hlem2, hlem4, hdiff_eq]

/-- Opaque finite-fiber identity relating the probability of a good Boolean trace outcome `b`
to `1` minus the expected bad-event weight `fBad` under marginal `g`. -/
theorem knpw17_t2_prob_fiber_identity {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] [Nonempty α] [Nonempty β]
    (g : α → β → γ) (b : α → β → Bool) (fBad : α → γ → Bool)
    (hok : ∀ x y, b x y = !fBad x (g x y)) :
    (∑ xy : α × γ, if fBad xy.1 xy.2 = true then
        ((Finset.univ.filter fun y : β => g xy.1 y = xy.2).card : ℝ) /
          ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) else 0) =
      1 - (1 / (Fintype.card (α × β) : ℝ)) *
        ∑ om : α × β, if b om.1 om.2 then (1 : ℝ) else 0 := by
  classical
  have ha : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have hb : Fintype.card β ≠ 0 := Fintype.card_ne_zero
  have hseeds_eq : (Fintype.card (α × β) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by
    simp [Fintype.card_prod]
  have hseeds_ne : (Fintype.card (α × β) : ℝ) ≠ 0 := by
    rw [hseeds_eq]; exact mul_ne_zero (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)
  rw [Fintype.sum_prod_type]
  have hpart_bad : ∀ x : α,
      (∑ t : γ, if fBad x t = true then
          ((Finset.univ.filter fun y : β => g x y = t).card : ℝ) /
            ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) else 0) =
        ((Finset.univ.filter fun y : β => b x y = false).card : ℝ) /
          (Fintype.card (α × β) : ℝ) := by
    intro x
    have hfib := card_filter_eq_sum_fibers (Finset.univ : Finset β)
      (fun y => b x y = false) (fun y => g x y) (Finset.univ : Finset γ) (fun _ _ _ => Finset.mem_univ _)
    have hfib_cast : ((Finset.univ.filter fun y : β => b x y = false).card : ℝ) =
        ∑ t : γ, ((Finset.univ.filter fun y : β => b x y = false ∧ g x y = t).card : ℝ) := by
      rw [hfib]; push_cast; rfl
    rw [hfib_cast, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hf : fBad x t = true
    · simp only [hf, ↓reduceIte, hseeds_eq]
      refine congrArg (fun s : Finset β =>
        (s.card : ℝ) / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))) ?_
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; refine ⟨?_, h⟩; rw [hok, h, hf]; rfl
      · intro ⟨_, h⟩; exact h
    · have hff : fBad x t = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.false_eq_true, ↓reduceIte]
      have h0 : (Finset.univ.filter fun y : β => b x y = false ∧ g x y = t).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ ⟨hf0, heq⟩
        rw [hok, heq, hff] at hf0
        simp at hf0
      rw [h0, Nat.cast_zero, zero_div]
  simp_rw [hpart_bad]
  rw [← Finset.sum_div]
  have hcomp :
      (∑ om : α × β, if b om.1 om.2 then (1 : ℝ) else 0) +
        (∑ om : α × β, if b om.1 om.2 = false then (1 : ℝ) else 0) =
        (Fintype.card (α × β) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ om : α × β,
        (if b om.1 om.2 then (1 : ℝ) else 0) +
          (if b om.1 om.2 = false then (1 : ℝ) else 0) = 1 :=
      fun om => by cases b om.1 om.2 <;> norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcnt_f :
      (∑ x : α, ((Finset.univ.filter fun y : β => b x y = false).card : ℝ)) =
        ∑ om : α × β, if b om.1 om.2 = false then (1 : ℝ) else 0 := by
    simp_rw [Finset.card_filter, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    exact (Fintype.sum_prod_type fun om : α × β =>
      if b om.1 om.2 = false then (1 : ℝ) else 0).symm
  rw [hcnt_f]
  have h1s : (∑ om : α × β, if b om.1 om.2 = false then (1 : ℝ) else 0) / (Fintype.card (α × β) : ℝ) =
      1 - (1 / (Fintype.card (α × β) : ℝ)) *
        ∑ om : α × β, if b om.1 om.2 then (1 : ℝ) else 0 := by
    have hcomp' :
        (∑ om : α × β, if b om.1 om.2 = false then (1 : ℝ) else 0) =
          (Fintype.card (α × β) : ℝ) - ∑ om : α × β, if b om.1 om.2 then (1 : ℝ) else 0 := by
      linarith [hcomp]
    rw [hcomp', sub_div, div_self hseeds_ne]
    ring
  exact h1s

/-- Per-round bit-emission probability lower bound (`Lemma 4` MI + `Lemma 1` adaptivity) for a
fixed subset `S0 : Finset (Fin n)` (`m := S0.card`) and round `r < R`. -/
theorem knpw17_t2_round_success_prob_lb {n K R r : Nat} {δ' : ℝ}
    (hδ0 : 0 < δ') (hδ1 : δ' < 1) (hK : 3 ≤ K) (hrR : r < R)
    (S0 : Finset (Fin n)) (hS0_pos' : 0 < S0.card)
    (hR_bd_m : 4 * (K : ℝ) * (2 : ℝ) ^ ((R : ℝ) / (K : ℝ)) ≤ (S0.card : ℝ))
    (P : UnifOneWayRandRelProtocol (Assignment n) (Assignment n × Nat) (Fin n))
    (hP : P.SolvesRelWithError (URSubsetSizeRel n) δ') :
    let nr : Nat → Nat := fun i => Nat.floor ((S0.card : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
    let qS0 : Fin P.numCoins → Finset (Fin n) → Fin n := fun x C =>
      P.bob x (P.alice x (indAssign S0)) (indAssign C, S0.card)
    let seeds := Fintype.card (Fin P.numCoins × Equiv.Perm (Fin n))
    1 - (6 * (K : ℝ) + 1) / (Real.log (1 / δ') / Real.log 2) ≤
      (1 / (seeds : ℝ)) *
        ∑ om : Fin P.numCoins × Equiv.Perm (Fin n),
          if (encTrace (qS0 om.1) om.2 nr S0 R).2.2 r then (1 : ℝ) else 0 := by
  classical
  have : Nonempty (Fin P.numCoins) := Fin.pos_iff_nonempty.mp P.numCoins_pos
  intro nr qS0 seeds
  have hbd_r : 4 * (K : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) ≤ (S0.card : ℝ) := by
    have hexp : (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) ≤ (2 : ℝ) ^ ((R : ℝ) / (K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right
        (by exact_mod_cast hrR.le) (by positivity))
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans hR_bd_m
  have hstep_R : ∀ j < R, nr (j + 1) + 2 ≤ nr j := fun j hj =>
    knpw17_nr_step_gap hK hS0_pos' hR_bd_m hj
  have hstep_r : ∀ j < r, nr (j + 1) + 2 ≤ nr j := fun j hj => hstep_R j (lt_trans hj hrR)
  have hnrR_ge12 : 12 ≤ nr R := knpw17_nr_ge_twelve hK hR_bd_m
  have hnr_mono : nr R ≤ nr r := by
    suffices h : ∀ k : Nat, r ≤ k → k ≤ R → nr k ≤ nr r from h R hrR.le le_rfl
    intro k hrk hkR
    induction k, hrk using Nat.le_induction with
    | base => exact le_rfl
    | succ q hq ih => have := hstep_R q (by omega); have := ih (by omega); omega
  have hnr_r_pos : 0 < nr r := lt_of_lt_of_le (by omega : 0 < 12) (hnrR_ge12.trans hnr_mono)
  have hnr_le_S0 : nr r ≤ S0.card := by
    suffices h : ∀ k ≤ r, nr k ≤ S0.card from h r le_rfl
    intro k hk; induction k with
    | zero => simp [nr]
    | succ t ih => have := hstep_r t (by omega); have := ih (by omega); omega
  have hlem4_mi := knpw17_lemma4_mutual_info_le_6K hK qS0 S0 hS0_pos' hbd_r
  dsimp only at hlem4_mi
  let SubT := {T : Finset (Fin n) // T ⊆ S0 ∧ T.card = nr r}
  let pXS : Fin P.numCoins × SubT → ℝ := fun xT =>
    ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
        (encTrace (qS0 xT.1) perm nr S0 r).1 = xT.2.1).card : ℝ) /
      ((P.numCoins : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))
  have hSubT_ne : Nonempty SubT := by
    obtain ⟨T, hT1, hT2⟩ := Finset.exists_subset_card_eq hnr_le_S0
    exact ⟨⟨T, hT1, hT2⟩⟩
  let fBad : Fin P.numCoins → SubT → Bool := fun x T =>
    !decide (P.bob x (P.alice x (indAssign S0)) (indAssign (S0 \ T.1), S0.card) ∈ T.1)
  have hfBad_bd : ∀ T : SubT,
      (∑ x : Fin P.numCoins, if fBad x T = true then @unifDist (Fin P.numCoins) _ x else 0) ≤ δ' := by
    intro T
    have hT_pos : 0 < T.1.card := by rw [T.2.2]; exact hnr_r_pos
    have hex : ∃ o, URSubsetSizeRel n (indAssign S0) (indAssign (S0 \ T.1), S0.card) o := by
      obtain ⟨o, ho⟩ := Finset.card_pos.mp hT_pos
      refine ⟨o, ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [suppSet_indAssign, suppSet_indAssign]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
          have h1 : o ∈ S0 \ T.1 := by rw [heq]; exact T.2.1 ho
          exact (Finset.mem_sdiff.mp h1).2 ho⟩
      · rw [suppSet_indAssign]
      · simp [indAssign, T.2.1 ho]
      · simp [indAssign, ho]
    have hsol := hP (indAssign S0) (indAssign (S0 \ T.1), S0.card) hex
    have hfail_eq :
        (∑ x : Fin P.numCoins, if fBad x T = true then @unifDist (Fin P.numCoins) _ x else 0) =
          1 - P.successProbRel (URSubsetSizeRel n) (indAssign S0) (indAssign (S0 \ T.1), S0.card) := by
      unfold UnifOneWayRandRelProtocol.successProbRel unifDist
      rw [eq_sub_iff_add_eq, Finset.card_filter]
      push_cast
      simp only [Fintype.card_fin]
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      calc
        ∑ x : Fin P.numCoins,
            ((if fBad x T = true then 1 / (P.numCoins : ℝ) else 0) +
              (if URSubsetSizeRel n (indAssign S0) (indAssign (S0 \ T.1), S0.card)
                  (P.bob x (P.alice x (indAssign S0)) (indAssign (S0 \ T.1), S0.card))
                  then (1 : ℝ) else 0) / (P.numCoins : ℝ))
            = ∑ _x : Fin P.numCoins, (P.numCoins : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only [fBad]
              by_cases hmem : P.bob x (P.alice x (indAssign S0)) (indAssign (S0 \ T.1), S0.card) ∈ T.1
              · have hrel : URSubsetSizeRel n (indAssign S0) (indAssign (S0 \ T.1), S0.card)
                    (P.bob x (P.alice x (indAssign S0)) (indAssign (S0 \ T.1), S0.card)) :=
                  ⟨hex.choose_spec.1, by simp [indAssign, T.2.1 hmem], by simp [indAssign, hmem]⟩
                simp only [hmem, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hrel, zero_add, one_div]
              · have hnot : ¬ URSubsetSizeRel n (indAssign S0) (indAssign (S0 \ T.1), S0.card)
                    (P.bob x (P.alice x (indAssign S0)) (indAssign (S0 \ T.1), S0.card)) := fun h => by
                  apply hmem
                  have hx : P.bob x (P.alice x (indAssign S0)) (indAssign (S0 \ T.1), S0.card) ∈ S0 := by
                    simpa [indAssign] using h.2.1
                  have hy : P.bob x (P.alice x (indAssign S0)) (indAssign (S0 \ T.1), S0.card) ∉ S0 \ T.1 := by
                    simpa [indAssign] using h.2.2
                  by_contra hnt; exact hy (Finset.mem_sdiff.mpr ⟨hx, hnt⟩)
                simp only [hmem, decide_false, Bool.not_false, ↓reduceIte, hnot, zero_div, add_zero, one_div]
        _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr P.numCoins_pos.ne')
    linarith
  have hlem1 := knpw17_lemma1_adaptivity pXS hlem4_mi.1 hlem4_mi.2.1 fBad hδ0 hδ1 hfBad_bd
  have hq_le_mi :
      (∑ xy : Fin P.numCoins × SubT, if fBad xy.1 xy.2 = true then pXS xy else 0) ≤
        (6 * (K : ℝ) + 1) / (Real.log (1 / δ') / Real.log 2) := by
    have h1 := hlem1.2
    have h2 : entropy (pairMargB fun Tx : SubT × Fin P.numCoins => pXS (Tx.2, Tx.1)) -
        condEntropyPair (fun Tx : SubT × Fin P.numCoins => pXS (Tx.2, Tx.1)) ≤
        (6 * (K : ℝ)) * Real.log 2 := by
      have hraw := hlem4_mi.2.2
      push_cast at hraw
      exact hraw
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogd_pos : 0 < Real.log (1 / δ') / Real.log 2 :=
      div_pos (Real.log_pos ((one_lt_div hδ0).mpr hδ1)) hlog2_pos
    have hnum : (entropy (pairMargB fun Tx : SubT × Fin P.numCoins => pXS (Tx.2, Tx.1)) -
        condEntropyPair (fun Tx : SubT × Fin P.numCoins => pXS (Tx.2, Tx.1))) / Real.log 2 + 1 ≤
        6 * (K : ℝ) + 1 := by
      have hd := (div_le_iff₀ hlog2_pos).mpr h2
      linarith
    exact h1.trans (div_le_div_of_nonneg_right hnum hlogd_pos.le)
  have hinv_r : ∀ (x : Fin P.numCoins) (perm : Equiv.Perm (Fin n)),
      (encTrace (qS0 x) perm nr S0 r).1 ⊆ S0 ∧ (encTrace (qS0 x) perm nr S0 r).1.card = nr r :=
    fun x perm =>
      let h := encTrace_invariants (qS0 x) perm nr S0 (by simp [nr]) hstep_r r le_rfl
      ⟨h.1, h.2.2.2.1⟩
  have hok_eq : ∀ (x : Fin P.numCoins) (perm : Equiv.Perm (Fin n)),
      (encTrace (qS0 x) perm nr S0 R).2.2 r =
        !fBad x ⟨(encTrace (qS0 x) perm nr S0 r).1,
          (hinv_r x perm).1, (hinv_r x perm).2⟩ := by
    intro x perm
    have hb_step : (encTrace (qS0 x) perm nr S0 R).2.2 r =
        (encTrace (qS0 x) perm nr S0 (r + 1)).2.2 r := by
      suffices h : ∀ k : Nat, r < k → (encTrace (qS0 x) perm nr S0 k).2.2 r =
          (encTrace (qS0 x) perm nr S0 (r + 1)).2.2 r from h R hrR
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ q hq ih =>
          change (if r = q then _ else (encTrace (qS0 x) perm nr S0 q).2.2 r) =
            (encTrace (qS0 x) perm nr S0 (r + 1)).2.2 r
          simp only [show r ≠ q by omega, ↓reduceIte]
          exact ih
    rw [hb_step]
    dsimp only [encTrace, fBad, qS0]
    simp only [↓reduceIte, Bool.not_not]
  have : Nonempty (Equiv.Perm (Fin n)) := ⟨Equiv.refl _⟩
  have hq_eq_raw := knpw17_t2_prob_fiber_identity
    (fun (x : Fin P.numCoins) (perm : Equiv.Perm (Fin n)) =>
      (⟨(encTrace (qS0 x) perm nr S0 r).1, (hinv_r x perm).1, (hinv_r x perm).2⟩ : SubT))
    (fun x perm => (encTrace (qS0 x) perm nr S0 R).2.2 r)
    fBad hok_eq
  have hpXS_cast : (∑ xy : Fin P.numCoins × SubT, if fBad xy.1 xy.2 = true then pXS xy else 0) =
      ∑ xy : Fin P.numCoins × SubT, if fBad xy.1 xy.2 = true then
        ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          (⟨(encTrace (qS0 xy.1) perm nr S0 r).1,
            (hinv_r xy.1 perm).1, (hinv_r xy.1 perm).2⟩ : SubT) = xy.2).card : ℝ) /
          ((Fintype.card (Fin P.numCoins) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hf : fBad xy.1 xy.2 = true
    · simp only [hf, ↓reduceIte, pXS, Fintype.card_fin]
      refine congrArg (fun s : Finset (Equiv.Perm (Fin n)) =>
        (s.card : ℝ) / ((P.numCoins : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)))
        (Finset.ext fun perm => by simp [Subtype.ext_iff])
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
  rw [hpXS_cast] at hq_le_mi
  dsimp only [seeds]
  linarith [hq_le_mi, hq_eq_raw]

/-- **KNPW17 Theorem 2 (Uniform-Coin `URSubsetSizeRel` Core, `[KNPW17-E3]`):**
Any uniform-coin one-way protocol solving `URSubsetSizeRel n` with error `δ'` (`63 ≤ t' := log₂(1/δ')`,
`64 * t' ≤ n`) must send `msgBits ≥ (1 / 1536) * t' * log₂²(n / t')`. -/
theorem knpw17_theorem2_unif_urSubsetSize_lb {n : Nat} {δ' : ℝ}
    (hδ0 : 0 < δ') (hδ1 : δ' < 1)
    (ht' : 63 ≤ Real.log (1 / δ') / Real.log 2)
    (hnt' : 64 * (Real.log (1 / δ') / Real.log 2) ≤ (n : ℝ))
    (P : UnifOneWayRandRelProtocol (Assignment n) (Assignment n × Nat) (Fin n))
    (hP : P.SolvesRelWithError (URSubsetSizeRel n) δ') :
    ((1 / 1536 : ℝ) * (Real.log (1 / δ') / Real.log 2) *
      (Real.log ((n : ℝ) / (Real.log (1 / δ') / Real.log 2)) / Real.log 2) ^ 2) ≤
      (P.msgBits : ℝ) := by
  classical
  let t' := Real.log (1 / δ') / Real.log 2
  set m := Nat.floor (Real.sqrt ((n : ℝ) * t'))
  set K := Nat.floor (t' / 16)
  set R := Nat.floor ((K : ℝ) * (Real.log ((m : ℝ) / (4 * (K : ℝ))) / Real.log 2))
  set logN := Real.log ((n : ℝ) / t') / Real.log 2
  obtain ⟨hm_ge504, h2m_le_n, hm_lt_n, hm_frac, hm_le_sqrt, hK_ge3, hK_ub, hK_lb⟩ :=
    knpw17_t2_mK_bounds ht' hnt'
  obtain ⟨hR_bd_m, _, _, hR_lb_t, hclog_le, hR_le_sixth, hlog_nm, h19⟩ :=
    knpw17_t2_R_and_ratio ht' hnt' hm_ge504 hm_lt_n hm_frac hm_le_sqrt h2m_le_n hK_ge3 hK_ub hK_lb rfl
  have hm_pos : 1 ≤ m := Nat.le_trans (by decide) hm_ge504
  have hm_le_n : m ≤ n := Nat.le_of_lt hm_lt_n
  have hstep : ∀ j < R,
      Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ))) + 2 ≤
        Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / (K : ℝ))) := fun j hj =>
    knpw17_nr_step_gap hK_ge3 (by omega : 0 < m) hR_bd_m hj
  have hcomb_1 := knpw17_t2_source_coding_expect_gap hm_pos hm_lt_n h2m_le_n hK_ge3 hR_bd_m P
  dsimp only at hcomb_1
  let SubM := {S : Finset (Fin n) // S.card = m}
  let Om := Fin P.numCoins × Equiv.Perm (Fin n)
  let seeds := Fintype.card Om
  let nr : Nat → Nat := fun i => Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
  let qOn : Om → SubM → Finset (Fin n) → Fin n := fun om S0 C =>
    P.bob om.1 (P.alice om.1 (indAssign S0.1)) (indAssign C, m)
  let expA : ℝ := ∑ S0 : SubM, (1 / (Nat.choose n m : ℝ)) *
    ((1 / (seeds : ℝ)) * ∑ om : Om, ((encTrace (qOn om S0) om.2 nr S0.1 R).2.1.card : ℝ))
  have hper_S0 : ∀ S0 : SubM,
      (R : ℝ) * (1 - (6 * (K : ℝ) + 1) / t') ≤
        (1 / (seeds : ℝ)) * ∑ om : Om, ((encTrace (qOn om S0) om.2 nr S0.1 R).2.1.card : ℝ) := by
    intro S0
    have hcard_sum : ∀ om : Om,
        ((encTrace (qOn om S0) om.2 nr S0.1 R).2.1.card : ℝ) =
          ∑ r ∈ Finset.range R, if (encTrace (qOn om S0) om.2 nr S0.1 R).2.2 r then (1 : ℝ) else 0 :=
      fun om => by
        have hnr0 : nr 0 = S0.1.card := by simp [nr, S0.2]
        have hinv := encTrace_invariants (qOn om S0) om.2 nr S0.1 hnr0 hstep R le_rfl
        exact_mod_cast hinv.2.2.2.2.1
    have hswap :
        (1 / (seeds : ℝ)) * ∑ om : Om, ((encTrace (qOn om S0) om.2 nr S0.1 R).2.1.card : ℝ) =
          ∑ r ∈ Finset.range R, (1 / (seeds : ℝ)) *
            ∑ om : Om, if (encTrace (fun C => P.bob om.1 (P.alice om.1 (indAssign S0.1))
              (indAssign C, S0.1.card)) om.2 (fun i => Nat.floor ((S0.1.card : ℝ) *
              (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))) S0.1 R).2.2 r then (1 : ℝ) else 0 := by
      simp_rw [hcard_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 2; ext om; simp only [qOn, nr, S0.2]
    rw [hswap]
    calc
      (R : ℝ) * (1 - (6 * (K : ℝ) + 1) / t')
          = ∑ _r ∈ Finset.range R, (1 - (6 * (K : ℝ) + 1) / t') := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range R, (1 / (seeds : ℝ)) *
            ∑ om : Om, if (encTrace (fun C => P.bob om.1 (P.alice om.1 (indAssign S0.1))
              (indAssign C, S0.1.card)) om.2 (fun i => Nat.floor ((S0.1.card : ℝ) *
              (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))) S0.1 R).2.2 r then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrR : r < R := Finset.mem_range.mp hr
          have hS0_pos' : 0 < S0.1.card := by rw [S0.2]; omega
          have hbd' : 4 * (K : ℝ) * (2 : ℝ) ^ ((R : ℝ) / (K : ℝ)) ≤ (S0.1.card : ℝ) := by
            rw [S0.2]; exact hR_bd_m
          dsimp only [seeds, Om, t']
          exact knpw17_t2_round_success_prob_lb hδ0 hδ1 hK_ge3 hrR S0.1 hS0_pos' hbd' P hP
  have hSubM_card : Fintype.card SubM = Nat.choose n m := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun S : Finset (Fin n) => S.card = m) =
        (Finset.univ : Finset (Fin n)).powersetCard m := by ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcho_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le_n)
  have hexpA_lb : (R : ℝ) * (1 - (6 * (K : ℝ) + 1) / t') ≤ expA := by
    calc
      (R : ℝ) * (1 - (6 * (K : ℝ) + 1) / t')
          = ∑ _S0 : SubM, (1 / (Nat.choose n m : ℝ)) * ((R : ℝ) * (1 - (6 * (K : ℝ) + 1) / t')) := by
            rw [Finset.sum_const, Finset.card_univ, hSubM_card, nsmul_eq_mul]
            field_simp [hcho_pos.ne']
      _ ≤ expA := Finset.sum_le_sum fun S0 _ =>
            mul_le_mul_of_nonneg_left (hper_S0 S0) (by positivity)
  have hexpA_nn : 0 ≤ expA :=
    Finset.sum_nonneg fun S0 _ => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun om _ => Nat.cast_nonneg _))
  have hRlog_nn : 0 ≤ logN := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_nonneg (Real.log_nonneg (by linarith [show (64 : ℝ) ≤ (n : ℝ) / t' from
      (le_div_iff₀ (by linarith : 0 < t')).mpr hnt'])) hlog2_pos.le
  have hcomb_2 : (1 - (6 * (K : ℝ) + 1) / t') * (11 / 24 : ℝ) * ((R : ℝ) * logN) ≤
      (P.msgBits : ℝ) + (R : ℝ) + (Nat.clog 2 (R + 1) : ℝ) + 1 := by
    have h1 := mul_le_mul hexpA_lb hlog_nm (mul_nonneg (by norm_num) hRlog_nn) hexpA_nn
    have h2 := h1.trans hcomb_1
    have heq : (1 - (6 * (K : ℝ) + 1) / t') * (11 / 24 : ℝ) * ((R : ℝ) * logN) =
        ((R : ℝ) * (1 - (6 * (K : ℝ) + 1) / t')) * ((11 / 24 : ℝ) * logN) := by ring
    exact heq ▸ h2
  have hR_nn : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have h1124 : ((1 / 9 : ℝ) - 1 / 12) * ((R : ℝ) * logN) ≤ (P.msgBits : ℝ) := by
    have h9 : (1 / 9 : ℝ) * ((R : ℝ) * logN) ≤
        ((1 - (6 * (K : ℝ) + 1) / t') * (11 / 24 : ℝ) - 1 / 6) * ((R : ℝ) * logN) :=
      mul_le_mul_of_nonneg_right h19 (mul_nonneg hR_nn hRlog_nn)
    rw [sub_mul] at h9
    have hR6' : (R : ℝ) ≤ (1 / 6 : ℝ) * ((R : ℝ) * logN) := by rw [← mul_assoc]; exact hR_le_sixth
    have hcl' : (Nat.clog 2 (R + 1) : ℝ) + 1 ≤ (1 / 12 : ℝ) * ((R : ℝ) * logN) := by
      rw [← mul_assoc]; exact hclog_le
    linarith only [h9, hcomb_2, hR6', hcl']
  calc
    (1 / 1536 : ℝ) * t' * logN ^ 2
        = ((1 / 9 : ℝ) - 1 / 12) * (((3 / 128 : ℝ) * t' * logN) * logN) := by ring
    _ ≤ ((1 / 9 : ℝ) - 1 / 12) * ((R : ℝ) * logN) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR_lb_t hRlog_nn) (by norm_num)
    _ ≤ (P.msgBits : ℝ) := h1124

/-- **KNPW17 Theorem 2 (Public-Coin `URSubsetSizeRel` Lower Bound, `[KNPW17-E3]`):**
Every `HasOneWayRandRelCost (URSubsetSizeRel n) c δ` protocol with `64 ≤ log₂(1/δ)` and
`64 log₂(1/δ) ≤ n` satisfies `(1 / 2048) * log₂(1/δ) * log₂²(n / log₂(1/δ)) ≤ c`. -/
theorem knpw17_theorem2_urSubsetSize_lb {n c : Nat} {δ : ℝ} (hδ0 : 0 < δ)
    (ht : 64 ≤ Real.log (1 / δ) / Real.log 2)
    (hnt : 64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ))
    (hR : HasOneWayRandRelCost (URSubsetSizeRel n) c δ) :
    (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
      (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (c : ℝ) := by
  let ε := δ / 2048
  have hε : 0 < ε := by positivity
  obtain ⟨P, hbits, hsol⟩ := oneWayRandRel_approx_unif hε hR
  let δ' := δ + ε
  have hδ'0 : 0 < δ' := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ_lt_half : δ ≤ 1 / 2 ^ 64 := by
    have ht_mul := (le_div_iff₀ hlog2_pos).mp ht
    rw [show (64 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (64 : Nat)) from by
      rw [Real.log_pow]; norm_num] at ht_mul
    rw [Real.log_le_log_iff (by positivity) (by positivity)] at ht_mul
    rw [le_div_iff₀ hδ0] at ht_mul
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)]
    linarith [ht_mul]
  have hδ'1 : δ' < 1 := by
    have hpow64 : (2 : ℝ) ≤ (2 : ℝ) ^ 64 := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 64)
    have : δ ≤ 1 / 2 := hδ_lt_half.trans (one_div_le_one_div_of_le (by norm_num) hpow64)
    dsimp [δ', ε]; linarith
  have hratio : Real.log (2049 / 2048 : ℝ) / Real.log 2 ≤ 1 / 1024 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2049 / 2048)
    have h2 := two_thirds_le_log_two
    rw [div_le_iff₀ hlog2_pos]
    linarith
  have ht'_rel : Real.log (1 / δ) / Real.log 2 - 1 / 1024 ≤ Real.log (1 / δ') / Real.log 2 := by
    have heq : 1 / δ' = (1 / δ) / (2049 / 2048 : ℝ) := by
      dsimp [δ', ε]; field_simp [hδ0.ne']; norm_num
    rw [heq, Real.log_div (one_div_ne_zero hδ0.ne') (by norm_num), sub_div]
    linarith
  have ht'_ge63 : 63 ≤ Real.log (1 / δ') / Real.log 2 := by linarith
  have hδ'_ge : δ ≤ δ' := by dsimp [δ', ε]; linarith
  have hnt' : 64 * (Real.log (1 / δ') / Real.log 2) ≤ (n : ℝ) := by
    have hle : Real.log (1 / δ') / Real.log 2 ≤ Real.log (1 / δ) / Real.log 2 := by
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog2_pos.le
      exact one_div_le_one_div_of_le hδ0 hδ'_ge
    linarith
  have hlb := knpw17_theorem2_unif_urSubsetSize_lb hδ'0 hδ'1 ht'_ge63 hnt' P hsol
  have ht'_t : (1023 / 1024 : ℝ) * (Real.log (1 / δ) / Real.log 2) ≤
      Real.log (1 / δ') / Real.log 2 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogN_mono : Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2 ≤
      Real.log ((n : ℝ) / (Real.log (1 / δ') / Real.log 2)) / Real.log 2 := by
    have ht_pos : 0 < Real.log (1 / δ) / Real.log 2 := by linarith
    have ht'_pos : 0 < Real.log (1 / δ') / Real.log 2 := by linarith
    have hle : Real.log (1 / δ') / Real.log 2 ≤ Real.log (1 / δ) / Real.log 2 := by
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog2_pos.le
      exact one_div_le_one_div_of_le hδ0 hδ'_ge
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog2_pos.le
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) ht'_pos hle
  have hlogN_nn : 0 ≤ Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2 := by
    have ht_pos : 0 < Real.log (1 / δ) / Real.log 2 := by linarith
    exact div_nonneg (Real.log_nonneg ((one_le_div ht_pos).mpr (by linarith))) hlog2_pos.le
  have hsq : (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤
      (Real.log ((n : ℝ) / (Real.log (1 / δ') / Real.log 2)) / Real.log 2) ^ 2 :=
    pow_le_pow_left₀ hlogN_nn hlogN_mono 2
  have hmain : (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
      (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤
      (1 / 1536 : ℝ) * (Real.log (1 / δ') / Real.log 2) *
        (Real.log ((n : ℝ) / (Real.log (1 / δ') / Real.log 2)) / Real.log 2) ^ 2 := by
    have h1 : (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) ≤
        (1 / 1536 : ℝ) * (Real.log (1 / δ') / Real.log 2) := by linarith
    exact mul_le_mul h1 hsq (by positivity) (by positivity)
  have hbits_r : (P.msgBits : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbits
  exact hmain.trans (hlb.trans hbits_r)

/-- **KNPW17 Theorem 2 for `URSubsetRel` (`[KNPW17-E3]`):**
`R^{→,pub}_δ(UR^⊂_n) ≥ (1 / 2048) log₂(1/δ) log₂²(n / log₂(1/δ))`. -/
theorem knpw17_theorem2_urSubset_lb {n c : Nat} {δ : ℝ} (hδ0 : 0 < δ)
    (ht : 64 ≤ Real.log (1 / δ) / Real.log 2)
    (hnt : 64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ))
    (hR : HasOneWayRandRelCost (URSubsetRel n) c δ) :
    (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
      (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (c : ℝ) :=
  knpw17_theorem2_urSubsetSize_lb hδ0 ht hnt (urSubset_reduces_to_urSubsetSize hR)

/-- **KNPW17 Theorem 2 for `URRel` (`[KNPW17-E3]`):**
`R^{→,pub}_δ(UR_n) ≥ (1 / 2048) log₂(1/δ) log₂²(n / log₂(1/δ))`. -/
theorem knpw17_theorem2_urRel_lb {n c : Nat} {δ : ℝ} (hδ0 : 0 < δ)
    (ht : 64 ≤ Real.log (1 / δ) / Real.log 2)
    (hnt : 64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ))
    (hR : HasOneWayRandRelCost (URRel n) c δ) :
    (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
      (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (c : ℝ) :=
  knpw17_theorem2_urSubset_lb hδ0 ht hnt (urRel_reduces_to_urSubset hR)

/-! ## Section 2: Repaired KNPW17 Theorem 3 (`≥ (1/200)(1 - δ) k log₂²(n/k)`, `[KNPW17-E4]`) -/

/-- Equivalence splitting coordinate `i : Fin n` out of `Fin n → α`. -/
def coordSplitEquiv {n : Nat} {α : Type} (i : Fin n) :
    (Fin n → α) ≃ α × ({j : Fin n // j ≠ i} → α) where
  toFun f := (f i, fun j => f j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv f := by funext j; by_cases h : j = i <;> simp [h]
  right_inv p := by
    rcases p with ⟨a, r⟩
    exact Prod.ext (by simp) (funext fun j => by simp [j.2])

/-- Equivalence splitting two distinct coordinates `i₁ ≠ i₂ : Fin n` out of `Fin n → α`. -/
def twoCoordSplitEquiv {n : Nat} {α : Type} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    (Fin n → α) ≃ α × α × ({j : Fin n // j ≠ i₁ ∧ j ≠ i₂} → α) where
  toFun f := (f i₁, f i₂, fun j => f j.1)
  invFun p j :=
    if h1 : j = i₁ then p.1 else if h2 : j = i₂ then p.2.1 else p.2.2 ⟨j, h1, h2⟩
  left_inv f := by
    funext j
    by_cases h1 : j = i₁
    · simp [h1]
    · by_cases h2 : j = i₂ <;> simp [h1, h2, hne.symm]
  right_inv p := by
    rcases p with ⟨a, b, r⟩
    exact Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) (funext fun j => by
      dsimp only; simp [j.2.1, j.2.2]))

/-- Equivalence splitting round `r0 : Fin R` out of coin tables `Fin n → Fin R → Bool`. -/
def roundSliceEquiv {n R : Nat} (r0 : Fin R) :
    (Fin n → Fin R → Bool) ≃ (Fin n → Bool) × (Fin n → ({j : Fin R // j ≠ r0} → Bool)) where
  toFun σ := (fun i => σ i r0, fun i j => σ i j.1)
  invFun p i j := if h : j = r0 then p.1 i else p.2 i ⟨j, h⟩
  left_inv σ := by funext i j; by_cases h : j = r0 <;> simp [h]
  right_inv p := by
    rcases p with ⟨c, rest⟩
    exact Prod.ext (funext fun i => by simp) (funext fun i => funext fun j => by simp [j.2])

/-- Cardinality of `{j : Fin n // j ≠ i}` equals `n - 1`. -/
theorem card_ne_fin {n : Nat} (i : Fin n) : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
  classical
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun j : Fin n => j ≠ i) = (Finset.univ \ {i} : Finset (Fin n)) := by
    ext j; simp
  rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)),
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

/-- Cardinality of `{S : Finset (Fin n) // S.card = m}` equals `Nat.choose n m`. -/
theorem card_subM_eq (n m : Nat) :
    Fintype.card {S : Finset (Fin n) // S.card = m} = Nat.choose n m := by
  classical
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun S : Finset (Fin n) => S.card = m) =
      (Finset.univ : Finset (Fin n)).powersetCard m := by ext S; simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Equivalence between `r`-prefix-all-true round vectors `Fin R → Bool` and `Fin (R - r) → Bool`. -/
def prefixTrueEquiv {R : Nat} (r : Nat) (hr : r ≤ R) :
    {v : Fin R → Bool // ∀ j : Fin R, (j : Nat) < r → v j = true} ≃ (Fin (R - r) → Bool) where
  toFun v k := v.1 ⟨r + k.1, by omega⟩
  invFun w := ⟨fun j => if h : (j : Nat) < r then true else w ⟨j.1 - r, by omega⟩,
    fun j hj => by simp [hj]⟩
  left_inv v := by
    ext j
    by_cases h : (j : Nat) < r
    · simp [h, v.2 j h]
    · simp only [h, ↓reduceDIte]
      have heq : (⟨r + (j.1 - r), by omega⟩ : Fin R) = j :=
        Fin.ext (Nat.add_sub_of_le (not_lt.mp h))
      rw [heq]
  right_inv w := by
    funext k
    have hnot : ¬ ((⟨r + k.1, by omega⟩ : Fin R) : Nat) < r := by simp
    simp only [hnot, ↓reduceDIte]
    have heq : (⟨(r + k.1) - r, by omega⟩ : Fin (R - r)) = k :=
      Fin.ext (Nat.add_sub_cancel_left r k.1)
    rw [heq]

/-- Cardinality of `r`-prefix-all-true round vectors in `Fin R → Bool` equals `2 ^ (R - r)`. -/
theorem card_prefixTrue_eq {R r : Nat} (hr : r ≤ R) :
    (Finset.univ.filter fun v : Fin R → Bool => ∀ j : Fin R, (j : Nat) < r → v j = true).card =
      2 ^ (R - r) := by
  classical
  have h1 : (Finset.univ.filter fun v : Fin R → Bool => ∀ j : Fin R, (j : Nat) < r → v j = true).card =
      Fintype.card {v : Fin R → Bool // ∀ j : Fin R, (j : Nat) < r → v j = true} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr (prefixTrueEquiv r hr)]
  simp [Fintype.card_fun]

/-- Nested round-`r` subsampling universe `T_r(σ) ⊆ Finset.univ` from `σ : Fin n → Fin R → Bool`. -/
def subSampleAt {n R : Nat} (σ : Fin n → Fin R → Bool) (r : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ∀ j : Fin R, (j : Nat) < r → σ i j = true

/-- At round `0`, `subSampleAt σ 0 = Finset.univ`. -/
theorem subSampleAt_zero {n R : Nat} (σ : Fin n → Fin R → Bool) :
    subSampleAt σ 0 = Finset.univ := by
  ext i; simp [subSampleAt]

/-- Subsampling sets are decreasing: `r₁ ≤ r₂ → subSampleAt σ r₂ ⊆ subSampleAt σ r₁`. -/
theorem subSampleAt_antitone {n R : Nat} (σ : Fin n → Fin R → Bool) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    subSampleAt σ r₂ ⊆ subSampleAt σ r₁ := fun i hi => by
  simp only [subSampleAt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact fun j hj => hi j (lt_of_lt_of_le hj h)

/-- One-step subsampling characterization: `subSampleAt σ (r + 1)` keeps `i` iff `σ i ⟨r, hr⟩ = true`. -/
theorem mem_subSampleAt_succ {n R : Nat} (σ : Fin n → Fin R → Bool) {r : Nat} (hr : r < R)
    (i : Fin n) :
    i ∈ subSampleAt σ (r + 1) ↔ i ∈ subSampleAt σ r ∧ σ i ⟨r, hr⟩ = true := by
  simp only [subSampleAt, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h ⟨r, hr⟩ (Nat.lt_succ_self r)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact h1 j hlt
    · have hj_eq : j = ⟨r, hr⟩ := Fin.ext heq
      rw [hj_eq]; exact h2

/-- Difference characterization: `i ∈ subSampleAt σ r \ subSampleAt σ (r + 1)` iff
`i ∈ subSampleAt σ r` and `σ i ⟨r, hr⟩ = false`. -/
theorem mem_subSampleAt_diff_succ {n R : Nat} (σ : Fin n → Fin R → Bool) {r : Nat} (hr : r < R)
    (i : Fin n) :
    i ∈ subSampleAt σ r \ subSampleAt σ (r + 1) ↔
      i ∈ subSampleAt σ r ∧ σ i ⟨r, hr⟩ = false := by
  rw [Finset.mem_sdiff, mem_subSampleAt_succ σ hr i]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, Bool.eq_false_iff.mpr fun ht => h2 ⟨h1, ht⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨_, ht⟩ => by simp [h2] at ht⟩

/-- Round-`r` subsampling differences `T_{r₁} \ T_{r₁ + 1}` and `T_{r₂} \ T_{r₂ + 1}` are disjoint
whenever `r₁ ≠ r₂`. -/
theorem subSampleAt_diff_disjoint {n R : Nat} (σ : Fin n → Fin R → Bool) {r₁ r₂ : Nat}
    (hne : r₁ ≠ r₂) :
    Disjoint (subSampleAt σ r₁ \ subSampleAt σ (r₁ + 1))
      (subSampleAt σ r₂ \ subSampleAt σ (r₂ + 1)) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rcases Finset.mem_sdiff.mp hi1 with ⟨h1a, h1b⟩
  rcases Finset.mem_sdiff.mp hi2 with ⟨h2a, h2b⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h1b (subSampleAt_antitone σ (Nat.succ_le_of_lt hlt) h2a)
  · exact h2b (subSampleAt_antitone σ (Nat.succ_le_of_lt hgt) h1a)

/-- Real sum of prefix-all-true round vectors equals `(2 ^ (R - r) : ℝ)`. -/
theorem sum_prefixTrue_eq {R r : Nat} (hr : r ≤ R) :
    (∑ v : Fin R → Bool, if ∀ j : Fin R, (j : Nat) < r → v j = true then (1 : ℝ) else 0) =
      (2 ^ (R - r) : ℝ) := by
  classical
  have h1 : (∑ v : Fin R → Bool, if ∀ j : Fin R, (j : Nat) < r → v j = true then (1 : Nat) else 0) =
      (Finset.univ.filter fun v : Fin R → Bool => ∀ j : Fin R, (j : Nat) < r → v j = true).card :=
    (Finset.card_filter _ _).symm
  have h2 : (∑ v : Fin R → Bool, if ∀ j : Fin R, (j : Nat) < r → v j = true then (1 : ℝ) else 0) =
      ((∑ v : Fin R → Bool,
        if ∀ j : Fin R, (j : Nat) < r → v j = true then (1 : Nat) else 0 : Nat) : ℝ) := by
    push_cast; rfl
  rw [h2, h1, card_prefixTrue_eq hr]; push_cast; rfl

/-- Exact indicator expansion of `(S0 ∩ subSampleAt σ r).card` over `S0`. -/
theorem card_inter_subSampleAt_real {n R : Nat} (S0 : Finset (Fin n))
    (σ : Fin n → Fin R → Bool) (r : Nat) :
    ((S0 ∩ subSampleAt σ r).card : ℝ) = ∑ i ∈ S0, if i ∈ subSampleAt σ r then (1 : ℝ) else 0 := by
  classical
  have hf : S0.filter (fun i => i ∈ subSampleAt σ r) = S0 ∩ subSampleAt σ r := by ext i; simp
  rw [← hf, Finset.card_filter]; push_cast; rfl

/-- Sum of a constant real function over any `Fintype`. -/
theorem sum_fintype_const_real {α : Type} [Fintype α] (v : ℝ) :
    (∑ _x : α, v) = (Fintype.card α : ℝ) * v := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact single-coordinate survival sum over `σ : Fin n → Fin R → Bool`. -/
theorem sum_subSampleAt_single {n R r : Nat} (hr : r ≤ R) (i : Fin n) :
    (∑ σ : Fin n → Fin R → Bool, if i ∈ subSampleAt σ r then (1 : ℝ) else 0) =
      (2 ^ (n * R) : ℝ) / (2 ^ r : ℝ) := by
  classical
  have hcard_rest : Fintype.card ({j : Fin n // j ≠ i} → (Fin R → Bool)) = 2 ^ ((n - 1) * R) := by
    rw [Fintype.card_fun, card_ne_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ← pow_mul, Nat.mul_comm R (n - 1)]
  have heqv := Fintype.sum_equiv (@coordSplitEquiv n (Fin R → Bool) i)
    (fun σ => if i ∈ subSampleAt σ r then (1 : ℝ) else 0)
    (fun p => if ∀ j : Fin R, (j : Nat) < r → p.1 j = true then (1 : ℝ) else 0)
    (fun σ => by simp [coordSplitEquiv, subSampleAt])
  rw [heqv, Fintype.sum_prod_type]
  have hinner_eq :
      (∑ a : Fin R → Bool, ∑ _b : {j : Fin n // j ≠ i} → Fin R → Bool,
        if ∀ j : Fin R, (j : Nat) < r → (a, _b).1 j = true then (1 : ℝ) else 0) =
      ((2 ^ ((n - 1) * R) : Nat) : ℝ) *
        ∑ a : Fin R → Bool, if ∀ j : Fin R, (j : Nat) < r → a j = true then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    have h1 := sum_fintype_const_real (α := {j : Fin n // j ≠ i} → Fin R → Bool)
      (if ∀ j : Fin R, (j : Nat) < r → a j = true then (1 : ℝ) else 0)
    rw [hcard_rest] at h1
    exact h1
  rw [hinner_eq, sum_prefixTrue_eq hr]
  have hn_pos : 1 ≤ n := Fin.pos i
  have hpow_eq : 2 ^ ((n - 1) * R) * 2 ^ (R - r) * 2 ^ r = 2 ^ (n * R) := by
    rw [← pow_add, ← pow_add]
    congr 1
    calc
      (n - 1) * R + (R - r) + r = (R - r + r) + (n - 1) * R := by ring
      _ = R + (n - 1) * R := by rw [Nat.sub_add_cancel hr]
      _ = (1 + (n - 1)) * R := by ring
      _ = n * R := by rw [Nat.add_sub_cancel' hn_pos]
  have h2r_ne : ((2 : ℝ) ^ r) ≠ 0 := by positivity
  rw [eq_div_iff h2r_ne]
  have hpow_r := congrArg (fun t : Nat => (t : ℝ)) hpow_eq
  push_cast at hpow_r
  simpa using hpow_r

/-- Exact pair survival sum over `σ : Fin n → Fin R → Bool` for `i₁ ≠ i₂`. -/
theorem sum_subSampleAt_pair {n R r : Nat} (hr : r ≤ R) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) :
    (∑ σ : Fin n → Fin R → Bool,
      if i₁ ∈ subSampleAt σ r ∧ i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0) =
      (2 ^ (n * R) : ℝ) / (2 ^ (2 * r) : ℝ) := by
  classical
  have hcard_rest :
      Fintype.card ({j : Fin n // j ≠ i₁ ∧ j ≠ i₂} → (Fin R → Bool)) = 2 ^ ((n - 2) * R) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ← pow_mul, Nat.mul_comm R]
    congr 1; congr 1
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun j : Fin n => j ≠ i₁ ∧ j ≠ i₂) =
        (Finset.univ \ {i₁, i₂} : Finset (Fin n)) := by ext j; simp [and_comm]
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]
  have heqv := Fintype.sum_equiv (@twoCoordSplitEquiv n (Fin R → Bool) i₁ i₂ hne)
    (fun σ => if i₁ ∈ subSampleAt σ r ∧ i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0)
    (fun p =>
      if (∀ j : Fin R, (j : Nat) < r → p.1 j = true) ∧
        (∀ j : Fin R, (j : Nat) < r → p.2.1 j = true) then (1 : ℝ) else 0)
    (fun σ => by simp [twoCoordSplitEquiv, subSampleAt])
  rw [heqv, Fintype.sum_prod_type]
  have hinner_pair :
      (∑ v₁ : Fin R → Bool, ∑ x : (Fin R → Bool) × ({j : Fin n // j ≠ i₁ ∧ j ≠ i₂} → Fin R → Bool),
        if (∀ j : Fin R, (j : Nat) < r → (v₁, x).1 j = true) ∧
          (∀ j : Fin R, (j : Nat) < r → (v₁, x).2.1 j = true) then (1 : ℝ) else 0) =
      ∑ v₁ : Fin R → Bool, ∑ v₂ : Fin R → Bool,
        (if (∀ j : Fin R, (j : Nat) < r → v₁ j = true) ∧
            (∀ j : Fin R, (j : Nat) < r → v₂ j = true) then (1 : ℝ) else 0) *
          ((2 ^ ((n - 2) * R) : Nat) : ℝ) := by
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    dsimp only
    have h1 := sum_fintype_const_real (α := {j : Fin n // j ≠ i₁ ∧ j ≠ i₂} → Fin R → Bool)
      (if (∀ j : Fin R, (j : Nat) < r → v₁ j = true) ∧
        (∀ j : Fin R, (j : Nat) < r → v₂ j = true) then (1 : ℝ) else 0)
    rw [hcard_rest, mul_comm] at h1
    exact h1
  rw [hinner_pair]
  have hfactor : ∀ v₁ v₂ : Fin R → Bool,
      (if (∀ j : Fin R, (j : Nat) < r → v₁ j = true) ∧
          (∀ j : Fin R, (j : Nat) < r → v₂ j = true) then (1 : ℝ) else 0) =
        (if ∀ j : Fin R, (j : Nat) < r → v₁ j = true then (1 : ℝ) else 0) *
          (if ∀ j : Fin R, (j : Nat) < r → v₂ j = true then (1 : ℝ) else 0) := by
    intro v₁ v₂; split_ifs <;> simp_all
  calc
    ∑ v₁ : Fin R → Bool, ∑ v₂ : Fin R → Bool,
        (if (∀ j : Fin R, (j : Nat) < r → v₁ j = true) ∧
            (∀ j : Fin R, (j : Nat) < r → v₂ j = true) then (1 : ℝ) else 0) *
          ((2 ^ ((n - 2) * R) : Nat) : ℝ)
        = (∑ v₁ : Fin R → Bool, if ∀ j : Fin R, (j : Nat) < r → v₁ j = true then (1 : ℝ) else 0) *
            ((∑ v₂ : Fin R → Bool, if ∀ j : Fin R, (j : Nat) < r → v₂ j = true then (1 : ℝ) else 0) *
              ((2 ^ ((n - 2) * R) : Nat) : ℝ)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₂ _ => ?_
            rw [hfactor]; ring
    _ = ((2 ^ (R - r) : Nat) : ℝ) * ((2 ^ (R - r) : Nat) : ℝ) * ((2 ^ ((n - 2) * R) : Nat) : ℝ) := by
          rw [sum_prefixTrue_eq hr]; push_cast; ring
    _ = ((2 : ℝ) ^ (n * R)) / ((2 : ℝ) ^ (2 * r)) := by
          have hn2 : 2 ≤ n := by
            have h := Finset.one_lt_card.mpr ⟨i₁, Finset.mem_univ _, i₂, Finset.mem_univ _, hne⟩
            exact Nat.succ_le_of_lt (by simpa [Fintype.card_fin] using h)
          have hpow_eq : 2 ^ (R - r) * 2 ^ (R - r) * 2 ^ ((n - 2) * R) * 2 ^ (2 * r) = 2 ^ (n * R) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1
            have hr1 : R - r + (R - r) + (n - 2) * R + 2 * r = 2 * ((R - r) + r) + (n - 2) * R := by ring
            rw [hr1, Nat.sub_add_cancel hr]
            calc
              2 * R + (n - 2) * R = (2 + (n - 2)) * R := by ring
              _ = n * R := by rw [Nat.add_sub_cancel' hn2]
          have h2r_ne : ((2 : ℝ) ^ (2 * r)) ≠ 0 := by positivity
          rw [eq_div_iff h2r_ne]
          have hpow_r := congrArg (fun t : Nat => (t : ℝ)) hpow_eq
          push_cast at hpow_r
          simpa using hpow_r

/-- Chebyshev lower bound on subsampling survival: whenever `(S0.card : ℝ) / (2 ^ r : ℝ) ≥ 15 * k`
(`1 ≤ k`, `r ≤ R`), `Pr_σ[k ≤ (S0 ∩ subSampleAt σ r).card] ≥ 9 / 10`. -/
theorem knpw17_subSample_chebyshev_ge {n R r k : Nat} (hk : 1 ≤ k) (hr : r ≤ R)
    (S0 : Finset (Fin n)) (hmean : 15 * (k : ℝ) ≤ (S0.card : ℝ) / (2 ^ r : ℝ)) :
    (9 / 10 : ℝ) * (Fintype.card (Fin n → Fin R → Bool) : ℝ) ≤
      ∑ σ : Fin n → Fin R → Bool, if k ≤ (S0 ∩ subSampleAt σ r).card then (1 : ℝ) else 0 := by
  classical
  let Ω := Fin n → Fin R → Bool
  let N : ℝ := (2 ^ (n * R) : ℝ)
  have hcard_Ω : (Fintype.card Ω : ℝ) = N := by
    simp only [Ω, N, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
      Nat.mul_comm n R]
    norm_cast
  have hN_pos : 0 < N := by positivity
  let μ : ℝ := (S0.card : ℝ) / (2 ^ r : ℝ)
  have hexp : (∑ σ : Ω, ((S0 ∩ subSampleAt σ r).card : ℝ)) = N * μ := by
    simp_rw [card_inter_subSampleAt_real]
    rw [Finset.sum_comm]
    calc
      ∑ i ∈ S0, ∑ σ : Ω, (if i ∈ subSampleAt σ r then (1 : ℝ) else 0)
          = ∑ _i ∈ S0, (N / (2 ^ r : ℝ)) :=
            Finset.sum_congr rfl fun i _ => sum_subSampleAt_single hr i
      _ = (S0.card : ℝ) * (N / (2 ^ r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = N * μ := by dsimp [μ]; ring
  have hexp2 : (∑ σ : Ω, ((S0 ∩ subSampleAt σ r).card : ℝ) ^ 2) ≤ N * μ + N * μ ^ 2 := by
    have hsq : ∀ σ : Ω, ((S0 ∩ subSampleAt σ r).card : ℝ) ^ 2 =
        ∑ i₁ ∈ S0, ∑ i₂ ∈ S0, if i₁ ∈ subSampleAt σ r ∧ i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0 :=
      fun σ => by
        rw [card_inter_subSampleAt_real, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        by_cases ha : i₁ ∈ subSampleAt σ r <;> by_cases hb : i₂ ∈ subSampleAt σ r <;> simp [ha, hb]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hpair : ∀ i₁ ∈ S0, (∑ σ : Ω, ∑ i₂ ∈ S0,
        if i₁ ∈ subSampleAt σ r ∧ i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0) ≤
        N / (2 ^ r : ℝ) + (S0.card : ℝ) * (N / (2 ^ (2 * r) : ℝ)) := by
      intro i₁ hi₁
      rw [Finset.sum_comm]
      have hsplit : (∑ i₂ ∈ S0, ∑ σ : Ω,
          if i₁ ∈ subSampleAt σ r ∧ i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0) ≤
          ∑ i₂ ∈ S0, ((if i₂ = i₁ then N / (2 ^ r : ℝ) else 0) + N / (2 ^ (2 * r) : ℝ)) := by
        refine Finset.sum_le_sum fun i₂ _ => ?_
        by_cases heq : i₂ = i₁
        · subst heq
          have heq1 : (∑ σ : Ω,
              if i₂ ∈ subSampleAt σ r ∧ i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0) =
              N / (2 ^ r : ℝ) := by
            have heqf : (∑ σ : Ω,
                if i₂ ∈ subSampleAt σ r ∧ i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0) =
                ∑ σ : Ω, if i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun σ _ => by simp
            rw [heqf, sum_subSampleAt_single hr i₂]
          simp only [heq1, ↓reduceIte]
          linarith [show 0 ≤ N / (2 ^ (2 * r) : ℝ) by positivity]
        · simp only [heq, ↓reduceIte, zero_add]
          exact le_of_eq (sum_subSampleAt_pair hr (Ne.symm heq))
      refine hsplit.trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
        hi₁, ↓reduceIte]
    calc
      (∑ i₁ ∈ S0, ∑ σ : Ω, ∑ i₂ ∈ S0,
          if i₁ ∈ subSampleAt σ r ∧ i₂ ∈ subSampleAt σ r then (1 : ℝ) else 0)
          ≤ ∑ _i₁ ∈ S0, (N / (2 ^ r : ℝ) + (S0.card : ℝ) * (N / (2 ^ (2 * r) : ℝ))) :=
            Finset.sum_le_sum hpair
      _ = (S0.card : ℝ) * (N / (2 ^ r : ℝ)) +
            (S0.card : ℝ) * (S0.card : ℝ) * (N / (2 ^ (2 * r) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = N * μ + N * μ ^ 2 := by
            dsimp [μ]
            have hpow2 : ((2 : ℝ) ^ r) ^ 2 = (2 : ℝ) ^ (2 * r) := by
              rw [← pow_mul]; ring_nf
            rw [div_pow, hpow2]; ring
  have hvar : (∑ σ : Ω, (((S0 ∩ subSampleAt σ r).card : ℝ) - μ) ^ 2) ≤ N * μ := by
    have hexpand : ∀ σ : Ω,
        (((S0 ∩ subSampleAt σ r).card : ℝ) - μ) ^ 2 =
          ((S0 ∩ subSampleAt σ r).card : ℝ) ^ 2 -
            2 * μ * ((S0 ∩ subSampleAt σ r).card : ℝ) + μ ^ 2 := fun σ => by ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card Ω : ℝ) = N from hcard_Ω, hexp]
    linarith
  have hbad_bd :
      (∑ σ : Ω, if (S0 ∩ subSampleAt σ r).card < k then (1 : ℝ) else 0) ≤ N / 10 := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiff_nn : 0 ≤ μ - (k : ℝ) := by linarith
    have hpt_le : ∀ σ : Ω,
        (if (S0 ∩ subSampleAt σ r).card < k then (μ - (k : ℝ)) ^ 2 else 0) ≤
          (((S0 ∩ subSampleAt σ r).card : ℝ) - μ) ^ 2 := by
      intro σ
      split_ifs with hlt
      · have hcast : ((S0 ∩ subSampleAt σ r).card : ℝ) < (k : ℝ) := by exact_mod_cast hlt
        have hgap : μ - (k : ℝ) ≤ μ - ((S0 ∩ subSampleAt σ r).card : ℝ) := by linarith
        have hsq1 : (μ - (k : ℝ)) ^ 2 ≤ (μ - ((S0 ∩ subSampleAt σ r).card : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) hgap
        linarith [show (((S0 ∩ subSampleAt σ r).card : ℝ) - μ) ^ 2 =
            (μ - ((S0 ∩ subSampleAt σ r).card : ℝ)) ^ 2 by ring]
      · exact sq_nonneg _
    have hsum_bd :
        (∑ σ : Ω, if (S0 ∩ subSampleAt σ r).card < k then (1 : ℝ) else 0) * (μ - (k : ℝ)) ^ 2 ≤
          N * μ := by
      have h1 : (∑ σ : Ω, if (S0 ∩ subSampleAt σ r).card < k then (1 : ℝ) else 0) * (μ - (k : ℝ)) ^ 2 =
          ∑ σ : Ω, if (S0 ∩ subSampleAt σ r).card < k then (μ - (k : ℝ)) ^ 2 else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
      rw [h1]
      exact (Finset.sum_le_sum fun σ _ => hpt_le σ).trans hvar
    have h10μ : 10 * μ ≤ (μ - (k : ℝ)) ^ 2 := by nlinarith
    have hprod_le : (∑ σ : Ω, if (S0 ∩ subSampleAt σ r).card < k then (1 : ℝ) else 0) * (10 * μ) ≤
        N * μ := by
      have hsum_nn : 0 ≤ ∑ σ : Ω, if (S0 ∩ subSampleAt σ r).card < k then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun σ _ => by split_ifs <;> norm_num
      exact (mul_le_mul_of_nonneg_left h10μ hsum_nn).trans hsum_bd
    have hμ_pos : 0 < μ := by linarith
    nlinarith
  have hcomp :
      (∑ σ : Ω, if k ≤ (S0 ∩ subSampleAt σ r).card then (1 : ℝ) else 0) +
        (∑ σ : Ω, if (S0 ∩ subSampleAt σ r).card < k then (1 : ℝ) else 0) = N := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ σ : Ω,
        (if k ≤ (S0 ∩ subSampleAt σ r).card then (1 : ℝ) else 0) +
          (if (S0 ∩ subSampleAt σ r).card < k then (1 : ℝ) else 0) = 1 := by
      intro σ; by_cases hle : k ≤ (S0 ∩ subSampleAt σ r).card
      · have hnot : ¬ (S0 ∩ subSampleAt σ r).card < k := by omega
        simp [hle, hnot]
      · have hlt : (S0 ∩ subSampleAt σ r).card < k := by omega
        simp [hle, hlt]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_Ω]
  rw [hcard_Ω]
  linarith

/-- Round-`r` success condition for `encKRec`: `Q (S0 \ Sr) ⊆ Sr ∧ |Q (S0 \ Sr)| = min k |Sr|`. -/
def encKRoundOk {n : Nat} (k : Nat) (Q : Finset (Fin n) → Finset (Fin n))
    (S0 Tr : Finset (Fin n)) : Prop :=
  let Sr := S0 ∩ Tr
  let Ar := Q (S0 \ Sr)
  Ar ⊆ Sr ∧ Ar.card = min k Sr.card

/-- Computable decidability of `encKRoundOk` via `Finset` inclusion and `Nat` equality. -/
instance instDecidableEncKRoundOk {n : Nat} (k : Nat) (Q : Finset (Fin n) → Finset (Fin n))
    (S0 Tr : Finset (Fin n)) : Decidable (encKRoundOk k Q S0 Tr) :=
  inferInstanceAs (Decidable (Q (S0 \ (S0 ∩ Tr)) ⊆ S0 ∩ Tr ∧
    (Q (S0 \ (S0 ∩ Tr))).card = min k (S0 ∩ Tr).card))

/-- Recursive trace of KNPW17 `Algorithm 5` (`enc_k`) over `0 .. r - 1`: returns `(A, b)` where
`A` is the set of recovered elements and `b j` records whether round `j` succeeded. -/
def encKRec {n R : Nat} (k : Nat) (Q : Finset (Fin n) → Finset (Fin n))
    (σ : Fin n → Fin R → Bool) (S0 : Finset (Fin n)) : Nat → (Finset (Fin n) × (Nat → Bool))
  | 0 => (∅, fun _ => false)
  | r + 1 =>
      let prev := encKRec k Q σ S0 r
      let Sr := S0 ∩ subSampleAt σ r
      let Sr1 := S0 ∩ subSampleAt σ (r + 1)
      let Ar := Q (S0 \ Sr)
      if Ar ⊆ Sr ∧ Ar.card = min k Sr.card then
        (prev.1 ∪ (Ar ∩ (Sr \ Sr1)), fun j => if j = r then true else prev.2 j)
      else
        (prev.1, fun j => if j = r then false else prev.2 j)

/-- Recursive trace of KNPW17 `Algorithm 6` (`dec_k`) over `0 .. r - 1`: returns `(A_dec, C)`. -/
def decKRec {n R : Nat} (Q : Finset (Fin n) → Finset (Fin n))
    (σ : Fin n → Fin R → Bool) (B : Finset (Fin n)) (b : Nat → Bool) :
    Nat → (Finset (Fin n) × Finset (Fin n))
  | 0 => (∅, ∅)
  | r + 1 =>
      let prev := decKRec Q σ B b r
      let diffT := subSampleAt σ r \ subSampleAt σ (r + 1)
      let Bslice := B ∩ diffT
      if b r then
        let ArSlice := Q prev.2 ∩ diffT
        (prev.1 ∪ ArSlice, prev.2 ∪ ArSlice ∪ Bslice)
      else
        (prev.1, prev.2 ∪ Bslice)

/-- Every recovered element in `(encKRec k Q σ S0 r).1` belongs to `S0 \ (S0 ∩ subSampleAt σ r)`. -/
theorem encKRec_fst_subset_sdiff {n R : Nat} (k : Nat) (Q : Finset (Fin n) → Finset (Fin n))
    (σ : Fin n → Fin R → Bool) (S0 : Finset (Fin n)) :
    ∀ t : Nat, (encKRec k Q σ S0 t).1 ⊆ S0 \ (S0 ∩ subSampleAt σ t)
  | 0 => by simp [encKRec]
  | q + 1 => by
      have ihq := encKRec_fst_subset_sdiff k Q σ S0 q
      dsimp only [encKRec]
      split_ifs
      · rw [Finset.union_subset_iff]
        refine ⟨fun x hx => by
          have h := ihq hx
          simp only [Finset.mem_sdiff, Finset.mem_inter] at h ⊢
          exact ⟨h.1, fun ⟨hs, ht⟩ => h.2 ⟨hs, subSampleAt_antitone σ (Nat.le_succ q) ht⟩⟩, ?_⟩
        intro x hx; simp only [Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.2.1.1, fun hc => hx.2.2 ⟨hc.1, hc.2⟩⟩
      · intro x hx
        have h := ihq hx
        simp only [Finset.mem_sdiff, Finset.mem_inter] at h ⊢
        exact ⟨h.1, fun ⟨hs, ht⟩ => h.2 ⟨hs, subSampleAt_antitone σ (Nat.le_succ q) ht⟩⟩

/-- Basic structural invariants of `encKRec`: `A ⊆ S0`, indicator vanishes for `r ≤ j`, round
success flag characterization, and slice decomposition. -/
theorem encKRec_invariants {n R : Nat} (k : Nat) (Q : Finset (Fin n) → Finset (Fin n))
    (σ : Fin n → Fin R → Bool) (S0 : Finset (Fin n)) :
    ∀ r : Nat,
      let st := encKRec k Q σ S0 r
      st.1 ⊆ S0 ∧
      (∀ j, r ≤ j → st.2 j = false) ∧
      (∀ j < r, st.2 j = true ↔
        (Q (S0 \ (S0 ∩ subSampleAt σ j)) ⊆ S0 ∩ subSampleAt σ j ∧
          (Q (S0 \ (S0 ∩ subSampleAt σ j))).card = min k (S0 ∩ subSampleAt σ j).card)) ∧
      (∀ j < r,
        st.1 ∩ (S0 ∩ (subSampleAt σ j \ subSampleAt σ (j + 1))) =
          if st.2 j then Q (S0 \ (S0 ∩ subSampleAt σ j)) ∩
            ((S0 ∩ subSampleAt σ j) \ (S0 ∩ subSampleAt σ (j + 1))) else ∅) ∧
      st.1.card = ∑ j ∈ Finset.range r,
        if st.2 j then (Q (S0 \ (S0 ∩ subSampleAt σ j)) ∩
          ((S0 ∩ subSampleAt σ j) \ (S0 ∩ subSampleAt σ (j + 1)))).card else 0 := by
  intro r
  induction r with
  | zero =>
      simp [encKRec]
  | succ r ih =>
      rcases ih with ⟨hsub, hge, hflag, hslice, hcard⟩
      dsimp only [encKRec]
      let Sr := S0 ∩ subSampleAt σ r
      let Sr1 := S0 ∩ subSampleAt σ (r + 1)
      let Ar := Q (S0 \ Sr)
      have hslice_eq : S0 ∩ (subSampleAt σ r \ subSampleAt σ (r + 1)) = Sr \ Sr1 := by
        ext i; simp only [Sr, Sr1, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hprev_disj : ∀ j < r,
          Disjoint (Q (S0 \ (S0 ∩ subSampleAt σ j)) ∩
            ((S0 ∩ subSampleAt σ j) \ (S0 ∩ subSampleAt σ (j + 1))))
            (Ar ∩ (Sr \ Sr1)) := by
        intro j hj
        refine Finset.disjoint_of_subset_right Finset.inter_subset_right ?_
        refine Finset.disjoint_of_subset_left Finset.inter_subset_right ?_
        refine (subSampleAt_diff_disjoint σ (Nat.ne_of_lt hj)).mono ?_ ?_
        · intro i hi; simp only [Finset.mem_sdiff, Finset.mem_inter] at hi ⊢; tauto
        · intro i hi; simp only [Sr, Sr1, Finset.mem_sdiff, Finset.mem_inter] at hi ⊢; tauto
      have hprev_inter_empty :
          (encKRec k Q σ S0 r).1 ∩ (Ar ∩ (Sr \ Sr1)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_inter] at hi
        rcases hi with ⟨hiA, hiNew⟩
        have hi_not := encKRec_fst_subset_sdiff k Q σ S0 r hiA
        simp only [Sr, Sr1, Finset.mem_sdiff, Finset.mem_inter] at hi_not hiNew
        exact hi_not.2 hiNew.2.1
      split_ifs with hok
      · refine ⟨Finset.union_subset hsub (Finset.inter_subset_right.trans
            (Finset.sdiff_subset.trans Finset.inter_subset_left)), ?_, ?_, ?_, ?_⟩
        · intro j hj; simp [show j ≠ r by omega, hge j (by omega)]
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · simp [show j ≠ r by omega, hflag j hlt]
          · subst heq; dsimp only; simp only [↓reduceIte, true_iff, Sr, Ar]; exact hok
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · have hne : j ≠ r := Nat.ne_of_lt hlt
            simp only [hne, ↓reduceIte, ← hslice j hlt]
            rw [Finset.union_inter_distrib_right]
            have hdisj_j : (Ar ∩ (Sr \ Sr1)) ∩
                (S0 ∩ (subSampleAt σ j \ subSampleAt σ (j + 1))) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi; simp only [Finset.mem_inter, Finset.mem_sdiff, Sr, Sr1] at hi
              have hd := (Finset.disjoint_left.mp (subSampleAt_diff_disjoint σ hne.symm))
              exact hd (Finset.mem_sdiff.mpr ⟨hi.1.2.1.2, fun c => hi.1.2.2 ⟨hi.1.2.1.1, c⟩⟩)
                (Finset.mem_sdiff.mpr ⟨hi.2.2.1, hi.2.2.2⟩)
            rw [hdisj_j, Finset.union_empty]
          · subst heq
            simp only [↓reduceIte, hslice_eq]
            rw [Finset.union_inter_distrib_right]
            have he1 : (encKRec k Q σ S0 j).1 ∩ (Sr \ Sr1) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi
              have hmem_sub := encKRec_fst_subset_sdiff k Q σ S0 j
              simp only [Finset.mem_inter, Finset.mem_sdiff] at hi
              exact (Finset.mem_sdiff.mp (hmem_sub hi.1)).2 hi.2.1
            rw [he1, Finset.empty_union, Finset.inter_eq_left.mpr Finset.inter_subset_right]
        · rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hprev_inter_empty),
            Finset.sum_range_succ]
          dsimp only
          simp only [↓reduceIte]
          have hcong : ∑ j ∈ Finset.range r,
              (if (if j = r then true else (encKRec k Q σ S0 r).2 j) then
                (Q (S0 \ (S0 ∩ subSampleAt σ j)) ∩
                  ((S0 ∩ subSampleAt σ j) \ (S0 ∩ subSampleAt σ (j + 1)))).card else 0) =
              ∑ j ∈ Finset.range r,
                (if (encKRec k Q σ S0 r).2 j then
                  (Q (S0 \ (S0 ∩ subSampleAt σ j)) ∩
                    ((S0 ∩ subSampleAt σ j) \ (S0 ∩ subSampleAt σ (j + 1)))).card else 0) :=
            Finset.sum_congr rfl fun j hj => by
              have hne : j ≠ r := Nat.ne_of_lt (Finset.mem_range.mp hj)
              simp [hne]
          rw [hcong, ← hcard]
      · refine ⟨hsub, ?_, ?_, ?_, ?_⟩
        · intro j hj; simp [show j ≠ r by omega, hge j (by omega)]
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · simp [show j ≠ r by omega, hflag j hlt]
          · subst heq; dsimp only; simp only [↓reduceIte, Bool.false_eq_true, false_iff, Sr, Ar]
            exact hok
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · simp [show j ≠ r by omega, hslice j hlt]
          · subst heq; dsimp only; simp only [↓reduceIte, Bool.false_eq_true, hslice_eq]
            rw [Finset.eq_empty_iff_forall_notMem]
            intro i hi
            have hmem_sub := encKRec_fst_subset_sdiff k Q σ S0 j
            simp only [Finset.mem_inter, Finset.mem_sdiff] at hi
            exact (Finset.mem_sdiff.mp (hmem_sub hi.1)).2 hi.2.1
        · rw [Finset.sum_range_succ, hcard]
          dsimp only
          simp only [↓reduceIte, Bool.false_eq_true, add_zero]
          refine Finset.sum_congr rfl fun j hj => by
            have hne : j ≠ r := Nat.ne_of_lt (Finset.mem_range.mp hj)
            simp [hne]

/-- Exact roundtrip correctness of `(encKRec, decKRec)`: for every `S0`, `σ`, and `Q`,
`decKRec` reconstructs `(encKRec k Q σ S0 R).1` and `B ∪ A_dec = S0`. -/
theorem decKRec_encKRec_eq {n R k : Nat} (Q : Finset (Fin n) → Finset (Fin n))
    (σ : Fin n → Fin R → Bool) (S0 : Finset (Fin n)) :
    let enc := encKRec k Q σ S0 R
    let B := S0 \ enc.1
    (∀ r ≤ R, decKRec Q σ B enc.2 r = ((encKRec k Q σ S0 r).1, S0 \ (S0 ∩ subSampleAt σ r))) ∧
    B ∪ (decKRec Q σ B enc.2 R).1 = S0 := by
  intro enc B
  obtain ⟨hsub_R, _, hflag_R, hslice_R, _⟩ := encKRec_invariants k Q σ S0 R
  have hpref : ∀ r ≤ R, decKRec Q σ B enc.2 r =
      ((encKRec k Q σ S0 r).1, S0 \ (S0 ∩ subSampleAt σ r)) := by
    intro r hr
    induction r with
    | zero => simp [decKRec, encKRec, subSampleAt_zero]
    | succ r ih =>
        have ih' := ih (Nat.le_of_lt hr)
        dsimp only [decKRec]
        rw [ih']
        have hfl := hflag_R r hr
        have hsl := hslice_R r hr
        by_cases hb : enc.2 r = true
        · have hok := hfl.mp hb
          have hb' : (encKRec k Q σ S0 R).2 r = true := hb
          have hsl_ok : enc.1 ∩ (S0 ∩ (subSampleAt σ r \ subSampleAt σ (r + 1))) =
              Q (S0 \ (S0 ∩ subSampleAt σ r)) ∩
                ((S0 ∩ subSampleAt σ r) \ (S0 ∩ subSampleAt σ (r + 1))) := by
            simp only [hb', ↓reduceIte] at hsl
            exact hsl
          have hsub_Ar : Q (S0 \ (S0 ∩ subSampleAt σ r)) ⊆ S0 ∩ subSampleAt σ r := hok.1
          have hslice_eq1 :
              Q (S0 \ (S0 ∩ subSampleAt σ r)) ∩ (subSampleAt σ r \ subSampleAt σ (r + 1)) =
                Q (S0 \ (S0 ∩ subSampleAt σ r)) ∩
                  ((S0 ∩ subSampleAt σ r) \ (S0 ∩ subSampleAt σ (r + 1))) := by
            ext i; simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨hQ, h1, h2⟩ =>
                ⟨hQ, ⟨(Finset.mem_inter.mp (hsub_Ar hQ)).1, h1⟩, fun c => h2 c.2⟩,
              fun ⟨hQ, h1, h2⟩ => ⟨hQ, h1.2, fun c => h2 ⟨h1.1, c⟩⟩⟩
          have henc_step :
              (encKRec k Q σ S0 (r + 1)) =
                ((encKRec k Q σ S0 r).1 ∪ (Q (S0 \ (S0 ∩ subSampleAt σ r)) ∩
                  ((S0 ∩ subSampleAt σ r) \ (S0 ∩ subSampleAt σ (r + 1)))),
                  fun j => if j = r then true else (encKRec k Q σ S0 r).2 j) := by
            rw [encKRec]; split_ifs; rfl
          ext1
          · simp only [hb, ↓reduceIte, hslice_eq1]
            rw [henc_step]
          · simp only [hb, ↓reduceIte]
            ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, B]
            constructor
            · rintro ((⟨hiS, hiNot⟩ | ⟨hiQ, hiT, hiNT⟩) | ⟨⟨hiS, _⟩, hiT, hiNT⟩)
              · exact ⟨hiS, fun c => hiNot ⟨c.1, subSampleAt_antitone σ (Nat.le_succ r) c.2⟩⟩
              · exact ⟨(Finset.mem_inter.mp (hsub_Ar hiQ)).1, fun c => hiNT c.2⟩
              · exact ⟨hiS, fun c => hiNT c.2⟩
            · rintro ⟨hiS, hiNT⟩
              by_cases hiTr : i ∈ subSampleAt σ r
              · by_cases hiEnc : i ∈ enc.1
                · have hi_sl : i ∈ enc.1 ∩ (S0 ∩ (subSampleAt σ r \ subSampleAt σ (r + 1))) :=
                    Finset.mem_inter.mpr
                      ⟨hiEnc, Finset.mem_inter.mpr ⟨hiS, Finset.mem_sdiff.mpr ⟨hiTr, fun c => hiNT ⟨hiS, c⟩⟩⟩⟩
                  rw [hsl_ok] at hi_sl
                  simp only [Finset.mem_inter, Finset.mem_sdiff] at hi_sl
                  exact Or.inl (Or.inr ⟨hi_sl.1, hi_sl.2.1.2, fun c => hi_sl.2.2 ⟨hiS, c⟩⟩)
                · exact Or.inr ⟨⟨hiS, hiEnc⟩, hiTr, fun c => hiNT ⟨hiS, c⟩⟩
              · exact Or.inl (Or.inl ⟨hiS, fun c => hiTr c.2⟩)
        · have hbf : enc.2 r = false := Bool.eq_false_iff.mpr hb
          have hbf' : (encKRec k Q σ S0 R).2 r = false := hbf
          have hnok : ¬ (Q (S0 \ (S0 ∩ subSampleAt σ r)) ⊆ S0 ∩ subSampleAt σ r ∧
              (Q (S0 \ (S0 ∩ subSampleAt σ r))).card = min k (S0 ∩ subSampleAt σ r).card) := by
            intro h; rw [hfl.mpr h] at hbf; simp at hbf
          have hsl_emp : enc.1 ∩ (S0 ∩ (subSampleAt σ r \ subSampleAt σ (r + 1))) = ∅ := by
            simp only [hbf', Bool.false_eq_true, ↓reduceIte] at hsl
            exact hsl
          have henc_step :
              (encKRec k Q σ S0 (r + 1)) =
                ((encKRec k Q σ S0 r).1,
                  fun j => if j = r then false else (encKRec k Q σ S0 r).2 j) := by
            rw [encKRec]; simp only [hnok, ↓reduceIte]
          ext1
          · simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            rw [henc_step]
          · simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, B]
            constructor
            · rintro (⟨hiS, hiNot⟩ | ⟨⟨hiS, _⟩, hiT, hiNT⟩)
              · exact ⟨hiS, fun c => hiNot ⟨c.1, subSampleAt_antitone σ (Nat.le_succ r) c.2⟩⟩
              · exact ⟨hiS, fun c => hiNT c.2⟩
            · rintro ⟨hiS, hiNT⟩
              by_cases hiTr : i ∈ subSampleAt σ r
              · have hne_enc : i ∉ enc.1 := fun hiEnc => by
                  have hmem : i ∈ enc.1 ∩ (S0 ∩ (subSampleAt σ r \ subSampleAt σ (r + 1))) :=
                    Finset.mem_inter.mpr
                      ⟨hiEnc, Finset.mem_inter.mpr ⟨hiS, Finset.mem_sdiff.mpr ⟨hiTr, fun c => hiNT ⟨hiS, c⟩⟩⟩⟩
                  rw [hsl_emp] at hmem; exact Finset.notMem_empty i hmem
                exact Or.inr ⟨⟨hiS, hne_enc⟩, hiTr, fun c => hiNT ⟨hiS, c⟩⟩
              · exact Or.inl ⟨hiS, fun c => hiTr c.2⟩
  refine ⟨hpref, ?_⟩
  rw [congrArg Prod.fst (hpref R le_rfl)]
  exact Finset.sdiff_union_of_subset hsub_R

/-- Subsampling invariance at round `r0 : Fin R`: expected cardinality extracted in round `r0`
by any `URSubsetSizeKRel n k` protocol is at least `(9 / 20) * (1 - δ) * k`. -/
theorem knpw17_t3_round_expected_extract {n R k : Nat} (hk : 1 ≤ k) {δ : ℝ}
    (r0 : Fin R) (S0 : Finset (Fin n)) (hmean : 15 * (k : ℝ) ≤ (S0.card : ℝ) / (2 ^ r0.1 : ℝ))
    {c : Nat} (P : OneWayRandRelProtocol (Assignment n) (Assignment n × Nat) (Finset (Fin n)) c)
    (hP : P.SolvesRelWithError (URSubsetSizeKRel n k) δ) :
    let Ω := Fin n → Fin R → Bool
    let μProd : Fin P.seeds × Ω → ℝ := fun om => P.μ om.1 / (Fintype.card Ω : ℝ)
    let qS0 : Fin P.seeds → Finset (Fin n) → Finset (Fin n) := fun x C =>
      P.bob x (P.alice x (indAssign S0)) (indAssign C, S0.card)
    (9 / 20 : ℝ) * (1 - δ) * (k : ℝ) ≤
      ∑ om : Fin P.seeds × Ω, μProd om *
        (if encKRoundOk k (qS0 om.1) S0 (subSampleAt om.2 r0.1) then
          ((qS0 om.1 (S0 \ (S0 ∩ subSampleAt om.2 r0.1)) ∩
            ((S0 ∩ subSampleAt om.2 r0.1) \
              (S0 ∩ subSampleAt om.2 (r0.1 + 1)))).card : ℝ) else 0) := by
  classical
  intro Ω μProd qS0
  let Rest := Fin n → ({j : Fin R // j ≠ r0} → Bool)
  let subPrefix : Rest → Finset (Fin n) := fun τ =>
    Finset.univ.filter fun i : Fin n => ∀ j : {j : Fin R // j ≠ r0}, (j.1 : Nat) < r0.1 → τ i j = true
  have hsub_inv : ∀ (c0 : Fin n → Bool) (τ : Rest),
      subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1 = subPrefix τ := by
    intro c0 τ
    rw [Finset.ext_iff]
    intro i
    simp only [subSampleAt, subPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j hj
      have h1 := h j.1 hj
      change (roundSliceEquiv r0).symm (c0, τ) i j.1 = true at h1
      rw [roundSliceEquiv, Equiv.coe_fn_symm_mk] at h1
      simpa only [j.2, ↓reduceDIte] using h1
    · intro h j hj
      have hne : j ≠ r0 := Fin.ne_of_lt hj
      have h1 := h ⟨j, hne⟩ hj
      change (roundSliceEquiv r0).symm (c0, τ) i j = true
      rw [roundSliceEquiv, Equiv.coe_fn_symm_mk]
      simpa only [hne, ↓reduceDIte] using h1
  have hsum_c_half : ∀ (A : Finset (Fin n)),
      (∑ c0 : Fin n → Bool, ((A.filter fun i => c0 i = false).card : ℝ)) =
        (Fintype.card (Fin n → Bool) : ℝ) * ((A.card : ℝ) / 2) := by
    intro A
    have hcard_f : ∀ c0 : Fin n → Bool, ((A.filter fun i => c0 i = false).card : ℝ) =
        ∑ i ∈ A, if c0 i = false then (1 : ℝ) else 0 := fun c0 => by
      rw [Finset.card_filter]; push_cast; rfl
    simp_rw [hcard_f]
    rw [Finset.sum_comm]
    have hsingle : ∀ i : Fin n,
        (∑ c0 : Fin n → Bool, if c0 i = false then (1 : ℝ) else 0) =
          (Fintype.card (Fin n → Bool) : ℝ) / 2 := by
      intro i
      have heqv := Fintype.sum_equiv (@coordSplitEquiv n Bool i)
        (fun c0 => if c0 i = false then (1 : ℝ) else 0)
        (fun p => if p.1 = false then (1 : ℝ) else 0)
        (fun c0 => by simp [coordSplitEquiv])
      rw [heqv, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true, add_zero, one_mul, Fintype.card_fun, card_ne_fin,
        Fintype.card_fin, Fintype.card_bool]
      have hn_pos : 1 ≤ n := Fin.pos i
      have hpow_n : 2 ^ (n - 1) * 2 = 2 ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
      rw [eq_div_iff (by norm_num)]
      have hpow_r := congrArg (fun t : Nat => (t : ℝ)) hpow_n
      push_cast at hpow_r
      simpa using hpow_r
    calc
      ∑ i ∈ A, ∑ c0 : Fin n → Bool, (if c0 i = false then (1 : ℝ) else 0)
          = ∑ _i ∈ A, ((Fintype.card (Fin n → Bool) : ℝ) / 2) :=
            Finset.sum_congr rfl fun i _ => hsingle i
      _ = (Fintype.card (Fin n → Bool) : ℝ) * ((A.card : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hinner_slice : ∀ (x : Fin P.seeds) (τ : Rest),
      k ≤ (S0 ∩ subPrefix τ).card → encKRoundOk k (qS0 x) S0 (subPrefix τ) →
      (∑ c0 : Fin n → Bool,
          ((qS0 x (S0 \ (S0 ∩ subPrefix τ)) ∩
            ((S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1) \
              (S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) (r0.1 + 1)))).card : ℝ)) =
        (Fintype.card (Fin n → Bool) : ℝ) * ((k : ℝ) / 2) := by
    intro x τ hk_le hok
    have hAr_card : (qS0 x (S0 \ (S0 ∩ subPrefix τ))).card = k := by
      rw [hok.2]; exact min_eq_left hk_le
    have hfilt_eq : ∀ c0 : Fin n → Bool,
        qS0 x (S0 \ (S0 ∩ subPrefix τ)) ∩
          ((S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1) \
            (S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) (r0.1 + 1))) =
          (qS0 x (S0 \ (S0 ∩ subPrefix τ))).filter fun i => c0 i = false := by
      intro c0; ext i
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hiA, hiSr, hiNS⟩
        refine ⟨hiA, ?_⟩
        rw [hsub_inv c0 τ] at hiSr
        have hi_succ : ¬ (i ∈ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) (r0.1 + 1)) := fun hc =>
          hiNS ⟨(Finset.mem_inter.mp (hok.1 hiA)).1, hc⟩
        rw [mem_subSampleAt_succ _ r0.isLt i, hsub_inv c0 τ] at hi_succ
        exact Bool.eq_false_iff.mpr fun ht =>
          hi_succ ⟨hiSr.2, by simpa [roundSliceEquiv] using ht⟩
      · rintro ⟨hiA, hc0⟩
        have hiSr : i ∈ S0 ∩ subPrefix τ := hok.1 hiA
        have hi_mem : i ∈ S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1 := by
          rw [hsub_inv c0 τ]; exact hiSr
        have hi_not : i ∉ S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) (r0.1 + 1) := fun h1 => by
          have h2 := (mem_subSampleAt_succ _ r0.isLt i).mp (Finset.mem_inter.mp h1).2
          have hc_true : c0 i = true := by simpa [roundSliceEquiv] using h2.2
          simp [hc0] at hc_true
        exact ⟨hiA, Finset.mem_inter.mp hi_mem, fun c => hi_not (Finset.mem_inter.mpr c)⟩
    simp_rw [hfilt_eq, hsum_c_half, hAr_card]
  have heq_ur : ∀ (x : Fin P.seeds) (τ : Rest), k ≤ (S0 ∩ subPrefix τ).card →
      (URSubsetSizeKRel n k (indAssign S0) (indAssign (S0 \ (S0 ∩ subPrefix τ)), S0.card)
          (qS0 x (S0 \ (S0 ∩ subPrefix τ))) ↔ encKRoundOk k (qS0 x) S0 (subPrefix τ)) := by
    intro x τ hk_le
    have hss : S0 \ (S0 ∩ subPrefix τ) ⊂ S0 :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le hk hk_le)
        have hmem : a ∈ S0 \ (S0 ∩ subPrefix τ) := by rw [heq]; exact (Finset.mem_inter.mp ha).1
        exact (Finset.mem_sdiff.mp hmem).2 ha⟩
    have hdiff_eq : diffSet (indAssign S0) (indAssign (S0 \ (S0 ∩ subPrefix τ))) =
        S0 ∩ subPrefix τ := by
      ext i; simp only [mem_diffSet, indAssign, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hs : i ∈ S0
      · by_cases ht : i ∈ subPrefix τ <;> simp [hs, ht]
      · simp [hs]
    unfold URSubsetSizeKRel encKRoundOk
    rw [suppSet_indAssign, suppSet_indAssign, hdiff_eq]
    exact and_iff_right ⟨hss, rfl⟩
  have hO_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hge_main :
      (k : ℝ) / 2 * (1 / (Fintype.card Ω : ℝ)) *
        ∑ σ : Ω, (if k ≤ (S0 ∩ subSampleAt σ r0.1).card then
          ∑ x : Fin P.seeds, P.μ x *
            (if URSubsetSizeKRel n k (indAssign S0)
                (indAssign (S0 \ (S0 ∩ subSampleAt σ r0.1)), S0.card)
                (qS0 x (S0 \ (S0 ∩ subSampleAt σ r0.1))) then (1 : ℝ) else 0) else 0) ≤
      ∑ om : Fin P.seeds × Ω, μProd om *
        (if encKRoundOk k (qS0 om.1) S0 (subSampleAt om.2 r0.1) then
          ((qS0 om.1 (S0 \ (S0 ∩ subSampleAt om.2 r0.1)) ∩
            ((S0 ∩ subSampleAt om.2 r0.1) \
              (S0 ∩ subSampleAt om.2 (r0.1 + 1)))).card : ℝ) else 0) := by
    have hsplit_sum :
        ∑ x : Fin P.seeds, (P.μ x / (Fintype.card Ω : ℝ)) *
          ∑ τ : Rest, (if k ≤ (S0 ∩ subPrefix τ).card then
            if encKRoundOk k (qS0 x) S0 (subPrefix τ) then
              (Fintype.card (Fin n → Bool) : ℝ) * ((k : ℝ) / 2)
            else 0 else 0) ≤
        ∑ om : Fin P.seeds × Ω, μProd om *
          (if encKRoundOk k (qS0 om.1) S0 (subSampleAt om.2 r0.1) then
            ((qS0 om.1 (S0 \ (S0 ∩ subSampleAt om.2 r0.1)) ∩
              ((S0 ∩ subSampleAt om.2 r0.1) \
                (S0 ∩ subSampleAt om.2 (r0.1 + 1)))).card : ℝ) else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ => ?_
      have hrhs_pull :
          (∑ σ : Ω, μProd (x, σ) *
            (if encKRoundOk k (qS0 x) S0 (subSampleAt σ r0.1) then
              ((qS0 x (S0 \ (S0 ∩ subSampleAt σ r0.1)) ∩
                ((S0 ∩ subSampleAt σ r0.1) \
                  (S0 ∩ subSampleAt σ (r0.1 + 1)))).card : ℝ) else 0)) =
            (P.μ x / (Fintype.card Ω : ℝ)) *
              ∑ σ : Ω, (if encKRoundOk k (qS0 x) S0 (subSampleAt σ r0.1) then
                ((qS0 x (S0 \ (S0 ∩ subSampleAt σ r0.1)) ∩
                  ((S0 ∩ subSampleAt σ r0.1) \
                    (S0 ∩ subSampleAt σ (r0.1 + 1)))).card : ℝ) else 0) := by
        simp only [μProd, ← Finset.mul_sum]
      rw [hrhs_pull]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (P.μ_nonneg x) hO_pos.le)
      have hsc := (roundSliceEquiv r0).symm.sum_comp (fun σ : Ω =>
        if encKRoundOk k (qS0 x) S0 (subSampleAt σ r0.1) then
          ((qS0 x (S0 \ (S0 ∩ subSampleAt σ r0.1)) ∩
            ((S0 ∩ subSampleAt σ r0.1) \
              (S0 ∩ subSampleAt σ (r0.1 + 1)))).card : ℝ) else 0)
      rw [← hsc, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_le_sum fun τ _ => ?_
      by_cases hk_le : k ≤ (S0 ∩ subPrefix τ).card
      · simp only [hk_le, ↓reduceIte]
        by_cases hok : encKRoundOk k (qS0 x) S0 (subPrefix τ)
        · simp only [hok, ↓reduceIte]
          have hsub_eq : ∀ c0 : Fin n → Bool,
              (if encKRoundOk k (qS0 x) S0 (subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1) then
                ((qS0 x (S0 \ (S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1)) ∩
                  ((S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1) \
                    (S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) (r0.1 + 1)))).card : ℝ)
              else 0) =
                ((qS0 x (S0 \ (S0 ∩ subPrefix τ)) ∩
                  ((S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1) \
                    (S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) (r0.1 + 1)))).card : ℝ) :=
            fun c0 => by simp only [hsub_inv c0 τ, hok, ↓reduceIte]
          simp_rw [hsub_eq]
          exact le_of_eq (hinner_slice x τ hk_le hok).symm
        · simp only [hok, ↓reduceIte]
          exact Finset.sum_nonneg fun c0 _ => by split_ifs <;> positivity
      · simp only [hk_le, ↓reduceIte]
        exact Finset.sum_nonneg fun c0 _ => by split_ifs <;> positivity
    refine le_trans (le_of_eq ?_) hsplit_sum
    have hsc2 := (roundSliceEquiv r0).symm.sum_comp (fun σ : Ω =>
      if k ≤ (S0 ∩ subSampleAt σ r0.1).card then
        ∑ x : Fin P.seeds, P.μ x *
          (if URSubsetSizeKRel n k (indAssign S0)
              (indAssign (S0 \ (S0 ∩ subSampleAt σ r0.1)), S0.card)
              (qS0 x (S0 \ (S0 ∩ subSampleAt σ r0.1))) then (1 : ℝ) else 0) else 0)
    rw [← hsc2, Fintype.sum_prod_type]
    have hinner : ∀ c0 : Fin n → Bool,
        (∑ τ : Rest, if k ≤ (S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1).card then
            ∑ x : Fin P.seeds, P.μ x *
              (if URSubsetSizeKRel n k (indAssign S0)
                  (indAssign (S0 \ (S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1)), S0.card)
                  (qS0 x (S0 \ (S0 ∩ subSampleAt ((roundSliceEquiv r0).symm (c0, τ)) r0.1)))
                then (1 : ℝ) else 0) else 0) =
          ∑ τ : Rest, if k ≤ (S0 ∩ subPrefix τ).card then
            ∑ x : Fin P.seeds, P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0)
          else 0 := by
      intro c0; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hsub_inv c0 τ]
      by_cases hle : k ≤ (S0 ∩ subPrefix τ).card
      · simp only [hle, ↓reduceIte]
        exact Finset.sum_congr rfl fun x _ => by simp only [heq_ur x τ hle]
      · simp only [hle, ↓reduceIte]
    rw [Finset.sum_congr rfl fun c0 _ => hinner c0]
    have hconst_c0 :
        (∑ _c0 : Fin n → Bool, ∑ τ : Rest, if k ≤ (S0 ∩ subPrefix τ).card then
          ∑ x : Fin P.seeds, P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0)
          else 0) =
        (Fintype.card (Fin n → Bool) : ℝ) *
          ∑ τ : Rest, if k ≤ (S0 ∩ subPrefix τ).card then
            ∑ x : Fin P.seeds, P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0)
          else 0 :=
      sum_fintype_const_real _
    rw [hconst_c0]
    have hcomm :
        (∑ τ : Rest, if k ≤ (S0 ∩ subPrefix τ).card then
          ∑ x : Fin P.seeds, P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0)
          else 0) =
        ∑ x : Fin P.seeds, ∑ τ : Rest, if k ≤ (S0 ∩ subPrefix τ).card then
          P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0) else 0 := by
      have hpush : ∀ τ : Rest,
          (if k ≤ (S0 ∩ subPrefix τ).card then
            ∑ x : Fin P.seeds, P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0)
            else 0) =
          ∑ x : Fin P.seeds, if k ≤ (S0 ∩ subPrefix τ).card then
            P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0) else 0 := fun τ => by
        by_cases h : k ≤ (S0 ∩ subPrefix τ).card <;> simp [h]
      simp_rw [hpush]
      exact Finset.sum_comm
    rw [hcomm]
    have hpull_lhs :
        (k : ℝ) / 2 * (1 / (Fintype.card Ω : ℝ)) *
          ((Fintype.card (Fin n → Bool) : ℝ) *
            ∑ x : Fin P.seeds, ∑ τ : Rest, if k ≤ (S0 ∩ subPrefix τ).card then
              P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0) else 0) =
          ∑ x : Fin P.seeds, ∑ τ : Rest,
            (k : ℝ) / 2 * (1 / (Fintype.card Ω : ℝ)) * (Fintype.card (Fin n → Bool) : ℝ) *
              (if k ≤ (S0 ∩ subPrefix τ).card then
                P.μ x * (if encKRoundOk k (qS0 x) S0 (subPrefix τ) then (1 : ℝ) else 0) else 0) := by
      simp only [Finset.mul_sum, mul_assoc]
    have hpull_rhs :
        ∑ x : Fin P.seeds, (P.μ x / (Fintype.card Ω : ℝ)) *
          ∑ τ : Rest, (if k ≤ (S0 ∩ subPrefix τ).card then
            if encKRoundOk k (qS0 x) S0 (subPrefix τ) then
              (Fintype.card (Fin n → Bool) : ℝ) * ((k : ℝ) / 2)
            else 0 else 0) =
          ∑ x : Fin P.seeds, ∑ τ : Rest,
            (P.μ x / (Fintype.card Ω : ℝ)) * (if k ≤ (S0 ∩ subPrefix τ).card then
              if encKRoundOk k (qS0 x) S0 (subPrefix τ) then
                (Fintype.card (Fin n → Bool) : ℝ) * ((k : ℝ) / 2)
              else 0 else 0) := by
      simp only [Finset.mul_sum]
    rw [hpull_lhs, hpull_rhs]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  have hsol_pt : ∀ σ : Ω, k ≤ (S0 ∩ subSampleAt σ r0.1).card →
      1 - δ ≤ ∑ x : Fin P.seeds, P.μ x *
        (if URSubsetSizeKRel n k (indAssign S0)
            (indAssign (S0 \ (S0 ∩ subSampleAt σ r0.1)), S0.card)
            (qS0 x (S0 \ (S0 ∩ subSampleAt σ r0.1))) then (1 : ℝ) else 0) := by
    intro σ hle
    have hex : ∃ S, URSubsetSizeKRel n k (indAssign S0)
        (indAssign (S0 \ (S0 ∩ subSampleAt σ r0.1)), S0.card) S := by
      let Sr := S0 ∩ subSampleAt σ r0.1
      obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq (min_le_right k Sr.card)
      refine ⟨S', ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [suppSet_indAssign, suppSet_indAssign]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le hk hle)
          have hm : a ∈ S0 \ Sr := by rw [heq]; exact (Finset.mem_inter.mp ha).1
          exact (Finset.mem_sdiff.mp hm).2 ha⟩
      · rw [suppSet_indAssign]
      · intro i hi
        have hmem := Finset.mem_inter.mp (hS'_sub hi)
        by_cases hiS : i ∈ S0
        · simp [mem_diffSet, indAssign, hiS, hmem.2]
        · exact absurd hmem.1 hiS
      · rw [hS'_card]
        congr 1; apply congrArg Finset.card
        ext i
        simp only [Sr, mem_diffSet, indAssign, Finset.mem_sdiff, Finset.mem_inter]
        by_cases hs : i ∈ S0
        · by_cases ht : i ∈ subSampleAt σ r0.1 <;> simp [hs, ht]
        · simp [hs]
    have hprob := hP (indAssign S0) (indAssign (S0 \ (S0 ∩ subSampleAt σ r0.1)), S0.card) hex
    refine hprob.trans_eq ?_
    unfold OneWayRandRelProtocol.successProbRel
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  by_cases h1_δ_nn : 0 ≤ 1 - δ
  · have hsum_cheb := knpw17_subSample_chebyshev_ge hk (Nat.le_of_lt r0.isLt) S0 hmean
    have hinner_lb :
        (9 / 10 : ℝ) * (Fintype.card Ω : ℝ) * (1 - δ) ≤
          ∑ σ : Ω, (if k ≤ (S0 ∩ subSampleAt σ r0.1).card then
            ∑ x : Fin P.seeds, P.μ x *
              (if URSubsetSizeKRel n k (indAssign S0)
                  (indAssign (S0 \ (S0 ∩ subSampleAt σ r0.1)), S0.card)
                  (qS0 x (S0 \ (S0 ∩ subSampleAt σ r0.1))) then (1 : ℝ) else 0) else 0) := by
      calc
        (9 / 10 : ℝ) * (Fintype.card Ω : ℝ) * (1 - δ)
            ≤ (∑ σ : Ω, if k ≤ (S0 ∩ subSampleAt σ r0.1).card then (1 : ℝ) else 0) * (1 - δ) :=
              mul_le_mul_of_nonneg_right hsum_cheb h1_δ_nn
        _ = ∑ σ : Ω, (if k ≤ (S0 ∩ subSampleAt σ r0.1).card then (1 - δ) else 0) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
        _ ≤ _ := Finset.sum_le_sum fun σ _ => by
              split_ifs with hσ
              · exact hsol_pt σ hσ
              · exact le_rfl
    calc
      (9 / 20 : ℝ) * (1 - δ) * (k : ℝ)
          = (k : ℝ) / 2 * (1 / (Fintype.card Ω : ℝ)) *
              ((9 / 10 : ℝ) * (Fintype.card Ω : ℝ) * (1 - δ)) := by
            field_simp [hO_pos.ne']; ring
      _ ≤ (k : ℝ) / 2 * (1 / (Fintype.card Ω : ℝ)) *
            ∑ σ : Ω, (if k ≤ (S0 ∩ subSampleAt σ r0.1).card then
              ∑ x : Fin P.seeds, P.μ x *
                (if URSubsetSizeKRel n k (indAssign S0)
                    (indAssign (S0 \ (S0 ∩ subSampleAt σ r0.1)), S0.card)
                    (qS0 x (S0 \ (S0 ∩ subSampleAt σ r0.1))) then (1 : ℝ) else 0) else 0) :=
            mul_le_mul_of_nonneg_left hinner_lb (by positivity)
      _ ≤ _ := hge_main
  · have h1_δ_neg : 1 - δ < 0 := lt_of_not_ge h1_δ_nn
    have hlhs_le : (9 / 20 : ℝ) * (1 - δ) * (k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h1_δ_neg.le)
        (Nat.cast_nonneg k)
    have hrhs_ge : (0 : ℝ) ≤ ∑ om : Fin P.seeds × Ω, μProd om *
        (if encKRoundOk k (qS0 om.1) S0 (subSampleAt om.2 r0.1) then
          ((qS0 om.1 (S0 \ (S0 ∩ subSampleAt om.2 r0.1)) ∩
            ((S0 ∩ subSampleAt om.2 r0.1) \
              (S0 ∩ subSampleAt om.2 (r0.1 + 1)))).card : ℝ) else 0) :=
      Finset.sum_nonneg fun om _ => mul_nonneg (div_nonneg (P.μ_nonneg om.1) hO_pos.le)
        (by split_ifs <;> positivity)
    exact hlhs_le.trans hrhs_ge

/-- Parameter inequalities for `KNPW17 Theorem 3` (`1 ≤ k ≤ n / 2^10`, `m = ⌊√(n k)⌋`,
`R = ⌊(1 / 2) log₂(n / k) - 3⌋`). -/
theorem knpw17_t3_params {n k : Nat} (hk : 1 ≤ k) (hnk : 1024 * k ≤ n) :
    let L := Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2
    let m := Nat.floor (Real.sqrt ((n : ℝ) * (k : ℝ)))
    let R := Nat.floor ((1 / 2 : ℝ) * L - 3)
    10 ≤ L ∧ 2 ≤ R ∧ L / 6 ≤ (R : ℝ) ∧
    (R : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log 2) - 3 ∧
    1 ≤ m ∧ m < n ∧ 2 * m ≤ n ∧
    (Nat.clog 2 (m + 1) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 - 3 ∧
    (∀ r < R, 15 * (k : ℝ) ≤ (m : ℝ) / (2 ^ r : ℝ)) ∧
    (49 / 100 : ℝ) * L ≤ Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2 := by
  intro L m R
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_ge : 1024 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnk_r : (1024 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; exact_mod_cast hnk
  have hL_ge10 : 10 ≤ L := by
    have hpow : (10 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (10 : Nat)) := by
      rw [Real.log_pow]; norm_num
    have hlog_le : Real.log ((2 : ℝ) ^ (10 : Nat)) ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
      Real.log_le_log (by positivity) (by norm_num; exact hnk_r)
    have h10_log : (10 : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
      hpow.symm ▸ hlog_le
    rw [le_div_iff₀ hlog2_pos]; exact h10_log
  have hR_ge2 : 2 ≤ R := Nat.le_floor (by linarith)
  have hR_ge_sixth : L / 6 ≤ (R : ℝ) := by
    by_cases hL12 : L < 12
    · have h2R : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
      linarith
    · have h12L : 12 ≤ L := not_lt.mp hL12
      have hfloor_gt : (1 / 2 : ℝ) * L - 4 < (R : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((1 / 2 : ℝ) * L - 3)
        linarith
      linarith
  have hR_ub : (R : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log 2) - 3 := by
    have hfloor_le : (R : ℝ) ≤ (1 / 2 : ℝ) * L - 3 :=
      Nat.floor_le (by linarith)
    have hL_le : L ≤ Real.log (n : ℝ) / Real.log 2 := by
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog2_pos.le
      exact div_le_self hn_pos.le (by exact_mod_cast hk)
    linarith
  have h32k_sq : (32 * (k : ℝ)) ^ 2 ≤ (n : ℝ) * (k : ℝ) := by
    have hnk' : (1024 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk
    nlinarith
  have h32k_le_sqrt : 32 * (k : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hm_ge32k : 32 * k ≤ m := Nat.le_floor (by exact_mod_cast h32k_le_sqrt)
  have hm_pos : 1 ≤ m := by omega
  have hsqrt_le_div32 : Real.sqrt ((n : ℝ) * (k : ℝ)) ≤ (n : ℝ) / 32 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hnk' : (1024 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnk
    nlinarith
  have hm_le_div32 : (m : ℝ) ≤ (n : ℝ) / 32 :=
    (Nat.floor_le (Real.sqrt_nonneg _)).trans hsqrt_le_div32
  have hm_lt_n : m < n := by
    have : (m : ℝ) < (n : ℝ) := by linarith [show (1024 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn_ge]
    exact_mod_cast this
  have h2m_le_n : 2 * m ≤ n := by
    have : (2 * (m : ℝ)) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hclog_le : (Nat.clog 2 (m + 1) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 - 3 := by
    have hcl := nat_clog_two_le_log_add_one (m + 1)
    have hm1_le : ((m + 1 : Nat) : ℝ) ≤ (n : ℝ) / 16 := by
      have hn1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      push_cast; linarith
    have hmax_eq : max 1 ((m + 1 : Nat) : ℝ) = ((m + 1 : Nat) : ℝ) :=
      max_eq_right (by exact_mod_cast (by omega : 1 ≤ m + 1))
    rw [hmax_eq] at hcl
    have hlog_sub : Real.log ((n : ℝ) / 16) / Real.log 2 = Real.log (n : ℝ) / Real.log 2 - 4 := by
      rw [Real.log_div hn_pos.ne' (by norm_num), sub_div,
        show Real.log (16 : ℝ) = (4 : ℝ) * Real.log 2 from by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : Nat) by norm_num, Real.log_pow]; norm_num,
        mul_div_cancel_right₀ _ hlog2_pos.ne']
    have hlog_mono : Real.log ((m + 1 : Nat) : ℝ) / Real.log 2 ≤
        Real.log ((n : ℝ) / 16) / Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hm1_le) hlog2_pos.le
    linarith
  have hmean_ge15 : ∀ r < R, 15 * (k : ℝ) ≤ (m : ℝ) / (2 ^ r : ℝ) := by
    intro r hrR
    have hr1_le : ((r : Nat) : ℝ) ≤ (1 / 2 : ℝ) * L - 4 := by
      have hfloor_le : (R : ℝ) ≤ (1 / 2 : ℝ) * L - 3 := Nat.floor_le (by linarith)
      have hr_le : (r : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ R)
      linarith
    have h2r_le : (2 ^ r : ℝ) ≤ (1 / 16 : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast]
      have hexp : (2 : ℝ) ^ (r : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * L - 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1_le
      have hsq_nk : (2 : ℝ) ^ ((1 / 2 : ℝ) * L - 4) =
          (1 / 16 : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
        rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul_eq : Real.log 2 * ((1 / 2 : ℝ) * L) = (1 / 2 : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
          dsimp [L]; field_simp [hlog2_pos.ne']
        rw [hmul_eq, mul_comm (1 / 2 : ℝ), Real.exp_mul, Real.exp_log (by positivity),
          ← Real.sqrt_eq_rpow]
        ring
      exact hexp.trans_eq hsq_nk
    have hm_gt : (31 / 32 : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) ≤ (m : ℝ) := by
      have hlt : Real.sqrt ((n : ℝ) * (k : ℝ)) - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one (Real.sqrt ((n : ℝ) * (k : ℝ))); linarith
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hsqrt_id : Real.sqrt ((n : ℝ) * (k : ℝ)) / Real.sqrt ((n : ℝ) / (k : ℝ)) = (k : ℝ) := by
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]
      have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      field_simp [hsk.ne']
      exact Real.sq_sqrt hk_pos.le
    have hdiv_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    rw [le_div_iff₀ hdiv_pos]
    calc
      15 * (k : ℝ) * (2 ^ r : ℝ)
          ≤ 15 * (k : ℝ) * ((1 / 16 : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left h2r_le (by positivity)
      _ = (15 / 16 : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
            have heq : Real.sqrt ((n : ℝ) * (k : ℝ)) =
                (k : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
              rw [eq_comm, ← eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne', hsqrt_id]
            rw [heq]; ring
      _ ≤ (31 / 32 : ℝ) * Real.sqrt ((n : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
      _ ≤ (m : ℝ) := hm_gt
  have hlog_nm : (49 / 100 : ℝ) * L ≤ Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2 := by
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsqrt_div : (n : ℝ) / Real.sqrt ((n : ℝ) * (k : ℝ)) = Real.sqrt ((n : ℝ) / (k : ℝ)) := by
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le]
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      field_simp [hsn.ne', hsk.ne']
      exact (Real.sq_sqrt hn_pos.le).symm
    have hn_div_m : Real.sqrt ((n : ℝ) / (k : ℝ)) ≤ (n : ℝ) / (m : ℝ) := by
      rw [← hsqrt_div]
      exact div_le_div_of_nonneg_left hn_pos.le hm_r_pos hm_le_sqrt
    have hsqrt_ge32 : (32 : ℝ) ≤ Real.sqrt ((n : ℝ) / (k : ℝ)) :=
      Real.le_sqrt_of_sq_le (by linarith [hnk_r])
    have hsub_ge : (31 / 32 : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) ≤
        ((n - m : Nat) : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub hm_lt_n.le, sub_div, div_self hm_r_pos.ne']
      linarith
    have hlog_32_31 : Real.log (32 / 31 : ℝ) / Real.log 2 ≤ 1 / 10 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 31)
      have h2 := two_thirds_le_log_two
      rw [div_le_iff₀ hlog2_pos]; linarith
    have hlog_sqrt : Real.log (Real.sqrt ((n : ℝ) / (k : ℝ))) / Real.log 2 = (1 / 2 : ℝ) * L := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
      dsimp [L]; ring
    have hlog_ge : (1 / 2 : ℝ) * L - Real.log (32 / 31 : ℝ) / Real.log 2 ≤
        Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2 := by
      have hrw : (31 / 32 : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) =
          Real.sqrt ((n : ℝ) / (k : ℝ)) / (32 / 31 : ℝ) := by ring
      have hmono : Real.log (Real.sqrt ((n : ℝ) / (k : ℝ)) / (32 / 31 : ℝ)) / Real.log 2 ≤
          Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2 := by
        refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog2_pos.le
        rw [← hrw]; exact hsub_ge
      rw [Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' (by norm_num), sub_div,
        hlog_sqrt] at hmono
      exact hmono
    linarith
  exact ⟨hL_ge10, hR_ge2, hR_ge_sixth, hR_ub, hm_pos, hm_lt_n, h2m_le_n, hclog_le,
    hmean_ge15, hlog_nm⟩

/-- **KNPW17 Theorem 3 (`thm:urk`, `[KNPW17-E4]`):**
For `1 ≤ k`, `1024 * k ≤ n`, `0 ≤ δ`, and `50 * log₂ n ≤ (1 - δ) * k * log₂²(n / k)`, any
one-way public-coin randomized protocol solving `URSubsetSizeKRel n k` with failure probability `δ`
must send at least `(1 / 200) * (1 - δ) * k * log₂²(n / k)` bits. -/
theorem knpw17_theorem3_urSubsetSizeK_lb {n k c : Nat} {δ : ℝ}
    (hk : 1 ≤ k) (hnk : 1024 * k ≤ n) (hδ0 : 0 ≤ δ)
    (hlarge : 50 * (Real.log (n : ℝ) / Real.log 2) ≤
      (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2)
    (hR : HasOneWayRandRelCost (URSubsetSizeKRel n k) c δ) :
    (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
      (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (c : ℝ) := by
  classical
  have _ := hδ0
  rcases hR with ⟨P, hP⟩
  let L := Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2
  set m := Nat.floor (Real.sqrt ((n : ℝ) * (k : ℝ)))
  set R := Nat.floor ((1 / 2 : ℝ) * L - 3)
  obtain ⟨hL_ge10, hR_ge2, hR_ge_sixth, hR_ub, hm_pos, hm_lt_n, h2m_le_n, hclog_le,
    hmean_ge15, hlog_nm⟩ := knpw17_t3_params hk hnk
  have hm_le_n : m ≤ n := hm_lt_n.le
  let Ω := Fin n → Fin R → Bool
  let Om := Fin P.seeds × Ω
  let seeds := Fintype.card Om
  have hseeds_pos : 0 < seeds := by
    have : 0 < P.seeds := by
      by_contra h0
      have hz : P.seeds = 0 := Nat.eq_zero_of_not_pos h0
      have hs := P.μ_sum
      simp [hz] at hs
    have : Nonempty (Fin P.seeds) := Fin.pos_iff_nonempty.mp this
    exact Fintype.card_pos
  let eqOm : Fin seeds ≃ Om := (Fintype.equivFin Om).symm
  let μProd : Fin seeds → ℝ := fun i => P.μ (eqOm i).1 / (Fintype.card Ω : ℝ)
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hμProd_nn : ∀ i, 0 ≤ μProd i := fun i => div_nonneg (P.μ_nonneg _) hΩ_pos.le
  have hμProd_sum : ∑ i : Fin seeds, μProd i = 1 := by
    rw [Fintype.sum_equiv eqOm _ (fun om : Om => P.μ om.1 / (Fintype.card Ω : ℝ)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun x _ =>
      show (Fintype.card Ω : ℝ) * (P.μ x / (Fintype.card Ω : ℝ)) = P.μ x from
        mul_div_cancel₀ _ hΩ_pos.ne', P.μ_sum]
  let SubM := {S : Finset (Fin n) // S.card = m}
  let qOn : Om → SubM → Finset (Fin n) → Finset (Fin n) := fun om S0 C =>
    P.bob om.1 (P.alice om.1 (indAssign S0.1)) (indAssign C, m)
  let qDec : Fin P.seeds → Fin (2 ^ c) → Finset (Fin n) → Finset (Fin n) := fun x M C =>
    P.bob x M (indAssign C, m)
  let msg : Fin seeds → SubM → Fin (2 ^ c) := fun i S0 =>
    P.alice (eqOm i).1 (indAssign S0.1)
  let B : Fin seeds → SubM → Finset (Fin n) := fun i S0 =>
    S0.1 \ (encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).1
  let b : Fin seeds → SubM → Fin (2 ^ R) := fun i S0 =>
    bitsFunToFin R (encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).2
  let dec : Fin seeds → Fin (2 ^ c) → Finset (Fin n) → Fin (2 ^ R) → Finset (Fin n) :=
    fun i M Bset bword =>
      Bset ∪ (decKRec (qDec (eqOm i).1 M) (eqOm i).2 Bset (finToBitsFun bword.1) R).1
  have hB_le : ∀ i S0, (B i S0).card ≤ m := fun i S0 => by
    calc
      (S0.1 \ (encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).1).card ≤ S0.1.card :=
        Finset.card_le_card Finset.sdiff_subset
      _ = m := S0.2
  have hB_ge : ∀ i S0, m - m ≤ (B i S0).card := fun _ _ => by simp
  have hdec : ∀ i S0, dec i (msg i S0) (B i S0) (b i S0) = S0.1 := by
    intro i S0
    dsimp only [dec, msg, B, b]
    have hinv := encKRec_invariants k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R
    have hbf : finToBitsFun (bitsFunToFin R
        (encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).2).1 =
        (encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).2 :=
      finToBitsFun_bitsFunToFin hinv.2.1
    rw [hbf]
    exact (decKRec_encKRec_eq (qOn (eqOm i) S0) (eqOm i).2 S0.1).2
  have hlem2 := knpw17_lemma2_source_coding_gen hm_le_n μProd hμProd_nn hμProd_sum
    msg B b hB_le hB_ge dec hdec
  dsimp only at hlem2
  let expA : ℝ := ∑ S0 : SubM, (1 / (Nat.choose n m : ℝ)) *
    ∑ i : Fin seeds, μProd i * ((encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).1.card : ℝ)
  have hSubM_card : Fintype.card SubM = Nat.choose n m := card_subM_eq n m
  have hcho_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le_n)
  let μPair : Fin seeds × SubM → ℝ := fun p => μProd p.1 * (1 / (Nat.choose n m : ℝ))
  have hμPair_nn : ∀ p, 0 ≤ μPair p := fun p => mul_nonneg (hμProd_nn p.1) (by positivity)
  have hμPair_sum : ∑ p : Fin seeds × SubM, μPair p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [μPair, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hSubM_card, nsmul_eq_mul]
    have hdiv : (Nat.choose n m : ℝ) * (1 / (Nat.choose n m : ℝ)) = 1 := by
      field_simp [hcho_pos.ne']
    simp only [hdiv, mul_one, hμProd_sum]
  have hd_eq : ∑ p : Fin seeds × SubM, μPair p * ((B p.1 p.2).card : ℝ) = (m : ℝ) - expA := by
    have hcard_B : ∀ i S0, ((B i S0).card : ℝ) =
        (m : ℝ) - ((encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).1.card : ℝ) := fun i S0 => by
      have hinv := encKRec_invariants k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R
      have hcard_eq : (B i S0).card =
          m - (encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).1.card := by
        dsimp only [B]; rw [Finset.card_sdiff_of_subset hinv.1, S0.2]
      have hsub_le : (encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).1.card ≤ m :=
        (Finset.card_le_card hinv.1).trans_eq S0.2
      rw [hcard_eq, Nat.cast_sub hsub_le]
    calc
      ∑ p : Fin seeds × SubM, μPair p * ((B p.1 p.2).card : ℝ)
          = ∑ p : Fin seeds × SubM, (μPair p * (m : ℝ) -
              μPair p * ((encKRec k (qOn (eqOm p.1) p.2) (eqOm p.1).2 p.2.1 R).1.card : ℝ)) := by
            refine Finset.sum_congr rfl fun p _ => ?_; rw [hcard_B p.1 p.2]; ring
      _ = (∑ p : Fin seeds × SubM, μPair p) * (m : ℝ) -
            ∑ p : Fin seeds × SubM,
              μPair p * ((encKRec k (qOn (eqOm p.1) p.2) (eqOm p.1).2 p.2.1 R).1.card : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (m : ℝ) - expA := by
            rw [hμPair_sum, one_mul]; congr 1
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun S0 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [μPair]; ring
  have hlem4 := knpw17_lemma4_bits_saving hm_pos hm_lt_n h2m_le_n μPair hμPair_nn hμPair_sum
    (fun p => (B p.1 p.2).card) (fun p => hB_le p.1 p.2) hd_eq.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff_eq :
      (∑ i : Fin seeds, μProd i * ((1 / (Nat.choose n m : ℝ)) *
          ∑ S0 : SubM, Real.log (Nat.choose n (B i S0).card : ℝ) / Real.log 2)) +
        ∑ p : Fin seeds × SubM, μPair p *
          ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B p.1 p.2).card : ℝ)) / Real.log 2) =
        Real.log (Nat.choose n m : ℝ) / Real.log 2 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin seeds,
        μProd i * ((1 / (Nat.choose n m : ℝ)) *
            ∑ S0 : SubM, Real.log (Nat.choose n (B i S0).card : ℝ) / Real.log 2) +
          ∑ S0 : SubM, μPair (i, S0) *
            ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B i S0).card : ℝ)) / Real.log 2) =
          μProd i * (Real.log (Nat.choose n m : ℝ) / Real.log 2) := fun i => by
      dsimp only [μPair]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ S0 : SubM,
          μProd i * ((1 / (Nat.choose n m : ℝ)) * (Real.log (Nat.choose n (B i S0).card : ℝ) / Real.log 2)) +
            μProd i * (1 / (Nat.choose n m : ℝ)) *
              ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B i S0).card : ℝ)) / Real.log 2) =
            μProd i * ((1 / (Nat.choose n m : ℝ)) * (Real.log (Nat.choose n m : ℝ) / Real.log 2)) :=
        fun S0 => by ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, hSubM_card, nsmul_eq_mul]
      field_simp [hcho_pos.ne']
    calc
      (∑ i : Fin seeds, μProd i * ((1 / (Nat.choose n m : ℝ)) *
          ∑ S0 : SubM, Real.log (Nat.choose n (B i S0).card : ℝ) / Real.log 2)) +
        ∑ i : Fin seeds, ∑ S0 : SubM, μPair (i, S0) *
          ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B i S0).card : ℝ)) / Real.log 2)
          = ∑ i : Fin seeds, (μProd i * ((1 / (Nat.choose n m : ℝ)) *
              ∑ S0 : SubM, Real.log (Nat.choose n (B i S0).card : ℝ) / Real.log 2) +
            ∑ S0 : SubM, μPair (i, S0) *
              ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (B i S0).card : ℝ)) / Real.log 2)) :=
            Finset.sum_add_distrib.symm
      _ = ∑ i : Fin seeds, μProd i * (Real.log (Nat.choose n m : ℝ) / Real.log 2) :=
          Finset.sum_congr rfl fun i _ => h1 i
      _ = Real.log (Nat.choose n m : ℝ) / Real.log 2 := by rw [← Finset.sum_mul, hμProd_sum, one_mul]
  have hcomb : expA * (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2) ≤
      (c : ℝ) + (R : ℝ) + (Nat.clog 2 (m + 1) : ℝ) + 1 := by
    linarith [hlem2, hlem4, hdiff_eq]
  have hper_S0 : ∀ S0 : SubM,
      (R : ℝ) * ((9 / 20 : ℝ) * (1 - δ) * (k : ℝ)) ≤
        ∑ i : Fin seeds, μProd i * ((encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).1.card : ℝ) := by
    intro S0
    have hswap_sum :
        (∑ i : Fin seeds, μProd i * ((encKRec k (qOn (eqOm i) S0) (eqOm i).2 S0.1 R).1.card : ℝ)) =
          ∑ r0 : Fin R, ∑ om : Om, (P.μ om.1 / (Fintype.card Ω : ℝ)) *
            (if encKRoundOk k (fun C => P.bob om.1 (P.alice om.1 (indAssign S0.1))
                (indAssign C, S0.1.card)) S0.1 (subSampleAt om.2 r0.1) then
              ((P.bob om.1 (P.alice om.1 (indAssign S0.1))
                  (indAssign (S0.1 \ (S0.1 ∩ subSampleAt om.2 r0.1)), S0.1.card) ∩
                ((S0.1 ∩ subSampleAt om.2 r0.1) \
                  (S0.1 ∩ subSampleAt om.2 (r0.1 + 1)))).card : ℝ) else 0) := by
      rw [Fintype.sum_equiv eqOm _ (fun om : Om => (P.μ om.1 / (Fintype.card Ω : ℝ)) *
        ((encKRec k (qOn om S0) om.2 S0.1 R).1.card : ℝ)) (fun _ => rfl)]
      have hcard_f : ∀ om : Om,
          ((encKRec k (qOn om S0) om.2 S0.1 R).1.card : ℝ) =
            ∑ r0 : Fin R,
              if encKRoundOk k (fun C => P.bob om.1 (P.alice om.1 (indAssign S0.1))
                  (indAssign C, S0.1.card)) S0.1 (subSampleAt om.2 r0.1) then
                ((P.bob om.1 (P.alice om.1 (indAssign S0.1))
                    (indAssign (S0.1 \ (S0.1 ∩ subSampleAt om.2 r0.1)), S0.1.card) ∩
                  ((S0.1 ∩ subSampleAt om.2 r0.1) \
                    (S0.1 ∩ subSampleAt om.2 (r0.1 + 1)))).card : ℝ) else 0 := by
        intro om
        have hinv := encKRec_invariants k (qOn om S0) om.2 S0.1 R
        rw [hinv.2.2.2.2, Nat.cast_sum]
        simp_rw [apply_ite Nat.cast, Nat.cast_zero]
        rw [← Fin.sum_univ_eq_sum_range (fun j =>
          if (encKRec k (qOn om S0) om.2 S0.1 R).2 j then
            ((qOn om S0 (S0.1 \ (S0.1 ∩ subSampleAt om.2 j)) ∩
              ((S0.1 ∩ subSampleAt om.2 j) \
                (S0.1 ∩ subSampleAt om.2 (j + 1)))).card : ℝ) else 0) R]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        have hfl := hinv.2.2.1 r0.1 r0.isLt
        by_cases hb : (encKRec k (qOn om S0) om.2 S0.1 R).2 r0.1 = true
        · have hok : encKRoundOk k (fun C => P.bob om.1 (P.alice om.1 (indAssign S0.1))
              (indAssign C, m)) S0.1 (subSampleAt om.2 r0.1) := hfl.mp hb
          simp only [qOn, S0.2, hb, hok, ↓reduceIte]
        · have hnok : ¬ encKRoundOk k (fun C => P.bob om.1 (P.alice om.1 (indAssign S0.1))
              (indAssign C, m)) S0.1 (subSampleAt om.2 r0.1) := fun h => hb (hfl.mpr h)
          simp only [qOn, S0.2, hb, Bool.false_eq_true, hnok, ↓reduceIte]
      simp_rw [hcard_f, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hswap_sum]
    calc
      (R : ℝ) * ((9 / 20 : ℝ) * (1 - δ) * (k : ℝ))
          = ∑ _r0 : Fin R, (9 / 20 : ℝ) * (1 - δ) * (k : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun r0 _ => by
            have hmean' : 15 * (k : ℝ) ≤ (S0.1.card : ℝ) / (2 ^ r0.1 : ℝ) := by
              rw [S0.2]; exact hmean_ge15 r0.1 r0.isLt
            exact knpw17_t3_round_expected_extract hk r0 S0.1 hmean' P hP
  have hSubM_card : Fintype.card SubM = Nat.choose n m := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun S : Finset (Fin n) => S.card = m) =
        (Finset.univ : Finset (Fin n)).powersetCard m := by ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcho_pos : (0 : ℝ) < (Nat.choose n m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le_n)
  have hexpA_lb : (R : ℝ) * ((9 / 20 : ℝ) * (1 - δ) * (k : ℝ)) ≤ expA := by
    calc
      (R : ℝ) * ((9 / 20 : ℝ) * (1 - δ) * (k : ℝ))
          = ∑ _S0 : SubM, (1 / (Nat.choose n m : ℝ)) * ((R : ℝ) * ((9 / 20 : ℝ) * (1 - δ) * (k : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, hSubM_card, nsmul_eq_mul]
            field_simp [hcho_pos.ne']
      _ ≤ expA := Finset.sum_le_sum fun S0 _ => mul_le_mul_of_nonneg_left (hper_S0 S0) (by positivity)
  have hexpA_nn : 0 ≤ expA :=
    Finset.sum_nonneg fun S0 _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hμProd_nn i) (Nat.cast_nonneg _))
  have hL_nn : 0 ≤ L := by linarith
  have hlog_nm_nn : 0 ≤ Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2 := by
    linarith [hlog_nm]
  have h1δ_nn : 0 ≤ 1 - δ := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hlogn_pos : 0 < Real.log (n : ℝ) / Real.log 2 :=
      div_pos (Real.log_pos (by linarith)) hlog2_pos
    by_contra hlt; push Not at hlt
    have : (1 - δ) * (k : ℝ) * L ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg _)) (sq_nonneg _)
    linarith [hlarge]
  have hprod_lb :
      (441 / 12000 : ℝ) * (1 - δ) * (k : ℝ) * L ^ 2 ≤
        (c : ℝ) + (R : ℝ) + (Nat.clog 2 (m + 1) : ℝ) + 1 := by
    have h1 := mul_le_mul hexpA_lb hlog_nm (mul_nonneg (by norm_num) hL_nn) hexpA_nn
    have h2 : (441 / 12000 : ℝ) * (1 - δ) * (k : ℝ) * L ^ 2 ≤
        (R : ℝ) * ((9 / 20 : ℝ) * (1 - δ) * (k : ℝ)) * ((49 / 100 : ℝ) * L) := by
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      calc
        (441 / 12000 : ℝ) * (1 - δ) * (k : ℝ) * L ^ 2
            = (L / 6) * ((9 / 20 : ℝ) * (1 - δ) * (k : ℝ)) * ((49 / 100 : ℝ) * L) := by ring
        _ ≤ (R : ℝ) * ((9 / 20 : ℝ) * (1 - δ) * (k : ℝ)) * ((49 / 100 : ℝ) * L) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hR_ge_sixth (by positivity)) (by positivity)
    exact h2.trans (h1.trans hcomb)
  have hover : (R : ℝ) + (Nat.clog 2 (m + 1) : ℝ) + 1 ≤
      (3 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by linarith
  linarith [hprod_lb, hover, hlarge]

/-- **KNPW17 Theorem 3 for `URSubsetKRel` (`[KNPW17-E4]`):** -/
theorem knpw17_theorem3_urSubsetK_lb {n k c : Nat} {δ : ℝ}
    (hk : 1 ≤ k) (hnk : 1024 * k ≤ n) (hδ0 : 0 ≤ δ)
    (hlarge : 50 * (Real.log (n : ℝ) / Real.log 2) ≤
      (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2)
    (hR : HasOneWayRandRelCost (URSubsetKRel n k) c δ) :
    (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
      (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (c : ℝ) := by
  have hsub : HasOneWayRandRelCost (URSubsetSizeKRel n k) c δ := by
    rcases hR with ⟨P, hP⟩
    refine ⟨⟨P.seeds, P.μ, P.μ_nonneg, P.μ_sum, P.alice, fun r msg ym => P.bob r msg ym.1⟩, ?_⟩
    intro x ym ⟨S, hS⟩
    have hex : ∃ S', URSubsetKRel n k x ym.1 S' := ⟨S, hS.1.1, hS.2⟩
    refine (hP x ym.1 hex).trans_eq ?_
    unfold OneWayRandRelProtocol.successProbRel
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : URSubsetKRel n k x ym.1 (P.bob r (P.alice r x) ym.1)
    · have h2 : URSubsetSizeKRel n k x ym (P.bob r (P.alice r x) ym.1) := ⟨hS.1, h1.2⟩
      simp [h1, h2]
    · have h2 : ¬ URSubsetSizeKRel n k x ym (P.bob r (P.alice r x) ym.1) := fun h =>
        h1 ⟨h.1.1, h.2⟩
      simp [h1, h2]
  exact knpw17_theorem3_urSubsetSizeK_lb hk hnk hδ0 hlarge hsub

/-- **KNPW17 Theorem 3 for `URKRel` (`[KNPW17-E4]`):** -/
theorem knpw17_theorem3_urK_lb {n k c : Nat} {δ : ℝ}
    (hk : 1 ≤ k) (hnk : 1024 * k ≤ n) (hδ0 : 0 ≤ δ)
    (hlarge : 50 * (Real.log (n : ℝ) / Real.log 2) ≤
      (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2)
    (hR : HasOneWayRandRelCost (URKRel n k) c δ) :
    (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
      (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (c : ℝ) :=
  knpw17_theorem3_urSubsetK_lb hk hnk hδ0 hlarge (urK_reduces_to_urSubsetK hR).1

/-! ## Section 3: Streaming Applications (`Claims 1–3` & `[KNPW17-E7]`) -/

/-- A stream `σ : List (Fin n)` has `i : Fin n` as a duplicate iff `2 ≤ σ.count i`. -/
def HasDuplicate {n : Nat} (σ : List (Fin n)) (i : Fin n) : Prop :=
  2 ≤ σ.count i

/-- Computable `Decidable` instance for `HasDuplicate`. -/
instance instDecidableHasDuplicate {n : Nat} (σ : List (Fin n)) (i : Fin n) :
    Decidable (HasDuplicate σ i) :=
  inferInstanceAs (Decidable (2 ≤ σ.count i))

/-- Single-pass streaming correctness for `FindDuplicate(n)` with failure probability `≤ δ`:
on every input stream of length `n + 1` over `Fin n`, outputs a duplicate with probability `≥ 1 - δ`. -/
def SolvesFindDuplicate (n S : Nat) (A : RandOnePassStreamAlgo (Fin n) (Fin n) S) (δ : ℝ) : Prop :=
  ∀ σ : List (Fin n), σ.length = n + 1 →
    1 - δ ≤ RandOnePassStreamAlgo.successProbPred A σ (HasDuplicate σ)

/-- Alice's `FindDuplicate` stream encoding of `x : Assignment n`: sorted `Nodup` list of `supp(x)`. -/
def findDupStreamA {n : Nat} (x : Assignment n) : List (Fin n) :=
  (List.finRange n).filter fun i => x i

/-- Bob's guarded distinct-suffix `FindDuplicate` stream (`[KNPW17-E7]`): first `n + 1 - m` distinct
elements of `[n] \ supp(y)`. -/
def findDupStreamB {n : Nat} (ym : Assignment n × Nat) : List (Fin n) :=
  ((List.finRange n).filter fun i => !ym.1 i).take (n + 1 - ym.2)

/-- `findDupStreamA x` is duplicate-free (`Nodup`) and has length `(suppSet x).card`. -/
theorem findDupStreamA_props {n : Nat} (x : Assignment n) :
    (findDupStreamA x).Nodup ∧ (findDupStreamA x).length = (suppSet x).card ∧
      ∀ i : Fin n, i ∈ findDupStreamA x ↔ x i = true := by
  have hnd : (findDupStreamA x).Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hmem : ∀ i : Fin n, i ∈ findDupStreamA x ↔ x i = true := fun i => by
    simp [findDupStreamA]
  refine ⟨hnd, ?_, hmem⟩
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i
  simp [findDupStreamA, mem_suppSet]

/-- Under the `URSubsetSizeRel` promise `supp(y) ⊂ supp(x)` and `m = |supp(x)|`, Bob's guarded
suffix `findDupStreamB (y, m)` is `Nodup`, has length `n + 1 - m`, and `(findDupStreamA x ++
findDupStreamB (y, m))` duplicates an element iff it belongs to `supp(x) \ supp(y)`. -/
theorem findDup_guarded_reduction_props {n : Nat} {x : Assignment n} {ym : Assignment n × Nat}
    (hprom : suppSet ym.1 ⊂ suppSet x ∧ ym.2 = (suppSet x).card) :
    (findDupStreamA x ++ findDupStreamB ym).length = n + 1 ∧
      ∀ i : Fin n, HasDuplicate (findDupStreamA x ++ findDupStreamB ym) i →
        URSubsetSizeRel n x ym i := by
  have hA := findDupStreamA_props x
  have hndB : (findDupStreamB ym).Nodup :=
    (List.Nodup.filter _ (List.nodup_finRange n)).sublist (List.take_sublist _ _)
  let comp := (List.finRange n).filter fun i => !ym.1 i
  have hndC : comp.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hcomp_card : comp.length = n - (suppSet ym.1).card := by
    have h1 : comp.toFinset = (Finset.univ \ suppSet ym.1 : Finset (Fin n)) := by
      ext i; simp [comp, mem_suppSet]
    rw [← List.toFinset_card_of_nodup hndC, h1,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hsub_lt : (suppSet ym.1).card < (suppSet x).card := Finset.card_lt_card hprom.1
  have hm_le : ym.2 ≤ n := by
    rw [hprom.2]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have htake_le : n + 1 - ym.2 ≤ comp.length := by
    rw [hcomp_card, hprom.2]; omega
  have hlenB : (findDupStreamB ym).length = n + 1 - ym.2 := by
    dsimp only [findDupStreamB]
    rw [List.length_take, Nat.min_eq_left htake_le]
  have hlen_tot : (findDupStreamA x ++ findDupStreamB ym).length = n + 1 := by
    rw [List.length_append, hA.2.1, hlenB, hprom.2]; omega
  refine ⟨hlen_tot, fun i hdup => ⟨hprom, ?_⟩⟩
  have hcA : (findDupStreamA x).count i ≤ 1 := List.nodup_iff_count_le_one.mp hA.1 i
  have hcB : (findDupStreamB ym).count i ≤ 1 := List.nodup_iff_count_le_one.mp hndB i
  have hc_tot : (findDupStreamA x).count i + (findDupStreamB ym).count i =
      (findDupStreamA x ++ findDupStreamB ym).count i := (List.count_append).symm
  have hcA_ge1 : 1 ≤ (findDupStreamA x).count i := by
    have h2 : 2 ≤ (findDupStreamA x ++ findDupStreamB ym).count i := hdup
    omega
  have hcB_ge1 : 1 ≤ (findDupStreamB ym).count i := by
    have h2 : 2 ≤ (findDupStreamA x ++ findDupStreamB ym).count i := hdup
    omega
  have hiA : i ∈ findDupStreamA x := List.count_pos_iff.mp (by omega)
  have hiB : i ∈ findDupStreamB ym := List.count_pos_iff.mp (by omega)
  have hiC : i ∈ comp := List.mem_of_mem_take hiB
  simp only [comp, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at hiC
  exact ⟨(hA.2.2 i).mp hiA, hiC⟩

/-- **KNPW17 Claim 1 (`FindDuplicate(n)` Space Lower Bound, `[KNPW17-E7]`):**
Every `S`-bit randomized single-pass streaming algorithm solving `FindDuplicate(n)` with error `≤ δ`
(`64 ≤ log₂(1/δ) ≤ n/64`) requires `S ≥ (1 / 2048) * log₂(1 / δ) * log₂²(n / log₂(1 / δ))`. -/
theorem knpw17_claim1_findDuplicate_lb {n S : Nat} {δ : ℝ} (hδ0 : 0 < δ)
    (ht : 64 ≤ Real.log (1 / δ) / Real.log 2)
    (hnt : 64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ))
    (A : RandOnePassStreamAlgo (Fin n) (Fin n) S) (hA : SolvesFindDuplicate n S A δ) :
    (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
      (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (S : ℝ) := by
  have hcost : HasOneWayRandRelCost (URSubsetSizeRel n) S δ := by
    refine onePassStream_to_oneWayRandRel A findDupStreamA findDupStreamB (URSubsetSizeRel n) ?_
    intro x ym ⟨_, hprom, _⟩
    obtain ⟨hlen, hred⟩ := findDup_guarded_reduction_props hprom
    refine le_trans (hA (findDupStreamA x ++ findDupStreamB ym) hlen) ?_
    unfold RandOnePassStreamAlgo.successProbPred
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hred _ h1) h2
    · exact A.μ_nonneg r
    · exact le_rfl
  exact knpw17_theorem2_urSubsetSize_lb hδ0 ht hnt hcost

/-- **Explicit `[KNPW17-E7]` Counterexample (Necessity of Distinct Padding in `Claim 1`):**
For `n = 3`, `x = indAssign {0, 1}`, `y = indAssign {0}`, Bob's duplicate padding suffix `[2, 2]`
creates a spurious duplicate `2` outside `supp(x) \ supp(y)` on `[0, 1, 2, 2]`. -/
theorem knpw17_claim1_unguarded_spurious_counterexample :
    let x : Assignment 3 := indAssign ({0, 1} : Finset (Fin 3))
    let y : Assignment 3 := indAssign ({0} : Finset (Fin 3))
    let σ : List (Fin 3) := [0, 1, 2, 2]
    suppSet y ⊂ suppSet x ∧ σ.length = 4 ∧ HasDuplicate σ 2 ∧ ¬ URSubsetSizeRel 3 x (y, 2) 2 := by
  refine ⟨?_, by decide, by decide, fun h => ?_⟩
  · rw [Finset.ssubset_iff_subset_ne, suppSet_indAssign, suppSet_indAssign]
    decide
  · have h2 : indAssign ({0, 1} : Finset (Fin 3)) 2 = true := h.2.1
    revert h2; decide

/-- Strict turnstile update `(coord, isAdd)` on `[n]` (`true` adds `+1`, `false` adds `-1`). -/
abbrev TurnstileUpdate (n : Nat) := Fin n × Bool

/-- Net coordinate frequency `freq_σ(i) : Int` induced by a turnstile update stream. -/
def turnstileFreq {n : Nat} (σ : List (TurnstileUpdate n)) (i : Fin n) : Int :=
  (σ.count (i, true) : Int) - (σ.count (i, false) : Int)

/-- Additivity of `turnstileFreq` under stream concatenation. -/
theorem turnstileFreq_append {n : Nat} (σ₁ σ₂ : List (TurnstileUpdate n)) (i : Fin n) :
    turnstileFreq (σ₁ ++ σ₂) i = turnstileFreq σ₁ i + turnstileFreq σ₂ i := by
  simp only [turnstileFreq, List.count_append, Int.natCast_add]
  omega

/-- Strict `{0, 1}^n` turnstile invariant: every prefix induces coordinates in `{0, 1}`. -/
def IsStrictTurnstile01 {n : Nat} (σ : List (TurnstileUpdate n)) : Prop :=
  ∀ pref, pref <+: σ → ∀ i : Fin n, turnstileFreq pref i = 0 ∨ turnstileFreq pref i = 1

/-- Support set `supp(σ)` of a turnstile stream (`freq_σ(i) = 1`). -/
def turnstileSupp {n : Nat} (σ : List (TurnstileUpdate n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => turnstileFreq σ i = 1

/-- Valid `support-finding_k` output on strict `{0, 1}^n` stream `σ`: `T ⊆ supp(σ)` with
`|T| = min k |supp(σ)|`. -/
def ValidSupportK {n : Nat} (k : Nat) (σ : List (TurnstileUpdate n)) (T : Finset (Fin n)) : Prop :=
  T ⊆ turnstileSupp σ ∧ T.card = min k (turnstileSupp σ).card

/-- Randomized `S`-bit single-pass streaming algorithm solving `support-finding_k` on nonempty
strict `{0, 1}^n` streams with error probability `≤ δ`. -/
def SolvesSupportFindingK (n k S : Nat)
    (A : RandOnePassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S) (δ : ℝ) : Prop :=
  ∀ σ : List (TurnstileUpdate n), IsStrictTurnstile01 σ → turnstileSupp σ ≠ ∅ →
    1 - δ ≤ RandOnePassStreamAlgo.successProbPred A σ (ValidSupportK k σ)

/-- Alice's turnstile insertion stream for `x : Assignment n` (`+1` for each `i ∈ supp(x)`). -/
def turnstileStreamA {n : Nat} (x : Assignment n) : List (TurnstileUpdate n) :=
  (findDupStreamA x).map fun i => (i, true)

/-- Bob's turnstile deletion stream for `y : Assignment n` (`-1` for each `i ∈ supp(y)`). -/
def turnstileStreamB {n : Nat} (y : Assignment n) : List (TurnstileUpdate n) :=
  (findDupStreamA y).map fun i => (i, false)

/-- Count lemma for mapped pairs `(i, b)` along a `Nodup` list `xs`. -/
theorem count_map_pair_of_nodup {n : Nat} {xs : List (Fin n)} (hnd : xs.Nodup) (b b' : Bool)
    (i : Fin n) :
    (xs.map fun j => (j, b)).count (i, b') = if b = b' ∧ i ∈ xs then 1 else 0 := by
  have hinj : Function.Injective (fun j : Fin n => (j, b)) := fun _ _ h => (Prod.mk.inj h).1
  have hnd_m : (xs.map fun j => (j, b)).Nodup := hnd.map hinj
  by_cases hcond : b = b' ∧ i ∈ xs
  · rcases hcond with ⟨hb, hi⟩
    subst hb
    have hmem : (i, b) ∈ xs.map fun j => (j, b) := List.mem_map.mpr ⟨i, hi, rfl⟩
    have hc1 := List.nodup_iff_count_le_one.mp hnd_m (i, b)
    have hcp : 1 ≤ (xs.map fun j => (j, b)).count (i, b) := List.count_pos_iff.mpr hmem
    simp only [hi, and_self, ↓reduceIte]
    omega
  · have hnmem : (i, b') ∉ xs.map fun j => (j, b) := by
      intro hmem; rcases List.mem_map.mp hmem with ⟨j, hj, heq⟩
      have hp := Prod.mk.inj heq
      exact hcond ⟨hp.2, hp.1 ▸ hj⟩
    simp only [hcond, ↓reduceIte, List.count_eq_zero.mpr hnmem]

/-- Exact strict-`{0,1}` reduction from `URSubsetKRel n k` to `support-finding_k`: whenever
`supp(y) ⊂ supp(x)`, `(turnstileStreamA x ++ turnstileStreamB y)` is a valid strict `{0, 1}^n`
stream with support `diffSet x y ≠ ∅`, matching `ValidSupportK` with `URSubsetKRel`. -/
theorem turnstile_urSubsetK_reduction_props {n k : Nat} {x y : Assignment n}
    (hsub : suppSet y ⊂ suppSet x) :
    IsStrictTurnstile01 (turnstileStreamA x ++ turnstileStreamB y) ∧
      turnstileSupp (turnstileStreamA x ++ turnstileStreamB y) ≠ ∅ ∧
      ∀ T : Finset (Fin n),
        ValidSupportK k (turnstileStreamA x ++ turnstileStreamB y) T ↔ URSubsetKRel n k x y T := by
  have hA := findDupStreamA_props x
  have hB := findDupStreamA_props y
  have hsupp_eq : turnstileSupp (turnstileStreamA x ++ turnstileStreamB y) = diffSet x y := by
    ext i
    rw [turnstileSupp, Finset.mem_filter, mem_diffSet, turnstileFreq_append]
    simp only [Finset.mem_univ, true_and]
    rw [turnstileFreq, turnstileFreq, turnstileStreamA, turnstileStreamB,
      count_map_pair_of_nodup hA.1 true true i, count_map_pair_of_nodup hA.1 true false i,
      count_map_pair_of_nodup hB.1 false true i, count_map_pair_of_nodup hB.1 false false i]
    simp only [hA.2.2 i, hB.2.2 i]
    by_cases hx : x i = true <;> by_cases hy : y i = true
    · simp [hx, hy]
    · simp [hx, hy]
    · have hxt : x i = true := mem_suppSet.mp (hsub.1 (mem_suppSet.mpr hy))
      exact absurd hxt hx
    · simp [hx, hy]
  have hne_emp : turnstileSupp (turnstileStreamA x ++ turnstileStreamB y) ≠ ∅ := by
    rw [hsupp_eq]
    obtain ⟨w, hwx, hwny⟩ := Finset.exists_of_ssubset hsub
    refine Finset.Nonempty.ne_empty ⟨w, ?_⟩
    rw [diffSet_eq_sdiff_of_subset hsub.1]
    exact Finset.mem_sdiff.mpr ⟨hwx, hwny⟩
  have hstrict : IsStrictTurnstile01 (turnstileStreamA x ++ turnstileStreamB y) := by
    intro pref hpref i
    have hsplit : pref <+: turnstileStreamA x ∨
        ∃ pB, pB <+: turnstileStreamB y ∧ pref = turnstileStreamA x ++ pB := by
      rcases hpref with ⟨tail, hcat⟩
      by_cases hlen : pref.length ≤ (turnstileStreamA x).length
      · refine Or.inl ⟨(turnstileStreamA x).drop pref.length, ?_⟩
        have ht := congrArg (List.take (turnstileStreamA x).length) hcat
        rw [List.take_left] at ht
        have hdrop : pref ++ tail.take ((turnstileStreamA x).length - pref.length) =
            turnstileStreamA x := by
          simpa [List.take_append, List.take_of_length_le hlen] using ht
        have hp := congrArg (List.take pref.length) hdrop
        rw [List.take_left] at hp
        conv_lhs => arg 1; rw [hp]
        exact List.take_append_drop pref.length (turnstileStreamA x)
      · have hgt : (turnstileStreamA x).length ≤ pref.length := Nat.le_of_not_ge hlen
        refine Or.inr ⟨pref.drop (turnstileStreamA x).length, ⟨tail, ?_⟩, ?_⟩
        · have hd := congrArg (List.drop (turnstileStreamA x).length) hcat
          rw [List.drop_left, List.drop_append_of_le_length hgt] at hd
          exact hd
        · have ht := congrArg (List.take (turnstileStreamA x).length) hcat
          rw [List.take_left, List.take_append_of_le_length hgt] at ht
          conv_lhs => rw [← List.take_append_drop (turnstileStreamA x).length pref, ht]
    rcases hsplit with hpA | ⟨pB, hpB, rfl⟩
    · have hndP : (findDupStreamA x).Nodup := hA.1
      have hc0 : pref.count (i, false) = 0 := List.count_eq_zero.mpr fun hm => by
        rcases List.mem_map.mp (hpA.mem hm) with ⟨j, _, heq⟩; cases heq
      have hc1 : pref.count (i, true) ≤ 1 := by
        have hm : (turnstileStreamA x).count (i, true) ≤ 1 := by
          simp only [turnstileStreamA, count_map_pair_of_nodup hndP]; split_ifs <;> decide
        exact (hpA.sublist.count_le _).trans hm
      simp only [turnstileFreq, hc0]; omega
    · have hposB : (turnstileStreamA x).count (i, false) = 0 := List.count_eq_zero.mpr fun hm => by
        rcases List.mem_map.mp hm with ⟨j, _, heq⟩; cases heq
      have hposT : (turnstileStreamB y).count (i, true) = 0 := List.count_eq_zero.mpr fun hm => by
        rcases List.mem_map.mp hm with ⟨j, _, heq⟩; cases heq
      have hpbT : pB.count (i, true) = 0 := by
        have := hpB.sublist.count_le (i, true); omega
      have hpbF : pB.count (i, false) ≤ 1 := by
        have hm : (turnstileStreamB y).count (i, false) ≤ 1 := by
          rw [turnstileStreamB, count_map_pair_of_nodup hB.1]
          split_ifs <;> decide
        exact (hpB.sublist.count_le _).trans hm
      have hpb_imp : pB.count (i, false) = 1 → (turnstileStreamA x).count (i, true) = 1 := fun h1 => by
        have hm : (i, false) ∈ turnstileStreamB y := hpB.mem (List.count_pos_iff.mp (by omega))
        rcases List.mem_map.mp hm with ⟨j, hj, heq⟩
        have hij : j = i := (Prod.mk.inj heq).1
        have hy_i : y i = true := hij ▸ (hB.2.2 j).mp hj
        have hx_i : x i = true := mem_suppSet.mp (hsub.1 (mem_suppSet.mpr hy_i))
        rw [turnstileStreamA, count_map_pair_of_nodup hA.1 true true i]
        simp only [hA.2.2 i, hx_i, and_self, ↓reduceIte]
      have hcA_le : (turnstileStreamA x).count (i, true) ≤ 1 := by
        rw [turnstileStreamA, count_map_pair_of_nodup hA.1]
        split_ifs <;> decide
      rw [turnstileFreq_append, turnstileFreq, turnstileFreq]
      rw [hposB, hpbT]
      by_cases h0 : pB.count (i, false) = 0
      · rw [h0]; omega
      · have hp1 : pB.count (i, false) = 1 := by omega
        have hA1 := hpb_imp hp1
        rw [hp1, hA1]; omega
  refine ⟨hstrict, hne_emp, fun T => ?_⟩
  simp only [ValidSupportK, URSubsetKRel, hsupp_eq, hsub, true_and]

/-- **Reduction (`support-finding_k` → `URSubsetKRel n k` & `URSubsetRel n`):**
Any `S`-bit streaming algorithm for `support-finding_k` yields a `HasOneWayRandRelCost (URSubsetKRel n k) S δ`,
and when `1 ≤ k`, also `HasOneWayRandRelCost (URSubsetRel n) S δ`. -/
theorem supportFindingK_to_urSubsetK {n k S : Nat} {δ : ℝ}
    (A : RandOnePassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S)
    (hA : SolvesSupportFindingK n k S A δ) :
    HasOneWayRandRelCost (URSubsetKRel n k) S δ ∧
      (1 ≤ k → 0 < n → HasOneWayRandRelCost (URSubsetRel n) S δ) := by
  have hK : HasOneWayRandRelCost (URSubsetKRel n k) S δ := by
    refine onePassStream_to_oneWayRandRel A turnstileStreamA turnstileStreamB (URSubsetKRel n k) ?_
    intro x y ⟨_, hsub, _⟩
    obtain ⟨hstrict, hne, hiff⟩ := turnstile_urSubsetK_reduction_props (k := k) hsub
    refine le_trans (hA (turnstileStreamA x ++ turnstileStreamB y) hstrict hne) ?_
    unfold RandOnePassStreamAlgo.successProbPred
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ((hiff _).mp h1) h2
    · exact A.μ_nonneg r
    · exact le_rfl
  refine ⟨hK, fun hk hn_pos => ?_⟩
  rcases hK with ⟨P, hP⟩
  let dflt : Fin n := ⟨0, hn_pos⟩
  refine ⟨⟨P.seeds, P.μ, P.μ_nonneg, P.μ_sum, P.alice,
    fun r msg y => ((P.bob r msg y).toList.head?.getD dflt)⟩, ?_⟩
  intro x y ⟨i, hsub, hxi, hyi⟩
  have hexK : ∃ T, URSubsetKRel n k x y T := by
    obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq (min_le_right k (diffSet x y).card)
    exact ⟨T, hsub, hTs, hTc⟩
  refine le_trans (hP x y hexK) ?_
  unfold OneWayRandRelProtocol.successProbRel
  refine Finset.sum_le_sum fun r _ => ?_
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    refine ⟨hsub, ?_⟩
    have hdiff_pos : 0 < (diffSet x y).card :=
      Finset.card_pos.mpr ⟨i, mem_diffSet.mpr (by simp [hxi, hyi])⟩
    have hcard_pos : 0 < (P.bob r (P.alice r x) y).card := by
      rw [h1.2.2]; exact lt_min hk hdiff_pos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard_pos
    have hmem_l : j ∈ (P.bob r (P.alice r x) y).toList := Finset.mem_toList.mpr hj
    cases hl : (P.bob r (P.alice r x) y).toList with
    | nil => rw [hl] at hmem_l; simp at hmem_l
    | cons a _ =>
        have ha_mem : a ∈ P.bob r (P.alice r x) y := by
          rw [← Finset.mem_toList, hl]; exact List.mem_cons_self
        have ha_diff := mem_diffSet.mp (h1.2.1 ha_mem)
        by_cases hay : y a = true
        · have hax := mem_suppSet.mp (hsub.1 (mem_suppSet.mpr hay))
          exact absurd (by rw [hax, hay]) ha_diff
        · have hayf : y a = false := Bool.eq_false_iff.mpr hay
          have hax : x a = true := by
            cases hv : x a <;> simp_all
          simpa [hl] using And.intro hax hayf
  · simpa using P.μ_nonneg r
  · exact le_rfl

/-- **KNPW17 Claim 2 (`support-finding_k` Lower Bounds):**
Every `S`-bit streaming algorithm for `support-finding_k` satisfies both the `Theorem 3`
`k log₂²(n/k)` lower bound and (via `Theorem 2`) the `log₂(1/δ) log₂²(n / log₂(1/δ))` lower bound. -/
theorem knpw17_claim2_supportFindingK_lb {n k S : Nat} {δ : ℝ} (hk : 1 ≤ k)
    (A : RandOnePassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S)
    (hA : SolvesSupportFindingK n k S A δ) :
    ((1024 * k ≤ n → 0 ≤ δ →
        50 * (Real.log (n : ℝ) / Real.log 2) ≤
          (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 →
        (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
          (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (S : ℝ)) ∧
     (0 < δ → 64 ≤ Real.log (1 / δ) / Real.log 2 →
        64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) →
        (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
          (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (S : ℝ))) := by
  have ⟨hK, hU⟩ := supportFindingK_to_urSubsetK A hA
  refine ⟨fun hnk hδ0 hlarge => knpw17_theorem3_urSubsetK_lb hk hnk hδ0 hlarge hK,
    fun hδ0 ht hnt => ?_⟩
  have hn_pos : 0 < n := by
    by_contra h0
    have hz : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, Nat.cast_zero] at hnt
    linarith
  exact knpw17_theorem2_urSubset_lb hδ0 ht hnt (hU hk hn_pos)

/-- On any strict `{0, 1}^n` turnstile stream, every nonzero coordinate has `|z_i| = 1`, so for
every real `p ≥ 0`, `|z_i|^p = 1`: all `min(k, |supp(z)|)`-subsets of `supp(z)` carry identical
`ℓ_p` weight. -/
theorem turnstile01_lp_weight_uniform {n : Nat} {σ : List (TurnstileUpdate n)}
    (hstrict : IsStrictTurnstile01 σ) (p : ℝ) :
    ∀ i ∈ turnstileSupp σ, ((|(turnstileFreq σ i : ℝ)|) ^ p = 1) := by
  intro i hi
  have _ := hstrict List.nil (List.nil_prefix) i
  simp only [turnstileSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp [hi]

/-- Single-pass streaming correctness for `ℓ_p`-sampling`_k` (`p ≥ 0`) on strict `{0, 1}^n`
turnstile streams: outputs a valid support subset `T ⊆ supp(z)` of size `min(k, |supp(z)|)` with
probability at least `1 - δ` (distributionally `ℓ_p`-uniform on `{0, 1}^n` by
`turnstile01_lp_weight_uniform`). -/
def SolvesLpSamplerK (p : ℝ) (n k S : Nat)
    (A : RandOnePassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S) (δ : ℝ) : Prop :=
  0 ≤ p ∧
    ∀ σ : List (TurnstileUpdate n), IsStrictTurnstile01 σ → turnstileSupp σ ≠ ∅ →
      1 - δ ≤ RandOnePassStreamAlgo.successProbPred A σ (ValidSupportK k σ)

/-- **KNPW17 Claim 3 (`ℓ_p`-sampling`_k` Lower Bounds for All `p ≥ 0`):**
On strict `{0, 1}^n` turnstile streams, `ℓ_p`-sampling`_k` reduces to `support-finding_k`,
inheriting both `Theorem 3` and `Theorem 2` lower bounds (strictly excluding `[JST11]` `0 < p < 2`
upper bound and `[JST11]` `Lemma 8`). -/
theorem knpw17_claim3_lpSampler_lb {p δ : ℝ} {n k S : Nat} (hk : 1 ≤ k)
    (A : RandOnePassStreamAlgo (TurnstileUpdate n) (Finset (Fin n)) S)
    (hA : SolvesLpSamplerK p n k S A δ) :
    ((1024 * k ≤ n → 0 ≤ δ →
        50 * (Real.log (n : ℝ) / Real.log 2) ≤
          (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 →
        (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
          (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (S : ℝ)) ∧
     (0 < δ → 64 ≤ Real.log (1 / δ) / Real.log 2 →
        64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) →
        (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
          (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (S : ℝ))) :=
  knpw17_claim2_supportFindingK_lb hk A hA.2

/-! ## Section 4: Main Theorem 1 — Tight `Θ(min{n, t log₂²(n/t)})` Characterization -/

/-- When `16384 ≤ n`, `n / 1024 ≤ k`, and `0 ≤ δ ≤ 1 / 2`, any `HasOneWayRandRelCost (URKRel n k) c δ`
protocol incurs a linear lower bound `(n / 8192 : ℝ) ≤ (c : ℝ)` by monotonicity down to
`k₀ = n / 1024`. -/
theorem knpw17_urK_linear_regime_lb {n k c : Nat} {δ : ℝ}
    (hn : 16384 ≤ n) (hk : n / 1024 ≤ k) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hR : HasOneWayRandRelCost (URKRel n k) c δ) :
    (n : ℝ) / 8192 ≤ (c : ℝ) := by
  let k0 : Nat := n / 1024
  have hk0_pos : 1 ≤ k0 := by dsimp [k0]; omega
  have hnk0 : 1024 * k0 ≤ n := Nat.mul_div_le n 1024
  have hnk0_gt : n < 1024 * (k0 + 1) := by dsimp [k0]; omega
  have hk0_le_k : k0 ≤ k := hk
  have hR0 : HasOneWayRandRelCost (URKRel n k0) c δ := urK_monotone_k hk0_le_k hR
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_n_le : Real.log (n : ℝ) / Real.log 2 ≤ (k0 : ℝ) := by
    have hk0_ge16 : (16 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast (by dsimp [k0]; omega : 16 ≤ k0)
    have hn_le_2k0 : (n : ℝ) ≤ (2 : ℝ) ^ k0 := by
      have hnat : ∀ m : Nat, 16 ≤ m → 1024 * (m + 1) ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ q hq ih =>
            rw [Nat.pow_succ]
            omega
      have h1 : (n : ℝ) ≤ ((1024 * (k0 + 1) : Nat) : ℝ) := by exact_mod_cast hnk0_gt.le
      have h2 : ((1024 * (k0 + 1) : Nat) : ℝ) ≤ (2 : ℝ) ^ k0 := by
        exact_mod_cast hnat k0 (by dsimp [k0]; omega)
      exact le_trans h1 h2
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ k0) :=
      Real.log_le_log (by positivity) hn_le_2k0
    rw [Real.log_pow] at h1
    rw [div_le_iff₀ hlog2_pos]
    exact h1
  have hnk0_ratio : (1024 : ℝ) ≤ (n : ℝ) / (k0 : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk0_pos)]
    exact_mod_cast hnk0
  have hL_ge10 : 10 ≤ Real.log ((n : ℝ) / (k0 : ℝ)) / Real.log 2 := by
    have hpow : (10 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (10 : Nat)) := by
      rw [Real.log_pow]; norm_num
    have hlog_le : Real.log ((2 : ℝ) ^ (10 : Nat)) ≤ Real.log ((n : ℝ) / (k0 : ℝ)) :=
      Real.log_le_log (by positivity) (by norm_num; exact hnk0_ratio)
    have h10 : (10 : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) / (k0 : ℝ)) := hpow.symm ▸ hlog_le
    rw [le_div_iff₀ hlog2_pos]
    exact h10
  have hlarge : 50 * (Real.log (n : ℝ) / Real.log 2) ≤
      (1 - δ) * (k0 : ℝ) * (Real.log ((n : ℝ) / (k0 : ℝ)) / Real.log 2) ^ 2 := by
    have h1δ : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
    have hk0_nn : 0 ≤ (k0 : ℝ) := Nat.cast_nonneg k0
    have hsq : (100 : ℝ) ≤ (Real.log ((n : ℝ) / (k0 : ℝ)) / Real.log 2) ^ 2 := by
      nlinarith
    calc
      50 * (Real.log (n : ℝ) / Real.log 2) ≤ 50 * (k0 : ℝ) := by linarith
      _ = (1 / 2 : ℝ) * (k0 : ℝ) * 100 := by ring
      _ ≤ (1 - δ) * (k0 : ℝ) * (Real.log ((n : ℝ) / (k0 : ℝ)) / Real.log 2) ^ 2 := by
            have := mul_le_mul (mul_le_mul_of_nonneg_right h1δ hk0_nn) hsq (by positivity)
              (mul_nonneg (by linarith) hk0_nn)
            exact this
  have hlb := knpw17_theorem3_urK_lb hk0_pos hnk0 hδ0 hlarge hR0
  have hsq : (100 : ℝ) ≤ (Real.log ((n : ℝ) / (k0 : ℝ)) / Real.log 2) ^ 2 := by nlinarith
  have hk0_ge_half : (n : ℝ) / 2048 ≤ (k0 : ℝ) := by
    have hlt : (n : ℝ) < 1024 * ((k0 : ℝ) + 1) := by exact_mod_cast hnk0_gt
    have hk0_ge1 : (1 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0_pos
    linarith
  have hc_ge : (1 / 4 : ℝ) * (k0 : ℝ) ≤ (c : ℝ) := by
    have hk0_nn : 0 ≤ (k0 : ℝ) := Nat.cast_nonneg k0
    have hstep : (1 / 4 : ℝ) * (k0 : ℝ) ≤
        (1 / 200 : ℝ) * (1 - δ) * (k0 : ℝ) *
          (Real.log ((n : ℝ) / (k0 : ℝ)) / Real.log 2) ^ 2 := by
      have h1 : (1 / 4 : ℝ) * (k0 : ℝ) = (1 / 200 : ℝ) * (1 / 2 : ℝ) * (k0 : ℝ) * 100 := by ring
      rw [h1]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hk0_nn)
        hsq (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hk0_nn)
    exact hstep.trans hlb
  linarith

/-- **KNPW17 Main Theorem 1 (`Θ(min{n, t log₂²(n/t)})` for `URKRel` / `URRel`):**
Combines:
1. `Appendix A.1` upper bound (`O(min{n, t log₂²(n/t)})`);
2. `Theorem 3` lower bound (`(1/200)(1 - δ) k log₂²(n/k)`);
3. `Theorem 2` lower bound (`(1/2048) log₂(1/δ) log₂²(n / log₂(1/δ))`);
4. Linear `Ω(n)` lower bound when `n / 1024 ≤ k` (`16384 ≤ n`, `0 ≤ δ ≤ 1/2`). -/
theorem knpw17_main_theorem1_tight_ur_k {n k : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let t := max k (Nat.ceil (4 * (Real.log (1 / δ) + 2)))
    (∃ c, c ≤ min n (64 * t * (Nat.log 2 (n / t) + 1) ^ 2) ∧
      HasOneWayRandRelCost (URKRel n k) c δ ∧
      HasOneWayRandRelCost (URSubsetKRel n k) c δ ∧
      HasOneWayRandRelCost (URSubsetSizeKRel n k) c δ) ∧
    (∀ c, HasOneWayRandRelCost (URKRel n k) c δ →
      (1024 * k ≤ n →
        50 * (Real.log (n : ℝ) / Real.log 2) ≤
          (1 - δ) * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 →
        (1 / 200 : ℝ) * (1 - δ) * (k : ℝ) *
          (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) ^ 2 ≤ (c : ℝ)) ∧
      (64 ≤ Real.log (1 / δ) / Real.log 2 →
        64 * (Real.log (1 / δ) / Real.log 2) ≤ (n : ℝ) →
        (1 / 2048 : ℝ) * (Real.log (1 / δ) / Real.log 2) *
          (Real.log ((n : ℝ) / (Real.log (1 / δ) / Real.log 2)) / Real.log 2) ^ 2 ≤ (c : ℝ)) ∧
      (16384 ≤ n → n / 1024 ≤ k → δ ≤ 1 / 2 → (n : ℝ) / 8192 ≤ (c : ℝ))) := by
  refine ⟨knpw17_appendixA1_urK_ub hk hn hδ0 hδ1, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · exact fun hnk hlarge => knpw17_theorem3_urK_lb hk hnk hδ0.le hlarge hc
  · intro ht hnt
    exact knpw17_theorem2_urRel_lb hδ0 ht hnt (urK1_reduces_to_urRel hn (urK_monotone_k hk hc))
  · exact fun hn16 hk_lin hδh => knpw17_urK_linear_regime_lb hn16 hk_lin hδ0.le hδh hc

end PNP.KNPW17StreamingDuplicateSamplerTheorem
