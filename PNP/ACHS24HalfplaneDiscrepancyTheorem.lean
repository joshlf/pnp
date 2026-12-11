/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACHS24HalfplaneHardDistCore
import PNP.ACHS24ZpConvFourierCore
import PNP.HHL20SignRankThreeHardDistCore
import PNP.HHL20ZpExponentialSumCore
import PNP.HHL20SignRankVsDiscrepancyTheorem
import PNP.BFS86CommClassTaxonomyCore
import PNP.CommunicationComplexityClassesCore
import PNP.GPWCommunicationSeparations
import PNP.RS10ForsterSignRankCore
import PNP.SherstovApproxDegreeDualCore
import PNP.SherstovDiscrepancyAndCommLB
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ACHS24 Main Theorems: `O(n^{-1/6} log^{3/2} n)` Halfplane Discrepancy, Sign-Rank `3`, & `PP^{cc} ⊊ UPP^{cc}`

This module formalizes the main results of Section 1, Section 1.2, and Section 3 of
Manasseh Ahmed, Tsun-Ming Cheung, Hamed Hatami, and Kusha Sareen,
*"Communication Complexity and Discrepancy of Halfplanes"*, *40th International Symposium on
Computational Geometry (SoCG 2024)*, LIPIcs Vol. 293, Art. 5, pp. 5:1–5:17
(`https://doi.org/10.4230/LIPIcs.SoCG.2024.5`; ECCC `TR23-050`,
`https://eccc.weizmann.ac.il/report/2023/050/`), unconditionally in Lean 4 using only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 2 (`O(m^{-1/2} log^{3/2} m)` / `O(n^{-1/6} log^{3/2} n)` Discrepancy Upper Bound):**
   - `achs24_theorem2_hardDist_rectDisc`: for every `m ≥ 16384` and rectangle `A × B`,
     `rectDisc (phMuDist m hm) (phBool m) A B ≤ 28577 * achsT m * √(harmonicSum m) / √m`
     (tightening to `26896` when `4 ∣ m`), giving `achs24_theorem2_log_form` in both
     `m^{-1/2} (1 + log m)^{3/2}` and `n^{-1/6} (1 + log n)^{3/2}` (`n = m³`) forms.
   - `achs24_theorem2_dyadic_discrepancy`: on `phFamily.fn k` (`m = 2^(k + 14)`, `b = 3k + 42`
     input bits), `signRank ≤ 3` and `Disc_μ ≤ 89654 · b^{3/2} · 2^{-b / 6}`, upgrading
     Hatami–Hosseini–Lovett's `2^{-b / 8}` bound to the sharp `n^{-1/6} log^{3/2} n` exponent.
2. **Exact Sign-Rank `3` Floor (`signRank (sgnMatrix (phBool m)) = 3`):**
   - `phBool_signRank_eq_three` (`m ≥ 2 ^ 200`) and `phFamily_signRank_eq_three` (`k ≥ 186`):
     contrasts `achs24_theorem2_hardDist_rectDisc` with `signRank_two_rectDisc_lb` (`n^{-O(log log n)}`).
3. **`R_{1/3}(PH) = Θ(log n)`, `PP^{cc} ⊊ UPP^{cc}`, & Exponential `rk_α` Lower Bound:**
   - `achs24_pp_cost_omega_n` (`k ≤ 8 * c` for `k ≥ 83`), `achs24_bpp_cost_omega_n`
     (`k ≤ 4 * c` for `k ≥ 90`), and `achs24_bpp_tight_theta_log_n` (`R_{1/3}(phBool m) = Θ(log n)`
     matching the deterministic `3 · ⌈log₂ m⌉ + 1` upper bound).
   - `phFamily_not_in_ppcc`, `phFamily_not_in_bppcc`, and `achs24_ppcc_strict_subset_uppcc`.
   - `achs24_alphaApproxRank_exponential_lb`: exponential `rk_α` lower bound
     `Ω(m^{1/2} / (α log^{3/2} m))` = `Ω(2^{b / 6} / (α b^{3/2}))` via `alphaApproxRank_rectDisc_lb`.
-/

set_option autoImplicit false

namespace PNP.ACHS24HalfplaneDiscrepancyTheorem

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (HasCCCost)
open PNP.CommunicationComplexityClassesCore
open PNP.BFS86CommClassTaxonomyCore
open PNP.GPWCommunicationSeparations
open PNP.RS10ForsterSignRankCore
open PNP.SherstovDiscrepancyAndCommLB
open PNP.HHL20SignRankThreeHardDistCore
open PNP.HHL20ZpExponentialSumCore
open PNP.HHL20SignRankVsDiscrepancyTheorem
open PNP.ACHS24HalfplaneHardDistCore
open PNP.ACHS24ZpConvFourierCore

/-! ## Section 1: ACHS24 Theorem 2 — `O(m^{-1/2} log^{3/2} m)` & `O(n^{-1/6} log^{3/2} n)` Discrepancy -/

/-- **ACHS24 Theorem 2 (Explicit Harmonic-Sum Hard-Distribution Bound):**
For every `m ≥ 16384` and combinatorial rectangle `A × B ⊆ PHDom m × PHDom m`,
`rectDisc (phMuDist m hm) (phBool m) A B ≤ 28577 * (achsT m : ℝ) * √(harmonicSum m) / √m`. -/
theorem achs24_theorem2_hardDist_rectDisc {m : ℕ} (hm : 16384 ≤ m)
    (A B : Finset (PHDom m)) :
    rectDisc (phMuDist m hm) (phBool m) A B ≤
      28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ) := by
  obtain ⟨A', B', hmu⟩ := phMuDist_rectDisc_le_17_nu m hm A B
  have hnu := achs24_nu_rectDisc_bound hm A' B'
  calc rectDisc (phMuDist m hm) (phBool m) A B
      ≤ 17 * rectDisc (phNuDist m hm) (phBoolExt m) A' B' := hmu
    _ ≤ 17 * (1681 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hnu (by norm_num)
    _ = 28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ) := by ring

/-- **ACHS24 Theorem 2 (`4 ∣ m` Sharpened Constant `26896`):**
When `4 ∣ m`, `phProbS m = 1 / 16`, sharpening `17 * 1681 = 28577` to `16 * 1681 = 26896`. -/
theorem achs24_theorem2_hardDist_rectDisc_div4 {m : ℕ} (hm : 16384 ≤ m) (hdvd : 4 ∣ m)
    (A B : Finset (PHDom m)) :
    rectDisc (phMuDist m hm) (phBool m) A B ≤
      26896 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ) := by
  obtain ⟨A', B', hmu⟩ := phMuDist_rectDisc_le_16_nu m hm hdvd A B
  have hnu := achs24_nu_rectDisc_bound hm A' B'
  calc rectDisc (phMuDist m hm) (phBool m) A B
      ≤ 16 * rectDisc (phNuDist m hm) (phBoolExt m) A' B' := hmu
    _ ≤ 16 * (1681 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hnu (by norm_num)
    _ = 26896 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ) := by ring

-- Elementary bound `1 / 2 < Real.log 2` from `exp(1) < 4`.
private theorem real_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hmul : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hmul]
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_lt
  rwa [Real.log_exp] at hlog

-- Elementary bound `(Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ)` for `m ≥ 2`.
private theorem nat_log2_le_two_real_log {m : ℕ} (hm : 2 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hlog_le : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    calc (Nat.log 2 m : ℝ) * Real.log 2
        = Real.log ((2 : ℝ) ^ (Nat.log 2 m)) := (Real.log_pow 2 (Nat.log 2 m)).symm
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hpow
  have hlog2 := real_half_lt_log_two
  have hnn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
  have hmul : (Nat.log 2 m : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le hnn
  linarith

/-- **ACHS24 Theorem 2 (`log^{3/2} m` and `n^{-1/6} log^{3/2} n` Analytic Forms):**
For every `m ≥ 16384` (matrix side `n = m ^ 3`) and every rectangle `A × B`:
1. `Disc_μ^{A×B}(phBool m) ≤ 571540 * (1 + log m)^{3/2} / √m`, and
2. `Disc_μ^{A×B}(phBool m) ≤ 571540 * (1 + log n)^{3/2} * n^{-1/6}`. -/
theorem achs24_theorem2_log_form {m : ℕ} (hm : 16384 ≤ m)
    (A B : Finset (PHDom m)) :
    rectDisc (phMuDist m hm) (phBool m) A B ≤
        571540 * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (m : ℝ) ∧
      rectDisc (phMuDist m hm) (phBool m) A B ≤
        571540 * (1 + Real.log ((m ^ 3 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          ((m ^ 3 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2 : 2 ≤ m := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have h1log_pos : 0 < 1 + Real.log (m : ℝ) := by linarith
  have ht_le : (achsT m : ℝ) ≤ 20 * (1 + Real.log (m : ℝ)) := by
    have ht_eq : (achsT m : ℝ) = 10 * (Nat.log 2 m : ℝ) := by
      dsimp only [achsT]; push_cast; ring
    have hl := nat_log2_le_two_real_log hm2
    linarith
  have hH_le : Real.sqrt (harmonicSum m) ≤ (1 + Real.log (m : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow
      ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_harmonicSum (by omega)))
      (harmonicSum_le_one_add_log (by omega)) (by norm_num)
  have hrpow_mul : (1 + Real.log (m : ℝ)) * (1 + Real.log (m : ℝ)) ^ (1 / 2 : ℝ) =
      (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) := by
    calc (1 + Real.log (m : ℝ)) * (1 + Real.log (m : ℝ)) ^ (1 / 2 : ℝ)
        = (1 + Real.log (m : ℝ)) ^ (1 : ℝ) * (1 + Real.log (m : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = (1 + Real.log (m : ℝ)) ^ ((1 : ℝ) + (1 / 2 : ℝ)) :=
          (Real.rpow_add h1log_pos 1 (1 / 2)).symm
      _ = (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) := by norm_num
  have hnum : 28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) ≤
      571540 * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) := by
    calc 28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m)
        ≤ 28577 * (20 * (1 + Real.log (m : ℝ))) * (1 + Real.log (m : ℝ)) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul ?_ hH_le (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ = 571540 * ((1 + Real.log (m : ℝ)) * (1 + Real.log (m : ℝ)) ^ (1 / 2 : ℝ)) := by ring
      _ = 571540 * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) := by rw [hrpow_mul]
  have hpart1 : rectDisc (phMuDist m hm) (phBool m) A B ≤
      571540 * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (m : ℝ) :=
    (achs24_theorem2_hardDist_rectDisc hm A B).trans
      (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))
  refine ⟨hpart1, ?_⟩
  have hm_le_m3 : (m : ℝ) ≤ ((m ^ 3 : ℕ) : ℝ) := by
    have : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
    exact_mod_cast this
  have hlog_le : (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) ≤
      (1 + Real.log ((m ^ 3 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
    refine Real.rpow_le_rpow h1log_pos.le ?_ (by norm_num)
    linarith [Real.log_le_log hm_pos hm_le_m3]
  have hrpow_m3 : ((m ^ 3 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)) = 1 / Real.sqrt (m : ℝ) := by
    have hm3_eq : ((m ^ 3 : ℕ) : ℝ) = (m : ℝ) ^ (3 : ℝ) := by
      push_cast; rw [← Real.rpow_natCast]; norm_num
    rw [hm3_eq, ← Real.rpow_mul hm_pos.le]
    have hexp : (3 : ℝ) * (-(1 / 6 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hm_pos.le, Real.sqrt_eq_rpow, ← one_div]
  calc rectDisc (phMuDist m hm) (phBool m) A B
      ≤ 571540 * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (m : ℝ) := hpart1
    _ = 571540 * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) * (1 / Real.sqrt (m : ℝ)) := by ring
    _ ≤ 571540 * (1 + Real.log ((m ^ 3 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          (1 / Real.sqrt (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 571540 * (1 + Real.log ((m ^ 3 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          ((m ^ 3 : ℕ) : ℝ) ^ (-(1 / 6 : ℝ)) := by rw [hrpow_m3]

-- Opaque-`m` helper avoiding `whnf` unfolding of `let m := 2 ^ (k + 14)`.
private theorem achs24_dyadic_discrepancy_aux {k m : ℕ} (hm_eq : m = 2 ^ (k + 14))
    (hm : 16384 ≤ m) :
    (∀ (A B : Finset (PHDom m)),
      rectDisc (phMuDist m hm) (phBool m) A B ≤
        268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) ∧
    (∀ (A B : Finset (PHDom m)),
      rectDisc (phMuDist m hm) (phBool m) A B ≤
        89654 * ((phFamily.inputBits k : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
          (2 : ℝ) ^ (-((phFamily.inputBits k : ℕ) : ℝ) / 6)) := by
  have hm_pos_nat : 0 < m := by omega
  have hdvd : 4 ∣ m := by
    refine ⟨2 ^ (k + 12), ?_⟩
    rw [hm_eq, show k + 14 = 2 + (k + 12) by omega, Nat.pow_add]
  have hT_eq : achsT m = 10 * (k + 14) := by
    dsimp only [achsT]
    rw [hm_eq, Nat.log_pow (by decide : 1 < 2)]
  have hH_le : harmonicSum m ≤ ((k + 15 : ℕ) : ℝ) := by
    have hlogm : Real.log (m : ℝ) ≤ ((k + 14 : ℕ) : ℝ) := by
      have hm_real : (m : ℝ) = (2 : ℝ) ^ (k + 14) := by rw [hm_eq]; push_cast; rfl
      rw [hm_real, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      exact mul_le_of_le_one_right (by positivity) hlog2
    have h1 := harmonicSum_le_one_add_log hm_pos_nat
    push_cast at hlogm ⊢
    linarith
  have hpart1 : ∀ (A B : Finset (PHDom m)),
      rectDisc (phMuDist m hm) (phBool m) A B ≤
        268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) / Real.sqrt (m : ℝ) := by
    intro A B
    have h2 := achs24_theorem2_hardDist_rectDisc_div4 hm hdvd A B
    have hT_le : (achsT m : ℝ) ≤ 10 * ((k + 15 : ℕ) : ℝ) := by
      rw [hT_eq]; push_cast; linarith
    have hsqrt_le : Real.sqrt (harmonicSum m) ≤ Real.sqrt ((k + 15 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt hH_le
    have hnum : 26896 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) ≤
        268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) := by
      calc 26896 * (achsT m : ℝ) * Real.sqrt (harmonicSum m)
          ≤ 26896 * (10 * ((k + 15 : ℕ) : ℝ)) * Real.sqrt ((k + 15 : ℕ) : ℝ) := by
            refine mul_le_mul ?_ hsqrt_le (Real.sqrt_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hT_le (by positivity)
        _ = 268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) := by ring
    exact h2.trans (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))
  refine ⟨hpart1, fun A B => ?_⟩
  have h1 := hpart1 A B
  set b : ℕ := phFamily.inputBits k
  have hk15_pos : (0 : ℝ) < ((k + 15 : ℕ) : ℝ) := by positivity
  have hk15_rpow : ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) =
      ((k + 15 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc ((k + 15 : ℕ) : ℝ) * ((k + 15 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        = ((k + 15 : ℕ) : ℝ) ^ (1 : ℝ) * ((k + 15 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = ((k + 15 : ℕ) : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)) :=
          (Real.rpow_add hk15_pos 1 (1 / 2)).symm
      _ = ((k + 15 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  have hb_eq : (b : ℝ) = 3 * ((k + 14 : ℕ) : ℝ) := by
    dsimp only [b, phFamily]; push_cast; ring
  have hk15_le_b : ((k + 15 : ℕ) : ℝ) ≤ (5 / 14 : ℝ) * (b : ℝ) := by
    rw [hb_eq]; push_cast; linarith
  have h514_le : (5 / 14 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 / 3 := by
    have hsq : ((5 / 14 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      have hmul : ((5 / 14 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (5 / 14 : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast ((5 / 14 : ℝ) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hmul, show (5 / 14 : ℝ) ^ (3 : ℝ) = (5 / 14 : ℝ) ^ (3 : ℕ) by
        exact Real.rpow_natCast _ 3]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 14) (3 / 2 : ℝ)]
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hb_rpow_nn : (0 : ℝ) ≤ (b : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hb_nn (3 / 2 : ℝ)
  have h2_rpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℝ) / 6) := Real.rpow_nonneg (by norm_num) _
  have hrpow_k15 : ((k + 15 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ (1 / 3 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) := by
    calc ((k + 15 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
        ≤ ((5 / 14 : ℝ) * (b : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hk15_pos.le hk15_le_b (by norm_num)
      _ = (5 / 14 : ℝ) ^ (3 / 2 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hb_nn
      _ ≤ (1 / 3 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h514_le hb_rpow_nn
  have hinv_sqrt : 1 / Real.sqrt (m : ℝ) = (2 : ℝ) ^ (-(b : ℝ) / 6) := by
    have hm_rpow : (m : ℝ) = (2 : ℝ) ^ ((k + 14 : ℕ) : ℝ) := by
      rw [hm_eq, Real.rpow_natCast]; push_cast; rfl
    rw [hm_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), one_div,
      ← Real.rpow_neg (by norm_num)]
    congr 1
    rw [hb_eq]; ring
  calc rectDisc (phMuDist m hm) (phBool m) A B
      ≤ 268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) / Real.sqrt (m : ℝ) := h1
    _ = 268960 * ((k + 15 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (1 / Real.sqrt (m : ℝ)) := by
        rw [mul_assoc 268960, hk15_rpow, div_eq_mul_inv, one_div]
    _ ≤ 268960 * ((1 / 3 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(b : ℝ) / 6) := by
        rw [hinv_sqrt]
        refine mul_le_mul_of_nonneg_right ?_ h2_rpow_nn
        exact mul_le_mul_of_nonneg_left hrpow_k15 (by norm_num)
    _ ≤ 89654 * (b : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 6) := by
        have hbn : 0 ≤ (b : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 6) :=
          mul_nonneg hb_rpow_nn h2_rpow_nn
        calc 268960 * ((1 / 3 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(b : ℝ) / 6)
            = (268960 / 3 : ℝ) * ((b : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 6)) := by ring
          _ ≤ 89654 * ((b : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 6)) :=
              mul_le_mul_of_nonneg_right (by norm_num) hbn
          _ = 89654 * (b : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 6) := by ring

/-- **ACHS24 Theorem 2 (Dyadic Halfplane Family Discrepancy vs. Sign-Rank `3`):**
At every dyadic index `k : ℕ` (`m = 2 ^ (k + 14) ≥ 16384`, `b = phFamily.inputBits k = 3k + 42`),
`phFamily.fn k` simultaneously satisfies:
1. `signRank (sgnMatrix (phFamily.fn k)) ≤ 3`,
2. `Disc_μ^{A×B}(phFamily.fn k) ≤ 268960 * (k + 15) * √(k + 15) / √m`, and
3. `Disc_μ^{A×B}(phFamily.fn k) ≤ 89654 * b^{3/2} * 2^{-b / 6}` for every rectangle `A × B`,
sharpening `HHL20`'s `2^{-b / 8}` bound to the optimal halfplane exponent `2^{-b / 6}`. -/
theorem achs24_theorem2_dyadic_discrepancy (k : ℕ) :
    let m := 2 ^ (k + 14)
    let hm : 16384 ≤ m := by
      have h14 : 2 ^ 14 ≤ 2 ^ (k + 14) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h14
    let b := phFamily.inputBits k
    signRank (sgnMatrix (phFamily.fn k)) ≤ 3 ∧
      (∀ (A : Finset (phFamily.X k)) (B : Finset (phFamily.Y k)),
        rectDisc (phMuDist m hm) (phFamily.fn k) A B ≤
          268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) ∧
      (∀ (A : Finset (phFamily.X k)) (B : Finset (phFamily.Y k)),
        rectDisc (phMuDist m hm) (phFamily.fn k) A B ≤
          89654 * (b : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 6)) := by
  intro m hm b
  exact ⟨phBool_signRank_le_three m, achs24_dyadic_discrepancy_aux rfl hm⟩


/-! ## Section 2: Exact Sign-Rank `3` Floor (`signRank (sgnMatrix (phBool m)) = 3`) -/

-- Elementary ceiling-log bound `Nat.clog 2 (3 * d) ≤ d` for `d ≥ 5`.
private theorem clog2_three_mul_le {d : ℕ} (hd : 5 ≤ d) : Nat.clog 2 (3 * d) ≤ d := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      have h3 : 3 ≤ 2 ^ j := by
        have h1 : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
        omega
      rw [Nat.pow_succ']
      omega

-- Elementary quadratic-vs-exponential bound `4 * d * (d + 1) + 16 < 2 ^ (d - 4)` for `d ≥ 14`.
private theorem quad_lt_two_pow_sub_four {d : ℕ} (hd : 14 ≤ d) :
    4 * d * (d + 1) + 16 < 2 ^ (d - 4) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      have hsub : j + 1 - 4 = (j - 4) + 1 := by omega
      rw [hsub, Nat.pow_succ']
      nlinarith

-- Elementary polynomial-vs-exponential bound `857310 ^ 2 * (k + 2) ^ 3 < 2 ^ (7 * k / 20)`
-- for every `k ≥ 200`.
private theorem poly_achs_lt_two_pow {k : ℕ} (hk : 200 ≤ k) :
    857310 ^ 2 * (k + 2) ^ 3 < 2 ^ (7 * k / 20) := by
  have haux : ∀ q : ℕ, 10 ≤ q → 857310 ^ 2 * (20 * q + 21) ^ 3 < 2 ^ (7 * q) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have hstep : 20 * (m + 1) + 21 ≤ 2 * (20 * m + 21) := by omega
        have hpow3 : (20 * (m + 1) + 21) ^ 3 ≤ 8 * (20 * m + 21) ^ 3 := by
          calc (20 * (m + 1) + 21) ^ 3
              ≤ (2 * (20 * m + 21)) ^ 3 := Nat.pow_le_pow_left hstep 3
            _ = 8 * (20 * m + 21) ^ 3 := by ring
        have h7 : 2 ^ (7 * (m + 1)) = 128 * 2 ^ (7 * m) := by
          rw [show 7 * (m + 1) = 7 * m + 7 by omega, Nat.pow_add]
          norm_num
          ring
        have hmul : 857310 ^ 2 * (20 * (m + 1) + 21) ^ 3 ≤ 8 * (857310 ^ 2 * (20 * m + 21) ^ 3) := by
          calc 857310 ^ 2 * (20 * (m + 1) + 21) ^ 3
              ≤ 857310 ^ 2 * (8 * (20 * m + 21) ^ 3) := Nat.mul_le_mul_left _ hpow3
            _ = 8 * (857310 ^ 2 * (20 * m + 21) ^ 3) := by ring
        omega
  have hq : 10 ≤ k / 20 := by omega
  have hlin : k + 2 ≤ 20 * (k / 20) + 21 := by omega
  have h7q : 7 * (k / 20) ≤ 7 * k / 20 := by omega
  calc 857310 ^ 2 * (k + 2) ^ 3
      ≤ 857310 ^ 2 * (20 * (k / 20) + 21) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin 3)
    _ < 2 ^ (7 * (k / 20)) := haux (k / 20) hq
    _ ≤ 2 ^ (7 * k / 20) := Nat.pow_le_pow_right (by decide) h7q

-- Harmonic sum bound `harmonicSum m ≤ (Nat.log 2 m + 2 : ℝ)` for `m ≥ 1`.
private theorem harmonicSum_le_natLog2_add_two {m : ℕ} (hm : 1 ≤ m) :
    harmonicSum m ≤ ((Nat.log 2 m + 2 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) := by
    exact_mod_cast Nat.le_of_lt hlt
  have hlog_le : Real.log (m : ℝ) ≤ ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (m : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 m + 1)) := Real.log_le_log hm_pos hm_le
      _ = ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (Nat.log 2 m + 1)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hH := harmonicSum_le_one_add_log hm
  have hnn : (0 : ℝ) ≤ ((Nat.log 2 m + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 m + 1 : ℕ) : ℝ) := by
    nlinarith
  push_cast at hlog_le hmul ⊢
  linarith

/-- **Exact Sign-Rank `3` Floor (`phBool_signRank_eq_three`):**
For every `m ≥ max 16384 (2 ^ 200)` (`= 2 ^ 200`), `phBool m` cannot have sign-rank `≤ 2`
(as `signRank_two_rectDisc_lb` gives discrepancy `≥ n^{-O(log log n)}`, contradicting
`achs24_theorem2_hardDist_rectDisc`). Combined with `phBool_signRank_le_three`,
`signRank (sgnMatrix (phBool m)) = 3`. -/
theorem phBool_signRank_eq_three {m : ℕ} (hm_big : max 16384 (2 ^ 200) ≤ m) :
    signRank (sgnMatrix (phBool m)) = 3 := by
  have hm16 : 16384 ≤ m := le_trans (le_max_left _ _) hm_big
  have hm200 : 2 ^ 200 ≤ m := le_trans (le_max_right _ _) hm_big
  have hle3 : signRank (sgnMatrix (phBool m)) ≤ 3 := phBool_signRank_le_three m
  have hnot2 : ¬ HasSignRankLe (sgnMatrix (phBool m)) 2 := by
    intro hsr2
    set k : ℕ := Nat.log 2 m
    have hk_ge : 200 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hm200
    have hk_pow_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    have hk_lt_pow : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    let b : ℕ := 3 * k + 3
    have hcard : Fintype.card (PHDom m) ≤ 2 ^ b := by
      simp only [PHDom, Fintype.card_prod, Fintype.card_fin]
      have hm_le : m ≤ 2 ^ (k + 1) := Nat.le_of_lt hk_lt_pow
      calc m * m ^ 2 = m ^ 3 := by ring
        _ ≤ (2 ^ (k + 1)) ^ 3 := Nat.pow_le_pow_left hm_le 3
        _ = 2 ^ b := by rw [← Nat.pow_mul]; congr 1; dsimp only [b]; omega
    let d : ℕ := Nat.clog 2 (b + 2)
    let t : ℕ := Nat.clog 2 (3 * d)
    have hpow_d_lt : 2 ^ (d - 1) < b + 2 := by
      have hne : b + 2 > 1 := by dsimp only [b]; omega
      simpa [d] using Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hne
    have hexp_le : 2 * d * (t + 1) + 8 ≤ 13 * k / 20 := by
      by_cases hd14 : 14 ≤ d
      · have ht_le_d : t ≤ d := clog2_three_mul_le (by omega)
        have h2dm4_lt_k : 2 ^ (d - 4) < k := by
          have hmul8 : 8 * 2 ^ (d - 4) = 2 ^ (d - 1) := by
            have h8 : 8 = 2 ^ 3 := by decide
            rw [h8, ← Nat.pow_add]; congr 1; omega
          have hb2_le : b + 2 ≤ 8 * k := by dsimp only [b]; omega
          omega
        have hquad : 4 * d * (d + 1) + 16 < 2 ^ (d - 4) := quad_lt_two_pow_sub_four hd14
        have h1 : 2 * (2 * d * (t + 1) + 8) ≤ 4 * d * (d + 1) + 16 := by nlinarith
        omega
      · by_cases hd10 : d ≤ 10
        · have ht5 : t ≤ 5 := by
            rw [show t = Nat.clog 2 (3 * d) from rfl, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
            have h32 : 2 ^ 5 = 32 := by decide
            omega
          have h1 : 2 * d * (t + 1) + 8 ≤ 128 := by nlinarith
          omega
        · have hd11 : 11 ≤ d := by omega
          have hd13 : d ≤ 13 := by omega
          have ht6 : t ≤ 6 := by
            rw [show t = Nat.clog 2 (3 * d) from rfl, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
            have h64 : 2 ^ 6 = 64 := by decide
            omega
          have h1024 : 2 ^ 10 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hk340 : 340 ≤ k := by
            have h10 : 2 ^ 10 = 1024 := by decide
            dsimp only [b] at hpow_d_lt
            omega
          have h1 : 2 * d * (t + 1) + 8 ≤ 190 := by nlinarith
          omega
    have hpoly : 857310 ^ 2 * (k + 2) ^ 3 < 2 ^ (7 * k / 20) := poly_achs_lt_two_pow hk_ge
    have hnat_strict :
        857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * d * (t + 1) + 8) < m := by
      have h2e : 2 ^ (2 * d * (t + 1) + 8) ≤ 2 ^ (13 * k / 20) :=
        Nat.pow_le_pow_right (by decide) hexp_le
      calc 857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * d * (t + 1) + 8)
          < 2 ^ (7 * k / 20) * 2 ^ (2 * d * (t + 1) + 8) :=
            Nat.mul_lt_mul_of_pos_right hpoly (Nat.pos_of_ne_zero (by positivity))
        _ ≤ 2 ^ (7 * k / 20) * 2 ^ (13 * k / 20) := Nat.mul_le_mul_left _ h2e
        _ = 2 ^ (7 * k / 20 + 13 * k / 20) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ m := hk_pow_le
    obtain ⟨A, B, hlb⟩ :=
      signRank_two_rectDisc_lb hcard hcard (phBool m) hsr2 (phMuDist m hm16)
    have hub := achs24_theorem2_hardDist_rectDisc hm16 A B
    have hT_le : (achsT m : ℝ) ≤ 10 * ((k + 2 : ℕ) : ℝ) := by
      dsimp only [achsT, k]; push_cast; linarith
    have hH_le : harmonicSum m ≤ ((k + 2 : ℕ) : ℝ) := by
      simpa [k] using harmonicSum_le_natLog2_add_two (show 1 ≤ m by omega)
    have hsqrt_le : Real.sqrt (harmonicSum m) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt hH_le
    have hnum_le : 28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) ≤
        285770 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
      calc 28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m)
          ≤ 28577 * (10 * ((k + 2 : ℕ) : ℝ)) * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
            refine mul_le_mul ?_ hsqrt_le (Real.sqrt_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hT_le (by positivity)
        _ = 285770 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) := by ring
    have hchain : 1 / (3 * (2 : ℝ) ^ (d * (t + 1) + 4)) ≤
        285770 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ) := by
      calc 1 / (3 * (2 : ℝ) ^ (d * (t + 1) + 4))
          ≤ rectDisc (phMuDist m hm16) (phBool m) A B := hlb
        _ ≤ 28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) / Real.sqrt (m : ℝ) := hub
        _ ≤ 285770 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ) :=
            div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hcross : Real.sqrt (m : ℝ) ≤
        857310 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
          (2 : ℝ) ^ (d * (t + 1) + 4) := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hm_pos)] at hchain
      linarith
    have hsq_real : (m : ℝ) ≤
        ((857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * d * (t + 1) + 8) : ℕ) : ℝ) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (m : ℝ)) hcross 2
      rw [Real.sq_sqrt hm_pos.le] at hsq
      have hrhs : (857310 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) *
            (2 : ℝ) ^ (d * (t + 1) + 4)) ^ 2 =
          ((857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * d * (t + 1) + 8) : ℕ) : ℝ) := by
        have hk2_nn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk2_nn, ← pow_mul]
        have hexp : (d * (t + 1) + 4) * 2 = 2 * d * (t + 1) + 8 := by ring
        rw [hexp]
        push_cast; ring
      linarith
    have hnat_ge : m ≤ 857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * d * (t + 1) + 8) := by
      exact_mod_cast hsq_real
    omega
  have hgt2 : 2 < signRank (sgnMatrix (phBool m)) := by
    by_contra hle2
    exact hnot2 ((signRank_le_iff (isSignMatrix_sgnMatrix (phBool m)) 2).mp (by omega))
  omega

/-- **Exact Sign-Rank `3` on `phFamily` (`phFamily_signRank_eq_three`):**
For every `k ≥ 186` (`m = 2 ^ (k + 14) ≥ 2 ^ 200`), `signRank (sgnMatrix (phFamily.fn k)) = 3`. -/
theorem phFamily_signRank_eq_three {k : ℕ} (hk : 186 ≤ k) :
    signRank (sgnMatrix (phFamily.fn k)) = 3 := by
  have hm : max 16384 (2 ^ 200) ≤ 2 ^ (k + 14) := by
    have h14 : 2 ^ 14 ≤ 2 ^ 200 := Nat.pow_le_pow_right (by decide) (by decide)
    have hpow : 2 ^ 200 ≤ 2 ^ (k + 14) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmax : max (2 ^ 14) (2 ^ 200) = 2 ^ 200 := Nat.max_eq_right h14
    rw [show (16384 : ℕ) = 2 ^ 14 by decide, hmax]
    exact hpow
  exact phBool_signRank_eq_three hm


/-! ## Section 3: `R_{1/3}(PH) = Θ(log n)`, `PP` & `BPP` Lower Bounds, and `PP^{cc} ⊊ UPP^{cc}` -/

/-- Exponential `PP` communication lower bound on `phFamily.fn k` for every `k : ℕ`. -/
theorem achs24_pp_cost_exp_lb (k c : ℕ) (hPP : HasPPCost (phFamily.fn k) c) :
    2 ^ (k + 14) ≤ 268960 ^ 2 * (k + 15) ^ 3 * 2 ^ (4 * c) := by
  set m : ℕ := 2 ^ (k + 14)
  have hm : 16384 ≤ m := by
    have h14 : 2 ^ 14 ≤ 2 ^ (k + 14) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [m] using h14
  have hdisc := (achs24_theorem2_dyadic_discrepancy k).2.1
  have hlb := hasPPCost_rectDisc_lb (phMuDist m hm) (phFamily.fn k) hPP hdisc
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt_le : Real.sqrt (m : ℝ) ≤
      (2 : ℝ) ^ (2 * c) * (268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlb (Real.sqrt_nonneg (m : ℝ))
    have hrhs : (2 : ℝ) ^ (2 * c) *
          (268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
          Real.sqrt (m : ℝ) =
        (2 : ℝ) ^ (2 * c) * (268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ)) := by
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
    linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (m : ℝ)) hsqrt_le 2
  rw [Real.sq_sqrt hm_pos.le, mul_pow, ← pow_mul] at hsq
  have hk15_nn : (0 : ℝ) ≤ ((k + 15 : ℕ) : ℝ) := by positivity
  have hrhs_eq : (2 : ℝ) ^ (2 * c * 2) *
        (268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ)) ^ 2 =
      ((268960 ^ 2 * (k + 15) ^ 3 * 2 ^ (4 * c) : ℕ) : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hk15_nn, show 2 * c * 2 = 4 * c by ring]
    push_cast; ring
  have hreal : ((2 ^ (k + 14) : ℕ) : ℝ) ≤
      ((268960 ^ 2 * (k + 15) ^ 3 * 2 ^ (4 * c) : ℕ) : ℝ) := by
    dsimp only [m] at hsq
    linarith
  exact_mod_cast hreal

-- Elementary bound `268960 ^ 4 * (k + 15) ^ 6 < 2 ^ (k + 29)` for every `k ≥ 83`.
private theorem pp_sextic_lt_two_pow {k : ℕ} (hk : 83 ≤ k) :
    268960 ^ 4 * (k + 15) ^ 6 < 2 ^ (k + 29) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
      have hlin : 10 * (j + 1 + 15) ≤ 11 * (j + 15) := by omega
      have hpow6 : (10 * (j + 1 + 15)) ^ 6 ≤ (11 * (j + 15)) ^ 6 :=
        Nat.pow_le_pow_left hlin 6
      have hstep : (j + 1 + 15) ^ 6 ≤ 2 * (j + 15) ^ 6 := by
        rw [Nat.mul_pow, Nat.mul_pow] at hpow6
        have h10 : 10 ^ 6 = 1000000 := by decide
        have h11 : 11 ^ 6 = 1771561 := by decide
        rw [h10, h11] at hpow6
        omega
      have hmul : 268960 ^ 4 * (j + 1 + 15) ^ 6 ≤ 2 * (268960 ^ 4 * (j + 15) ^ 6) := by
        calc 268960 ^ 4 * (j + 1 + 15) ^ 6
            ≤ 268960 ^ 4 * (2 * (j + 15) ^ 6) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (268960 ^ 4 * (j + 15) ^ 6) := by ring
      have h2p : 2 ^ (j + 1 + 29) = 2 * 2 ^ (j + 29) := by
        rw [show j + 1 + 29 = (j + 29) + 1 by omega]; exact Nat.pow_succ'
      omega

/-- **Linear `Ω(n)` Lower Bound for `PP` Communication (`achs24_pp_cost_omega_n`):**
For every `k ≥ 83`, every weakly unbounded-error `PP` protocol for `phFamily.fn k` uses at
least `k / 8` bits (`k ≤ 8 * c` and `phFamily.inputBits k ≤ 32 * c`). -/
theorem achs24_pp_cost_omega_n {k c : ℕ} (hk : 83 ≤ k) (hPP : HasPPCost (phFamily.fn k) c) :
    k ≤ 8 * c ∧ phFamily.inputBits k ≤ 32 * c := by
  have h1 := achs24_pp_cost_exp_lb k c hPP
  have hsq : 2 ^ (2 * k + 28) ≤ 268960 ^ 4 * (k + 15) ^ 6 * 2 ^ (8 * c) := by
    have h := Nat.pow_le_pow_left h1 2
    rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul] at h
    have he1 : (k + 14) * 2 = 2 * k + 28 := by ring
    have he2 : 2 * 2 = 4 := by decide
    have he3 : 3 * 2 = 6 := by decide
    have he4 : 4 * c * 2 = 8 * c := by ring
    rw [he1, he2, he3, he4] at h
    exact h
  have h8c : k ≤ 8 * c := by
    by_contra hlt
    have hle : 8 * c ≤ k - 1 := by omega
    have hdom := pp_sextic_lt_two_pow hk
    have h2le : 2 ^ (8 * c) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hle
    have hstrict : 268960 ^ 4 * (k + 15) ^ 6 * 2 ^ (8 * c) < 2 ^ (2 * k + 28) := by
      calc 268960 ^ 4 * (k + 15) ^ 6 * 2 ^ (8 * c)
          < 2 ^ (k + 29) * 2 ^ (8 * c) :=
            Nat.mul_lt_mul_of_pos_right hdom (Nat.pos_of_ne_zero (by positivity))
        _ ≤ 2 ^ (k + 29) * 2 ^ (k - 1) := Nat.mul_le_mul_left _ h2le
        _ = 2 ^ (2 * k + 28) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  refine ⟨h8c, ?_⟩
  dsimp only [phFamily]
  omega

-- Elementary bound `(3 * 268960) ^ 4 * (k + 15) ^ 6 < 2 ^ (k + 29)` for every `k ≥ 90`.
private theorem bpp_sextic_lt_two_pow {k : ℕ} (hk : 90 ≤ k) :
    (3 * 268960) ^ 4 * (k + 15) ^ 6 < 2 ^ (k + 29) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
      have hlin : 10 * (j + 1 + 15) ≤ 11 * (j + 15) := by omega
      have hpow6 : (10 * (j + 1 + 15)) ^ 6 ≤ (11 * (j + 15)) ^ 6 :=
        Nat.pow_le_pow_left hlin 6
      have hstep : (j + 1 + 15) ^ 6 ≤ 2 * (j + 15) ^ 6 := by
        rw [Nat.mul_pow, Nat.mul_pow] at hpow6
        have h10 : 10 ^ 6 = 1000000 := by decide
        have h11 : 11 ^ 6 = 1771561 := by decide
        rw [h10, h11] at hpow6
        omega
      have hmul : (3 * 268960) ^ 4 * (j + 1 + 15) ^ 6 ≤
          2 * ((3 * 268960) ^ 4 * (j + 15) ^ 6) := by
        calc (3 * 268960) ^ 4 * (j + 1 + 15) ^ 6
            ≤ (3 * 268960) ^ 4 * (2 * (j + 15) ^ 6) := Nat.mul_le_mul_left _ hstep
          _ = 2 * ((3 * 268960) ^ 4 * (j + 15) ^ 6) := by ring
      have h2p : 2 ^ (j + 1 + 29) = 2 * 2 ^ (j + 29) := by
        rw [show j + 1 + 29 = (j + 29) + 1 by omega]; exact Nat.pow_succ'
      omega

/-- **Linear `Ω(n)` Lower Bound for Bounded-Error `BPP` Communication (`achs24_bpp_cost_omega_n`):**
For every `k ≥ 90`, every `1/3`-error public-coin `BPP` protocol for `phFamily.fn k` uses at
least `k / 4` bits (`k ≤ 4 * c` and `phFamily.inputBits k ≤ 14 * c`). -/
theorem achs24_bpp_cost_omega_n {k c : ℕ} (hk : 90 ≤ k) (hBPP : HasBPPCost (phFamily.fn k) c) :
    k ≤ 4 * c ∧ phFamily.inputBits k ≤ 14 * c := by
  set m : ℕ := 2 ^ (k + 14)
  have hm : 16384 ≤ m := by
    have h14 : 2 ^ 14 ≤ 2 ^ (k + 14) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [m] using h14
  have hdisc := (achs24_theorem2_dyadic_discrepancy k).2.1
  have hlb := hasBPPCost_rectDisc_lb (phMuDist m hm) (phFamily.fn k) hBPP hdisc
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt_le : Real.sqrt (m : ℝ) ≤
      (2 : ℝ) ^ c * (3 * 268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlb (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt (m : ℝ))
    have hlhs : (1 / 3 : ℝ) * (3 * Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) := by ring
    have hrhs : (2 : ℝ) ^ c *
          (268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
          (3 * Real.sqrt (m : ℝ)) =
        (2 : ℝ) ^ c * (3 * 268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ)) := by
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
    linarith
  have hsq1 : 2 ^ (k + 14) ≤ (3 * 268960) ^ 2 * (k + 15) ^ 3 * 2 ^ (2 * c) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (m : ℝ)) hsqrt_le 2
    rw [Real.sq_sqrt hm_pos.le, mul_pow, ← pow_mul] at hsq
    have hk15_nn : (0 : ℝ) ≤ ((k + 15 : ℕ) : ℝ) := by positivity
    have hrhs_eq : (2 : ℝ) ^ (c * 2) *
          (3 * 268960 * ((k + 15 : ℕ) : ℝ) * Real.sqrt ((k + 15 : ℕ) : ℝ)) ^ 2 =
        (((3 * 268960) ^ 2 * (k + 15) ^ 3 * 2 ^ (2 * c) : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk15_nn, show c * 2 = 2 * c by ring]
      push_cast; ring
    have hreal : ((2 ^ (k + 14) : ℕ) : ℝ) ≤
        (((3 * 268960) ^ 2 * (k + 15) ^ 3 * 2 ^ (2 * c) : ℕ) : ℝ) := by
      dsimp only [m] at hsq
      linarith
    exact_mod_cast hreal
  have hsq2 : 2 ^ (2 * k + 28) ≤ (3 * 268960) ^ 4 * (k + 15) ^ 6 * 2 ^ (4 * c) := by
    have h := Nat.pow_le_pow_left hsq1 2
    rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul] at h
    have he1 : (k + 14) * 2 = 2 * k + 28 := by ring
    have he2 : 2 * 2 = 4 := by decide
    have he3 : 3 * 2 = 6 := by decide
    have he4 : 2 * c * 2 = 4 * c := by ring
    rw [he1, he2, he3, he4] at h
    exact h
  have h4c : k ≤ 4 * c := by
    by_contra hlt
    have hle : 4 * c ≤ k - 1 := by omega
    have hdom := bpp_sextic_lt_two_pow hk
    have h2le : 2 ^ (4 * c) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hle
    have hstrict : (3 * 268960) ^ 4 * (k + 15) ^ 6 * 2 ^ (4 * c) < 2 ^ (2 * k + 28) := by
      calc (3 * 268960) ^ 4 * (k + 15) ^ 6 * 2 ^ (4 * c)
          < 2 ^ (k + 29) * 2 ^ (4 * c) :=
            Nat.mul_lt_mul_of_pos_right hdom (Nat.pos_of_ne_zero (by positivity))
        _ ≤ 2 ^ (k + 29) * 2 ^ (k - 1) := Nat.mul_le_mul_left _ h2le
        _ = 2 ^ (2 * k + 28) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  refine ⟨h4c, ?_⟩
  dsimp only [phFamily]
  omega

-- Elementary bound `857310 ^ 4 * (k + 2) ^ 6 < 2 ^ (k + 91)` for every `k ≥ 14`.
private theorem bpp_gen_sextic_lt_two_pow {k : ℕ} (hk : 14 ≤ k) :
    857310 ^ 4 * (k + 2) ^ 6 < 2 ^ (k + 91) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
      have hlin : 10 * (j + 1 + 2) ≤ 11 * (j + 2) := by omega
      have hpow6 : (10 * (j + 1 + 2)) ^ 6 ≤ (11 * (j + 2)) ^ 6 :=
        Nat.pow_le_pow_left hlin 6
      have hstep : (j + 1 + 2) ^ 6 ≤ 2 * (j + 2) ^ 6 := by
        rw [Nat.mul_pow, Nat.mul_pow] at hpow6
        have h10 : 10 ^ 6 = 1000000 := by decide
        have h11 : 11 ^ 6 = 1771561 := by decide
        rw [h10, h11] at hpow6
        omega
      have hmul : 857310 ^ 4 * (j + 1 + 2) ^ 6 ≤ 2 * (857310 ^ 4 * (j + 2) ^ 6) := by
        calc 857310 ^ 4 * (j + 1 + 2) ^ 6
            ≤ 857310 ^ 4 * (2 * (j + 2) ^ 6) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (857310 ^ 4 * (j + 2) ^ 6) := by ring
      have h2p : 2 ^ (j + 1 + 91) = 2 * 2 ^ (j + 91) := by
        rw [show j + 1 + 91 = (j + 91) + 1 by omega]; exact Nat.pow_succ'
      omega

/-- **General `BPP` Lower Bound `Ω(log m)` (`achs24_bpp_cost_omega_log_m`):**
For every `m ≥ 16384`, any `1/3`-error public-coin `BPP` protocol for `phBool m` satisfies
`Nat.log 2 m ≤ 4 * c + 90` (and `Nat.log 2 m ≤ 4 * c` whenever `m ≥ 2 ^ 121`). Together with
`phBool_hasBPPCost`, this establishes `R_{1/3}(phBool m) = Θ(log n)` (`n = m³`). -/
theorem achs24_bpp_cost_omega_log_m {m c : ℕ} (hm : 16384 ≤ m)
    (hBPP : HasBPPCost (phBool m) c) :
    Nat.log 2 m ≤ 4 * c + 90 := by
  set k : ℕ := Nat.log 2 m
  have hk14 : 14 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hm)
  have hk_pow_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlb := hasBPPCost_rectDisc_lb (phMuDist m hm) (phBool m) hBPP
    (fun A B => achs24_theorem2_hardDist_rectDisc hm A B)
  have hT_le : (achsT m : ℝ) ≤ 10 * ((k + 2 : ℕ) : ℝ) := by
    dsimp only [achsT, k]; push_cast; linarith
  have hH_le : harmonicSum m ≤ ((k + 2 : ℕ) : ℝ) := by
    simpa [k] using harmonicSum_le_natLog2_add_two (show 1 ≤ m by omega)
  have hnum_le : 28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m) ≤
      285770 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
    calc 28577 * (achsT m : ℝ) * Real.sqrt (harmonicSum m)
        ≤ 28577 * (10 * ((k + 2 : ℕ) : ℝ)) * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
          refine mul_le_mul ?_ (Real.sqrt_le_sqrt hH_le) (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hT_le (by positivity)
      _ = 285770 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) := by ring
  have hlb2 : (1 / 3 : ℝ) ≤
      (2 : ℝ) ^ c * (285770 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) /
        Real.sqrt (m : ℝ)) := by
    refine hlb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)
  have hsqrt_le : Real.sqrt (m : ℝ) ≤
      (2 : ℝ) ^ c * (857310 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hlb2 (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt (m : ℝ))
    have hlhs : (1 / 3 : ℝ) * (3 * Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) := by ring
    have hrhs : (2 : ℝ) ^ c *
          (285770 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) / Real.sqrt (m : ℝ)) *
          (3 * Real.sqrt (m : ℝ)) =
        (2 : ℝ) ^ c * (857310 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      ring
    linarith
  have hsq1 : m ≤ 857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * c) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (m : ℝ)) hsqrt_le 2
    rw [Real.sq_sqrt hm_pos.le, mul_pow, ← pow_mul] at hsq
    have hk2_nn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
    have hrhs_eq : (2 : ℝ) ^ (c * 2) *
          (857310 * ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ)) ^ 2 =
        ((857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * c) : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk2_nn, show c * 2 = 2 * c by ring]
      push_cast; ring
    have hreal : (m : ℝ) ≤ ((857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * c) : ℕ) : ℝ) := by linarith
    exact_mod_cast hreal
  have hsq2 : 2 ^ (2 * k) ≤ 857310 ^ 4 * (k + 2) ^ 6 * 2 ^ (4 * c) := by
    have h2k : 2 ^ k ≤ 857310 ^ 2 * (k + 2) ^ 3 * 2 ^ (2 * c) := hk_pow_le.trans hsq1
    have h := Nat.pow_le_pow_left h2k 2
    rw [← Nat.pow_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      ← Nat.pow_mul] at h
    have he1 : k * 2 = 2 * k := by ring
    have he2 : 2 * 2 = 4 := by decide
    have he3 : 3 * 2 = 6 := by decide
    have he4 : 2 * c * 2 = 4 * c := by ring
    rw [he1, he2, he3, he4] at h
    exact h
  by_contra hlt
  have hle : 4 * c ≤ k - 91 := by omega
  have hdom := bpp_gen_sextic_lt_two_pow hk14
  have h2le : 2 ^ (4 * c) ≤ 2 ^ (k - 91) := Nat.pow_le_pow_right (by decide) hle
  have hstrict : 857310 ^ 4 * (k + 2) ^ 6 * 2 ^ (4 * c) < 2 ^ (2 * k) := by
    calc 857310 ^ 4 * (k + 2) ^ 6 * 2 ^ (4 * c)
        < 2 ^ (k + 91) * 2 ^ (4 * c) :=
          Nat.mul_lt_mul_of_pos_right hdom (Nat.pos_of_ne_zero (by positivity))
      _ ≤ 2 ^ (k + 91) * 2 ^ (k - 91) := Nat.mul_le_mul_left _ h2le
      _ = 2 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
  omega

/-- **Tight `R_{1/3}(PH) = Θ(log n)` Characterization (`achs24_bpp_tight_theta_log_n`):**
Combines the deterministic `3 · ⌈log₂ m⌉ + 1` protocol (`phBool_hasCCCost`, `phBool_hasBPPCost`)
with the matching `Ω(log m) = Ω(log n)` `BPP` lower bound on every `m ≥ 16384` (and exact linear
bounds on `phFamily` for `k ≥ 90`). -/
theorem achs24_bpp_tight_theta_log_n :
    (∀ m, HasCCCost (phBool m) (3 * Nat.clog 2 m + 1) ∧
      HasBPPCost (phBool m) (3 * Nat.clog 2 m + 1)) ∧
    (∀ {m c : ℕ}, 16384 ≤ m → HasBPPCost (phBool m) c → Nat.log 2 m ≤ 4 * c + 90) ∧
    (∀ {k c : ℕ}, 90 ≤ k → HasBPPCost (phFamily.fn k) c →
      k ≤ 4 * c ∧ phFamily.inputBits k ≤ 14 * c) :=
  ⟨fun m => ⟨phBool_hasCCCost m, phBool_hasBPPCost m⟩,
   fun hm hBPP => achs24_bpp_cost_omega_log_m hm hBPP,
   fun hk hBPP => achs24_bpp_cost_omega_n hk hBPP⟩

/-- **`phFamily ∉ PP^{cc}` (`phFamily_not_in_ppcc`):** No polylogarithmic-cost `PP` protocol
computes the `ACHS24` sign-rank-`3` halfplane family. -/
theorem phFamily_not_in_ppcc : ¬ InPPcc phFamily := by
  rintro ⟨cost, hpl, hpp⟩
  refine not_polylogCost_linear_lb 1 6 83 ?_ hpl ?_
  · intro s hs
    dsimp only [phFamily]
    have hpow : 2 ^ (1 * s + 6) = 64 * 2 ^ s := by
      rw [Nat.one_mul, Nat.pow_add]; ring
    rw [hpow]
    have h2s : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    omega
  · intro s _
    by_cases hge : 83 ≤ 2 ^ s
    · have hlb := (achs24_pp_cost_omega_n hge (hpp (2 ^ s))).1
      omega
    · omega

/-- **`phFamily ∉ BPP^{cc}` (`phFamily_not_in_bppcc`).** -/
theorem phFamily_not_in_bppcc : ¬ InBPPcc phFamily :=
  fun h => phFamily_not_in_ppcc (bppcc_subset_ppcc h)

/-- **ACHS24 `PP^{cc} ⊊ UPP^{cc}` Separation (`achs24_ppcc_strict_subset_uppcc`):**
Every family in `PP^{cc}` lies in `UPP^{cc}`, whereas the `ACHS24` halfplane family `phFamily`
lies in `UPP^{cc}` with constant `4`-bit communication cost and sign-rank `≤ 3` (equal to `3` for
`k ≥ 186`), has deterministic and `1/3`-error `BPP` cost `Θ(log n)` in `n = m³`, yet lies in
neither `PP^{cc}` nor `BPP^{cc}`. -/
theorem achs24_ppcc_strict_subset_uppcc :
    (∀ F, InPPcc F → InUPPcc F) ∧
    InUPPcc phFamily ∧ ¬ InPPcc phFamily ∧ ¬ InBPPcc phFamily :=
  ⟨fun _ h => ppcc_subset_uppcc h,
   phFamily_in_uppcc, phFamily_not_in_ppcc, phFamily_not_in_bppcc⟩


/-! ## Section 4: Exponential `α`-Approximate Rank Lower Bound for Halfplanes -/

/-- **ACHS24 Exponential `α`-Approximate Rank vs. Sign-Rank `3` Separation
(`achs24_alphaApproxRank_exponential_lb`):**
Combining `alphaApproxRank_rectDisc_lb` (`rk_α(S) ≥ 1 / (576 · α · Disc_μ(f))`) with
`achs24_theorem2_log_form` and `achs24_theorem2_dyadic_discrepancy` yields:
1. For every `m ≥ 16384` and `α > 0`, `phBool m` has sign-rank `≤ 3` yet every `α`-approximate
   rank realization satisfies `√m / (329207040 · α · (1 + log m)^{3/2}) ≤ r`;
2. On `phFamily.fn k` (`b = 3k + 42` bits), `2^{b / 6} / (51640704 · α · b^{3/2}) ≤ r`. -/
theorem achs24_alphaApproxRank_exponential_lb :
    (∀ {m r : ℕ}, 16384 ≤ m → ∀ {α : ℝ}, 0 < α →
      HasAlphaApproxRankLe (sgnMatrix (phBool m)) α r →
        Real.sqrt (m : ℝ) / (329207040 * α * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ)) ≤ (r : ℝ)) ∧
    (∀ (k r : ℕ) {α : ℝ}, 0 < α →
      HasAlphaApproxRankLe (sgnMatrix (phFamily.fn k)) α r →
        (2 : ℝ) ^ ((phFamily.inputBits k : ℝ) / 6) /
          (51640704 * α * (phFamily.inputBits k : ℝ) ^ (3 / 2 : ℝ)) ≤ (r : ℝ)) := by
  constructor
  · intro m r hm α hα hr
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have h1log_pos : 0 < 1 + Real.log (m : ℝ) := by linarith
    let D : ℝ := 571540 * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (m : ℝ)
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hlb := alphaApproxRank_rectDisc_lb (phMuDist m hm) (phBool m) hD_pos hα
      (fun A B => (achs24_theorem2_log_form hm A B).1) hr
    have heq : 1 / (576 * α * D) =
        Real.sqrt (m : ℝ) / (329207040 * α * (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ)) := by
      dsimp only [D]
      have hrp_ne : (1 + Real.log (m : ℝ)) ^ (3 / 2 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos h1log_pos _).ne'
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne', hα.ne', hrp_ne]
      ring
    linarith
  · intro k r α hα hr
    set m : ℕ := 2 ^ (k + 14)
    have hm : 16384 ≤ m := by
      have h14 : 2 ^ 14 ≤ 2 ^ (k + 14) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa [m] using h14
    set b : ℕ := phFamily.inputBits k
    have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp only [b, phFamily]; positivity
    let D : ℝ := 89654 * (b : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(b : ℝ) / 6)
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hlb := alphaApproxRank_rectDisc_lb (phMuDist m hm) (phFamily.fn k) hD_pos hα
      (achs24_theorem2_dyadic_discrepancy k).2.2 hr
    have heq : 1 / (576 * α * D) =
        (2 : ℝ) ^ ((b : ℝ) / 6) / (51640704 * α * (b : ℝ) ^ (3 / 2 : ℝ)) := by
      dsimp only [D]
      have hpow_neg : (2 : ℝ) ^ (-(b : ℝ) / 6) = ((2 : ℝ) ^ ((b : ℝ) / 6))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [hpow_neg]
      have h2b_ne : (2 : ℝ) ^ ((b : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hbrp_ne : (b : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
      field_simp [h2b_ne, hα.ne', hbrp_ne]
      ring
    linarith

end PNP.ACHS24HalfplaneDiscrepancyTheorem
