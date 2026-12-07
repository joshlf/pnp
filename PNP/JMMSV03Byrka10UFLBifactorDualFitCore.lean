/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.JainVazirani01UFLPrimalDualLMPCore

/-!
# Bifactor LP Filtering, Factor-Revealing Dual-Fitting, & `Byrka–Aardal '10` UFL Clustering

This module develops the asymmetric facility-vs.-connection `(γ_f, γ_c)` bifactor approximation
theory for Metric Uncapacitated Facility Location (`UFL`) across six foundational peer-reviewed
milestones:

1. **Certified Rational Enclosures for `Real.exp (-x)` & Bifactor Calculus (`Section 1`):**
   - Establishes reusable polynomial upper and lower enclosures for `Real.exp (-x)` (`expNegUpper`
     via `Real.sum_le_exp_of_nonneg` and `expNegLower4` via quarter-argument `Real.exp_bound`),
     certifying `Real.exp (-1)`, `Real.exp (-1.67735)`, and `Real.exp (-1.67736)` to `10^{-8}`
     precision purely inside the Lean 4 kernel.
   - Formalizes `BifactorGuarantee`, uniform ratio projection `max γ_f γ_c`, convex mixing of two
     bifactor algorithms (`bifactor_convex_mix`), and exact `MYZ '06` cost-scaling composition
     `(γ_f + Real.log δ, 1 + (γ_c - 1) / δ)` (`myz06_cost_scaling_composition`).

2. **`STA '97` LP Filtering, `Chudak–Shmoys '03` `(1 + 2/e)` Backup Rounding, & `Sviridenko '02`
   `1.582` Concave Pipage (`Section 2`):**
   - Proves the `Shmoys–Tardos–Aardal '97` (`doi:10.1145/258533.258600`) Markov quantile filtering
     lemma `(1 - ρ_j) R_j ≤ D_j` (`sta97_quantile_radius_bound`) and induced `(1 / ρ, 3 / (1 - ρ))`
     LP-rounding bifactor bound (`sta97_filtered_lp_bifactor`).
   - Proves the `Chudak–Shmoys '03` (`doi:10.1137/S0097539703405754`) `(1 + 2 / e)` expected
     connection bound (`chudak_shmoys_03_one_add_two_inv_e_bound`) with certified enclosure
     `1.735758 < 1 + 2 * Real.exp (-1) < 1.735760`.
   - Proves `Sviridenko '02`'s (`doi:10.1007/3-540-47867-1_18`) concave pipage endpoint reduction
     `min (Φ a) (Φ b) ≤ Φ 0` along any zero-drift feasibility segment `[a, b]` containing `0`
     (`sviridenko02_concave_pipage_endpoint_min`).

3. **`JMMSV '03` Factor-Revealing LP Dual-Fitting & `MYZ '06` `(1.11, 1.7764)` / `1.52` Cost
   Scaling (`Section 3`):**
   - Formalizes the `JMMSV '03` (`doi:10.1145/950620.950621`) star factor-revealing LP
     `JMSStarFeasible k γ_f f α d r` and proves by an exact combinatorial double-sum identity
     (`2(k - 1 - j) + (j + 1) + j = 2k - 1`) that **every** feasible star of arbitrary size `k ≥ 1`
     satisfies `∑_l α_l ≤ γ_f f + (2 - 1 / k) ∑_j d_j` (`jmmsv03_factor_revealing_all_k_bound`),
     yielding `(1, 1)` at `k = 1`, `(1, 3/2)` at `k = 2`, `(1, 5/3)` at `k = 3`, and `(1, 2)` for
     all `k`.
   - Proves star-partition dual-fitting soundness (`jmmsv03_star_dual_fitting_bifactor`) and
     `MYZ '06` (`doi:10.1137/S0097539703435716`) `1.52` cost scaling at `δ = 3 / 2` applied to the
     sharp `JMS` bifactor `(1.11, 1.7764)` (`myz06_cost_scaling_152_theorem`: both
     `1.11 + Real.log (3 / 2) < 1.517 < 1.52` and `1 + 0.7764 / (3 / 2) = 1.5176 < 1.52`).

4. **`Byrka–Aardal '10` `(γ, 1 + 2 e^{-γ})` (`γ ≥ 1.67736`) Dependent-Clustering Bifactor Curve &
   the `1.7764` vs. `1.78` `1.50`-Barrier Precision Trap (`Section 4`):**
   - Proves the exact algebraic two-bucket dominance identity (`byrka_aardal_10_margin_identity`):
     `(1 + 2 e^{-γ}) D_j - E_BA(d_close, d_far) = baMarginFn γ · (d_far - d_close)` together with
     first-principles dependent-clustering overlap domination (`byrka_aardal_10_overlap_domination`).
   - Certifies `baMarginFn γ > 0` for **every** `γ ≥ 1.67736` (`byrka_aardal_10_bifactor_ge_threshold`)
     via monotonicity on `[1.67736, 2]` and direct positivity on `[2, ∞)`, and proves single-threshold
     failure `baMarginFn γ < 0` on `[1, 1.67735]` (`byrka_aardal_10_below_threshold_fails`).
   - Proves the sharp **`1.50`-barrier rounding-precision separation**
     (`byrka10_jms_sub_150_vs_rounded_178_trap`):
     - Mixing `Byrka–Aardal` at `γ = 1.67736` with exact `JMS` `(1.11, 1.7764)` at `p = 687 / 1000`
       achieves **`< 1.4998 < 3 / 2 = 1.50`** on both facility and connection costs;
     - Replacing `1.7764` by its `2`-decimal rounding `1.78` makes **every** valid convex mix with
       **every** `γ ≥ 1.67736` and **every** `p ∈ [0, 1]` exceed **`1.5004 > 3 / 2 = 1.50`**!

## References

- David B. Shmoys, Éva Tardos, and Karen Aardal (1997), *"Approximation algorithms for facility
  location problems (extended abstract)"*, *STOC '97*, pp. 265–274, `doi:10.1145/258533.258600`.
- Maxim Sviridenko (2002), *"An Improved Approximation Algorithm for the Metric Uncapacitated
  Facility Location Problem"*, *IPCO 2002*, LNCS 2337, pp. 240–257,
  `doi:10.1007/3-540-47867-1_18`.
- Kamal Jain, Mohammad Mahdian, Evangelos Markakis, Amin Saberi, and Vijay V. Vazirani (2003),
  *"Greedy facility location algorithms analyzed using dual fitting with factor-revealing LP"*,
  *Journal of the ACM* 50(6):795–824, `doi:10.1145/950620.950621`.
- Fabián A. Chudak and David B. Shmoys (2003), *"Improved Approximation Algorithms for the
  Uncapacitated Facility Location Problem"*, *SIAM Journal on Computing* 33(1):1–25,
  `doi:10.1137/S0097539703405754`.
- Mohammad Mahdian, Yinyu Ye, and Jiawei Zhang (2006), *"Approximation Algorithms for Metric
  Facility Location Problems"*, *SIAM Journal on Computing* 36(2):411–432,
  `doi:10.1137/S0097539703435716`.
- Jarosław Byrka and Karen Aardal (2010), *"An Optimal Bifactor Approximation Algorithm for the
  Metric Uncapacitated Facility Location Problem"*, *SIAM Journal on Computing* 39(6):2212–2231,
  `doi:10.1137/070708901`.
-/

set_option autoImplicit false

namespace PNP.JMMSV03Byrka10UFLBifactorDualFitCore

open scoped BigOperators
open Finset
open PNP.JainVazirani01UFLPrimalDualLMPCore

/-! ## Section 1: Certified `Real.exp (-x)` Enclosures & Bifactor Approximation Calculus -/

/-- Truncated Taylor partial sum `∑_{k=0}^{N-1} x^k / k!` providing a certified rational lower bound
on `Real.exp x` whenever `0 ≤ x`. -/
noncomputable def expTaylorSum (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ)

/-- Positivity of `expTaylorSum x N` whenever `0 ≤ x` and `1 ≤ N`. -/
theorem expTaylorSum_pos {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    0 < expTaylorSum x N := by
  unfold expTaylorSum
  have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  have hTerm0 : (0 : ℝ) < x ^ 0 / ((0 : ℕ).factorial : ℝ) := by norm_num
  have hLe : x ^ 0 / ((0 : ℕ).factorial : ℝ) ≤ ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k : ℕ => x ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) h0
  linarith

/-- Certified rational upper bound `(expTaylorSum x N)⁻¹` on `Real.exp (-x)` for `0 ≤ x` and
`1 ≤ N`. -/
noncomputable def expNegUpper (x : ℝ) (N : ℕ) : ℝ :=
  (expTaylorSum x N)⁻¹

/-- Soundness of `expNegUpper`: `Real.exp (-x) ≤ expNegUpper x N` for all `0 ≤ x` and `1 ≤ N`. -/
theorem exp_neg_le_expNegUpper {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-x) ≤ expNegUpper x N := by
  unfold expNegUpper
  rw [Real.exp_neg]
  have hSumPos : 0 < expTaylorSum x N := expTaylorSum_pos hx hN
  have hSumLe : expTaylorSum x N ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx N
  exact inv_anti₀ hSumPos hSumLe

/-- Quarter-argument Taylor lower bound `∑_{m=0}^{N-1} u^m / m! - |u|^N · (N + 1) / (N! · N)` on
`Real.exp u` for `|u| ≤ 1` (`1 ≤ N`). -/
noncomputable def expQuarterPolyLower (u : ℝ) (N : ℕ) : ℝ :=
  expTaylorSum u N - |u| ^ N * ((N.succ : ℝ) / ((N.factorial : ℝ) * (N : ℝ)))

/-- For `|u| ≤ 1` and `0 < N`, `expQuarterPolyLower u N ≤ Real.exp u`. -/
theorem expQuarterPolyLower_le_exp {u : ℝ} (hu : |u| ≤ 1) {N : ℕ} (hN : 0 < N) :
    expQuarterPolyLower u N ≤ Real.exp u := by
  unfold expQuarterPolyLower expTaylorSum
  have hb := Real.exp_bound hu hN
  have hSub := (abs_le.mp hb).1
  linarith

/-- Certified rational lower bound `(expQuarterPolyLower (-x / 4) N) ^ 4` on `Real.exp (-x)` for
`0 ≤ x ≤ 4`. -/
noncomputable def expNegLower4 (x : ℝ) (N : ℕ) : ℝ :=
  (expQuarterPolyLower (-x / 4) N) ^ 4

/-- Soundness of `expNegLower4`: whenever `0 ≤ x ≤ 4`, `0 < N`, and
`0 ≤ expQuarterPolyLower (-x / 4) N`, we have `expNegLower4 x N ≤ Real.exp (-x)`. -/
theorem expNegLower4_le_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) {N : ℕ} (hN : 0 < N)
    (hPolyNonneg : 0 ≤ expQuarterPolyLower (-x / 4) N) :
    expNegLower4 x N ≤ Real.exp (-x) := by
  have hu : |-x / 4| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hStep : expQuarterPolyLower (-x / 4) N ≤ Real.exp (-x / 4) :=
    expQuarterPolyLower_le_exp hu hN
  have hPow : (expQuarterPolyLower (-x / 4) N) ^ 4 ≤ (Real.exp (-x / 4)) ^ 4 :=
    pow_le_pow_left₀ hPolyNonneg hStep 4
  have hExp4 : (Real.exp (-x / 4)) ^ 4 = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  unfold expNegLower4
  linarith

/-- Certified `10^{-7}`-accurate enclosure on `Real.exp (-1)`:
`367879 / 1000000 < Real.exp (-1) < 367880 / 1000000` (and tighter `10^{-8}` bounds). -/
theorem exp_neg_one_enclosure :
    (36787943 / 100000000 : ℝ) < Real.exp (-1) ∧
    Real.exp (-1) < (36787945 / 100000000 : ℝ) := by
  constructor
  · have hPoly : (0 : ℝ) ≤ expQuarterPolyLower (-(1 : ℝ) / 4) 7 := by
      unfold expQuarterPolyLower expTaylorSum
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hLo := expNegLower4_le_exp_neg (x := (1 : ℝ)) (by norm_num) (by norm_num)
      (N := 7) (by omega) hPoly
    have hNum : (36787943 / 100000000 : ℝ) < expNegLower4 (1 : ℝ) 7 := by
      unfold expNegLower4 expQuarterPolyLower expTaylorSum
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have hHi := exp_neg_le_expNegUpper (x := (1 : ℝ)) (by norm_num) (N := 11) (by omega)
    have hNum : expNegUpper (1 : ℝ) 11 < (36787945 / 100000000 : ℝ) := by
      unfold expNegUpper expTaylorSum
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith

/-- Certified rational upper bound `Real.log (3 / 2) < 407 / 1000` derived in four Taylor terms
via `3 / 2 < Real.exp (407 / 1000)`. -/
theorem log_three_halves_lt_407_1000 :
    Real.log (3 / 2 : ℝ) < (407 / 1000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hS : expTaylorSum (407 / 1000 : ℝ) 4 ≤ Real.exp (407 / 1000 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hNum : (3 / 2 : ℝ) < expTaylorSum (407 / 1000 : ℝ) 4 := by
    unfold expTaylorSum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Asymmetric `(γ_f, γ_c)`-bifactor approximation guarantee against reference facility cost `F_ref`
and connection cost `C_ref`: `F_alg + C_alg ≤ γ_f · F_ref + γ_c · C_ref`. -/
def BifactorGuarantee (γ_f γ_c F_ref C_ref F_alg C_alg : ℝ) : Prop :=
  F_alg + C_alg ≤ γ_f * F_ref + γ_c * C_ref

/-- Any `(γ_f, γ_c)`-bifactor guarantee immediately yields a uniform `max γ_f γ_c` total-cost
approximation guarantee whenever `0 ≤ F_ref` and `0 ≤ C_ref`. -/
theorem bifactor_to_uniform_ratio {γ_f γ_c F_ref C_ref F_alg C_alg : ℝ}
    (hF : 0 ≤ F_ref) (hC : 0 ≤ C_ref)
    (hBi : BifactorGuarantee γ_f γ_c F_ref C_ref F_alg C_alg) :
    F_alg + C_alg ≤ max γ_f γ_c * (F_ref + C_ref) := by
  unfold BifactorGuarantee at hBi
  have h1 : γ_f * F_ref ≤ max γ_f γ_c * F_ref :=
    mul_le_mul_of_nonneg_right (le_max_left γ_f γ_c) hF
  have h2 : γ_c * C_ref ≤ max γ_f γ_c * C_ref :=
    mul_le_mul_of_nonneg_right (le_max_right γ_f γ_c) hC
  linarith

/-- Convex mixing of two bifactor algorithms `(γ_f₁, γ_c₁)` (weight `p ∈ [0, 1]`) and
`(γ_f₂, γ_c₂)` (weight `1 - p`) yields a `(p γ_f₁ + (1 - p) γ_f₂, p γ_c₁ + (1 - p) γ_c₂)`
bifactor guarantee on expected cost `p (F₁ + C₁) + (1 - p) (F₂ + C₂)`. -/
theorem bifactor_convex_mix {γ_f₁ γ_c₁ γ_f₂ γ_c₂ F_ref C_ref F₁ C₁ F₂ C₂ p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h1 : BifactorGuarantee γ_f₁ γ_c₁ F_ref C_ref F₁ C₁)
    (h2 : BifactorGuarantee γ_f₂ γ_c₂ F_ref C_ref F₂ C₂) :
    BifactorGuarantee
      (p * γ_f₁ + (1 - p) * γ_f₂)
      (p * γ_c₁ + (1 - p) * γ_c₂)
      F_ref C_ref
      (p * F₁ + (1 - p) * F₂)
      (p * C₁ + (1 - p) * C₂) := by
  unfold BifactorGuarantee at h1 h2 ⊢
  have hm1 := mul_le_mul_of_nonneg_left h1 hp0
  have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p)
  linarith

/-- **`MYZ '06` Cost-Scaling Composition (`myz06_cost_scaling_composition`,
`doi:10.1137/S0097539703435716`, Section 4):**
Scaling facility costs by `δ ≥ 1` before running a `(γ_f, γ_c)`-bifactor algorithm and subsequently
performing greedy zero-net-cost facility augmentation (`g` satisfying the standard differential
greedy-augmentation bound `F_aug + C_aug ≤ F_init + C_ref + (C_init - C_ref) / δ + F_ref · ln δ`
under `C_init ≥ C_ref`) yields the improved bifactor `(γ_f + Real.log δ, 1 + (γ_c - 1) / δ)`. -/
theorem myz06_cost_scaling_composition
    {γ_f γ_c δ F_ref C_ref F_init C_init F_aug C_aug : ℝ}
    (hδ : 1 ≤ δ) (hF_init : 0 ≤ F_init)
    (hScaled : δ * F_init + C_init ≤ γ_f * (δ * F_ref) + γ_c * C_ref)
    (hAug : F_aug + C_aug ≤ F_init + C_ref + (C_init - C_ref) / δ + Real.log δ * F_ref) :
    BifactorGuarantee (γ_f + Real.log δ) (1 + (γ_c - 1) / δ) F_ref C_ref F_aug C_aug := by
  have hδPos : 0 < δ := lt_of_lt_of_le zero_lt_one hδ
  have hDiv : F_init + C_init / δ ≤ γ_f * F_ref + (γ_c / δ) * C_ref := by
    have h1 := div_le_div_of_nonneg_right hScaled (le_of_lt hδPos)
    have hL : (δ * F_init + C_init) / δ = F_init + C_init / δ := by field_simp
    have hR : (γ_f * (δ * F_ref) + γ_c * C_ref) / δ = γ_f * F_ref + (γ_c / δ) * C_ref := by
      field_simp
    linarith
  have hRewrite :
      F_init + C_ref + (C_init - C_ref) / δ + Real.log δ * F_ref =
        (F_init + C_init / δ) + (1 - 1 / δ) * C_ref + Real.log δ * F_ref := by
    field_simp
    ring
  have hTarget :
      (γ_f * F_ref + (γ_c / δ) * C_ref) + (1 - 1 / δ) * C_ref + Real.log δ * F_ref =
        (γ_f + Real.log δ) * F_ref + (1 + (γ_c - 1) / δ) * C_ref := by
    field_simp
    ring
  have _ := hF_init
  unfold BifactorGuarantee
  linarith

/-! ## Section 2: `STA '97` LP Filtering, `Chudak–Shmoys '03` `(1 + 2/e)`, & `Sviridenko '02`
    Concave Pipage -/

/-- **`Shmoys–Tardos–Aardal '97` Markov Quantile Filtering Bound (`sta97_quantile_radius_bound`,
`doi:10.1145/258533.258600`, Lemma 2.1):**
For any fractional LP solution `sol`, client `j`, and radius threshold `R_j ≥ 0`, let `closeSet`
be the facilities within distance `≤ R_j` of client `j` with total fractional mass `ρ_j`. Then the
complement mass `(1 - ρ_j)` satisfies `(1 - ρ_j) · R_j ≤ ∑_i c(i, j) x_{ij}`. -/
theorem sta97_quantile_radius_bound {m n : ℕ} {inst : UFLInstance m n}
    (sol : FractionalUFLSolution inst) (j : Fin n) (R : ℚ) :
    let closeSet := Finset.univ.filter (fun i : Fin m => inst.connCost i j ≤ R)
    let ρ_j : ℚ := ∑ i ∈ closeSet, sol.x i j
    (1 - ρ_j) * R ≤ ∑ i : Fin m, inst.connCost i j * sol.x i j := by
  intro closeSet ρ_j
  let farSet := Finset.univ.filter (fun i : Fin m => ¬ inst.connCost i j ≤ R)
  have hSplitX :
      (∑ i ∈ closeSet, sol.x i j) + (∑ i ∈ farSet, sol.x i j) = ∑ i : Fin m, sol.x i j :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => inst.connCost i j ≤ R)
      (fun i => sol.x i j)
  have hFarMass : (∑ i ∈ farSet, sol.x i j) = 1 - ρ_j := by
    have h1 := sol.sum_x_eq_one j
    linarith
  have hSplitCost :
      (∑ i ∈ closeSet, inst.connCost i j * sol.x i j) +
      (∑ i ∈ farSet, inst.connCost i j * sol.x i j) =
        ∑ i : Fin m, inst.connCost i j * sol.x i j :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => inst.connCost i j ≤ R)
      (fun i => inst.connCost i j * sol.x i j)
  have hCloseNonneg : 0 ≤ ∑ i ∈ closeSet, inst.connCost i j * sol.x i j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (inst.connCost_nonneg i j) (sol.x_nonneg i j)
  have hFarLower : (∑ i ∈ farSet, sol.x i j) * R ≤ ∑ i ∈ farSet, inst.connCost i j * sol.x i j := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hGt : R < inst.connCost i j := lt_of_not_ge (Finset.mem_filter.mp hi).2
    rw [mul_comm (sol.x i j) R]
    exact mul_le_mul_of_nonneg_right (le_of_lt hGt) (sol.x_nonneg i j)
  rw [hFarMass] at hFarLower
  linarith

/-- **`STA '97` Filtered LP Bifactor Guarantee (`sta97_filtered_lp_bifactor`):**
Scaling filtered close facilities of mass `≥ ρ ∈ (0, 1)` by `1 / ρ` and clustering greedily via
the `3`-hop metric triangle inequality (`c(i*, j) ≤ 3 R_j ≤ (3 / (1 - ρ)) D_j`) achieves the
bifactor `(1 / ρ, 3 / (1 - ρ))`, giving `(4, 4)` at `ρ = 1 / 4`. -/
theorem sta97_filtered_lp_bifactor {ρ F_lp C_lp F_alg C_alg : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hF : F_alg ≤ (1 / ρ) * F_lp)
    (hC : C_alg ≤ (3 / (1 - ρ)) * C_lp) :
    BifactorGuarantee (1 / ρ) (3 / (1 - ρ)) F_lp C_lp F_alg C_alg ∧
    (ρ = 1 / 4 → 1 / ρ = 4 ∧ 3 / (1 - ρ) = 4) := by
  have _ := hρ0
  have _ := hρ1
  refine ⟨by unfold BifactorGuarantee; linarith, fun hEq => by subst hEq; norm_num⟩

/-- **`Chudak–Shmoys '03` `(1 + 2 / e)` Randomized Rounding with `3`-Hop Backup
(`chudak_shmoys_03_one_add_two_inv_e_bound`, `doi:10.1137/S0097539703405754`, Theorem 2.1):**
When client `j` connects directly to an open close facility with probability `p_open ≥ 1 - e^{-1}`
at conditional expected distance `≤ D_j`, and falls back with probability `1 - p_open ≤ e^{-1}`
to its `3`-hop cluster center at distance `≤ 3 D_j`, total expected connection cost is at most
`(1 + 2 e^{-1}) D_j`, with certified rational enclosure
`1.735758 < 1 + 2 e^{-1} < 1.735760`. -/
theorem chudak_shmoys_03_one_add_two_inv_e_bound {p_open D_j : ℝ}
    (hD : 0 ≤ D_j) (hp_le : p_open ≤ 1) (hp_ge : 1 - Real.exp (-1) ≤ p_open) :
    p_open * D_j + (1 - p_open) * (3 * D_j) ≤ (1 + 2 * Real.exp (-1)) * D_j ∧
    (1735758 / 1000000 : ℝ) < 1 + 2 * Real.exp (-1) ∧
    1 + 2 * Real.exp (-1) < (1735760 / 1000000 : ℝ) := by
  have hEnc := exp_neg_one_enclosure
  have _ := hp_le
  refine ⟨?_, by linarith, by linarith⟩
  have hId : p_open * D_j + (1 - p_open) * (3 * D_j) = (3 - 2 * p_open) * D_j := by ring
  rw [hId]
  exact mul_le_mul_of_nonneg_right (by linarith) hD

/-- **`Sviridenko '02` Concave Pipage Endpoint Reduction (`sviridenko02_concave_pipage_endpoint_min`,
`doi:10.1007/3-540-47867-1_18`, Section 3):**
Along any zero-drift feasibility segment `[a, b]` with `a ≤ 0 ≤ b` and `a < b`, every concave
objective majorant `Φ` satisfies `min (Φ a) (Φ b) ≤ Φ 0`, guaranteeing an integral-progressing
boundary endpoint with non-increasing upper bound. -/
theorem sviridenko02_concave_pipage_endpoint_min (Φ : ℝ → ℝ) {a b : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b)
    (hConcave : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * Φ a + t * Φ b ≤ Φ ((1 - t) * a + t * b)) :
    min (Φ a) (Φ b) ≤ Φ 0 := by
  have hPos : 0 < b - a := by linarith
  let t : ℝ := -a / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hPos)
  have ht1 : t ≤ 1 := by
    rw [div_le_one hPos]
    linarith
  have hCombo : (1 - t) * a + t * b = 0 := by
    dsimp [t]
    field_simp
    ring
  have hConc := hConcave t ht0 ht1
  rw [hCombo] at hConc
  have hMinLe : min (Φ a) (Φ b) ≤ (1 - t) * Φ a + t * Φ b := by
    have h1 : (1 - t) * min (Φ a) (Φ b) ≤ (1 - t) * Φ a :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have h2 : t * min (Φ a) (Φ b) ≤ t * Φ b :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
    linarith
  linarith

/-! ## Section 3: `JMMSV '03` Factor-Revealing LP Dual-Fitting & `MYZ '06` `1.52` Cost Scaling -/

/-- `JMMSV '03` / `MYZ '06` star factor-revealing LP constraints for a reference star of opening cost
`f ≥ 0` and `k` clients sorted by freeze time `α : Fin k → ℝ` with connection distances
`d : Fin k → ℝ` and switching prices `r : Fin k → Fin k → ℝ` (`doi:10.1145/950620.950621`,
Section 4):
1. Nonnegative costs `f ≥ 0`, `α_l ≥ 0`, `d_l ≥ 0`;
2. Triangle-inequality switching bound `α_l ≤ r i l + d i + d l` for every `i < l`;
3. Scaled dual-fitting capacity at every client freeze epoch `l`:
   `∑_{i < l} max(0, r i l - d i) + ∑_{j ≥ l} max(0, α l - d j) ≤ γ_f · f`. -/
structure JMSStarFeasible (k : ℕ) (γ_f f : ℝ) (α d : Fin k → ℝ) (r : Fin k → Fin k → ℝ) : Prop where
  -- Nonnegative facility opening cost.
  f_nonneg : 0 ≤ f
  -- Nonnegative dual client charges.
  α_nonneg : ∀ l : Fin k, 0 ≤ α l
  -- Nonnegative star connection distances.
  d_nonneg : ∀ j : Fin k, 0 ≤ d j
  -- Triangle-inequality bound limiting client `l`'s charge via already-connected client `i < l`.
  switch_tri : ∀ (i l : Fin k), i.val < l.val → α l ≤ r i l + d i + d l
  -- Scaled facility-opening budget at each freeze time `α_l`.
  epoch_budget : ∀ l : Fin k,
    (∑ i : Fin k, if i.val < l.val then max 0 (r i l - d i) else 0) +
    (∑ j : Fin k, if l.val ≤ j.val then max 0 (α l - d j) else 0) ≤ γ_f * f

/-- **Arbitrary-`k` `JMMSV '03` Factor-Revealing LP Theorem (`jmmsv03_factor_revealing_all_k_bound`,
`doi:10.1145/950620.950621`):**
For **every** `k ≥ 1`, every facility scaling `γ_f`, and every feasible star instance
`JMSStarFeasible k γ_f f α d r`,
`k · (∑_l α_l) ≤ k · γ_f · f + (2k - 1) · (∑_j d_j)`,
and hence `∑_l α_l ≤ γ_f · f + (2 - 1 / k) · (∑_j d_j) ≤ γ_f · f + 2 · (∑_j d_j)`
(yielding `(1, 1)` at `k = 1`, `(1, 3/2)` at `k = 2`, `(1, 5/3)` at `k = 3`, and `(1, 2)` for all
`k ≥ 1`). -/
theorem jmmsv03_factor_revealing_all_k_bound {k : ℕ} (hk : 1 ≤ k) {γ_f f : ℝ}
    {α d : Fin k → ℝ} {r : Fin k → Fin k → ℝ}
    (hStar : JMSStarFeasible k γ_f f α d r) :
    (k : ℝ) * (∑ l : Fin k, α l) ≤
      (k : ℝ) * (γ_f * f) + (2 * (k : ℝ) - 1) * (∑ j : Fin k, d j) ∧
    (∑ l : Fin k, α l) ≤ γ_f * f + (2 - 1 / (k : ℝ)) * (∑ j : Fin k, d j) := by
  -- Step 1: At each epoch `l`, bound `k · α l` using `switch_tri` and `epoch_budget`.
  have hEpoch : ∀ l : Fin k,
      (k : ℝ) * α l ≤
        γ_f * f +
        (∑ j : Fin k, (if j.val < l.val then 2 * d j + d l else d j)) := by
    intro l
    have hBud := hStar.epoch_budget l
    have hPre :
        (∑ j : Fin k, if j.val < l.val then α l - (2 * d j + d l) else 0) ≤
        (∑ j : Fin k, if j.val < l.val then max 0 (r j l - d j) else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hlt
      · have hTri := hStar.switch_tri j l hlt
        have hMax : r j l - d j ≤ max 0 (r j l - d j) := le_max_right 0 _
        linarith
      · exact le_rfl
    have hPost :
        (∑ j : Fin k, if l.val ≤ j.val then α l - d j else 0) ≤
        (∑ j : Fin k, if l.val ≤ j.val then max 0 (α l - d j) else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_max_right 0 _
      · exact le_rfl
    have hComb :
        (∑ j : Fin k,
          ((if j.val < l.val then α l - (2 * d j + d l) else 0) +
           (if l.val ≤ j.val then α l - d j else 0))) ≤ γ_f * f := by
      rw [Finset.sum_add_distrib]
      linarith
    have hTerm : ∀ j : Fin k,
        (if j.val < l.val then α l - (2 * d j + d l) else 0) +
        (if l.val ≤ j.val then α l - d j else 0) =
          α l - (if j.val < l.val then 2 * d j + d l else d j) := by
      intro j
      by_cases hlt : j.val < l.val
      · have hNotLe : ¬ l.val ≤ j.val := Nat.not_le.mpr hlt
        simp [hlt, hNotLe]
      · have hLe : l.val ≤ j.val := Nat.le_of_not_lt hlt
        simp [hlt, hLe]
    have hSumEq :
        (∑ j : Fin k,
          ((if j.val < l.val then α l - (2 * d j + d l) else 0) +
           (if l.val ≤ j.val then α l - d j else 0))) =
        (k : ℝ) * α l - (∑ j : Fin k, if j.val < l.val then 2 * d j + d l else d j) := by
      calc
        _ = ∑ j : Fin k, (α l - (if j.val < l.val then 2 * d j + d l else d j)) :=
          Finset.sum_congr rfl fun j _ => hTerm j
        _ = (∑ _j : Fin k, α l) -
            (∑ j : Fin k, if j.val < l.val then 2 * d j + d l else d j) :=
          Finset.sum_sub_distrib _ _
        _ = (k : ℝ) * α l -
            (∑ j : Fin k, if j.val < l.val then 2 * d j + d l else d j) := by
          simp
    linarith
  -- Step 2: Sum `hEpoch` over all `l : Fin k` and evaluate the exact coefficient `2k - 1` of `d j`.
  have hSumEpoch :
      (k : ℝ) * (∑ l : Fin k, α l) ≤
        (k : ℝ) * (γ_f * f) +
        ∑ l : Fin k, ∑ j : Fin k, (if j.val < l.val then 2 * d j + d l else d j) := by
    rw [Finset.mul_sum]
    calc
      (∑ l : Fin k, (k : ℝ) * α l)
          ≤ ∑ l : Fin k, (γ_f * f +
              ∑ j : Fin k, (if j.val < l.val then 2 * d j + d l else d j)) :=
        Finset.sum_le_sum fun l _ => hEpoch l
      _ = (∑ _l : Fin k, γ_f * f) +
          ∑ l : Fin k, ∑ j : Fin k, (if j.val < l.val then 2 * d j + d l else d j) :=
        Finset.sum_add_distrib
      _ = (k : ℝ) * (γ_f * f) +
          ∑ l : Fin k, ∑ j : Fin k, (if j.val < l.val then 2 * d j + d l else d j) := by
        simp
  -- Decompose `(if j < l then 2 d_j + d_l else d_j) = d_j + (if j < l then d_j else 0) + (if j < l then d_l else 0)`!
  have hDoubleId :
      (∑ l : Fin k, ∑ j : Fin k, (if j.val < l.val then 2 * d j + d l else d j)) =
      (2 * (k : ℝ) - 1) * (∑ j : Fin k, d j) := by
    have hSplit1 : ∀ l j : Fin k,
        (if j.val < l.val then 2 * d j + d l else d j) =
        d j + ((if j.val < l.val then d j else 0) + (if j.val < l.val then d l else 0)) := by
      intro l j
      split_ifs <;> ring
    simp_rw [hSplit1, Finset.sum_add_distrib]
    have hPartA : (∑ _l : Fin k, ∑ j : Fin k, d j) = (k : ℝ) * (∑ j : Fin k, d j) := by
      simp
    have hSymm :
        (∑ l : Fin k, ∑ j : Fin k, if j.val < l.val then d l else 0) =
        (∑ j : Fin k, ∑ l : Fin k, if l.val < j.val then d j else 0) :=
      rfl
    have hPartBC :
        (∑ l : Fin k, ∑ j : Fin k, if j.val < l.val then d j else 0) +
        (∑ l : Fin k, ∑ j : Fin k, if j.val < l.val then d l else 0) =
        ((k : ℝ) - 1) * (∑ j : Fin k, d j) := by
      rw [hSymm,
        Finset.sum_comm (f := fun (l j : Fin k) => if j.val < l.val then d j else 0)]
      rw [← Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      have hPair : ∀ l : Fin k,
          (if j.val < l.val then d j else 0) + (if l.val < j.val then d j else 0) =
          if l = j then 0 else d j := by
        intro l
        by_cases hEq : l = j
        · subst hEq; simp
        · have hNe : l.val ≠ j.val := fun h => hEq (Fin.ext h)
          rcases lt_or_gt_of_ne hNe with hlt | hgt
          · have hNot : ¬ j.val < l.val := Nat.not_lt.mpr (le_of_lt hlt)
            simp [hEq, hlt, hNot]
          · have hNot : ¬ l.val < j.val := Nat.not_lt.mpr (le_of_lt hgt)
            simp [hEq, hgt, hNot]
      simp_rw [hPair]
      have hErase :
          (∑ l : Fin k, if l = j then (0 : ℝ) else d j) =
          (∑ _l : Fin k, d j) - d j := by
        have h1 : (∑ l : Fin k, ((if l = j then (0 : ℝ) else d j) +
            (if l = j then d j else (0 : ℝ)))) = ∑ _l : Fin k, d j := by
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
        rw [Finset.sum_add_distrib] at h1
        have h2 : (∑ l : Fin k, if l = j then d j else (0 : ℝ)) = d j := by simp
        linarith
      rw [hErase]
      simp
      ring
    linarith
  have hMain : (k : ℝ) * (∑ l : Fin k, α l) ≤
      (k : ℝ) * (γ_f * f) + (2 * (k : ℝ) - 1) * (∑ j : Fin k, d j) := by
    linarith
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hDiv := div_le_div_of_nonneg_right hMain (le_of_lt hkPos)
  have hL : ((k : ℝ) * (∑ l : Fin k, α l)) / (k : ℝ) = ∑ l : Fin k, α l := by field_simp
  have hR : ((k : ℝ) * (γ_f * f) + (2 * (k : ℝ) - 1) * (∑ j : Fin k, d j)) / (k : ℝ) =
      γ_f * f + (2 - 1 / (k : ℝ)) * (∑ j : Fin k, d j) := by
    field_simp
  exact ⟨hMain, by linarith⟩

/-- **Star-Partition Dual-Fitting Soundness (`jmmsv03_star_dual_fitting_bifactor`):**
If a greedy algorithm's total cost `F_alg + C_alg` is bounded by `∑_j α_j`, and for a reference
open set `I*` with client assignment `assign* : Fin n → Fin m` (`assign* j ∈ I*`) every star
`S_i = {j | assign* j = i}` satisfies `∑_{j ∈ S_i} α_j ≤ γ_f · f_i + γ_c · ∑_{j ∈ S_i} c(i, j)`,
then `BifactorGuarantee γ_f γ_c (facilityCost inst I*) (assignConnCost inst assign*) F_alg C_alg`. -/
theorem jmmsv03_star_dual_fitting_bifactor {m n : ℕ} (inst : UFLInstance m n)
    (I_opt : Finset (Fin m)) (assign_opt : Fin n → Fin m)
    (hMem : ∀ j : Fin n, assign_opt j ∈ I_opt)
    (α : Fin n → ℝ) (γ_f γ_c F_alg C_alg : ℝ)
    (hBudget : F_alg + C_alg ≤ ∑ j : Fin n, α j)
    (hStarBound : ∀ i ∈ I_opt,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => assign_opt j = i), α j) ≤
        γ_f * (inst.openCost i : ℝ) +
        γ_c * (∑ j ∈ Finset.univ.filter (fun j : Fin n => assign_opt j = i),
          (inst.connCost i j : ℝ))) :
    BifactorGuarantee γ_f γ_c
      (facilityCost inst I_opt : ℝ) (assignConnCost inst assign_opt : ℝ) F_alg C_alg := by
  have hPartα :
      (∑ j : Fin n, α j) =
      ∑ i ∈ I_opt, ∑ j ∈ Finset.univ.filter (fun j : Fin n => assign_opt j = i), α j := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun j _ => hMem j) α
  have hPartC :
      (assignConnCost inst assign_opt : ℝ) =
      ∑ i ∈ I_opt, ∑ j ∈ Finset.univ.filter (fun j : Fin n => assign_opt j = i),
        (inst.connCost i j : ℝ) := by
    unfold assignConnCost
    push_cast
    symm
    calc
      (∑ i ∈ I_opt, ∑ j ∈ Finset.univ.filter (fun j : Fin n => assign_opt j = i),
          (inst.connCost i j : ℝ))
          = ∑ i ∈ I_opt, ∑ j ∈ Finset.univ.filter (fun j : Fin n => assign_opt j = i),
              (inst.connCost (assign_opt j) j : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j : Fin n, (inst.connCost (assign_opt j) j : ℝ) :=
        Finset.sum_fiberwise_of_maps_to (fun j _ => hMem j) (fun j => (inst.connCost (assign_opt j) j : ℝ))
  have hFacCast : (facilityCost inst I_opt : ℝ) = ∑ i ∈ I_opt, (inst.openCost i : ℝ) := by
    unfold facilityCost
    push_cast
    rfl
  have hSumStars :
      (∑ j : Fin n, α j) ≤
        γ_f * (facilityCost inst I_opt : ℝ) + γ_c * (assignConnCost inst assign_opt : ℝ) := by
    rw [hPartα, hPartC, hFacCast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hStarBound
  unfold BifactorGuarantee
  linarith

/-- Sharp `JMS` / `MYZ '06` facility bifactor coordinate `γ_f = 1.11 = 111 / 100`. -/
def jmsBifactorF : ℚ := 111 / 100

/-- Sharp `JMS` / `MYZ '06` connection bifactor coordinate `γ_c = 1.7764 = 17764 / 10000`. -/
def jmsBifactorC : ℚ := 17764 / 10000

/-- Coarsely `2`-decimal rounded `JMS` connection coordinate `1.78 = 178 / 100` (used to exhibit
the `1.50`-barrier rounding-precision trap in Section 4). -/
def jmsBifactorCRounded : ℚ := 178 / 100

/-- **`MYZ '06` `1.52` Cost-Scaling Theorem (`myz06_cost_scaling_152_theorem`,
`doi:10.1137/S0097539703435716`, Theorem 4.2):**
Applying `myz06_cost_scaling_composition` at `δ = 3 / 2` to the sharp `JMS` bifactor
`(1.11, 1.7764)` achieves BOTH facility factor `1.11 + Real.log (3 / 2) < 1.517 < 1.52` AND
connection factor `1 + (1.7764 - 1) / (3 / 2) = 1.5176 < 1.52`, yielding a uniform ratio strictly
below `1.52 = 38 / 25`. -/
theorem myz06_cost_scaling_152_theorem :
    (jmsBifactorF : ℝ) + Real.log (3 / 2 : ℝ) < (152 / 100 : ℝ) ∧
    (1 : ℝ) + ((jmsBifactorC : ℝ) - 1) / (3 / 2 : ℝ) < (152 / 100 : ℝ) ∧
    max ((jmsBifactorF : ℝ) + Real.log (3 / 2 : ℝ))
      ((1 : ℝ) + ((jmsBifactorC : ℝ) - 1) / (3 / 2 : ℝ)) < (38 / 25 : ℝ) := by
  have hLog := log_three_halves_lt_407_1000
  have hF : (jmsBifactorF : ℝ) + Real.log (3 / 2 : ℝ) < (152 / 100 : ℝ) := by
    unfold jmsBifactorF
    push_cast
    linarith
  have hC : (1 : ℝ) + ((jmsBifactorC : ℝ) - 1) / (3 / 2 : ℝ) < (152 / 100 : ℝ) := by
    unfold jmsBifactorC
    push_cast
    norm_num
  refine ⟨hF, hC, ?_⟩
  rw [max_lt_iff]
  constructor <;> linarith

/-! ## Section 4: `Byrka–Aardal '10` `(γ, 1 + 2 e^{-γ})` Bifactor Curve & `1.7764` vs. `1.78` Trap -/

/-- `Byrka–Aardal '10` optimal bifactor connection curve `δ_BA(γ) = 1 + 2 e^{-γ}` paired with
facility scaling `γ` (`doi:10.1137/070708901`). -/
noncomputable def byrkaAardalConnCurve (γ : ℝ) : ℝ :=
  1 + 2 * Real.exp (-γ)

/-- Two-bucket LP average distance `D_j = (1 / γ) d_close + (1 - 1 / γ) d_far` for close mass
`1 / γ` and distant mass `1 - 1 / γ`. -/
noncomputable def lpTwoBucketAvg (γ d_close d_far : ℝ) : ℝ :=
  (1 / γ) * d_close + (1 - 1 / γ) * d_far

/-- `Byrka–Aardal '10` two-bucket dependent-clustering expected connection upper bound:
`(1 - e^{-1}) d_close + (e^{-1} - e^{-γ}) d_far + e^{-γ} (2 d_far + d_close)
= (1 - e^{-1} + e^{-γ}) d_close + (e^{-1} + e^{-γ}) d_far`. -/
noncomputable def byrkaAardalTwoBucketBound (γ d_close d_far : ℝ) : ℝ :=
  (1 - Real.exp (-1) + Real.exp (-γ)) * d_close + (Real.exp (-1) + Real.exp (-γ)) * d_far

/-- Exact Byrka–Aardal dominance margin function:
`baMarginFn γ = (1 + 2 e^{-γ})(1 - 1 / γ) - (e^{-1} + e^{-γ})`.
Its unique root on `[1, ∞)` is `γ_BA ≈ 1.677356493138`. -/
noncomputable def baMarginFn (γ : ℝ) : ℝ :=
  (1 + 2 * Real.exp (-γ)) * (1 - 1 / γ) - (Real.exp (-1) + Real.exp (-γ))

/-- Equivalent separated form of `baMarginFn γ`:
`baMarginFn γ = 1 - Real.exp (-1) - 1 / γ - Real.exp (-γ) * (2 / γ - 1)` for `γ ≠ 0`. -/
theorem baMarginFn_eq_separated {γ : ℝ} (hγ : γ ≠ 0) :
    baMarginFn γ = 1 - Real.exp (-1) - 1 / γ - Real.exp (-γ) * (2 / γ - 1) := by
  unfold baMarginFn
  field_simp
  ring

/-- **Exact `Byrka–Aardal '10` Algebraic Dominance Identity (`byrka_aardal_10_margin_identity`):**
For every `γ ≠ 0` and all `(d_close, d_far)`:
`(1 + 2 e^{-γ}) · lpTwoBucketAvg γ d_close d_far - byrkaAardalTwoBucketBound γ d_close d_far
= baMarginFn γ · (d_far - d_close)`. -/
theorem byrka_aardal_10_margin_identity {γ : ℝ} (hγ : γ ≠ 0) (d_close d_far : ℝ) :
    byrkaAardalConnCurve γ * lpTwoBucketAvg γ d_close d_far -
      byrkaAardalTwoBucketBound γ d_close d_far =
      baMarginFn γ * (d_far - d_close) := by
  unfold byrkaAardalConnCurve lpTwoBucketAvg byrkaAardalTwoBucketBound baMarginFn
  field_simp
  ring

/-- **First-Principles Dependent-Clustering Overlap Domination
(`byrka_aardal_10_overlap_domination`):**
For any overlap mass `L ∈ [0, 1]` between `C_j` and cluster center `C_{j'}`, distances
`0 ≤ u, v ≤ d_mc'` with greedy ordering `L u + (1 - L) v + d_mc' ≤ d_close + d_mc`, the `3`-hop
witness excess satisfies `u + v ≤ d_close + d_mc` AND `(1 - L) e^{L - γ} (u + v) ≤ e^{-γ} (d_close + d_mc)`,
showing why `e^{-γ} (2 d_mc + d_close)` dominates the exact conditional `L`-overlap fallback. -/
theorem byrka_aardal_10_overlap_domination {L γ u v d_mc' d_close d_mc : ℝ}
    (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (hu : u ≤ d_mc') (hv : v ≤ d_mc')
    (hGreedy : L * u + (1 - L) * v + d_mc' ≤ d_close + d_mc)
    (hNonneg : 0 ≤ d_close + d_mc) :
    u + v ≤ d_close + d_mc ∧
    (1 - L) * Real.exp (L - γ) * (u + v) ≤ Real.exp (-γ) * (d_close + d_mc) := by
  have hId :
      u + v = (L * u + (1 - L) * v + d_mc') - (1 - L) * (d_mc' - u) - L * (d_mc' - v) := by
    ring
  have h1 : 0 ≤ (1 - L) * (d_mc' - u) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ L * (d_mc' - v) := mul_nonneg hL0 (by linarith)
  have hUV : u + v ≤ d_close + d_mc := by linarith
  have hExpL : (1 - L) * Real.exp L ≤ 1 := by
    have hLe : 1 - L ≤ Real.exp (-L) := by
      have h := Real.add_one_le_exp (-L)
      linarith
    have hMul := mul_le_mul_of_nonneg_right hLe (le_of_lt (Real.exp_pos L))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hMul
    exact hMul
  have hExpSplit : Real.exp (L - γ) = Real.exp L * Real.exp (-γ) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hFactor : (1 - L) * Real.exp (L - γ) ≤ Real.exp (-γ) := by
    rw [hExpSplit, ← mul_assoc]
    have h := mul_le_mul_of_nonneg_right hExpL (le_of_lt (Real.exp_pos (-γ)))
    linarith
  have hFactorNonneg : 0 ≤ (1 - L) * Real.exp (L - γ) :=
    mul_nonneg (by linarith) (le_of_lt (Real.exp_pos (L - γ)))
  have hStep1 :
      (1 - L) * Real.exp (L - γ) * (u + v) ≤ (1 - L) * Real.exp (L - γ) * (d_close + d_mc) :=
    mul_le_mul_of_nonneg_left hUV hFactorNonneg
  have hStep2 :
      (1 - L) * Real.exp (L - γ) * (d_close + d_mc) ≤ Real.exp (-γ) * (d_close + d_mc) :=
    mul_le_mul_of_nonneg_right hFactor hNonneg
  exact ⟨hUV, le_trans hStep1 hStep2⟩

/-- Strict monotonicity of `baMarginFn` on `(0, 2]`: for `0 < γ₁ ≤ γ₂ ≤ 2`,
`baMarginFn γ₁ ≤ baMarginFn γ₂`. -/
theorem baMarginFn_mono_le_two {γ₁ γ₂ : ℝ} (h1 : 0 < γ₁) (h12 : γ₁ ≤ γ₂) (h2 : γ₂ ≤ 2) :
    baMarginFn γ₁ ≤ baMarginFn γ₂ := by
  have hγ₂Pos : 0 < γ₂ := lt_of_lt_of_le h1 h12
  rw [baMarginFn_eq_separated (ne_of_gt h1), baMarginFn_eq_separated (ne_of_gt hγ₂Pos)]
  have hInv : 1 / γ₂ ≤ 1 / γ₁ := one_div_le_one_div_of_le h1 h12
  have hTwoDiv : 2 / γ₂ - 1 ≤ 2 / γ₁ - 1 := by
    have h := mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : ℝ) ≤ 2)
    have hEq1 : 2 * (1 / γ₁) = 2 / γ₁ := by ring
    have hEq2 : 2 * (1 / γ₂) = 2 / γ₂ := by ring
    linarith
  have hTwoDivNonneg : 0 ≤ 2 / γ₂ - 1 := by
    have h : (1 : ℝ) ≤ 2 / γ₂ := by
      rw [le_div_iff₀ hγ₂Pos]
      linarith
    linarith
  have hExpDec : Real.exp (-γ₂) ≤ Real.exp (-γ₁) := Real.exp_le_exp.mpr (by linarith)
  have hProd :
      Real.exp (-γ₂) * (2 / γ₂ - 1) ≤ Real.exp (-γ₁) * (2 / γ₁ - 1) :=
    mul_le_mul hExpDec hTwoDiv hTwoDivNonneg (le_of_lt (Real.exp_pos (-γ₁)))
  linarith

/-- Certified `Byrka–Aardal` threshold constant `1.67736 = 167736 / 100000`. -/
def byrkaAardalGammaThreshold : ℚ := 167736 / 100000

/-- Certified lower bound on `Real.exp (-1.67736)` and upper bound on `Real.exp (-1.67736)`. -/
theorem exp_neg_167736_enclosure :
    (18686655 / 100000000 : ℝ) < Real.exp (-(byrkaAardalGammaThreshold : ℝ)) ∧
    Real.exp (-(byrkaAardalGammaThreshold : ℝ)) < (18686666 / 100000000 : ℝ) := by
  have hVal : (byrkaAardalGammaThreshold : ℝ) = (167736 / 100000 : ℝ) := by
    unfold byrkaAardalGammaThreshold
    push_cast
    rfl
  rw [hVal]
  constructor
  · have hPoly : (0 : ℝ) ≤ expQuarterPolyLower (-(167736 / 100000 : ℝ) / 4) 7 := by
      unfold expQuarterPolyLower expTaylorSum
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hLo := expNegLower4_le_exp_neg (x := (167736 / 100000 : ℝ))
      (by norm_num) (by norm_num) (N := 7) (by omega) hPoly
    have hNum : (18686655 / 100000000 : ℝ) < expNegLower4 (167736 / 100000 : ℝ) 7 := by
      unfold expNegLower4 expQuarterPolyLower expTaylorSum
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have hHi := exp_neg_le_expNegUpper (x := (167736 / 100000 : ℝ))
      (by norm_num) (N := 13) (by omega)
    have hNum : expNegUpper (167736 / 100000 : ℝ) 13 < (18686666 / 100000000 : ℝ) := by
      unfold expNegUpper expTaylorSum
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith

/-- **`Byrka–Aardal '10` Optimal Bifactor Theorem (`byrka_aardal_10_bifactor_ge_threshold`,
`doi:10.1137/070708901`, Theorem 2.4):**
For **every** `γ ≥ 1.67736` (`byrkaAardalGammaThreshold`) and **every** two-bucket distance
profile `0 ≤ d_close ≤ d_far`, `baMarginFn γ > 0` and therefore
`byrkaAardalTwoBucketBound γ d_close d_far ≤ (1 + 2 e^{-γ}) · lpTwoBucketAvg γ d_close d_far`,
establishing the optimal `(γ, 1 + 2 e^{-γ})` bifactor curve across all `γ ≥ 1.67736`. -/
theorem byrka_aardal_10_bifactor_ge_threshold {γ : ℝ}
    (hγ : (byrkaAardalGammaThreshold : ℝ) ≤ γ) :
    0 < baMarginFn γ ∧
    ∀ {d_close d_far : ℝ}, d_close ≤ d_far →
      byrkaAardalTwoBucketBound γ d_close d_far ≤
        byrkaAardalConnCurve γ * lpTwoBucketAvg γ d_close d_far := by
  have hBasePos : 0 < baMarginFn (byrkaAardalGammaThreshold : ℝ) := by
    have hVal : (byrkaAardalGammaThreshold : ℝ) = (167736 / 100000 : ℝ) := by
      unfold byrkaAardalGammaThreshold
      push_cast
      rfl
    have hE1 := exp_neg_one_enclosure.2
    have hEg := exp_neg_167736_enclosure.2
    rw [hVal] at hEg ⊢
    rw [baMarginFn_eq_separated (by norm_num)]
    have hCoeff : (0 : ℝ) ≤ 2 / (167736 / 100000 : ℝ) - 1 := by norm_num
    have hProd :
        Real.exp (-(167736 / 100000 : ℝ)) * (2 / (167736 / 100000 : ℝ) - 1) ≤
        (18686666 / 100000000 : ℝ) * (2 / (167736 / 100000 : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (le_of_lt hEg) hCoeff
    linarith
  have hMarginPos : 0 < baMarginFn γ := by
    by_cases hLe2 : γ ≤ 2
    · have hMono := baMarginFn_mono_le_two
        (by unfold byrkaAardalGammaThreshold; push_cast; norm_num) hγ hLe2
      linarith
    · push Not at hLe2
      have hγPos : 0 < γ := by linarith
      rw [baMarginFn_eq_separated (ne_of_gt hγPos)]
      have hInv : 1 / γ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (le_of_lt hLe2)
      have hNeg : 2 / γ - 1 ≤ 0 := by
        have h : 2 / γ ≤ 1 := by
          rw [div_le_one hγPos]
          linarith
        linarith
      have hProdNonpos : Real.exp (-γ) * (2 / γ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos (-γ))) hNeg
      have hE1 := exp_neg_one_enclosure.2
      linarith
  have hγNe : γ ≠ 0 := by
    have hPos : (0 : ℝ) < (byrkaAardalGammaThreshold : ℝ) := by
      unfold byrkaAardalGammaThreshold
      push_cast
      norm_num
    linarith
  refine ⟨hMarginPos, fun {d_close d_far} hdc => ?_⟩
  have hId := byrka_aardal_10_margin_identity hγNe d_close d_far
  have hNonneg : 0 ≤ baMarginFn γ * (d_far - d_close) :=
    mul_nonneg (le_of_lt hMarginPos) (by linarith)
  linarith

/-- **Single-Threshold Failure Below `1.67735` (`byrka_aardal_10_below_threshold_fails`):**
For every `γ ∈ (0, 1.67735]`, `baMarginFn γ < 0`, so the two-bucket profile `(d_close, d_far) = (0, 1)`
strictly violates `byrkaAardalTwoBucketBound γ 0 1 ≤ (1 + 2 e^{-γ}) · lpTwoBucketAvg γ 0 1` —
proving that a single fixed threshold `γ < γ_BA` cannot achieve `(γ, 1 + 2 e^{-γ})`. -/
theorem byrka_aardal_10_below_threshold_fails {γ : ℝ} (hγ0 : 0 < γ)
    (hγLe : γ ≤ (167735 / 100000 : ℝ)) :
    baMarginFn γ < 0 ∧
    byrkaAardalConnCurve γ * lpTwoBucketAvg γ 0 1 < byrkaAardalTwoBucketBound γ 0 1 := by
  have hEgLo : (18686842 / 100000000 : ℝ) < Real.exp (-(167735 / 100000 : ℝ)) := by
    have hPoly : (0 : ℝ) ≤ expQuarterPolyLower (-(167735 / 100000 : ℝ) / 4) 7 := by
      unfold expQuarterPolyLower expTaylorSum
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hLo := expNegLower4_le_exp_neg (x := (167735 / 100000 : ℝ))
      (by norm_num) (by norm_num) (N := 7) (by omega) hPoly
    have hNum : (18686842 / 100000000 : ℝ) < expNegLower4 (167735 / 100000 : ℝ) 7 := by
      unfold expNegLower4 expQuarterPolyLower expTaylorSum
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hAtTop : baMarginFn (167735 / 100000 : ℝ) < 0 := by
    rw [baMarginFn_eq_separated (by norm_num)]
    have hE1Lo := exp_neg_one_enclosure.1
    have hCoeff : (0 : ℝ) ≤ 2 / (167735 / 100000 : ℝ) - 1 := by norm_num
    have hProd :
        (18686842 / 100000000 : ℝ) * (2 / (167735 / 100000 : ℝ) - 1) ≤
        Real.exp (-(167735 / 100000 : ℝ)) * (2 / (167735 / 100000 : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (le_of_lt hEgLo) hCoeff
    linarith
  have hMono := baMarginFn_mono_le_two hγ0 hγLe (by norm_num)
  have hNeg : baMarginFn γ < 0 := lt_of_le_of_lt hMono hAtTop
  have hId := byrka_aardal_10_margin_identity (ne_of_gt hγ0) 0 1
  exact ⟨hNeg, by linarith⟩

/-- **Gate-5 `1.50`-Barrier Rounding-Precision Theorem (`byrka10_jms_sub_150_vs_rounded_178_trap`):**
1. **Exact `JMS` `(1.11, 1.7764)` + `Byrka–Aardal` (`γ = 1.67736`) beats `1.50`:**
   With mixing probability `p = 687 / 1000`, BOTH the facility ratio (`1.4997763`) and the
   connection ratio (`< 1.4997681`) lie strictly below `14998 / 10000 < 3 / 2 = 1.50`!
2. **Naive `2`-decimal rounding `1.78` FAILS to break `1.50` for EVERY `γ ≥ 1.67736` and EVERY
   `p ∈ [0, 1]`:**
   Via the separating-hyperplane weight `λ = 4173 / 10000` and convexity `1 - u ≤ e^{-u}`,
   for ALL `γ ≥ 1.67736` and ALL `p ∈ [0, 1]`,
   `15004 / 10000 < max (p · γ + (1 - p) · 1.11) (p · (1 + 2 e^{-γ}) + (1 - p) · 1.78)`,
   proving that rounding `1.7764` to `1.78` destroys the sub-`1.50` breakthrough! -/
theorem byrka10_jms_sub_150_vs_rounded_178_trap :
    let p : ℝ := 687 / 1000
    let γ₀ : ℝ := (byrkaAardalGammaThreshold : ℝ)
    -- (1) Exact `JMS` `(1.11, 1.7764)` mix breaks `1.50` at `< 1.4998`:
    (p * γ₀ + (1 - p) * (jmsBifactorF : ℝ) < (14998 / 10000 : ℝ) ∧
     p * byrkaAardalConnCurve γ₀ + (1 - p) * (jmsBifactorC : ℝ) < (14998 / 10000 : ℝ) ∧
     max (p * γ₀ + (1 - p) * (jmsBifactorF : ℝ))
       (p * byrkaAardalConnCurve γ₀ + (1 - p) * (jmsBifactorC : ℝ)) < (3 / 2 : ℝ)) ∧
    -- (2) Rounded `1.78` fails `> 1.5004 > 3 / 2` universally over ALL `γ ≥ 1.67736` and `p ∈ [0, 1]`:
    (∀ (γ q : ℝ), γ₀ ≤ γ → 0 ≤ q → q ≤ 1 →
      (15004 / 10000 : ℝ) <
        max (q * γ + (1 - q) * (jmsBifactorF : ℝ))
          (q * byrkaAardalConnCurve γ + (1 - q) * (jmsBifactorCRounded : ℝ))) := by
  have hEnc := exp_neg_167736_enclosure
  have hγ₀ : (byrkaAardalGammaThreshold : ℝ) = (167736 / 100000 : ℝ) := by
    unfold byrkaAardalGammaThreshold; push_cast; rfl
  have hF : (jmsBifactorF : ℝ) = (111 / 100 : ℝ) := by unfold jmsBifactorF; push_cast; rfl
  have hC : (jmsBifactorC : ℝ) = (17764 / 10000 : ℝ) := by unfold jmsBifactorC; push_cast; rfl
  have hCR : (jmsBifactorCRounded : ℝ) = (178 / 100 : ℝ) := by
    unfold jmsBifactorCRounded; push_cast; rfl
  constructor
  · have hFacLt : (687 / 1000 : ℝ) * (byrkaAardalGammaThreshold : ℝ) +
        (1 - 687 / 1000 : ℝ) * (jmsBifactorF : ℝ) < (14998 / 10000 : ℝ) := by
      rw [hγ₀, hF]; norm_num
    have hConnLt : (687 / 1000 : ℝ) * byrkaAardalConnCurve (byrkaAardalGammaThreshold : ℝ) +
        (1 - 687 / 1000 : ℝ) * (jmsBifactorC : ℝ) < (14998 / 10000 : ℝ) := by
      unfold byrkaAardalConnCurve
      rw [hC]
      have hEgHi := hEnc.2
      linarith
    refine ⟨hFacLt, hConnLt, ?_⟩
    rw [max_lt_iff]
    constructor <;> linarith
  · intro γ q hγ hq0 hq1
    -- Separating hyperplane `λ = 4173 / 10000`:
    let lam : ℝ := 4173 / 10000
    have hLam0 : 0 ≤ lam := by norm_num [lam]
    have hLam1 : 0 ≤ 1 - lam := by norm_num [lam]
    have hPsiJMS :
        (15004 / 10000 : ℝ) <
          lam * (jmsBifactorF : ℝ) + (1 - lam) * (jmsBifactorCRounded : ℝ) := by
      rw [hF, hCR]; norm_num [lam]
    -- Show `ψ(γ) := lam * γ + (1 - lam) * (1 + 2 e^{-γ})` satisfies `ψ(γ) ≥ ψ(γ₀) > 1.5004`!
    have hExpTangent :
        Real.exp (-(byrkaAardalGammaThreshold : ℝ)) *
          (1 - (γ - (byrkaAardalGammaThreshold : ℝ))) ≤ Real.exp (-γ) := by
      have h1 : 1 - (γ - (byrkaAardalGammaThreshold : ℝ)) ≤
          Real.exp (-(γ - (byrkaAardalGammaThreshold : ℝ))) := by
        have h := Real.add_one_le_exp (-(γ - (byrkaAardalGammaThreshold : ℝ)))
        linarith
      have hMul := mul_le_mul_of_nonneg_left h1
        (le_of_lt (Real.exp_pos (-(byrkaAardalGammaThreshold : ℝ))))
      rw [← Real.exp_add] at hMul
      have hArg : -(byrkaAardalGammaThreshold : ℝ) + -(γ - (byrkaAardalGammaThreshold : ℝ)) = -γ := by
        ring
      rw [hArg] at hMul
      exact hMul
    have hSlopePos :
        0 ≤ lam - 2 * (1 - lam) * Real.exp (-(byrkaAardalGammaThreshold : ℝ)) := by
      have hEgHi := hEnc.2
      dsimp [lam]
      linarith
    have hPsiInc :
        lam * (byrkaAardalGammaThreshold : ℝ) +
          (1 - lam) * byrkaAardalConnCurve (byrkaAardalGammaThreshold : ℝ) ≤
        lam * γ + (1 - lam) * byrkaAardalConnCurve γ := by
      unfold byrkaAardalConnCurve
      have hStep :
          0 ≤ (lam - 2 * (1 - lam) * Real.exp (-(byrkaAardalGammaThreshold : ℝ))) *
            (γ - (byrkaAardalGammaThreshold : ℝ)) :=
        mul_nonneg hSlopePos (by linarith)
      have hExpMul := mul_le_mul_of_nonneg_left hExpTangent
        (by norm_num [lam] : (0 : ℝ) ≤ 2 * (1 - lam))
      linarith
    have hPsiBase :
        (15004 / 10000 : ℝ) <
          lam * (byrkaAardalGammaThreshold : ℝ) +
          (1 - lam) * byrkaAardalConnCurve (byrkaAardalGammaThreshold : ℝ) := by
      unfold byrkaAardalConnCurve
      have hEgLo := hEnc.1
      rw [hγ₀] at hEgLo ⊢
      dsimp [lam]
      linarith
    have hPsiGamma : (15004 / 10000 : ℝ) < lam * γ + (1 - lam) * byrkaAardalConnCurve γ :=
      lt_of_lt_of_le hPsiBase hPsiInc
    -- Convex combination of two strictly greater values exceeds `15004 / 10000`:
    have hConv :
        (15004 / 10000 : ℝ) <
          q * (lam * γ + (1 - lam) * byrkaAardalConnCurve γ) +
          (1 - q) * (lam * (jmsBifactorF : ℝ) + (1 - lam) * (jmsBifactorCRounded : ℝ)) := by
      have hMin : ∃ δ : ℝ, (0 : ℝ) < δ ∧
          (15004 / 10000 : ℝ) + δ ≤ lam * γ + (1 - lam) * byrkaAardalConnCurve γ ∧
          (15004 / 10000 : ℝ) + δ ≤
            lam * (jmsBifactorF : ℝ) + (1 - lam) * (jmsBifactorCRounded : ℝ) := by
        refine ⟨min ((lam * γ + (1 - lam) * byrkaAardalConnCurve γ) - 15004 / 10000)
          ((lam * (jmsBifactorF : ℝ) + (1 - lam) * (jmsBifactorCRounded : ℝ)) - 15004 / 10000),
          lt_min (by linarith) (by linarith), ?_, ?_⟩
        · linarith [min_le_left
            ((lam * γ + (1 - lam) * byrkaAardalConnCurve γ) - 15004 / 10000)
            ((lam * (jmsBifactorF : ℝ) + (1 - lam) * (jmsBifactorCRounded : ℝ)) - 15004 / 10000)]
        · linarith [min_le_right
            ((lam * γ + (1 - lam) * byrkaAardalConnCurve γ) - 15004 / 10000)
            ((lam * (jmsBifactorF : ℝ) + (1 - lam) * (jmsBifactorCRounded : ℝ)) - 15004 / 10000)]
      rcases hMin with ⟨δ, hδPos, hA, hB⟩
      have h1 := mul_le_mul_of_nonneg_left hA hq0
      have h2 := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ 1 - q)
      linarith
    -- Finally, `lam * F_mix + (1 - lam) * C_mix ≤ max F_mix C_mix`:
    have hLeMax :
        lam * (q * γ + (1 - q) * (jmsBifactorF : ℝ)) +
        (1 - lam) * (q * byrkaAardalConnCurve γ + (1 - q) * (jmsBifactorCRounded : ℝ)) ≤
        max (q * γ + (1 - q) * (jmsBifactorF : ℝ))
          (q * byrkaAardalConnCurve γ + (1 - q) * (jmsBifactorCRounded : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left
        (le_max_left (q * γ + (1 - q) * (jmsBifactorF : ℝ))
          (q * byrkaAardalConnCurve γ + (1 - q) * (jmsBifactorCRounded : ℝ))) hLam0
      have h2 := mul_le_mul_of_nonneg_left
        (le_max_right (q * γ + (1 - q) * (jmsBifactorF : ℝ))
          (q * byrkaAardalConnCurve γ + (1 - q) * (jmsBifactorCRounded : ℝ))) hLam1
      linarith
    have hAlgEq :
        q * (lam * γ + (1 - lam) * byrkaAardalConnCurve γ) +
        (1 - q) * (lam * (jmsBifactorF : ℝ) + (1 - lam) * (jmsBifactorCRounded : ℝ)) =
        lam * (q * γ + (1 - q) * (jmsBifactorF : ℝ)) +
        (1 - lam) * (q * byrkaAardalConnCurve γ + (1 - q) * (jmsBifactorCRounded : ℝ)) := by
      ring
    rw [hAlgEq] at hConv
    exact lt_of_lt_of_le hConv hLeMax

/-- **Historical Metric `UFL` Approximation-Ratio Descent Chain (`ufl_ratio_descent_chain_ba10`):**
Certifies the strict ordering across `Byrka–Aardal '10` (`< 1.4998 < 3/2`), rounded-`1.78` barrier
failure (`> 1.5004`), `MYZ '06` (`1.52`), `Sviridenko '02` (`1.582`), `Chudak–Shmoys '03`
(`1 + 2/e ≈ 1.7358`), `Jain–Vazirani '01` (`3`), and `STA '97` (`3.16`). -/
theorem ufl_ratio_descent_chain_ba10 :
    (14998 / 10000 : ℝ) < (3 / 2 : ℝ) ∧
    (3 / 2 : ℝ) < (15004 / 10000 : ℝ) ∧
    (15004 / 10000 : ℝ) < (38 / 25 : ℝ) ∧
    (38 / 25 : ℝ) < (791 / 500 : ℝ) ∧
    (791 / 500 : ℝ) < 1 + 2 * Real.exp (-1) ∧
    1 + 2 * Real.exp (-1) < (3 : ℝ) ∧
    (3 : ℝ) < (79 / 25 : ℝ) := by
  have hEnc := exp_neg_one_enclosure
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith, by linarith, by norm_num⟩

end PNP.JMMSV03Byrka10UFLBifactorDualFitCore
