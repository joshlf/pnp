/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elicitation Complexity Hierarchy, `(VaR_α, ES_α)` Joint Elicitability, and `U`-Calibration

This module formalizes four foundational results in property elicitation, higher-order risk
measure scoring, finite-property geometry, and calibration-to-swap-regret theory:

1. **`Fissler–Ziegel '16` Joint Elicitability of `(VaR_α, ES_α)` & Mandatory `N1` Positivity Guard
   (`Section 1`):**
   - Formalizes Tobias Fissler and Johanna F. Ziegel, *"Higher order elicitability and Osband's
     principle"*, *Annals of Statistics* 44(4):1680–1707 (2016), `doi:10.1214/16-aos1439`,
     **strictly scoped to `(VaR_α, ES_α)`** (deducting `(mean, variance)` which is already
     mechanized in `google-deepmind/formal-papers`).
   - Proves the Rockafellar–Uryasev quantile optimality theorem (`ruObj_minimized_at_VaR`,
     `ruObj_strict_min_of_strictVaR`), Osband's convex-level-sets principle
     (`osband_convex_level_sets`), and the **non-elicitability of `ES_{1/2}` alone**
     (`fisslerZiegel16_osband_es_non_elicitable`) via exact discrete distributions `P₁, P₂` with
     `ES_{1/2}(P₁) = 6 = ES_{1/2}(P₂)` whose `1/2`-mixture `M` has `VaR_{1/2}(M) = 5` and
     `ES_{1/2}(M) = 27 / 4 ≠ 6`.
   - Proves exact algebraic decomposition (`expFzScore_sub_truth`) and **strict joint consistency**
     of the exact rational score `S_FZ(v, e; y) = (v + (1 - α)⁻¹ max(y - v, 0) - e) / e² - 1 / e`
     (at `α = 1/2`: `(v + 2 max(y - v, 0) - e) / e² - 1 / e`, unique minimum **`-4 / 27`** at
     **`(5, 27 / 4)`**) under the **mandatory `N1` positivity guard `e > 0` and `ES > 0`**
     (`fisslerZiegel16_joint_strict_consistency`).
   - Proves necessity of the `N1` positivity guard (`fzScore_n1_positivity_guard_necessary`):
     without `ES > 0`, on point mass `δ_{-2}` (`ES = -2 < 0`), misreport `(v, e) = (-2, 1)` gives
     `S_FZ(-2, 1; -2) = -4 < 1 / 2 = S_FZ(-2, -2; -2)` (and in general every `e* < 0` flips the
     quadratic slack to negative, turning truth into a strict maximum).

2. **`Lambert–Pennock–Shoham '08` Power Diagrams & `4`-Cell Convex Pinwheel Counterexample
   (`Section 2`):**
   - Formalizes Nicolas S. Lambert, David M. Pennock, and Yoav Shoham, *"Eliciting properties of
     probability distributions"*, *EC '08*, pp. 129–138 (2008), `doi:10.1145/1386790.1386813`.
   - Proves that every affine scoring rule (power diagram) induces convex cells
     (`lps08_power_diagram_cells_convex`), and constructs an explicit `4`-cell convex partition
     `pinwheelCell` covering the `2`-simplex `Δ₂` whose cells are all convex with nonempty
     interiors yet **cannot be realized by any affine scoring rule / power diagram**
     (`lps08_pinwheel_not_power_diagram`), witnessed directly at **`(5 / 8, 1 / 4) ∈ C₁ ∩ C₂ \ C₀`**
     where affineness along `y = 1 / 4` forces `f₀(5/8, 1/4) = f₁(5/8, 1/4) = f₂(5/8, 1/4)` and
     collapses `f₀ ≡ f₂`.

3. **`Frongillo–Kash '21` Elicitation Complexity Lower Bound `elic(max_i E[X_i]) = d`
   (`Section 3`):**
   - Formalizes Rafael Frongillo and Ian A. Kash, *"Elicitation complexity of statistical
     properties"*, *Biometrika* 108(4):857–879 (2021), `doi:10.1093/biomet/asaa093`.
   - Proves the `d`-dimensional upper bound (`fk21_maxMean_elic_le_d`, via squared Euclidean loss
     and `max_i r_i`), the convex-level-set single-facet geometric obstruction
     (`fk21_convex_const_max_in_single_facet`), and the exact **identification / elicitation
     complexity lower bound `d ≤ k`** (`fk21_maxMean_ident_complexity_ge_d`) for all `d ≥ 1` via
     barycentric simplex parameterization around `0` and `Module.finrank` rank-nullity, yielding
     `elic(max_i E[X_i]) = d` (`fk21_maxMean_elic_eq_d`).

4. **`Kleinberg–Paes Leme–Schneider–Teng '23` `U`-Calibration — Direct Discharge of `atlas-lean`
   `WantedExt/ComputerScience/BestResponseCalibrationWanted.lean` (`Section 4`):**
   - Formalizes Robert Kleinberg, Renato Paes Leme, Jon Schneider, and Yifeng Teng,
     *"U-Calibration: Forecasting for an Unknown Agent"*, *COLT '23*, PMLR 195:5143–5145 (2023),
     `https://proceedings.mlr.press/v195/kleinberg23a.html` (Theorem 12).
   - Directly discharges the open `theorem_wanted`
     `swapRegret_bestResponse_le_two_mul_calibrationError` from `facebookresearch/atlas-lean`
     (`WantedExt/ComputerScience/BestResponseCalibrationWanted.lean`) under the exact
     `MathlibExt.GameTheory.Regret` `swapRegret` definition, alongside the `[-1, 1]` rescaled
     factor-`4` bound (`uCalibration_swapRegret_le_four_mul_calErr_negOne_one`), exact tightness
     witness **`swapRegret = 4 = 2 · calErr`** (`kplst23_tightness_swapRegret_eq_four`), and
     **`u ∈ [0, 1]` necessity witness** (`kplst23_u_bounds_necessary`, `swapRegret = 8 > 4`).

## Prior-Art Attribution & Scope Deduction

- Credits `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Statistics/Estimation/Elicitability/Defs.lean` and `Measure.lean`), which mechanizes
  Osband's non-elicitability of variance and Fissler–Ziegel joint elicitability of
  `(mean, variance)`. Our `Fissler–Ziegel '16` development deducts `(mean, variance)` and focuses
  strictly on `(VaR_α, ES_α)` with the exact rational score and `N1` positivity guard.
- Credits `https://github.com/facebookresearch/atlas-lean` (`MathlibExt/GameTheory/Regret.lean`
  for `swapRegret`/`expectedLoss`; `WantedExt/ComputerScience/BestResponseCalibrationWanted.lean`
  whose open `theorem_wanted` is directly discharged in Section 4; and
  `BayesianTruthSerum.lean` / `CorrelatedAgreement.lean`, whose `Prelec '04` BTS is excluded).
- Credits `https://github.com/cslib-community/cslib-frontier` for adjacent game-theoretic modules;
  no overlap with `(VaR_α, ES_α)`, power diagrams, `elic(max_i E[X_i]) = d`, or `U`-calibration.
-/

open scoped BigOperators

namespace PNP.ElicitationComplexityHierarchyCore

/-! ## Section 1: `Fissler–Ziegel '16` `(VaR_α, ES_α)`, Osband Refutation, and `N1` Guard -/

/-- A finite discrete probability distribution on `ℝ` with `m` weighted atoms. -/
structure FinRealDist (m : ℕ) where
  -- Support atoms `y : Fin m → ℝ`.
  y : Fin m → ℝ
  -- Probability weights `w : Fin m → ℝ`.
  w : Fin m → ℝ
  -- Every weight is nonnegative.
  nonneg : ∀ i, 0 ≤ w i
  -- Weights sum to `1`.
  sum_one : ∑ i : Fin m, w i = 1

/-- Expectation `E_D[g(Y)] = ∑_i w_i g(y_i)` under a finite discrete distribution `D`. -/
def finExpect {m : ℕ} (D : FinRealDist m) (g : ℝ → ℝ) : ℝ :=
  ∑ i : Fin m, D.w i * g (D.y i)

/-- Convex mixture `λ D₁ + (1 - λ) D₂` of two finite discrete real distributions. -/
def mixFinRealDist {m₁ m₂ : ℕ} (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (D₁ : FinRealDist m₁) (D₂ : FinRealDist m₂) : FinRealDist (m₁ + m₂) where
  y i := if h : i.val < m₁ then D₁.y ⟨i.val, h⟩ else D₂.y ⟨i.val - m₁, by omega⟩
  w i := if h : i.val < m₁ then lam * D₁.w ⟨i.val, h⟩
         else (1 - lam) * D₂.w ⟨i.val - m₁, by omega⟩
  nonneg i := by
    split_ifs with h
    · exact mul_nonneg hlam0 (D₁.nonneg _)
    · exact mul_nonneg (by linarith) (D₂.nonneg _)
  sum_one := by
    rw [Fin.sum_univ_add]
    have h1 :
        (∑ i : Fin m₁,
            if h : (Fin.castAdd m₂ i).val < m₁ then lam * D₁.w ⟨(Fin.castAdd m₂ i).val, h⟩
            else (1 - lam) * D₂.w ⟨(Fin.castAdd m₂ i).val - m₁, by omega⟩) = lam := by
      have hpt : ∀ i : Fin m₁,
          (if h : (Fin.castAdd m₂ i).val < m₁ then lam * D₁.w ⟨(Fin.castAdd m₂ i).val, h⟩
           else (1 - lam) * D₂.w ⟨(Fin.castAdd m₂ i).val - m₁, by omega⟩) = lam * D₁.w i := by
        intro i; simp
      simp_rw [hpt, ← Finset.mul_sum, D₁.sum_one, mul_one]
    have h2 :
        (∑ j : Fin m₂,
            if h : (Fin.natAdd m₁ j).val < m₁ then lam * D₁.w ⟨(Fin.natAdd m₁ j).val, h⟩
            else (1 - lam) * D₂.w ⟨(Fin.natAdd m₁ j).val - m₁, by omega⟩) = 1 - lam := by
      have hpt : ∀ j : Fin m₂,
          (if h : (Fin.natAdd m₁ j).val < m₁ then lam * D₁.w ⟨(Fin.natAdd m₁ j).val, h⟩
           else (1 - lam) * D₂.w ⟨(Fin.natAdd m₁ j).val - m₁, by omega⟩) =
            (1 - lam) * D₂.w j := by
        intro j; simp
      simp_rw [hpt, ← Finset.mul_sum, D₂.sum_one, mul_one]
    rw [h1, h2]
    ring

/-- Expectation under a convex mixture `mixFinRealDist` is the convex combination of expectations. -/
theorem finExpect_mix {m₁ m₂ : ℕ} (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (D₁ : FinRealDist m₁) (D₂ : FinRealDist m₂) (g : ℝ → ℝ) :
    finExpect (mixFinRealDist lam hlam0 hlam1 D₁ D₂) g =
      lam * finExpect D₁ g + (1 - lam) * finExpect D₂ g := by
  unfold finExpect mixFinRealDist
  dsimp only
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]

/-- **Osband's Convex-Level-Sets Principle (`osband_convex_level_sets`):**
if a scoring function `S : ℝ → ℝ → ℝ` strictly elicits value `t` for both `D₁` and `D₂`
(`∀ r ≠ t, E_{D_i}[S(t, Y)] < E_{D_i}[S(r, Y)]`), then `S` strictly elicits the same value `t`
for every convex mixture `λ D₁ + (1 - λ) D₂` (`λ ∈ (0, 1)`). -/
theorem osband_convex_level_sets {m₁ m₂ : ℕ} (S : ℝ → ℝ → ℝ) (t : ℝ)
    (D₁ : FinRealDist m₁) (D₂ : FinRealDist m₂) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (h₁ : ∀ r, r ≠ t → finExpect D₁ (S t) < finExpect D₁ (S r))
    (h₂ : ∀ r, r ≠ t → finExpect D₂ (S t) < finExpect D₂ (S r)) :
    ∀ r, r ≠ t →
      finExpect (mixFinRealDist lam (le_of_lt hlam0) (le_of_lt hlam1) D₁ D₂) (S t) <
        finExpect (mixFinRealDist lam (le_of_lt hlam0) (le_of_lt hlam1) D₁ D₂) (S r) := by
  intro r hr
  rw [finExpect_mix, finExpect_mix]
  have hlt1 := mul_lt_mul_of_pos_left (h₁ r hr) hlam0
  have hlt2 := mul_lt_mul_of_pos_left (h₂ r hr) (by linarith : 0 < 1 - lam)
  linarith

/-- Rockafellar–Uryasev objective `Φ_α(D, v) = v + (1 - α)⁻¹ E_D[max(Y - v, 0)]` whose minimum
over `v ∈ ℝ` equals Expected Shortfall `ES_α(D)` and is attained at `VaR_α(D)`. -/
noncomputable def ruObj (α : ℝ) {m : ℕ} (D : FinRealDist m) (v : ℝ) : ℝ :=
  v + (1 - α)⁻¹ * finExpect D (fun y => max (y - v) 0)

/-- Quantile predicate `IsVaR α D v*`: `P(Y < v*) ≤ α ≤ P(Y ≤ v*)`. -/
def IsVaR (α : ℝ) {m : ℕ} (D : FinRealDist m) (v : ℝ) : Prop :=
  open scoped Classical in
  (∑ i ∈ Finset.univ.filter (fun i : Fin m => D.y i < v), D.w i) ≤ α ∧
    α ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin m => D.y i ≤ v), D.w i)

/-- Strict unique quantile predicate `IsStrictVaR α D v*`: `P(Y < v*) < α < P(Y ≤ v*)`. -/
def IsStrictVaR (α : ℝ) {m : ℕ} (D : FinRealDist m) (v : ℝ) : Prop :=
  open scoped Classical in
  (∑ i ∈ Finset.univ.filter (fun i : Fin m => D.y i < v), D.w i) < α ∧
    α < (∑ i ∈ Finset.univ.filter (fun i : Fin m => D.y i ≤ v), D.w i)

/-- **Rockafellar–Uryasev Quantile Optimality (`ruObj_minimized_at_VaR`):**
for any `α < 1`, any `D : FinRealDist m`, and any `α`-quantile `v*` (`IsVaR α D v*`),
`ruObj α D v* ≤ ruObj α D v` for all `v ∈ ℝ`. -/
theorem ruObj_minimized_at_VaR {α : ℝ} (hα : α < 1) {m : ℕ} (D : FinRealDist m)
    {vstar : ℝ} (hvar : IsVaR α D vstar) (v : ℝ) :
    ruObj α D vstar ≤ ruObj α D v := by
  classical
  have h1mα : 0 < 1 - α := by linarith
  have hinv_pos : 0 < (1 - α)⁻¹ := inv_pos.mpr h1mα
  unfold ruObj finExpect
  rcases le_or_gt vstar v with hge | hlt
  · have hpoint : ∀ i : Fin m,
        D.w i * max (D.y i - v) 0 - D.w i * max (D.y i - vstar) 0 ≥
          -(v - vstar) * (if vstar < D.y i then D.w i else 0) := by
      intro i
      by_cases hgt : vstar < D.y i
      · simp only [hgt, ↓reduceIte]
        have hdiff : max (D.y i - v) 0 - max (D.y i - vstar) 0 ≥ -(v - vstar) := by
          rw [max_eq_left (by linarith : 0 ≤ D.y i - vstar)]
          have : D.y i - v ≤ max (D.y i - v) 0 := le_max_left _ _
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (D.nonneg i)
        linarith
      · simp only [hgt, ↓reduceIte, mul_zero]
        have hle1 : D.y i - vstar ≤ 0 := by linarith [not_lt.mp hgt]
        have hle2 : D.y i - v ≤ 0 := by linarith
        rw [max_eq_right hle1, max_eq_right hle2]
        linarith
    have hsum_ge :
        ∑ i : Fin m, (D.w i * max (D.y i - v) 0 - D.w i * max (D.y i - vstar) 0) ≥
          -(v - vstar) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i := by
      have hite :
          (∑ i : Fin m, -(v - vstar) * (if vstar < D.y i then D.w i else 0)) =
            -(v - vstar) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i := by
        rw [← Finset.mul_sum, Finset.sum_filter]
      rw [← hite]
      exact Finset.sum_le_sum fun i _ => hpoint i
    have hcompl :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => D.y i ≤ vstar), D.w i) = 1 := by
      have hfilt :
          Finset.univ.filter (fun i : Fin m => vstar < D.y i) =
            Finset.univ.filter (fun i : Fin m => ¬ (D.y i ≤ vstar)) :=
        Finset.filter_congr fun i _ => not_le.symm
      rw [hfilt, add_comm, Finset.sum_filter_add_sum_filter_not, D.sum_one]
    have hgt_le : ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i ≤ 1 - α := by
      linarith [hvar.2]
    have hdiff_sum :
        (∑ i : Fin m, D.w i * max (D.y i - v) 0) -
          (∑ i : Fin m, D.w i * max (D.y i - vstar) 0) ≥ -(v - vstar) * (1 - α) := by
      rw [← Finset.sum_sub_distrib]
      have hmul : -(v - vstar) * (1 - α) ≤
          -(v - vstar) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i := by
        nlinarith
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hdiff_sum (le_of_lt hinv_pos)
    have hcancel : (1 - α)⁻¹ * (-(v - vstar) * (1 - α)) = -(v - vstar) := by
      field_simp [ne_of_gt h1mα]
    rw [hcancel] at hscaled
    linarith
  · have hpoint : ∀ i : Fin m,
        D.w i * max (D.y i - v) 0 - D.w i * max (D.y i - vstar) 0 ≥
          (vstar - v) * (if vstar ≤ D.y i then D.w i else 0) := by
      intro i
      by_cases hgei : vstar ≤ D.y i
      · simp only [hgei, ↓reduceIte]
        rw [max_eq_left (by linarith : 0 ≤ D.y i - vstar),
          max_eq_left (by linarith : 0 ≤ D.y i - v)]
        have : D.w i * (D.y i - v) - D.w i * (D.y i - vstar) = (vstar - v) * D.w i := by ring
        linarith
      · simp only [hgei, ↓reduceIte, mul_zero]
        have hlt1 : D.y i - vstar ≤ 0 := by linarith [not_le.mp hgei]
        rw [max_eq_right hlt1, mul_zero, sub_zero]
        exact mul_nonneg (D.nonneg i) (le_max_right _ _)
    have hsum_ge :
        ∑ i : Fin m, (D.w i * max (D.y i - v) 0 - D.w i * max (D.y i - vstar) 0) ≥
          (vstar - v) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i := by
      have hite :
          (∑ i : Fin m, (vstar - v) * (if vstar ≤ D.y i then D.w i else 0)) =
            (vstar - v) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i := by
        rw [← Finset.mul_sum, Finset.sum_filter]
      rw [← hite]
      exact Finset.sum_le_sum fun i _ => hpoint i
    have hcompl :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => D.y i < vstar), D.w i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i) = 1 := by
      have hfilt :
          Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i) =
            Finset.univ.filter (fun i : Fin m => ¬ (D.y i < vstar)) :=
        Finset.filter_congr fun i _ => not_lt.symm
      rw [hfilt, Finset.sum_filter_add_sum_filter_not, D.sum_one]
    have hge_ge : 1 - α ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i := by
      linarith [hvar.1]
    have hdiff_sum :
        (∑ i : Fin m, D.w i * max (D.y i - v) 0) -
          (∑ i : Fin m, D.w i * max (D.y i - vstar) 0) ≥ (vstar - v) * (1 - α) := by
      rw [← Finset.sum_sub_distrib]
      have hmul : (vstar - v) * (1 - α) ≤
          (vstar - v) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i := by
        nlinarith
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hdiff_sum (le_of_lt hinv_pos)
    have hcancel : (1 - α)⁻¹ * ((vstar - v) * (1 - α)) = vstar - v := by
      field_simp [ne_of_gt h1mα]
    rw [hcancel] at hscaled
    linarith

/-- **Strict Rockafellar–Uryasev Uniqueness (`ruObj_strict_min_of_strictVaR`):**
when `v*` is a strict `α`-quantile (`P(Y < v*) < α < P(Y ≤ v*)`), `ruObj α D v* < ruObj α D v`
for every `v ≠ v*`. -/
theorem ruObj_strict_min_of_strictVaR {α : ℝ} (hα : α < 1) {m : ℕ} (D : FinRealDist m)
    {vstar : ℝ} (hvar : IsStrictVaR α D vstar) {v : ℝ} (hne : v ≠ vstar) :
    ruObj α D vstar < ruObj α D v := by
  classical
  have h1mα : 0 < 1 - α := by linarith
  have hinv_pos : 0 < (1 - α)⁻¹ := inv_pos.mpr h1mα
  unfold ruObj finExpect
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpoint : ∀ i : Fin m,
        D.w i * max (D.y i - v) 0 - D.w i * max (D.y i - vstar) 0 ≥
          (vstar - v) * (if vstar ≤ D.y i then D.w i else 0) := by
      intro i
      by_cases hgei : vstar ≤ D.y i
      · simp only [hgei, ↓reduceIte]
        rw [max_eq_left (by linarith : 0 ≤ D.y i - vstar),
          max_eq_left (by linarith : 0 ≤ D.y i - v)]
        have : D.w i * (D.y i - v) - D.w i * (D.y i - vstar) = (vstar - v) * D.w i := by ring
        linarith
      · simp only [hgei, ↓reduceIte, mul_zero]
        have hlt1 : D.y i - vstar ≤ 0 := by linarith [not_le.mp hgei]
        rw [max_eq_right hlt1, mul_zero, sub_zero]
        exact mul_nonneg (D.nonneg i) (le_max_right _ _)
    have hsum_ge :
        ∑ i : Fin m, (D.w i * max (D.y i - v) 0 - D.w i * max (D.y i - vstar) 0) ≥
          (vstar - v) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i := by
      have hite :
          (∑ i : Fin m, (vstar - v) * (if vstar ≤ D.y i then D.w i else 0)) =
            (vstar - v) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i := by
        rw [← Finset.mul_sum, Finset.sum_filter]
      rw [← hite]
      exact Finset.sum_le_sum fun i _ => hpoint i
    have hcompl :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => D.y i < vstar), D.w i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i) = 1 := by
      have hfilt :
          Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i) =
            Finset.univ.filter (fun i : Fin m => ¬ (D.y i < vstar)) :=
        Finset.filter_congr fun i _ => not_lt.symm
      rw [hfilt, Finset.sum_filter_add_sum_filter_not, D.sum_one]
    have hge_gt : 1 - α < ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i := by
      linarith [hvar.1]
    have hdiff_sum :
        (vstar - v) * (1 - α) <
          (∑ i : Fin m, D.w i * max (D.y i - v) 0) -
            (∑ i : Fin m, D.w i * max (D.y i - vstar) 0) := by
      rw [← Finset.sum_sub_distrib]
      have hmul : (vstar - v) * (1 - α) <
          (vstar - v) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar ≤ D.y i), D.w i :=
        mul_lt_mul_of_pos_left hge_gt (by linarith)
      linarith
    have hscaled := mul_lt_mul_of_pos_left hdiff_sum hinv_pos
    have hcancel : (1 - α)⁻¹ * ((vstar - v) * (1 - α)) = vstar - v := by
      field_simp [ne_of_gt h1mα]
    rw [hcancel] at hscaled
    linarith
  · have hpoint : ∀ i : Fin m,
        D.w i * max (D.y i - v) 0 - D.w i * max (D.y i - vstar) 0 ≥
          -(v - vstar) * (if vstar < D.y i then D.w i else 0) := by
      intro i
      by_cases hgt' : vstar < D.y i
      · simp only [hgt', ↓reduceIte]
        have hdiff : max (D.y i - v) 0 - max (D.y i - vstar) 0 ≥ -(v - vstar) := by
          rw [max_eq_left (by linarith : 0 ≤ D.y i - vstar)]
          have : D.y i - v ≤ max (D.y i - v) 0 := le_max_left _ _
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (D.nonneg i)
        linarith
      · simp only [hgt', ↓reduceIte, mul_zero]
        have hle1 : D.y i - vstar ≤ 0 := by linarith [not_lt.mp hgt']
        have hle2 : D.y i - v ≤ 0 := by linarith
        rw [max_eq_right hle1, max_eq_right hle2]
        linarith
    have hsum_ge :
        ∑ i : Fin m, (D.w i * max (D.y i - v) 0 - D.w i * max (D.y i - vstar) 0) ≥
          -(v - vstar) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i := by
      have hite :
          (∑ i : Fin m, -(v - vstar) * (if vstar < D.y i then D.w i else 0)) =
            -(v - vstar) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i := by
        rw [← Finset.mul_sum, Finset.sum_filter]
      rw [← hite]
      exact Finset.sum_le_sum fun i _ => hpoint i
    have hcompl :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => D.y i ≤ vstar), D.w i) = 1 := by
      have hfilt :
          Finset.univ.filter (fun i : Fin m => vstar < D.y i) =
            Finset.univ.filter (fun i : Fin m => ¬ (D.y i ≤ vstar)) :=
        Finset.filter_congr fun i _ => not_le.symm
      rw [hfilt, add_comm, Finset.sum_filter_add_sum_filter_not, D.sum_one]
    have hgt_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i < 1 - α := by
      linarith [hvar.2]
    have hdiff_sum :
        -(v - vstar) * (1 - α) <
          (∑ i : Fin m, D.w i * max (D.y i - v) 0) -
            (∑ i : Fin m, D.w i * max (D.y i - vstar) 0) := by
      rw [← Finset.sum_sub_distrib]
      have hmul : -(v - vstar) * (1 - α) <
          -(v - vstar) * ∑ i ∈ Finset.univ.filter (fun i : Fin m => vstar < D.y i), D.w i := by
        nlinarith
      linarith
    have hscaled := mul_lt_mul_of_pos_left hdiff_sum hinv_pos
    have hcancel : (1 - α)⁻¹ * (-(v - vstar) * (1 - α)) = -(v - vstar) := by
      field_simp [ne_of_gt h1mα]
    rw [hcancel] at hscaled
    linarith

/-- Exact rational `Fissler–Ziegel '16` joint scoring function for `(VaR_α, ES_α)`:
`S_FZ(v, e; y) = (v + (1 - α)⁻¹ max(y - v, 0) - e) / e² - 1 / e`. -/
noncomputable def fzScore (α v e y : ℝ) : ℝ :=
  (v + (1 - α)⁻¹ * max (y - v) 0 - e) / e ^ 2 - 1 / e

/-- Specialized `α = 1 / 2` Fissler–Ziegel score:
`S_FZ(v, e; y) = (v + 2 max(y - v, 0) - e) / e² - 1 / e`. -/
noncomputable def fzScoreHalf (v e y : ℝ) : ℝ :=
  (v + 2 * max (y - v) 0 - e) / e ^ 2 - 1 / e

/-- At `α = 1 / 2`, `fzScore (1 / 2)` equals `fzScoreHalf` identically. -/
theorem fzScore_half_eq (v e y : ℝ) : fzScore (1 / 2) v e y = fzScoreHalf v e y := by
  unfold fzScore fzScoreHalf
  norm_num

/-- Expected `Fissler–Ziegel` score equals `(ruObj α D v - 2 e) / e²` for every `e ≠ 0`. -/
theorem finExpect_fzScore_eq {α : ℝ} {m : ℕ} (D : FinRealDist m) (v : ℝ) {e : ℝ} (he : e ≠ 0) :
    finExpect D (fzScore α v e) = (ruObj α D v - 2 * e) / e ^ 2 := by
  unfold ruObj finExpect fzScore
  generalize (1 - α)⁻¹ = c
  have hsplit :
      (∑ i : Fin m,
          D.w i * ((v + c * max (D.y i - v) 0 - e) / e ^ 2 - 1 / e)) =
        (∑ i : Fin m,
          (D.w i * ((v - 2 * e) / e ^ 2) +
            (c / e ^ 2) * (D.w i * max (D.y i - v) 0))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [he]
    ring
  rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, D.sum_one, one_mul]
  field_simp [he]
  ring

/-- **Exact `Fissler–Ziegel '16` Regret Decomposition Identity (`expFzScore_sub_truth`):**
letting `e* = ruObj α D v*`, for every nonzero `e, e* ≠ 0`:
`E_D[S_FZ(v, e; Y)] - E_D[S_FZ(v*, e*; Y)] = (ruObj α D v - e*) / e² + (e - e*)² / (e² e*)`,
and `E_D[S_FZ(v*, e*; Y)] = -1 / e*`. -/
theorem expFzScore_sub_truth {α : ℝ} {m : ℕ} (D : FinRealDist m) (vstar v : ℝ)
    {e : ℝ} (he : e ≠ 0) (hestar : ruObj α D vstar ≠ 0) :
    finExpect D (fzScore α vstar (ruObj α D vstar)) = -1 / ruObj α D vstar ∧
    finExpect D (fzScore α v e) - finExpect D (fzScore α vstar (ruObj α D vstar)) =
      (ruObj α D v - ruObj α D vstar) / e ^ 2 +
        (e - ruObj α D vstar) ^ 2 / (e ^ 2 * ruObj α D vstar) := by
  rw [finExpect_fzScore_eq D v he, finExpect_fzScore_eq D vstar hestar]
  constructor
  · field_simp [hestar]; ring
  · field_simp [he, hestar]; ring

/-- **`Fissler–Ziegel '16` Joint Strict Consistency of `(VaR_α, ES_α)` with Mandatory `N1`
Positivity Guard (`fisslerZiegel16_joint_strict_consistency`, `doi:10.1214/16-aos1439`):**
under the **mandatory `N1` guard `0 < e` and `0 < ES_α(D)`**, `(v*, e*)` minimizes
`E_D[S_FZ(v, e; Y)]`, and whenever `v*` is a strict `α`-quantile, `(v*, e*)` is the **UNIQUE**
strict minimizer over all `v ∈ ℝ, e > 0`. -/
theorem fisslerZiegel16_joint_strict_consistency {α : ℝ} (hα : α < 1) {m : ℕ} (D : FinRealDist m)
    {vstar : ℝ} (hvar : IsVaR α D vstar) (hESpos : 0 < ruObj α D vstar) :
    (∀ v e : ℝ, 0 < e →
      finExpect D (fzScore α vstar (ruObj α D vstar)) ≤ finExpect D (fzScore α v e)) ∧
    (IsStrictVaR α D vstar → ∀ v e : ℝ, 0 < e → (v ≠ vstar ∨ e ≠ ruObj α D vstar) →
      finExpect D (fzScore α vstar (ruObj α D vstar)) < finExpect D (fzScore α v e)) := by
  refine ⟨?_, ?_⟩
  · intro v e he
    have hdec := (expFzScore_sub_truth D vstar v (ne_of_gt he) (ne_of_gt hESpos)).2
    have hru := ruObj_minimized_at_VaR hα D hvar v
    have ht1 : 0 ≤ (ruObj α D v - ruObj α D vstar) / e ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg e)
    have ht2 : 0 ≤ (e - ruObj α D vstar) ^ 2 / (e ^ 2 * ruObj α D vstar) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg e) (le_of_lt hESpos))
    linarith
  · intro hstrict v e he hne
    have hdec := (expFzScore_sub_truth D vstar v (ne_of_gt he) (ne_of_gt hESpos)).2
    have hru_le := ruObj_minimized_at_VaR hα D hvar v
    have he2_pos : 0 < e ^ 2 := sq_pos_of_pos he
    have hden_pos : 0 < e ^ 2 * ruObj α D vstar := mul_pos he2_pos hESpos
    rcases hne with hvne | hene
    · have hru_lt := ruObj_strict_min_of_strictVaR hα D hstrict hvne
      have ht1 : 0 < (ruObj α D v - ruObj α D vstar) / e ^ 2 :=
        div_pos (by linarith) he2_pos
      have ht2 : 0 ≤ (e - ruObj α D vstar) ^ 2 / (e ^ 2 * ruObj α D vstar) :=
        div_nonneg (sq_nonneg _) (le_of_lt hden_pos)
      linarith
    · have ht1 : 0 ≤ (ruObj α D v - ruObj α D vstar) / e ^ 2 :=
        div_nonneg (by linarith) (le_of_lt he2_pos)
      have hsq_pos : 0 < (e - ruObj α D vstar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hene)
      have ht2 : 0 < (e - ruObj α D vstar) ^ 2 / (e ^ 2 * ruObj α D vstar) :=
        div_pos hsq_pos hden_pos
      linarith

/-- Witness distribution `P₁ = (1/2) δ_5 + (1/2) δ_6` (`ES_{1/2}(P₁) = 6`). -/
noncomputable def fzWitnessP1 : FinRealDist 2 where
  y i := if i = 0 then 5 else 6
  w _ := (1 : ℝ) / 2
  nonneg _ := by norm_num
  sum_one := by simp

/-- Witness distribution `P₂ = (1/2) δ_1 + (1/4) δ_2 + (1/4) δ_10` (`ES_{1/2}(P₂) = 6`). -/
noncomputable def fzWitnessP2 : FinRealDist 3 where
  y i := if i = 0 then 1 else if i = 1 then 2 else 10
  w i := if i = 0 then (1 : ℝ) / 2 else 1 / 4
  nonneg i := by fin_cases i <;> norm_num
  sum_one := by simp [Fin.sum_univ_three]; norm_num

/-- Equal mixture `M = (1/2) P₁ + (1/2) P₂` (`VaR_{1/2}(M) = 5`, `ES_{1/2}(M) = 27 / 4`). -/
noncomputable def fzWitnessMix : FinRealDist 5 :=
  mixFinRealDist (1 / 2) (by norm_num) (by norm_num) fzWitnessP1 fzWitnessP2

/-- **`Fissler–Ziegel '16` Osband Refutation for `ES_{1/2}` & Exact `(5, 27 / 4)` Score Witness
(`fisslerZiegel16_osband_es_non_elicitable`):**
1. `ES_{1/2}(P₁) = 6 = ES_{1/2}(P₂)`, while their `1/2`-mixture `M` has strict quantile
   `VaR_{1/2}(M) = 5` and `ES_{1/2}(M) = 27 / 4 ≠ 6`;
2. Therefore **NO scoring function `S : ℝ → ℝ → ℝ`** can be strictly consistent for `ES_{1/2}`
   alone across `{P₁, P₂, M}`; and
3. Under the joint Fissler–Ziegel score `S_FZ(v, e; y) = (v + 2 max(y - v, 0) - e) / e² - 1 / e`
   on `e > 0`, `M` achieves its unique global minimum **`-4 / 27`** at **`(5, 27 / 4)`**. -/
theorem fisslerZiegel16_osband_es_non_elicitable :
    (IsVaR (1 / 2) fzWitnessP1 5 ∧ ruObj (1 / 2) fzWitnessP1 5 = 6) ∧
    (IsVaR (1 / 2) fzWitnessP2 2 ∧ ruObj (1 / 2) fzWitnessP2 2 = 6) ∧
    (IsStrictVaR (1 / 2) fzWitnessMix 5 ∧ ruObj (1 / 2) fzWitnessMix 5 = 27 / 4) ∧
    (¬ ∃ S : ℝ → ℝ → ℝ,
      (∀ r, r ≠ 6 → finExpect fzWitnessP1 (S 6) < finExpect fzWitnessP1 (S r)) ∧
      (∀ r, r ≠ 6 → finExpect fzWitnessP2 (S 6) < finExpect fzWitnessP2 (S r)) ∧
      (∀ r, r ≠ 27 / 4 → finExpect fzWitnessMix (S (27 / 4)) < finExpect fzWitnessMix (S r))) ∧
    (finExpect fzWitnessMix (fzScoreHalf 5 (27 / 4)) = -4 / 27 ∧
      ∀ v e : ℝ, 0 < e → (v ≠ 5 ∨ e ≠ 27 / 4) →
        finExpect fzWitnessMix (fzScoreHalf 5 (27 / 4)) <
          finExpect fzWitnessMix (fzScoreHalf v e)) := by
  classical
  have hp1_var : IsVaR (1 / 2) fzWitnessP1 5 := by
    unfold IsVaR fzWitnessP1
    simp only [Finset.sum_filter, Fin.sum_univ_two]
    norm_num
  have hp1_es : ruObj (1 / 2) fzWitnessP1 5 = 6 := by
    unfold ruObj finExpect fzWitnessP1
    simp only [Fin.sum_univ_two]
    norm_num
  have hp2_var : IsVaR (1 / 2) fzWitnessP2 2 := by
    unfold IsVaR fzWitnessP2
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    norm_num
  have hp2_es : ruObj (1 / 2) fzWitnessP2 2 = 6 := by
    unfold ruObj finExpect fzWitnessP2
    simp only [Fin.sum_univ_three]
    norm_num
  have hmix_strict : IsStrictVaR (1 / 2) fzWitnessMix 5 := by
    unfold IsStrictVaR fzWitnessMix mixFinRealDist fzWitnessP1 fzWitnessP2
    simp only [Finset.sum_filter, Fin.sum_univ_five]
    norm_num
  have hmix_var : IsVaR (1 / 2) fzWitnessMix 5 :=
    ⟨le_of_lt hmix_strict.1, le_of_lt hmix_strict.2⟩
  have hmix_es : ruObj (1 / 2) fzWitnessMix 5 = 27 / 4 := by
    unfold ruObj fzWitnessMix
    rw [finExpect_mix]
    unfold finExpect fzWitnessP1 fzWitnessP2
    simp [Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hno_elic : ¬ ∃ S : ℝ → ℝ → ℝ,
      (∀ r, r ≠ 6 → finExpect fzWitnessP1 (S 6) < finExpect fzWitnessP1 (S r)) ∧
      (∀ r, r ≠ 6 → finExpect fzWitnessP2 (S 6) < finExpect fzWitnessP2 (S r)) ∧
      (∀ r, r ≠ 27 / 4 →
        finExpect fzWitnessMix (S (27 / 4)) < finExpect fzWitnessMix (S r)) := by
    rintro ⟨S, hS1, hS2, hSM⟩
    have hmix_6 := osband_convex_level_sets S 6 fzWitnessP1 fzWitnessP2
      (lam := 1 / 2) (by norm_num) (by norm_num) hS1 hS2 (27 / 4) (by norm_num)
    have hmix_27 := hSM 6 (by norm_num)
    change finExpect fzWitnessMix (S 6) < finExpect fzWitnessMix (S (27 / 4)) at hmix_6
    linarith
  have hmin_val : finExpect fzWitnessMix (fzScoreHalf 5 (27 / 4)) = -4 / 27 := by
    have heq : fzScoreHalf 5 (27 / 4) = fzScore (1 / 2) 5 (27 / 4) := by
      funext y; exact (fzScore_half_eq 5 (27 / 4) y).symm
    rw [heq, ← hmix_es]
    have h1 := (expFzScore_sub_truth fzWitnessMix 5 5 (e := ruObj (1 / 2) fzWitnessMix 5)
      (by rw [hmix_es]; norm_num) (by rw [hmix_es]; norm_num)).1
    rw [h1, hmix_es]
    norm_num
  have hmin_strict : ∀ v e : ℝ, 0 < e → (v ≠ 5 ∨ e ≠ 27 / 4) →
      finExpect fzWitnessMix (fzScoreHalf 5 (27 / 4)) <
        finExpect fzWitnessMix (fzScoreHalf v e) := by
    intro v e he hne
    have h1 : fzScoreHalf 5 (27 / 4) = fzScore (1 / 2) 5 (27 / 4) := by
      funext y; exact (fzScore_half_eq 5 (27 / 4) y).symm
    have h2 : fzScoreHalf v e = fzScore (1 / 2) v e := by
      funext y; exact (fzScore_half_eq v e y).symm
    rw [h1, h2]
    have hcons := (fisslerZiegel16_joint_strict_consistency (by norm_num) fzWitnessMix
      hmix_var (by rw [hmix_es]; norm_num)).2 hmix_strict v e he
    rw [hmix_es] at hcons
    exact hcons hne
  exact ⟨⟨hp1_var, hp1_es⟩, ⟨hp2_var, hp2_es⟩, ⟨hmix_strict, hmix_es⟩, hno_elic,
    ⟨hmin_val, hmin_strict⟩⟩

/-- **CRITICAL MANDATORY `N1` Positivity Guard Necessity (`fzScore_n1_positivity_guard_necessary`):**
1. Concrete witness on point mass `y = -2` (true `(VaR_{1/2}, ES_{1/2}) = (-2, -2)` with `ES < 0`):
   truthful score is `S_FZ(-2, -2; -2) = 1 / 2`, whereas misreporting `e = 1` gives
   **`S_FZ(-2, 1; -2) = -4 < 1 / 2`**, strictly breaking consistency!
2. General negative-`ES` inversion: whenever `e* = ruObj α D v* < 0`, EVERY nonzero misreport
   `e ≠ e*` achieves strictly LOWER score `E_D[S_FZ(v*, e; Y)] < E_D[S_FZ(v*, e*; Y)]`. -/
theorem fzScore_n1_positivity_guard_necessary :
    (fzScoreHalf (-2) (-2) (-2) = 1 / 2 ∧
      fzScoreHalf (-2) 1 (-2) = -4 ∧
      fzScoreHalf (-2) 1 (-2) < fzScoreHalf (-2) (-2) (-2)) ∧
    (∀ {α : ℝ} {m : ℕ} (D : FinRealDist m) (vstar : ℝ),
      ruObj α D vstar < 0 →
      ∀ e : ℝ, e ≠ 0 → e ≠ ruObj α D vstar →
        finExpect D (fzScore α vstar e) <
          finExpect D (fzScore α vstar (ruObj α D vstar))) := by
  refine ⟨?_, ?_⟩
  · unfold fzScoreHalf
    norm_num
  · intro α m D vstar hESneg e he0 hene
    have hdec := (expFzScore_sub_truth D vstar vstar he0 (ne_of_lt hESneg)).2
    rw [sub_self, zero_div, zero_add] at hdec
    have hnum : 0 < (e - ruObj α D vstar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hene)
    have hden : e ^ 2 * ruObj α D vstar < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero he0) hESneg
    have hfrac : (e - ruObj α D vstar) ^ 2 / (e ^ 2 * ruObj α D vstar) < 0 :=
      div_neg_of_pos_of_neg hnum hden
    linarith

/-! ## Section 2: `Lambert–Pennock–Shoham '08` Power Diagrams & `4`-Cell Pinwheel Counterexample -/

/-- The `2`-simplex `Δ₂ = {(x, y) ∈ ℝ² : 0 ≤ x, 0 ≤ y, x + y ≤ 1}` representing distributions
`(x, y, 1 - x - y)` over `3` outcomes. -/
def Simplex2 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- An affine function `f(x, y) = a x + b y + c` on `ℝ²` (equivalently the expected score of a
fixed report over `3` outcomes). -/
structure AffineScore2 where
  -- Coefficient on `x`.
  a : ℝ
  -- Coefficient on `y`.
  b : ℝ
  -- Constant offset `c`.
  c : ℝ

/-- Evaluate an `AffineScore2` at a point `p ∈ ℝ²`. -/
def AffineScore2.eval (f : AffineScore2) (p : ℝ × ℝ) : ℝ :=
  f.a * p.1 + f.b * p.2 + f.c

/-- Closed power-diagram cell `{p ∈ Δ₂ : ∀ s, f_s(p) ≤ f_r(p)}` generated by `k` affine functions. -/
def powerDiagramCell {k : ℕ} (f : Fin k → AffineScore2) (r : Fin k) : Set (ℝ × ℝ) :=
  {p ∈ Simplex2 | ∀ s : Fin k, (f s).eval p ≤ (f r).eval p}

/-- **`LPS '08` Positive Property (`lps08_power_diagram_cells_convex`):**
every cell of a power diagram (affine scoring rule) on `Δ₂` is convex. -/
theorem lps08_power_diagram_cells_convex {k : ℕ} (f : Fin k → AffineScore2) (r : Fin k) :
    Convex ℝ (powerDiagramCell f r) := by
  intro p hp q hq u v hu hv huv
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show 0 ≤ u * p.1 + v * q.1
    exact add_nonneg (mul_nonneg hu hp.1.1) (mul_nonneg hv hq.1.1)
  · show 0 ≤ u * p.2 + v * q.2
    exact add_nonneg (mul_nonneg hu hp.1.2.1) (mul_nonneg hv hq.1.2.1)
  · show (u * p.1 + v * q.1) + (u * p.2 + v * q.2) ≤ 1
    have h1 := mul_le_mul_of_nonneg_left hp.1.2.2 hu
    have h2 := mul_le_mul_of_nonneg_left hq.1.2.2 hv
    nlinarith
  · intro s
    have hlin : ∀ g : AffineScore2,
        g.eval (u • p + v • q) = u * g.eval p + v * g.eval q := by
      intro g
      show g.a * (u * p.1 + v * q.1) + g.b * (u * p.2 + v * q.2) + g.c =
        u * (g.a * p.1 + g.b * p.2 + g.c) + v * (g.a * q.1 + g.b * q.2 + g.c)
      calc
        g.a * (u * p.1 + v * q.1) + g.b * (u * p.2 + v * q.2) + g.c
            = g.a * (u * p.1 + v * q.1) + g.b * (u * p.2 + v * q.2) + (u + v) * g.c := by
              rw [huv, one_mul]
        _ = u * (g.a * p.1 + g.b * p.2 + g.c) + v * (g.a * q.1 + g.b * q.2 + g.c) := by ring
    rw [hlin (f s), hlin (f r)]
    have h1 := mul_le_mul_of_nonneg_left (hp.2 s) hu
    have h2 := mul_le_mul_of_nonneg_left (hq.2 s) hv
    linarith

/-- Explicit `4`-cell convex pinwheel partition of `Δ₂`:
- `C₀`: central triangle `x ≥ 1/4, y ≥ 1/4, x + y ≤ 3/4`
- `C₁`: bottom-right cell `x ≥ 1/4, y ≤ 1/4`
- `C₂`: top-right cell `y ≥ 1/4, x + y ≥ 3/4`
- `C₃`: left cell `x ≤ 1/4, x + y ≤ 3/4`. -/
def pinwheelCell (r : Fin 4) : Set (ℝ × ℝ) :=
  match r.val with
  | 0 => {p ∈ Simplex2 | 1 / 4 ≤ p.1 ∧ 1 / 4 ≤ p.2 ∧ p.1 + p.2 ≤ 3 / 4}
  | 1 => {p ∈ Simplex2 | 1 / 4 ≤ p.1 ∧ p.2 ≤ 1 / 4}
  | 2 => {p ∈ Simplex2 | 1 / 4 ≤ p.2 ∧ 3 / 4 ≤ p.1 + p.2}
  | _ => {p ∈ Simplex2 | p.1 ≤ 1 / 4 ∧ p.1 + p.2 ≤ 3 / 4}

/-- Every cell of `pinwheelCell` is convex, and the four cells cover the entire simplex `Δ₂`. -/
theorem pinwheelCell_convex_and_cover :
    (∀ r : Fin 4, Convex ℝ (pinwheelCell r)) ∧
    (∀ p ∈ Simplex2, ∃ r : Fin 4, p ∈ pinwheelCell r) := by
  constructor
  · intro r p hp q hq u v hu hv huv
    have mkS : p ∈ Simplex2 → q ∈ Simplex2 → u • p + v • q ∈ Simplex2 := by
      intro hpS hqS
      refine ⟨?_, ?_, ?_⟩
      · show 0 ≤ u * p.1 + v * q.1
        exact add_nonneg (mul_nonneg hu hpS.1) (mul_nonneg hv hqS.1)
      · show 0 ≤ u * p.2 + v * q.2
        exact add_nonneg (mul_nonneg hu hpS.2.1) (mul_nonneg hv hqS.2.1)
      · show (u * p.1 + v * q.1) + (u * p.2 + v * q.2) ≤ 1
        nlinarith [hpS.2.2, hqS.2.2]
    fin_cases r
    · refine ⟨mkS hp.1 hq.1, ?_, ?_, ?_⟩
      · show 1 / 4 ≤ u * p.1 + v * q.1; nlinarith [hp.2.1, hq.2.1]
      · show 1 / 4 ≤ u * p.2 + v * q.2; nlinarith [hp.2.2.1, hq.2.2.1]
      · show (u * p.1 + v * q.1) + (u * p.2 + v * q.2) ≤ 3 / 4; nlinarith [hp.2.2.2, hq.2.2.2]
    · refine ⟨mkS hp.1 hq.1, ?_, ?_⟩
      · show 1 / 4 ≤ u * p.1 + v * q.1; nlinarith [hp.2.1, hq.2.1]
      · show u * p.2 + v * q.2 ≤ 1 / 4; nlinarith [hp.2.2, hq.2.2]
    · refine ⟨mkS hp.1 hq.1, ?_, ?_⟩
      · show 1 / 4 ≤ u * p.2 + v * q.2; nlinarith [hp.2.1, hq.2.1]
      · show 3 / 4 ≤ (u * p.1 + v * q.1) + (u * p.2 + v * q.2); nlinarith [hp.2.2, hq.2.2]
    · refine ⟨mkS hp.1 hq.1, ?_, ?_⟩
      · show u * p.1 + v * q.1 ≤ 1 / 4; nlinarith [hp.2.1, hq.2.1]
      · show (u * p.1 + v * q.1) + (u * p.2 + v * q.2) ≤ 3 / 4; nlinarith [hp.2.2, hq.2.2]
  · intro p hp
    by_cases hx : 1 / 4 ≤ p.1
    · by_cases hy : 1 / 4 ≤ p.2
      · by_cases hs : p.1 + p.2 ≤ 3 / 4
        · exact ⟨0, hp, hx, hy, hs⟩
        · exact ⟨2, hp, hy, le_of_not_ge hs⟩
      · exact ⟨1, hp, hx, le_of_not_ge hy⟩
    · by_cases hs : p.1 + p.2 ≤ 3 / 4
      · exact ⟨3, hp, le_of_not_ge hx, hs⟩
      · have hy : 1 / 4 ≤ p.2 := by linarith
        exact ⟨2, hp, hy, le_of_not_ge hs⟩

/-- **`Lambert–Pennock–Shoham '08` Non-Power-Diagram Pinwheel Counterexample at `(5/8, 1/4)`
(`lps08_pinwheel_not_power_diagram`, `doi:10.1145/1386790.1386813`):**
1. The witness point **`(5 / 8, 1 / 4)`** lies in `Simplex2 ∩ C₁ ∩ C₂` and strictly outside `C₀`;
2. For EVERY `4`-action affine scoring rule `f` weakly maximizing `f_r` on each closed cell
   `pinwheelCell r`, affineness along the shared line `y = 1 / 4` forces
   **`(f 0).eval (5/8, 1/4) = (f 1).eval (5/8, 1/4) = (f 2).eval (5/8, 1/4)`** AND in fact
   collapses **`∀ p, (f 0).eval p = (f 2).eval p`** identically;
3. Consequently, NO affine scoring rule (power diagram) can realize `pinwheelCell` — neither
   under exact argmax characterization at `(5/8, 1/4)` nor under interior-strict separation at
   `(5/16, 5/16) ∈ int(C₀)`. -/
theorem lps08_pinwheel_not_power_diagram :
    (((5 : ℝ) / 8, (1 : ℝ) / 4) ∈ Simplex2 ∧
      ((5 : ℝ) / 8, (1 : ℝ) / 4) ∈ pinwheelCell 1 ∧
      ((5 : ℝ) / 8, (1 : ℝ) / 4) ∈ pinwheelCell 2 ∧
      ((5 : ℝ) / 8, (1 : ℝ) / 4) ∉ pinwheelCell 0) ∧
    (∀ f : Fin 4 → AffineScore2,
      (∀ r : Fin 4, ∀ p ∈ pinwheelCell r, ∀ s : Fin 4, (f s).eval p ≤ (f r).eval p) →
      ((f 0).eval (5 / 8, 1 / 4) = (f 1).eval (5 / 8, 1 / 4) ∧
       (f 1).eval (5 / 8, 1 / 4) = (f 2).eval (5 / 8, 1 / 4) ∧
       ∀ p : ℝ × ℝ, (f 0).eval p = (f 2).eval p)) ∧
    (¬ ∃ f : Fin 4 → AffineScore2,
      (∀ r : Fin 4, ∀ p ∈ pinwheelCell r, ∀ s : Fin 4, (f s).eval p ≤ (f r).eval p) ∧
      (f 2).eval (5 / 16, 5 / 16) < (f 0).eval (5 / 16, 5 / 16)) := by
  have h58_S : ((5 : ℝ) / 8, (1 : ℝ) / 4) ∈ Simplex2 := by
    unfold Simplex2; norm_num
  have h58_C1 : ((5 : ℝ) / 8, (1 : ℝ) / 4) ∈ pinwheelCell 1 := by
    refine ⟨h58_S, ?_, ?_⟩ <;> norm_num
  have h58_C2 : ((5 : ℝ) / 8, (1 : ℝ) / 4) ∈ pinwheelCell 2 := by
    refine ⟨h58_S, ?_, ?_⟩ <;> norm_num
  have h58_notC0 : ((5 : ℝ) / 8, (1 : ℝ) / 4) ∉ pinwheelCell 0 := by
    intro h; linarith [h.2.2.2]
  have hcollapse : ∀ f : Fin 4 → AffineScore2,
      (∀ r : Fin 4, ∀ p ∈ pinwheelCell r, ∀ s : Fin 4, (f s).eval p ≤ (f r).eval p) →
      ((f 0).eval (5 / 8, 1 / 4) = (f 1).eval (5 / 8, 1 / 4) ∧
       (f 1).eval (5 / 8, 1 / 4) = (f 2).eval (5 / 8, 1 / 4) ∧
       ∀ p : ℝ × ℝ, (f 0).eval p = (f 2).eval p) := by
    intro f hreal
    have hA0 : ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ pinwheelCell 0 := by
      refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
    have hA1 : ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ pinwheelCell 1 := by
      refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hB0 : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ pinwheelCell 0 := by
      refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
    have hB1 : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ pinwheelCell 1 := by
      refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hB2 : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ pinwheelCell 2 := by
      refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hC0 : ((1 : ℝ) / 4, (1 : ℝ) / 2) ∈ pinwheelCell 0 := by
      refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
    have hC2 : ((1 : ℝ) / 4, (1 : ℝ) / 2) ∈ pinwheelCell 2 := by
      refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hA01 : (f 0).eval (1 / 4, 1 / 4) = (f 1).eval (1 / 4, 1 / 4) :=
      le_antisymm (hreal 1 _ hA1 0) (hreal 0 _ hA0 1)
    have hB01 : (f 0).eval (1 / 2, 1 / 4) = (f 1).eval (1 / 2, 1 / 4) :=
      le_antisymm (hreal 1 _ hB1 0) (hreal 0 _ hB0 1)
    have hB12 : (f 1).eval (1 / 2, 1 / 4) = (f 2).eval (1 / 2, 1 / 4) :=
      le_antisymm (hreal 2 _ hB2 1) (hreal 1 _ hB1 2)
    have h58_12 : (f 1).eval (5 / 8, 1 / 4) = (f 2).eval (5 / 8, 1 / 4) :=
      le_antisymm (hreal 2 _ h58_C2 1) (hreal 1 _ h58_C1 2)
    have hC02 : (f 0).eval (1 / 4, 1 / 2) = (f 2).eval (1 / 4, 1 / 2) :=
      le_antisymm (hreal 2 _ hC2 0) (hreal 0 _ hC0 2)
    unfold AffineScore2.eval at hA01 hB01 hB12 h58_12 hC02 ⊢
    dsimp only at hA01 hB01 hB12 h58_12 hC02 ⊢
    have h58_01 : (f 0).a * (5 / 8) + (f 0).b * (1 / 4) + (f 0).c =
        (f 1).a * (5 / 8) + (f 1).b * (1 / 4) + (f 1).c := by linarith
    have ha02 : (f 0).a = (f 2).a := by linarith
    have hb02 : (f 0).b = (f 2).b := by linarith
    have hc02 : (f 0).c = (f 2).c := by linarith
    refine ⟨h58_01, h58_12, fun p => ?_⟩
    rw [ha02, hb02, hc02]
  refine ⟨⟨h58_S, h58_C1, h58_C2, h58_notC0⟩, hcollapse, ?_⟩
  rintro ⟨f, hreal, hstrict⟩
  have heq := (hcollapse f hreal).2.2 (5 / 16, 5 / 16)
  linarith

/-! ## Section 3: `Frongillo–Kash '21` Elicitation Complexity Lower Bound `elic(max_i E[X_i]) = d` -/

/-- Canonical `d + 1` simplex vertices in `ℝ^d`: `e_0, ..., e_{d-1}` and `(-1, ..., -1)`. -/
def simplexVertex (d : ℕ) (j : Fin (d + 1)) (i : Fin d) : ℝ :=
  if j.val < d then (if i.val = j.val then 1 else 0) else -1

/-- Barycentric weights `w(μ)` realizing mean vector `μ ∈ ℝ^d` over the `d + 1` simplex vertices:
`w_d = (1 - ∑_i μ_i) / (d + 1)` and `w_i = w_d + μ_i`. -/
noncomputable def baryWeight (d : ℕ) (μ : Fin d → ℝ) (j : Fin (d + 1)) : ℝ :=
  let wd : ℝ := (1 - ∑ i : Fin d, μ i) / ((d : ℝ) + 1)
  if h : j.val < d then wd + μ ⟨j.val, h⟩ else wd

/-- Barycentric weights always sum to `1`. -/
theorem sum_baryWeight (d : ℕ) (μ : Fin d → ℝ) :
    ∑ j : Fin (d + 1), baryWeight d μ j = 1 := by
  rw [Fin.sum_univ_castSucc]
  have h1 :
      (∑ i : Fin d, baryWeight d μ (Fin.castSucc i)) =
        (d : ℝ) * ((1 - ∑ i : Fin d, μ i) / ((d : ℝ) + 1)) + ∑ i : Fin d, μ i := by
    have hpt : ∀ i : Fin d,
        baryWeight d μ (Fin.castSucc i) =
          (1 - ∑ r : Fin d, μ r) / ((d : ℝ) + 1) + μ i := by
      intro i
      unfold baryWeight
      simp
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h2 : baryWeight d μ (Fin.last d) = (1 - ∑ i : Fin d, μ i) / ((d : ℝ) + 1) := by
    unfold baryWeight
    simp
  rw [h1, h2]
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- Every `μ` in the `ℓ_∞` cube `|μ_i| ≤ 1 / (2 (d + 1))` has nonnegative barycentric weights. -/
theorem baryWeight_nonneg {d : ℕ} {μ : Fin d → ℝ}
    (hμ : ∀ i : Fin d, |μ i| ≤ 1 / (2 * ((d : ℝ) + 1))) (j : Fin (d + 1)) :
    0 ≤ baryWeight d μ j := by
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsum_le : ∑ i : Fin d, μ i ≤ (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
    calc
      ∑ i : Fin d, μ i ≤ ∑ i : Fin d, |μ i| := Finset.sum_le_sum fun i _ => le_abs_self (μ i)
      _ ≤ ∑ _i : Fin d, (1 / (2 * ((d : ℝ) + 1))) := Finset.sum_le_sum fun i _ => hμ i
      _ = (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  have hwd_ge : 1 / (2 * ((d : ℝ) + 1)) ≤ (1 - ∑ i : Fin d, μ i) / ((d : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) hd]
    have hmul : (∑ i : Fin d, μ i) * (2 * ((d : ℝ) + 1)) ≤ (d : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsum_le (by positivity : 0 ≤ 2 * ((d : ℝ) + 1))
      have hdiv : (d : ℝ) / (2 * ((d : ℝ) + 1)) * (2 * ((d : ℝ) + 1)) = (d : ℝ) := by
        field_simp [ne_of_gt hd]
      linarith
    nlinarith
  unfold baryWeight
  split_ifs with h
  · have hneg : -(1 / (2 * ((d : ℝ) + 1))) ≤ μ ⟨j.val, h⟩ := (abs_le.mp (hμ ⟨j.val, h⟩)).1
    linarith
  · have hpos : (0 : ℝ) ≤ 1 / (2 * ((d : ℝ) + 1)) := by positivity
    linarith

/-- The barycentric mixture `baryWeight d μ` has exact expectation `μ`. -/
theorem baryWeight_expect_eq (d : ℕ) (μ : Fin d → ℝ) (i : Fin d) :
    ∑ j : Fin (d + 1), baryWeight d μ j * simplexVertex d j i = μ i := by
  rw [Fin.sum_univ_castSucc]
  have h1 :
      (∑ k : Fin d, baryWeight d μ (Fin.castSucc k) * simplexVertex d (Fin.castSucc k) i) =
        baryWeight d μ (Fin.castSucc i) := by
    rw [Finset.sum_eq_single i]
    · unfold simplexVertex
      simp
    · intro k _ hne
      unfold simplexVertex
      have hval : i.val ≠ k.val := fun h => hne (Fin.ext h.symm)
      simp [hval]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : baryWeight d μ (Fin.last d) * simplexVertex d (Fin.last d) i =
      -baryWeight d μ (Fin.last d) := by
    unfold simplexVertex
    simp
  rw [h1, h2]
  unfold baryWeight
  simp

/-- The maximum-mean functional `Γ(μ) = max_{i : Fin d} μ_i` for `d ≥ 1`. -/
def maxCoord {d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ) : ℝ :=
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  Finset.univ.sup' Finset.univ_nonempty μ

/-- **Geometric Convex-Level-Set Single-Facet Obstruction
(`fk21_convex_const_max_in_single_facet`):**
any convex subset `C ⊆ ℝ^d` (`d ≥ 1`) on which `max_i x_i = t` is constant must lie inside a
single facet `{x : x_j = t}` (it cannot escape every facet simultaneously). -/
theorem fk21_convex_const_max_in_single_facet {d : ℕ} (hd : 0 < d)
    {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) (t : ℝ)
    (hconst : ∀ x ∈ C, maxCoord hd x = t) :
    ∃ j : Fin d, ∀ x ∈ C, x j = t := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_contra hno
  push Not at hno
  choose x hxC hxne using hno
  have hxlt : ∀ j : Fin d, x j j < t := fun j => by
    have hle : x j j ≤ t := by
      rw [← hconst (x j) (hxC j)]
      exact Finset.le_sup' (x j) (Finset.mem_univ j)
    exact lt_of_le_of_ne hle (hxne j)
  let w : Fin d → ℝ := fun _ => (d : ℝ)⁻¹
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i := fun _ _ =>
    inv_nonneg.mpr (le_of_lt hd_pos)
  have hw_sum : ∑ i : Fin d, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hd_pos)]
  let z : Fin d → ℝ := ∑ i : Fin d, w i • x i
  have hzC : z ∈ C := hC.sum_mem hw_nn hw_sum (fun i _ => hxC i)
  have hz_lt : ∀ j : Fin d, z j < t := by
    intro j
    have hzj : z j = ∑ i : Fin d, (d : ℝ)⁻¹ * x i j := by
      simp [z, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hzj]
    have hle_each : ∀ i : Fin d, (d : ℝ)⁻¹ * x i j ≤ (d : ℝ)⁻¹ * t := fun i => by
      have hle : x i j ≤ t := by
        rw [← hconst (x i) (hxC i)]
        exact Finset.le_sup' (x i) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hd_pos))
    have hlt_j : (d : ℝ)⁻¹ * x j j < (d : ℝ)⁻¹ * t :=
      mul_lt_mul_of_pos_left (hxlt j) (inv_pos.mpr hd_pos)
    have hsum_lt : (∑ i : Fin d, (d : ℝ)⁻¹ * x i j) < ∑ _i : Fin d, (d : ℝ)⁻¹ * t :=
      Finset.sum_lt_sum (fun i _ => hle_each i) ⟨j, Finset.mem_univ j, hlt_j⟩
    have hrhs : (∑ _i : Fin d, (d : ℝ)⁻¹ * t) = t := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hd_pos), one_mul]
    linarith
  have hmax_lt : maxCoord hd z < t := by
    unfold maxCoord
    exact (Finset.sup'_lt_iff Finset.univ_nonempty (f := z)).mpr fun j _ => hz_lt j
  have hmax_eq : maxCoord hd z = t := hconst z hzC
  linarith

/-- Predicate stating that `Γ(μ) = maxCoord hd μ` has `k`-dimensional identifiable elicitation
complexity over the barycentric simplex cube `|μ_i| ≤ 1 / (2 (d + 1))`: there exist an
identification function `V : (Fin k → ℝ) → (Fin d → ℝ) → (Fin k → ℝ)`, a `k`-dimensional property
`γ`, and a link `f : (Fin k → ℝ) → ℝ` such that `E_{P_μ}[V(r, X)] = 0 ↔ r = γ(μ)` and
`maxCoord hd μ = f(γ(μ))`. -/
def IsIdentElicitableMaxMean {d : ℕ} (hd : 0 < d) (k : ℕ) : Prop :=
  ∃ (V : (Fin k → ℝ) → (Fin d → ℝ) → (Fin k → ℝ))
    (γ : (Fin d → ℝ) → (Fin k → ℝ))
    (f : (Fin k → ℝ) → ℝ),
    ∀ μ : Fin d → ℝ, (∀ i, |μ i| ≤ 1 / (2 * ((d : ℝ) + 1))) →
      (∀ r : Fin k → ℝ,
        (∀ c : Fin k, ∑ j : Fin (d + 1), baryWeight d μ j * V r (simplexVertex d j) c = 0) ↔
          r = γ μ) ∧
      f (γ μ) = maxCoord hd μ

/-- **`Frongillo–Kash '21` Upper Bound (`fk21_maxMean_elic_le_d`):**
`max_i E[X_i]` is `d`-identifiable and `d`-elicitable via the vector mean `γ(P) = E[X] ∈ ℝ^d`
(strictly identified by `V(r, x) = r - x`, strictly elicited by squared Euclidean loss
`S(r, x) = ∑_i (r_i - x_i)²`, with link `f(r) = max_i r_i`). -/
theorem fk21_maxMean_elic_le_d {d : ℕ} (hd : 0 < d) :
    IsIdentElicitableMaxMean hd d ∧
    (∀ μ r : Fin d → ℝ, r ≠ μ →
      (∑ j : Fin (d + 1), baryWeight d μ j * ∑ i : Fin d, (μ i - simplexVertex d j i) ^ 2) <
        (∑ j : Fin (d + 1), baryWeight d μ j * ∑ i : Fin d, (r i - simplexVertex d j i) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun r x i => r i - x i, id, maxCoord hd, fun μ _ => ⟨fun r => ?_, rfl⟩⟩
    constructor
    · intro h0
      funext i
      have hi := h0 i
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_baryWeight, one_mul,
        baryWeight_expect_eq] at hi
      dsimp only [id]
      linarith
    · intro hr c
      subst hr
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_baryWeight, one_mul,
        baryWeight_expect_eq]
      ring
  · intro μ r hne
    have hdiff :
        (∑ j : Fin (d + 1), baryWeight d μ j * ∑ i : Fin d, (r i - simplexVertex d j i) ^ 2) -
          (∑ j : Fin (d + 1), baryWeight d μ j * ∑ i : Fin d, (μ i - simplexVertex d j i) ^ 2) =
        ∑ i : Fin d, (r i - μ i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin (d + 1),
          baryWeight d μ j * ∑ i : Fin d, (r i - simplexVertex d j i) ^ 2 -
            baryWeight d μ j * ∑ i : Fin d, (μ i - simplexVertex d j i) ^ 2 =
          ∑ i : Fin d, (baryWeight d μ j * (r i ^ 2 - μ i ^ 2) -
            2 * (r i - μ i) * (baryWeight d μ j * simplexVertex d j i)) := by
        intro j
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_baryWeight, one_mul, ← Finset.mul_sum,
        baryWeight_expect_eq]
      ring
    have hex : ∃ i : Fin d, r i ≠ μ i := by
      by_contra hall; push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hpos : 0 < (r i₀ - μ i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
    have hle : (r i₀ - μ i₀) ^ 2 ≤ ∑ i : Fin d, (r i - μ i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (r i - μ i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith

/-- **`Frongillo–Kash '21` Elicitation Complexity Lower Bound (`fk21_maxMean_ident_complexity_ge_d`,
`doi:10.1093/biomet/asaa093`):**
for EVERY `d ≥ 1`, any `k`-dimensional identifiable representation factoring `max_i E[X_i]`
satisfies **`d ≤ k`**. Proof: at `μ = 0`, `μ ↦ E_{P_μ}[V(γ(0), X)]` is a linear map
`L : ℝ^d → ℝ^k`; if `k < d`, `Module.finrank` yields a nonzero `v ∈ ker L`, placing both
`+δ v` and `-δ v` in the zero level set of `V(γ(0), ·)` — contradicting `max_i (±δ v_i) > 0`. -/
theorem fk21_maxMean_ident_complexity_ge_d {d : ℕ} (hd : 0 < d) {k : ℕ}
    (helic : IsIdentElicitableMaxMean hd k) :
    d ≤ k := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases helic with ⟨V, γ, f, hspec⟩
  let r₀ : Fin k → ℝ := γ 0
  have h0_bound : ∀ i : Fin d, |(0 : Fin d → ℝ) i| ≤ 1 / (2 * ((d : ℝ) + 1)) := fun _ => by
    simp only [Pi.zero_apply, abs_zero]
    positivity
  have h0_ident : ∀ c : Fin k,
      ∑ j : Fin (d + 1), baryWeight d 0 j * V r₀ (simplexVertex d j) c = 0 :=
    ((hspec 0 h0_bound).1 r₀).mpr rfl
  have h0_val : f r₀ = 0 := by
    have h := (hspec 0 h0_bound).2
    have hmax0 : maxCoord hd (0 : Fin d → ℝ) = 0 := by
      unfold maxCoord
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ => le_rfl
      · exact Finset.le_sup' (0 : Fin d → ℝ) (Finset.mem_univ ⟨0, hd⟩)
    rwa [hmax0] at h
  -- Define the linear map `L : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ)` capturing `E_{P_μ}[V(r₀, X)]`.
  let dVal : Fin d → Fin k → ℝ := fun i c =>
    V r₀ (simplexVertex d (Fin.castSucc i)) c -
      (∑ j : Fin (d + 1), V r₀ (simplexVertex d j) c) / ((d : ℝ) + 1)
  have hbw_diff : ∀ (μ : Fin d → ℝ) (c : Fin k),
      (∑ j : Fin (d + 1), baryWeight d μ j * V r₀ (simplexVertex d j) c) =
        ∑ i : Fin d, μ i * dVal i c := by
    intro μ c
    have h0c := h0_ident c
    have hsub :
        (∑ j : Fin (d + 1), baryWeight d μ j * V r₀ (simplexVertex d j) c) =
          ∑ j : Fin (d + 1),
            (baryWeight d μ j - baryWeight d 0 j) * V r₀ (simplexVertex d j) c := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, h0c, sub_zero]
    rw [hsub, Fin.sum_univ_castSucc]
    have hlast : baryWeight d μ (Fin.last d) - baryWeight d 0 (Fin.last d) =
        -(∑ i : Fin d, μ i) / ((d : ℝ) + 1) := by
      unfold baryWeight
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Pi.zero_apply,
        Finset.sum_const_zero, sub_zero]
      ring
    have hcast : ∀ i : Fin d,
        baryWeight d μ (Fin.castSucc i) - baryWeight d 0 (Fin.castSucc i) =
          μ i - (∑ r : Fin d, μ r) / ((d : ℝ) + 1) := by
      intro i
      unfold baryWeight
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Pi.zero_apply,
        Finset.sum_const_zero, sub_zero, add_zero]
      ring
    simp_rw [hcast, hlast]
    have hS :
        (∑ i : Fin d,
            (μ i - (∑ r : Fin d, μ r) / ((d : ℝ) + 1)) *
              V r₀ (simplexVertex d (Fin.castSucc i)) c) +
          (-(∑ r : Fin d, μ r) / ((d : ℝ) + 1)) * V r₀ (simplexVertex d (Fin.last d)) c =
        (∑ i : Fin d, μ i * V r₀ (simplexVertex d (Fin.castSucc i)) c) -
          ((∑ r : Fin d, μ r) / ((d : ℝ) + 1)) *
            ∑ j : Fin (d + 1), V r₀ (simplexVertex d j) c := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Fin.sum_univ_castSucc]
      ring
    rw [hS]
    dsimp only [dVal]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun μ c => ∑ i : Fin d, μ i * dVal i c
      map_add' := fun μ ν => by
        funext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s μ => by
        funext c; simp [Finset.mul_sum, mul_assoc] }
  by_contra hlt
  have hkd : k < d := not_le.mp hlt
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  have hker : ∃ v : Fin d → ℝ, v ≠ 0 ∧ L v = 0 := by
    by_contra hno
    push Not at hno
    apply hnot_inj
    intro x y hxy
    have hsub0 : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    by_contra hne
    exact hno (x - y) (sub_ne_zero.mpr hne) hsub0
  rcases hker with ⟨v, hvne, hLv⟩
  let S : ℝ := 1 + ∑ i : Fin d, |v i|
  have hS_pos : 0 < S := by
    have : 0 ≤ ∑ i : Fin d, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  let δ : ℝ := (1 / (2 * ((d : ℝ) + 1))) / S
  have hδ_pos : 0 < δ := by positivity
  have hbound : ∀ (sgn : ℝ), |sgn| = 1 →
      ∀ i : Fin d, |(sgn * δ) * v i| ≤ 1 / (2 * ((d : ℝ) + 1)) := by
    intro sgn hsgn i
    rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
    have hvi_le : |v i| ≤ S := by
      have h1 : |v i| ≤ ∑ j : Fin d, |v j| :=
        Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hS_pos]
    exact mul_le_mul_of_nonneg_left hvi_le (by positivity)
  have hmax_zero_of_sgn : ∀ (sgn : ℝ), |sgn| = 1 →
      maxCoord hd ((sgn * δ) • v) = 0 := by
    intro sgn hsgn
    have hb : ∀ i : Fin d, |((sgn * δ) • v) i| ≤ 1 / (2 * ((d : ℝ) + 1)) :=
      fun i => hbound sgn hsgn i
    have hident : ∀ c : Fin k,
        ∑ j : Fin (d + 1), baryWeight d ((sgn * δ) • v) j * V r₀ (simplexVertex d j) c = 0 := by
      intro c
      rw [hbw_diff]
      have : (∑ i : Fin d, ((sgn * δ) • v) i * dVal i c) = L ((sgn * δ) • v) c := rfl
      rw [this, map_smul, hLv, smul_zero, Pi.zero_apply]
    have hγeq : r₀ = γ ((sgn * δ) • v) := ((hspec ((sgn * δ) • v) hb).1 r₀).mp hident
    have hf := (hspec ((sgn * δ) • v) hb).2
    rw [← hγeq, h0_val] at hf
    exact hf.symm
  have hex : ∃ i₀ : Fin d, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hvne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  rcases lt_or_gt_of_ne hi₀ with hneg | hpos
  · have hmax := hmax_zero_of_sgn (-1) (by norm_num)
    have hle : ((-1 * δ) • v) i₀ ≤ maxCoord hd ((-1 * δ) • v) :=
      Finset.le_sup' ((-1 * δ) • v) (Finset.mem_univ i₀)
    have hgt0 : 0 < ((-1 * δ) • v) i₀ := by
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
    linarith
  · have hmax := hmax_zero_of_sgn 1 (by norm_num)
    have hle : ((1 * δ) • v) i₀ ≤ maxCoord hd ((1 * δ) • v) :=
      Finset.le_sup' ((1 * δ) • v) (Finset.mem_univ i₀)
    have hgt0 : 0 < ((1 * δ) • v) i₀ := by
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
    linarith

/-- **`Frongillo–Kash '21` Exact Elicitation Complexity (`fk21_maxMean_elic_eq_d`):**
for every `d ≥ 1`, `max_i E[X_i]` is `d`-identifiable-elicitable and NOT `k`-identifiable-elicitable
for any `k < d`, establishing exact elicitation complexity `elic(max_i E[X_i]) = d`. -/
theorem fk21_maxMean_elic_eq_d {d : ℕ} (hd : 0 < d) :
    IsIdentElicitableMaxMean hd d ∧ ∀ k : ℕ, k < d → ¬ IsIdentElicitableMaxMean hd k :=
  ⟨(fk21_maxMean_elic_le_d hd).1, fun _ hlt h => absurd (fk21_maxMean_ident_complexity_ge_d hd h)
    (not_le.mpr hlt)⟩

/-! ## Section 4: `KPLST '23` `U`-Calibration — Direct Discharge of `atlas-lean` `WantedExt` -/

/-- Play-weighted expected cumulative loss `∑_t ∑_a play(t, a) loss(t, a)`, matching
`MathlibExt.GameTheory.Regret.expectedLoss` in `facebookresearch/atlas-lean`. -/
def expectedLoss {K : Type*} [Fintype K] {T : ℕ} (play loss : Fin T → K → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ a : K, play t a * loss t a

/-- Swap regret `expectedLoss play loss - min_{δ : K → K} ∑_t ∑_a play(t, a) loss(t, δ a)`,
matching `MathlibExt.GameTheory.Regret.swapRegret` in `facebookresearch/atlas-lean`. -/
def swapRegret {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {T : ℕ}
    (play loss : Fin T → K → ℝ) : ℝ :=
  expectedLoss play loss -
    Finset.univ.inf' Finset.univ_nonempty
      (fun δ : K → K => ∑ t : Fin T, ∑ a : K, play t a * loss t (δ a))

/-- Unnormalized `ℓ₁` calibration error of binary forecasts `p : Fin T → ℝ` against realized
outcomes `y : Fin T → Bool`. -/
noncomputable def calibrationError {T : ℕ} (y : Fin T → Bool) (p : Fin T → ℝ) : ℝ :=
  open scoped Classical in
  ∑ v ∈ Finset.univ.image p,
    |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
      v * ((Finset.univ.filter fun t => p t = v).card : ℝ)|

/-- Generalized bounded-utility swap-regret calibration theorem (`u ∈ [a, b]` yields constant
`2 (b - a)`), unifying both `[0, 1]` (constant `2`) and `[-1, 1]` (constant `4`). -/
theorem swapRegret_bestResponse_le_two_mul_span_calibrationError
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (y : Fin T → Bool) (p : Fin T → ℝ) (u : A → Bool → ℝ) (best : ℝ → A)
    {lo hi : ℝ} (hu : ∀ a b, u a b ∈ Set.Icc lo hi)
    (hbest : ∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) :
    open scoped Classical in
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) ≤
      (2 * (hi - lo)) * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
  classical
  unfold swapRegret expectedLoss
  dsimp only
  obtain ⟨δstar, -, hδstar⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun δ : A → A => ∑ t : Fin T, ∑ a : A,
        (Pi.single (M := fun _ => ℝ) (best (p t)) (1 : ℝ)) a * (1 - u (δ a) (y t)))
  rw [hδstar]
  have hsingle_play : ∀ t : Fin T,
      (∑ a : A, (Pi.single (M := fun _ => ℝ) (best (p t)) (1 : ℝ)) a * (1 - u a (y t))) =
        1 - u (best (p t)) (y t) := by
    intro t
    rw [Finset.sum_eq_single (best (p t))]
    · simp
    · intro a _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsingle_swap : ∀ t : Fin T,
      (∑ a : A, (Pi.single (M := fun _ => ℝ) (best (p t)) (1 : ℝ)) a *
          (1 - u (δstar a) (y t))) =
        1 - u (δstar (best (p t))) (y t) := by
    intro t
    rw [Finset.sum_eq_single (best (p t))]
    · simp
    · intro a _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hsingle_play, hsingle_swap]
  rw [← Finset.sum_sub_distrib]
  have hsub_t : ∀ t : Fin T,
      (1 - u (best (p t)) (y t)) - (1 - u (δstar (best (p t))) (y t)) =
        u (δstar (best (p t))) (y t) - u (best (p t)) (y t) := fun _ => by ring
  simp_rw [hsub_t]
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ.image p)
    (fun t _ => Finset.mem_image_of_mem p (Finset.mem_univ t))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  let Sv : Finset (Fin T) := Finset.univ.filter fun t => p t = v
  let Tv : Finset (Fin T) := Finset.univ.filter fun t => p t = v ∧ y t = true
  let Fv : Finset (Fin T) := Finset.univ.filter fun t => p t = v ∧ y t = false
  let astar : A := best v
  let b : A := δstar astar
  have hconst_v :
      (∑ t ∈ Sv, (u (δstar (best (p t))) (y t) - u (best (p t)) (y t))) =
        ∑ t ∈ Sv, (u b (y t) - u astar (y t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hpt : p t = v := (Finset.mem_filter.mp ht).2
    simp only [hpt, astar, b]
  rw [hconst_v]
  have hdisj : Disjoint Tv Fv := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := (Finset.mem_filter.mp ht1).2.2
    have h2 := (Finset.mem_filter.mp ht2).2.2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : Tv ∪ Fv = Sv := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Tv, Fv, Sv]
    cases y t <;> simp
  have hcard_add : (Tv.card : ℝ) + (Fv.card : ℝ) = (Sv.card : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion] :
      Tv.card + Fv.card = Sv.card)
  have hsplit_sum :
      (∑ t ∈ Sv, (u b (y t) - u astar (y t))) =
        (Tv.card : ℝ) * (u b true - u astar true) +
          (Fv.card : ℝ) * (u b false - u astar false) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · have h1 : ∀ t ∈ Tv, u b (y t) - u astar (y t) = u b true - u astar true := fun t ht => by
        rw [(Finset.mem_filter.mp ht).2.2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    · have h2 : ∀ t ∈ Fv, u b (y t) - u astar (y t) = u b false - u astar false := fun t ht => by
        rw [(Finset.mem_filter.mp ht).2.2]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit_sum]
  have hFv : (Fv.card : ℝ) = (Sv.card : ℝ) - (Tv.card : ℝ) := by linarith
  rw [hFv]
  have hdecomp :
      (Tv.card : ℝ) * (u b true - u astar true) +
        ((Sv.card : ℝ) - (Tv.card : ℝ)) * (u b false - u astar false) =
      (Sv.card : ℝ) *
        ((v * u b true + (1 - v) * u b false) -
          (v * u astar true + (1 - v) * u astar false)) +
      ((Tv.card : ℝ) - v * (Sv.card : ℝ)) *
        ((u b true - u b false) + (u astar false - u astar true)) := by
    ring
  rw [hdecomp]
  have hbest_le :
      (Sv.card : ℝ) *
        ((v * u b true + (1 - v) * u b false) -
          (v * u astar true + (1 - v) * u astar false)) ≤ 0 := by
    have hdiff : (v * u b true + (1 - v) * u b false) -
        (v * u astar true + (1 - v) * u astar false) ≤ 0 := by
      linarith [hbest v hv b]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hdiff
  have hcoeff_abs : |(u b true - u b false) + (u astar false - u astar true)| ≤ 2 * (hi - lo) := by
    rw [abs_le]
    have hbt := hu b true
    have hbf := hu b false
    have hat := hu astar true
    have haf := hu astar false
    constructor <;> linarith [hbt.1, hbt.2, hbf.1, hbf.2, hat.1, hat.2, haf.1, haf.2]
  have hterm2 :
      ((Tv.card : ℝ) - v * (Sv.card : ℝ)) *
        ((u b true - u b false) + (u astar false - u astar true)) ≤
      (2 * (hi - lo)) * |(Tv.card : ℝ) - v * (Sv.card : ℝ)| := by
    calc
      ((Tv.card : ℝ) - v * (Sv.card : ℝ)) *
          ((u b true - u b false) + (u astar false - u astar true))
          ≤ |((Tv.card : ℝ) - v * (Sv.card : ℝ)) *
              ((u b true - u b false) + (u astar false - u astar true))| := le_abs_self _
      _ = |(Tv.card : ℝ) - v * (Sv.card : ℝ)| *
            |(u b true - u b false) + (u astar false - u astar true)| := abs_mul _ _
      _ ≤ |(Tv.card : ℝ) - v * (Sv.card : ℝ)| * (2 * (hi - lo)) :=
            mul_le_mul_of_nonneg_left hcoeff_abs (abs_nonneg _)
      _ = (2 * (hi - lo)) * |(Tv.card : ℝ) - v * (Sv.card : ℝ)| := mul_comm _ _
  linarith

/-- **DIRECT DISCHARGE of `facebookresearch/atlas-lean`
`WantedExt/ComputerScience/BestResponseCalibrationWanted.lean` (`KPLST '23` Theorem 12,
`https://proceedings.mlr.press/v195/kleinberg23a.html`):**
Best responding to binary forecasts `p : Fin T → [0, 1]` with a fixed selector `best : ℝ → A` on
a finite nonempty action set `A` with bounded utilities `u : A → Bool → [0, 1]` has total swap
regret at most **`2`** times the unnormalized `ℓ₁` calibration error. -/
theorem swapRegret_bestResponse_le_two_mul_calibrationError
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (y : Fin T → Bool) (p : Fin T → ℝ) (u : A → Bool → ℝ) (best : ℝ → A)
    (hp : ∀ t, p t ∈ Set.Icc 0 1) (hu : ∀ a b, u a b ∈ Set.Icc 0 1)
    (hbest : ∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) :
    open scoped Classical in
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) ≤
      2 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
  have _ := hp
  have h := swapRegret_bestResponse_le_two_mul_span_calibrationError y p u best hu hbest
  norm_num at h
  exact h

/-- Original `[-1, 1]` utility-range version of `KPLST '23` Theorem 12 (factor `4`). -/
theorem uCalibration_swapRegret_le_four_mul_calErr_negOne_one
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (y : Fin T → Bool) (p : Fin T → ℝ) (u : A → Bool → ℝ) (best : ℝ → A)
    (hu : ∀ a b, u a b ∈ Set.Icc (-1) 1)
    (hbest : ∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) :
    open scoped Classical in
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) ≤
      4 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)| := by
  have h := swapRegret_bestResponse_le_two_mul_span_calibrationError y p u best hu hbest
  norm_num at h
  exact h

/-- **`KPLST '23` Tightness Witness (`kplst23_tightness_swapRegret_eq_four`):**
at `T = 4`, constant forecast `p_t = 1 / 2`, outcomes `y_t = true`, binary matching utility
`u a b = 1{a = b} ∈ [0, 1]`, and tie-breaking best response `best _ = false`, the unnormalized
`ℓ₁` calibration error equals **`2`** and total swap regret equals **`4 = 2 · calErr`**,
establishing exact tightness of the constant `2`. -/
theorem kplst23_tightness_swapRegret_eq_four :
    let y : Fin 4 → Bool := fun _ => true
    let p : Fin 4 → ℝ := fun _ => 1 / 2
    let u : Bool → Bool → ℝ := fun a b => if a = b then 1 else 0
    let best : ℝ → Bool := fun _ => false
    (∀ t, p t ∈ Set.Icc 0 1) ∧
    (∀ a b, u a b ∈ Set.Icc 0 1) ∧
    (∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) ∧
    calibrationError y p = 2 ∧
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) = 4 ∧
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) =
      2 * calibrationError y p := by
  classical
  dsimp only
  have hhp : ∀ t : Fin 4, ((1 : ℝ) / 2) ∈ Set.Icc 0 1 := fun _ => ⟨by norm_num, by norm_num⟩
  have hhu : ∀ a b : Bool, (if a = b then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := by
    intro a b; cases a <;> cases b <;> norm_num
  have himg : (Finset.univ.image (fun _ : Fin 4 => (1 : ℝ) / 2)) = {1 / 2} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · intro hv; exact ⟨0, hv.symm⟩
  have hhbest : ∀ v ∈ Finset.univ.image (fun _ : Fin 4 => (1 : ℝ) / 2), ∀ a : Bool,
      v * (if a = true then (1 : ℝ) else 0) + (1 - v) * (if a = false then (1 : ℝ) else 0) ≤
        v * (if false = true then (1 : ℝ) else 0) +
          (1 - v) * (if false = false then (1 : ℝ) else 0) := by
    intro v hv a
    rw [himg, Finset.mem_singleton] at hv
    subst hv
    cases a <;> norm_num
  have hcal : calibrationError (fun _ : Fin 4 => true) (fun _ : Fin 4 => 1 / 2) = 2 := by
    unfold calibrationError
    rw [himg, Finset.sum_singleton]
    have hfilt1 : (Finset.univ.filter fun _ : Fin 4 =>
        ((1 : ℝ) / 2) = 1 / 2 ∧ true = true) = Finset.univ := by
      ext t; simp
    have hfilt2 : (Finset.univ.filter fun _ : Fin 4 => ((1 : ℝ) / 2) = 1 / 2) = Finset.univ := by
      ext t; simp
    rw [hfilt1, hfilt2, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hswap :
      swapRegret (fun _ : Fin 4 => (Pi.single (M := fun _ => ℝ) false (1 : ℝ)))
        (fun _ (a : Bool) => 1 - if a = true then (1 : ℝ) else 0) = 4 := by
    unfold swapRegret expectedLoss
    have hEL :
        (∑ _t : Fin 4, ∑ a : Bool,
            (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
              (1 - if a = true then (1 : ℝ) else 0)) = 4 := by
      simp
    have hinf_le :
        Finset.univ.inf' Finset.univ_nonempty
          (fun δ : Bool → Bool =>
            ∑ _t : Fin 4, ∑ a : Bool,
              (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
                (1 - if δ a = true then (1 : ℝ) else 0)) ≤ 0 := by
      have h1 := Finset.inf'_le
        (fun δ : Bool → Bool =>
          ∑ _t : Fin 4, ∑ a : Bool,
            (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
              (1 - if δ a = true then (1 : ℝ) else 0))
        (Finset.mem_univ (fun _ : Bool => true))
      have hzero :
          (∑ _t : Fin 4, ∑ a : Bool,
              (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
                (1 - if true = true then (1 : ℝ) else 0)) = 0 := by
        simp
      linarith
    have hinf_ge :
        0 ≤ Finset.univ.inf' Finset.univ_nonempty
          (fun δ : Bool → Bool =>
            ∑ _t : Fin 4, ∑ a : Bool,
              (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
                (1 - if δ a = true then (1 : ℝ) else 0)) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun δ _ => ?_
      refine Finset.sum_nonneg fun _ _ => ?_
      simp only [Fintype.sum_bool, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : true ≠ false),
        zero_mul, one_mul, zero_add]
      cases δ false <;> norm_num
    linarith
  exact ⟨hhp, hhu, hhbest, hcal, hswap, by linarith⟩

/-- **`KPLST '23` `u ∈ [0, 1]` Necessity Negative Control (`kplst23_u_bounds_necessary`):**
relaxing `u` from `[0, 1]` to `[-1, 1]` (`u a b = if a = b then 1 else -1`) preserves `hp` and
`hbest` with the same `calibrationError = 2`, yet raises total swap regret to **`8 > 4 = 2 · calErr`**,
strictly proving `u ∈ [0, 1]` is necessary for the constant `2`. -/
theorem kplst23_u_bounds_necessary :
    let y : Fin 4 → Bool := fun _ => true
    let p : Fin 4 → ℝ := fun _ => 1 / 2
    let u : Bool → Bool → ℝ := fun a b => if a = b then 1 else -1
    let best : ℝ → Bool := fun _ => false
    (∀ t, p t ∈ Set.Icc 0 1) ∧
    (∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) ∧
    calibrationError y p = 2 ∧
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) = 8 ∧
    2 * calibrationError y p <
      swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) := by
  classical
  dsimp only
  have hhp : ∀ t : Fin 4, ((1 : ℝ) / 2) ∈ Set.Icc 0 1 := fun _ => ⟨by norm_num, by norm_num⟩
  have himg : (Finset.univ.image (fun _ : Fin 4 => (1 : ℝ) / 2)) = {1 / 2} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · intro hv; exact ⟨0, hv.symm⟩
  have hhbest : ∀ v ∈ Finset.univ.image (fun _ : Fin 4 => (1 : ℝ) / 2), ∀ a : Bool,
      v * (if a = true then (1 : ℝ) else -1) + (1 - v) * (if a = false then (1 : ℝ) else -1) ≤
        v * (if false = true then (1 : ℝ) else -1) +
          (1 - v) * (if false = false then (1 : ℝ) else -1) := by
    intro v hv a
    rw [himg, Finset.mem_singleton] at hv
    subst hv
    cases a <;> norm_num
  have hcal : calibrationError (fun _ : Fin 4 => true) (fun _ : Fin 4 => 1 / 2) = 2 :=
    kplst23_tightness_swapRegret_eq_four.2.2.2.1
  have hswap :
      swapRegret (fun _ : Fin 4 => (Pi.single (M := fun _ => ℝ) false (1 : ℝ)))
        (fun _ (a : Bool) => 1 - if a = true then (1 : ℝ) else -1) = 8 := by
    unfold swapRegret expectedLoss
    have hEL :
        (∑ _t : Fin 4, ∑ a : Bool,
            (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
              (1 - if a = true then (1 : ℝ) else -1)) = 8 := by
      simp
      norm_num
    have hinf_le :
        Finset.univ.inf' Finset.univ_nonempty
          (fun δ : Bool → Bool =>
            ∑ _t : Fin 4, ∑ a : Bool,
              (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
                (1 - if δ a = true then (1 : ℝ) else -1)) ≤ 0 := by
      have h1 := Finset.inf'_le
        (fun δ : Bool → Bool =>
          ∑ _t : Fin 4, ∑ a : Bool,
            (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
              (1 - if δ a = true then (1 : ℝ) else -1))
        (Finset.mem_univ (fun _ : Bool => true))
      have hzero :
          (∑ _t : Fin 4, ∑ a : Bool,
              (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
                (1 - if true = true then (1 : ℝ) else -1)) = 0 := by
        simp
      linarith
    have hinf_ge :
        0 ≤ Finset.univ.inf' Finset.univ_nonempty
          (fun δ : Bool → Bool =>
            ∑ _t : Fin 4, ∑ a : Bool,
              (Pi.single (M := fun _ => ℝ) false (1 : ℝ)) a *
                (1 - if δ a = true then (1 : ℝ) else -1)) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun δ _ => ?_
      refine Finset.sum_nonneg fun _ _ => ?_
      simp only [Fintype.sum_bool, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : true ≠ false),
        zero_mul, one_mul, zero_add]
      cases δ false <;> norm_num
    linarith
  exact ⟨hhp, hhbest, hcal, hswap, by linarith⟩

/-- Master summary theorem packaging `Fissler–Ziegel '16` `(VaR_α, ES_α)` + `N1` guard,
`Lambert–Pennock–Shoham '08` `4`-cell pinwheel counterexample, `Frongillo–Kash '21`
`elic(max_i E[X_i]) = d`, and the direct discharge of `KPLST '23` / `atlas-lean`
`BestResponseCalibrationWanted.lean`. -/
theorem elicitation_complexity_and_ucalibration_summary :
    (type_of% fisslerZiegel16_osband_es_non_elicitable) ∧
    (type_of% fzScore_n1_positivity_guard_necessary) ∧
    (type_of% lps08_pinwheel_not_power_diagram) ∧
    (∀ {d : ℕ} (hd : 0 < d),
      IsIdentElicitableMaxMean hd d ∧ ∀ k : ℕ, k < d → ¬ IsIdentElicitableMaxMean hd k) ∧
    (type_of% @swapRegret_bestResponse_le_two_mul_calibrationError) ∧
    (type_of% kplst23_tightness_swapRegret_eq_four) ∧
    (type_of% kplst23_u_bounds_necessary) :=
  ⟨fisslerZiegel16_osband_es_non_elicitable,
   fzScore_n1_positivity_guard_necessary,
   lps08_pinwheel_not_power_diagram,
   fun {_} hd => fk21_maxMean_elic_eq_d hd,
   @swapRegret_bestResponse_le_two_mul_calibrationError,
   kplst23_tightness_swapRegret_eq_four,
   kplst23_u_bounds_necessary⟩

end PNP.ElicitationComplexityHierarchyCore
