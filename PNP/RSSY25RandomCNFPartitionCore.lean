/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSSY25ExpanderClosureAndBipartiteCore
import PNP.Sokolov24RandomLogCNFCuttingPlanes
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/-!
# RSSY25 Random `(log n)`-CNF Partition Cleanup, Yao Averaging, and Linear Communication Bounds

This module completes the core proof pipeline of Riazanov, Sofronova, Sokolov, and Yuan
(ECCC Report TR25-096, `https://eccc.weizmann.ac.il/report/2025/096/`,
`https://doi.org/10.48550/arXiv.2507.12124`) by connecting `PNP.Sokolov24RandomLogCNFCuttingPlanes`
and `PNP.RSSY25ExpanderClosureAndBipartiteCore` to establish **Theorem 4** for random `(log n)`-CNFs:

1. **Binary Entropy Numerical Bounds and Unrestricted `Lemma 6` (Section 1):**
   - Proves tight numerical entropy upper bounds `binEntropy (1 / 5) < 29 / 40` (`0.725`) and
     `binEntropy (1 / 10) < 47 / 100` (`0.47`).
   - Discharges **RSSY25 `Lemma 6`** directly from
     `Sokolov24RandomLogCNFCuttingPlanes.random_deltaCNF_not_expander_quantitative` and extends
     it to ALL `c * log₂ n ≤ Δ ≤ n` (removing any `Δ ≤ (κ / 4) * n` ceiling via `r = max 1 ⌊κ n / Δ⌋`).

2. **`δ`-Good Random Partition Cleanup — `Lemma 8` (Section 2):**
   - Defines `V_x`-heavy and `V_y`-heavy error clauses (`errClausesX`, `errClausesY`) and the
     surviving clause index set `survivingClauses`, constructing the restricted bipartite CNF
     instance `bipartiteRestrict φ side δ`.
   - Proves **RSSY25 `Lemma 8`** via Markov's inequality on `|errClausesX|` and `|errClausesY|`
     (with explicit non-emptiness guard `|errClausesX ∪ errClausesY| < m`), union-bound clause
     falsification probability on `XDom side` and `YDom side`, and bipartite sub-expander
     preservation to rate `(δ / 2) * Δ`.

3. **Yao Averaging and Parametric Linear Randomized Communication Lower Bound (Section 3):**
   - Proves finite Yao averaging (`yao_avg_search_exists`) from `PubRandProtocol` to
     `DetCommProtocol`, maps protocol outputs onto `survivingClauses` with fallback clause
     `⟨0, hψ⟩`, and invokes `bipartite_cnf_comm_error_le` (`Theorem 7`).
   - Combines **Chvátal–Szemerédi** (`random_deltaCNF_sat_prob_le`), **Lemma 6**, **Lemma 8**,
     and **Theorem 7** into a single parametric randomized communication lower bound
     (`rssy25_random_cnf_comm_lb_parametric`) covering ALL `c, δ, γ, τ` satisfying
     `c * (1 - δ - H(δ) - τ) > 1` and `c * γ * δ > 4`.

4. **Concrete `Theorem 4` Instantiations (`c ≥ 40` and `c > 800`, Section 4):**
   - Instantiates the paper's `c > 800` regime (`δ = 1 / 10, α = 1 / 20, γ = 1 / 20`,
     `rssy25_theorem4_c_gt_800`).
   - Closes the tightened `c ≥ 40` regime (`δ = 1 / 5, α = 1 / 10, γ = 4 / 5`,
     `rssy25_theorem4_c_ge_40`), where `1 - 1/5 - H(1/5) > 3/40` gives `c * (3/40) ≥ 3 > 1`
     and `γ * α = 2/25` gives `γ * α * c / 2 ≥ 8/5 > 1`.
   - Packages a non-vacuous canonical unsatisfiable `40 * ⌈log₂ n⌉`-CNF instantiation
     (`rssy25_theorem4_canonical_log_cnf`).

## References

- Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, and Weiqiang Yuan (2025),
  *Searching for Falsified Clause in Random `(log n)`-CNFs is Hard for Randomized Communication*,
  ECCC Report TR25-096 (`https://eccc.weizmann.ac.il/report/2025/096/`,
  `https://doi.org/10.48550/arXiv.2507.12124`).
- Dmitry Sokolov (2024), *Random `(log n)`-CNF Are Hard for Cutting Planes (Again)*,
  *STOC 2024*, pp. 2008–2015 (`https://doi.org/10.1145/3618260.3649636`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RSSY25RandomCNFPartitionCore

open scoped BigOperators Classical
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Clause)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open CommunicationComplexityClassesCore
  (PubRandProtocol countFin protMapOut protMapOut_eval protMapOut_ccCost)
open PNP.Sokolov24TwoWidthTriangleDAGCore
open PNP.Sokolov24BottleneckCountingLB
open PNP.Sokolov24RandomLogCNFCuttingPlanes
open PNP.RSSY25AdaptiveBernsteinAndSubcubeCore
open PNP.RSSY25ExpanderClosureAndBipartiteCore

/-! ## Section 1: Numerical Binary Entropy Bounds and Unrestricted `Lemma 6` -/

section EntropyAndExpanderCore

/-- Tight rational bound `binEntropy (1 / 5) < 29 / 40` (`= 0.725`), proved via
`5 ^ 40 < 2 ^ 29 * 4 ^ 32 = 2 ^ 93`. -/
theorem binEntropy_one_fifth_lt : binEntropy (1 / 5 : ℝ) < 29 / 40 := by
  have hnot : ¬ ((1 / 5 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 5 : ℝ)) := by norm_num
  unfold binEntropy
  simp only [hnot, ↓reduceIte]
  have hpow : ((5 : ℝ) ^ 40) / ((4 : ℝ) ^ 32) < (2 : ℝ) ^ 29 := by norm_num
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at hlog
  norm_num at hlog
  have ha : Real.logb 2 (1 / 5 : ℝ) = -Real.logb 2 5 := by
    rw [one_div, Real.logb_inv]
  have hb : Real.logb 2 (1 - 1 / 5 : ℝ) = Real.logb 2 4 - Real.logb 2 5 := by
    have heq : (1 - 1 / 5 : ℝ) = 4 / 5 := by norm_num
    rw [heq, Real.logb_div (by norm_num) (by norm_num)]
  rw [ha, hb]
  linarith

/-- Tight rational bound `binEntropy (1 / 10) < 47 / 100` (`= 0.47`), proved via
`10 ^ 100 < 2 ^ 47 * 9 ^ 90`. -/
theorem binEntropy_one_tenth_lt : binEntropy (1 / 10 : ℝ) < 47 / 100 := by
  have hnot : ¬ ((1 / 10 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 10 : ℝ)) := by norm_num
  unfold binEntropy
  simp only [hnot, ↓reduceIte]
  have hpow : ((10 : ℝ) ^ 100) / ((9 : ℝ) ^ 90) < (2 : ℝ) ^ 47 := by norm_num
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at hlog
  norm_num at hlog
  have ha : Real.logb 2 (1 / 10 : ℝ) = -Real.logb 2 10 := by
    rw [one_div, Real.logb_inv]
  have hb : Real.logb 2 (1 - 1 / 10 : ℝ) = Real.logb 2 9 - Real.logb 2 10 := by
    have heq : (1 - 1 / 10 : ℝ) = 9 / 10 := by norm_num
    rw [heq, Real.logb_div (by norm_num) (by norm_num)]
  rw [ha, hb]
  linarith

/-- Convert `Sokolov24.IsBipartiteExpander` to `RSSY25.IsBipartiteGraphExpander` on clause
variable neighborhoods. -/
theorem isBipartiteExpander_to_graph {n m r Δ : Nat} {φ : IndexedCNF n m} {c_exp : ℝ}
    (hexp : IsBipartiteExpander φ r Δ c_exp) :
    IsBipartiteGraphExpander (fun i => clauseVars (φ i)) r Δ c_exp where
  deg_le := hexp.deg_le
  expands := hexp.expands

/-- Elementary logarithmic growth threshold: for any `η > 0`, `Real.logb 2 n ≤ n ^ η` for all
sufficiently large `n`. -/
theorem logb_two_le_rpow_const {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ η := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C' : ℝ := 2 / (η * Real.log 2)
  have hC'_pos : 0 < C' := by positivity
  let N₀ : Nat := max 2 (Nat.ceil (C' ^ (2 / η)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_step : Real.log (n : ℝ) ≤ (2 / η) * (n : ℝ) ^ (η / 2) := by
    have h1 : Real.log ((n : ℝ) ^ (η / 2)) ≤ (n : ℝ) ^ (η / 2) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    rw [Real.log_rpow hnpos] at h1
    have hdiv : Real.log (n : ℝ) ≤ (n : ℝ) ^ (η / 2) / (η / 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [show (n : ℝ) ^ (η / 2) / (η / 2) = (2 / η) * (n : ℝ) ^ (η / 2) by ring]
  have hlogb_step : Real.logb 2 (n : ℝ) ≤ C' * (n : ℝ) ^ (η / 2) := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    dsimp only [C']
    have h1 : 2 / (η * Real.log 2) * (n : ℝ) ^ (η / 2) * Real.log 2 =
        (2 / η) * (n : ℝ) ^ (η / 2) := by
      field_simp [ne_of_gt hlog2_pos, ne_of_gt hη]
    linarith
  have hC'_le : C' ≤ (n : ℝ) ^ (η / 2) := by
    have hceil : C' ^ (2 / η) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have hpow := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0 ≤ η / 2)
    rw [← Real.rpow_mul (le_of_lt hC'_pos)] at hpow
    have h1 : (2 / η) * (η / 2) = 1 := by field_simp [ne_of_gt hη]
    rwa [h1, Real.rpow_one] at hpow
  calc Real.logb 2 (n : ℝ)
      ≤ C' * (n : ℝ) ^ (η / 2) := hlogb_step
    _ ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) :=
        mul_le_mul_of_nonneg_right hC'_le (by positivity)
    _ = (n : ℝ) ^ η := by rw [← Real.rpow_add hnpos]; congr 1; ring

private theorem rpow_neg_mul_le_of_ge {n : Nat} {A e B : ℝ}
    (hn1 : 1 ≤ n) (hA : 0 < A) (he : 0 < e) (hB : 0 < B)
    (hge : Nat.ceil ((A / B) ^ (1 / e)) ≤ n) :
    A * (n : ℝ) ^ (-e) ≤ B := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h1 : (A / B) ^ (1 / e) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hge)
  have h2 := Real.rpow_le_rpow (by positivity) h1 (le_of_lt he)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt he), Real.rpow_one] at h2
  rw [Real.rpow_neg (le_of_lt hnpos), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hB)
  have heq : B * (A / B) = A := by field_simp [ne_of_gt hB]
  linarith

/-- **Unrestricted Random `Δ`-CNF Expander Lemma (`Lemma 6` of RSSY25):**
discharged directly from `Sokolov24RandomLogCNFCuttingPlanes.random_deltaCNF_not_expander_quantitative`
and extended uniformly to ALL `c * log₂ n ≤ Δ ≤ n` via `r = max 1 ⌊κ * n / Δ⌋`, where
`κ = 2 ^ (-(3 * c + 2) / (η * c))`. In particular, `1 ≤ r`, `r ≤ n`, `(κ / 2) * n ≤ r * Δ`,
and the non-expander fraction of `𝔉(m, n, Δ)` is at most `18 * α ^ 2 / n ^ 2`. -/
theorem rssy25_lem6_random_cnf_expander {n m Δ : Nat}
    (hn : 1 ≤ n) (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n)
    {α c η : ℝ} (hα : 0 < α) (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hΔ_log : c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ))
    (hm_ub : (m : ℝ) ≤ α * (n : ℝ) * (2 : ℝ) ^ Δ)
    (hn_big : 6 * α ≤ (n : ℝ)) :
    let κ : ℝ := (2 : ℝ) ^ (-(3 * c + 2) / (η * c))
    let r : Nat := max 1 (Nat.floor (κ * (n : ℝ) / (Δ : ℝ)))
    1 ≤ r ∧ (r : ℝ) ≤ (n : ℝ) ∧ (κ / 2) * (n : ℝ) ≤ (r : ℝ) * (Δ : ℝ) ∧
    ((Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - η) * (Δ : ℝ)))).card : ℝ) /
      (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤ 18 * α ^ 2 / (n : ℝ) ^ 2 := by
  intro κ r
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
  have hκ0 : 0 < κ := by dsimp only [κ]; positivity
  have hκ1 : κ ≤ 1 := by
    dsimp only [κ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by
    by_cases hlt : κ * (n : ℝ) / (Δ : ℝ) < 1
    · have hfl0 : Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) = 0 := Nat.floor_eq_zero.mpr hlt
      have hr_eq : r = 1 := by simp [r, hfl0]
      rw [hr_eq, Nat.cast_one]
      exact_mod_cast hn
    · push Not at hlt
      have hfl1 : 1 ≤ Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) := Nat.le_floor (by exact_mod_cast hlt)
      have hr_eq : r = Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) := max_eq_right hfl1
      rw [hr_eq]
      have hfl_le : (Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) : ℝ) ≤ κ * (n : ℝ) / (Δ : ℝ) :=
        Nat.floor_le (by positivity)
      have hΔge1 : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ1
      have hdiv_le : κ * (n : ℝ) / (Δ : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ hΔpos]
        nlinarith
      exact le_trans hfl_le hdiv_le
  have hrΔ : (κ / 2) * (n : ℝ) ≤ (r : ℝ) * (Δ : ℝ) := by
    by_cases hlt2 : κ * (n : ℝ) / (Δ : ℝ) < 2
    · have h1r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
      have hκΔ : (κ / 2) * (n : ℝ) < (Δ : ℝ) := by
        have := (div_lt_iff₀ hΔpos).mp hlt2
        linarith
      nlinarith
    · push Not at hlt2
      have h1fl : 1 ≤ Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) := Nat.le_floor (by linarith)
      have hr_ge : κ * (n : ℝ) / (Δ : ℝ) - 1 < (r : ℝ) := by
        have hEq : r = Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) := max_eq_right h1fl
        rw [hEq]
        exact Nat.sub_one_lt_floor _
      have hr_ge_half : (κ * (n : ℝ) / (Δ : ℝ)) / 2 ≤ (r : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right hr_ge_half (le_of_lt hΔpos)
      have hl : (κ * (n : ℝ) / (Δ : ℝ)) / 2 * (Δ : ℝ) = (κ / 2) * (n : ℝ) := by
        field_simp [ne_of_gt hΔpos]
      linarith
  refine ⟨hr1, hr_le_n, hrΔ, ?_⟩
  by_cases hlt : κ * (n : ℝ) / (Δ : ℝ) < 1
  · have hfl0 : Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) = 0 := Nat.floor_eq_zero.mpr hlt
    have hr_eq : r = 1 := by simp [r, hfl0]
    have hEmpty : Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - η) * (Δ : ℝ))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro φ _ hnot
      apply hnot
      refine ⟨fun i => ?_, fun S hSr => ?_⟩
      · simp only [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause]; exact le_refl Δ
      · rw [hr_eq] at hSr
        by_cases hS0 : S.card = 0
        · rw [hS0, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
        · have hS1 : S.card = 1 := by omega
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
          have hcard_i : (({i} : Finset (Fin m)).biUnion
              (fun j => clauseVars (φ.toIndexedCNF j))).card = Δ := by
            rw [Finset.singleton_biUnion]
            exact card_clauseVars_deltaClause _
          have hge : (1 - η) * (Δ : ℝ) ≤
              ((({i} : Finset (Fin m)).biUnion
                (fun j => clauseVars (φ.toIndexedCNF j))).card : ℝ) := by
            rw [hcard_i]
            exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
          simpa using hge
    rw [hEmpty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · push Not at hlt
    have hfl1 : 1 ≤ Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) := Nat.le_floor (by exact_mod_cast hlt)
    have hr_eq : r = Nat.floor (κ * (n : ℝ) / (Δ : ℝ)) := max_eq_right hfl1
    have hr_ub : (r : ℝ) ≤ κ * (n : ℝ) / (Δ : ℝ) := by
      rw [hr_eq]
      exact Nat.floor_le (by positivity)
    exact random_deltaCNF_not_expander_quantitative hn hΔ1 hΔn hα hc hη0 hη1
      hΔ_log hm_ub hr_ub hn_big

end EntropyAndExpanderCore

/-! ## Section 2: `δ`-Good Random Partition Cleanup — `Lemma 8` -/

section PartitionCleanup

/-- Clauses of `φ` with more than `(1 - δ) * Δ` variables on Alice's side (`side v = false`),
equivalently fewer than `δ * Δ` variables on Bob's side. -/
noncomputable def errClausesX {n m Δ : Nat} (φ : DeltaCNF n m Δ) (side : Fin n → Bool) (δ : ℝ) :
    Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m =>
    (1 - δ) * (Δ : ℝ) < ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ))

/-- Clauses of `φ` with more than `(1 - δ) * Δ` variables on Bob's side (`side v = true`),
equivalently fewer than `δ * Δ` variables on Alice's side. -/
noncomputable def errClausesY {n m Δ : Nat} (φ : DeltaCNF n m Δ) (side : Fin n → Bool) (δ : ℝ) :
    Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m =>
    (1 - δ) * (Δ : ℝ) < ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ))

/-- Balanced surviving clauses `[m] \ (Err_X ∪ Err_Y)` having at least `δ * Δ` variables on each
side of `(V_x, V_y)`. -/
noncomputable def survivingClauses {n m Δ : Nat} (φ : DeltaCNF n m Δ) (side : Fin n → Bool)
    (δ : ℝ) : Finset (Fin m) :=
  Finset.univ \ (errClausesX φ side δ ∪ errClausesY φ side δ)

private theorem mem_errClausesX_iff_y_lt {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (side : Fin n → Bool) (δ : ℝ) (i : Fin m) :
    i ∈ errClausesX φ side δ ↔ ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ) := by
  have hsum : ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) +
      ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) = (Δ : ℝ) := by
    have hnat := card_clauseVarsX_add_Y side (φ.toIndexedCNF i)
    rw [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause] at hnat
    exact_mod_cast hnat
  simp only [errClausesX, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h <;> linarith

private theorem mem_errClausesY_iff_x_lt {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (side : Fin n → Bool) (δ : ℝ) (i : Fin m) :
    i ∈ errClausesY φ side δ ↔ ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ) := by
  have hsum : ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) +
      ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) = (Δ : ℝ) := by
    have hnat := card_clauseVarsX_add_Y side (φ.toIndexedCNF i)
    rw [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause] at hnat
    exact_mod_cast hnat
  simp only [errClausesY, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro h <;> linarith

/-- Canonical sorted index map from `Fin (survivingClauses φ side δ).card` into `Fin m`. -/
noncomputable def survivingIdx {n m Δ : Nat} (φ : DeltaCNF n m Δ) (side : Fin n → Bool) (δ : ℝ)
    (k : Fin (survivingClauses φ side δ).card) : Fin m :=
  let sorted := (survivingClauses φ side δ).sort (· ≤ ·)
  have hlen : sorted.length = (survivingClauses φ side δ).card := Finset.length_sort (· ≤ ·)
  sorted[k.val]'(by rw [hlen]; exact k.isLt)

private theorem survivingIdx_mem {n m Δ : Nat} (φ : DeltaCNF n m Δ) (side : Fin n → Bool) (δ : ℝ)
    (k : Fin (survivingClauses φ side δ).card) :
    survivingIdx φ side δ k ∈ survivingClauses φ side δ := by
  dsimp only [survivingIdx]
  exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)

private theorem survivingIdx_inj {n m Δ : Nat} (φ : DeltaCNF n m Δ) (side : Fin n → Bool) (δ : ℝ) :
    Function.Injective (survivingIdx φ side δ) := by
  intro k₁ k₂ h
  have hnd : ((survivingClauses φ side δ).sort (· ≤ ·)).Nodup :=
    Finset.sort_nodup (survivingClauses φ side δ) (· ≤ ·)
  dsimp only [survivingIdx] at h
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp h
  exact Fin.ext hidx

private theorem exists_survivingIdx {n m Δ : Nat} (φ : DeltaCNF n m Δ) (side : Fin n → Bool)
    (δ : ℝ) {i : Fin m} (hi : i ∈ survivingClauses φ side δ) :
    ∃ k : Fin (survivingClauses φ side δ).card, survivingIdx φ side δ k = i := by
  let sorted := (survivingClauses φ side δ).sort (· ≤ ·)
  have hlen : sorted.length = (survivingClauses φ side δ).card := Finset.length_sort (· ≤ ·)
  have him : i ∈ sorted := (Finset.mem_sort (r := (· ≤ ·))).mpr hi
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem him
  exact ⟨⟨idx, by omega⟩, hget⟩

/-- Restricted bipartite CNF instance induced by `survivingClauses φ side δ` on Alice's side
`{v : Fin n // side v = false}` and Bob's side `{v : Fin n // side v = true}`. -/
noncomputable def bipartiteRestrict {n m Δ : Nat} (φ : DeltaCNF n m Δ) (side : Fin n → Bool) (δ : ℝ) :
    BipartiteCNFInstance {v : Fin n // side v = false} {v : Fin n // side v = true}
      (survivingClauses φ side δ).card where
  nbrsX k := Finset.univ.filter (fun v =>
    v.1 ∈ clauseVars (φ.toIndexedCNF (survivingIdx φ side δ k)))
  nbrsY k := Finset.univ.filter (fun v =>
    v.1 ∈ clauseVars (φ.toIndexedCNF (survivingIdx φ side δ k)))
  rectX k := clauseRectX side (φ.toIndexedCNF (survivingIdx φ side δ k))
  rectY k := clauseRectY side (φ.toIndexedCNF (survivingIdx φ side δ k))
  rectX_const k x₁ hx₁ x₂ hx₂ v hv := by
    have hmem : v.1 ∈ clauseVars (φ.toIndexedCNF (survivingIdx φ side δ k)) :=
      (Finset.mem_filter.mp hv).2
    simp only [clauseVars, List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨l, hl, hvar⟩
    have hside : side l.var = false := by rw [hvar]; exact v.2
    have hveq : v = ⟨l.var, hside⟩ := Subtype.ext hvar.symm
    rw [hveq, mem_clauseRectX_lit_eq hx₁ hl hside, mem_clauseRectX_lit_eq hx₂ hl hside]
  rectY_const k y₁ hy₁ y₂ hy₂ w hw := by
    have hmem : w.1 ∈ clauseVars (φ.toIndexedCNF (survivingIdx φ side δ k)) :=
      (Finset.mem_filter.mp hw).2
    simp only [clauseVars, List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨l, hl, hvar⟩
    have hside : side l.var = true := by rw [hvar]; exact w.2
    have hweq : w = ⟨l.var, hside⟩ := Subtype.ext hvar.symm
    rw [hweq, mem_clauseRectY_lit_eq hy₁ hl hside, mem_clauseRectY_lit_eq hy₂ hl hside]

/-- Equivalence between `bipartiteRestrict` falsification and falsification of clause
`survivingIdx φ side δ k` of `φ` on `combineAssign side x y`. -/
theorem bipartiteRestrict_falsifies_iff {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (side : Fin n → Bool) (δ : ℝ) (x : XDom side) (y : YDom side)
    (k : Fin (survivingClauses φ side δ).card) :
    (bipartiteRestrict φ side δ).falsifies x y k = true ↔
      (φ.toIndexedCNF (survivingIdx φ side δ k)).eval (combineAssign side x y) = false := by
  rw [BipartiteCNFInstance.falsifies_eq_true_iff]
  exact mem_clauseRect_iff side (φ.toIndexedCNF (survivingIdx φ side δ k)) x y

/-- Predicate defining a `δ`-good variable partition `side` for `φ` at error budget `ε_err`:
1. `survivingClauses φ side δ` is nonempty (so restriction avoids empty clause sets),
2. At most `ε_err` fraction of `x : XDom side` fail to satisfy all `errClausesX` clauses,
3. At most `ε_err` fraction of `y : YDom side` fail to satisfy all `errClausesY` clauses,
4. Both `nbrsX` and `nbrsY` of `bipartiteRestrict` are `(r, Δ, (δ / 2) * Δ)`-expanders. -/
def IsGoodPartitionRSSY {n m Δ : Nat} (φ : DeltaCNF n m Δ) (r : Nat) (δ ε_err : ℝ)
    (side : Fin n → Bool) : Prop :=
  (survivingClauses φ side δ).Nonempty ∧
  ((Finset.univ.filter (fun x : XDom side =>
      ∃ i ∈ errClausesX φ side δ, clauseSatX side (φ.toIndexedCNF i) x = false)).card : ℝ) ≤
    ε_err * (Fintype.card (XDom side) : ℝ) ∧
  ((Finset.univ.filter (fun y : YDom side =>
      ∃ i ∈ errClausesY φ side δ, clauseSatY side (φ.toIndexedCNF i) y = false)).card : ℝ) ≤
    ε_err * (Fintype.card (YDom side) : ℝ) ∧
  IsBipartiteGraphExpander (bipartiteRestrict φ side δ).nbrsX r Δ ((δ / 2) * (Δ : ℝ)) ∧
  IsBipartiteGraphExpander (bipartiteRestrict φ side δ).nbrsY r Δ ((δ / 2) * (Δ : ℝ))

private theorem falsify_errX_prob_le {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (side : Fin n → Bool) {δ T_err : ℝ}
    (hcard : ((errClausesX φ side δ).card : ℝ) ≤ T_err) :
    ((Finset.univ.filter (fun x : XDom side =>
        ∃ i ∈ errClausesX φ side δ, clauseSatX side (φ.toIndexedCNF i) x = false)).card : ℝ) ≤
      (T_err * (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ))) * (Fintype.card (XDom side) : ℝ) := by
  let badX := Finset.univ.filter (fun x : XDom side =>
    ∃ i ∈ errClausesX φ side δ, clauseSatX side (φ.toIndexedCNF i) x = false)
  have hbad_sub : badX ⊆ (errClausesX φ side δ).biUnion
      (fun i => clauseRectX side (φ.toIndexedCNF i)) := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi, hf⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf⟩⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by positivity
  have hterm : ∀ i ∈ errClausesX φ side δ, ((clauseRectX side (φ.toIndexedCNF i)).card : ℝ) ≤
      (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (XDom side) : ℝ) := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    have hmul := card_clauseRectX_le side (φ.toIndexedCNF i)
    have hmul_r : (2 : ℝ) ^ (clauseVarsX side (φ.toIndexedCNF i)).card *
        ((clauseRectX side (φ.toIndexedCNF i)).card : ℝ) ≤ (Fintype.card (XDom side) : ℝ) := by
      rw [card_xDom]; exact_mod_cast hmul
    have hpow : (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) ≤
        (2 : ℝ) ^ (clauseVarsX side (φ.toIndexedCNF i)).card := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlt)
    have hprod : (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) *
        ((clauseRectX side (φ.toIndexedCNF i)).card : ℝ) ≤ (Fintype.card (XDom side) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hpow
        (Nat.cast_nonneg (clauseRectX side (φ.toIndexedCNF i)).card)
      linarith
    have hinv : ((2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)))⁻¹ = (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc ((clauseRectX side (φ.toIndexedCNF i)).card : ℝ)
        ≤ (Fintype.card (XDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) :=
          (le_div_iff₀' h2pos).mpr hprod
      _ = (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (XDom side) : ℝ) := by
          rw [div_eq_mul_inv, hinv, mul_comm]
  have hsum_bad : (badX.card : ℝ) ≤
      ((errClausesX φ side δ).card : ℝ) *
        ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (XDom side) : ℝ)) := by
    calc (badX.card : ℝ)
        ≤ ∑ i ∈ errClausesX φ side δ, ((clauseRectX side (φ.toIndexedCNF i)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ errClausesX φ side δ,
            ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (XDom side) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((errClausesX φ side δ).card : ℝ) *
            ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (XDom side) : ℝ)) := by simp
  calc (badX.card : ℝ)
      ≤ ((errClausesX φ side δ).card : ℝ) *
          ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (XDom side) : ℝ)) := hsum_bad
    _ ≤ T_err * ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (XDom side) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (T_err * (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ))) * (Fintype.card (XDom side) : ℝ) := by ring

private theorem falsify_errY_prob_le {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (side : Fin n → Bool) {δ T_err : ℝ}
    (hcard : ((errClausesY φ side δ).card : ℝ) ≤ T_err) :
    ((Finset.univ.filter (fun y : YDom side =>
        ∃ i ∈ errClausesY φ side δ, clauseSatY side (φ.toIndexedCNF i) y = false)).card : ℝ) ≤
      (T_err * (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ))) * (Fintype.card (YDom side) : ℝ) := by
  let badY := Finset.univ.filter (fun y : YDom side =>
    ∃ i ∈ errClausesY φ side δ, clauseSatY side (φ.toIndexedCNF i) y = false)
  have hbad_sub : badY ⊆ (errClausesY φ side δ).biUnion
      (fun i => clauseRectY side (φ.toIndexedCNF i)) := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨i, hi, hf⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hf⟩⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by positivity
  have hterm : ∀ i ∈ errClausesY φ side δ, ((clauseRectY side (φ.toIndexedCNF i)).card : ℝ) ≤
      (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (YDom side) : ℝ) := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    have hmul := card_clauseRectY_le side (φ.toIndexedCNF i)
    have hmul_r : (2 : ℝ) ^ (clauseVarsY side (φ.toIndexedCNF i)).card *
        ((clauseRectY side (φ.toIndexedCNF i)).card : ℝ) ≤ (Fintype.card (YDom side) : ℝ) := by
      rw [card_yDom]; exact_mod_cast hmul
    have hpow : (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) ≤
        (2 : ℝ) ^ (clauseVarsY side (φ.toIndexedCNF i)).card := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlt)
    have hprod : (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) *
        ((clauseRectY side (φ.toIndexedCNF i)).card : ℝ) ≤ (Fintype.card (YDom side) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hpow
        (Nat.cast_nonneg (clauseRectY side (φ.toIndexedCNF i)).card)
      linarith
    have hinv : ((2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)))⁻¹ = (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) := by
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc ((clauseRectY side (φ.toIndexedCNF i)).card : ℝ)
        ≤ (Fintype.card (YDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) :=
          (le_div_iff₀' h2pos).mpr hprod
      _ = (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (YDom side) : ℝ) := by
          rw [div_eq_mul_inv, hinv, mul_comm]
  have hsum_bad : (badY.card : ℝ) ≤
      ((errClausesY φ side δ).card : ℝ) *
        ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (YDom side) : ℝ)) := by
    calc (badY.card : ℝ)
        ≤ ∑ i ∈ errClausesY φ side δ, ((clauseRectY side (φ.toIndexedCNF i)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ errClausesY φ side δ,
            ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (YDom side) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((errClausesY φ side δ).card : ℝ) *
            ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (YDom side) : ℝ)) := by simp
  calc (badY.card : ℝ)
      ≤ ((errClausesY φ side δ).card : ℝ) *
          ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (YDom side) : ℝ)) := hsum_bad
    _ ≤ T_err * ((2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) * (Fintype.card (YDom side) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (T_err * (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ))) * (Fintype.card (YDom side) : ℝ) := by ring

/-- Sub-expander preservation on `bipartiteRestrict φ side δ`: every `(r, Δ, (1 - δ / 2) * Δ)`-
expander `φ` yields `(r, Δ, (δ / 2) * Δ)`-bipartite graph expanders on both `nbrsX` and `nbrsY`. -/
theorem bipartiteRestrict_expanders {n m r Δ : Nat} {φ : DeltaCNF n m Δ} {δ : ℝ}
    (hexp : IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (side : Fin n → Bool) :
    IsBipartiteGraphExpander (bipartiteRestrict φ side δ).nbrsX r Δ ((δ / 2) * (Δ : ℝ)) ∧
    IsBipartiteGraphExpander (bipartiteRestrict φ side δ).nbrsY r Δ ((δ / 2) * (Δ : ℝ)) := by
  have hproj_base : ∀ (U : Finset (Fin m)),
      U ⊆ survivingClauses φ side δ → U.card ≤ r →
      (δ / 2) * (Δ : ℝ) * (U.card : ℝ) ≤
        ((U.biUnion (fun i => clauseVarsX side (φ.toIndexedCNF i))).card : ℝ) ∧
      (δ / 2) * (Δ : ℝ) * (U.card : ℝ) ≤
        ((U.biUnion (fun i => clauseVarsY side (φ.toIndexedCNF i))).card : ℝ) := by
    intro U hU_sub hU_r
    let N := U.biUnion (fun i => clauseVars (φ.toIndexedCNF i))
    let Nx := U.biUnion (fun i => clauseVarsX side (φ.toIndexedCNF i))
    let Ny := U.biUnion (fun i => clauseVarsY side (φ.toIndexedCNF i))
    have hdisj : Disjoint Nx Ny := by
      rw [Finset.disjoint_left]
      intro v hvx hvy
      rcases Finset.mem_biUnion.mp hvx with ⟨i, _, hvi⟩
      rcases Finset.mem_biUnion.mp hvy with ⟨j, _, hvj⟩
      have h1 := (Finset.mem_filter.mp hvi).2
      have h2 := (Finset.mem_filter.mp hvj).2
      rw [h1] at h2; cases h2
    have hunion : Nx ∪ Ny = N := by
      ext v
      simp only [Nx, Ny, N, Finset.mem_union, Finset.mem_biUnion, clauseVarsX, clauseVarsY,
        Finset.mem_filter]
      constructor
      · rintro (⟨i, hi, hv, _⟩ | ⟨i, hi, hv, _⟩) <;> exact ⟨i, hi, hv⟩
      · rintro ⟨i, hi, hv⟩
        cases hsv : side v
        · exact Or.inl ⟨i, hi, hv, rfl⟩
        · exact Or.inr ⟨i, hi, hv, rfl⟩
    have hsplit : (Nx.card : ℝ) + (Ny.card : ℝ) = (N.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion] : Nx.card + Ny.card = N.card)
    have hNy_le : (Ny.card : ℝ) ≤ (1 - δ) * (Δ : ℝ) * (U.card : ℝ) := by
      have hsubadd : (Ny.card : ℝ) ≤ ∑ i ∈ U, ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : Ny.card ≤ ∑ i ∈ U, (clauseVarsY side (φ.toIndexedCNF i)).card)
      have hterm : ∀ i ∈ U, ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) ≤ (1 - δ) * (Δ : ℝ) := by
        intro i hiU
        have hnot : i ∉ errClausesX φ side δ ∪ errClausesY φ side δ :=
          (Finset.mem_sdiff.mp (hU_sub hiU)).2
        have hXge : δ * (Δ : ℝ) ≤ ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hnot (Finset.mem_union_right _ ((mem_errClausesY_iff_x_lt φ side δ i).mpr hlt))
        have hsum_r : ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) +
            ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) = (Δ : ℝ) := by
          have hnat := card_clauseVarsX_add_Y side (φ.toIndexedCNF i)
          rw [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause] at hnat
          exact_mod_cast hnat
        linarith
      calc (Ny.card : ℝ)
          ≤ ∑ i ∈ U, ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) := hsubadd
        _ ≤ ∑ _i ∈ U, (1 - δ) * (Δ : ℝ) := Finset.sum_le_sum hterm
        _ = (1 - δ) * (Δ : ℝ) * (U.card : ℝ) := by simp [mul_comm]
    have hNx_le : (Nx.card : ℝ) ≤ (1 - δ) * (Δ : ℝ) * (U.card : ℝ) := by
      have hsubadd : (Nx.card : ℝ) ≤ ∑ i ∈ U, ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : Nx.card ≤ ∑ i ∈ U, (clauseVarsX side (φ.toIndexedCNF i)).card)
      have hterm : ∀ i ∈ U, ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) ≤ (1 - δ) * (Δ : ℝ) := by
        intro i hiU
        have hnot : i ∉ errClausesX φ side δ ∪ errClausesY φ side δ :=
          (Finset.mem_sdiff.mp (hU_sub hiU)).2
        have hYge : δ * (Δ : ℝ) ≤ ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hnot (Finset.mem_union_left _ ((mem_errClausesX_iff_y_lt φ side δ i).mpr hlt))
        have hsum_r : ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) +
            ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) = (Δ : ℝ) := by
          have hnat := card_clauseVarsX_add_Y side (φ.toIndexedCNF i)
          rw [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause] at hnat
          exact_mod_cast hnat
        linarith
      calc (Nx.card : ℝ)
          ≤ ∑ i ∈ U, ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) := hsubadd
        _ ≤ ∑ _i ∈ U, (1 - δ) * (Δ : ℝ) := Finset.sum_le_sum hterm
        _ = (1 - δ) * (Δ : ℝ) * (U.card : ℝ) := by simp [mul_comm]
    have hN_ge : (1 - δ / 2) * (Δ : ℝ) * (U.card : ℝ) ≤ (N.card : ℝ) := hexp.expands U hU_r
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨fun k => ?_, fun T hT => ?_⟩, ⟨fun k => ?_, fun T hT => ?_⟩⟩
  · have hbij : ((bipartiteRestrict φ side δ).nbrsX k).card =
        (clauseVarsX side (φ.toIndexedCNF (survivingIdx φ side δ k))).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        exact ⟨⟨w, hw'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1⟩, rfl⟩
    rw [hbij]
    have hsum := card_clauseVarsX_add_Y side (φ.toIndexedCNF (survivingIdx φ side δ k))
    exact le_trans (Nat.le_add_right _ _) (hsum.le.trans (hexp.deg_le _))
  · let U := T.image (survivingIdx φ side δ)
    have hU_sub : U ⊆ survivingClauses φ side δ := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      exact survivingIdx_mem φ side δ k
    have hU_card : U.card = T.card :=
      Finset.card_image_of_injective T (survivingIdx_inj φ side δ)
    have hU_r : U.card ≤ r := by rw [hU_card]; exact hT
    have hbij : (T.biUnion (bipartiteRestrict φ side δ).nbrsX).card =
        (U.biUnion (fun i => clauseVarsX side (φ.toIndexedCNF i))).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨k, hk, hvk⟩
        exact Finset.mem_biUnion.mpr ⟨survivingIdx φ side δ k, Finset.mem_image_of_mem _ hk,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvk).2, v.2⟩⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨i, hiU, hwi⟩
        rcases Finset.mem_image.mp hiU with ⟨k, hkT, rfl⟩
        have hw' := Finset.mem_filter.mp hwi
        exact ⟨⟨w, hw'.2⟩, Finset.mem_biUnion.mpr ⟨k, hkT,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1⟩⟩, rfl⟩
    rw [hbij, ← hU_card]
    exact (hproj_base U hU_sub hU_r).1
  · have hbij : ((bipartiteRestrict φ side δ).nbrsY k).card =
        (clauseVarsY side (φ.toIndexedCNF (survivingIdx φ side δ k))).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        exact ⟨⟨w, hw'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1⟩, rfl⟩
    rw [hbij]
    have hsum := card_clauseVarsX_add_Y side (φ.toIndexedCNF (survivingIdx φ side δ k))
    exact le_trans (Nat.le_add_left _ _) (hsum.le.trans (hexp.deg_le _))
  · let U := T.image (survivingIdx φ side δ)
    have hU_sub : U ⊆ survivingClauses φ side δ := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      exact survivingIdx_mem φ side δ k
    have hU_card : U.card = T.card :=
      Finset.card_image_of_injective T (survivingIdx_inj φ side δ)
    have hU_r : U.card ≤ r := by rw [hU_card]; exact hT
    have hbij : (T.biUnion (bipartiteRestrict φ side δ).nbrsY).card =
        (U.biUnion (fun i => clauseVarsY side (φ.toIndexedCNF i))).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨k, hk, hvk⟩
        exact Finset.mem_biUnion.mpr ⟨survivingIdx φ side δ k, Finset.mem_image_of_mem _ hk,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvk).2, v.2⟩⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨i, hiU, hwi⟩
        rcases Finset.mem_image.mp hiU with ⟨k, hkT, rfl⟩
        have hw' := Finset.mem_filter.mp hwi
        exact ⟨⟨w, hw'.2⟩, Finset.mem_biUnion.mpr ⟨k, hkT,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1⟩⟩, rfl⟩
    rw [hbij, ← hU_card]
    exact (hproj_base U hU_sub hU_r).2

private theorem rssy_finite_markov_le {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf_nn : ∀ ω, 0 ≤ f ω) {T ε : ℝ} (hT : 0 < T)
    (hmean : (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) ≤ ε * T) :
    ((Finset.univ.filter (fun ω : Ω => T < f ω)).card : ℝ) / (Fintype.card Ω : ℝ) ≤ ε := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : T * ((Finset.univ.filter (fun ω : Ω => T < f ω)).card : ℝ) ≤ ∑ ω : Ω, f ω := by
    calc T * ((Finset.univ.filter (fun ω : Ω => T < f ω)).card : ℝ)
        = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => T < f ω), T := by simp [mul_comm]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω => T < f ω), f ω :=
          Finset.sum_le_sum fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => hf_nn ω)
  have h2 : T * (((Finset.univ.filter (fun ω : Ω => T < f ω)).card : ℝ) / (Fintype.card Ω : ℝ)) ≤
      T * ε := by
    rw [← mul_div_assoc]
    exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hcard_pos)) (by linarith)
  exact (mul_le_mul_iff_right₀ hT).mp h2

/-- **Bipartite Partition Cleanup Lemma (`Lemma 8` of RSSY25):**
for ANY `(r, Δ, (1 - δ / 2) * Δ)`-expanding `φ : DeltaCNF n m Δ` (`1 ≤ Δ ≤ n`, `1 ≤ m`,
`0 < δ ≤ 1 / 2`) and any threshold `T_err > 0` with `(m : ℝ) * 2 ^ ((H(δ) - 1) * Δ) ≤ ε_mk * T_err`
and `2 * T_err < m`, the fraction of partitions `side : Fin n → Bool` failing
`IsGoodPartitionRSSY φ r δ (T_err * 2 ^ (-(1 - δ) * Δ)) side` is at most `2 * ε_mk`. -/
theorem rssy25_lem8_random_partition {n m r Δ : Nat} (φ : DeltaCNF n m Δ)
    (_hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n) (_hm1 : 1 ≤ m)
    {δ T_err ε_mk : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hT : 0 < T_err) (_hε : 0 < ε_mk)
    (hexp : IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (hmarkov : (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) ≤ ε_mk * T_err)
    (hnonempty : 2 * T_err < (m : ℝ)) :
    let ε_err := T_err * (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ))
    ((Finset.univ.filter (fun side : Fin n → Bool =>
        ¬ IsGoodPartitionRSSY φ r δ ε_err side)).card : ℝ) / (2 : ℝ) ^ n ≤ 2 * ε_mk := by
  intro ε_err
  have htailX : ∀ i : Fin m,
      ((Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
        (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
    intro i
    let S := (φ i).1.1
    have hS : S.card = Δ := (φ i).1.2
    let Iset := (Finset.range (Δ + 1)).filter (fun j : Nat => (j : ℝ) ≤ δ * (Δ : ℝ))
    have hsub :
        Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ)) ⊆
        Iset.biUnion (fun j =>
          Finset.univ.filter (fun side : Fin n → Bool =>
            (S.filter (fun v => side v = false)).card = j)) := by
      intro side hside
      have heq_vars : clauseVarsX side (φ.toIndexedCNF i) = S.filter (fun v => side v = false) := by
        simp [clauseVarsX, DeltaCNF.toIndexedCNF, clauseVars_deltaClause_toClause, S]
      have hlt := (Finset.mem_filter.mp hside).2
      rw [heq_vars] at hlt
      have hle_Δ : (S.filter (fun v => side v = false)).card ≤ Δ := by
        rw [← hS]; exact Finset.card_le_card (Finset.filter_subset _ _)
      exact Finset.mem_biUnion.mpr ⟨(S.filter (fun v => side v = false)).card,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_lt hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ side, rfl⟩⟩
    have hcard_le :
        ((Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) ≤
        (∑ j ∈ Iset, (Nat.choose Δ j : ℝ)) * (2 : ℝ) ^ (n - Δ) := by
      have hnat :
          (Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card ≤
          ∑ j ∈ Iset, Nat.choose Δ j * 2 ^ (n - Δ) := by
        calc _ ≤ ∑ j ∈ Iset, (Finset.univ.filter (fun side : Fin n → Bool =>
                (S.filter (fun v => side v = false)).card = j)).card :=
              le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          _ = ∑ j ∈ Iset, Nat.choose Δ j * 2 ^ (n - Δ) :=
              Finset.sum_congr rfl fun j _ => card_side_filter_subset_eq S hS j
      rw [Finset.sum_mul]
      exact_mod_cast hnat
    have h2n_split : (2 : ℝ) ^ n = (2 : ℝ) ^ Δ * (2 : ℝ) ^ (n - Δ) := by
      rw [← pow_add, Nat.add_sub_of_le hΔn]
    calc ((Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
          (2 : ℝ) ^ n
        ≤ ((∑ j ∈ Iset, (Nat.choose Δ j : ℝ)) * (2 : ℝ) ^ (n - Δ)) /
            ((2 : ℝ) ^ Δ * (2 : ℝ) ^ (n - Δ)) := by
          rw [← h2n_split]
          exact div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = (∑ j ∈ Iset, (Nat.choose Δ j : ℝ)) / (2 : ℝ) ^ Δ := by
          rw [mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ (n - Δ) ≠ 0)]
      _ ≤ (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) / (2 : ℝ) ^ Δ :=
          div_le_div_of_nonneg_right (sum_choose_le_two_pow_binEntropy Δ hδ0 hδhalf) (by positivity)
      _ = (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) Δ, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  have htailY : ∀ i : Fin m,
      ((Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
        (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
    intro i
    have hbij : (Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card =
        (Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card := by
      refine Finset.card_bij (fun side _ v => !side v) ?_ ?_ ?_
      · intro side hside
        have heq : clauseVarsX (fun v => !side v) (φ.toIndexedCNF i) =
            clauseVarsY side (φ.toIndexedCNF i) := by
          ext v; simp [clauseVarsX, clauseVarsY]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact (Finset.mem_filter.mp hside).2⟩
      · intro s₁ _ s₂ _ h
        funext v
        have hv := congrFun h v
        cases h1 : s₁ v <;> cases h2 : s₂ v <;> simp_all
      · intro s hs
        refine ⟨fun v => !s v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by funext v; simp⟩
        have heq : clauseVarsY (fun v => !s v) (φ.toIndexedCNF i) =
            clauseVarsX s (φ.toIndexedCNF i) := by
          ext v; simp [clauseVarsX, clauseVarsY]
        rw [heq]; exact (Finset.mem_filter.mp hs).2
    rw [hbij]
    exact htailX i
  have hcard_side : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
  have hmeanX : (∑ side : Fin n → Bool, ((errClausesX φ side δ).card : ℝ)) /
      (Fintype.card (Fin n → Bool) : ℝ) ≤ ε_mk * T_err := by
    have hswap : ∑ side : Fin n → Bool, ((errClausesX φ side δ).card : ℝ) =
        ∑ i : Fin m, ((Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) := by
      have hcongr : ∀ side : Fin n → Bool, ((errClausesX φ side δ).card : ℝ) =
          ((Finset.univ.filter (fun i : Fin m =>
            ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) := by
        intro side
        exact congrArg Nat.cast (by
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := mem_errClausesX_iff_y_lt φ side δ i
          simpa [errClausesX] using this)
      simp_rw [hcongr, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, hcard_side, Finset.sum_div]
    calc ∑ i : Fin m, ((Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) / (2 : ℝ) ^ n
        ≤ ∑ _i : Fin m, (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) :=
          Finset.sum_le_sum fun i _ => htailY i
      _ = (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by simp
      _ ≤ ε_mk * T_err := hmarkov
  have hmeanY : (∑ side : Fin n → Bool, ((errClausesY φ side δ).card : ℝ)) /
      (Fintype.card (Fin n → Bool) : ℝ) ≤ ε_mk * T_err := by
    have hswap : ∑ side : Fin n → Bool, ((errClausesY φ side δ).card : ℝ) =
        ∑ i : Fin m, ((Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) := by
      have hcongr : ∀ side : Fin n → Bool, ((errClausesY φ side δ).card : ℝ) =
          ((Finset.univ.filter (fun i : Fin m =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) := by
        intro side
        exact congrArg Nat.cast (by
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := mem_errClausesY_iff_x_lt φ side δ i
          simpa [errClausesY] using this)
      simp_rw [hcongr, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, hcard_side, Finset.sum_div]
    calc ∑ i : Fin m, ((Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) / (2 : ℝ) ^ n
        ≤ ∑ _i : Fin m, (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) :=
          Finset.sum_le_sum fun i _ => htailX i
      _ = (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by simp
      _ ≤ ε_mk * T_err := hmarkov
  have hmkX := rssy_finite_markov_le (fun side => ((errClausesX φ side δ).card : ℝ))
    (fun _ => Nat.cast_nonneg _) hT hmeanX
  have hmkY := rssy_finite_markov_le (fun side => ((errClausesY φ side δ).card : ℝ))
    (fun _ => Nat.cast_nonneg _) hT hmeanY
  let badXSide := Finset.univ.filter (fun side : Fin n → Bool => T_err < ((errClausesX φ side δ).card : ℝ))
  let badYSide := Finset.univ.filter (fun side : Fin n → Bool => T_err < ((errClausesY φ side δ).card : ℝ))
  have hsub_bad : Finset.univ.filter (fun side : Fin n → Bool => ¬ IsGoodPartitionRSSY φ r δ ε_err side) ⊆
      badXSide ∪ badYSide := by
    intro side hside
    by_contra hnot
    have hnotX : side ∉ badXSide := fun h => hnot (Finset.mem_union_left _ h)
    have hnotY : side ∉ badYSide := fun h => hnot (Finset.mem_union_right _ h)
    have hX_le : ((errClausesX φ side δ).card : ℝ) ≤ T_err := by
      simpa [badXSide] using hnotX
    have hY_le : ((errClausesY φ side δ).card : ℝ) ≤ T_err := by
      simpa [badYSide] using hnotY
    have hsurv : (survivingClauses φ side δ).Nonempty := by
      have hcard_un : ((errClausesX φ side δ ∪ errClausesY φ side δ).card : ℝ) ≤ 2 * T_err := by
        have hnat : (errClausesX φ side δ ∪ errClausesY φ side δ).card ≤
            (errClausesX φ side δ).card + (errClausesY φ side δ).card :=
          Finset.card_union_le _ _
        have hr : ((errClausesX φ side δ ∪ errClausesY φ side δ).card : ℝ) ≤
            ((errClausesX φ side δ).card : ℝ) + ((errClausesY φ side δ).card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hlt : (errClausesX φ side δ ∪ errClausesY φ side δ).card < m := by
        exact_mod_cast lt_of_le_of_lt hcard_un hnonempty
      have hlt2 : (errClausesX φ side δ ∪ errClausesY φ side δ).card <
          (Finset.univ : Finset (Fin m)).card := by simpa using hlt
      obtain ⟨i, _, hni⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩⟩
    have hexp_both := bipartiteRestrict_expanders hexp side
    exact (Finset.mem_filter.mp hside).2
      ⟨hsurv, falsify_errX_prob_le φ side hX_le, falsify_errY_prob_le φ side hY_le,
        hexp_both.1, hexp_both.2⟩
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ((Finset.univ.filter (fun side : Fin n → Bool =>
          ¬ IsGoodPartitionRSSY φ r δ ε_err side)).card : ℝ) / (2 : ℝ) ^ n
      ≤ ((badXSide ∪ badYSide).card : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_bad)) h2n_pos.le
    _ ≤ ((badXSide.card : ℝ) + (badYSide.card : ℝ)) / (2 : ℝ) ^ n := by
        apply div_le_div_of_nonneg_right _ h2n_pos.le
        exact_mod_cast Finset.card_union_le badXSide badYSide
    _ = (badXSide.card : ℝ) / (Fintype.card (Fin n → Bool) : ℝ) +
          (badYSide.card : ℝ) / (Fintype.card (Fin n → Bool) : ℝ) := by
        rw [hcard_side, add_div]
    _ ≤ ε_mk + ε_mk := add_le_add hmkX hmkY
    _ = 2 * ε_mk := by ring

end PartitionCleanup

/-! ## Section 3: Yao Averaging and Parametric Linear Communication Lower Bound -/

section YaoAndParametricLB

/-- **Finite Yao Averaging for Public-Coin Search Protocols (`yao_avg_search_exists`):**
if a `PubRandProtocol` achieves expected success count `≥ p * R * |VX × VY|` over uniform `(x, y)`
and coins `r : Fin R`, then some deterministic branch `π.prot r₀` succeeds on at least `p`
fraction of all pairs `(x, y) ∈ VX × VY`. -/
theorem yao_avg_search_exists {VX VY : Type} [Fintype VX] [Fintype VY] {m : Nat}
    (P : VX → VY → Fin m → Bool) (π : PubRandProtocol VX VY (Fin m)) (p : ℝ)
    (havg : p * (π.R : ℝ) * (Fintype.card (VX × VY) : ℝ) ≤
      ∑ xy : VX × VY, (countFin (fun r => P xy.1 xy.2 ((π.prot r).eval xy.1 xy.2)) : ℝ)) :
    ∃ r : Fin π.R,
      p * (Fintype.card (VX × VY) : ℝ) ≤
        ((Finset.univ.filter (fun xy : VX × VY => P xy.1 xy.2 ((π.prot r).eval xy.1 xy.2))).card : ℝ) := by
  let f : Fin π.R → ℝ := fun r =>
    ((Finset.univ.filter (fun xy : VX × VY => P xy.1 xy.2 ((π.prot r).eval xy.1 xy.2))).card : ℝ)
  have hswap :
      (∑ xy : VX × VY, (countFin (fun r => P xy.1 xy.2 ((π.prot r).eval xy.1 xy.2)) : ℝ)) =
      ∑ r : Fin π.R, f r := by
    simp only [countFin, f, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap] at havg
  have hsum_le : (∑ r : Fin π.R, p * (Fintype.card (VX × VY) : ℝ)) ≤ ∑ r : Fin π.R, f r := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using havg
  by_contra hnone
  push Not at hnone
  have : Nonempty (Fin π.R) := ⟨⟨0, π.hR⟩⟩
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hnone r
  linarith

/-- **Pointwise Yao Averaging Corollary (`yao_worst_case_search_exists`):**
any `PubRandProtocol` succeeding with probability `≥ p` on every input `(x, y)` yields a
deterministic branch `π.prot r₀` succeeding on at least `p` fraction of uniform pairs. -/
theorem yao_worst_case_search_exists {VX VY : Type} [Fintype VX] [Fintype VY] {m : Nat}
    (P : VX → VY → Fin m → Bool) (π : PubRandProtocol VX VY (Fin m)) (p : ℝ)
    (hwc : ∀ x : VX, ∀ y : VY,
      p * (π.R : ℝ) ≤ (countFin (fun r => P x y ((π.prot r).eval x y)) : ℝ)) :
    ∃ r : Fin π.R,
      p * (Fintype.card (VX × VY) : ℝ) ≤
        ((Finset.univ.filter (fun xy : VX × VY => P xy.1 xy.2 ((π.prot r).eval xy.1 xy.2))).card : ℝ) := by
  apply yao_avg_search_exists
  calc p * (π.R : ℝ) * (Fintype.card (VX × VY) : ℝ)
      = ∑ _xy : VX × VY, p * (π.R : ℝ) := by simp [mul_comm]
    _ ≤ ∑ xy : VX × VY, (countFin (fun r => P xy.1 xy.2 ((π.prot r).eval xy.1 xy.2)) : ℝ) :=
        Finset.sum_le_sum fun xy _ => hwc xy.1 xy.2

/-- **Deterministic Error Reduction from `Search_φ` to `bipartiteRestrict φ side δ` (`Lemma 8` + `Theorem 7`):**
under `IsGoodPartitionRSSY φ r δ ε_err side`, any deterministic protocol `prot` on `(XDom side) × (YDom side)`
of cost `≤ d` with `7 * max d 5 / (1 - γ) ≤ (δ / 2)^2 * r * Δ / 16` falsifies a clause of `φ` on at
most `((28 * max d 5 / ((1 - γ) * (δ / 2) * Δ)) + 1) * 2 ^ (-γ * (δ / 2) * Δ / 2) + exp (-max d 5) + 2 * ε_err`
fraction of uniform inputs `(x, y)`. -/
theorem det_comm_good_partition_error_le {n m r Δ : Nat} (φ : DeltaCNF n m Δ)
    (hr : 1 ≤ r) (hΔ : 1 ≤ Δ) {δ γ ε_err : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) (_hε0 : 0 ≤ ε_err)
    {side : Fin n → Bool} (hgood : IsGoodPartitionRSSY φ r δ ε_err side)
    (prot : DetCommProtocol (XDom side) (YDom side) (Fin m)) {d : Nat}
    (hcost : prot.ccCost ≤ d)
    (hcodim_ub : 7 * ((max d 5 : Nat) : ℝ) / (1 - γ) ≤
      (δ / 2) ^ 2 * (r : ℝ) * (Δ : ℝ) / 16) :
    let d' := max d 5
    ((Finset.univ.filter (fun p : XDom side × YDom side =>
        (φ.toIndexedCNF (prot.eval p.1 p.2)).eval (combineAssign side p.1 p.2) = false)).card : ℝ) ≤
      (((28 * (d' : ℝ) / ((1 - γ) * (δ / 2) * (Δ : ℝ))) + 1) *
          (2 : ℝ) ^ (-γ * (δ / 2) * (Δ : ℝ) / 2) + Real.exp (-(d' : ℝ)) + 2 * ε_err) *
        (Fintype.card (XDom side × YDom side) : ℝ) := by
  intro d'
  rcases hgood with ⟨hsurv_ne, hbadX_le, hbadY_le, hexpX, hexpY⟩
  have hsurv_pos : 0 < (survivingClauses φ side δ).card := Finset.card_pos.mpr hsurv_ne
  let k₀ : Fin (survivingClauses φ side δ).card := ⟨0, hsurv_pos⟩
  let remap : Fin m → Fin (survivingClauses φ side δ).card := fun i =>
    if hi : i ∈ survivingClauses φ side δ then
      Classical.choose (exists_survivingIdx φ side δ hi)
    else k₀
  have hremap_eq : ∀ {i : Fin m}, i ∈ survivingClauses φ side δ →
      survivingIdx φ side δ (remap i) = i := by
    intro i hi
    dsimp only [remap]
    simp only [hi, ↓reduceDIte]
    exact Classical.choose_spec (exists_survivingIdx φ side δ hi)
  let prot' := protMapOut remap prot
  have hcost' : prot'.ccCost ≤ d := by rwa [protMapOut_ccCost]
  have hα0 : 0 < δ / 2 := half_pos hδ0
  have hα1 : δ / 2 ≤ 1 := by linarith
  have hthm7 := bipartite_cnf_comm_error_le (bipartiteRestrict φ side δ) hr hΔ
    hγ0 hγ1 hα0 hα1 hexpX hexpY prot' hcost' hcodim_ub
  let S_all := Finset.univ.filter (fun p : XDom side × YDom side =>
    (φ.toIndexedCNF (prot.eval p.1 p.2)).eval (combineAssign side p.1 p.2) = false)
  let S_inst := Finset.univ.filter (fun p : XDom side × YDom side =>
    (bipartiteRestrict φ side δ).falsifies p.1 p.2 (prot'.eval p.1 p.2))
  let badX := Finset.univ.filter (fun x : XDom side =>
    ∃ i ∈ errClausesX φ side δ, clauseSatX side (φ.toIndexedCNF i) x = false)
  let badY := Finset.univ.filter (fun y : YDom side =>
    ∃ i ∈ errClausesY φ side δ, clauseSatY side (φ.toIndexedCNF i) y = false)
  have hsub : S_all ⊆ S_inst ∪ (badX ×ˢ Finset.univ ∪ Finset.univ ×ˢ badY) := by
    intro ⟨x, y⟩ hp
    have hfal : (φ.toIndexedCNF (prot.eval x y)).eval (combineAssign side x y) = false :=
      (Finset.mem_filter.mp hp).2
    by_cases hx : x ∈ badX
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨hx, Finset.mem_univ y⟩))
    · by_cases hy : y ∈ badY
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_univ x, hy⟩))
      · have hnotX : prot.eval x y ∉ errClausesX φ side δ := by
          intro hiX
          have hx_sat : clauseSatX side (φ.toIndexedCNF (prot.eval x y)) x = true := by
            by_contra hnf
            exact hx (Finset.mem_filter.mpr
              ⟨Finset.mem_univ x, prot.eval x y, hiX, Bool.eq_false_iff.mpr hnf⟩)
          rw [clause_eval_combineAssign, hx_sat, Bool.true_or] at hfal
          cases hfal
        have hnotY : prot.eval x y ∉ errClausesY φ side δ := by
          intro hiY
          have hy_sat : clauseSatY side (φ.toIndexedCNF (prot.eval x y)) y = true := by
            by_contra hnf
            exact hy (Finset.mem_filter.mpr
              ⟨Finset.mem_univ y, prot.eval x y, hiY, Bool.eq_false_iff.mpr hnf⟩)
          rw [clause_eval_combineAssign, hy_sat, Bool.or_true] at hfal
          cases hfal
        have hsurv : prot.eval x y ∈ survivingClauses φ side δ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hnotX, hnotY]⟩
        have hprot'_ev : prot'.eval x y = remap (prot.eval x y) := protMapOut_eval remap prot x y
        have hinst_fal : (bipartiteRestrict φ side δ).falsifies x y (prot'.eval x y) = true := by
          rw [hprot'_ev, bipartiteRestrict_falsifies_iff, hremap_eq hsurv]
          exact hfal
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinst_fal⟩)
  have hcard_le : (S_all.card : ℝ) ≤
      (S_inst.card : ℝ) +
        ((badX.card : ℝ) * (Fintype.card (YDom side) : ℝ) +
          (Fintype.card (XDom side) : ℝ) * (badY.card : ℝ)) := by
    have hnat : S_all.card ≤ S_inst.card +
        (badX.card * Fintype.card (YDom side) + Fintype.card (XDom side) * badY.card) := by
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (badX ×ˢ (Finset.univ : Finset (YDom side)))
        ((Finset.univ : Finset (XDom side)) ×ˢ badY)
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at h2
      omega
    exact_mod_cast hnat
  have hbad_prod_le :
      (badX.card : ℝ) * (Fintype.card (YDom side) : ℝ) +
        (Fintype.card (XDom side) : ℝ) * (badY.card : ℝ) ≤
      2 * ε_err * (Fintype.card (XDom side × YDom side) : ℝ) := by
    have h1 : (badX.card : ℝ) * (Fintype.card (YDom side) : ℝ) ≤
        (ε_err * (Fintype.card (XDom side) : ℝ)) * (Fintype.card (YDom side) : ℝ) :=
      mul_le_mul_of_nonneg_right hbadX_le (Nat.cast_nonneg _)
    have h2 : (Fintype.card (XDom side) : ℝ) * (badY.card : ℝ) ≤
        (Fintype.card (XDom side) : ℝ) * (ε_err * (Fintype.card (YDom side) : ℝ)) :=
      mul_le_mul_of_nonneg_left hbadY_le (Nat.cast_nonneg _)
    rw [Fintype.card_prod, Nat.cast_mul]
    linarith
  have huniv_card : ((Finset.univ : Finset (XDom side × YDom side)).card : ℝ) =
      (Fintype.card (XDom side × YDom side) : ℝ) := by
    rw [Finset.card_univ]
  rw [huniv_card] at hthm7
  dsimp only [S_inst, S_all] at hcard_le
  linarith

private theorem rssy_good_partition_protocol_lt_one_hundredth
    {α_max c δ γ τ κ c_comm : ℝ} {n Δ m r : Nat}
    (φ : DeltaCNF n m Δ) (side : Fin n → Bool)
    (hn1 : 1 ≤ n) (hΔ1 : 1 ≤ Δ)
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hαmax : 0 < α_max)
    (hpart_gap : 1 < c * (1 - δ - binEntropy δ - τ))
    (hκ0 : 0 < κ) (hcomm0 : 0 < c_comm) (hc_comm_lt1 : c_comm ≤ 1)
    (hcomm_def : c_comm = κ * (δ / 2) ^ 2 * (1 - γ) / 448)
    (hΔ_log : c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ))
    (hm_ub : (m : ℝ) ≤ α_max * (n : ℝ) * (2 : ℝ) ^ Δ)
    (hr1 : 1 ≤ r) (hrΔ : (κ / 2) * (n : ℝ) ≤ (r : ℝ) * (Δ : ℝ))
    (hn_cost : Nat.ceil (5 / c_comm) ≤ n)
    (hn_term : Nat.ceil ((800 * (28 / ((1 - γ) * (δ / 2)) + 1)) ^
      (1 / (γ * δ * c / 4 - 1))) ≤ n)
    (hn_err : Nat.ceil ((1600 * α_max) ^ (1 / (c * (1 - δ - binEntropy δ - τ) - 1))) ≤ n)
    (he_gap : 0 < γ * δ * c / 4 - 1)
    (he_part : 0 < c * (1 - δ - binEntropy δ - τ) - 1)
    (hgood : IsGoodPartitionRSSY φ r δ
      ((m : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 2) * (Δ : ℝ))) side)
    (π : PubRandProtocol (XDom side) (YDom side) (Fin m))
    (hcost : π.cost ≤ Nat.floor (c_comm * (n : ℝ))) :
    ¬ (1 / 100 : ℝ) * (Fintype.card (XDom side × YDom side) : ℝ) ≤
      (∑ xy : XDom side × YDom side, (countFin (fun r_coin =>
        decide ((φ.toIndexedCNF ((π.prot r_coin).eval xy.1 xy.2)).eval
          (combineAssign side xy.1 xy.2) = false)) : ℝ)) / (π.R : ℝ) := by
  intro hsucc
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hRpos : (0 : ℝ) < (π.R : ℝ) := Nat.cast_pos.mpr π.hR
  have havg : (1 / 100 : ℝ) * (π.R : ℝ) * (Fintype.card (XDom side × YDom side) : ℝ) ≤
      ∑ xy : XDom side × YDom side, (countFin (fun r_coin =>
        decide ((φ.toIndexedCNF ((π.prot r_coin).eval xy.1 xy.2)).eval
          (combineAssign side xy.1 xy.2) = false)) : ℝ) := by
    have h1 := (le_div_iff₀ hRpos).mp hsucc
    linarith
  obtain ⟨r_coin, hr_succ⟩ := yao_avg_search_exists
    (fun x y i => decide ((φ.toIndexedCNF i).eval (combineAssign side x y) = false))
    π (1 / 100 : ℝ) havg
  let d := Nat.floor (c_comm * (n : ℝ))
  have hcost_det : (π.prot r_coin).ccCost ≤ d := le_trans (π.cost_le r_coin) hcost
  have hd5 : 5 ≤ d := by
    apply Nat.le_floor
    have h1 : 5 / c_comm ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn_cost)
    exact (div_le_iff₀' hcomm0).mp h1
  have hd'_eq : max d 5 = d := max_eq_left hd5
  have hd_le_cn : (d : ℝ) ≤ c_comm * (n : ℝ) := Nat.floor_le (by positivity)
  have hcodim_ub : 7 * ((max d 5 : Nat) : ℝ) / (1 - γ) ≤
      (δ / 2) ^ 2 * (r : ℝ) * (Δ : ℝ) / 16 := by
    rw [hd'_eq]
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h1 : 7 * (d : ℝ) / (1 - γ) ≤ 7 * (c_comm * (n : ℝ)) / (1 - γ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le_cn (by norm_num)) h1mγ.le
    have h2 : 7 * (c_comm * (n : ℝ)) / (1 - γ) =
        (δ / 2) ^ 2 * ((κ / 2) * (n : ℝ)) / 32 := by
      rw [hcomm_def]; field_simp [ne_of_gt h1mγ]; ring
    have h4 : (δ / 2) ^ 2 * ((κ / 2) * (n : ℝ)) / 32 ≤
        (δ / 2) ^ 2 * ((r : ℝ) * (Δ : ℝ)) / 32 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrΔ (sq_nonneg _)) (by norm_num)
    have h5 : (δ / 2) ^ 2 * ((r : ℝ) * (Δ : ℝ)) / 32 ≤
        (δ / 2) ^ 2 * (r : ℝ) * (Δ : ℝ) / 16 := by
      have hnn : 0 ≤ (δ / 2) ^ 2 * (r : ℝ) * (Δ : ℝ) := by positivity
      rw [← mul_assoc]
      exact div_le_div_of_nonneg_left hnn (by norm_num) (by norm_num)
    exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h4 h5))
  let ε_err := (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 2) * (Δ : ℝ))
  have hdet := det_comm_good_partition_error_le φ hr1 hΔ1 hδ0 hδ1 hγ0 hγ1
    (by positivity) hgood (π.prot r_coin) hcost_det hcodim_ub
  let K_lin : ℝ := 28 / ((1 - γ) * (δ / 2)) + 1
  have hK_pos : 0 < K_lin := by
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
    dsimp only [K_lin]; positivity
  have hlin_le : ((28 * ((max d 5 : Nat) : ℝ) / ((1 - γ) * (δ / 2) * (Δ : ℝ))) + 1) ≤
      K_lin * (n : ℝ) := by
    rw [hd'_eq]
    have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by
      calc (d : ℝ) ≤ c_comm * (n : ℝ) := hd_le_cn
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hc_comm_lt1 hnpos.le
        _ = (n : ℝ) := one_mul _
    have hden_pos : 0 < (1 - γ) * (δ / 2) := mul_pos (sub_pos.mpr hγ1) (half_pos hδ0)
    have hΔge1 : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ1
    have hden_le : (1 - γ) * (δ / 2) ≤ (1 - γ) * (δ / 2) * (Δ : ℝ) :=
      le_mul_of_one_le_right hden_pos.le hΔge1
    have hfrac_le : 28 * (d : ℝ) / ((1 - γ) * (δ / 2) * (Δ : ℝ)) ≤
        (28 / ((1 - γ) * (δ / 2))) * (n : ℝ) := by
      calc 28 * (d : ℝ) / ((1 - γ) * (δ / 2) * (Δ : ℝ))
          ≤ 28 * (n : ℝ) / ((1 - γ) * (δ / 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd_le_n (by norm_num))
              hden_pos hden_le
        _ = (28 / ((1 - γ) * (δ / 2))) * (n : ℝ) := by ring
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    dsimp only [K_lin]
    linarith
  have hterm1_le :
      ((28 * ((max d 5 : Nat) : ℝ) / ((1 - γ) * (δ / 2) * (Δ : ℝ))) + 1) *
        (2 : ℝ) ^ (-γ * (δ / 2) * (Δ : ℝ) / 2) ≤ 1 / 800 := by
    have hrpow_Δ : (2 : ℝ) ^ (-γ * (δ / 2) * (Δ : ℝ) / 2) ≤ (n : ℝ) ^ (-(γ * δ * c / 4)) := by
      have hexp_le : -γ * (δ / 2) * (Δ : ℝ) / 2 ≤ -(γ * δ * c / 4) * Real.logb 2 (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hΔ_log (by positivity : 0 ≤ γ * δ / 4)
        linarith
      calc (2 : ℝ) ^ (-γ * (δ / 2) * (Δ : ℝ) / 2)
          ≤ (2 : ℝ) ^ (-(γ * δ * c / 4) * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-(γ * δ * c / 4)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ = (n : ℝ) ^ (-(γ * δ * c / 4)) := by
            rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
    have hmul_n : (K_lin * (n : ℝ)) * (n : ℝ) ^ (-(γ * δ * c / 4)) =
        K_lin * (n : ℝ) ^ (-(γ * δ * c / 4 - 1)) := by
      rw [mul_assoc]; congr 1
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have hn_t : Nat.ceil ((K_lin / (1 / 800 : ℝ)) ^ (1 / (γ * δ * c / 4 - 1))) ≤ n := by
      rw [show K_lin / (1 / 800 : ℝ) = 800 * (28 / ((1 - γ) * (δ / 2)) + 1) by
        dsimp only [K_lin]; ring]
      exact hn_term
    have hrpow_b := rpow_neg_mul_le_of_ge hn1 hK_pos he_gap (by norm_num : (0 : ℝ) < 1 / 800) hn_t
    calc ((28 * ((max d 5 : Nat) : ℝ) / ((1 - γ) * (δ / 2) * (Δ : ℝ))) + 1) *
          (2 : ℝ) ^ (-γ * (δ / 2) * (Δ : ℝ) / 2)
        ≤ (K_lin * (n : ℝ)) * (n : ℝ) ^ (-(γ * δ * c / 4)) :=
          mul_le_mul hlin_le hrpow_Δ (by positivity) (by positivity)
      _ = K_lin * (n : ℝ) ^ (-(γ * δ * c / 4 - 1)) := hmul_n
      _ ≤ 1 / 800 := hrpow_b
  have hterm2_le : Real.exp (-((max d 5 : Nat) : ℝ)) < 1 / 140 := by
    have h5 : (5 : ℝ) ≤ ((max d 5 : Nat) : ℝ) := by exact_mod_cast le_max_right d 5
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_five_lt
  have hterm3_le : 2 * ε_err ≤ 1 / 800 := by
    have hgap_pos : 0 < 1 - δ - binEntropy δ - τ := by
      by_contra hnp; push Not at hnp
      have : c * (1 - δ - binEntropy δ - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hnp
      linarith
    have hrpow_err : (2 : ℝ) ^ ((binEntropy δ + δ + τ - 1) * (Δ : ℝ)) ≤
        (n : ℝ) ^ (-(c * (1 - δ - binEntropy δ - τ))) := by
      have hexp_le : (binEntropy δ + δ + τ - 1) * (Δ : ℝ) ≤
          -(c * (1 - δ - binEntropy δ - τ)) * Real.logb 2 (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hΔ_log hgap_pos.le
        linarith
      calc (2 : ℝ) ^ ((binEntropy δ + δ + τ - 1) * (Δ : ℝ))
          ≤ (2 : ℝ) ^ (-(c * (1 - δ - binEntropy δ - τ)) * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-(c * (1 - δ - binEntropy δ - τ))) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ = (n : ℝ) ^ (-(c * (1 - δ - binEntropy δ - τ))) := by
            rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
    have hm_comb : 2 * ε_err ≤
        2 * α_max * (n : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 1) * (Δ : ℝ)) := by
      dsimp only [ε_err]
      calc 2 * ((m : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 2) * (Δ : ℝ)))
          ≤ 2 * ((α_max * (n : ℝ) * (2 : ℝ) ^ Δ) *
              (2 : ℝ) ^ ((binEntropy δ + δ + τ - 2) * (Δ : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hm_ub (by positivity)
        _ = 2 * α_max * (n : ℝ) *
              ((2 : ℝ) ^ (Δ : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 2) * (Δ : ℝ))) := by
            rw [← Real.rpow_natCast (2 : ℝ) Δ]; ring
        _ = 2 * α_max * (n : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 1) * (Δ : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
    have hmul_n : (2 * α_max * (n : ℝ)) * (n : ℝ) ^ (-(c * (1 - δ - binEntropy δ - τ))) =
        (2 * α_max) * (n : ℝ) ^ (-(c * (1 - δ - binEntropy δ - τ) - 1)) := by
      rw [mul_assoc]; congr 1
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have hn_e :
        Nat.ceil ((2 * α_max / (1 / 800 : ℝ)) ^ (1 / (c * (1 - δ - binEntropy δ - τ) - 1))) ≤ n := by
      rw [show 2 * α_max / (1 / 800 : ℝ) = 1600 * α_max by ring]
      exact hn_err
    have hrpow_b := rpow_neg_mul_le_of_ge hn1 (by positivity : 0 < 2 * α_max) he_part
      (by norm_num : (0 : ℝ) < 1 / 800) hn_e
    calc 2 * ε_err
        ≤ 2 * α_max * (n : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 1) * (Δ : ℝ)) := hm_comb
      _ ≤ (2 * α_max * (n : ℝ)) * (n : ℝ) ^ (-(c * (1 - δ - binEntropy δ - τ))) :=
          mul_le_mul_of_nonneg_left hrpow_err (by positivity)
      _ = (2 * α_max) * (n : ℝ) ^ (-(c * (1 - δ - binEntropy δ - τ) - 1)) := hmul_n
      _ ≤ 1 / 800 := hrpow_b
  have htot_sum : (1 / 800 : ℝ) + 1 / 140 + 1 / 800 < 1 / 100 := by norm_num
  have htotal_lt :
      (((28 * ((max d 5 : Nat) : ℝ) / ((1 - γ) * (δ / 2) * (Δ : ℝ))) + 1) *
        (2 : ℝ) ^ (-γ * (δ / 2) * (Δ : ℝ) / 2) +
        Real.exp (-((max d 5 : Nat) : ℝ)) + 2 * ε_err) < 1 / 100 :=
    lt_of_le_of_lt (add_le_add (add_le_add hterm1_le hterm2_le.le) hterm3_le) htot_sum
  have hcard_xy_pos : (0 : ℝ) < (Fintype.card (XDom side × YDom side) : ℝ) := by
    rw [Fintype.card_prod, card_xDom, card_yDom]
    positivity
  have hdet_lt :
      ((Finset.univ.filter (fun p : XDom side × YDom side =>
        (φ.toIndexedCNF ((π.prot r_coin).eval p.1 p.2)).eval
          (combineAssign side p.1 p.2) = false)).card : ℝ) <
      (1 / 100 : ℝ) * (Fintype.card (XDom side × YDom side) : ℝ) :=
    lt_of_le_of_lt hdet (mul_lt_mul_of_pos_right htotal_lt hcard_xy_pos)
  have hfilt_eq :
      (Finset.univ.filter (fun xy : XDom side × YDom side =>
        decide ((φ.toIndexedCNF ((π.prot r_coin).eval xy.1 xy.2)).eval
          (combineAssign side xy.1 xy.2) = false))) =
      (Finset.univ.filter (fun p : XDom side × YDom side =>
        (φ.toIndexedCNF ((π.prot r_coin).eval p.1 p.2)).eval
          (combineAssign side p.1 p.2) = false)) := by
    ext xy; simp
  rw [hfilt_eq] at hr_succ
  linarith

private theorem rssy_badPairs_prob_le_of_side_bound {n m Δ : Nat} (hΔn : Δ ≤ n)
    (badCNF : Finset (DeltaCNF n m Δ))
    (isGood : DeltaCNF n m Δ → (Fin n → Bool) → Prop)
    {p_cnf p_side : ℝ} (hp_side_nn : 0 ≤ p_side)
    (hbadCNF_prob : (badCNF.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤ p_cnf)
    (hbad_side : ∀ φ : DeltaCNF n m Δ, φ ∉ badCNF →
      ((Finset.univ.filter (fun side : Fin n → Bool => ¬ isGood φ side)).card : ℝ) /
        (2 : ℝ) ^ n ≤ p_side) :
    ((Finset.univ.filter (fun ps : DeltaCNF n m Δ × (Fin n → Bool) =>
      ps.1 ∈ badCNF ∨ ¬ isGood ps.1 ps.2)).card : ℝ) /
      (Fintype.card (DeltaCNF n m Δ × (Fin n → Bool)) : ℝ) ≤ p_cnf + p_side := by
  let badPairs := Finset.univ.filter (fun ps : DeltaCNF n m Δ × (Fin n → Bool) =>
    ps.1 ∈ badCNF ∨ ¬ isGood ps.1 ps.2)
  have hcard_split : (badPairs.card : ℝ) ≤
      (badCNF.card : ℝ) * (2 : ℝ) ^ n +
      ∑ φ ∈ (Finset.univ \ badCNF),
        ((Finset.univ.filter (fun side : Fin n → Bool => ¬ isGood φ side)).card : ℝ) := by
    let S₁ := badCNF ×ˢ (Finset.univ : Finset (Fin n → Bool))
    let S₂ := (Finset.univ \ badCNF).sigma (fun φ =>
      Finset.univ.filter (fun side : Fin n → Bool => ¬ isGood φ side))
    have hsub : badPairs ⊆ S₁ ∪ S₂.image (fun x => (x.1, x.2)) := by
      intro ⟨φ, side⟩ hp
      rcases (Finset.mem_filter.mp hp).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, Finset.mem_univ side⟩)
      · by_cases h1 : φ ∈ badCNF
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h1, Finset.mem_univ side⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨φ, side⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ φ, h1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ side, h2⟩⟩, rfl⟩)
    have hnat : badPairs.card ≤ badCNF.card * 2 ^ n +
        ∑ φ ∈ (Finset.univ \ badCNF),
          (Finset.univ.filter (fun side : Fin n → Bool => ¬ isGood φ side)).card := by
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hS1 : S₁.card = badCNF.card * 2 ^ n := by
        simp [S₁, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      have hS2 : (S₂.image (fun x : Σ _ : DeltaCNF n m Δ, Fin n → Bool => (x.1, x.2))).card ≤
          S₂.card := Finset.card_image_le
      have hS2_eq : S₂.card = ∑ φ ∈ (Finset.univ \ badCNF),
          (Finset.univ.filter (fun side : Fin n → Bool => ¬ isGood φ side)).card := by
        rw [Finset.card_sigma]
      exact le_trans h1 (Nat.add_le_add (le_of_eq hS1) (le_trans hS2 (le_of_eq hS2_eq)))
    exact_mod_cast hnat
  have hsum_good :
      ∑ φ ∈ (Finset.univ \ badCNF),
        ((Finset.univ.filter (fun side : Fin n → Bool => ¬ isGood φ side)).card : ℝ) ≤
      (Fintype.card (DeltaCNF n m Δ) : ℝ) * ((2 : ℝ) ^ n * p_side) := by
    have hterm : ∀ φ ∈ (Finset.univ \ badCNF),
        ((Finset.univ.filter (fun side : Fin n → Bool => ¬ isGood φ side)).card : ℝ) ≤
        (2 : ℝ) ^ n * p_side := fun φ hφ =>
      (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp
        (hbad_side φ (Finset.mem_sdiff.mp hφ).2)
    calc ∑ φ ∈ (Finset.univ \ badCNF),
            ((Finset.univ.filter (fun side : Fin n → Bool => ¬ isGood φ side)).card : ℝ)
        ≤ ∑ _φ ∈ (Finset.univ \ badCNF), (2 : ℝ) ^ n * p_side := Finset.sum_le_sum hterm
      _ = ((Finset.univ \ badCNF).card : ℝ) * ((2 : ℝ) ^ n * p_side) := by simp
      _ ≤ (Fintype.card (DeltaCNF n m Δ) : ℝ) * ((2 : ℝ) ^ n * p_side) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) hp_side_nn)
          exact_mod_cast (Finset.card_le_univ _ :
            (Finset.univ \ badCNF).card ≤ Fintype.card (DeltaCNF n m Δ))
  have hcard_cnf_pos : (0 : ℝ) < (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
    rw [card_deltaCNF]; have := Nat.choose_pos hΔn; positivity
  have hcard_prod_eq : (Fintype.card (DeltaCNF n m Δ × (Fin n → Bool)) : ℝ) =
      (Fintype.card (DeltaCNF n m Δ) : ℝ) * (2 : ℝ) ^ n := by
    rw [Fintype.card_prod, Nat.cast_mul]; congr 1
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard_prod_eq]
  have hden_pos : (0 : ℝ) < (Fintype.card (DeltaCNF n m Δ) : ℝ) * (2 : ℝ) ^ n := by positivity
  calc (badPairs.card : ℝ) / ((Fintype.card (DeltaCNF n m Δ) : ℝ) * (2 : ℝ) ^ n)
      ≤ ((badCNF.card : ℝ) * (2 : ℝ) ^ n +
          (Fintype.card (DeltaCNF n m Δ) : ℝ) * ((2 : ℝ) ^ n * p_side)) /
          ((Fintype.card (DeltaCNF n m Δ) : ℝ) * (2 : ℝ) ^ n) :=
        div_le_div_of_nonneg_right (le_trans hcard_split (add_le_add (le_refl _) hsum_good))
          hden_pos.le
    _ = (badCNF.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) + p_side := by
        field_simp [ne_of_gt hcard_cnf_pos, (by positivity : (2 : ℝ) ^ n ≠ 0)]
    _ ≤ p_cnf + p_side := add_le_add hbadCNF_prob (le_refl _)

private theorem rssy_good_cnf_exists_good_side {n m Δ r : Nat}
    (φ : DeltaCNF n m Δ) (δ ε_err c τ c_comm : ℝ)
    (hn1 : 1 ≤ n) (hcτ : 0 < c * τ)
    (hn_s_div : Nat.ceil (((2 : ℝ) / (1 / 2 : ℝ)) ^ (1 / (c * τ))) ≤ n)
    (hunsat : φ.toCNF.Unsatisfiable)
    (hbad_side : ((Finset.univ.filter (fun side : Fin n → Bool =>
      ¬ IsGoodPartitionRSSY φ r δ ε_err side)).card : ℝ) / (2 : ℝ) ^ n ≤
      2 * (n : ℝ) ^ (-(c * τ)))
    (hgood_prot : ∀ side : Fin n → Bool, IsGoodPartitionRSSY φ r δ ε_err side →
      ∀ π : PubRandProtocol (XDom side) (YDom side) (Fin m),
        π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
        ¬ (1 / 100 : ℝ) * (Fintype.card (XDom side × YDom side) : ℝ) ≤
          (∑ xy : XDom side × YDom side, (countFin (fun r_coin =>
            decide ((φ.toIndexedCNF ((π.prot r_coin).eval xy.1 xy.2)).eval
              (combineAssign side xy.1 xy.2) = false)) : ℝ)) / (π.R : ℝ)) :
    φ.toCNF.Unsatisfiable ∧
    ∃ side : Fin n → Bool,
      ∀ π : PubRandProtocol (XDom side) (YDom side) (Fin m),
        π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
        ¬ ∀ x y, (1 / 100 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
          decide ((φ.toIndexedCNF ((π.prot r_coin).eval x y)).eval
            (combineAssign side x y) = false)) : ℝ) := by
  have hbad_lt :
      ((Finset.univ.filter (fun side : Fin n → Bool =>
        ¬ IsGoodPartitionRSSY φ r δ ε_err side)).card : ℝ) < (2 : ℝ) ^ n := by
    have h2tau : 2 * (n : ℝ) ^ (-(c * τ)) ≤ 1 / 2 :=
      rpow_neg_mul_le_of_ge hn1 (by norm_num : (0 : ℝ) < 2) hcτ
        (by norm_num : (0 : ℝ) < 1 / 2) hn_s_div
    have hdiv := le_trans hbad_side h2tau
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcard := (div_le_iff₀ h2n_pos).mp hdiv
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ n < (2 : ℝ) ^ n := by
      have h := mul_lt_mul_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) h2n_pos
      rwa [one_mul] at h
    exact lt_of_le_of_lt hcard hhalf
  have hcard_lt : (Finset.univ.filter (fun side : Fin n → Bool =>
      ¬ IsGoodPartitionRSSY φ r δ ε_err side)).card <
      (Finset.univ : Finset (Fin n → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hbad_lt
  obtain ⟨side, _, hgood_side⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hgood : IsGoodPartitionRSSY φ r δ ε_err side := by
    by_contra hng
    exact hgood_side (Finset.mem_filter.mpr ⟨Finset.mem_univ side, hng⟩)
  refine ⟨hunsat, side, fun π hcost hwc => ?_⟩
  apply hgood_prot side hgood π hcost
  have hRpos : (0 : ℝ) < (π.R : ℝ) := Nat.cast_pos.mpr π.hR
  rw [le_div_iff₀ hRpos]
  calc (1 / 100 : ℝ) * (Fintype.card (XDom side × YDom side) : ℝ) * (π.R : ℝ)
      = ∑ _xy : XDom side × YDom side, (1 / 100 : ℝ) * (π.R : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ∑ xy : XDom side × YDom side, (countFin (fun r_coin =>
          decide ((φ.toIndexedCNF ((π.prot r_coin).eval xy.1 xy.2)).eval
            (combineAssign side xy.1 xy.2) = false)) : ℝ) :=
        Finset.sum_le_sum fun xy _ => hwc xy.1 xy.2

/-- **Parametric Random `(log n)`-CNF Randomized Communication Lower Bound (`Theorem 4` Core):**
for any `α, α_max, c, δ, γ, τ` satisfying `log 2 < α ≤ α_max`, `0 < c`, `0 < δ ≤ 1 / 2`,
`0 < γ < 1`, `0 < τ`, `1 < c * (1 - δ - H(δ) - τ)`, and `4 < γ * δ * c`, there exist
explicit positive constants `κ, c_comm > 0` and threshold `N₀` such that for all `n ≥ N₀`,
`c * log₂ n ≤ Δ ≤ n`, and `α * n * 2 ^ Δ ≤ m ≤ α_max * n * 2 ^ Δ`:
1. Over uniform `(φ, side)` (`DeltaCNF n m Δ × (Fin n → Bool)`), the bad fraction is at most
   `18 * α_max ^ 2 / n ^ 2 + (2 * exp (-α)) ^ n + 2 * n ^ (-(c * τ)) = o(1)`,
2. Every good `(φ, side)` is unsatisfiable and EVERY `PubRandProtocol` of cost
   `≤ Nat.floor (c_comm * n)` has uniform-input success fraction strictly less than `1 / 100`
   (and hence cannot succeed with probability `≥ 1 / 100` or `≥ 2 / 3` on every input),
3. Over `φ : DeltaCNF n m Δ` alone, at most `18 * α_max ^ 2 / n ^ 2 + (2 * exp (-α)) ^ n`
   fraction fail unsatisfiability or expansion, and EVERY remaining `φ` admits a partition
   `side` (in fact all but a `2 * n ^ (-(c * τ)) ≤ 1 / 2` fraction) on which `Search_φ`
   has randomized communication cost exceeding `Nat.floor (c_comm * n)`. -/
theorem rssy25_random_cnf_comm_lb_parametric {α α_max c δ γ τ : ℝ}
    (hα_ln2 : Real.log 2 < α) (hα_le : α ≤ α_max)
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hτ0 : 0 < τ)
    (hpart_gap : 1 < c * (1 - δ - binEntropy δ - τ))
    (hcomm_gap : 4 < γ * δ * c) :
    ∃ (κ c_comm : ℝ) (N₀ : Nat),
      0 < κ ∧ 0 < c_comm ∧ 2 * Real.exp (-α) < 1 ∧
      ∀ (n Δ m : Nat), N₀ ≤ n →
        c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) → Δ ≤ n →
        α * (n : ℝ) * (2 : ℝ) ^ Δ ≤ (m : ℝ) → (m : ℝ) ≤ α_max * (n : ℝ) * (2 : ℝ) ^ Δ →
        let r := max 1 (Nat.floor (κ * (n : ℝ) / (Δ : ℝ)))
        let badCNF := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)))
        let ε_err := (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 2) * (Δ : ℝ))
        let badPairs := Finset.univ.filter (fun ps : DeltaCNF n m Δ × (Fin n → Bool) =>
          ps.1 ∈ badCNF ∨ ¬ IsGoodPartitionRSSY ps.1 r δ ε_err ps.2)
        (badPairs.card : ℝ) / (Fintype.card (DeltaCNF n m Δ × (Fin n → Bool)) : ℝ) ≤
          18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n +
            2 * (n : ℝ) ^ (-(c * τ)) ∧
        (∀ ps : DeltaCNF n m Δ × (Fin n → Bool), ps ∉ badPairs →
          ps.1.toCNF.Unsatisfiable ∧
          (∀ π : PubRandProtocol (XDom ps.2) (YDom ps.2) (Fin m),
            π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
            ¬ (1 / 100 : ℝ) * (Fintype.card (XDom ps.2 × YDom ps.2) : ℝ) ≤
              (∑ xy : XDom ps.2 × YDom ps.2, (countFin (fun r_coin =>
                decide ((ps.1.toIndexedCNF ((π.prot r_coin).eval xy.1 xy.2)).eval
                  (combineAssign ps.2 xy.1 xy.2) = false)) : ℝ)) / (π.R : ℝ)) ∧
          (∀ π : PubRandProtocol (XDom ps.2) (YDom ps.2) (Fin m),
            π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
            ¬ ∀ x y, (1 / 100 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
              decide ((ps.1.toIndexedCNF ((π.prot r_coin).eval x y)).eval
                (combineAssign ps.2 x y) = false)) : ℝ))) ∧
        (badCNF.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
          18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n ∧
        (∀ φ : DeltaCNF n m Δ, φ ∉ badCNF →
          φ.toCNF.Unsatisfiable ∧
          ∃ side : Fin n → Bool,
            ∀ π : PubRandProtocol (XDom side) (YDom side) (Fin m),
              π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
              ¬ ∀ x y, (1 / 100 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
                decide ((φ.toIndexedCNF ((π.prot r_coin).eval x y)).eval
                  (combineAssign side x y) = false)) : ℝ)) := by
  have hα_pos : 0 < α := lt_trans (Real.log_pos (by norm_num)) hα_ln2
  have hαmax_pos : 0 < α_max := lt_of_lt_of_le hα_pos hα_le
  have h2exp_lt1 : 2 * Real.exp (-α) < 1 := by
    have hlt : Real.exp (Real.log 2) < Real.exp α := Real.exp_lt_exp.mpr hα_ln2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hlt
    rw [Real.exp_neg]
    have h1 := mul_lt_mul_of_pos_right hlt (inv_pos.mpr (Real.exp_pos α))
    rwa [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos α))] at h1
  let κ : ℝ := (2 : ℝ) ^ (-(3 * c + 2) / ((δ / 2) * c))
  have hκ0 : 0 < κ := by dsimp only [κ]; positivity
  let c_comm : ℝ := κ * (δ / 2) ^ 2 * (1 - γ) / 448
  have hcomm0 : 0 < c_comm := by
    dsimp only [c_comm]
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  have hc_comm_lt1 : c_comm ≤ 1 := by
    have hκ1 : κ ≤ 1 := by
      dsimp only [κ]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hδsq : (δ / 2) ^ 2 ≤ 1 := by nlinarith
    have h1mγ1 : 1 - γ ≤ 1 := by linarith
    have hnum1 : κ * (δ / 2) ^ 2 ≤ 1 := by nlinarith
    have hnum : κ * (δ / 2) ^ 2 * (1 - γ) ≤ 1 := by nlinarith
    dsimp only [c_comm]
    linarith
  let K_lin : ℝ := 28 / ((1 - γ) * (δ / 2)) + 1
  have hK_pos : 0 < K_lin := by
    have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
    dsimp only [K_lin]; positivity
  let e_gap : ℝ := γ * δ * c / 4 - 1
  have he_gap : 0 < e_gap := by dsimp only [e_gap]; linarith
  let e_part : ℝ := c * (1 - δ - binEntropy δ - τ) - 1
  have he_part : 0 < e_part := by dsimp only [e_part]; linarith
  have hcτ : 0 < c * τ := mul_pos hc hτ0
  have hcδ : 0 < c * δ := mul_pos hc hδ0
  let N_exp := Nat.ceil (6 * α_max)
  let N_cost := Nat.ceil (5 / c_comm)
  let N_term := Nat.ceil ((800 * K_lin) ^ (1 / e_gap))
  let N_err := Nat.ceil ((1600 * α_max) ^ (1 / e_part))
  let N_nonempty := Nat.ceil ((4 : ℝ) ^ (1 / (c * δ)))
  let N_side := Nat.ceil ((4 : ℝ) ^ (1 / (c * τ)))
  let N₀ := max (max N_exp N_cost) (max (max N_term N_err) (max N_nonempty (max N_side 2)))
  have hN0_exp : N_exp ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN0_cost : N_cost ≤ N₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN0_term : N_term ≤ N₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hN0_err : N_err ≤ N₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hN0_ne : N_nonempty ≤ N₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hN0_side : N_side ≤ N₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hN0_2 : 2 ≤ N₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  refine ⟨κ, c_comm, N₀, hκ0, hcomm0, h2exp_lt1, ?_⟩
  intro n Δ m hn hΔ_log hΔn hm_lb hm_ub r badCNF ε_err badPairs
  have hn2 : 2 ≤ n := le_trans hN0_2 hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_exp : 6 * α_max ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans hN0_exp hn))
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2n : (2 : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn2
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2n
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at h
  have hΔ1 : 1 ≤ Δ := by
    have hc1 : (1 : ℝ) < c * (1 - δ - binEntropy δ - τ) := hpart_gap
    have hbin_nn : 0 ≤ binEntropy δ := by
      have hnot : ¬ (δ ≤ 0 ∨ 1 ≤ δ) := by push Not; exact ⟨hδ0, by linarith⟩
      unfold binEntropy; simp only [hnot, ↓reduceIte]
      have h1 : Real.logb 2 δ ≤ 0 := Real.logb_nonpos (by norm_num) hδ0.le (by linarith)
      have h2 : Real.logb 2 (1 - δ) ≤ 0 := Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
      nlinarith
    have hsub_le1 : 1 - δ - binEntropy δ - τ ≤ 1 := by linarith
    have hc_gt1 : 1 < c := by nlinarith
    have hmul_c : 1 < c * Real.logb 2 (n : ℝ) := by nlinarith
    have : (1 : ℝ) < (Δ : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
    have : 0 < α * (n : ℝ) * (2 : ℝ) ^ Δ := by positivity
    linarith
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0, Nat.cast_zero] at hm_pos_r
    linarith
  have hlem6 := rssy25_lem6_random_cnf_expander hn1 hΔ1 hΔn hαmax_pos hc
    (half_pos hδ0) (by linarith) hΔ_log hm_ub hn_exp
  dsimp only at hlem6
  rcases hlem6 with ⟨hr1, hr_le_n, hrΔ, hexp_prob⟩
  let T_err : ℝ := (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ - 1 + τ) * (Δ : ℝ))
  have hT_pos : 0 < T_err := by dsimp only [T_err]; positivity
  let ε_mk : ℝ := (n : ℝ) ^ (-(c * τ))
  have hε_mk_pos : 0 < ε_mk := by dsimp only [ε_mk]; positivity
  have hε_err_eq : T_err * (2 : ℝ) ^ (-(1 - δ) * (Δ : ℝ)) =
      (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ + δ + τ - 2) * (Δ : ℝ)) := by
    dsimp only [T_err]
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2; ring
  have hmarkov : (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) ≤ ε_mk * T_err := by
    have hτ_le : (2 : ℝ) ^ (-τ * (Δ : ℝ)) ≤ (n : ℝ) ^ (-(c * τ)) := by
      have hexp_le : -τ * (Δ : ℝ) ≤ -(c * τ) * Real.logb 2 (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hΔ_log hτ0.le
        linarith
      calc (2 : ℝ) ^ (-τ * (Δ : ℝ))
          ≤ (2 : ℝ) ^ (-(c * τ) * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-(c * τ)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ = (n : ℝ) ^ (-(c * τ)) := by
            rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
    have hmul : (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) =
        (2 : ℝ) ^ (-τ * (Δ : ℝ)) * T_err := by
      dsimp only [T_err]
      rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hτ_le hT_pos.le
  have hnonempty : 2 * T_err < (m : ℝ) := by
    have hgap_neg : binEntropy δ - 1 + τ ≤ -δ := by
      have : 0 < 1 - δ - binEntropy δ - τ := by
        have hmul := hpart_gap
        by_contra hnp; push Not at hnp
        have : c * (1 - δ - binEntropy δ - τ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hc.le hnp
        linarith
      linarith
    have hrpow1 : (2 : ℝ) ^ ((binEntropy δ - 1 + τ) * (Δ : ℝ)) ≤
        (2 : ℝ) ^ (-δ * (Δ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hgap_neg hΔpos.le)
    have hrpow2 : (2 : ℝ) ^ (-δ * (Δ : ℝ)) ≤ (n : ℝ) ^ (-(c * δ)) := by
      have hexp_le : -δ * (Δ : ℝ) ≤ -(c * δ) * Real.logb 2 (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hΔ_log hδ0.le
        linarith
      calc (2 : ℝ) ^ (-δ * (Δ : ℝ))
          ≤ (2 : ℝ) ^ (-(c * δ) * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-(c * δ)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ = (n : ℝ) ^ (-(c * δ)) := by
            rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
    have hn_ne : N_nonempty ≤ n := le_trans hN0_ne hn
    have hn_ne_div : Nat.ceil (((1 : ℝ) / (1 / 4 : ℝ)) ^ (1 / (c * δ))) ≤ n := by
      convert hn_ne using 2
      norm_num
    have h4 : (1 : ℝ) * (n : ℝ) ^ (-(c * δ)) ≤ (1 / 4 : ℝ) :=
      rpow_neg_mul_le_of_ge hn1 (by norm_num : (0 : ℝ) < 1) hcδ
        (by norm_num : (0 : ℝ) < 1 / 4) hn_ne_div
    have h2T : 2 * (2 : ℝ) ^ ((binEntropy δ - 1 + τ) * (Δ : ℝ)) ≤ 1 / 2 := by linarith
    calc 2 * T_err = (2 * (2 : ℝ) ^ ((binEntropy δ - 1 + τ) * (Δ : ℝ))) * (m : ℝ) := by
          dsimp only [T_err]; ring
      _ ≤ (1 / 2 : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right h2T (Nat.cast_nonneg _)
      _ < (m : ℝ) := by linarith
  have hbadCNF_prob :
      (badCNF.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n := by
    let satSet := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
      ∃ a : Assignment n, φ.toCNF.eval a = true)
    let nonExpSet := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
      ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)))
    have hsub : badCNF ⊆ nonExpSet ∪ satSet := by
      intro φ hφ
      rcases (Finset.mem_filter.mp hφ).2 with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h2⟩)
    have hcard_pos : (0 : ℝ) < (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
      rw [card_deltaCNF]; have := Nat.choose_pos hΔn; positivity
    have hsplit : (badCNF.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        (nonExpSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) +
        (satSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hcard_pos.le
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le nonExpSet satSet)
    have hsat_ub : (satSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        (2 * Real.exp (-α)) ^ n := by
      have h1 := random_deltaCNF_sat_prob_le (m := m) hΔn
      refine le_trans h1 ?_
      have hdiv : α * (n : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ Δ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Δ)).mpr hm_lb
      have hexp_le : Real.exp (-(m : ℝ) / (2 : ℝ) ^ Δ) ≤ Real.exp (-(α * (n : ℝ))) :=
        Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      have heq : (2 : ℝ) ^ n * Real.exp (-(α * (n : ℝ))) = (2 * Real.exp (-α)) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    exact le_trans hsplit (add_le_add hexp_prob hsat_ub)
  have hbad_side_of_good : ∀ φ : DeltaCNF n m Δ, φ ∉ badCNF →
      ((Finset.univ.filter (fun side : Fin n → Bool =>
        ¬ IsGoodPartitionRSSY φ r δ ε_err side)).card : ℝ) / (2 : ℝ) ^ n ≤
        2 * (n : ℝ) ^ (-(c * τ)) := by
    intro φ hφ
    have hnot : ¬ ((∃ a : Assignment n, φ.toCNF.eval a = true) ∨
        ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ))) :=
      fun h => hφ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h⟩)
    have hexpφ : IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)) := by
      by_contra hne; exact hnot (Or.inr hne)
    have hlem8 := rssy25_lem8_random_partition φ hΔ1 hΔn hm1 hδ0 hδ1 hT_pos hε_mk_pos
      hexpφ hmarkov hnonempty
    dsimp only at hlem8
    rw [hε_err_eq] at hlem8
    exact hlem8
  have hbadPairs_prob :
      (badPairs.card : ℝ) / (Fintype.card (DeltaCNF n m Δ × (Fin n → Bool)) : ℝ) ≤
        18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n + 2 * (n : ℝ) ^ (-(c * τ)) :=
    rssy_badPairs_prob_le_of_side_bound hΔn badCNF
      (fun φ side => IsGoodPartitionRSSY φ r δ ε_err side)
      (by positivity) hbadCNF_prob hbad_side_of_good
  have hgood_prot_bound : ∀ (φ : DeltaCNF n m Δ) (side : Fin n → Bool),
      IsGoodPartitionRSSY φ r δ ε_err side →
      ∀ π : PubRandProtocol (XDom side) (YDom side) (Fin m),
        π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
        ¬ (1 / 100 : ℝ) * (Fintype.card (XDom side × YDom side) : ℝ) ≤
          (∑ xy : XDom side × YDom side, (countFin (fun r_coin =>
            decide ((φ.toIndexedCNF ((π.prot r_coin).eval xy.1 xy.2)).eval
              (combineAssign side xy.1 xy.2) = false)) : ℝ)) / (π.R : ℝ) :=
    fun φ side hgood π hcost =>
      rssy_good_partition_protocol_lt_one_hundredth φ side hn1 hΔ1 hc hδ0 hδ1 hγ0 hγ1
        hαmax_pos hpart_gap hκ0 hcomm0 hc_comm_lt1 rfl hΔ_log hm_ub hr1 hrΔ
        (le_trans hN0_cost hn) (le_trans hN0_term hn) (le_trans hN0_err hn) he_gap he_part
        hgood π hcost
  refine ⟨hbadPairs_prob, ?_, hbadCNF_prob, ?_⟩
  · intro ps hps
    have hnot_or : ¬ (ps.1 ∈ badCNF ∨ ¬ IsGoodPartitionRSSY ps.1 r δ ε_err ps.2) :=
      fun h => hps (Finset.mem_filter.mpr ⟨Finset.mem_univ ps, h⟩)
    have hnot_cnf : ps.1 ∉ badCNF := fun h => hnot_or (Or.inl h)
    have hgood : IsGoodPartitionRSSY ps.1 r δ ε_err ps.2 := by
      by_contra hng; exact hnot_or (Or.inr hng)
    have hnot_formula : ¬ ((∃ a : Assignment n, ps.1.toCNF.eval a = true) ∨
        ¬ IsBipartiteExpander ps.1.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ))) :=
      fun h => hnot_cnf (Finset.mem_filter.mpr ⟨Finset.mem_univ ps.1, h⟩)
    have hunsat : ps.1.toCNF.Unsatisfiable := fun a => by
      by_contra hne
      exact hnot_formula (Or.inl ⟨a, Bool.eq_true_of_not_eq_false hne⟩)
    refine ⟨hunsat, fun π hcost => hgood_prot_bound ps.1 ps.2 hgood π hcost, fun π hcost hwc => ?_⟩
    apply hgood_prot_bound ps.1 ps.2 hgood π hcost
    have hRpos : (0 : ℝ) < (π.R : ℝ) := Nat.cast_pos.mpr π.hR
    rw [le_div_iff₀ hRpos]
    calc (1 / 100 : ℝ) * (Fintype.card (XDom ps.2 × YDom ps.2) : ℝ) * (π.R : ℝ)
        = ∑ _xy : XDom ps.2 × YDom ps.2, (1 / 100 : ℝ) * (π.R : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ xy : XDom ps.2 × YDom ps.2, (countFin (fun r_coin =>
            decide ((ps.1.toIndexedCNF ((π.prot r_coin).eval xy.1 xy.2)).eval
              (combineAssign ps.2 xy.1 xy.2) = false)) : ℝ) :=
          Finset.sum_le_sum fun xy _ => hwc xy.1 xy.2
  · intro φ hφ
    have hnot_formula : ¬ ((∃ a : Assignment n, φ.toCNF.eval a = true) ∨
        ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ))) :=
      fun h => hφ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h⟩)
    have hunsat : φ.toCNF.Unsatisfiable := fun a => by
      by_contra hne
      exact hnot_formula (Or.inl ⟨a, Bool.eq_true_of_not_eq_false hne⟩)
    have hn_s_div : Nat.ceil (((2 : ℝ) / (1 / 2 : ℝ)) ^ (1 / (c * τ))) ≤ n := by
      convert le_trans hN0_side hn using 2
      norm_num
    exact rssy_good_cnf_exists_good_side φ δ ε_err c τ c_comm hn1 hcτ hn_s_div
      hunsat (hbad_side_of_good φ hφ) (hgood_prot_bound φ)

end YaoAndParametricLB

/-! ## Section 4: Concrete `Theorem 4` Instantiations (`c ≥ 40` and `c > 800`) -/

section ConcreteTheorem4

/-- **RSSY25 `Theorem 4` (Strengthened `c ≥ 40` Regime):**
for EVERY `α > Real.log 2`, `α_max ≥ α`, and `c ≥ 40`, taking `δ = 1 / 5`, `α_7 = δ / 2 = 1 / 10`,
`γ = 4 / 5`, and `τ = 1 / 40` (where `H(1/5) < 29/40` gives `c * (1 - 1/5 - H(1/5) - 1/40) > 2 > 1`
and `γ * δ * c ≥ 32 / 5 > 4`), there exist `κ, c_comm > 0` and `N₀ : Nat` such that for all
`n ≥ N₀`, `c * log₂ n ≤ Δ ≤ n`, and `α * n * 2 ^ Δ ≤ m ≤ α_max * n * 2 ^ Δ`, all but an
`18 * α_max ^ 2 / n ^ 2 + (2 * exp (-α)) ^ n + 2 * n ^ (-(c / 40)) = o(1)` fraction of random
pairs `(φ, side)` are unsatisfiable and require randomized communication cost exceeding
`Nat.floor (c_comm * n)` (even at `1 / 100` success probability, hence also at `2 / 3`). -/
theorem rssy25_theorem4_c_ge_40 {α α_max c : ℝ}
    (hα_ln2 : Real.log 2 < α) (hα_le : α ≤ α_max) (hc : 40 ≤ c) :
    ∃ (κ c_comm : ℝ) (N₀ : Nat),
      0 < κ ∧ 0 < c_comm ∧ 2 * Real.exp (-α) < 1 ∧
      ∀ (n Δ m : Nat), N₀ ≤ n →
        c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) → Δ ≤ n →
        α * (n : ℝ) * (2 : ℝ) ^ Δ ≤ (m : ℝ) → (m : ℝ) ≤ α_max * (n : ℝ) * (2 : ℝ) ^ Δ →
        let r := max 1 (Nat.floor (κ * (n : ℝ) / (Δ : ℝ)))
        let badCNF := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - (1 / 5 : ℝ) / 2) * (Δ : ℝ)))
        let ε_err := (m : ℝ) * (2 : ℝ) ^ ((binEntropy (1 / 5 : ℝ) + (1 / 5 : ℝ) + (1 / 40 : ℝ) - 2) * (Δ : ℝ))
        let badPairs := Finset.univ.filter (fun ps : DeltaCNF n m Δ × (Fin n → Bool) =>
          ps.1 ∈ badCNF ∨ ¬ IsGoodPartitionRSSY ps.1 r (1 / 5 : ℝ) ε_err ps.2)
        (badPairs.card : ℝ) / (Fintype.card (DeltaCNF n m Δ × (Fin n → Bool)) : ℝ) ≤
          18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n +
            2 * (n : ℝ) ^ (-(c * (1 / 40 : ℝ))) ∧
        (∀ ps : DeltaCNF n m Δ × (Fin n → Bool), ps ∉ badPairs →
          ps.1.toCNF.Unsatisfiable ∧
          (∀ π : PubRandProtocol (XDom ps.2) (YDom ps.2) (Fin m),
            π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
            ¬ ∀ x y, (1 / 100 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
              decide ((ps.1.toIndexedCNF ((π.prot r_coin).eval x y)).eval
                (combineAssign ps.2 x y) = false)) : ℝ))) ∧
        (badCNF.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
          18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n ∧
        (∀ φ : DeltaCNF n m Δ, φ ∉ badCNF →
          φ.toCNF.Unsatisfiable ∧
          ∃ side : Fin n → Bool,
            ∀ π : PubRandProtocol (XDom side) (YDom side) (Fin m),
              π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
              ¬ ∀ x y, (1 / 100 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
                decide ((φ.toIndexedCNF ((π.prot r_coin).eval x y)).eval
                  (combineAssign side x y) = false)) : ℝ)) := by
  have hH := binEntropy_one_fifth_lt
  have hpart : (1 : ℝ) < c * (1 - (1 / 5 : ℝ) - binEntropy (1 / 5 : ℝ) - (1 / 40 : ℝ)) := by
    nlinarith
  have hcomm : (4 : ℝ) < (4 / 5 : ℝ) * (1 / 5 : ℝ) * c := by linarith
  obtain ⟨κ, c_comm, N₀, hκ0, hcomm0, h2e, hmain⟩ :=
    rssy25_random_cnf_comm_lb_parametric hα_ln2 hα_le (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 40) hpart hcomm
  refine ⟨κ, c_comm, N₀, hκ0, hcomm0, h2e, fun n Δ m hn hΔ_log hΔn hm_lb hm_ub => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmain n Δ m hn hΔ_log hΔn hm_lb hm_ub
  exact ⟨h1, fun ps hps => ⟨(h2 ps hps).1, (h2 ps hps).2.2⟩, h3, h4⟩

/-- **RSSY25 `Theorem 4` (Original Paper `c > 800` Regime):**
for EVERY `α > Real.log 2`, `α_max ≥ α`, and `c > 800`, taking `δ = 1 / 10`, `α_7 = γ = 1 / 20`,
and `τ = 1 / 10` (where `H(1/10) < 47/100` gives `c * (1 - 1/10 - H(1/10) - 1/10) > 264 > 1`
and `γ * δ * c > 4`), random `(φ, side)` are unsatisfiable and require randomized communication
cost exceeding `Nat.floor (c_comm * n)` with high probability. -/
theorem rssy25_theorem4_c_gt_800 {α α_max c : ℝ}
    (hα_ln2 : Real.log 2 < α) (hα_le : α ≤ α_max) (hc : 800 < c) :
    ∃ (κ c_comm : ℝ) (N₀ : Nat),
      0 < κ ∧ 0 < c_comm ∧ 2 * Real.exp (-α) < 1 ∧
      ∀ (n Δ m : Nat), N₀ ≤ n →
        c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) → Δ ≤ n →
        α * (n : ℝ) * (2 : ℝ) ^ Δ ≤ (m : ℝ) → (m : ℝ) ≤ α_max * (n : ℝ) * (2 : ℝ) ^ Δ →
        let r := max 1 (Nat.floor (κ * (n : ℝ) / (Δ : ℝ)))
        let badCNF := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - (1 / 10 : ℝ) / 2) * (Δ : ℝ)))
        let ε_err := (m : ℝ) * (2 : ℝ) ^ ((binEntropy (1 / 10 : ℝ) + (1 / 10 : ℝ) + (1 / 10 : ℝ) - 2) * (Δ : ℝ))
        let badPairs := Finset.univ.filter (fun ps : DeltaCNF n m Δ × (Fin n → Bool) =>
          ps.1 ∈ badCNF ∨ ¬ IsGoodPartitionRSSY ps.1 r (1 / 10 : ℝ) ε_err ps.2)
        (badPairs.card : ℝ) / (Fintype.card (DeltaCNF n m Δ × (Fin n → Bool)) : ℝ) ≤
          18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n +
            2 * (n : ℝ) ^ (-(c * (1 / 10 : ℝ))) ∧
        (∀ ps : DeltaCNF n m Δ × (Fin n → Bool), ps ∉ badPairs →
          ps.1.toCNF.Unsatisfiable ∧
          (∀ π : PubRandProtocol (XDom ps.2) (YDom ps.2) (Fin m),
            π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
            ¬ ∀ x y, (1 / 100 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
              decide ((ps.1.toIndexedCNF ((π.prot r_coin).eval x y)).eval
                (combineAssign ps.2 x y) = false)) : ℝ))) ∧
        (badCNF.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
          18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n ∧
        (∀ φ : DeltaCNF n m Δ, φ ∉ badCNF →
          φ.toCNF.Unsatisfiable ∧
          ∃ side : Fin n → Bool,
            ∀ π : PubRandProtocol (XDom side) (YDom side) (Fin m),
              π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
              ¬ ∀ x y, (1 / 100 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
                decide ((φ.toIndexedCNF ((π.prot r_coin).eval x y)).eval
                  (combineAssign side x y) = false)) : ℝ)) := by
  have hH := binEntropy_one_tenth_lt
  have hpart : (1 : ℝ) < c * (1 - (1 / 10 : ℝ) - binEntropy (1 / 10 : ℝ) - (1 / 10 : ℝ)) := by
    nlinarith
  have hcomm : (4 : ℝ) < (1 / 20 : ℝ) * (1 / 10 : ℝ) * c := by linarith
  obtain ⟨κ, c_comm, N₀, hκ0, hcomm0, h2e, hmain⟩ :=
    rssy25_random_cnf_comm_lb_parametric hα_ln2 hα_le (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 10) hpart hcomm
  refine ⟨κ, c_comm, N₀, hκ0, hcomm0, h2e, fun n Δ m hn hΔ_log hΔn hm_lb hm_ub => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmain n Δ m hn hΔ_log hΔn hm_lb hm_ub
  exact ⟨h1, fun ps hps => ⟨(h2 ps hps).1, (h2 ps hps).2.2⟩, h3, h4⟩

/-- **Non-Vacuous Canonical Unsatisfiable `(40 * log₂ n)`-CNF Instantiation
(`rssy25_theorem4_canonical_log_cnf`):**
explicitly instantiates `rssy25_theorem4_c_ge_40` at `c = 40`, `α = 1 > Real.log 2`,
`Δ(n) = Nat.ceil (40 * log₂ n)`, and `m(n) = n * 2 ^ Δ(n)`, proving that for ALL `n ≥ N₁`,
`Δ(n) ≤ n` holds unconditionally and all but an `18 / n ^ 2 + (2 / e) ^ n + 2 / n` fraction of
random `(φ, side)` are unsatisfiable and require `≥ c_comm * n` randomized communication (even at
`1 / 100` worst-case success probability, and therefore also at `2 / 3`). -/
theorem rssy25_theorem4_canonical_log_cnf :
    ∃ (κ c_comm : ℝ) (N₁ : Nat),
      0 < κ ∧ 0 < c_comm ∧ 2 * Real.exp (-1) < 1 ∧
      ∀ n : Nat, N₁ ≤ n →
        let Δ := Nat.ceil ((40 : ℝ) * Real.logb 2 (n : ℝ))
        let m := n * 2 ^ Δ
        let r := max 1 (Nat.floor (κ * (n : ℝ) / (Δ : ℝ)))
        let badCNF := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - (1 / 5 : ℝ) / 2) * (Δ : ℝ)))
        let ε_err := (m : ℝ) * (2 : ℝ) ^ ((binEntropy (1 / 5 : ℝ) + (1 / 5 : ℝ) + (1 / 40 : ℝ) - 2) * (Δ : ℝ))
        let badPairs := Finset.univ.filter (fun ps : DeltaCNF n m Δ × (Fin n → Bool) =>
          ps.1 ∈ badCNF ∨ ¬ IsGoodPartitionRSSY ps.1 r (1 / 5 : ℝ) ε_err ps.2)
        (badPairs.card : ℝ) / (Fintype.card (DeltaCNF n m Δ × (Fin n → Bool)) : ℝ) ≤
          18 / (n : ℝ) ^ 2 + (2 * Real.exp (-1)) ^ n + 2 / (n : ℝ) ∧
        (∀ ps : DeltaCNF n m Δ × (Fin n → Bool), ps ∉ badPairs →
          ps.1.toCNF.Unsatisfiable ∧
          (∀ π : PubRandProtocol (XDom ps.2) (YDom ps.2) (Fin m),
            π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
            ¬ ∀ x y, (2 / 3 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
              decide ((ps.1.toIndexedCNF ((π.prot r_coin).eval x y)).eval
                (combineAssign ps.2 x y) = false)) : ℝ))) ∧
        (∀ φ : DeltaCNF n m Δ, φ ∉ badCNF →
          φ.toCNF.Unsatisfiable ∧
          ∃ side : Fin n → Bool,
            ∀ π : PubRandProtocol (XDom side) (YDom side) (Fin m),
              π.cost ≤ Nat.floor (c_comm * (n : ℝ)) →
              ¬ ∀ x y, (2 / 3 : ℝ) * (π.R : ℝ) ≤ (countFin (fun r_coin =>
                decide ((φ.toIndexedCNF ((π.prot r_coin).eval x y)).eval
                  (combineAssign side x y) = false)) : ℝ)) := by
  have hln2_lt1 : Real.log 2 < (1 : ℝ) := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2e
    rwa [Real.log_exp] at this
  obtain ⟨κ, c_comm, N₀, hκ0, hcomm0, h2e, hmain⟩ :=
    rssy25_theorem4_c_ge_40 (α := 1) (α_max := 1) (c := 40) hln2_lt1 (le_refl 1) (le_refl 40)
  obtain ⟨N_log, hN_log⟩ := logb_two_le_rpow_const (η := 1 / 2) (by norm_num)
  let N₁ := max (max N₀ N_log) (max (41 ^ 2) 4)
  refine ⟨κ, c_comm, N₁, hκ0, hcomm0, h2e, fun n hn => ?_⟩
  let Δ := Nat.ceil ((40 : ℝ) * Real.logb 2 (n : ℝ))
  let m := n * 2 ^ Δ
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_log : N_log ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_sq : 41 ^ 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hΔ_log : (40 : ℝ) * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔn : Δ ≤ n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) h1
    have hceil_lt : (Δ : ℝ) < (40 : ℝ) * Real.logb 2 (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlog_nn)
    have hlog_le := hN_log n hn_log
    have h1_sqrt : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have hΔ_sqrt : (Δ : ℝ) ≤ 41 * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have h2 : (41 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn_sq
    have h41_le : (41 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow] at hsq
      exact hsq
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h41_le (by positivity : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    have hsq_n : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnpos]; norm_num
    rw [hsq_n] at hmul
    exact_mod_cast le_trans hΔ_sqrt hmul
  have hm_eq : (m : ℝ) = 1 * (n : ℝ) * (2 : ℝ) ^ Δ := by
    dsimp only [m]; push_cast; ring
  obtain ⟨h1, h2, _, h4⟩ := hmain n Δ m hn0 hΔ_log hΔn (le_of_eq hm_eq.symm) (le_of_eq hm_eq)
  have h1' :
      ((Finset.univ.filter (fun ps : DeltaCNF n m Δ × (Fin n → Bool) =>
        ps.1 ∈ Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF (max 1 (Nat.floor (κ * (n : ℝ) / (Δ : ℝ))))
            Δ ((1 - (1 / 5 : ℝ) / 2) * (Δ : ℝ))) ∨
        ¬ IsGoodPartitionRSSY ps.1 (max 1 (Nat.floor (κ * (n : ℝ) / (Δ : ℝ))))
            (1 / 5 : ℝ) ((m : ℝ) * (2 : ℝ) ^ ((binEntropy (1 / 5 : ℝ) +
              (1 / 5 : ℝ) + (1 / 40 : ℝ) - 2) * (Δ : ℝ))) ps.2)).card : ℝ) /
        (Fintype.card (DeltaCNF n m Δ × (Fin n → Bool)) : ℝ) ≤
      18 / (n : ℝ) ^ 2 + (2 * Real.exp (-1)) ^ n + 2 / (n : ℝ) := by
    have h1' := h1
    rw [one_pow, mul_one, show -(40 * (1 / 40 : ℝ)) = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one, ← div_eq_mul_inv] at h1'
    exact h1'
  refine ⟨h1', fun ps hps => ⟨(h2 ps hps).1, fun π hcost hwc => ?_⟩, fun φ hφ => ?_⟩
  · apply (h2 ps hps).2 π hcost
    intro x y
    have h1 := hwc x y
    have hRnn : (0 : ℝ) ≤ (π.R : ℝ) := Nat.cast_nonneg _
    linarith
  · obtain ⟨hunsat, side, hside⟩ := h4 φ hφ
    refine ⟨hunsat, side, fun π hcost hwc => hside π hcost fun x y => ?_⟩
    have h1 := hwc x y
    have hRnn : (0 : ℝ) ≤ (π.R : ℝ) := Nat.cast_nonneg _
    linarith

end ConcreteTheorem4

end PNP.RSSY25RandomCNFPartitionCore
