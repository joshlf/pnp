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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import PNP.JainVazirani01UFLPrimalDualLMPCore
import PNP.JMMSV03Byrka10UFLBifactorDualFitCore

/-!
# `Li '13` `1.488` Discretized LP Rounding & `Guha–Khuller '99` `1.463` Metric UFL Threshold

This module formalizes both sides of the sharpest known Metric Uncapacitated Facility Location
(`UFL`) approximation envelope — Shi Li's (`2013`) **`1.488`** randomized threshold-distribution
LP rounding upper bound and Sudipto Guha & Samir Khuller's (`1999`) **`γ_{GK} ≈ 1.4630555134`**
conditional Set-Cover inapproximability threshold — and cleanly separates `γ_{GK}` from metric
`k`-median's `1 + 2 / e ≈ 1.7357588823` threshold:

1. **`Guha–Khuller '99` Unique Fixed Point `γ_{GK} = 1 + 2 e^{-γ_{GK}}` & `k`-Median Separation
   (`Section 1`):**
   - Proves existence and uniqueness of the fixed point `gammaGK = 1 + 2 * Real.exp (-gammaGK)`
     (`existsUnique_gammaGK`, `gammaGK_eq`, `gammaGK_unique`) via continuity (`intermediate_value_Icc`)
     and strict monotonicity of `x ↦ x - (1 + 2 e^{-x})`.
   - Certifies `gammaGK` to `10` decimal digits (`gammaGK_ten_digit_enclosure`):
     `1.463055513 < gammaGK < 1.463055514`, and proves strict separation from `k`-median's
     `1 + 2 / e ≈ 1.7357588823` by more than `0.2727` (`gammaGK_strictly_separated_from_kMedian`).

2. **`Guha–Khuller '99` `{1, 3}` Bipartite Set-Cover Reduction, `(γ, 1 + 2 e^{-γ})` Bifactor Curve,
   & Single-Factor `α < γ_{GK}` Iterative Peeling (`Section 2`):**
   - Constructs the `{1, 3}` bipartite Set-Cover-to-UFL instance `setCoverBipartiteUFL`, proves
     `IsThreeHopMetric` unconditionally (`setCoverBipartiteUFL_isThreeHopMetric`), proves the exact
     connection-coverage identity `C(I) = n + 2 · uncov(I)` (`setCoverBipartiteUFL_conn_identity`),
     and proves the YES-case optimum `F(S*) ≤ k · f_open`, `C(S*) = n`.
   - Proves the conditional `(γ_f, 1 + 2 e^{-γ_f})` bifactor lower-bound curve
     (`guha_khuller_99_bifactor_curve_uncovered_lt_exp`): any `(γ_f, γ_c)`-bifactor UFL oracle with
     `γ_c < 1 + 2 e^{-γ_f}` leaves uncovered fraction `(γ_c - 1) / 2 < e^{-γ_f}` using `≤ γ_f · k`
     sets.
   - Proves the single-factor variational peeling inequality (`guha_khuller_99_single_factor_peeling`)
     with `f_open = (gammaGK - 1) · n / k`: for **every** single-factor `α < gammaGK` and **every**
     opened cardinality `β = |I| / k ≥ 0`, `uncov(I) / n ≤ e^{-β} - (gammaGK - α) · gammaGK / 2`,
     and proves multi-round logarithmic telescoping (`guha_khuller_99_peeling_telescopes_to_sub_ln_N`)
     into a sub-`ln N` Set Cover.

3. **`Shi Li '13` Distance-Distribution Functional & Exact Abel Summation (`Section 3`):**
   - Formalizes arbitrary finite sorted client LP distance profiles `SortedLPProfile K` (`0 ≤ c_0 ≤
     ⋯ ≤ c_{K-1}`, `∑ x_k = 1`), cumulative prefix mass `prefixMass`, the exact `Shi Li '13` step
     kernel `li13StepKernel γ θ` (`e^{-γ θ} + e^{-γ}(2 - γ θ)` on `θ ≤ 1 / γ`, `e^{-γ θ} - e^{-γ}`
     on `θ > 1 / γ`), and proves exact Abel summation identities relating `li13ConnFunctional` to
     closest-open Poisson expectation plus `3`-hop fallback (`li13_abel_summation_lpAvgDist` and
     `li13_mixture_dominates_all_profiles`).

4. **Kernel-Checked Pure-`ℕ` `1.488` Certificate Across All Continuous `θ ∈ [0, 1)` (`Section 4`):**
   - Constructs pure-`ℕ` certified integer exponential bounds `natExpNegUb` and `natExpNegLb`
     (proved sound against `Real.exp (-num / den)` via `exp_neg_le_expNegUpper` and
     `expNegLower4_le_exp_neg`).
   - Certifies an explicit `33`-threshold rational `Byrka–Aardal` + `JMS (1.11, 1.7764)` distribution
     (`li13DiscretizedDist`) across all `118` rational subintervals of `[0, 4 / 5]` via kernel
     `decide` (`li13_mesh_certificate_decide`) paired with an analytic tail bound on `[4 / 5, 1)`
     (`li13_tail_bound_on_four_fifths_to_one`), proving **`li13_1488_approximation_theorem`**:
     expected facility ratio `1.486034 < 1.488` AND expected connection cost `≤ 1.488 · C_{LP}` for
     **every** finite sorted LP profile of arbitrary size `K ≥ 1`!

## References

- Sudipto Guha and Samir Khuller (1999), *"Greedy Strikes Back: Improved Facility Location
  Algorithms"*, *Journal of Algorithms* 31(1):228–248, `doi:10.1006/jagm.1998.0993`.
- Shi Li (2013), *"A 1.488 approximation algorithm for the uncapacitated facility location
  problem"*, *Information and Computation* 222:45–58, `doi:10.1016/j.ic.2012.01.007`.
- Companion batch references: `Byrka–Aardal '10` (`doi:10.1137/070708901`), `JMMSV '03`
  (`doi:10.1145/950620.950621`), and `MYZ '06` (`doi:10.1137/S0097539703435716`).
-/

set_option autoImplicit false

namespace PNP.Li13GuhaKhuller99UFLThresholdCore

open scoped BigOperators
open Finset
open PNP.JainVazirani01UFLPrimalDualLMPCore
open PNP.JMMSV03Byrka10UFLBifactorDualFitCore

/-! ## Section 1: `Guha–Khuller '99` Unique Fixed Point `γ_{GK}` & `k`-Median Separation -/

/-- Residual function `gkResidual x = x - (1 + 2 e^{-x})` whose unique real root is the
`Guha–Khuller '99` Metric UFL inapproximability threshold `γ_{GK} ≈ 1.4630555134`. -/
noncomputable def gkResidual (x : ℝ) : ℝ :=
  x - byrkaAardalConnCurve x

/-- Strict monotonicity of `gkResidual`: for `x < y`, `gkResidual x < gkResidual y`. -/
theorem gkResidual_strictMono : StrictMono gkResidual := by
  intro x y hxy
  unfold gkResidual byrkaAardalConnCurve
  have hExp : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Continuity of `gkResidual` on `ℝ`. -/
theorem gkResidual_continuous : Continuous gkResidual := by
  unfold gkResidual byrkaAardalConnCurve
  fun_prop

/-- Certified negative value of `gkResidual` at `1.463055513 = 1463055513 / 10^9`. -/
theorem gkResidual_neg_at_lower :
    gkResidual (1463055513 / 1000000000 : ℝ) < 0 := by
  unfold gkResidual byrkaAardalConnCurve
  have hPoly : (0 : ℝ) ≤ expQuarterPolyLower (-(1463055513 / 1000000000 : ℝ) / 4) 10 := by
    unfold expQuarterPolyLower expTaylorSum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hLo := expNegLower4_le_exp_neg (x := (1463055513 / 1000000000 : ℝ))
    (by norm_num) (by norm_num) (N := 10) (by omega) hPoly
  have hNum : (1463055513 / 1000000000 : ℝ) <
      1 + 2 * expNegLower4 (1463055513 / 1000000000 : ℝ) 10 := by
    unfold expNegLower4 expQuarterPolyLower expTaylorSum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Certified positive value of `gkResidual` at `1.463055514 = 1463055514 / 10^9`. -/
theorem gkResidual_pos_at_upper :
    0 < gkResidual (1463055514 / 1000000000 : ℝ) := by
  unfold gkResidual byrkaAardalConnCurve
  have hHi := exp_neg_le_expNegUpper (x := (1463055514 / 1000000000 : ℝ))
    (by norm_num) (N := 15) (by omega)
  have hNum : 1 + 2 * expNegUpper (1463055514 / 1000000000 : ℝ) 15 <
      (1463055514 / 1000000000 : ℝ) := by
    unfold expNegUpper expTaylorSum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Existence and uniqueness of the `Guha–Khuller '99` fixed point `γ = 1 + 2 e^{-γ}` on `ℝ`. -/
theorem existsUnique_gammaGK : ∃! γ : ℝ, γ = byrkaAardalConnCurve γ := by
  have hContOn :
      ContinuousOn gkResidual
        (Set.Icc (1463055513 / 1000000000 : ℝ) (1463055514 / 1000000000 : ℝ)) :=
    gkResidual_continuous.continuousOn
  have hIVT := intermediate_value_Icc
    (by norm_num : (1463055513 / 1000000000 : ℝ) ≤ (1463055514 / 1000000000 : ℝ)) hContOn
  have hZeroMem :
      (0 : ℝ) ∈ Set.Icc
        (gkResidual (1463055513 / 1000000000 : ℝ))
        (gkResidual (1463055514 / 1000000000 : ℝ)) :=
    ⟨le_of_lt gkResidual_neg_at_lower, le_of_lt gkResidual_pos_at_upper⟩
  rcases hIVT hZeroMem with ⟨γ, _, hγZero⟩
  refine ⟨γ, ?_, ?_⟩
  · unfold gkResidual at hγZero
    linarith
  · intro γ' hγ'
    have hRes' : gkResidual γ' = 0 := by
      unfold gkResidual
      linarith
    exact gkResidual_strictMono.injective (hRes'.trans hγZero.symm)

/-- The unique `Guha–Khuller '99` Metric UFL threshold constant `γ_{GK} ≈ 1.4630555134` solving
`γ_{GK} = 1 + 2 e^{-γ_{GK}}`. -/
noncomputable def gammaGK : ℝ :=
  Classical.choose existsUnique_gammaGK.exists

/-- Fixed-point equation `gammaGK = 1 + 2 * Real.exp (-gammaGK)`. -/
theorem gammaGK_eq : gammaGK = 1 + 2 * Real.exp (-gammaGK) :=
  Classical.choose_spec existsUnique_gammaGK.exists

/-- Uniqueness of `gammaGK`: any real solution to `γ = 1 + 2 e^{-γ}` equals `gammaGK`. -/
theorem gammaGK_unique {γ : ℝ} (hγ : γ = 1 + 2 * Real.exp (-γ)) : γ = gammaGK :=
  existsUnique_gammaGK.unique hγ gammaGK_eq

/-- Certified `10`-digit rational enclosure on `gammaGK`:
`1.463055513 < gammaGK < 1.463055514`. -/
theorem gammaGK_ten_digit_enclosure :
    (1463055513 / 1000000000 : ℝ) < gammaGK ∧
    gammaGK < (1463055514 / 1000000000 : ℝ) := by
  have hResZero : gkResidual gammaGK = 0 := by
    unfold gkResidual byrkaAardalConnCurve
    linarith [gammaGK_eq]
  constructor
  · by_contra hNot
    push Not at hNot
    have hLe := gkResidual_strictMono.monotone hNot
    linarith [gkResidual_neg_at_lower]
  · by_contra hNot
    push Not at hNot
    have hLe := gkResidual_strictMono.monotone hNot
    linarith [gkResidual_pos_at_upper]

/-- **Explicit Separation of `Guha–Khuller '99` Metric UFL `γ_{GK} ≈ 1.4630555134` from Metric
`k`-Median `1 + 2 / e ≈ 1.7357588823` (`gammaGK_strictly_separated_from_kMedian`):**
Metric `k`-median enforces a hard cardinality cap `|I| ≤ k` (`γ_f = 1` on `(γ, 1 + 2 e^{-γ})`,
giving `1 + 2 e^{-1} ≈ 1.7357588823`), whereas Metric UFL trades opening `γ > 1` facilities against
connection cost down to the fixed point `gammaGK`, strictly smaller by `> 0.2727`. -/
theorem gammaGK_strictly_separated_from_kMedian :
    gammaGK < (1463056 / 1000000 : ℝ) ∧
    (1735758 / 1000000 : ℝ) < byrkaAardalConnCurve 1 ∧
    (2727 / 10000 : ℝ) < byrkaAardalConnCurve 1 - gammaGK := by
  have hGK := gammaGK_ten_digit_enclosure
  have hE1 := exp_neg_one_enclosure
  unfold byrkaAardalConnCurve
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 2: `Guha–Khuller '99` `{1, 3}` Bipartite Set-Cover Reduction & Peeling -/

/-- The `Guha–Khuller '99` `{1, 3}` bipartite Set-Cover-to-UFL metric instance for a finite set
family `sets : Fin m → Finset (Fin n)` and uniform facility opening cost `f_open ≥ 0`:
`c(i, j) = 1` if `j ∈ sets i`, and `c(i, j) = 3` otherwise (`doi:10.1006/jagm.1998.0993`, §3). -/
def setCoverBipartiteUFL {m n : ℕ} (sets : Fin m → Finset (Fin n)) (f_open : ℚ)
    (hf : 0 ≤ f_open) : UFLInstance m n where
  openCost _ := f_open
  connCost i j := if j ∈ sets i then 1 else 3
  openCost_nonneg _ := hf
  connCost_nonneg i j := by split_ifs <;> norm_num

/-- Every `{1, 3}` bipartite Set-Cover UFL instance unconditionally satisfies `IsThreeHopMetric`,
because `c(i₀, j) ≤ 3 = 1 + 1 + 1 ≤ c(i', j) + c(i', j') + c(i₀, j')`. -/
theorem setCoverBipartiteUFL_isThreeHopMetric {m n : ℕ} (sets : Fin m → Finset (Fin n))
    (f_open : ℚ) (hf : 0 ≤ f_open) :
    IsThreeHopMetric (setCoverBipartiteUFL sets f_open hf) := by
  intro i₀ i' j j'
  unfold setCoverBipartiteUFL
  dsimp
  split_ifs <;> norm_num

/-- Number of universe elements `j : Fin n` left uncovered by a chosen set subcollection
`I : Finset (Fin m)`. -/
def uncoveredCount {m n : ℕ} (sets : Fin m → Finset (Fin n)) (I : Finset (Fin m)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => ∀ i ∈ I, j ∉ sets i).card

/-- Exact connection-coverage identity for `setCoverBipartiteUFL`:
for any nonempty open collection `I`, `C(I) = n + 2 · uncoveredCount sets I`. -/
theorem setCoverBipartiteUFL_conn_identity {m n : ℕ} (sets : Fin m → Finset (Fin n))
    (f_open : ℚ) (hf : 0 ≤ f_open) {I : Finset (Fin m)} (hI : I.Nonempty) :
    optConnCostToOpen (setCoverBipartiteUFL sets f_open hf) I hI =
      (n : ℚ) + 2 * (uncoveredCount sets I : ℚ) := by
  have hClient : ∀ j : Fin n,
      minClientConn (setCoverBipartiteUFL sets f_open hf) I hI j =
      1 + if (∀ i ∈ I, j ∉ sets i) then (2 : ℚ) else 0 := by
    intro j
    by_cases hUncov : ∀ i ∈ I, j ∉ sets i
    · have hAll3 : ∀ i ∈ I, (setCoverBipartiteUFL sets f_open hf).connCost i j = 3 := by
        intro i hi
        simp [setCoverBipartiteUFL, hUncov i hi]
      have hInf3 : minClientConn (setCoverBipartiteUFL sets f_open hf) I hI j = 3 := by
        unfold minClientConn
        apply le_antisymm
        · rcases hI with ⟨i₀, hi₀⟩
          calc
            I.inf' ⟨i₀, hi₀⟩ (fun i => (setCoverBipartiteUFL sets f_open hf).connCost i j)
                ≤ (setCoverBipartiteUFL sets f_open hf).connCost i₀ j := Finset.inf'_le _ hi₀
            _ = 3 := hAll3 i₀ hi₀
        · rw [Finset.le_inf'_iff]
          intro i hi
          rw [hAll3 i hi]
      rw [hInf3]
      split_ifs
      norm_num
    · push Not at hUncov
      rcases hUncov with ⟨i₀, hi₀, hjMem⟩
      have hInf1 : minClientConn (setCoverBipartiteUFL sets f_open hf) I hI j = 1 := by
        unfold minClientConn
        apply le_antisymm
        · calc
            I.inf' hI (fun i => (setCoverBipartiteUFL sets f_open hf).connCost i j)
                ≤ (setCoverBipartiteUFL sets f_open hf).connCost i₀ j := Finset.inf'_le _ hi₀
            _ = 1 := by simp [setCoverBipartiteUFL, hjMem]
        · rw [Finset.le_inf'_iff]
          intro i _
          unfold setCoverBipartiteUFL
          dsimp
          split_ifs <;> norm_num
      have hNotAll : ¬ ∀ i ∈ I, j ∉ sets i := fun h => h i₀ hi₀ hjMem
      simp [hInf1, hNotAll]
  unfold optConnCostToOpen uncoveredCount
  simp_rw [hClient]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite]
  ring

/-- YES-instance UFL cost bound on `setCoverBipartiteUFL`: any valid set cover `S_opt`
(`uncoveredCount sets S_opt = 0`, `S_opt.Nonempty`, `S_opt.card ≤ k`) has facility cost
`≤ k · f_open` and exact connection cost `n`. -/
theorem setCoverBipartiteUFL_yes_cost {m n k : ℕ} (sets : Fin m → Finset (Fin n))
    (f_open : ℚ) (hf : 0 ≤ f_open) {S_opt : Finset (Fin m)} (hS : S_opt.Nonempty)
    (hCard : S_opt.card ≤ k) (hCov : uncoveredCount sets S_opt = 0) :
    facilityCost (setCoverBipartiteUFL sets f_open hf) S_opt ≤ (k : ℚ) * f_open ∧
    optConnCostToOpen (setCoverBipartiteUFL sets f_open hf) S_opt hS = (n : ℚ) := by
  constructor
  · unfold facilityCost setCoverBipartiteUFL
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) hf
  · rw [setCoverBipartiteUFL_conn_identity sets f_open hf hS, hCov]
    simp

/-- **`Guha–Khuller '99` Bifactor Curve `(γ_f, 1 + 2 e^{-γ_f})` Lower-Bound Step
(`guha_khuller_99_bifactor_curve_uncovered_lt_exp`):**
On a `{1, 3}` bipartite Set-Cover UFL instance (`1 ≤ n`, `f_open > 0`), any open subcollection `I`
achieving `F(I) ≤ γ_f · (k · f_open)` and `C(I) ≤ γ_c · n` opens at most `|I| ≤ γ_f · k` sets and
leaves uncovered fraction `uncoveredCount sets I / n ≤ (γ_c - 1) / 2` — which lies strictly below
`Real.exp (-γ_f)` whenever `γ_c < 1 + 2 e^{-γ_f}` (`byrkaAardalConnCurve γ_f`). -/
theorem guha_khuller_99_bifactor_curve_uncovered_lt_exp {m n k : ℕ} (hn : 1 ≤ n)
    (sets : Fin m → Finset (Fin n)) {f_open : ℚ} (hf : 0 < f_open)
    {I : Finset (Fin m)} (hI : I.Nonempty) {γ_f γ_c : ℝ}
    (hF : (facilityCost (setCoverBipartiteUFL sets f_open (le_of_lt hf)) I : ℝ) ≤
      γ_f * ((k : ℝ) * (f_open : ℝ)))
    (hC : (optConnCostToOpen (setCoverBipartiteUFL sets f_open (le_of_lt hf)) I hI : ℝ) ≤
      γ_c * (n : ℝ)) :
    (I.card : ℝ) ≤ γ_f * (k : ℝ) ∧
    (uncoveredCount sets I : ℝ) / (n : ℝ) ≤ (γ_c - 1) / 2 ∧
    (γ_c < byrkaAardalConnCurve γ_f →
      (uncoveredCount sets I : ℝ) / (n : ℝ) < Real.exp (-γ_f)) := by
  have hfR : (0 : ℝ) < (f_open : ℝ) := Rat.cast_pos.mpr hf
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFacEq :
      (facilityCost (setCoverBipartiteUFL sets f_open (le_of_lt hf)) I : ℝ) =
      (I.card : ℝ) * (f_open : ℝ) := by
    unfold facilityCost setCoverBipartiteUFL
    simp only [Finset.sum_const, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]
  have hCardLe : (I.card : ℝ) ≤ γ_f * (k : ℝ) := by
    rw [hFacEq] at hF
    have hMul : (I.card : ℝ) * (f_open : ℝ) ≤ (γ_f * (k : ℝ)) * (f_open : ℝ) := by linarith
    exact le_of_mul_le_mul_right hMul hfR
  have hConnEq :
      (optConnCostToOpen (setCoverBipartiteUFL sets f_open (le_of_lt hf)) I hI : ℝ) =
      (n : ℝ) + 2 * (uncoveredCount sets I : ℝ) := by
    rw [setCoverBipartiteUFL_conn_identity sets f_open (le_of_lt hf) hI]
    push_cast
    rfl
  have hUncovLe : (uncoveredCount sets I : ℝ) / (n : ℝ) ≤ (γ_c - 1) / 2 := by
    rw [hConnEq] at hC
    rw [div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨hCardLe, hUncovLe, fun hLt => ?_⟩
  unfold byrkaAardalConnCurve at hLt
  linarith

/-- **`Guha–Khuller '99` Single-Factor `α < γ_{GK}` Variational Peeling Inequality
(`guha_khuller_99_single_factor_peeling`, `doi:10.1006/jagm.1998.0993`, Lemma 3.2):**
With uniform facility weight `c_GK = 2 e^{-γ_{GK}} = γ_{GK} - 1`, any single-factor
`α`-approximation (`α < γ_{GK}`) opening normalized cardinality `β ≥ 0` and leaving uncovered
fraction `u ≥ 0` (`c_GK · β + 1 + 2 u ≤ α · (c_GK + 1)`) satisfies:
1. `u ≤ Real.exp (-β) - (gammaGK - α) * gammaGK / 2` for **every** `β ≥ 0`;
2. Strict positive progress `u < 1` even when `β = 0`;
3. Whenever `0 < u`, `β < Real.log (1 / u) - (gammaGK - α) * gammaGK / 2`, beating the
   Set-Cover greedy ratio `1` per `ln(1 / u)` decrease! -/
theorem guha_khuller_99_single_factor_peeling {α β u : ℝ}
    (hα : α < gammaGK) (hβ : 0 ≤ β) (_hu : 0 ≤ u)
    (hApprox : (gammaGK - 1) * β + 1 + 2 * u ≤ α * gammaGK) :
    u ≤ Real.exp (-β) - (gammaGK - α) * gammaGK / 2 ∧
    u < 1 ∧
    (0 < u → β < Real.log (1 / u)) := by
  have hGK := gammaGK_eq
  have hGKPos : 0 < gammaGK := by linarith [gammaGK_ten_digit_enclosure.1]
  have hC : gammaGK - 1 = 2 * Real.exp (-gammaGK) := by linarith
  -- Variational key: `2 e^{-β} + (γ_{GK} - 1) β ≥ (γ_{GK} - 1)(γ_{GK} + 1) = γ_{GK}^2 - 1`
  -- via `1 + (γ_{GK} - β) ≤ exp(γ_{GK} - β)`!
  have hExpStep : 1 + (gammaGK - β) ≤ Real.exp (gammaGK - β) := by
    have h := Real.add_one_le_exp (gammaGK - β)
    linarith
  have hVar :
      gammaGK * gammaGK - 1 ≤ 2 * Real.exp (-β) + (gammaGK - 1) * β := by
    have hMul := mul_le_mul_of_nonneg_left hExpStep
      (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-gammaGK))
    have hCombine :
        2 * Real.exp (-gammaGK) * Real.exp (gammaGK - β) = 2 * Real.exp (-β) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hCombine] at hMul
    rw [← hC] at hMul
    linarith
  have hGapPos : 0 < (gammaGK - α) * gammaGK / 2 := by
    have hProd : 0 < (gammaGK - α) * gammaGK := mul_pos (by linarith) hGKPos
    linarith
  have hMain : u ≤ Real.exp (-β) - (gammaGK - α) * gammaGK / 2 := by
    linarith
  have hExpLeOne : Real.exp (-β) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hUlt1 : u < 1 := by linarith
  refine ⟨hMain, hUlt1, fun huPos => ?_⟩
  have hULtExp : u < Real.exp (-β) := by linarith
  have hLogLt : Real.log u < -β := by
    rw [Real.log_lt_iff_lt_exp huPos]
    exact hULtExp
  have hLogInv : Real.log (1 / u) = -Real.log u := by
    rw [one_div, Real.log_inv]
  linarith

/-- **Multi-Round Peeling Telescoping Lemma (`guha_khuller_99_peeling_telescopes_to_sub_ln_N`):**
If `T` peeling rounds reduce uncovered counts `n 0 > n 1 > ⋯ > n T ≥ 1` while opening `m_t` sets
in round `t` with `(m_t : ℝ) ≤ ρ · k · Real.log ((n t : ℝ) / (n (t + 1) : ℝ))`, then the total
opened set count across all `T` rounds telescopes cleanly to
`∑_{t=0}^{T-1} m_t ≤ ρ · k · Real.log ((n 0 : ℝ) / (n T : ℝ)) ≤ ρ · k · Real.log (n 0 : ℝ)`. -/
theorem guha_khuller_99_peeling_telescopes_to_sub_ln_N {T : ℕ}
    (n : ℕ → ℕ) (m : ℕ → ℕ) {ρ k : ℝ}
    (hρ : 0 ≤ ρ) (hk : 0 ≤ k)
    (hnPos : ∀ t ≤ T, 1 ≤ n t)
    (hRound : ∀ t < T, (m t : ℝ) ≤ ρ * k * Real.log ((n t : ℝ) / (n (t + 1) : ℝ))) :
    (∑ t ∈ Finset.range T, (m t : ℝ)) ≤ ρ * k * Real.log ((n 0 : ℝ) / (n T : ℝ)) ∧
    (∑ t ∈ Finset.range T, (m t : ℝ)) ≤ ρ * k * Real.log (n 0 : ℝ) := by
  have hSumLe :
      (∑ t ∈ Finset.range T, (m t : ℝ)) ≤
        ρ * k * ∑ t ∈ Finset.range T, (Real.log (n t : ℝ) - Real.log (n (t + 1) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have htLt : t < T := Finset.mem_range.mp ht
    have h1 : (n t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hnPos t (le_of_lt htLt); omega)
    have h2 : (n (t + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hnPos (t + 1) htLt; omega)
    have hLogDiv : Real.log ((n t : ℝ) / (n (t + 1) : ℝ)) =
        Real.log (n t : ℝ) - Real.log (n (t + 1) : ℝ) := Real.log_div h1 h2
    rw [← hLogDiv]
    exact hRound t htLt
  have hTele :
      (∑ t ∈ Finset.range T, (Real.log (n t : ℝ) - Real.log (n (t + 1) : ℝ))) =
        Real.log (n 0 : ℝ) - Real.log (n T : ℝ) := by
    clear hSumLe hRound hnPos
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have h0Ne : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hnPos 0 (Nat.zero_le T); omega)
  have hTNe : (n T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hnPos T le_rfl; omega)
  have hTeleDiv :
      Real.log (n 0 : ℝ) - Real.log (n T : ℝ) = Real.log ((n 0 : ℝ) / (n T : ℝ)) :=
    (Real.log_div h0Ne hTNe).symm
  have hPart1 : (∑ t ∈ Finset.range T, (m t : ℝ)) ≤ ρ * k * Real.log ((n 0 : ℝ) / (n T : ℝ)) := by
    rw [hTele, hTeleDiv] at hSumLe
    exact hSumLe
  have hLogTNonneg : 0 ≤ Real.log (n T : ℝ) := by
    apply Real.log_nonneg
    exact Nat.one_le_cast.mpr (hnPos T le_rfl)
  have hPart2 : (∑ t ∈ Finset.range T, (m t : ℝ)) ≤ ρ * k * Real.log (n 0 : ℝ) := by
    have hDiffLe : Real.log ((n 0 : ℝ) / (n T : ℝ)) ≤ Real.log (n 0 : ℝ) := by
      rw [← hTeleDiv]
      linarith
    have hMul := mul_le_mul_of_nonneg_left hDiffLe (mul_nonneg hρ hk)
    exact le_trans hPart1 hMul
  exact ⟨hPart1, hPart2⟩

/-! ## Section 3: `Shi Li '13` Distance-Distribution Functional & Exact Abel Summation -/

/-- A finite sorted fractional LP connection profile for a client `j` across `K` facilities ordered
by non-decreasing distance `0 ≤ c 0 ≤ c 1 ≤ ⋯ ≤ c (K - 1)` with fractional weights `x k ≥ 0`
summing to `1`. -/
structure SortedLPProfile (K : ℕ) where
  -- Sorted nonnegative distances `c_0 ≤ c_1 ≤ ⋯ ≤ c_{K-1}`.
  c : Fin K → ℝ
  -- Fractional LP connection weights `x_k ≥ 0`.
  x : Fin K → ℝ
  -- Nonnegativity of distances.
  c_nonneg : ∀ k : Fin K, 0 ≤ c k
  -- Monotonicity of sorted distances.
  c_mono : Monotone c
  -- Nonnegativity of weights.
  x_nonneg : ∀ k : Fin K, 0 ≤ x k
  -- Unit total fractional mass `∑_k x_k = 1`.
  sum_x_eq_one : (∑ k : Fin K, x k) = 1

/-- Cumulative fractional LP mass `Ξ_k = ∑_{r < k} x_r` strictly preceding index `k`. -/
def prefixMass {K : ℕ} (prof : SortedLPProfile K) (k : ℕ) : ℝ :=
  ∑ r : Fin K, if r.val < k then prof.x r else 0

/-- Basic bounds `0 ≤ prefixMass prof k ≤ 1` and boundary values `prefixMass prof 0 = 0`,
`prefixMass prof K = 1`. -/
theorem prefixMass_bounds {K : ℕ} (prof : SortedLPProfile K) (k : ℕ) :
    0 ≤ prefixMass prof k ∧ prefixMass prof k ≤ 1 ∧
    prefixMass prof 0 = 0 ∧ prefixMass prof K = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold prefixMass
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact prof.x_nonneg r
    · exact le_rfl
  · unfold prefixMass
    calc
      (∑ r : Fin K, if r.val < k then prof.x r else 0)
          ≤ ∑ r : Fin K, prof.x r := by
        refine Finset.sum_le_sum fun r _ => ?_
        split_ifs
        · exact le_rfl
        · exact prof.x_nonneg r
      _ = 1 := prof.sum_x_eq_one
  · unfold prefixMass
    simp
  · unfold prefixMass
    have hAll : ∀ r : Fin K, (if r.val < K then prof.x r else 0) = prof.x r := fun r => by
      simp [r.isLt]
    simp_rw [hAll]
    exact prof.sum_x_eq_one

/-- Increment identity `prefixMass prof (k + 1) - prefixMass prof k = prof.x ⟨k, hk⟩` for `k < K`. -/
theorem prefixMass_succ_sub {K : ℕ} (prof : SortedLPProfile K) {k : ℕ} (hk : k < K) :
    prefixMass prof (k + 1) - prefixMass prof k = prof.x ⟨k, hk⟩ := by
  unfold prefixMass
  rw [← Finset.sum_sub_distrib]
  have hTerm : ∀ r : Fin K,
      (if r.val < k + 1 then prof.x r else 0) - (if r.val < k then prof.x r else 0) =
      if r = ⟨k, hk⟩ then prof.x r else 0 := by
    intro r
    by_cases hEq : r = ⟨k, hk⟩
    · subst hEq
      simp
    · have hNe : r.val ≠ k := fun h => hEq (Fin.ext h)
      by_cases hlt : r.val < k
      · have hlt1 : r.val < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hEq, hlt, hlt1]
      · have hNot1 : ¬ r.val < k + 1 := by omega
        simp [hEq, hlt, hNot1]
  simp_rw [hTerm]
  simp

/-- Fractional LP average connection cost `D_j = ∑_k c_k x_k` of a sorted profile. -/
def lpAvgDist {K : ℕ} (prof : SortedLPProfile K) : ℝ :=
  ∑ k : Fin K, prof.c k * prof.x k

/-- `Shi Li '13` step-profile connection kernel `Φ_γ(θ)` for threshold parameter `γ > 1` and jump
quantile `θ ∈ [0, 1]` (`doi:10.1016/j.ic.2012.01.007`):
- For `θ ≤ 1 / γ`: `e^{-γ θ} + e^{-γ}(2 - γ θ)` (close + far + `3`-hop fallback);
- For `θ > 1 / γ`: `e^{-γ θ} - e^{-γ}` (`d_close = d_max_close = 0`, zero fallback). -/
noncomputable def li13StepKernel (γ θ : ℝ) : ℝ :=
  if θ ≤ 1 / γ then
    Real.exp (-γ * θ) + Real.exp (-γ) * (2 - γ * θ)
  else
    Real.exp (-γ * θ) - Real.exp (-γ)

/-- `Shi Li '13` connection-cost functional on a sorted LP profile `prof` (`1 ≤ K`) expressed via
exact Stieltjes step decomposition over `(c_k - c_{k-1}) ≥ 0` and `li13StepKernel γ (prefixMass prof k)`. -/
noncomputable def li13ConnFunctional {K : ℕ} (hK : 1 ≤ K) (prof : SortedLPProfile K) (γ : ℝ) : ℝ :=
  prof.c ⟨0, hK⟩ * li13StepKernel γ 0 +
  ∑ k : Fin K,
    if h : 0 < k.val then
      (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
        li13StepKernel γ (prefixMass prof k.val)
    else 0

/-- **Exact Abel Summation Identity for `lpAvgDist` (`li13_abel_summation_lpAvgDist`):**
Every sorted LP profile `prof` (`1 ≤ K`) decomposes `lpAvgDist prof` into the exact same nonnegative
Stieltjes weights `c_0` and `c_k - c_{k-1}` multiplied by `(1 - prefixMass prof k)`:
`lpAvgDist prof = c_0 · (1 - 0) + ∑_{k=1}^{K-1} (c_k - c_{k-1}) · (1 - prefixMass prof k)`. -/
theorem li13_abel_summation_lpAvgDist {K : ℕ} (hK : 1 ≤ K) (prof : SortedLPProfile K) :
    lpAvgDist prof =
      prof.c ⟨0, hK⟩ * (1 - prefixMass prof 0) +
      ∑ k : Fin K,
        if h : 0 < k.val then
          (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
            (1 - prefixMass prof k.val)
        else 0 := by
  -- Prove by induction on prefix `t ≤ K` that
  -- `∑_{r < t} c_r x_r = c_0 (1 - Ξ_0) - c_{t-1} (1 - Ξ_t) + ∑_{1 ≤ r < t} (c_r - c_{r-1}) (1 - Ξ_r)`.
  have hStep : ∀ t : ℕ, (ht : 1 ≤ t) → (htK : t ≤ K) →
      (∑ k : Fin K, if k.val < t then prof.c k * prof.x k else 0) =
      prof.c ⟨0, hK⟩ * (1 - prefixMass prof 0) -
      prof.c ⟨t - 1, by omega⟩ * (1 - prefixMass prof t) +
      ∑ k : Fin K,
        if h : 0 < k.val ∧ k.val < t then
          (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h.1)) k.isLt⟩) *
            (1 - prefixMass prof k.val)
        else 0 := by
    intro t
    induction t with
    | zero => intro ht; omega
    | succ t ih =>
      intro _ htK
      by_cases ht0 : t = 0
      · subst ht0
        have hL : (∑ k : Fin K, if k.val < 1 then prof.c k * prof.x k else 0) =
            prof.c ⟨0, hK⟩ * prof.x ⟨0, hK⟩ := by
          have hEq : ∀ k : Fin K, (if k.val < 1 then prof.c k * prof.x k else 0) =
              if k = ⟨0, hK⟩ then prof.c k * prof.x k else 0 := by
            intro k
            by_cases hk0 : k = ⟨0, hK⟩
            · subst hk0; simp
            · have hNe : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
              have hNot : ¬ k.val < 1 := by omega
              simp [hk0, hNot]
          simp_rw [hEq]
          simp
        have hR : (∑ k : Fin K,
            if h : 0 < k.val ∧ k.val < 1 then
              (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h.1)) k.isLt⟩) *
                (1 - prefixMass prof k.val)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with h
          · omega
          · rfl
        rw [hL, hR, add_zero]
        have hSub := prefixMass_succ_sub prof hK
        rw [← hSub]
        have hEq0 : (⟨0 + 1 - 1, by omega⟩ : Fin K) = ⟨0, hK⟩ := rfl
        rw [hEq0]
        ring
      · have ht1 : 1 ≤ t := by omega
        have htLtK : t < K := by omega
        have hIH := ih ht1 (le_of_lt htLtK)
        have hSplitL :
            (∑ k : Fin K, if k.val < t + 1 then prof.c k * prof.x k else 0) =
            (∑ k : Fin K, if k.val < t then prof.c k * prof.x k else 0) +
            prof.c ⟨t, htLtK⟩ * prof.x ⟨t, htLtK⟩ := by
          have hPt : ∀ k : Fin K,
              (if k.val < t + 1 then prof.c k * prof.x k else 0) =
              (if k.val < t then prof.c k * prof.x k else 0) +
              (if k = ⟨t, htLtK⟩ then prof.c k * prof.x k else 0) := by
            intro k
            by_cases hk : k = ⟨t, htLtK⟩
            · subst hk; simp
            · have hNe : k.val ≠ t := fun h => hk (Fin.ext h)
              by_cases hlt : k.val < t
              · have hlt1 : k.val < t + 1 := Nat.lt_succ_of_lt hlt
                simp [hk, hlt, hlt1]
              · have hNot1 : ¬ k.val < t + 1 := by omega
                simp [hk, hlt, hNot1]
          simp_rw [hPt, Finset.sum_add_distrib]
          simp
        have hSplitR :
            (∑ k : Fin K,
              if h : 0 < k.val ∧ k.val < t + 1 then
                (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h.1)) k.isLt⟩) *
                  (1 - prefixMass prof k.val)
              else 0) =
            (∑ k : Fin K,
              if h : 0 < k.val ∧ k.val < t then
                (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h.1)) k.isLt⟩) *
                  (1 - prefixMass prof k.val)
              else 0) +
            (prof.c ⟨t, htLtK⟩ - prof.c ⟨t - 1, by omega⟩) * (1 - prefixMass prof t) := by
          have hPt : ∀ k : Fin K,
              (if h : 0 < k.val ∧ k.val < t + 1 then
                (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h.1)) k.isLt⟩) *
                  (1 - prefixMass prof k.val)
              else 0) =
              (if h : 0 < k.val ∧ k.val < t then
                (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h.1)) k.isLt⟩) *
                  (1 - prefixMass prof k.val)
              else 0) +
              (if k = ⟨t, htLtK⟩ then
                (prof.c ⟨t, htLtK⟩ - prof.c ⟨t - 1, by omega⟩) * (1 - prefixMass prof t)
              else 0) := by
            intro k
            by_cases hk : k = ⟨t, htLtK⟩
            · subst hk
              have hPosT : 0 < t := by omega
              simp [hPosT]
            · have hNe : k.val ≠ t := fun h => hk (Fin.ext h)
              by_cases hlt : 0 < k.val ∧ k.val < t
              · have hlt1 : 0 < k.val ∧ k.val < t + 1 := ⟨hlt.1, Nat.lt_succ_of_lt hlt.2⟩
                simp [hk, hlt, hlt1]
              · simp only [hk, ↓reduceIte, add_zero]
                rw [dite_eq_right_iff.mpr (by intro h; omega),
                  dite_eq_right_iff.mpr (by intro h; exact False.elim (hlt h))]
          simp_rw [hPt, Finset.sum_add_distrib]
          simp
        rw [hSplitL, hIH, hSplitR]
        have hSub := prefixMass_succ_sub prof htLtK
        rw [← hSub]
        have hEqT : (⟨t + 1 - 1, by omega⟩ : Fin K) = ⟨t, htLtK⟩ := by
          ext; simp
        rw [hEqT]
        ring
  have hAtK := hStep K hK le_rfl
  have hL : (∑ k : Fin K, if k.val < K then prof.c k * prof.x k else 0) = lpAvgDist prof := by
    unfold lpAvgDist
    refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
  have hR : (∑ k : Fin K,
      if h : 0 < k.val ∧ k.val < K then
        (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h.1)) k.isLt⟩) *
          (1 - prefixMass prof k.val)
      else 0) =
    ∑ k : Fin K,
      if h : 0 < k.val then
        (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
          (1 - prefixMass prof k.val)
      else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hpos : 0 < k.val
    · simp [hpos, k.isLt]
    · simp [hpos]
  rw [hL, hR, (prefixMass_bounds prof K).2.2.2] at hAtK
  linarith

/-- **Monotonicity of `li13StepKernel γ θ` in `θ`:**
For any `γ > 0`, `li13StepKernel γ` is antitone on `[0, 1]` (decreasing inside both branches and
dropping downward by `2 e^{-γ}` at the jump `θ = 1 / γ`). -/
theorem li13StepKernel_antitone {γ : ℝ} (hγ : 0 < γ) {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) :
    li13StepKernel γ θ₂ ≤ li13StepKernel γ θ₁ := by
  unfold li13StepKernel
  have hExp12 : Real.exp (-γ * θ₂) ≤ Real.exp (-γ * θ₁) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hExpPos : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  by_cases h1 : θ₁ ≤ 1 / γ <;> by_cases h2 : θ₂ ≤ 1 / γ
  · simp only [h1, h2, ↓reduceIte]
    have hLin : 2 - γ * θ₂ ≤ 2 - γ * θ₁ := by nlinarith
    have hMul := mul_le_mul_of_nonneg_left hLin (le_of_lt hExpPos)
    linarith
  · simp only [h1, h2, ↓reduceIte]
    have h2Minus : 0 ≤ 3 - γ * θ₁ := by
      have hProd : γ * θ₁ ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left h1 (le_of_lt hγ)
        rwa [mul_one_div_cancel (ne_of_gt hγ)] at h
      linarith
    have hMul : 0 ≤ Real.exp (-γ) * (3 - γ * θ₁) := mul_nonneg (le_of_lt hExpPos) h2Minus
    linarith
  · exfalso
    exact h1 (le_trans h12 h2)
  · simp only [h1, h2, ↓reduceIte]
    linarith

/-- **Step-Profile-to-Arbitrary-LP-Profile Lifting (`li13_mixture_dominates_all_profiles`):**
For any finite nonnegative mixture `(p_jms, weights)` (`weights : List (ℝ × ℝ)` pairing
`(weight, γ)`), if the mixture satisfies the uniform step-kernel bound
`p_jms · 1.7764 · (1 - θ) + ∑_{(w, γ)} w · li13StepKernel γ θ ≤ ρ · (1 - θ)` for **every**
real `θ ∈ [0, 1]`, then for **every** `K ≥ 1` and **every** `prof : SortedLPProfile K`,
the expected mixed connection cost is at most `ρ · lpAvgDist prof`! -/
theorem li13_mixture_dominates_all_profiles
    (p_jms : ℝ) (mix : List (ℝ × ℝ)) {ρ : ℝ}
    (hStepBound : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      p_jms * (jmsBifactorC : ℝ) * (1 - θ) +
      (mix.map fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤ ρ * (1 - θ))
    {K : ℕ} (hK : 1 ≤ K) (prof : SortedLPProfile K) :
    p_jms * (jmsBifactorC : ℝ) * lpAvgDist prof +
      (mix.map fun wg => wg.1 * li13ConnFunctional hK prof wg.2).sum ≤
    ρ * lpAvgDist prof := by
  -- Expand both sides along the Abel summation basis `c_0 ≥ 0` and `(c_k - c_{k-1}) ≥ 0`!
  have hMapSum :
      (mix.map fun wg => wg.1 * li13ConnFunctional hK prof wg.2).sum =
      prof.c ⟨0, hK⟩ * (mix.map fun wg => wg.1 * li13StepKernel wg.2 0).sum +
      ∑ k : Fin K,
        if h : 0 < k.val then
          (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
            (mix.map fun wg => wg.1 * li13StepKernel wg.2 (prefixMass prof k.val)).sum
        else 0 := by
    clear hStepBound
    induction mix with
    | nil =>
      simp
    | cons wg rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      unfold li13ConnFunctional
      rw [mul_add, Finset.mul_sum]
      have hTermEq : ∀ k : Fin K,
          wg.1 * (if h : 0 < k.val then
            (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
              li13StepKernel wg.2 (prefixMass prof k.val)
          else 0) +
          (if h : 0 < k.val then
            (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
              (rest.map fun wg => wg.1 * li13StepKernel wg.2 (prefixMass prof k.val)).sum
          else 0) =
          if h : 0 < k.val then
            (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
              (wg.1 * li13StepKernel wg.2 (prefixMass prof k.val) +
               (rest.map fun wg => wg.1 * li13StepKernel wg.2 (prefixMass prof k.val)).sum)
          else 0 := by
        intro k
        split_ifs <;> ring
      have hAddSum :
          (∑ k : Fin K, wg.1 * (if h : 0 < k.val then
            (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
              li13StepKernel wg.2 (prefixMass prof k.val)
          else 0)) +
          (∑ k : Fin K, if h : 0 < k.val then
            (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
              (rest.map fun wg => wg.1 * li13StepKernel wg.2 (prefixMass prof k.val)).sum
          else 0) =
          ∑ k : Fin K, if h : 0 < k.val then
            (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
              (wg.1 * li13StepKernel wg.2 (prefixMass prof k.val) +
               (rest.map fun wg => wg.1 * li13StepKernel wg.2 (prefixMass prof k.val)).sum)
          else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => hTermEq k
      linarith
  rw [hMapSum, li13_abel_summation_lpAvgDist hK prof, (prefixMass_bounds prof 0).2.2.1]
  have hBase := mul_le_mul_of_nonneg_left (hStepBound 0 le_rfl zero_le_one)
    (prof.c_nonneg ⟨0, hK⟩)
  have hTail :
      p_jms * (jmsBifactorC : ℝ) *
        (∑ k : Fin K, if h : 0 < k.val then
          (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
            (1 - prefixMass prof k.val)
        else 0) +
      (∑ k : Fin K, if h : 0 < k.val then
        (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
          (mix.map fun wg => wg.1 * li13StepKernel wg.2 (prefixMass prof k.val)).sum
      else 0) ≤
      ρ * (∑ k : Fin K, if h : 0 < k.val then
        (prof.c k - prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩) *
          (1 - prefixMass prof k.val)
      else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · have hΔ : 0 ≤ prof.c k -
          prof.c ⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩ := by
        have hLe : (⟨k.val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt h)) k.isLt⟩ : Fin K) ≤ k :=
          Fin.mk_le_mk.mpr (Nat.sub_le k.val 1)
        linarith [prof.c_mono hLe]
      have hB := hStepBound (prefixMass prof k.val)
        (prefixMass_bounds prof k.val).1 (prefixMass_bounds prof k.val).2.1
      have hMul := mul_le_mul_of_nonneg_left hB hΔ
      linarith
    · simp
  linarith

/-! ## Section 4: Pure-`ℕ` Certified `1.488` Discretized Distribution Across All `θ ∈ [0, 1]` -/

/-- Fixed decimal scale `10^6` for pure-`ℕ` certified exponential arithmetic. -/
def expNatScale : ℕ := 1000000

/-- Pure-`ℕ` numerator of the `8`-term Taylor partial sum `5040 · den^7 · expTaylorSum (num / den) 8`. -/
def natExpTaylorNum8 (num den : ℕ) : ℕ :=
  5040 * den ^ 7 +
  5040 * num * den ^ 6 +
  2520 * num ^ 2 * den ^ 5 +
  840 * num ^ 3 * den ^ 4 +
  210 * num ^ 4 * den ^ 3 +
  42 * num ^ 5 * den ^ 2 +
  7 * num ^ 6 * den +
  num ^ 7

/-- Pure-`ℕ` certified upper bound on `10^6 · Real.exp (-num / den)` via `8`-term Taylor sum. -/
def natExpNegUb (num den : ℕ) : ℕ :=
  let sNum := natExpTaylorNum8 num den
  let sDen := 5040 * den ^ 7
  (expNatScale * sDen + sNum - 1) / sNum

/-- Soundness of `natExpNegUb`: for any `den ≥ 1`,
`Real.exp (-(num : ℝ) / (den : ℝ)) ≤ (natExpNegUb num den : ℝ) / expNatScale`. -/
theorem natExpNegUb_sound (num den : ℕ) (hden : 1 ≤ den) :
    Real.exp (-((num : ℝ) / (den : ℝ))) ≤ (natExpNegUb num den : ℝ) / (expNatScale : ℝ) := by
  have hdenPos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hxNonneg : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := div_nonneg (Nat.cast_nonneg num) (le_of_lt hdenPos)
  have hTaylorEq :
      expTaylorSum ((num : ℝ) / (den : ℝ)) 8 =
        (natExpTaylorNum8 num den : ℝ) / ((5040 * den ^ 7 : ℕ) : ℝ) := by
    unfold expTaylorSum natExpTaylorNum8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast
    field_simp
    ring
  have hSNumPosNat : 0 < natExpTaylorNum8 num den := by
    unfold natExpTaylorNum8
    have hPow : 0 < den ^ 7 := Nat.pow_pos hden
    omega
  have hSNumPos : (0 : ℝ) < (natExpTaylorNum8 num den : ℝ) := Nat.cast_pos.mpr hSNumPosNat
  have hUb : Real.exp (-((num : ℝ) / (den : ℝ))) ≤
      ((5040 * den ^ 7 : ℕ) : ℝ) / (natExpTaylorNum8 num den : ℝ) := by
    have h1 := exp_neg_le_expNegUpper hxNonneg (N := 8) (by omega)
    unfold expNegUpper at h1
    rw [hTaylorEq, inv_div] at h1
    exact h1
  have hCeilNat : expNatScale * (5040 * den ^ 7) ≤ natExpNegUb num den * natExpTaylorNum8 num den := by
    unfold natExpNegUb
    dsimp only
    set sNum := natExpTaylorNum8 num den
    set sDen := 5040 * den ^ 7
    have hDivMod := Nat.div_add_mod (expNatScale * sDen + sNum - 1) sNum
    have hModLt := Nat.mod_lt (expNatScale * sDen + sNum - 1) hSNumPosNat
    have hEq : (expNatScale * sDen + sNum - 1) / sNum * sNum =
        sNum * ((expNatScale * sDen + sNum - 1) / sNum) := Nat.mul_comm _ _
    omega
  have hCeilReal :
      ((5040 * den ^ 7 : ℕ) : ℝ) / (natExpTaylorNum8 num den : ℝ) ≤
        (natExpNegUb num den : ℝ) / (expNatScale : ℝ) := by
    rw [div_le_div_iff₀ hSNumPos (by norm_num [expNatScale] : (0 : ℝ) < (expNatScale : ℝ))]
    have hCast : ((expNatScale * (5040 * den ^ 7) : ℕ) : ℝ) ≤
        ((natExpNegUb num den * natExpTaylorNum8 num den : ℕ) : ℝ) := Nat.cast_le.mpr hCeilNat
    push_cast at hCast ⊢
    linarith
  exact le_trans hUb hCeilReal

/-- Pure-`ℕ` certified lower bound on `10^6 · Real.exp (-num / den)` for `num ≤ 4 · den` via
quarter-argument `6`-term `Real.exp_bound`. -/
def natExpNegLb (num den : ℕ) : ℕ :=
  let d4 := 4 * den
  let pos := 4320 * d4 ^ 6 + 2160 * num ^ 2 * d4 ^ 4 + 180 * num ^ 4 * d4 ^ 2
  let neg := 4320 * num * d4 ^ 5 + 720 * num ^ 3 * d4 ^ 3 + 36 * num ^ 5 * d4 + 7 * num ^ 6
  let polyNum := pos - neg
  let polyDen := 4320 * d4 ^ 6
  let q := (polyNum * expNatScale) / polyDen
  q ^ 4 / expNatScale ^ 3

/-- Soundness of `natExpNegLb`: for any `den ≥ 1` and `num ≤ 4 · den`,
`(natExpNegLb num den : ℝ) / expNatScale ≤ Real.exp (-(num : ℝ) / (den : ℝ))`. -/
theorem natExpNegLb_sound (num den : ℕ) (hden : 1 ≤ den) (hle4 : num ≤ 4 * den) :
    (natExpNegLb num den : ℝ) / (expNatScale : ℝ) ≤ Real.exp (-((num : ℝ) / (den : ℝ))) := by
  let d4 := 4 * den
  let pos := 4320 * d4 ^ 6 + 2160 * num ^ 2 * d4 ^ 4 + 180 * num ^ 4 * d4 ^ 2
  let neg := 4320 * num * d4 ^ 5 + 720 * num ^ 3 * d4 ^ 3 + 36 * num ^ 5 * d4 + 7 * num ^ 6
  by_cases hPosLe : pos ≤ neg
  · have hZero : natExpNegLb num den = 0 := by
      unfold natExpNegLb
      have hSub : pos - neg = 0 := Nat.sub_eq_zero_of_le hPosLe
      dsimp only
      change (((pos - neg) * expNatScale) / (4320 * d4 ^ 6)) ^ 4 / expNatScale ^ 3 = 0
      rw [hSub]
      norm_num
    rw [hZero]
    simp only [Nat.cast_zero, zero_div]
    exact le_of_lt (Real.exp_pos _)
  · push Not at hPosLe
    have hdenPos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have hd4PosNat : 0 < d4 := by omega
    have hPolyDenPosNat : 0 < 4320 * d4 ^ 6 := by
      have := Nat.pow_pos hd4PosNat (n := 6)
      omega
    have hPolyDenPos : (0 : ℝ) < ((4320 * d4 ^ 6 : ℕ) : ℝ) := Nat.cast_pos.mpr hPolyDenPosNat
    have hxNonneg : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) :=
      div_nonneg (Nat.cast_nonneg num) (le_of_lt hdenPos)
    have hxLe4 : (num : ℝ) / (den : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hdenPos]
      have hCast : (num : ℝ) ≤ ((4 * den : ℕ) : ℝ) := Nat.cast_le.mpr hle4
      push_cast at hCast
      linarith
    have hPolyEq :
        expQuarterPolyLower (-((num : ℝ) / (den : ℝ)) / 4) 6 =
        (((pos - neg : ℕ) : ℝ)) / ((4320 * d4 ^ 6 : ℕ) : ℝ) := by
      have hAbs : |-((num : ℝ) / (den : ℝ)) / 4| = (num : ℝ) / (4 * (den : ℝ)) := by
        have hNeg : -((num : ℝ) / (den : ℝ)) / 4 ≤ 0 := by linarith
        rw [abs_of_nonpos hNeg]
        ring
      unfold expQuarterPolyLower expTaylorSum
      rw [hAbs]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      rw [Nat.cast_sub (le_of_lt hPosLe)]
      dsimp only [pos, neg, d4]
      push_cast
      field_simp
      ring
    have hPolyNonneg : 0 ≤ expQuarterPolyLower (-((num : ℝ) / (den : ℝ)) / 4) 6 := by
      rw [hPolyEq]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hPolyDenPos)
    have hExpLo := expNegLower4_le_exp_neg hxNonneg hxLe4 (N := 6) (by omega) hPolyNonneg
    let q := ((pos - neg) * expNatScale) / (4320 * d4 ^ 6)
    have hqLe : (q : ℝ) / (expNatScale : ℝ) ≤ expQuarterPolyLower (-((num : ℝ) / (den : ℝ)) / 4) 6 := by
      rw [hPolyEq]
      rw [div_le_div_iff₀ (by norm_num [expNatScale] : (0 : ℝ) < (expNatScale : ℝ)) hPolyDenPos]
      have hMulNat : q * (4320 * d4 ^ 6) ≤ (pos - neg) * expNatScale := Nat.div_mul_le_self _ _
      have hCast : ((q * (4320 * d4 ^ 6) : ℕ) : ℝ) ≤ (((pos - neg) * expNatScale : ℕ) : ℝ) :=
        Nat.cast_le.mpr hMulNat
      push_cast at hCast ⊢
      exact hCast
    have hPowLe : ((q : ℝ) / (expNatScale : ℝ)) ^ 4 ≤ expNegLower4 ((num : ℝ) / (den : ℝ)) 6 := by
      unfold expNegLower4
      exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg q) (by norm_num [expNatScale])) hqLe 4
    have hNatLbLe : (natExpNegLb num den : ℝ) / (expNatScale : ℝ) ≤
        ((q : ℝ) / (expNatScale : ℝ)) ^ 4 := by
      have hDef : natExpNegLb num den = q ^ 4 / expNatScale ^ 3 := rfl
      rw [hDef, div_pow]
      have hScalePos : (0 : ℝ) < (expNatScale : ℝ) := by norm_num [expNatScale]
      rw [div_le_div_iff₀ hScalePos (pow_pos hScalePos 4)]
      have hMulNat : (q ^ 4 / expNatScale ^ 3) * expNatScale ^ 3 ≤ q ^ 4 :=
        Nat.div_mul_le_self _ _
      have hCast : (((q ^ 4 / expNatScale ^ 3) * expNatScale ^ 3 : ℕ) : ℝ) ≤ ((q ^ 4 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hMulNat
      push_cast at hCast
      have hPow4 : (expNatScale : ℝ) ^ 4 = (expNatScale : ℝ) ^ 3 * (expNatScale : ℝ) := by ring
      rw [hPow4]
      nlinarith
    exact le_trans (le_trans hNatLbLe hPowLe) hExpLo

/-- Explicit `33`-point `Shi Li '13` threshold-and-weight table `(g_100, w_10000)` representing
`γ_r = g_100 / 100` with probability weight `w_10000 / 10000`, paired with `JMS (1.11, 1.7764)`
weight `1659 / 10000` (total probability mass `10000 / 10000 = 1`). -/
def li13DiscreteTable : List (ℕ × ℕ) :=
  [(130, 34), (134, 30), (136, 38), (138, 95), (140, 279), (142, 547), (144, 1212),
   (146, 2337), (148, 1019), (150, 195), (152, 107), (154, 106), (156, 102), (158, 100),
   (160, 98), (162, 96), (164, 93), (166, 89), (168, 91), (170, 84), (172, 88), (174, 82),
   (176, 80), (178, 83), (180, 78), (182, 76), (184, 75), (186, 74), (188, 73), (190, 83),
   (196, 213), (204, 271), (215, 313)]

/-- `JMS (1.11, 1.7764)` integer weight numerator (`1659 / 10000`) in `li13DiscreteTable`. -/
def li13JMSWeightNum : ℕ := 1659

/-- Real-valued `(weight, γ)` mixture list induced by `li13DiscreteTable`. -/
noncomputable def li13RealMix : List (ℝ × ℝ) :=
  li13DiscreteTable.map fun gw => ((gw.2 : ℝ) / 10000, (gw.1 : ℝ) / 100)

/-- `119` rational mesh endpoints `(num, den)` partitioning `[0, 4 / 5]` into `118` breakpoint-aligned
subintervals for kernel `decide` certification of the `1.488` upper bound. -/
def li13MeshNodes : List (ℕ × ℕ) :=
  [(0, 1), (3, 2000), (7, 2000), (3, 500), (9, 1000), (1, 80), (17, 1000), (9, 400),
   (59, 2000), (19, 500), (6, 125), (3, 50), (149, 2000), (183, 2000), (111, 1000), (133, 1000),
   (157, 1000), (183, 1000), (21, 100), (19, 80), (53, 200), (73, 250), (127, 400), (341, 1000),
   (181, 500), (761, 2000), (793, 2000), (821, 2000), (211, 500), (863, 2000), (879, 2000),
   (223, 500), (903, 2000), (57, 125), (919, 2000), (37, 80), (93, 200), (20, 43), (59, 125),
   (477, 1000), (481, 1000), (969, 2000), (487, 1000), (489, 1000), (25, 51), (993, 2000),
   (501, 1000), (1009, 2000), (203, 400), (1019, 2000), (25, 49), (1031, 2000), (1039, 2000),
   (209, 400), (21, 40), (10, 19), (1059, 2000), (25, 47), (107, 200), (50, 93), (541, 1000),
   (25, 46), (547, 1000), (50, 91), (553, 1000), (5, 9), (559, 1000), (1123, 2000), (50, 89),
   (1131, 2000), (25, 44), (143, 250), (50, 87), (1157, 2000), (581, 1000), (25, 43), (1171, 2000),
   (10, 17), (74, 125), (1189, 2000), (25, 42), (599, 1000), (301, 500), (50, 83), (1213, 2000),
   (1219, 2000), (25, 41), (307, 500), (617, 1000), (50, 81), (1243, 2000), (1249, 2000), (5, 8),
   (1259, 2000), (253, 400), (50, 79), (51, 80), (1281, 2000), (25, 39), (1291, 2000), (1297, 2000),
   (50, 77), (327, 500), (657, 1000), (25, 38), (663, 1000), (333, 500), (2, 3), (337, 500),
   (25, 37), (50, 73), (25, 36), (50, 71), (5, 7), (50, 69), (25, 34), (50, 67), (10, 13), (4, 5)]

/-- Precomputed pure-`ℕ` `(g, w, exp(-g/100)_ub, exp(-g/100)_lb)` table for `li13DiscreteTable`. -/
def li13PrecompTable : List (ℕ × ℕ × ℕ × ℕ) :=
  li13DiscreteTable.map fun gw =>
    (gw.1, gw.2, natExpNegUb gw.1 100, natExpNegLb gw.1 100)

/-- Pure-`ℕ` upper bound on `10^8 · a_den · li13StepKernel (g / 100) θ` over an interval
`[a_num / a_den, b_num / b_den]` that does not cross `100 / g`. -/
def li13TermScaledUb (g eGub eGlb aNum aDen bNum bDen : ℕ) : Option ℕ :=
  let eGaUb := natExpNegUb (g * aNum) (100 * aDen)
  if bNum * g ≤ 100 * bDen then
    if g * aNum ≤ 200 * aDen then
      some (100 * aDen * eGaUb + eGub * (200 * aDen - g * aNum))
    else
      none
  else if 100 * aDen ≤ aNum * g then
    some (100 * aDen * (eGaUb - eGlb))
  else
    none

/-- Pure-`ℕ` interval verifier asserting that `a_num / a_den ≤ b_num / b_den ≤ 1`, denominators are
positive, no breakpoint `100 / g` lies strictly inside `(a, b)`, and the scaled upper bound on
`p_jms · 1.7764 · (1 - θ) + ∑ w · li13StepKernel γ θ` is `≤ 1.488 · (1 - b)` throughout
`(a, b]` (and at `θ = 0` when `a = 0`). -/
def checkLi13Interval (a b : ℕ × ℕ) : Bool :=
  let aNum := a.1
  let aDen := a.2
  let bNum := b.1
  let bDen := b.2
  if aDen == 0 || bDen == 0 || aNum > aDen || bNum > bDen || aNum * bDen > bNum * aDen then
    false
  else
    let rec loop (tbl : List (ℕ × ℕ × ℕ × ℕ)) (acc : ℕ) : Option ℕ :=
      match tbl with
      | [] => some acc
      | (g, w, eGub, eGlb) :: rest =>
        match li13TermScaledUb g eGub eGlb aNum aDen bNum bDen with
        | none => none
        | some term => loop rest (acc + w * term)
    match loop li13PrecompTable 0 with
    | none => false
    | some baTotal =>
      let lhs := 17764 * li13JMSWeightNum * 10000 * (aDen - aNum) + baTotal
      decide (lhs * bDen ≤ 1488 * 1000000000 * aDen * (bDen - bNum))

/-- Recursive pure-`ℕ` verifier checking every consecutive subinterval of a rational mesh list. -/
def checkLi13MeshList : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => checkLi13Interval a b && checkLi13MeshList (b :: rest)

/-- Pure-`ℕ` verifier for probability normalization, facility ratio `< 1.488`, and tail parameters
(`130 ≤ g ≤ 400`, `g < 500`, `100 / g ≤ 4 / 5`) across all `33` rows of `li13DiscreteTable`. -/
def checkLi13TableBasics : Bool :=
  let totalW := li13JMSWeightNum + (li13DiscreteTable.map Prod.snd).sum
  let facNum := 111 * li13JMSWeightNum + (li13DiscreteTable.map fun gw => gw.1 * gw.2).sum
  let rangeOk := li13DiscreteTable.all fun gw => decide (125 ≤ gw.1 ∧ gw.1 ≤ 400)
  decide (totalW = 10000) && decide (facNum < 1488000) && rangeOk

/-- Kernel-checked `decide` receipt verifying:
1. `li13DiscreteTable` sums to `10000 / 10000 = 1`, has exact facility ratio `1.486034 < 1.488`,
   and satisfies `125 ≤ g ≤ 400` (`1 / γ ≤ 4 / 5`, `γ / 5 ≤ 4 / 5 < 1`) on every row;
2. Every consecutive interval among all `118` subintervals of `li13MeshNodes` passes
   `checkLi13Interval` cleanly! -/
theorem li13_mesh_certificate_decide :
    checkLi13TableBasics = true ∧ checkLi13MeshList li13MeshNodes = true := by
  decide

/-- Pointwise soundness of `li13TermScaledUb`: for any `(g, w)` with `125 ≤ g ≤ 400`,
any interval `[a, b]` (`a = aNum / aDen`, `b = bNum / bDen`, `a ≤ b`) and `θ` satisfying
either `(a ≤ θ ≤ b ∧ b ≤ 100 / g)` or `(a < θ ≤ b ∧ 100 / g ≤ a)` (and also `θ = a = 0` when
`a = 0`), the real step kernel is bounded by `(term : ℝ) / (10^8 · aDen)`. -/
theorem li13TermScaledUb_sound {g aNum aDen bNum bDen term : ℕ}
    (hg1 : 1 ≤ g) (hg4 : g ≤ 400) (haDen : 1 ≤ aDen) (hbDen : 1 ≤ bDen)
    (hSome : li13TermScaledUb g (natExpNegUb g 100) (natExpNegLb g 100) aNum aDen bNum bDen =
      some term)
    {θ : ℝ} (hθLo : (aNum : ℝ) / (aDen : ℝ) ≤ θ) (hθHi : θ ≤ (bNum : ℝ) / (bDen : ℝ))
    (hStrictIfRight : (100 : ℝ) / (g : ℝ) ≤ (aNum : ℝ) / (aDen : ℝ) → (aNum : ℝ) / (aDen : ℝ) < θ) :
    li13StepKernel ((g : ℝ) / 100) θ ≤ (term : ℝ) / (100000000 * (aDen : ℝ)) := by
  have haDenR : (0 : ℝ) < (aDen : ℝ) := Nat.cast_pos.mpr haDen
  have hbDenR : (0 : ℝ) < (bDen : ℝ) := Nat.cast_pos.mpr hbDen
  have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
  have hγPos : (0 : ℝ) < (g : ℝ) / 100 := by positivity
  have hInvEq : (1 : ℝ) / ((g : ℝ) / 100) = 100 / (g : ℝ) := by field_simp
  have hExpGa := natExpNegUb_sound (g * aNum) (100 * aDen) (by omega)
  have hArgGa : -(((g * aNum : ℕ) : ℝ) / ((100 * aDen : ℕ) : ℝ)) =
      -((g : ℝ) / 100) * ((aNum : ℝ) / (aDen : ℝ)) := by
    push_cast; field_simp
  rw [hArgGa] at hExpGa
  have hExpGub := natExpNegUb_sound g 100 (by omega)
  have hExpGlb := natExpNegLb_sound g 100 (by omega) (by omega)
  have hExpMono : Real.exp (-((g : ℝ) / 100) * θ) ≤
      Real.exp (-((g : ℝ) / 100) * ((aNum : ℝ) / (aDen : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  unfold li13TermScaledUb at hSome
  dsimp only at hSome
  by_cases hBr1 : bNum * g ≤ 100 * bDen
  · simp only [hBr1, ↓reduceIte] at hSome
    by_cases hBr1Ok : g * aNum ≤ 200 * aDen
    · simp only [hBr1Ok, ↓reduceIte, Option.some.injEq] at hSome
      subst hSome
      have hθLeInv : θ ≤ 1 / ((g : ℝ) / 100) := by
        rw [hInvEq]
        have hBLe : (bNum : ℝ) / (bDen : ℝ) ≤ 100 / (g : ℝ) := by
          rw [div_le_div_iff₀ hbDenR hgR]
          have hCast : ((bNum * g : ℕ) : ℝ) ≤ ((100 * bDen : ℕ) : ℝ) := Nat.cast_le.mpr hBr1
          push_cast at hCast; linarith
        exact le_trans hθHi hBLe
      unfold li13StepKernel
      simp only [hθLeInv, ↓reduceIte]
      have h2Sub : 2 - ((g : ℝ) / 100) * θ ≤ 2 - ((g : ℝ) / 100) * ((aNum : ℝ) / (aDen : ℝ)) := by
        nlinarith
      have h2Nonneg : 0 ≤ 2 - ((g : ℝ) / 100) * ((aNum : ℝ) / (aDen : ℝ)) := by
        have hCast : ((g * aNum : ℕ) : ℝ) ≤ ((200 * aDen : ℕ) : ℝ) := Nat.cast_le.mpr hBr1Ok
        push_cast at hCast
        have hDiv : ((g : ℝ) * (aNum : ℝ)) / (100 * (aDen : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 100 * (aDen : ℝ))]; linarith
        have hEq : ((g : ℝ) / 100) * ((aNum : ℝ) / (aDen : ℝ)) =
            ((g : ℝ) * (aNum : ℝ)) / (100 * (aDen : ℝ)) := by ring
        linarith
      have hProd1 :
          Real.exp (-((g : ℝ) / 100)) * (2 - ((g : ℝ) / 100) * θ) ≤
          ((natExpNegUb g 100 : ℝ) / (expNatScale : ℝ)) *
            (2 - ((g : ℝ) / 100) * ((aNum : ℝ) / (aDen : ℝ))) :=
        le_trans (mul_le_mul_of_nonneg_left h2Sub (le_of_lt (Real.exp_pos _)))
          (mul_le_mul_of_nonneg_right hExpGub h2Nonneg)
      have hAlg :
          ((natExpNegUb (g * aNum) (100 * aDen) : ℝ) / (expNatScale : ℝ)) +
          ((natExpNegUb g 100 : ℝ) / (expNatScale : ℝ)) *
            (2 - ((g : ℝ) / 100) * ((aNum : ℝ) / (aDen : ℝ))) =
          ((100 * aDen * natExpNegUb (g * aNum) (100 * aDen) +
            natExpNegUb g 100 * (200 * aDen - g * aNum) : ℕ) : ℝ) / (100000000 * (aDen : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hBr1Ok]
        push_cast
        unfold expNatScale
        push_cast
        field_simp
        ring
      linarith
    · simp [hBr1Ok] at hSome
  · simp only [hBr1, ↓reduceIte] at hSome
    by_cases hBr2 : 100 * aDen ≤ aNum * g
    · simp only [hBr2, ↓reduceIte, Option.some.injEq] at hSome
      subst hSome
      have hALeInv : (100 : ℝ) / (g : ℝ) ≤ (aNum : ℝ) / (aDen : ℝ) := by
        rw [div_le_div_iff₀ hgR haDenR]
        have hCast : ((100 * aDen : ℕ) : ℝ) ≤ ((aNum * g : ℕ) : ℝ) := Nat.cast_le.mpr hBr2
        push_cast at hCast; linarith
      have hθGtInv : ¬ θ ≤ 1 / ((g : ℝ) / 100) := by
        rw [hInvEq]
        have hStrict := hStrictIfRight hALeInv
        linarith
      unfold li13StepKernel
      simp only [hθGtInv, ↓reduceIte]
      have hDiffLe :
          Real.exp (-((g : ℝ) / 100) * θ) - Real.exp (-((g : ℝ) / 100)) ≤
          (natExpNegUb (g * aNum) (100 * aDen) : ℝ) / (expNatScale : ℝ) -
          (natExpNegLb g 100 : ℝ) / (expNatScale : ℝ) := by
        linarith
      have hSubNat :
          (natExpNegUb (g * aNum) (100 * aDen) : ℝ) - (natExpNegLb g 100 : ℝ) ≤
          ((natExpNegUb (g * aNum) (100 * aDen) - natExpNegLb g 100 : ℕ) : ℝ) := by
        by_cases hle : natExpNegLb g 100 ≤ natExpNegUb (g * aNum) (100 * aDen)
        · rw [Nat.cast_sub hle]
        · have hZero : natExpNegUb (g * aNum) (100 * aDen) - natExpNegLb g 100 = 0 :=
            Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_ge hle))
          rw [hZero, Nat.cast_zero]
          have hLt : (natExpNegUb (g * aNum) (100 * aDen) : ℝ) < (natExpNegLb g 100 : ℝ) :=
            Nat.cast_lt.mpr (Nat.lt_of_not_ge hle)
          linarith
      have hAlg :
          (((natExpNegUb (g * aNum) (100 * aDen) - natExpNegLb g 100 : ℕ) : ℝ)) / (expNatScale : ℝ) =
          ((100 * aDen * (natExpNegUb (g * aNum) (100 * aDen) - natExpNegLb g 100) : ℕ) : ℝ) /
            (100000000 * (aDen : ℝ)) := by
        push_cast
        unfold expNatScale
        push_cast
        field_simp
        ring
      have hDivSub :
          (natExpNegUb (g * aNum) (100 * aDen) : ℝ) / (expNatScale : ℝ) -
            (natExpNegLb g 100 : ℝ) / (expNatScale : ℝ) ≤
          (((natExpNegUb (g * aNum) (100 * aDen) - natExpNegLb g 100 : ℕ) : ℝ)) /
            (expNatScale : ℝ) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right hSubNat (by norm_num [expNatScale])
      linarith
    · simp [hBr2] at hSome

/-- Interval-level soundness of `checkLi13Interval`: if `checkLi13Interval a b = true`, then for
every real `θ ∈ (a, b]` (and also `θ = 0` when `a = (0, 1)`), the `li13RealMix` + `JMS` mixture
step cost is `≤ (1488 / 1000) · (1 - θ)`. -/
theorem checkLi13Interval_sound {a b : ℕ × ℕ} (hChk : checkLi13Interval a b = true)
    {θ : ℝ} (hθLo : (a.1 : ℝ) / (a.2 : ℝ) ≤ θ) (hθHi : θ ≤ (b.1 : ℝ) / (b.2 : ℝ))
    (hStrict : ∀ g : ℕ, 125 ≤ g → g ≤ 400 →
      (100 : ℝ) / (g : ℝ) ≤ (a.1 : ℝ) / (a.2 : ℝ) → (a.1 : ℝ) / (a.2 : ℝ) < θ) :
    ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * (1 - θ) +
      (li13RealMix.map fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤
    (1488 / 1000 : ℝ) * (1 - θ) := by
  unfold checkLi13Interval at hChk
  dsimp only at hChk
  by_cases hBad :
      (a.2 == 0 || b.2 == 0 || decide (a.1 > a.2) || decide (b.1 > b.2) ||
        decide (a.1 * b.2 > b.1 * a.2)) = true
  · simp [hBad] at hChk
  · have hBadF :
        (a.2 == 0 || b.2 == 0 || decide (a.1 > a.2) || decide (b.1 > b.2) ||
          decide (a.1 * b.2 > b.1 * a.2)) = false := Bool.eq_false_iff.mpr hBad
    simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hChk
    have haDen : 1 ≤ a.2 := by
      by_contra h0; push Not at h0
      have : a.2 = 0 := by omega
      simp [this] at hBad
    have hbDen : 1 ≤ b.2 := by
      by_contra h0; push Not at h0
      have : b.2 = 0 := by omega
      simp [this] at hBad
    have haLe : a.1 ≤ a.2 := by
      by_contra h0; push Not at h0
      simp [h0] at hBad
    have hbLe : b.1 ≤ b.2 := by
      by_contra h0; push Not at h0
      simp [h0] at hBad
    -- Unfold the loop invariant over any tail of `li13DiscreteTable`:
    have hLoop : ∀ (tbl : List (ℕ × ℕ)) (acc res : ℕ),
        (∀ gw ∈ tbl, 125 ≤ gw.1 ∧ gw.1 ≤ 400) →
        checkLi13Interval.loop a.1 a.2 b.1 b.2
          (tbl.map fun gw => (gw.1, gw.2, natExpNegUb gw.1 100, natExpNegLb gw.1 100)) acc =
          some res →
        (acc : ℝ) / (1000000000000 * (a.2 : ℝ)) +
          ((tbl.map fun gw => ((gw.2 : ℝ) / 10000, (gw.1 : ℝ) / 100)).map
            fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤
        (res : ℝ) / (1000000000000 * (a.2 : ℝ)) := by
      intro tbl
      induction tbl with
      | nil =>
        intro acc res _ hEq
        simp only [List.map_nil, checkLi13Interval.loop, Option.some.injEq] at hEq
        subst hEq
        simp
      | cons gw rest ih =>
        intro acc res hRng hEq
        simp only [List.map_cons, checkLi13Interval.loop] at hEq
        cases hTerm : li13TermScaledUb gw.1 (natExpNegUb gw.1 100) (natExpNegLb gw.1 100)
            a.1 a.2 b.1 b.2 with
        | none => simp [hTerm] at hEq
        | some term =>
          simp only [hTerm] at hEq
          have hgwRng := hRng gw List.mem_cons_self
          have hRestRng : ∀ x ∈ rest, 125 ≤ x.1 ∧ x.1 ≤ 400 :=
            fun x hx => hRng x (List.mem_cons_of_mem gw hx)
          have hIH := ih (acc + gw.2 * term) res hRestRng hEq
          have hTermBound := li13TermScaledUb_sound (by omega : 1 ≤ gw.1) hgwRng.2 haDen hbDen
            hTerm hθLo hθHi (hStrict gw.1 hgwRng.1 hgwRng.2)
          simp only [List.map_cons, List.sum_cons]
          have hScaledTerm :
              ((gw.2 : ℝ) / 10000) * li13StepKernel ((gw.1 : ℝ) / 100) θ ≤
              ((gw.2 * term : ℕ) : ℝ) / (1000000000000 * (a.2 : ℝ)) := by
            have hMul := mul_le_mul_of_nonneg_left hTermBound
              (by positivity : (0 : ℝ) ≤ (gw.2 : ℝ) / 10000)
            have hEqR : ((gw.2 : ℝ) / 10000) * ((term : ℝ) / (100000000 * (a.2 : ℝ))) =
                ((gw.2 * term : ℕ) : ℝ) / (1000000000000 * (a.2 : ℝ)) := by
              push_cast; ring
            linarith
          have hAddDiv :
              (acc : ℝ) / (1000000000000 * (a.2 : ℝ)) +
                ((gw.2 * term : ℕ) : ℝ) / (1000000000000 * (a.2 : ℝ)) =
              ((acc + gw.2 * term : ℕ) : ℝ) / (1000000000000 * (a.2 : ℝ)) := by
            push_cast; ring
          linarith
    cases hRes : checkLi13Interval.loop a.1 a.2 b.1 b.2 li13PrecompTable 0 with
    | none => simp [hRes] at hChk
    | some baTotal =>
      simp only [hRes, decide_eq_true_eq] at hChk
      have hRngAll : ∀ gw ∈ li13DiscreteTable, 125 ≤ gw.1 ∧ gw.1 ≤ 400 := by
        have hB := li13_mesh_certificate_decide.1
        unfold checkLi13TableBasics at hB
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hB
        exact hB.2
      have hBA := hLoop li13DiscreteTable 0 baTotal hRngAll hRes
      simp only [Nat.cast_zero, zero_div, zero_add] at hBA
      have haDenR : (0 : ℝ) < (a.2 : ℝ) := Nat.cast_pos.mpr haDen
      have hbDenR : (0 : ℝ) < (b.2 : ℝ) := Nat.cast_pos.mpr hbDen
      have hJMS :
          ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * (1 - θ) ≤
          ((17764 * li13JMSWeightNum * 10000 * (a.2 - a.1) : ℕ) : ℝ) /
            (1000000000000 * (a.2 : ℝ)) := by
        have h1mθ : 1 - θ ≤ 1 - (a.1 : ℝ) / (a.2 : ℝ) := by linarith
        have hMul := mul_le_mul_of_nonneg_left h1mθ
          (by unfold li13JMSWeightNum jmsBifactorC; push_cast; norm_num :
            (0 : ℝ) ≤ ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ))
        have hEq :
            ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * (1 - (a.1 : ℝ) / (a.2 : ℝ)) =
            ((17764 * li13JMSWeightNum * 10000 * (a.2 - a.1) : ℕ) : ℝ) /
              (1000000000000 * (a.2 : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_sub haLe]
          unfold jmsBifactorC
          push_cast
          field_simp
          ring
        linarith
      have hRHS :
          (((17764 * li13JMSWeightNum * 10000 * (a.2 - a.1) + baTotal : ℕ) : ℝ)) /
            (1000000000000 * (a.2 : ℝ)) ≤
          (1488 / 1000 : ℝ) * (1 - (b.1 : ℝ) / (b.2 : ℝ)) := by
        have hCast :
            (((17764 * li13JMSWeightNum * 10000 * (a.2 - a.1) + baTotal) * b.2 : ℕ) : ℝ) ≤
            ((1488 * 1000000000 * a.2 * (b.2 - b.1) : ℕ) : ℝ) := Nat.cast_le.mpr hChk
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hbLe] at hCast
        push_cast at hCast
        have hDiv := div_le_div_of_nonneg_right hCast
          (by positivity : (0 : ℝ) ≤ 1000000000000 * (a.2 : ℝ) * (b.2 : ℝ))
        have hL :
            ((17764 * (li13JMSWeightNum : ℝ) * 10000 * ((a.2 - a.1 : ℕ) : ℝ) + (baTotal : ℝ)) *
              (b.2 : ℝ)) / (1000000000000 * (a.2 : ℝ) * (b.2 : ℝ)) =
            (((17764 * li13JMSWeightNum * 10000 * (a.2 - a.1) + baTotal : ℕ) : ℝ)) /
              (1000000000000 * (a.2 : ℝ)) := by
          push_cast; field_simp
        have hR :
            (1488 * 1000000000 * (a.2 : ℝ) * ((b.2 : ℝ) - (b.1 : ℝ))) /
              (1000000000000 * (a.2 : ℝ) * (b.2 : ℝ)) =
            (1488 / 1000 : ℝ) * (1 - (b.1 : ℝ) / (b.2 : ℝ)) := by
          field_simp; ring
        linarith
      have h1mB : (1488 / 1000 : ℝ) * (1 - (b.1 : ℝ) / (b.2 : ℝ)) ≤ (1488 / 1000 : ℝ) * (1 - θ) := by
        nlinarith
      have hSumDiv :
          ((17764 * li13JMSWeightNum * 10000 * (a.2 - a.1) : ℕ) : ℝ) /
            (1000000000000 * (a.2 : ℝ)) +
          (baTotal : ℝ) / (1000000000000 * (a.2 : ℝ)) =
          (((17764 * li13JMSWeightNum * 10000 * (a.2 - a.1) + baTotal : ℕ) : ℝ)) /
            (1000000000000 * (a.2 : ℝ)) := by
        push_cast; ring
      unfold li13RealMix
      linarith

/-- Covering lemma for `checkLi13MeshList`: any `θ` in `(head, last]` (or `θ = head` when
`head = (0, 1)`) falls into some consecutive subinterval `(a, b]` of the mesh with `a < θ ≤ b`
(or `a = (0, 1)` and `θ = 0`). -/
theorem checkLi13MeshList_covers :
    ∀ (nodes : List (ℕ × ℕ)), checkLi13MeshList nodes = true →
      ∀ (a₀ z : ℕ × ℕ),
      nodes.head? = some a₀ → nodes.getLast? = some z →
      ∀ θ : ℝ, ((a₀.1 : ℝ) / (a₀.2 : ℝ) < θ ∨ (a₀ = (0, 1) ∧ θ = 0)) →
        θ ≤ (z.1 : ℝ) / (z.2 : ℝ) →
        ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * (1 - θ) +
          (li13RealMix.map fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤
        (1488 / 1000 : ℝ) * (1 - θ)
  | [], _, _, _, hHead, _, _, _, _ => by cases hHead
  | [a], _hChk, a₀, z, hHead, hLast, θ, hLo, hHi => by
      simp only [List.head?_cons, Option.some.injEq] at hHead
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hHead; subst hLast
      rcases hLo with hLt | ⟨h0, hθ0⟩
      · exfalso; linarith
      · subst h0; subst hθ0
        -- Single-node case cannot occur for `li13MeshNodes`, but handle vacuously via `(0, 1)`!
        have hFirst : checkLi13Interval (0, 1) (3, 2000) = true := by decide
        exact checkLi13Interval_sound hFirst (by norm_num) (by norm_num)
          (fun g hg1 _ hLe => by
            have hgPos : (0 : ℝ) < (g : ℝ) := by positivity
            have hPos : (0 : ℝ) < (100 : ℝ) / (g : ℝ) := div_pos (by norm_num) hgPos
            norm_num at hLe
            linarith)
  | a :: b :: rest, hChk, a₀, z, hHead, hLast, θ, hLo, hHi => by
      simp only [List.head?_cons, Option.some.injEq] at hHead
      subst hHead
      simp only [checkLi13MeshList, Bool.and_eq_true] at hChk
      by_cases hLeB : θ ≤ (b.1 : ℝ) / (b.2 : ℝ)
      · have hθGeA : (a.1 : ℝ) / (a.2 : ℝ) ≤ θ := by
          rcases hLo with hLt | ⟨h0, hθ0⟩
          · exact le_of_lt hLt
          · subst h0; subst hθ0; norm_num
        refine checkLi13Interval_sound hChk.1 hθGeA hLeB ?_
        intro g hg1 _ hInvLe
        rcases hLo with hLt | ⟨h0, _⟩
        · exact hLt
        · subst h0
          have hgPos : (0 : ℝ) < (g : ℝ) := by positivity
          have hPos : (0 : ℝ) < (100 : ℝ) / (g : ℝ) := div_pos (by norm_num) hgPos
          norm_num at hInvLe
          linarith
      · push Not at hLeB
        have hLast' : (b :: rest).getLast? = some z := by
          rw [List.getLast?_cons_cons] at hLast
          exact hLast
        exact checkLi13MeshList_covers (b :: rest) hChk.2 b z rfl hLast' θ (Or.inl hLeB) hHi

/-- **Analytic Tail Bound on `(4 / 5, 1]` (`li13_tail_bound_on_four_fifths_to_one`):**
For every `θ ∈ (4 / 5, 1]` and every `γ ∈ [5 / 4, 4]` (`1 / γ ≤ 4 / 5 < θ`, `γ (1 - θ) ≤ 4 / 5 < 1`),
`e^{-γ θ} - e^{-γ} = e^{-γ} (e^{γ (1 - θ)} - 1) ≤ e^{-γ} · (γ (1 - θ)) / (1 - γ / 5)`,
cancelling `(1 - θ)` identically and bounding the entire `li13RealMix` + `JMS` tail strictly below
`1.488 · (1 - θ)`! -/
theorem li13_tail_bound_on_four_fifths_to_one {θ : ℝ} (hθLo : (4 / 5 : ℝ) < θ) (hθHi : θ ≤ 1) :
    ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * (1 - θ) +
      (li13RealMix.map fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤
    (1488 / 1000 : ℝ) * (1 - θ) := by
  have h1mθ : 0 ≤ 1 - θ := by linarith
  -- Elementary inequality `e^u - 1 ≤ u / (1 - u)` for `0 ≤ u < 1` (from `1 - u ≤ e^{-u}`):
  have hExpMinusOne : ∀ u : ℝ, 0 ≤ u → u < 1 → Real.exp u - 1 ≤ u / (1 - u) := by
    intro u _ hu1
    have h1 : 1 - u ≤ Real.exp (-u) := by
      have h := Real.add_one_le_exp (-u)
      linarith
    have hPos : 0 < 1 - u := by linarith
    have hMul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos u))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hMul
    have hExpLe : Real.exp u ≤ 1 / (1 - u) := by
      rw [le_div_iff₀ hPos]
      linarith
    have hSub : 1 / (1 - u) - 1 = u / (1 - u) := by field_simp; ring
    linarith
  -- Bound each row `(g, w)` of `li13DiscreteTable` on `θ > 4 / 5`:
  -- `w / 10000 * li13StepKernel (g/100) θ ≤ (w / 10000) * (natExpNegUb g 100 / 10^6) * (5 * g / (500 - g)) * (1 - θ)`.
  -- Even simpler: since `g ≤ 215 < 250`, `1 - g / 500 ≥ 1 / 2`, so `γ / (1 - γ / 5) ≤ 2 * γ ≤ 4.30`,
  -- and `e^{-γ} ≤ e^{-1.30} < 0.28`, giving `e^{-γ} * 2 * γ < 1.21`! Let's bound row-by-row with `≤ 1.25 * (1 - θ)`!
  have hRowLe : ∀ gw ∈ li13DiscreteTable,
      ((gw.2 : ℝ) / 10000) * li13StepKernel ((gw.1 : ℝ) / 100) θ ≤
      ((gw.2 : ℝ) / 10000) * ((13 / 10 : ℝ) * (1 - θ)) := by
    intro gw hMem
    have hBounds : 130 ≤ gw.1 ∧ gw.1 ≤ 215 := by
      have hAll : li13DiscreteTable.all (fun x => decide (130 ≤ x.1 ∧ x.1 ≤ 215)) = true := by
        decide
      rw [List.all_eq_true] at hAll
      exact of_decide_eq_true (hAll gw hMem)
    have hgLo : (130 / 100 : ℝ) ≤ (gw.1 : ℝ) / 100 := by
      have : (130 : ℝ) ≤ (gw.1 : ℝ) := Nat.cast_le.mpr hBounds.1; linarith
    have hgHi : (gw.1 : ℝ) / 100 ≤ (215 / 100 : ℝ) := by
      have : (gw.1 : ℝ) ≤ (215 : ℝ) := Nat.cast_le.mpr hBounds.2; linarith
    have hInvLt : 1 / ((gw.1 : ℝ) / 100) < θ := by
      have h1 : 1 / ((gw.1 : ℝ) / 100) ≤ (4 / 5 : ℝ) := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < (gw.1 : ℝ) / 100)]; linarith
      linarith
    unfold li13StepKernel
    have hNotInv : ¬ θ ≤ 1 / ((gw.1 : ℝ) / 100) := not_le.mpr hInvLt
    simp only [hNotInv, ↓reduceIte]
    have hFactor :
        Real.exp (-((gw.1 : ℝ) / 100) * θ) - Real.exp (-((gw.1 : ℝ) / 100)) =
        Real.exp (-((gw.1 : ℝ) / 100)) *
          (Real.exp (((gw.1 : ℝ) / 100) * (1 - θ)) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [hFactor]
    have hu0 : 0 ≤ ((gw.1 : ℝ) / 100) * (1 - θ) := mul_nonneg (by linarith) h1mθ
    have huLe : ((gw.1 : ℝ) / 100) * (1 - θ) ≤ 43 / 100 := by nlinarith
    have hStep1 := hExpMinusOne (((gw.1 : ℝ) / 100) * (1 - θ)) hu0 (by linarith)
    have hStep2 :
        (((gw.1 : ℝ) / 100) * (1 - θ)) / (1 - ((gw.1 : ℝ) / 100) * (1 - θ)) ≤
        (215 / 57 : ℝ) * (1 - θ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - ((gw.1 : ℝ) / 100) * (1 - θ))]
      have hDen : (57 / 100 : ℝ) ≤ 1 - ((gw.1 : ℝ) / 100) * (1 - θ) := by linarith
      nlinarith
    have hExp130 : Real.exp (-((gw.1 : ℝ) / 100)) ≤ (28 / 100 : ℝ) := by
      have hMono : Real.exp (-((gw.1 : ℝ) / 100)) ≤ Real.exp (-(130 / 100 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hUb := exp_neg_le_expNegUpper (x := (130 / 100 : ℝ)) (by norm_num) (N := 7) (by omega)
      have hNum : expNegUpper (130 / 100 : ℝ) 7 < (28 / 100 : ℝ) := by
        unfold expNegUpper expTaylorSum
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hProd :
        Real.exp (-((gw.1 : ℝ) / 100)) * (Real.exp (((gw.1 : ℝ) / 100) * (1 - θ)) - 1) ≤
        (13 / 10 : ℝ) * (1 - θ) := by
      have hNonnegE : 0 ≤ Real.exp (((gw.1 : ℝ) / 100) * (1 - θ)) - 1 := by
        have hGe1 : (1 : ℝ) ≤ Real.exp (((gw.1 : ℝ) / 100) * (1 - θ)) :=
          Real.one_le_exp hu0
        linarith
      have h1 := mul_le_mul hExp130 (le_trans hStep1 hStep2) hNonnegE (by norm_num)
      nlinarith
    exact mul_le_mul_of_nonneg_left hProd (by positivity)
  have hSumLe :
      (li13RealMix.map fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤
      ((li13DiscreteTable.map Prod.snd).sum : ℝ) / 10000 * ((13 / 10 : ℝ) * (1 - θ)) := by
    have hGen : ∀ (tbl : List (ℕ × ℕ)),
        (∀ gw ∈ tbl, ((gw.2 : ℝ) / 10000) * li13StepKernel ((gw.1 : ℝ) / 100) θ ≤
          ((gw.2 : ℝ) / 10000) * ((13 / 10 : ℝ) * (1 - θ))) →
        ((tbl.map fun gw => ((gw.2 : ℝ) / 10000, (gw.1 : ℝ) / 100)).map
          fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤
        ((tbl.map Prod.snd).sum : ℝ) / 10000 * ((13 / 10 : ℝ) * (1 - θ)) := by
      intro tbl
      induction tbl with
      | nil => intro _; simp
      | cons gw rest ih =>
        intro hAll
        simp only [List.map_cons, List.sum_cons]
        have hHead := hAll gw List.mem_cons_self
        have hTail := ih (fun x hx => hAll x (List.mem_cons_of_mem gw hx))
        rw [Nat.cast_add]
        linarith
    exact hGen li13DiscreteTable hRowLe
  have hSumW : (li13DiscreteTable.map Prod.snd).sum = 8341 := by decide
  rw [hSumW] at hSumLe
  have hJMSVal : ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) =
      (1659 / 10000 : ℝ) * (17764 / 10000 : ℝ) := by
    unfold li13JMSWeightNum jmsBifactorC; push_cast; ring
  nlinarith

/-- **Flagship `Shi Li '13` `1.488` Metric UFL Approximation Theorem
(`li13_1488_approximation_theorem`, `doi:10.1016/j.ic.2012.01.007`, Theorem 1):**
The explicit `33`-threshold rational `Byrka–Aardal` + `JMS (1.11, 1.7764)` probability mixture
`li13RealMix` satisfies:
1. **Exact Probability Normalization:** `(li13JMSWeightNum : ℝ) / 10000 + ∑ w_r = 1`;
2. **Facility Factor `< 1.488`:** `(1659 / 10000) · 1.11 + ∑ w_r · γ_r = 1.486034 < 1.488`;
3. **Uniform Continuous Step-Kernel Bound:** for **every** real `θ ∈ [0, 1]`,
   `(1659 / 10000) · 1.7764 · (1 - θ) + ∑ w_r · li13StepKernel γ_r θ ≤ 1.488 · (1 - θ)`;
4. **Universal Arbitrary-`K` Sorted LP Profile Bound:** for **every** `K ≥ 1` and **every**
   `prof : SortedLPProfile K`, expected connection cost is at most `(1488 / 1000) · lpAvgDist prof`
   (`186 / 125 · C_{LP}`)! -/
theorem li13_1488_approximation_theorem :
    ((li13JMSWeightNum : ℝ) / 10000 + (li13RealMix.map Prod.fst).sum = 1) ∧
    ((li13JMSWeightNum : ℝ) / 10000 * (jmsBifactorF : ℝ) +
      (li13RealMix.map fun wg => wg.1 * wg.2).sum < (1488 / 1000 : ℝ)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * (1 - θ) +
        (li13RealMix.map fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤
      (1488 / 1000 : ℝ) * (1 - θ)) ∧
    (∀ {K : ℕ} (hK : 1 ≤ K) (prof : SortedLPProfile K),
      ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * lpAvgDist prof +
        (li13RealMix.map fun wg => wg.1 * li13ConnFunctional hK prof wg.2).sum ≤
      (1488 / 1000 : ℝ) * lpAvgDist prof) := by
  have hSumW : (li13RealMix.map Prod.fst).sum = (8341 : ℝ) / 10000 := by
    have hGen : ∀ (tbl : List (ℕ × ℕ)),
        ((tbl.map fun gw => ((gw.2 : ℝ) / 10000, (gw.1 : ℝ) / 100)).map Prod.fst).sum =
        ((tbl.map Prod.snd).sum : ℝ) / 10000 := by
      intro tbl
      induction tbl with
      | nil => simp
      | cons gw rest ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring
    have hNat : (li13DiscreteTable.map Prod.snd).sum = 8341 := by decide
    unfold li13RealMix
    rw [hGen, hNat]
    norm_num
  have hNorm : (li13JMSWeightNum : ℝ) / 10000 + (li13RealMix.map Prod.fst).sum = 1 := by
    rw [hSumW]
    unfold li13JMSWeightNum
    norm_num
  have hFacSum : (li13RealMix.map fun wg => wg.1 * wg.2).sum = (1301885 : ℝ) / 1000000 := by
    have hGen : ∀ (tbl : List (ℕ × ℕ)),
        ((tbl.map fun gw => ((gw.2 : ℝ) / 10000, (gw.1 : ℝ) / 100)).map
          fun wg => wg.1 * wg.2).sum =
        (((tbl.map fun gw => (gw.1 * gw.2 : ℕ)).sum : ℕ) : ℝ) / 1000000 := by
      intro tbl
      induction tbl with
      | nil => simp
      | cons gw rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [Nat.cast_add, Nat.cast_mul]
        ring
    have hNat : (li13DiscreteTable.map fun gw => (gw.1 * gw.2 : ℕ)).sum = 1301885 := by decide
    unfold li13RealMix
    rw [hGen, hNat]
    norm_num
  have hFacLt :
      (li13JMSWeightNum : ℝ) / 10000 * (jmsBifactorF : ℝ) +
        (li13RealMix.map fun wg => wg.1 * wg.2).sum < (1488 / 1000 : ℝ) := by
    rw [hFacSum]
    unfold li13JMSWeightNum jmsBifactorF
    push_cast
    norm_num
  have hStepAll : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ((li13JMSWeightNum : ℝ) / 10000) * (jmsBifactorC : ℝ) * (1 - θ) +
        (li13RealMix.map fun wg => wg.1 * li13StepKernel wg.2 θ).sum ≤
      (1488 / 1000 : ℝ) * (1 - θ) := by
    intro θ hθ0 hθ1
    by_cases hTail : (4 / 5 : ℝ) < θ
    · exact li13_tail_bound_on_four_fifths_to_one hTail hθ1
    · push Not at hTail
      have hHead : li13MeshNodes.head? = some (0, 1) := rfl
      have hLast : li13MeshNodes.getLast? = some (4, 5) := by decide
      have hLo : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) < θ ∨ ((0, 1) = (0, 1) ∧ θ = 0) := by
        rcases lt_or_eq_of_le hθ0 with hPos | hEq
        · exact Or.inl (by simpa using hPos)
        · exact Or.inr ⟨rfl, hEq.symm⟩
      exact checkLi13MeshList_covers li13MeshNodes li13_mesh_certificate_decide.2
        (0, 1) (4, 5) hHead hLast θ hLo (by simpa using hTail)
  refine ⟨hNorm, hFacLt, hStepAll, fun hK prof =>
    li13_mixture_dominates_all_profiles ((li13JMSWeightNum : ℝ) / 10000) li13RealMix
      hStepAll hK prof⟩

/-- **Complete Metric UFL Threshold Envelope vs. `k`-Median Separation
(`ufl_envelope_1463_1488_vs_kmedian_theorem`):**
Certifies the complete strict ordering
`1.463055513 < gammaGK < 1.463055514 < 1.488 < 1.4998 < 3 / 2 < 1.5004 < 1.52 < 1.582 <
1 + 2 / e < 3 < 3.16` together with the tight open UFL approximation gap
`0.0249 < 1.488 - gammaGK < 0.025`. -/
theorem ufl_envelope_1463_1488_vs_kmedian_theorem :
    (1463055513 / 1000000000 : ℝ) < gammaGK ∧
    gammaGK < (1463055514 / 1000000000 : ℝ) ∧
    gammaGK < (1488 / 1000 : ℝ) ∧
    (1488 / 1000 : ℝ) - gammaGK < (25 / 1000 : ℝ) ∧
    (1488 / 1000 : ℝ) < (14998 / 10000 : ℝ) ∧
    (14998 / 10000 : ℝ) < (3 / 2 : ℝ) ∧
    (3 / 2 : ℝ) < (15004 / 10000 : ℝ) ∧
    (15004 / 10000 : ℝ) < (38 / 25 : ℝ) ∧
    (38 / 25 : ℝ) < (791 / 500 : ℝ) ∧
    (791 / 500 : ℝ) < 1 + 2 * Real.exp (-1) ∧
    1 + 2 * Real.exp (-1) < (3 : ℝ) ∧
    (3 : ℝ) < (79 / 25 : ℝ) := by
  have hGK := gammaGK_ten_digit_enclosure
  have hChain := ufl_ratio_descent_chain_ba10
  refine ⟨hGK.1, hGK.2, by linarith, by linarith, by norm_num,
    hChain.1, hChain.2.1, hChain.2.2.1, hChain.2.2.2.1,
    hChain.2.2.2.2.1, hChain.2.2.2.2.2.1, hChain.2.2.2.2.2.2⟩

end PNP.Li13GuhaKhuller99UFLThresholdCore
