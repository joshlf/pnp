/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.DruckerStatisticalConcealingCore
import PNP.Dinur23HellingerAndMissingElementCore

/-!
# AM–GM Deficit vs. Relative Entropy Core (`LLSW14` Section 3)

This module formalizes Section 3 of Troy Lee, Nikos Leonardos, Michael Saks, and Fengming Wang,
*"Hellinger volume and number-on-the-forehead communication complexity"*
(*Journal of Computer and System Sciences* 82(6):1064–1074, 2016,
`https://doi.org/10.1016/j.jcss.2016.03.005`; `arXiv:1407.5425`), establishing a sharp upper
bound on the arithmetic–geometric mean gap in terms of Kullback–Leibler divergence with zero
external optimization black-boxes:

1. **Arithmetic & Geometric Means (`Section 1`):**
   - Defines `arithMean`, `geomMean`, and their finite-set counterparts `arithMeanSet` and
     `geomMeanSet`, proving scaling identities and the elementary AM–GM inequality
     (`geomMean_le_arithMean`, `geomMeanSet_le_arithMeanSet`).
2. **Base-2 Relative Entropy & `DruckerStatisticalConcealingCore` Bridge (`Section 2`):**
   - Defines base-2 relative entropy `klDiv2` on `PNP.IK10MomentMethodChernoffCore.ProbDist`,
     bridging it directly to `PNP.DruckerStatisticalConcealingCore.kl`
     (`klDiv2_eq_drucker_kl_div`, `log_two_mul_klDiv2`) and proving nonnegativity (`klDiv2_nonneg`).
3. **Inline Compactness & 1D `HasDerivAt` Stationarity on `Δ^{m-1}` (`Section 3`):**
   - Discharges the constrained minimization of `llswObj m x = ∑ x_j ln x_j + (∏ x_j)^{1/m}` over
     the scaled simplex `scaledSimplex m = {x ≥ 0 | ∑ x_j = m}` directly from compactness
     (`IsCompact.exists_isMinOn`), the strict boundary estimate `m ln(m / (m - 1)) > 1`
     (`llswObj_boundary_gt_one`), and one-dimensional pairwise perturbation derivatives
     `t ↦ x + t e_i - t e_j` (`IsLocalMin.hasDerivAt_eq_zero`, `llswObj_interior_stationarity`),
     explicitly separating the uniform case `∀ j, x_j = 1` from the strict-sub-unity coordinate
     `∃ j₀, x_{j₀} < 1` (`llswObj_ge_one_of_stationary`) to avoid any division by zero.
4. **Main Bounds (`Section 4`):**
   - **`Theorem 1`** (`theorem1_am_gm_le_klDiv2`, `theorem1_am_gm_le_drucker_kl`): for every
     distribution `p : ProbDist (Fin m)` (`m ≥ 1`), `A(p) - G(p) ≤ ln 2 · D(p ‖ u)`.
   - **`Corollary 2`** (`corollary2_am_gm_nonneg_seq`, `corollary2_finset_nonneg_seq`,
     `corollary2_normalized_remark`): for every nonnegative finite sequence `α`,
     `A(α) - G(α) ≤ ∑ α_j ln(α_j / A(α))`, and `(A(α) - G(α)) / A(α) ≤ m ln 2 · D(α̂ ‖ u)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LLSW14AMGMKLDivergenceCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore

/-! ## Section 1: Arithmetic Mean, Geometric Mean, & AM–GM -/

section Means

/-- Arithmetic mean `A(α) = (1 / m) ∑_{j : Fin m} α j`. -/
noncomputable def arithMean {m : Nat} (α : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, α j) / (m : ℝ)

/-- Geometric mean `G(α) = (∏_{j : Fin m} α j)^{1 / m}`. -/
noncomputable def geomMean {m : Nat} (α : Fin m → ℝ) : ℝ :=
  (∏ j : Fin m, α j) ^ ((1 : ℝ) / (m : ℝ))

/-- Arithmetic mean of `α` over a finite set `A`. -/
noncomputable def arithMeanSet {Z : Type*} (A : Finset Z) (α : Z → ℝ) : ℝ :=
  (∑ z ∈ A, α z) / (A.card : ℝ)

/-- Geometric mean of `α` over a finite set `A`. -/
noncomputable def geomMeanSet {Z : Type*} (A : Finset Z) (α : Z → ℝ) : ℝ :=
  (∏ z ∈ A, α z) ^ ((1 : ℝ) / (A.card : ℝ))

/-- Nonnegativity of `arithMean` for nonnegative sequences. -/
theorem arithMean_nonneg {m : Nat} {α : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j) :
    0 ≤ arithMean α :=
  div_nonneg (Finset.sum_nonneg fun j _ => hα j) (Nat.cast_nonneg m)

/-- Nonnegativity of `geomMean` for nonnegative sequences. -/
theorem geomMean_nonneg {m : Nat} {α : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j) :
    0 ≤ geomMean α :=
  Real.rpow_nonneg (Finset.prod_nonneg fun j _ => hα j) _

/-- Nonnegativity of `arithMeanSet` for nonnegative values on `A`. -/
theorem arithMeanSet_nonneg {Z : Type*} {A : Finset Z} {α : Z → ℝ}
    (hα : ∀ z ∈ A, 0 ≤ α z) : 0 ≤ arithMeanSet A α :=
  div_nonneg (Finset.sum_nonneg hα) (Nat.cast_nonneg A.card)

/-- Nonnegativity of `geomMeanSet` for nonnegative values on `A`. -/
theorem geomMeanSet_nonneg {Z : Type*} {A : Finset Z} {α : Z → ℝ}
    (hα : ∀ z ∈ A, 0 ≤ α z) : 0 ≤ geomMeanSet A α :=
  Real.rpow_nonneg (Finset.prod_nonneg hα) _

/-- Arithmetic mean of a probability distribution on `Fin m` is `1 / m`. -/
theorem arithMean_probDist {m : Nat} (p : ProbDist (Fin m)) :
    arithMean p.p = 1 / (m : ℝ) := by
  unfold arithMean
  rw [p.sum_one]

/-- Positive homogeneity of `arithMean`. -/
theorem arithMean_const_mul {m : Nat} (c : ℝ) (α : Fin m → ℝ) :
    arithMean (fun j => c * α j) = c * arithMean α := by
  unfold arithMean
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Positive homogeneity of `geomMean` for `1 ≤ m` and `0 ≤ c`. -/
theorem geomMean_const_mul {m : Nat} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c)
    {α : Fin m → ℝ} (hα : ∀ j, 0 ≤ α j) :
    geomMean (fun j => c * α j) = c * geomMean α := by
  unfold geomMean
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.mul_rpow (pow_nonneg hc m) (Finset.prod_nonneg fun j _ => hα j)]
  rw [← Real.rpow_natCast c m, ← Real.rpow_mul hc]
  have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hm_pos.ne'
  rw [hmul, Real.rpow_one]

/-- Elementary AM–GM inequality over any nonempty finite set `A`:
`geomMeanSet A α ≤ arithMeanSet A α`. -/
theorem geomMeanSet_le_arithMeanSet {Z : Type*} {A : Finset Z} (hA : A.Nonempty)
    {α : Z → ℝ} (hα : ∀ z ∈ A, 0 ≤ α z) :
    geomMeanSet A α ≤ arithMeanSet A α := by
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hprod_nn : 0 ≤ ∏ z ∈ A, α z := Finset.prod_nonneg hα
  rcases hprod_nn.eq_or_lt with hprod0 | hprod_pos
  · unfold geomMeanSet
    rw [← hprod0, Real.zero_rpow (one_div_ne_zero hcard_pos.ne')]
    exact arithMeanSet_nonneg hα
  · have hall_pos : ∀ z ∈ A, 0 < α z := by
      intro z hz
      rcases (hα z hz).eq_or_lt with h0 | hpos
      · exfalso
        have hzero : ∏ w ∈ A, α w = 0 := Finset.prod_eq_zero hz h0.symm
        linarith
      · exact hpos
    have hmean_pos : 0 < arithMeanSet A α := by
      obtain ⟨z₀, hz₀⟩ := hA
      have hsum_pos : 0 < ∑ z ∈ A, α z :=
        lt_of_lt_of_le (hall_pos z₀ hz₀) (Finset.single_le_sum hα hz₀)
      exact div_pos hsum_pos hcard_pos
    have hlog_le : Real.log (geomMeanSet A α / arithMeanSet A α) ≤ 0 := by
      have hg_pos : 0 < geomMeanSet A α := Real.rpow_pos_of_pos hprod_pos _
      rw [Real.log_div hg_pos.ne' hmean_pos.ne']
      unfold geomMeanSet
      rw [Real.log_rpow hprod_pos, Real.log_prod (fun z hz => (hall_pos z hz).ne')]
      have hrewrite :
          1 / (A.card : ℝ) * ∑ z ∈ A, Real.log (α z) - Real.log (arithMeanSet A α) =
            (1 / (A.card : ℝ)) * ∑ z ∈ A, Real.log (α z / arithMeanSet A α) := by
        have hsum_log :
            ∑ z ∈ A, Real.log (α z / arithMeanSet A α) =
              (∑ z ∈ A, Real.log (α z)) - (A.card : ℝ) * Real.log (arithMeanSet A α) := by
          have hterm : ∀ z ∈ A, Real.log (α z / arithMeanSet A α) =
              Real.log (α z) - Real.log (arithMeanSet A α) :=
            fun z hz => Real.log_div (hall_pos z hz).ne' hmean_pos.ne'
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_log]
        field_simp [hcard_pos.ne']
      rw [hrewrite]
      have hsum_le : ∑ z ∈ A, Real.log (α z / arithMeanSet A α) ≤ 0 := by
        calc ∑ z ∈ A, Real.log (α z / arithMeanSet A α)
            ≤ ∑ z ∈ A, (α z / arithMeanSet A α - 1) :=
              Finset.sum_le_sum fun z hz =>
                Real.log_le_sub_one_of_pos (div_pos (hall_pos z hz) hmean_pos)
          _ = (∑ z ∈ A, α z) / arithMeanSet A α - (A.card : ℝ) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
                mul_one]
          _ = 0 := by
              unfold arithMeanSet at hmean_pos ⊢
              have hsum_ne : ∑ z ∈ A, α z ≠ 0 := by
                intro h0; rw [h0, zero_div] at hmean_pos; exact lt_irrefl _ hmean_pos
              field_simp [hcard_pos.ne', hsum_ne]
              ring
      exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hcard_pos.le) hsum_le
    have hg_pos : 0 < geomMeanSet A α := Real.rpow_pos_of_pos hprod_pos _
    have hdiv_le : geomMeanSet A α / arithMeanSet A α ≤ 1 := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos hg_pos hmean_pos), Real.exp_zero] at hexp
      exact hexp
    exact (div_le_one hmean_pos).mp hdiv_le

/-- Elementary AM–GM inequality on `Fin m` (`1 ≤ m`): `geomMean α ≤ arithMean α`. -/
theorem geomMean_le_arithMean {m : Nat} (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα : ∀ j, 0 ≤ α j) : geomMean α ≤ arithMean α := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩⟩
  have h := geomMeanSet_le_arithMeanSet (A := (Finset.univ : Finset (Fin m)))
    Finset.univ_nonempty (fun j _ => hα j)
  simpa [geomMeanSet, arithMeanSet, geomMean, arithMean] using h

end Means

/-! ## Section 2: Base-2 Relative Entropy (`klDiv2`) & `DruckerStatisticalConcealingCore` Bridge -/

section KLDivergence

/-- Base-2 relative entropy (KL divergence) `D(P ‖ Q) = ∑ ω, P(ω) log_2 (P(ω) / Q(ω))`. -/
noncomputable def klDiv2 {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) : ℝ :=
  ∑ ω : Ω, P.p ω * Real.logb 2 (P.p ω / Q.p ω)

/-- Exact scale bridge between base-2 `klDiv2` and `DruckerStatisticalConcealingCore.kl`. -/
theorem klDiv2_eq_drucker_kl_div {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    klDiv2 P Q = PNP.DruckerStatisticalConcealingCore.kl P.p Q.p / Real.log 2 := by
  unfold klDiv2 PNP.DruckerStatisticalConcealingCore.kl Real.logb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

/-- `ln 2 · D(P ‖ Q) = kl P.p Q.p` (natural-log KL divergence). -/
theorem log_two_mul_klDiv2 {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω) :
    Real.log 2 * klDiv2 P Q = PNP.DruckerStatisticalConcealingCore.kl P.p Q.p := by
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [klDiv2_eq_drucker_kl_div]
  field_simp [hln2]

/-- Base-2 relative entropy is nonnegative whenever `P ≪ Q` (anchored to
`DruckerStatisticalConcealingCore.hellinger_le_kl`). -/
theorem klDiv2_nonneg {Ω : Type*} [Fintype Ω] (P Q : ProbDist Ω)
    (hPQ : ∀ ω, 0 < P.p ω → 0 < Q.p ω) : 0 ≤ klDiv2 P Q := by
  rw [klDiv2_eq_drucker_kl_div]
  have hH : 0 ≤ ∑ ω : Ω, (Real.sqrt (P.p ω) - Real.sqrt (Q.p ω)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hkl := PNP.DruckerStatisticalConcealingCore.hellinger_le_kl
    (PNP.Dinur23HellingerAndMissingElementCore.probDist_toIsDist P)
    (PNP.Dinur23HellingerAndMissingElementCore.probDist_toIsDist Q) hPQ
  exact div_nonneg (le_trans hH hkl) (Real.log_pos (by norm_num)).le

/-- Explicit natural-log formula for `ln 2 · D(p ‖ u)` against the uniform distribution on `Fin m`. -/
theorem log_two_mul_klDiv2_unif {m : Nat} [NeZero m] (p : ProbDist (Fin m)) :
    Real.log 2 * klDiv2 p (unifProbDist (Fin m)) =
      ∑ j : Fin m, p.p j * Real.log ((m : ℝ) * p.p j) := by
  rw [log_two_mul_klDiv2]
  unfold PNP.DruckerStatisticalConcealingCore.kl unifProbDist
  dsimp only
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.card_fin, div_inv_eq_mul, mul_comm (p.p j) (m : ℝ)]

end KLDivergence

/-! ## Section 3: Compactness & 1D `HasDerivAt` Optimization on `Δ^{m-1}` -/

section SimplexOptimization

/-- Scaled probability simplex `S_m = {x : Fin m → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = m}`. -/
def scaledSimplex (m : Nat) : Set (Fin m → ℝ) :=
  { x | (∀ j : Fin m, 0 ≤ x j) ∧ ∑ j : Fin m, x j = (m : ℝ) }

/-- Objective functional `f(x) = ∑ x_j ln x_j + (∏ x_j)^{1/m}` from `LLSW14` Theorem 1. -/
noncomputable def llswObj (m : Nat) (x : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, x j * Real.log (x j)) + (∏ j : Fin m, x j) ^ ((1 : ℝ) / (m : ℝ))

/-- The scaled simplex `scaledSimplex m` is nonempty (contains the all-ones vector). -/
theorem nonempty_scaledSimplex (m : Nat) : (scaledSimplex m).Nonempty := by
  refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
  simp [Finset.sum_const]

/-- Every point of `scaledSimplex m` lies in the closed cube `[0, m]^m`. -/
theorem scaledSimplex_subset_box (m : Nat) :
    scaledSimplex m ⊆ Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) (m : ℝ)) := by
  intro x hx j _
  refine ⟨hx.1 j, ?_⟩
  have hle : x j ≤ ∑ i : Fin m, x i :=
    Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ j)
  linarith [hx.2]

/-- The scaled simplex `scaledSimplex m` is closed in `Fin m → ℝ`. -/
theorem isClosed_scaledSimplex (m : Nat) : IsClosed (scaledSimplex m) := by
  have h1 : IsClosed { x : Fin m → ℝ | ∀ j : Fin m, 0 ≤ x j } := by
    have heq : { x : Fin m → ℝ | ∀ j : Fin m, 0 ≤ x j } =
        ⋂ j : Fin m, { x : Fin m → ℝ | 0 ≤ x j } := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have h2 : IsClosed { x : Fin m → ℝ | ∑ j : Fin m, x j = (m : ℝ) } :=
    isClosed_eq (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const
  exact h1.inter h2

/-- The scaled simplex `scaledSimplex m` is compact. -/
theorem isCompact_scaledSimplex (m : Nat) : IsCompact (scaledSimplex m) :=
  (isCompact_univ_pi fun _ : Fin m => isCompact_Icc).of_isClosed_subset
    (isClosed_scaledSimplex m) (scaledSimplex_subset_box m)

/-- Continuity of `llswObj m` on `Fin m → ℝ` for `1 ≤ m`. -/
theorem continuous_llswObj {m : Nat} (hm : 1 ≤ m) : Continuous (llswObj m) := by
  have hm_pos : (0 : ℝ) < 1 / (m : ℝ) :=
    one_div_pos.mpr (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
  unfold llswObj
  have hsum : Continuous (fun x : Fin m → ℝ => ∑ j : Fin m, x j * Real.log (x j)) :=
    continuous_finsetSum Finset.univ fun j _ => Real.continuous_mul_log.comp (continuous_apply j)
  have hprod : Continuous (fun x : Fin m → ℝ => ∏ j : Fin m, x j) :=
    continuous_finsetProd Finset.univ fun j _ => continuous_apply j
  exact hsum.add (hprod.rpow_const fun _ => Or.inr hm_pos.le)

/-- Supporting tangent lower bound for `t ↦ t ln t`: for `0 ≤ t` and `0 < c`,
`t ln c + (t - c) ≤ t ln t`. -/
theorem mul_log_ge_tangent {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    t * Real.log c + (t - c) ≤ t * Real.log t := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    simp
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hc hpos)
    rw [Real.log_div hc.ne' hpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hsimp : t * (c / t - 1) = c - t := by field_simp [hpos.ne']
    rw [hsimp] at hmul
    linarith

/-- Strict boundary inequality from `LLSW14` Theorem 1: for every `m ≥ 2`,
`1 < m * ln (m / (m - 1))`. -/
theorem mul_log_div_pred_gt_one {m : Nat} (hm : 2 ≤ m) :
    1 < (m : ℝ) * Real.log ((m : ℝ) / ((m : ℝ) - 1)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hratio_pos : 0 < ((m : ℝ) - 1) / (m : ℝ) := div_pos hm1_pos hm_pos
  have hratio_ne : ((m : ℝ) - 1) / (m : ℝ) ≠ 1 := by
    intro h
    have : (m : ℝ) - 1 = (m : ℝ) := (div_eq_one_iff_eq hm_pos.ne').mp h
    linarith
  have hlt := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
  have hinv : Real.log ((m : ℝ) / ((m : ℝ) - 1)) = -Real.log (((m : ℝ) - 1) / (m : ℝ)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]
  have hrhs : ((m : ℝ) - 1) / (m : ℝ) - 1 = -1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  rw [hrhs] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hm_pos
  have hcancel : (m : ℝ) * (-1 / (m : ℝ)) = -1 := by field_simp [hm_pos.ne']
  rw [hcancel] at hmul
  linarith

/-- Boundary case of `LLSW14` Theorem 1: if `x ∈ scaledSimplex m` (`m ≥ 2`) has some `x j₀ = 0`,
then `1 < llswObj m x`. -/
theorem llswObj_boundary_gt_one {m : Nat} (hm : 2 ≤ m) {x : Fin m → ℝ}
    (hx : x ∈ scaledSimplex m) {j₀ : Fin m} (hj₀ : x j₀ = 0) :
    1 < llswObj m x := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hprod0 : ∏ j : Fin m, x j = 0 := Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀
  have hrpow0 : (∏ j : Fin m, x j) ^ ((1 : ℝ) / (m : ℝ)) = 0 := by
    rw [hprod0, Real.zero_rpow (one_div_ne_zero hm_pos.ne')]
  let S : Finset (Fin m) := Finset.univ.erase j₀
  have hScard : (S.card : ℝ) = (m : ℝ) - 1 := by
    have hc : S.card = m - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ j₀)]
    rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
  have hSsum : ∑ j ∈ S, x j = (m : ℝ) := by
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)
    rw [hj₀, zero_add] at hsplit
    exact hsplit.trans hx.2
  have hlogsum : ∑ j : Fin m, x j * Real.log (x j) = ∑ j ∈ S, x j * Real.log (x j) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => x j * Real.log (x j))
      (Finset.mem_univ j₀)
    rw [hj₀, zero_mul, zero_add] at hsplit
    exact hsplit.symm
  let c : ℝ := (m : ℝ) / ((m : ℝ) - 1)
  have hc_pos : 0 < c := div_pos hm_pos hm1_pos
  have hge : (m : ℝ) * Real.log c ≤ ∑ j ∈ S, x j * Real.log (x j) := by
    calc (m : ℝ) * Real.log c
        = (∑ j ∈ S, x j) * Real.log c + ((∑ j ∈ S, x j) - (S.card : ℝ) * c) := by
            rw [hSsum, hScard]
            have hmc : ((m : ℝ) - 1) * c = (m : ℝ) := mul_div_cancel₀ (m : ℝ) hm1_pos.ne'
            rw [hmc, sub_self, add_zero]
      _ = ∑ j ∈ S, (x j * Real.log c + (x j - c)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, x j * Real.log (x j) :=
            Finset.sum_le_sum fun j _ => mul_log_ge_tangent (hx.1 j) hc_pos
  have hgt := mul_log_div_pred_gt_one hm
  unfold llswObj
  rw [hrpow0, add_zero, hlogsum]
  exact lt_of_lt_of_le hgt hge

-- Helper: 1D derivative of `t ↦ x_i * log x_i` shifted by `+t` or `-t`.
private theorem hasDerivAt_add_mul_log {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => (a + t) * Real.log (a + t)) (Real.log a + 1) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add a
  have h2 : HasDerivAt (fun t : ℝ => Real.log (a + t)) (1 / a) 0 := by
    have hlog := h1.log (by simpa using ha.ne')
    simpa using hlog
  have hmul := h1.mul h2
  convert hmul using 1
  rw [add_zero, one_mul, mul_one_div_cancel ha.ne']

private theorem hasDerivAt_sub_mul_log {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => (b - t) * Real.log (b - t)) (-(Real.log b + 1)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => b - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub b
  have h2 : HasDerivAt (fun t : ℝ => Real.log (b - t)) (-1 / b) 0 := by
    have hlog := h1.log (by simpa using hb.ne')
    simpa using hlog
  have hmul := h1.mul h2
  convert hmul using 1
  rw [sub_zero]
  field_simp [hb.ne']
  ring

/-- First-order interior stationarity on `scaledSimplex m` (`LLSW14` system `(L)`), proved inline
via 1D pairwise coordinate perturbations `t ↦ x + t e_i - t e_j` and
`IsLocalMin.hasDerivAt_eq_zero` (zero external optimization black-boxes). -/
theorem llswObj_interior_stationarity {m : Nat} (hm : 2 ≤ m) {x : Fin m → ℝ}
    (hx : x ∈ scaledSimplex m) (hpos : ∀ j : Fin m, 0 < x j)
    (hmin : IsMinOn (llswObj m) (scaledSimplex m) x) :
    ∃ lam : ℝ, ∀ j : Fin m,
      1 + Real.log (x j) +
        (∏ k : Fin m, x k) ^ ((1 : ℝ) / (m : ℝ)) / ((m : ℝ) * x j) = lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by omega) hm)
  let P : ℝ := ∏ k : Fin m, x k
  have hP_pos : 0 < P := Finset.prod_pos fun k _ => hpos k
  let σ : ℝ := P ^ ((1 : ℝ) / (m : ℝ))
  let j0 : Fin m := ⟨0, Nat.lt_of_lt_of_le (by omega) hm⟩
  refine ⟨1 + Real.log (x j0) + σ / ((m : ℝ) * x j0), fun i => ?_⟩
  by_cases hi : i = j0
  · subst hi; rfl
  · -- Perturb coordinates `i` (`+t`) and `j0` (`-t`).
    let γ : ℝ → (Fin m → ℝ) := fun t =>
      Function.update (Function.update x i (x i + t)) j0 (x j0 - t)
    have hγ0 : γ 0 = x := by
      funext k
      dsimp only [γ]
      by_cases hk0 : k = j0
      · subst hk0; simp
      · by_cases hki : k = i
        · subst hki; simp [hk0]
        · simp [hk0, hki]
    let R : Finset (Fin m) := (Finset.univ.erase j0).erase i
    have hi_mem : i ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hγ_mem : ∀ t : ℝ, |t| < min (x i) (x j0) → γ t ∈ scaledSimplex m := by
      intro t ht
      have hti : |t| < x i := lt_of_lt_of_le ht (min_le_left _ _)
      have htj : |t| < x j0 := lt_of_lt_of_le ht (min_le_right _ _)
      have ht_lo_i : 0 ≤ x i + t := by linarith [(abs_lt.mp hti).1]
      have ht_lo_j : 0 ≤ x j0 - t := by linarith [(abs_lt.mp htj).2]
      refine ⟨fun k => ?_, ?_⟩
      · dsimp only [γ]
        by_cases hk0 : k = j0
        · subst hk0; simp [ht_lo_j]
        · by_cases hki : k = i
          · subst hki; simp [hk0, ht_lo_i]
          · simp [hk0, hki, hx.1 k]
      · have hsplit1 := Finset.add_sum_erase Finset.univ (γ t) (Finset.mem_univ j0)
        have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j0) (γ t) hi_mem
        have hsplitx1 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j0)
        have hsplitx2 := Finset.add_sum_erase (Finset.univ.erase j0) x hi_mem
        have hRest : ∑ k ∈ R, γ t k = ∑ k ∈ R, x k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [γ, hk0, hki]
        have hγj0 : γ t j0 = x j0 - t := by simp [γ]
        have hγi : γ t i = x i + t := by simp [γ, hi]
        rw [← hsplit1, ← hsplit2, hγj0, hγi, hRest]
        rw [← hsplitx2] at hsplitx1
        linarith [hx.2]
    have hlocal : IsLocalMin (fun t => llswObj m (γ t)) 0 := by
      have hδ : 0 < min (x i) (x j0) := lt_min (hpos i) (hpos j0)
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) fun t ht => ?_
      have htab : |t| < min (x i) (x j0) := by simpa [Real.dist_eq] using ht
      have hle := hmin (hγ_mem t htab)
      simpa [hγ0] using hle
    -- Rewrite `llswObj m (γ t)` in explicit 1D form.
    let Csum : ℝ := ∑ k ∈ R, x k * Real.log (x k)
    let Cprod : ℝ := ∏ k ∈ R, x k
    have hCprod_eq : Cprod * (x i * x j0) = P := by
      have hp1 := Finset.mul_prod_erase Finset.univ x (Finset.mem_univ j0)
      have hp2 := Finset.mul_prod_erase (Finset.univ.erase j0) x hi_mem
      dsimp only [P, Cprod, R]
      rw [← hp1, ← hp2]
      ring
    have hφ_eq : ∀ t : ℝ, llswObj m (γ t) =
        Csum + (x i + t) * Real.log (x i + t) + (x j0 - t) * Real.log (x j0 - t) +
          (Cprod * ((x i + t) * (x j0 - t))) ^ ((1 : ℝ) / (m : ℝ)) := by
      intro t
      unfold llswObj
      have hsplit1 := Finset.add_sum_erase Finset.univ (fun k => γ t k * Real.log (γ t k))
        (Finset.mem_univ j0)
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase j0)
        (fun k => γ t k * Real.log (γ t k)) hi_mem
      have hRestS : ∑ k ∈ R, γ t k * Real.log (γ t k) = Csum := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [γ, hk0, hki]
      have hp1 := Finset.mul_prod_erase Finset.univ (γ t) (Finset.mem_univ j0)
      have hp2 := Finset.mul_prod_erase (Finset.univ.erase j0) (γ t) hi_mem
      have hRestP : ∏ k ∈ R, γ t k = Cprod := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [γ, hk0, hki]
      have hγj0 : γ t j0 = x j0 - t := by simp [γ]
      have hγi : γ t i = x i + t := by simp [γ, hi]
      rw [← hsplit1, ← hsplit2, hγj0, hγi, hRestS, ← hp1, ← hp2, hγj0, hγi, hRestP]
      congr 1
      · ring
      · congr 1; ring
    have hd_prod_inner : HasDerivAt (fun t : ℝ => Cprod * ((x i + t) * (x j0 - t)))
        (Cprod * (x j0 - x i)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => x i + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x i)
      have hb : HasDerivAt (fun t : ℝ => x j0 - t) (-1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_sub (x j0)
      have hab := ha.mul hb
      have hmul := hab.const_mul Cprod
      convert hmul using 1
      ring
    have hd_rpow : HasDerivAt (fun t : ℝ => (Cprod * ((x i + t) * (x j0 - t))) ^ ((1 : ℝ) / (m : ℝ)))
        (σ / ((m : ℝ) * x i) - σ / ((m : ℝ) * x j0)) 0 := by
      have h0val : Cprod * ((x i + 0) * (x j0 - 0)) = P := by
        simpa [add_zero, sub_zero] using hCprod_eq
      have hpow := hd_prod_inner.rpow_const (p := (1 : ℝ) / (m : ℝ)) (Or.inl (by
        rw [h0val]; exact hP_pos.ne'))
      convert hpow using 1
      rw [h0val]
      have hP_rpow : P ^ ((1 : ℝ) / (m : ℝ) - 1) = σ / P := by
        rw [Real.rpow_sub hP_pos, Real.rpow_one]
      rw [hP_rpow]
      have hC_eq : Cprod = P / (x i * x j0) := by
        have hxi_ne : x i ≠ 0 := (hpos i).ne'
        have hxj_ne : x j0 ≠ 0 := (hpos j0).ne'
        field_simp [hxi_ne, hxj_ne]
        linarith [hCprod_eq]
      rw [hC_eq]
      have hxi_ne : x i ≠ 0 := (hpos i).ne'
      have hxj_ne : x j0 ≠ 0 := (hpos j0).ne'
      field_simp [hm_pos.ne', hP_pos.ne', hxi_ne, hxj_ne]
    have hd_all : HasDerivAt (fun t : ℝ => llswObj m (γ t))
        ((Real.log (x i) + 1) - (Real.log (x j0) + 1) +
          (σ / ((m : ℝ) * x i) - σ / ((m : ℝ) * x j0))) 0 := by
      have hd_sum : HasDerivAt
          (fun t : ℝ => Csum + (x i + t) * Real.log (x i + t) + (x j0 - t) * Real.log (x j0 - t))
          ((Real.log (x i) + 1) - (Real.log (x j0) + 1)) 0 := by
        have h1 := (hasDerivAt_add_mul_log (hpos i)).const_add Csum
        have h2 := h1.add (hasDerivAt_sub_mul_log (hpos j0))
        convert h2 using 1
      have htot := hd_sum.add hd_rpow
      refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hφ_eq t)
    have hzero := hlocal.hasDerivAt_eq_zero hd_all
    linarith

/-- Stationary interior points of `llswObj m` on `scaledSimplex m` (`m ≥ 2`) satisfy
`1 ≤ llswObj m x`. Explicitly handles both the all-ones point (`∀ j, x j = 1`) and the
non-uniform case (`∃ j₀, x j₀ < 1`, so `1 - x j₀ > 0` strictly). -/
theorem llswObj_ge_one_of_stationary {m : Nat} (hm : 2 ≤ m) {x : Fin m → ℝ}
    (hx : x ∈ scaledSimplex m) (hpos : ∀ j : Fin m, 0 < x j)
    {lam : ℝ}
    (hstat : ∀ j : Fin m,
      1 + Real.log (x j) +
        (∏ k : Fin m, x k) ^ ((1 : ℝ) / (m : ℝ)) / ((m : ℝ) * x j) = lam) :
    1 ≤ llswObj m x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by omega) hm)
  by_cases hall1 : ∀ j : Fin m, x j = 1
  · unfold llswObj
    have hsum0 : ∑ j : Fin m, x j * Real.log (x j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall1 j, Real.log_one, mul_zero]
    have hprod1 : ∏ j : Fin m, x j = 1 :=
      Finset.prod_eq_one fun j _ => hall1 j
    rw [hsum0, hprod1, Real.one_rpow, zero_add]
  · -- Since `∑ x_j = m` and not all `x_j = 1`, some coordinate satisfies `x j₀ < 1` strictly.
    have hex_lt : ∃ j₀ : Fin m, x j₀ < 1 := by
      by_contra hno
      push Not at hno
      apply hall1
      intro j
      by_contra hne
      have hgt : 1 < x j := lt_of_le_of_ne (hno j) (Ne.symm hne)
      have hsum_gt : (m : ℝ) < ∑ k : Fin m, x k := by
        have h1 : (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by simp
        rw [h1]
        exact Finset.sum_lt_sum (fun k _ => hno k) ⟨j, Finset.mem_univ j, hgt⟩
      linarith [hx.2]
    obtain ⟨j₀, hj₀_lt⟩ := hex_lt
    let σ : ℝ := (∏ k : Fin m, x k) ^ ((1 : ℝ) / (m : ℝ))
    have hmul_eq : ∀ j : Fin m, x j + x j * Real.log (x j) + σ / (m : ℝ) = lam * x j := by
      intro j
      have h := congrArg (fun u => x j * u) (hstat j)
      have hxj : x j ≠ 0 := (hpos j).ne'
      have hsimp : x j * (1 + Real.log (x j) + σ / ((m : ℝ) * x j)) =
          x j + x j * Real.log (x j) + σ / (m : ℝ) := by
        field_simp [hm_pos.ne', hxj]
      rw [hsimp] at h
      linarith
    -- Total sum identity: `m + llswObj m x = m * lam`, hence `llswObj m x = m * (lam - 1)`.
    have htot : llswObj m x = (m : ℝ) * (lam - 1) := by
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hmul_eq j
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hx.2, ← Finset.mul_sum, hx.2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ σ hm_pos.ne'] at hsum
      unfold llswObj
      linarith
    -- Sum over `S = univ.erase j₀` and subtract `(m - 1)` times the `j₀` equation.
    let S : Finset (Fin m) := Finset.univ.erase j₀
    have hScard : (S.card : ℝ) = (m : ℝ) - 1 := by
      have hc : S.card = m - 1 := by
        simp [S, Finset.card_erase_of_mem (Finset.mem_univ j₀)]
      rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    have hSsum_x : ∑ j ∈ S, x j = (m : ℝ) - x j₀ := by
      have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)
      linarith [hx.2]
    have hSsum_eq :
        (m : ℝ) - x j₀ + (∑ j ∈ S, x j * Real.log (x j)) + ((m : ℝ) - 1) * (σ / (m : ℝ)) =
          lam * ((m : ℝ) - x j₀) := by
      have hsum := Finset.sum_congr rfl fun j (_ : j ∈ S) => hmul_eq j
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSsum_x, ← Finset.mul_sum, hSsum_x,
        Finset.sum_const, nsmul_eq_mul, hScard] at hsum
      exact hsum
    have hj0_scaled :
        ((m : ℝ) - 1) * (x j₀ + x j₀ * Real.log (x j₀) + σ / (m : ℝ)) =
          ((m : ℝ) - 1) * (lam * x j₀) :=
      congrArg (fun u => ((m : ℝ) - 1) * u) (hmul_eq j₀)
    have hdiff :
        (∑ j ∈ S, x j * Real.log (x j)) - ((m : ℝ) - 1) * (x j₀ * Real.log (x j₀)) =
          llswObj m x * (1 - x j₀) := by
      rw [htot]
      linarith
    have hj0_log_nonpos : x j₀ * Real.log (x j₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hpos j₀).le (Real.log_nonpos (hpos j₀).le hj₀_lt.le)
    have hm1_nn : 0 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hterm_ge : ∀ j ∈ S, x j - 1 ≤ x j * Real.log (x j) := by
      intro j _
      have hlog := Real.one_sub_inv_le_log_of_pos (hpos j)
      have hmul := mul_le_mul_of_nonneg_left hlog (hpos j).le
      have hsimp : x j * (1 - (x j)⁻¹) = x j - 1 := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ (hpos j).ne']
      linarith
    have hSlog_ge : 1 - x j₀ ≤ ∑ j ∈ S, x j * Real.log (x j) := by
      calc 1 - x j₀ = ((m : ℝ) - x j₀) - ((m : ℝ) - 1) := by ring
        _ = (∑ j ∈ S, x j) - (S.card : ℝ) * 1 := by rw [hSsum_x, hScard, mul_one]
        _ = ∑ j ∈ S, (x j - 1) := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S, x j * Real.log (x j) := Finset.sum_le_sum hterm_ge
    have hprod_ge : 1 * (1 - x j₀) ≤ llswObj m x * (1 - x j₀) := by
      have hneg_nn : 0 ≤ -(((m : ℝ) - 1) * (x j₀ * Real.log (x j₀))) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hm1_nn hj0_log_nonpos]
      linarith
    exact le_of_mul_le_mul_right hprod_ge (sub_pos.mpr hj₀_lt)

/-- Global simplex lower bound (`LLSW14` Theorem 1 core): for every `m ≥ 1` and
`x ∈ scaledSimplex m`, `1 ≤ llswObj m x`. -/
theorem llswObj_ge_one {m : Nat} (hm : 1 ≤ m) {x : Fin m → ℝ}
    (hx : x ∈ scaledSimplex m) : 1 ≤ llswObj m x := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · have hx0 : x 0 = 1 := by
      have h := hx.2
      simp [Fin.sum_univ_one] at h
      exact h
    unfold llswObj
    simp [Fin.sum_univ_one, Fin.prod_univ_one, hx0]
  · have hm2 : 2 ≤ m := hgt
    obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
      (isCompact_scaledSimplex m).exists_isMinOn (nonempty_scaledSimplex m)
        (continuous_llswObj hm).continuousOn
    have hle : llswObj m xstar ≤ llswObj m x := hxstar_min hx
    by_cases hbdry : ∃ j₀ : Fin m, xstar j₀ = 0
    · obtain ⟨j₀, hj₀⟩ := hbdry
      exact le_trans (llswObj_boundary_gt_one hm2 hxstar_mem hj₀).le hle
    · push Not at hbdry
      have hpos : ∀ j : Fin m, 0 < xstar j :=
        fun j => lt_of_le_of_ne (hxstar_mem.1 j) (Ne.symm (hbdry j))
      obtain ⟨lam, hstat⟩ := llswObj_interior_stationarity hm2 hxstar_mem hpos hxstar_min
      exact le_trans (llswObj_ge_one_of_stationary hm2 hxstar_mem hpos hstat) hle

end SimplexOptimization

/-! ## Section 4: `Theorem 1`, `Corollary 2`, & Normalized Remark (`LLSW14` Section 3) -/

section MainTheorems

/-- **`LLSW14` Theorem 1 (Base-2 Relative Entropy Form):**
For every probability distribution `p : ProbDist (Fin m)` (`[NeZero m]`),
`A(p) - G(p) ≤ ln 2 · D(p ‖ u)`, where `u = unifProbDist (Fin m)`. -/
theorem theorem1_am_gm_le_klDiv2 {m : Nat} [NeZero m] (p : ProbDist (Fin m)) :
    arithMean p.p - geomMean p.p ≤ Real.log 2 * klDiv2 p (unifProbDist (Fin m)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (NeZero.pos m)
  let x : Fin m → ℝ := fun j => (m : ℝ) * p.p j
  have hx_mem : x ∈ scaledSimplex m := by
    refine ⟨fun j => mul_nonneg hm_pos.le (p.nonneg j), ?_⟩
    dsimp only [x]
    rw [← Finset.mul_sum, p.sum_one, mul_one]
  have hobj := llswObj_ge_one hm hx_mem
  have hgeom : geomMean x = (m : ℝ) * geomMean p.p :=
    geomMean_const_mul hm hm_pos.le p.nonneg
  have hkl : Real.log 2 * klDiv2 p (unifProbDist (Fin m)) =
      (∑ j : Fin m, x j * Real.log (x j)) / (m : ℝ) := by
    rw [log_two_mul_klDiv2_unif, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [x]
    field_simp [hm_pos.ne']
  rw [arithMean_probDist, hkl]
  have hobj' : 1 ≤ (∑ j : Fin m, x j * Real.log (x j)) + (m : ℝ) * geomMean p.p := by
    have hge : (∏ j : Fin m, x j) ^ ((1 : ℝ) / (m : ℝ)) = (m : ℝ) * geomMean p.p := hgeom
    unfold llswObj at hobj
    linarith
  have hdiv : (1 - (m : ℝ) * geomMean p.p) / (m : ℝ) ≤
      (∑ j : Fin m, x j * Real.log (x j)) / (m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hlhs : 1 / (m : ℝ) - geomMean p.p = (1 - (m : ℝ) * geomMean p.p) / (m : ℝ) := by
    field_simp [hm_pos.ne']
  rw [hlhs]
  exact hdiv

/-- **`LLSW14` Theorem 1 (`DruckerStatisticalConcealingCore.kl` Form):**
For every `p : ProbDist (Fin m)` (`[NeZero m]`),
`A(p) - G(p) ≤ DruckerStatisticalConcealingCore.kl p.p (unifProbDist (Fin m)).p`. -/
theorem theorem1_am_gm_le_drucker_kl {m : Nat} [NeZero m] (p : ProbDist (Fin m)) :
    arithMean p.p - geomMean p.p ≤
      PNP.DruckerStatisticalConcealingCore.kl p.p (unifProbDist (Fin m)).p := by
  rw [← log_two_mul_klDiv2]
  exact theorem1_am_gm_le_klDiv2 p

/-- Normalized probability distribution `α̂(j) = α(j) / ∑ α` for a nonnegative sequence with
strictly positive sum. -/
noncomputable def normProbDist {m : Nat} (α : Fin m → ℝ) (hα : ∀ j, 0 ≤ α j)
    (hsum : 0 < ∑ j : Fin m, α j) : ProbDist (Fin m) where
  p j := α j / ∑ k : Fin m, α k
  nonneg j := div_nonneg (hα j) hsum.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hsum.ne'

/-- **`LLSW14` Corollary 2 (`Fin m` Nonnegative Sequence Form):**
For every `m ≥ 1` and every nonnegative sequence `α : Fin m → ℝ`,
`A(α) - G(α) ≤ ∑ j, α j * Real.log (α j / A(α))`. -/
theorem corollary2_am_gm_nonneg_seq {m : Nat} (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα : ∀ j, 0 ≤ α j) :
    arithMean α - geomMean α ≤ ∑ j : Fin m, α j * Real.log (α j / arithMean α) := by
  have : NeZero m := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (NeZero.pos m)
  have hsum_nn : 0 ≤ ∑ j : Fin m, α j := Finset.sum_nonneg fun j _ => hα j
  rcases hsum_nn.eq_or_lt with hsum0 | hsum_pos
  · have hall0 : ∀ j : Fin m, α j = 0 := fun j =>
      le_antisymm (by
        have hle : α j ≤ ∑ k : Fin m, α k :=
          Finset.single_le_sum (fun k _ => hα k) (Finset.mem_univ j)
        linarith) (hα j)
    have hA0 : arithMean α = 0 := by unfold arithMean; rw [← hsum0, zero_div]
    have hG0 : geomMean α = 0 := by
      unfold geomMean
      have hp0 : ∏ j : Fin m, α j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, NeZero.pos m⟩) (hall0 _)
      rw [hp0, Real.zero_rpow (one_div_ne_zero hm_pos.ne')]
    have hR0 : ∑ j : Fin m, α j * Real.log (α j / arithMean α) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall0 j, zero_mul]
    rw [hR0, hA0, hG0, sub_self]
  · let S : ℝ := ∑ k : Fin m, α k
    let p : ProbDist (Fin m) := normProbDist α hα hsum_pos
    have hthm := theorem1_am_gm_le_klDiv2 p
    rw [log_two_mul_klDiv2_unif] at hthm
    have hmul := mul_le_mul_of_nonneg_left hthm hsum_pos.le
    have hA : S * arithMean p.p = arithMean α := by
      rw [arithMean_probDist]
      unfold arithMean
      dsimp only [S]
      field_simp [hm_pos.ne']
    have hG : S * geomMean p.p = geomMean α := by
      have hscale := geomMean_const_mul hm (inv_nonneg.mpr hsum_pos.le) hα
      have hp_eq : p.p = fun j => S⁻¹ * α j := by
        funext j; dsimp only [p, normProbDist, S]; rw [div_eq_inv_mul]
      rw [hp_eq, hscale, ← mul_assoc, mul_inv_cancel₀ hsum_pos.ne', one_mul]
    have hR : S * ∑ j : Fin m, p.p j * Real.log ((m : ℝ) * p.p j) =
        ∑ j : Fin m, α j * Real.log (α j / arithMean α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [p, normProbDist, S]
      have harg : (m : ℝ) * (α j / ∑ k : Fin m, α k) = α j / arithMean α := by
        unfold arithMean
        field_simp [hm_pos.ne', hsum_pos.ne']
      rw [harg]
      field_simp [hsum_pos.ne']
    rw [mul_sub, hA, hG, hR] at hmul
    exact hmul

/-- **`LLSW14` Section 3 Remark (Normalized Relative-Entropy Form):**
For every `α : Fin m → ℝ` (`[NeZero m]`) with `α ≥ 0` and `0 < ∑ α`,
`(A(α) - G(α)) / A(α) ≤ m · ln 2 · D(α̂ ‖ u)`. -/
theorem corollary2_normalized_remark {m : Nat} [NeZero m] {α : Fin m → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hsum : 0 < ∑ j : Fin m, α j) :
    (arithMean α - geomMean α) / arithMean α ≤
      (m : ℝ) * Real.log 2 * klDiv2 (normProbDist α hα hsum) (unifProbDist (Fin m)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (NeZero.pos m)
  have hA_pos : 0 < arithMean α := div_pos hsum hm_pos
  have hcor := corollary2_am_gm_nonneg_seq hm hα
  have hdiv := div_le_div_of_nonneg_right hcor hA_pos.le
  refine le_trans hdiv (le_of_eq ?_)
  rw [mul_assoc, log_two_mul_klDiv2_unif, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [normProbDist]
  have harg : (m : ℝ) * (α j / ∑ k : Fin m, α k) = α j / arithMean α := by
    unfold arithMean
    field_simp [hm_pos.ne', hsum.ne']
  rw [harg]
  unfold arithMean
  field_simp [hm_pos.ne', hsum.ne']

/-- **`LLSW14` Corollary 2 (Arbitrary Nonempty `Finset Z` Form):**
For every nonempty `A : Finset Z` and nonnegative `α : Z → ℝ` on `A`,
`A_A(α) - G_A(α) ≤ ∑ z ∈ A, α z * Real.log (α z / A_A(α))`. -/
theorem corollary2_finset_nonneg_seq {Z : Type*} {A : Finset Z} (hA : A.Nonempty)
    {α : Z → ℝ} (hα : ∀ z ∈ A, 0 ≤ α z) :
    arithMeanSet A α - geomMeanSet A α ≤
      ∑ z ∈ A, α z * Real.log (α z / arithMeanSet A α) := by
  classical
  let e : Fin A.card ≃ { z // z ∈ A } := (A.equivFin).symm
  let β : Fin A.card → ℝ := fun j => α (e j).1
  have hβ : ∀ j, 0 ≤ β j := fun j => hα (e j).1 (e j).2
  have hsum_eq : ∑ j : Fin A.card, β j = ∑ z ∈ A, α z := by
    rw [← Finset.sum_attach A α]
    exact Fintype.sum_equiv e β (fun z => α z.1) (fun _ => rfl)
  have hprod_eq : ∏ j : Fin A.card, β j = ∏ z ∈ A, α z := by
    rw [← Finset.prod_attach A α]
    exact Fintype.prod_equiv e β (fun z => α z.1) (fun _ => rfl)
  have hA_eq : arithMean β = arithMeanSet A α := by
    unfold arithMean arithMeanSet
    rw [hsum_eq]
  have hG_eq : geomMean β = geomMeanSet A α := by
    unfold geomMean geomMeanSet
    rw [hprod_eq]
  have hlog_eq : ∑ j : Fin A.card, β j * Real.log (β j / arithMean β) =
      ∑ z ∈ A, α z * Real.log (α z / arithMeanSet A α) := by
    rw [hA_eq, ← Finset.sum_attach A (fun z => α z * Real.log (α z / arithMeanSet A α))]
    exact Fintype.sum_equiv e (fun j => β j * Real.log (β j / arithMeanSet A α))
      (fun z => α z.1 * Real.log (α z.1 / arithMeanSet A α)) (fun _ => rfl)
  have hcor := corollary2_am_gm_nonneg_seq hA.card_pos hβ
  rw [hlog_eq, hA_eq, hG_eq] at hcor
  exact hcor

end MainTheorems

end PNP.LLSW14AMGMKLDivergenceCore
