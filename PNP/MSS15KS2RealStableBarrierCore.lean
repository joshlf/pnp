/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MSS15RealStabilityFoundation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `KS_2` Kadison–Singer Resolution via Multivariate Real-Stable Differential Operators (`MSS '15b`)

This module mechanizes the **Borcea–Brändén real-stability engine**, **mixed characteristic
polynomials**, **multivariate barrier-shift method (`Φ_P^i`)**, and the **`MSS '15b` resolution of
Weaver's `KS_2` conjecture / Kadison–Singer problem** (*Ann. of Math.* 182(1):327–350, 2015,
`doi:10.4007/annals.2015.182.1.8`, `arXiv:1306.3969`; Borcea & Brändén, *Invent. Math.*
177(3):541–569, 2009, `doi:10.1007/s00222-009-0189-3`; Weaver, *Discrete Math.* 278(1–3):227–239,
2004, `doi:10.1016/s0012-365x(03)00253-x`; Anderson, *Trans. Amer. Math. Soc.* 249(2):303–329,
1979, `doi:10.2307/1998793`):

1. **Rank-1 Determinant Affineness & Real-Rooted Root Selection (`Section 1`):**
   - Formalizes `rankOneVec`, `isHermitian_rankOneVec`, `det_add_rankOne_linear`,
     `real_splits_of_no_uhp_roots`, and the clopen connectedness root-selection theorem
     `realStable_convex_maxRoot_selection` (shared downstream by `PNP.MSS15InterlacingRamanujanCore`).
2. **Multivariate Real Stability, `(1 - ∂_{z_i})` Operator, & Mixed Characteristic Polynomial (`Section 2`):**
   - Formalizes `IsMvRealStable`, `detSignedVecsPoly_uhp` (`det(z I + ∑ t_i v_i v_i^T)` UHP
     nonvanishing), `specialize_zero_preserves_uhp`, `mixStep_uhp` (for `1 + p ∂_+ + (1-p) ∂_-`),
     `borcea_branden_one_sub_pderiv_preserves_stability` (`1 - ∂_{z_i}` stability preservation),
     and `mixedCharPoly_real_rooted` (`μ[v_1 v_1ᵀ, …, v_m v_mᵀ](x)` splits over `ℝ`).
3. **Multivariate Upper Barrier `Φ_P^i`, `KS_2` `(√(1/r) + √ε)²` Bound, & `Weaver '04` Paving (`Section 3`):**
   - Proves the multiaffine barrier monotonicity/convexity shift lemma (`Δ = 1 / (1 - ϕ)`),
     `mss15b_ks2_main_theorem`, and the `Weaver '04` paving reduction.
4. **Concrete Choice-Free `decide` Witnesses (`Section 4`):**
   - Verifies an explicit `ℚ^2` rank-1 isotropic frame `2`-partition (`ks2_rational_frame_partition_decide`)
     and an explicit trivariate mixed characteristic polynomial witness (`trivariate_mixed_charpoly_coeff_decide`).
-/

namespace PNP.MSS15KS2RealStableBarrierCore

open scoped BigOperators Matrix Polynomial

open PNP.MSS15RealStabilityFoundation

export PNP.MSS15RealStabilityFoundation (
  rankOneVec isHermitian_rankOneVec det_add_rankOne_linear
  real_splits_of_no_nonreal_roots real_splits_of_no_uhp_roots
  realStable_convex_maxRoot_selection realStable_convex_maxRoot_selection_weight
  realStable_fin_maxRoot_selection factor_root_pow specialize_zero_preserves_uhp_ball
  specialize_zero_preserves_uhp complex_inv_im_neg IsMvRealStable
  detSignedVecsPoly detSignedVecsPoly_uhp IsMultiaffinePoly IsUHPStableFamily
  detSignedVecsPoly_multiaffine eval_zero_uhp_of_multiaffine_ne_zero
  eval_zero_uhp_of_multiaffine oneSubPDeriv
  borcea_branden_one_sub_pderiv_preserves_stability applyOneSubPDerivs
  mixedCharPoly mixedCharPoly_real_rooted
)

/-! ## Section 3: Multivariate Barrier Shift `Φ_P^i`, `KS_2` Rank-1 Bound, & `Weaver '04` Paving -/

section BarrierShiftAndKS2

/-- Univariate logarithmic-derivative barrier `Φ_p(u) = p'(u) / p(u)`. -/
noncomputable def univariateBarrier (p : Polynomial ℝ) (u : ℝ) : ℝ :=
  (Polynomial.derivative p).eval u / p.eval u

-- Polynomial division + quotient-derivative identities for simple rational sums over `Finset ℝ`.
private theorem finset_inv_diff_poly (S : Finset ℝ) (c : ℝ → ℝ) :
    let P := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
    let R := ∑ r ∈ S, Polynomial.C (c r) * ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)
    (∀ x : ℝ, (∀ r ∈ S, x ≠ r) → R.eval x / P.eval x = ∑ r ∈ S, c r / (x - r)) ∧
    (∀ x : ℝ, (∀ r ∈ S, x ≠ r) →
      (Polynomial.derivative R * P - R * Polynomial.derivative P).eval x / (P.eval x) ^ 2 =
        - ∑ r ∈ S, c r / (x - r) ^ 2) := by
  classical
  induction S using Finset.induction with
  | empty =>
      refine ⟨fun x _ => by simp, fun x _ => by simp⟩
  | @insert a S ha ih =>
      obtain ⟨ih_val, ih_der⟩ := ih
      let P0 : Polynomial ℝ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
      let R0 : Polynomial ℝ := ∑ r ∈ S, Polynomial.C (c r) * ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)
      let P1 : Polynomial ℝ := ∏ r ∈ insert a S, (Polynomial.X - Polynomial.C r)
      let R1 : Polynomial ℝ :=
        ∑ r ∈ insert a S, Polynomial.C (c r) * ∏ s ∈ (insert a S).erase r, (Polynomial.X - Polynomial.C s)
      have hP1 : P1 = (Polynomial.X - Polynomial.C a) * P0 := by
        dsimp only [P1, P0]; rw [Finset.prod_insert ha]
      have hR1 : R1 = Polynomial.C (c a) * P0 + (Polynomial.X - Polynomial.C a) * R0 := by
        dsimp only [R1, P0, R0]
        rw [Finset.sum_insert ha, Finset.erase_insert ha]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hra : a ≠ r := fun h => ha (h.symm ▸ hr)
        have hae : a ∉ S.erase r := mt Finset.mem_of_mem_erase ha
        rw [Finset.erase_insert_of_ne hra, Finset.prod_insert hae, mul_left_comm]
      have hderiv : Polynomial.derivative R1 * P1 - R1 * Polynomial.derivative P1 =
          -(Polynomial.C (c a) * P0 ^ 2) +
            (Polynomial.X - Polynomial.C a) ^ 2 *
              (Polynomial.derivative R0 * P0 - R0 * Polynomial.derivative P0) := by
        rw [hP1, hR1]
        simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, one_mul]
        ring
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hxa : x - a ≠ 0 := sub_ne_zero.mpr (hx a (Finset.mem_insert_self a S))
        have hP0_ne : P0.eval x ≠ 0 := by
          dsimp only [P0]; rw [Polynomial.eval_prod]
          exact Finset.prod_ne_zero_iff.mpr fun r hr => by
            simp [sub_ne_zero.mpr (hx r (Finset.mem_insert_of_mem hr))]
        have ihv := ih_val x fun r hr => hx r (Finset.mem_insert_of_mem hr)
        change R0.eval x / P0.eval x = ∑ r ∈ S, c r / (x - r) at ihv
        change R1.eval x / P1.eval x = ∑ r ∈ insert a S, c r / (x - r)
        rw [hP1, hR1, Finset.sum_insert ha, ← ihv]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hxa, hP0_ne]
      · have hxa : x - a ≠ 0 := sub_ne_zero.mpr (hx a (Finset.mem_insert_self a S))
        have hP0_ne : P0.eval x ≠ 0 := by
          dsimp only [P0]; rw [Polynomial.eval_prod]
          exact Finset.prod_ne_zero_iff.mpr fun r hr => by
            simp [sub_ne_zero.mpr (hx r (Finset.mem_insert_of_mem hr))]
        have ihd := ih_der x fun r hr => hx r (Finset.mem_insert_of_mem hr)
        change (Polynomial.derivative R0 * P0 - R0 * Polynomial.derivative P0).eval x /
            (P0.eval x) ^ 2 = - ∑ r ∈ S, c r / (x - r) ^ 2 at ihd
        change (Polynomial.derivative R1 * P1 - R1 * Polynomial.derivative P1).eval x /
            (P1.eval x) ^ 2 = - ∑ r ∈ insert a S, c r / (x - r) ^ 2
        rw [hderiv, hP1, Finset.sum_insert ha, neg_add, ← ihd]
        simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hxa, hP0_ne]

-- Polynomial limit `(P(t * u)) / (t ^ k) -> P.leadingCoeff * u ^ k` as `t -> ∞`.
private theorem poly_tendsto_div_pow_atTop (p : Polynomial ℝ) (u : ℂ) (k : Nat) (hk : p.natDegree ≤ k) :
    Filter.Tendsto (fun t : ℝ =>
        (p.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) / (t : ℂ) ^ k)
      Filter.atTop
      (nhds (if p.natDegree = k then ((p.coeff k : ℝ) : ℂ) * u ^ k else 0)) := by
  have heq : ∀ᶠ t : ℝ in Filter.atTop,
      (p.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) / (t : ℂ) ^ k =
        ∑ i ∈ Finset.range (k + 1),
          ((p.coeff i : ℝ) : ℂ) * u ^ i * ((t : ℂ)⁻¹) ^ (k - i) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hdeg_map : (p.map (algebraMap ℝ ℂ)).natDegree < k + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hk)
    rw [Polynomial.eval_eq_sum_range' hdeg_map, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_map, Complex.coe_algebraMap, mul_pow]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hsplit : (t : ℂ) ^ k = (t : ℂ) ^ i * (t : ℂ) ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hik]
    rw [hsplit, ← mul_assoc (((p.coeff i : ℝ) : ℂ)),
      mul_comm (((p.coeff i : ℝ) : ℂ)) ((t : ℂ) ^ i), mul_assoc ((t : ℂ) ^ i),
      mul_div_mul_left _ _ (pow_ne_zero i ht_ne), div_eq_mul_inv, inv_pow]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      Filter.Tendsto (fun t : ℝ => ((p.coeff i : ℝ) : ℂ) * u ^ i * ((t : ℂ)⁻¹) ^ (k - i))
        Filter.atTop
        (nhds (if i = k then ((p.coeff k : ℝ) : ℂ) * u ^ k else 0)) := fun i hi => by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases he : i = k
    · subst he; simp
    · have hinv0 : Filter.Tendsto (fun t : ℝ => (t : ℂ)⁻¹) Filter.atTop (nhds 0) := by
        have hR : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
        have hC := (Complex.continuous_ofReal.continuousAt.tendsto).comp hR
        simpa [Function.comp_def] using hC
      have hpow0 : Filter.Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) ^ (k - i)) Filter.atTop (nhds 0) := by
        simpa [zero_pow (by omega : k - i ≠ 0)] using hinv0.pow (k - i)
      simpa [he] using tendsto_const_nhds.mul hpow0
  have hsum := tendsto_finsetSum (Finset.range (k + 1)) hterm
  rw [Finset.sum_ite_eq' (Finset.range (k + 1)) k] at hsum
  have hsum' : Filter.Tendsto (fun b : ℝ =>
      ∑ c ∈ Finset.range (k + 1), ((p.coeff c : ℝ) : ℂ) * u ^ c * ((b : ℂ)⁻¹) ^ (k - c))
      Filter.atTop (nhds (((p.coeff k : ℝ) : ℂ) * u ^ k)) := by
    simpa [Finset.mem_range.mpr (Nat.lt_succ_self k)] using hsum
  refine Filter.Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
  by_cases hpk : p.natDegree = k
  · simp only [hpk, ↓reduceIte]; exact hsum'
  · have hlt : k > p.natDegree := lt_of_le_of_ne hk hpk
    have hc0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    simp only [hc0, Complex.ofReal_zero, zero_mul] at hsum'
    simp only [hpk, ↓reduceIte]; exact hsum'

-- For `p : ℝ[X]` with `Im((B w / A w).eval) ≤ 0` for all `0 < w.im`, `B / A` is linear with nonpositive slope.
private theorem pick_div_linear (A B : Polynomial ℝ) (hA0 : A ≠ 0)
    (huhp : ∀ w : ℂ, 0 < w.im →
      ((B.map (algebraMap ℝ ℂ)).eval w / (A.map (algebraMap ℝ ℂ)).eval w).im ≤ 0) :
    (B / A).natDegree ≤ 1 ∧ (B / A).coeff 1 ≤ 0 := by
  let Q : Polynomial ℝ := B / A
  let R : Polynomial ℝ := B % A
  have hdiv : A * Q + R = B := EuclideanDomain.div_add_mod B A
  have hR_deg : R = 0 ∨ R.natDegree < A.natDegree := by
    by_cases hR0 : R = 0
    · exact Or.inl hR0
    · right
      have hd := Polynomial.degree_mod_lt B hA0
      rwa [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hA0,
        Nat.cast_lt] at hd
  have him_Q_dir : ∀ (u : ℂ), 0 < u.im → ∀ (k : Nat), 1 ≤ k → Q.natDegree ≤ k →
      (((Q.coeff k : ℝ) : ℂ) * u ^ k).im ≤ 0 := by
    intro u hu k hk1 hQk
    let dA := A.natDegree
    have hAt : Filter.Tendsto (fun t : ℝ =>
        (A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) / (t : ℂ) ^ dA)
        Filter.atTop (nhds (((A.coeff dA : ℝ) : ℂ) * u ^ dA)) := by
      have hAt' := poly_tendsto_div_pow_atTop A u dA le_rfl
      simp only [dA, ↓reduceIte] at hAt'
      exact hAt'
    have hRt : Filter.Tendsto (fun t : ℝ =>
        (R.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) / (t : ℂ) ^ (dA + k))
        Filter.atTop (nhds 0) := by
      rcases hR_deg with hR0 | hRlt
      · simp [hR0]
      · have hle : R.natDegree ≤ dA + k := by dsimp only [dA]; omega
        have hne : R.natDegree ≠ dA + k := by dsimp only [dA]; omega
        simpa [hne] using poly_tendsto_div_pow_atTop R u (dA + k) hle
    have hQt : Filter.Tendsto (fun t : ℝ =>
        (Q.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) / (t : ℂ) ^ k)
        Filter.atTop (nhds (if Q.natDegree = k then ((Q.coeff k : ℝ) : ℂ) * u ^ k else 0)) :=
      poly_tendsto_div_pow_atTop Q u k hQk
    have hAle : ∀ᶠ t : ℝ in Filter.atTop, (A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) ≠ 0 := by
      have hAlc : ((A.coeff dA : ℝ) : ℂ) * u ^ dA ≠ 0 := by
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA0)) ?_
        exact pow_ne_zero dA (fun hu0 => by rw [hu0, Complex.zero_im] at hu; exact lt_irrefl _ hu)
      filter_upwards [hAt.eventually_ne hAlc, Filter.eventually_gt_atTop (0 : ℝ)] with t ht htp
      intro h0
      apply ht
      simp [h0]
    have hRat0 : Filter.Tendsto (fun t : ℝ =>
        (R.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) /
          ((A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) * (t : ℂ) ^ k))
        Filter.atTop (nhds 0) := by
      have hdiv_t : ∀ᶠ t : ℝ in Filter.atTop,
          (R.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) /
            ((A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) * (t : ℂ) ^ k) =
          ((R.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) / (t : ℂ) ^ (dA + k)) /
            ((A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) / (t : ℂ) ^ dA) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
        rw [pow_add]
        field_simp [ht_ne]
      have hAlc : ((A.coeff dA : ℝ) : ℂ) * u ^ dA ≠ 0 := by
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA0)) ?_
        exact pow_ne_zero dA (fun hu0 => by rw [hu0, Complex.zero_im] at hu; exact lt_irrefl _ hu)
      simpa [zero_div] using Filter.Tendsto.congr' (hdiv_t.mono fun _ h => h.symm) (hRt.div hAt hAlc)
    have hTot : Filter.Tendsto (fun t : ℝ =>
        ((B.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) /
          (A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u)) / (t : ℂ) ^ k)
        Filter.atTop
        (nhds (if Q.natDegree = k then ((Q.coeff k : ℝ) : ℂ) * u ^ k else 0)) := by
      have hsplit : ∀ᶠ t : ℝ in Filter.atTop,
          ((B.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) /
            (A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u)) / (t : ℂ) ^ k =
          (Q.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) / (t : ℂ) ^ k +
            (R.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) /
              ((A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) * (t : ℂ) ^ k) := by
        filter_upwards [hAle, Filter.eventually_gt_atTop (0 : ℝ)] with t hAn ht
        have hB : (B.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) =
            (A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) *
              (Q.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) +
            (R.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) := by
          rw [← hdiv]; simp [Polynomial.map_add, Polynomial.map_mul]
        rw [hB]
        field_simp [hAn]
      simpa [add_zero] using Filter.Tendsto.congr' (hsplit.mono fun _ h => h.symm) (hQt.add hRat0)
    have him_ev : ∀ᶠ t : ℝ in Filter.atTop,
        (((B.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u) /
          (A.map (algebraMap ℝ ℂ)).eval ((t : ℂ) * u)) / (t : ℂ) ^ k).im ≤ 0 := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hpow_re : ((t : ℂ) ^ k) = ((t ^ k : ℝ) : ℂ) := by push_cast; rfl
      have hw_im : 0 < ((t : ℂ) * u).im := by
        simp [Complex.mul_im]; exact mul_pos ht hu
      have hh := huhp ((t : ℂ) * u) hw_im
      rw [hpow_re, Complex.div_ofReal_im]
      exact div_nonpos_of_nonpos_of_nonneg hh (by positivity)
    have hlim_im := le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hTot) him_ev
    by_cases hqk : Q.natDegree = k
    · simpa [hqk] using hlim_im
    · have hc0 : Q.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hQk hqk)
      simp [hc0]
  have hQ_le1 : Q.natDegree ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ Q.natDegree := by omega
    let k := Q.natDegree
    let u₁ : ℂ := Complex.exp (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
    let u₂ : ℂ := Complex.exp (((3 * Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
    have hu₁_im : 0 < u₁.im := by
      dsimp only [u₁]
      rw [Complex.exp_ofReal_mul_I_im]
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
      exact div_lt_self Real.pi_pos (by linarith)
    have hu₂_im : 0 < u₂.im := by
      dsimp only [u₂]
      rw [Complex.exp_ofReal_mul_I_im]
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
      have hpi : 0 < Real.pi := Real.pi_pos
      have : 3 * Real.pi / (2 * (k : ℝ)) ≤ 3 * Real.pi / 4 := by
        gcongr; linarith
      linarith
    have hu₁_pow : u₁ ^ k = Complex.I := by
      dsimp only [u₁]
      rw [← Complex.exp_nat_mul]
      have heq : (k : ℂ) * (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (Real.pi : ℂ) / 2 * Complex.I := by
        have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        push_cast; field_simp [hk0]
      rw [heq, Complex.exp_pi_div_two_mul_I]
    have hu₂_pow : u₂ ^ k = -Complex.I := by
      dsimp only [u₂]
      rw [← Complex.exp_nat_mul]
      have heq : (k : ℂ) * (((3 * Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by
        have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        push_cast; field_simp [hk0]; ring
      rw [heq, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
    have hi1 := him_Q_dir u₁ hu₁_im k (by omega) le_rfl
    have hi2 := him_Q_dir u₂ hu₂_im k (by omega) le_rfl
    rw [hu₁_pow] at hi1; rw [hu₂_pow] at hi2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero, Complex.neg_im, mul_neg] at hi1 hi2
    have hlc0 : Q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hQ0; rw [hQ0, Polynomial.natDegree_zero] at h2; omega)
    exact hlc0 (by linarith)
  refine ⟨hQ_le1, ?_⟩
  have h1 := him_Q_dir Complex.I (by simp) 1 le_rfl hQ_le1
  simpa using h1

-- Roots of a split real polynomial embedded in `ℂ` all have zero imaginary part.
private theorem map_real_splits_roots_im_zero {p : Polynomial ℝ} (hp0 : p ≠ 0) (hsp : p.Splits)
    {r : ℂ} (hr : r ∈ (p.map (algebraMap ℝ ℂ)).roots) : r.im = 0 := by
  have h0 := Polynomial.isRoot_of_mem_roots hr
  have hp_map : p.map (algebraMap ℝ ℂ) = Polynomial.C (p.leadingCoeff : ℂ) *
      ((p.roots.map (algebraMap ℝ ℂ)).map fun a : ℂ => Polynomial.X - Polynomial.C a).prod := by
    conv_lhs => rw [hsp.eq_prod_roots]
    simp [Polynomial.map_mul, Polynomial.map_multiset_prod, Multiset.map_map]
  rw [Polynomial.IsRoot, hp_map, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod] at h0
  rcases mul_eq_zero.mp h0 with hlc0 | hprod0
  · exact absurd hlc0 (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0))
  · rw [Multiset.prod_eq_zero_iff] at hprod0
    simp only [Multiset.mem_map] at hprod0
    rcases hprod0 with ⟨_, ⟨a, ⟨a₁, _, rfl⟩, rfl⟩, hev⟩
    have ha : r - (a₁ : ℂ) = 0 := by
      simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hev
    rw [sub_eq_zero.mp ha]
    simp only [Complex.ofReal_im]

-- A nonzero split real polynomial has no roots in the open upper half-plane.
private theorem real_splits_no_uhp_roots (p : Polynomial ℝ) (hp0 : p ≠ 0) (hsp : p.Splits) :
    ∀ w : ℂ, 0 < w.im → (p.map (algebraMap ℝ ℂ)).eval w ≠ 0 :=
  fun _ hw h0 => absurd
    (map_real_splits_roots_im_zero hp0 hsp ((Polynomial.mem_roots (Polynomial.map_ne_zero hp0)).mpr h0))
    (ne_of_gt hw)

-- Pick/Herglotz rational function `B/A` has only simple poles at roots of `A/gcd(A,R)` with positive residues.
private theorem pick_simple_poles_and_residues (A B : Polynomial ℝ) (hA0 : A ≠ 0)
    (hAsplits : A.Splits)
    (huhp : ∀ w : ℂ, 0 < w.im →
      ((B.map (algebraMap ℝ ℂ)).eval w / (A.map (algebraMap ℝ ℂ)).eval w).im ≤ 0) :
    let g : Polynomial ℝ := EuclideanDomain.gcd A (B % A)
    let d₁ : Polynomial ℝ := A / g
    let d₂ : Polynomial ℝ := (B % A) / g
    d₁ ≠ 0 ∧ d₁.Splits ∧
    (∀ r ∈ d₁.roots, d₂.eval r ≠ 0 ∧ d₁.roots.count r = 1) ∧
    (∀ r : ℝ, ∀ _ : r ∈ d₁.roots,
      ∃ h : Polynomial ℝ, d₁ = (Polynomial.X - Polynomial.C r) * h ∧
        h.eval r ≠ 0 ∧ 0 < d₂.eval r / h.eval r) := by
  intro g d₁ d₂
  have hg_dvd_A : g ∣ A := EuclideanDomain.gcd_dvd_left A (B % A)
  have hg_dvd_R : g ∣ (B % A) := EuclideanDomain.gcd_dvd_right A (B % A)
  have hg0 : g ≠ 0 := fun h => hA0 (zero_dvd_iff.mp (h ▸ hg_dvd_A))
  have hA_eq : g * d₁ = A := EuclideanDomain.mul_div_cancel' hg0 hg_dvd_A
  have hR_eq : g * d₂ = B % A := EuclideanDomain.mul_div_cancel' hg0 hg_dvd_R
  have hd₁0 : d₁ ≠ 0 := fun h => hA0 (by rw [← hA_eq, h, mul_zero])
  have hd₁_splits : d₁.Splits := Polynomial.Splits.of_dvd hAsplits hA0 ⟨g, by rw [← hA_eq, mul_comm]⟩
  have hbez : d₁ * EuclideanDomain.gcdA A (B % A) +
      d₂ * EuclideanDomain.gcdB A (B % A) = 1 := by
    have hb := EuclideanDomain.gcd_eq_gcd_ab A (B % A)
    have hmul : g * (d₁ * EuclideanDomain.gcdA A (B % A) +
        d₂ * EuclideanDomain.gcdB A (B % A)) = g * 1 := by
      calc
        g * (d₁ * EuclideanDomain.gcdA A (B % A) + d₂ * EuclideanDomain.gcdB A (B % A))
            = (g * d₁) * EuclideanDomain.gcdA A (B % A) +
                (g * d₂) * EuclideanDomain.gcdB A (B % A) := by ring
        _ = A * EuclideanDomain.gcdA A (B % A) +
              (B % A) * EuclideanDomain.gcdB A (B % A) := by rw [hA_eq, hR_eq]
        _ = g := hb.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg0 hmul
  have hd₂_ne : ∀ r ∈ d₁.roots, d₂.eval r ≠ 0 := fun r hr h2 => by
    have h1 : d₁.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
    have hev := congrArg (Polynomial.eval r) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, h1, h2, zero_mul, add_zero,
      Polynomial.eval_one] at hev
    norm_num at hev
  have hAw_ne : ∀ w : ℂ, 0 < w.im → (A.map (algebraMap ℝ ℂ)).eval w ≠ 0 :=
    real_splits_no_uhp_roots A hA0 hAsplits
  have hB_div_A_eq : ∀ w : ℂ, 0 < w.im →
      (B.map (algebraMap ℝ ℂ)).eval w / (A.map (algebraMap ℝ ℂ)).eval w =
        ((B / A).map (algebraMap ℝ ℂ)).eval w +
          (d₂.map (algebraMap ℝ ℂ)).eval w / (d₁.map (algebraMap ℝ ℂ)).eval w := by
    intro w hw
    have hAw := hAw_ne w hw
    have hgw_ne : (g.map (algebraMap ℝ ℂ)).eval w ≠ 0 := fun hg => hAw (by
      rw [← hA_eq, Polynomial.map_mul, Polynomial.eval_mul, hg, zero_mul])
    have hd1w_ne : (d₁.map (algebraMap ℝ ℂ)).eval w ≠ 0 := fun hd => hAw (by
      rw [← hA_eq, Polynomial.map_mul, Polynomial.eval_mul, hd, mul_zero])
    have hB := EuclideanDomain.div_add_mod B A
    have hB_ev : (B.map (algebraMap ℝ ℂ)).eval w =
        (A.map (algebraMap ℝ ℂ)).eval w * ((B / A).map (algebraMap ℝ ℂ)).eval w +
          ((B % A).map (algebraMap ℝ ℂ)).eval w := by
      conv_lhs => rw [← hB]
      simp [Polynomial.map_add, Polynomial.map_mul]
    have hR_ev : ((B % A).map (algebraMap ℝ ℂ)).eval w =
        (g.map (algebraMap ℝ ℂ)).eval w * (d₂.map (algebraMap ℝ ℂ)).eval w := by
      rw [← hR_eq, Polynomial.map_mul, Polynomial.eval_mul]
    have hA_ev : (A.map (algebraMap ℝ ℂ)).eval w =
        (g.map (algebraMap ℝ ℂ)).eval w * (d₁.map (algebraMap ℝ ℂ)).eval w := by
      rw [← hA_eq, Polynomial.map_mul, Polynomial.eval_mul]
    rw [hB_ev, hR_ev, hA_ev]
    field_simp [hgw_ne, hd1w_ne]
  have hlim_dir : ∀ (r : ℝ) (_ : r ∈ d₁.roots) (k : Nat) (h : Polynomial ℝ),
      1 ≤ k → d₁ = (Polynomial.X - Polynomial.C r) ^ k * h → h.eval r ≠ 0 →
      ∀ u : ℂ, 0 < u.im →
        (((d₂.eval r / h.eval r : ℝ) : ℂ) / u ^ k).im ≤ 0 := by
    intro r _ k h hk1 hd_eq hh_ne u hu_im
    let Q := B / A
    let φ : ℝ → ℂ := fun ε => (ε : ℂ) ^ k *
      ((B.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) /
        (A.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u))
    have h_eq : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        φ ε = (ε : ℂ) ^ k * (Q.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) +
          (d₂.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) /
            (u ^ k * (h.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u)) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hw_im : 0 < ((r : ℂ) + (ε : ℂ) * u).im := by
        simp [Complex.mul_im]; exact mul_pos hε hu_im
      rw [show φ ε = (ε : ℂ) ^ k * _ from rfl, hB_div_A_eq _ hw_im, mul_add]
      congr 1
      have hd₁_ev : (d₁.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) =
          (ε : ℂ) ^ k * (u ^ k * (h.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u)) := by
        rw [hd_eq]; simp [Polynomial.map_pow, Polynomial.map_mul, mul_pow]; ring
      have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hε)
      have hu_ne : u ≠ 0 := fun hu0 => by rw [hu0, Complex.zero_im] at hu_im; exact lt_irrefl _ hu_im
      have hh_w_ne : (h.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) ≠ 0 := by
        intro hh0
        have hd0 : (d₁.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) = 0 := by
          rw [hd₁_ev, hh0, mul_zero, mul_zero]
        have hAw0 : (A.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) = 0 := by
          rw [← hA_eq, Polynomial.map_mul, Polynomial.eval_mul, hd0, mul_zero]
        exact hAw_ne _ hw_im hAw0
      rw [hd₁_ev]
      field_simp [hε_ne, pow_ne_zero k hu_ne, hh_w_ne]
    have hcont_rhs : ContinuousAt (fun ε : ℝ =>
        (ε : ℂ) ^ k * (Q.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) +
          (d₂.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) /
            (u ^ k * (h.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u))) 0 := by
      have hcz : Continuous (fun ε : ℝ => (r : ℂ) + (ε : ℂ) * u) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine ((Complex.continuous_ofReal.pow k).continuousAt.mul
        ((Q.map (algebraMap ℝ ℂ)).continuous.comp hcz).continuousAt).add ?_
      refine (((d₂.map (algebraMap ℝ ℂ)).continuous.comp hcz).continuousAt).div
        (ContinuousAt.mul continuousAt_const
          (((h.map (algebraMap ℝ ℂ)).continuous.comp hcz).continuousAt)) ?_
      have hu_ne : u ≠ 0 := fun hu0 => by rw [hu0, Complex.zero_im] at hu_im; exact lt_irrefl _ hu_im
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hh_ev : (h.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((h.eval r : ℝ) : ℂ) := by
        simpa [Complex.coe_algebraMap, Polynomial.eval_map] using
          (Polynomial.hom_eval₂ h (RingHom.id ℝ) (algebraMap ℝ ℂ) r).symm
      rw [hh_ev]
      exact mul_ne_zero (pow_ne_zero k hu_ne) (Complex.ofReal_ne_zero.mpr hh_ne)
    have htend : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((d₂.eval r / h.eval r : ℝ) : ℂ) / u ^ k)) := by
      refine Filter.Tendsto.congr' (h_eq.mono fun _ h => h.symm) ?_
      have hh_ev' : (h.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((h.eval r : ℝ) : ℂ) := by
        simpa [Complex.coe_algebraMap, Polynomial.eval_map] using
          (Polynomial.hom_eval₂ h (RingHom.id ℝ) (algebraMap ℝ ℂ) r).symm
      have hd₂_ev : (d₂.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((d₂.eval r : ℝ) : ℂ) := by
        simpa [Complex.coe_algebraMap, Polynomial.eval_map] using
          (Polynomial.hom_eval₂ d₂ (RingHom.id ℝ) (algebraMap ℝ ℂ) r).symm
      have hlim0 : ((0 : ℂ) ^ k * (Q.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (0 : ℂ) * u) +
          (d₂.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (0 : ℂ) * u) /
            (u ^ k * (h.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (0 : ℂ) * u))) =
          (((d₂.eval r / h.eval r : ℝ) : ℂ) / u ^ k) := by
        rw [zero_pow (by omega : k ≠ 0), zero_mul, zero_mul, add_zero, zero_add, hd₂_ev, hh_ev',
          Complex.ofReal_div, div_div, mul_comm (↑(h.eval r)) (u ^ k)]
      have ht := hcont_rhs.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hlim0' : (fun ε : ℝ =>
          (ε : ℂ) ^ k * (Q.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) +
            (d₂.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u) /
              (u ^ k * (h.map (algebraMap ℝ ℂ)).eval ((r : ℂ) + (ε : ℂ) * u))) 0 =
          (((d₂.eval r / h.eval r : ℝ) : ℂ) / u ^ k) := by
        simpa [Complex.ofReal_zero] using hlim0
      rwa [← hlim0']
    have him_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), (φ ε).im ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hw_im : 0 < ((r : ℂ) + (ε : ℂ) * u).im := by
        simp [Complex.mul_im]; exact mul_pos hε hu_im
      have hpow_re : ((ε : ℂ) ^ k) = ((ε ^ k : ℝ) : ℂ) := by push_cast; rfl
      have hh := huhp ((r : ℂ) + (ε : ℂ) * u) hw_im
      dsimp only [φ]
      rw [hpow_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (le_of_lt hε) k) hh
    exact le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp htend) him_ev
  have hdivI : ∀ x : ℂ, x / Complex.I = -x * Complex.I := fun x => by
    rw [div_eq_iff Complex.I_ne_zero]; ring_nf; simp
  have hmult1 : ∀ r ∈ d₁.roots, ∃ h : Polynomial ℝ,
      d₁ = (Polynomial.X - Polynomial.C r) * h ∧ h.eval r ≠ 0 ∧ 0 < d₂.eval r / h.eval r := by
    intro r hr
    obtain ⟨k, h, hk1, hd_eq, hh_ne⟩ := factor_root_pow hd₁0 (Polynomial.isRoot_of_mem_roots hr)
    have hk_eq1 : k = 1 := by
      by_contra hne1
      have h2 : 2 ≤ k := by omega
      let u₁ : ℂ := Complex.exp (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
      let u₂ : ℂ := Complex.exp (((3 * Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)
      have hu₁_im : 0 < u₁.im := by
        dsimp only [u₁]; rw [Complex.exp_ofReal_mul_I_im]
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
        exact div_lt_self Real.pi_pos (by linarith)
      have hu₂_im : 0 < u₂.im := by
        dsimp only [u₂]; rw [Complex.exp_ofReal_mul_I_im]
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
        have hpi : 0 < Real.pi := Real.pi_pos
        have : 3 * Real.pi / (2 * (k : ℝ)) ≤ 3 * Real.pi / 4 := by gcongr; linarith
        linarith
      have hu₁_pow : u₁ ^ k = Complex.I := by
        dsimp only [u₁]; rw [← Complex.exp_nat_mul]
        have heq : (k : ℂ) * (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
            (Real.pi : ℂ) / 2 * Complex.I := by
          have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          push_cast; field_simp [hk0]
        rw [heq, Complex.exp_pi_div_two_mul_I]
      have hu₂_pow : u₂ ^ k = -Complex.I := by
        dsimp only [u₂]; rw [← Complex.exp_nat_mul]
        have heq : (k : ℂ) * (((3 * Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
            (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by
          have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          push_cast; field_simp [hk0]; ring
        rw [heq, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
      have hi1 := hlim_dir r hr k h hk1 hd_eq hh_ne u₁ hu₁_im
      have hi2 := hlim_dir r hr k h hk1 hd_eq hh_ne u₂ hu₂_im
      rw [hu₁_pow, hdivI, neg_mul] at hi1
      rw [hu₂_pow, div_neg, hdivI, neg_mul, neg_neg] at hi2
      simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at hi1 hi2
      have hc0 : d₂.eval r / h.eval r ≠ 0 := div_ne_zero (hd₂_ne r hr) hh_ne
      exact hc0 (by linarith)
    subst hk_eq1
    refine ⟨h, by simpa using hd_eq, hh_ne, ?_⟩
    have hi := hlim_dir r hr 1 h le_rfl hd_eq hh_ne Complex.I (by simp)
    rw [pow_one, hdivI, neg_mul] at hi
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at hi
    exact lt_of_le_of_ne (by linarith) (Ne.symm (div_ne_zero (hd₂_ne r hr) hh_ne))
  refine ⟨hd₁0, hd₁_splits, fun r hr => ⟨hd₂_ne r hr, ?_⟩, hmult1⟩
  obtain ⟨h, hd_eq, hh_ne, _⟩ := hmult1 r hr
  have hh0 : h ≠ 0 := fun h0 => hh_ne (by simp [h0])
  rw [hd_eq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hh0),
    Multiset.count_add, Polynomial.roots_X_sub_C, Multiset.count_singleton]
  simp only [↓reduceIte]
  have hnot : r ∉ h.roots := fun hm => hh_ne (Polynomial.isRoot_of_mem_roots hm)
  rw [Multiset.count_eq_zero.mpr hnot, add_zero]

/-- **Partial Fractions for Pick Rational Functions with Negative Real Poles (`pick_lagrange_expansion`):**
If `A.Splits`, all roots of `A` are negative (`< 0`), and `Im(B(w)/A(w)) ≤ 0` on UHP, then
`B / A` expands on `[0, ∞)` as `q₀ + q₁ x + ∑ r ∈ S, c_r / (x - r)` with `q₁ ≤ 0`, `r < 0`,
`0 < c_r`, and quotient derivative `(B' A - B A') / A^2 = q₁ - ∑ r ∈ S, c_r / (x - r)^2`. -/
theorem pick_lagrange_expansion (A B : Polynomial ℝ) (hA0 : A ≠ 0)
    (hAsplits : A.Splits) (hA_neg : ∀ r ∈ A.roots, r < 0)
    (huhp : ∀ w : ℂ, 0 < w.im →
      ((B.map (algebraMap ℝ ℂ)).eval w / (A.map (algebraMap ℝ ℂ)).eval w).im ≤ 0) :
    ∃ (q₀ q₁ : ℝ) (S : Finset ℝ) (c : ℝ → ℝ),
      q₁ ≤ 0 ∧ (∀ r ∈ S, r < 0 ∧ 0 < c r) ∧
      (∀ x : ℝ, 0 ≤ x →
        B.eval x / A.eval x = q₀ + q₁ * x + ∑ r ∈ S, c r / (x - r)) ∧
      (∀ x : ℝ, 0 ≤ x →
        (Polynomial.derivative B * A - B * Polynomial.derivative A).eval x / (A.eval x) ^ 2 =
          q₁ - ∑ r ∈ S, c r / (x - r) ^ 2) := by
  classical
  let Q := B / A
  let R := B % A
  let g := EuclideanDomain.gcd A R
  let d₁ := A / g
  let d₂ := R / g
  obtain ⟨hQ_le1, hQ_c1⟩ := pick_div_linear A B hA0 huhp
  obtain ⟨hd₁0, hd₁_splits, hd₁_spec, hmult1⟩ := pick_simple_poles_and_residues A B hA0 hAsplits huhp
  have hg_dvd_A : g ∣ A := EuclideanDomain.gcd_dvd_left A R
  have hg_dvd_R : g ∣ R := EuclideanDomain.gcd_dvd_right A R
  have hg0 : g ≠ 0 := fun h => hA0 (zero_dvd_iff.mp (h ▸ hg_dvd_A))
  have hA_eq : g * d₁ = A := EuclideanDomain.mul_div_cancel' hg0 hg_dvd_A
  have hR_eq : g * d₂ = R := EuclideanDomain.mul_div_cancel' hg0 hg_dvd_R
  let S : Finset ℝ := d₁.roots.toFinset
  have hnodup : d₁.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r => by
    by_cases hr : r ∈ d₁.roots
    · exact (hd₁_spec r hr).2.le
    · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le 1
  have hroots_val : d₁.roots = S.val := by
    change d₁.roots = d₁.roots.toFinset.val
    exact (Multiset.dedup_eq_self.mpr hnodup).symm
  let P : Polynomial ℝ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hd₁_prod : d₁ = Polynomial.C d₁.leadingCoeff * P := by
    have hsp := hd₁_splits.eq_prod_roots
    rw [hroots_val] at hsp
    simpa [P, Finset.prod_val] using hsp
  have hlc_ne : d₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hd₁0
  let c : ℝ → ℝ := fun r =>
    if hr : r ∈ d₁.roots then
      let h := (hmult1 r hr).choose
      d₂.eval r / h.eval r
    else 0
  have hc_pos : ∀ r ∈ S, r < 0 ∧ 0 < c r := fun r hr => by
    have hr' : r ∈ d₁.roots := Multiset.mem_toFinset.mp hr
    have hmemA : r ∈ A.roots := by
      rw [← hA_eq, Polynomial.roots_mul (mul_ne_zero hg0 hd₁0)]
      exact Multiset.mem_add.mpr (Or.inr hr')
    refine ⟨hA_neg r hmemA, ?_⟩
    change 0 < if hr'' : r ∈ d₁.roots then _ else 0
    split_ifs
    exact (hmult1 r hr').choose_spec.2.2
  let R₀ : Polynomial ℝ := ∑ r ∈ S, Polynomial.C (c r) * ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)
  have hd₂_eq : d₂ = Polynomial.C d₁.leadingCoeff * R₀ := by
    by_cases hS : S = ∅
    · have hd₁_deg0 : d₁.natDegree = 0 := by
        have := hd₁_splits.natDegree_eq_card_roots
        rw [this, hroots_val, hS]; rfl
      have hR_zero : R = 0 := by
        by_cases hR0 : R = 0
        · exact hR0
        · have hA_deg : A.natDegree = g.natDegree := by
            rw [← hA_eq, Polynomial.natDegree_mul hg0 hd₁0, hd₁_deg0, add_zero]
          have hR_lt := Polynomial.degree_mod_lt B hA0
          rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hA0, Nat.cast_lt] at hR_lt
          have hR_deg := congrArg Polynomial.natDegree hR_eq
          have hd₂0 : d₂ ≠ 0 := fun h => hR0 (by rw [← hR_eq, h, mul_zero])
          rw [Polynomial.natDegree_mul hg0 hd₂0] at hR_deg
          omega
      have hd₂0 : d₂ = 0 := mul_left_cancel₀ hg0 (by rw [hR_eq, hR_zero, mul_zero])
      have hR₀0 : R₀ = 0 := by simp [R₀, hS]
      rw [hd₂0, hR₀0, mul_zero]
    · have hR_ne : R ≠ 0 := fun h => by
        have hd₂0 : d₂ = 0 := mul_left_cancel₀ hg0 (by rw [hR_eq, h, mul_zero])
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hd₂_ev : d₂.eval r = 0 := by rw [hd₂0, Polynomial.eval_zero]
        exact (hd₁_spec r (Multiset.mem_toFinset.mp hr)).1 hd₂_ev
      have hd₂_ne0 : d₂ ≠ 0 := fun h => hR_ne (by rw [← hR_eq, h, mul_zero])
      have hd₂_lt_d₁ : d₂.natDegree < d₁.natDegree := by
        have hlt := Polynomial.degree_mod_lt B hA0
        change R.degree < A.degree at hlt
        rw [Polynomial.degree_eq_natDegree hR_ne, Polynomial.degree_eq_natDegree hA0, Nat.cast_lt] at hlt
        have h1 : A.natDegree = g.natDegree + d₁.natDegree := by
          calc
            A.natDegree = (g * d₁).natDegree := by rw [hA_eq]
            _ = g.natDegree + d₁.natDegree := Polynomial.natDegree_mul hg0 hd₁0
        have h2 : R.natDegree = g.natDegree + d₂.natDegree := by
          calc
            R.natDegree = (g * d₂).natDegree := by rw [hR_eq]
            _ = g.natDegree + d₂.natDegree := Polynomial.natDegree_mul hg0 hd₂_ne0
        omega
      have hd₁_card : d₁.natDegree = S.card := by
        rw [hd₁_splits.natDegree_eq_card_roots, hroots_val, Finset.card_val]
      let diff : Polynomial ℝ := d₂ - Polynomial.C d₁.leadingCoeff * R₀
      have hdiff_deg : diff.natDegree < S.card := by
        have hR₀_le : R₀.natDegree ≤ S.card - 1 := by
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun r hr => ?_)
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          have hcard : (S.erase r).card = S.card - 1 := Finset.card_erase_of_mem hr
          have hprod_deg : (∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)).natDegree ≤ S.card - 1 := by
            refine le_trans (Polynomial.natDegree_prod_le _ _) (le_of_eq ?_)
            calc
              ∑ s ∈ S.erase r, (Polynomial.X - Polynomial.C s).natDegree
                  = ∑ _ ∈ S.erase r, 1 := Finset.sum_congr rfl fun s _ => Polynomial.natDegree_X_sub_C s
              _ = S.card - 1 := by simp [hcard]
          exact hprod_deg
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
        · rwa [← hd₁_card]
        · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
      have hdiff_roots : ∀ r ∈ S, diff.eval r = 0 := fun r hr => by
        have hr' : r ∈ d₁.roots := Multiset.mem_toFinset.mp hr
        let h := (hmult1 r hr').choose
        have hspec := (hmult1 r hr').choose_spec
        have hh_eq : h = Polynomial.C d₁.leadingCoeff * ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s) := by
          have hmul : (Polynomial.X - Polynomial.C r) * h =
              (Polynomial.X - Polynomial.C r) *
                (Polynomial.C d₁.leadingCoeff * ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)) := by
            calc
              (Polynomial.X - Polynomial.C r) * h = d₁ := hspec.1.symm
              _ = Polynomial.C d₁.leadingCoeff * P := hd₁_prod
              _ = Polynomial.C d₁.leadingCoeff * ((Polynomial.X - Polynomial.C r) *
                    ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)) := by
                  dsimp only [P]; rw [← Finset.mul_prod_erase S (fun x => Polynomial.X - Polynomial.C x) hr]
              _ = (Polynomial.X - Polynomial.C r) *
                    (Polynomial.C d₁.leadingCoeff * ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)) := by
                  ring
          exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r) hmul
        have hR₀_r : R₀.eval r = c r * ∏ s ∈ S.erase r, (r - s) := by
          dsimp only [R₀]
          rw [Polynomial.eval_finsetSum]
          have hsingle : ∀ a ∈ S,
              (Polynomial.C (c a) * ∏ s ∈ S.erase a, (Polynomial.X - Polynomial.C s)).eval r =
                if a = r then c r * ∏ s ∈ S.erase r, (r - s) else 0 := fun a ha => by
            by_cases har : a = r
            · subst har; simp [Polynomial.eval_prod]
            · split_ifs
              rw [Polynomial.eval_mul, Polynomial.eval_prod]
              have h0 : ∏ s ∈ S.erase a, (Polynomial.X - Polynomial.C s).eval r = 0 :=
                Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm har, hr⟩) (by simp)
              rw [h0, mul_zero]
          rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
          split_ifs; rfl
        have hhr_val : h.eval r = d₁.leadingCoeff * ∏ s ∈ S.erase r, (r - s) := by
          rw [hh_eq]; simp [Polynomial.eval_prod]
        dsimp only [diff]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hR₀_r]
        have hcr : c r = d₂.eval r / h.eval r := by
          change (if hr'' : r ∈ d₁.roots then _ else 0) = _
          split_ifs; rfl
        have hcancel : d₁.leadingCoeff * (d₂.eval r / h.eval r * ∏ s ∈ S.erase r, (r - s)) =
            d₂.eval r := by
          have heq_p : d₁.leadingCoeff * (d₂.eval r / h.eval r * ∏ s ∈ S.erase r, (r - s)) =
              (d₂.eval r / h.eval r) * (d₁.leadingCoeff * ∏ s ∈ S.erase r, (r - s)) := by ring
          rw [heq_p, ← hhr_val, div_mul_cancel₀ _ hspec.2.1]
        rw [hcr, hcancel, sub_self]
      have hdiff0 : diff = 0 := by
        by_contra hd0
        have hsub : S ⊆ diff.roots.toFinset := fun r hr =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd0).mpr (hdiff_roots r hr))
        have hcard_le : S.card ≤ diff.roots.toFinset.card := Finset.card_le_card hsub
        have hle_roots : diff.roots.toFinset.card ≤ diff.roots.card :=
          Multiset.toFinset_card_le diff.roots
        have hle_deg : diff.roots.card ≤ diff.natDegree := Polynomial.card_roots' diff
        omega
      exact sub_eq_zero.mp hdiff0
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
    ext i
    cases i with
    | zero => simp
    | succ j =>
        cases j with
        | zero => simp
        | succ m =>
            have hQ_le1' : Q.natDegree ≤ 1 := hQ_le1
            have hq0 : Q.coeff (m + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hq0]
  let Cfac : Polynomial ℝ := g * Polynomial.C d₁.leadingCoeff
  have hCfac0 : Cfac ≠ 0 := mul_ne_zero hg0 (Polynomial.C_ne_zero.mpr hlc_ne)
  have hA_fac : A = Cfac * P := by
    rw [← hA_eq, hd₁_prod]; dsimp only [Cfac]; ring
  have hB_fac : B = Cfac * (P * Q + R₀) := by
    have hdiv := EuclideanDomain.div_add_mod B A
    have hA' : A = g * (Polynomial.C d₁.leadingCoeff * P) := by
      rw [← hA_eq]; exact congrArg (g * ·) hd₁_prod
    have hR' : R = g * (Polynomial.C d₁.leadingCoeff * R₀) := by
      rw [← hR_eq]; exact congrArg (g * ·) hd₂_eq
    calc
      B = A * Q + R := hdiv.symm
      _ = (g * (Polynomial.C d₁.leadingCoeff * P)) * Q + g * (Polynomial.C d₁.leadingCoeff * R₀) := by
          rw [hA', hR']
      _ = Cfac * (P * Q + R₀) := by dsimp only [Cfac]; ring
  have hA_ne_nonneg : ∀ x : ℝ, 0 ≤ x → A.eval x ≠ 0 := fun x hx hAx =>
    absurd (hA_neg x ((Polynomial.mem_roots hA0).mpr hAx)) (not_lt_of_ge hx)
  obtain ⟨hinv_val, hinv_der⟩ := finset_inv_diff_poly S c
  refine ⟨Q.coeff 0, Q.coeff 1, S, c, hQ_c1, hc_pos, fun x hx => ?_, fun x hx => ?_⟩
  · have hxS : ∀ r ∈ S, x ≠ r := fun r hr hxr => by
      have hrl := (hc_pos r hr).1; linarith
    have hC0 : Cfac.eval x ≠ 0 := fun hc =>
      hA_ne_nonneg x hx (by rw [hA_fac, Polynomial.eval_mul, hc, zero_mul])
    have hP_ne : P.eval x ≠ 0 := by
      dsimp only [P]; rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r hr => by simp [sub_ne_zero.mpr (hxS r hr)]
    have hQ_val : Q.eval x = Q.coeff 0 + Q.coeff 1 * x := by
      conv_lhs => rw [hQ_eq]
      simp
    have hnum_eq : B.eval x = Cfac.eval x * (P * Q + R₀).eval x := by
      rw [hB_fac, Polynomial.eval_mul]
    have hden_eq : A.eval x = Cfac.eval x * P.eval x := by
      rw [hA_fac, Polynomial.eval_mul]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hC0, Polynomial.eval_add, Polynomial.eval_mul,
      add_div, mul_div_cancel_left₀ _ hP_ne, hQ_val, hinv_val x hxS, add_assoc]
  · have hxS : ∀ r ∈ S, x ≠ r := fun r hr hxr => by
      have hrl := (hc_pos r hr).1; linarith
    have hC0 : Cfac.eval x ≠ 0 := fun hc =>
      hA_ne_nonneg x hx (by rw [hA_fac, Polynomial.eval_mul, hc, zero_mul])
    have hP_ne : P.eval x ≠ 0 := by
      dsimp only [P]; rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r hr => by simp [sub_ne_zero.mpr (hxS r hr)]
    have hQ_der : Polynomial.derivative Q = Polynomial.C (Q.coeff 1) := by
      conv_lhs => rw [hQ_eq]
      simp
    have hpoly_der : Polynomial.derivative B * A - B * Polynomial.derivative A =
        Cfac ^ 2 * (P ^ 2 * Polynomial.derivative Q +
          (Polynomial.derivative R₀ * P - R₀ * Polynomial.derivative P)) := by
      rw [hB_fac, hA_fac]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_add]
      ring
    have hnum_der : (Polynomial.derivative B * A - B * Polynomial.derivative A).eval x =
        (Cfac.eval x) ^ 2 *
          (P ^ 2 * Polynomial.derivative Q +
            (Polynomial.derivative R₀ * P - R₀ * Polynomial.derivative P)).eval x := by
      rw [hpoly_der, Polynomial.eval_mul, Polynomial.eval_pow]
    have hden_der : (A.eval x) ^ 2 = (Cfac.eval x) ^ 2 * (P.eval x) ^ 2 := by
      rw [hA_fac, Polynomial.eval_mul, mul_pow]
    rw [hnum_der, hden_der, mul_div_mul_left _ _ (pow_ne_zero 2 hC0), Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, add_div,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hP_ne), hQ_der, Polynomial.eval_C, hinv_der x hxS,
      sub_eq_add_neg]

/-- **Pick Ratio Monotonicity (`pick_ratio_antitone`):**
For `A, B` as in `pick_lagrange_expansion`, `x ↦ B(x) / A(x)` is non-increasing on `[0, ∞)`. -/
theorem pick_ratio_antitone (A B : Polynomial ℝ) (hA0 : A ≠ 0)
    (hAsplits : A.Splits) (hA_neg : ∀ r ∈ A.roots, r < 0)
    (huhp : ∀ w : ℂ, 0 < w.im →
      ((B.map (algebraMap ℝ ℂ)).eval w / (A.map (algebraMap ℝ ℂ)).eval w).im ≤ 0)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) :
    B.eval x₂ / A.eval x₂ ≤ B.eval x₁ / A.eval x₁ := by
  obtain ⟨q₀, q₁, S, c, hq₁, hc, heq, _⟩ :=
    pick_lagrange_expansion A B hA0 hAsplits hA_neg huhp
  rw [heq x₂ (le_trans hx₁ hx₁₂), heq x₁ hx₁]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_left hx₁₂ hq₁)) ?_
  refine Finset.sum_le_sum fun r hr => ?_
  have hrc := hc r hr
  exact div_le_div_of_nonneg_left (le_of_lt hrc.2) (by linarith) (by linarith)

/-- **Pick Ratio Convexity Chord Bound (`pick_ratio_convex_chord`):**
For `A, B` as in `pick_lagrange_expansion` and `0 < Δ`, the negative derivative at `Δ` times `Δ`
is bounded above by `B(0) / A(0) - B(Δ) / A(Δ)`. -/
theorem pick_ratio_convex_chord (A B : Polynomial ℝ) (hA0 : A ≠ 0)
    (hAsplits : A.Splits) (hA_neg : ∀ r ∈ A.roots, r < 0)
    (huhp : ∀ w : ℂ, 0 < w.im →
      ((B.map (algebraMap ℝ ℂ)).eval w / (A.map (algebraMap ℝ ℂ)).eval w).im ≤ 0)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ * (-((Polynomial.derivative B * A - B * Polynomial.derivative A).eval Δ / (A.eval Δ) ^ 2)) ≤
      B.eval 0 / A.eval 0 - B.eval Δ / A.eval Δ := by
  obtain ⟨q₀, q₁, S, c, _, hc, heq, hder⟩ :=
    pick_lagrange_expansion A B hA0 hAsplits hA_neg huhp
  rw [heq 0 le_rfl, heq Δ (le_of_lt hΔ), hder Δ (le_of_lt hΔ)]
  have hLHS : Δ * (-(q₁ - ∑ r ∈ S, c r / (Δ - r) ^ 2)) =
      -Δ * q₁ + ∑ r ∈ S, (Δ * c r) / (Δ - r) ^ 2 := by
    have hmul_sum : Δ * (∑ r ∈ S, c r / (Δ - r) ^ 2) =
        ∑ r ∈ S, (Δ * c r) / (Δ - r) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => mul_div_assoc' Δ (c r) ((Δ - r) ^ 2)
    rw [mul_neg, mul_sub, hmul_sum]
    ring
  have hRHS : q₀ + q₁ * 0 + (∑ r ∈ S, c r / (0 - r)) -
      (q₀ + q₁ * Δ + ∑ r ∈ S, c r / (Δ - r)) =
      -Δ * q₁ + ∑ r ∈ S, (Δ * c r) / ((Δ - r) * (-r)) := by
    have hdiff : ∑ r ∈ S, c r / (0 - r) - ∑ r ∈ S, c r / (Δ - r) =
        ∑ r ∈ S, (Δ * c r) / ((Δ - r) * (-r)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrl := (hc r hr).1
      have hr0 : r ≠ 0 := ne_of_lt hrl
      have hDr : Δ - r ≠ 0 := by linarith
      field_simp [hr0, hDr]; ring
    linarith [hdiff]
  rw [hLHS, hRHS]
  refine add_le_add le_rfl (Finset.sum_le_sum fun r hr => ?_)
  have hrl := (hc r hr).1
  have hcr := (hc r hr).2
  refine div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hΔ) (le_of_lt hcr))
    (mul_pos (by linarith) (by linarith)) ?_
  have hle : -r ≤ Δ - r := by linarith
  have hDr : 0 ≤ Δ - r := by linarith
  calc
    (Δ - r) * (-r) ≤ (Δ - r) * (Δ - r) := mul_le_mul_of_nonneg_left hle hDr
    _ = (Δ - r) ^ 2 := (sq _).symm

-- Direct `(1 - ∂)` ratio-shift bound from `pick_lagrange_expansion` + `pick_ratio_convex_chord`.
private theorem pick_ratio_shift_le (A B : Polynomial ℝ) (hA0 : A ≠ 0)
    (hAsplits : A.Splits) (hA_neg : ∀ r ∈ A.roots, r < 0)
    (huhp : ∀ w : ℂ, 0 < w.im →
      ((B.map (algebraMap ℝ ℂ)).eval w / (A.map (algebraMap ℝ ℂ)).eval w).im ≤ 0)
    {Δ : ℝ} (hΔ : 0 < Δ) (hAΔ : 0 < A.eval Δ)
    (h1m : 0 < 1 - (Polynomial.derivative A).eval Δ / A.eval Δ)
    (h1m_le : 1 / (1 - (Polynomial.derivative A).eval Δ / A.eval Δ) ≤ Δ) :
    (B - Polynomial.derivative B).eval Δ / (A - Polynomial.derivative A).eval Δ ≤
      B.eval 0 / A.eval 0 := by
  obtain ⟨_, q₁, S, c, hq₁, hc, _, hder⟩ := pick_lagrange_expansion A B hA0 hAsplits hA_neg huhp
  have hneg_der : 0 ≤ -((Polynomial.derivative B * A - B * Polynomial.derivative A).eval Δ /
      (A.eval Δ) ^ 2) := by
    rw [hder Δ (le_of_lt hΔ), neg_sub]
    have hsum_nn : 0 ≤ ∑ r ∈ S, c r / (Δ - r) ^ 2 :=
      Finset.sum_nonneg fun r hr => div_nonneg (le_of_lt (hc r hr).2) (sq_nonneg _)
    linarith
  have hch := pick_ratio_convex_chord A B hA0 hAsplits hA_neg huhp hΔ
  have hAq_pos : 0 < (A - Polynomial.derivative A).eval Δ := by
    have h1 : (A - Polynomial.derivative A).eval Δ =
        A.eval Δ * (1 - (Polynomial.derivative A).eval Δ / A.eval Δ) := by
      rw [Polynomial.eval_sub]; field_simp [ne_of_gt hAΔ]
    rw [h1]; exact mul_pos hAΔ h1m
  have hdiff_eq : (B - Polynomial.derivative B).eval Δ / (A - Polynomial.derivative A).eval Δ -
      B.eval Δ / A.eval Δ =
      (1 / (1 - (Polynomial.derivative A).eval Δ / A.eval Δ)) *
        (-((Polynomial.derivative B * A - B * Polynomial.derivative A).eval Δ /
          (A.eval Δ) ^ 2)) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    have hA_ne : A.eval Δ ≠ 0 := ne_of_gt hAΔ
    have hAq_ne : A.eval Δ - (Polynomial.derivative A).eval Δ ≠ 0 := by
      simpa [Polynomial.eval_sub] using ne_of_gt hAq_pos
    have h1m_ne : 1 - (Polynomial.derivative A).eval Δ / A.eval Δ ≠ 0 := ne_of_gt h1m
    field_simp [hA_ne, hAq_ne, h1m_ne]; ring
  have hstep : (B - Polynomial.derivative B).eval Δ / (A - Polynomial.derivative A).eval Δ -
      B.eval Δ / A.eval Δ ≤ B.eval 0 / A.eval 0 - B.eval Δ / A.eval Δ := by
    rw [hdiff_eq]
    exact le_trans (mul_le_mul_of_nonneg_right h1m_le hneg_der) hch
  linarith

-- Helper logarithmic-derivative identity for split polynomials over a field `K`.
private theorem splits_deriv_div_self {K : Type*} [Field K] (p : Polynomial K) (hp0 : p ≠ 0)
    (hsp : p.Splits) (x : K) (hx : p.eval x ≠ 0) :
    (Polynomial.derivative p).eval x / p.eval x = (p.roots.map fun r => (x - r)⁻¹).sum := by
  have heq : p = Polynomial.C p.leadingCoeff * (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod :=
    hsp.eq_prod_roots
  suffices H : ∀ (R : Multiset K) (c : K), c ≠ 0 →
      (∀ r ∈ R, x - r ≠ 0) →
      let q := Polynomial.C c * (R.map fun r => Polynomial.X - Polynomial.C r).prod
      q.eval x ≠ 0 ∧ (Polynomial.derivative q).eval x / q.eval x = (R.map fun r => (x - r)⁻¹).sum by
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hxr : ∀ r ∈ p.roots, x - r ≠ 0 := fun r hr h0 =>
      hx (by rw [sub_eq_zero.mp h0]; exact Polynomial.isRoot_of_mem_roots hr)
    have hres := (H p.roots p.leadingCoeff hlc hxr).2
    simpa [← heq] using hres
  intro R
  induction R using Multiset.induction with
  | empty =>
      intro c hc _ q
      refine ⟨by simp [q, hc], by simp [q]⟩
  | @cons a R ih =>
      intro c hc hxr q
      have ih' := ih c hc (fun r hr => hxr r (Multiset.mem_cons_of_mem hr))
      let q0 := Polynomial.C c * (R.map fun r => Polynomial.X - Polynomial.C r).prod
      have hq : q = (Polynomial.X - Polynomial.C a) * q0 := by
        dsimp only [q, q0]; rw [Multiset.map_cons, Multiset.prod_cons]; ring
      have hxa : x - a ≠ 0 := hxr a (Multiset.mem_cons_self a R)
      have hq_ne : q.eval x ≠ 0 := by
        rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact mul_ne_zero hxa ih'.1
      refine ⟨hq_ne, ?_⟩
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Multiset.map_cons, Multiset.sum_cons]
      have hq0_ne : q0.eval x ≠ 0 := ih'.1
      have ih_div : (Polynomial.derivative q0).eval x / q0.eval x =
          (R.map fun r => (x - r)⁻¹).sum := ih'.2
      rw [← ih_div]
      field_simp [hxa, hq0_ne]

/-- **Univariate `(1 - ∂)` Barrier-Shift Theorem (`univariateBarrier_antitone_convex_shift`):**
If `p` splits over `ℝ` with all roots negative (`< 0`), `0 < p.eval 0`, `univariateBarrier p 0 ≤ ϕ < 1`,
and `Δ = 1 / (1 - ϕ)`, then `(p - p')` splits over `ℝ`, remains strictly positive on `[0, ∞)`, and
satisfies `univariateBarrier (p - p') Δ ≤ univariateBarrier p 0 ≤ ϕ`. -/
theorem univariateBarrier_antitone_convex_shift (p : Polynomial ℝ) (hp0 : p ≠ 0)
    (hp_splits : p.Splits) (hp_neg : ∀ r ∈ p.roots, r < 0) (hp_pos0 : 0 < p.eval 0)
    {ϕ : ℝ} (hphi : univariateBarrier p 0 ≤ ϕ) (hphi1 : ϕ < 1) :
    let q := p - Polynomial.derivative p
    let Δ := 1 / (1 - ϕ)
    q.Splits ∧ (∀ x : ℝ, 0 ≤ x → 0 < p.eval x ∧ 0 < q.eval x) ∧
    (∀ x₁ x₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → univariateBarrier p x₂ ≤ univariateBarrier p x₁) ∧
    univariateBarrier q Δ ≤ univariateBarrier p 0 := by
  intro q Δ
  have hΔ : 0 < Δ := one_div_pos.mpr (sub_pos.mpr hphi1)
  have hp_pos : ∀ x : ℝ, 0 ≤ x → 0 < p.eval x := fun x hx => by
    have hlc_pos : 0 < p.leadingCoeff := by
      have hev0 := congrArg (Polynomial.eval 0) hp_splits.eq_prod_roots
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map] at hev0
      have hprod_pos : 0 < (Multiset.map (Polynomial.eval 0 ∘ fun a => Polynomial.X - Polynomial.C a)
          p.roots).prod := by
        refine Multiset.prod_pos fun t ht => ?_
        simp only [Multiset.mem_map, Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at ht
        rcases ht with ⟨r, hr, rfl⟩
        linarith [hp_neg r hr]
      nlinarith
    have hev := congrArg (Polynomial.eval x) hp_splits.eq_prod_roots
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at hev
    have hprod_pos : 0 < (Multiset.map (Polynomial.eval x ∘ fun a => Polynomial.X - Polynomial.C a)
        p.roots).prod := by
      refine Multiset.prod_pos fun t ht => ?_
      simp only [Multiset.mem_map, Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at ht
      rcases ht with ⟨r, hr, rfl⟩
      linarith [hp_neg r hr]
    rw [hev]
    exact mul_pos hlc_pos hprod_pos
  have huhp_p : ∀ z : ℂ, 0 < z.im → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0 :=
    real_splits_no_uhp_roots p hp0 hp_splits
  have huhp_ratio : ∀ w : ℂ, 0 < w.im →
      (((Polynomial.derivative p).map (algebraMap ℝ ℂ)).eval w /
        (p.map (algebraMap ℝ ℂ)).eval w).im ≤ 0 := fun w hw => by
    have hpw_ne := huhp_p w hw
    have hpC_sp : (p.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    rw [← Polynomial.derivative_map,
      splits_deriv_div_self _ (Polynomial.map_ne_zero hp0) hpC_sp w hpw_ne]
    have hroots_im : ∀ r ∈ (p.map (algebraMap ℝ ℂ)).roots, (w - r).im > 0 := fun r hr => by
      rw [Complex.sub_im, map_real_splits_roots_im_zero hp0 hp_splits hr, sub_zero]
      exact hw
    have hsum_im : ∀ R : Multiset ℂ, (∀ r ∈ R, 0 < (w - r).im) →
        (R.map fun r => (w - r)⁻¹).sum.im ≤ 0 := fun R hR => by
      induction R using Multiset.induction with
      | empty => simp
      | @cons a R ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
          have hi := complex_inv_im_neg (hR a (Multiset.mem_cons_self a R))
          have hit := ih fun r hr => hR r (Multiset.mem_cons_of_mem hr)
          linarith
    exact hsum_im _ hroots_im
  have hq_splits : q.Splits := by
    refine real_splits_of_no_uhp_roots q fun z hz => ?_
    have hpz := huhp_p z hz
    have hdiv_im := huhp_ratio z hz
    dsimp only [q]
    rw [Polynomial.map_sub, Polynomial.eval_sub]
    intro h0
    have hev_eq : (p.map (algebraMap ℝ ℂ)).eval z =
        ((Polynomial.derivative p).map (algebraMap ℝ ℂ)).eval z := sub_eq_zero.mp h0
    have hratio1 : ((Polynomial.derivative p).map (algebraMap ℝ ℂ)).eval z /
        (p.map (algebraMap ℝ ℂ)).eval z = 1 := by
      rw [← hev_eq, div_self hpz]
    by_cases hroots0 : (p.map (algebraMap ℝ ℂ)).roots = 0
    · have hp_deg0 : (p.map (algebraMap ℝ ℂ)).natDegree = 0 := by
        rw [(IsAlgClosed.splits _).natDegree_eq_card_roots, hroots0]; rfl
      have hpC : p.natDegree = 0 := by simpa [Polynomial.natDegree_map] using hp_deg0
      have hp0_C : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpC
      have hd0 : Polynomial.derivative p = 0 := by rw [hp0_C, Polynomial.derivative_C]
      rw [hd0, Polynomial.map_zero, Polynomial.eval_zero] at hev_eq
      exact hpz hev_eq
    · obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hroots0
      have hpC_sp := IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))
      rw [← Polynomial.derivative_map,
        splits_deriv_div_self _ (Polynomial.map_ne_zero hp0) hpC_sp z hpz] at hratio1
      have hroots_im : ∀ r ∈ (p.map (algebraMap ℝ ℂ)).roots, 0 < (z - r).im := fun r hr => by
        rw [Complex.sub_im, map_real_splits_roots_im_zero hp0 hp_splits hr, sub_zero]
        exact hz
      have hneg_lt : (Multiset.map (fun r => (z - r)⁻¹) (p.map (algebraMap ℝ ℂ)).roots).sum.im < 0 := by
        obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem hr₀
        rw [hR', Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
        have hi := complex_inv_im_neg (hroots_im r₀ hr₀)
        have hle : ∀ S : Multiset ℂ, (∀ r ∈ S, 0 < (z - r).im) →
            (S.map fun r => (z - r)⁻¹).sum.im ≤ 0 := fun S hS => by
          induction S using Multiset.induction with
          | empty => simp
          | @cons a S ih =>
              rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
              linarith [complex_inv_im_neg (hS a (Multiset.mem_cons_self a S)),
                ih fun r hr => hS r (Multiset.mem_cons_of_mem hr)]
        linarith [hle R' fun r hr => hroots_im r (hR' ▸ Multiset.mem_cons_of_mem hr)]
      rw [hratio1, Complex.one_im] at hneg_lt
      exact lt_irrefl 0 hneg_lt
  have hanti : ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ →
      univariateBarrier p x₂ ≤ univariateBarrier p x₁ := fun x₁ x₂ hx₁ hx₁₂ =>
    pick_ratio_antitone p (Polynomial.derivative p) hp0 hp_splits hp_neg huhp_ratio hx₁ hx₁₂
  have hq_pos : ∀ x : ℝ, 0 ≤ x → 0 < p.eval x ∧ 0 < q.eval x := fun x hx => by
    have hpx := hp_pos x hx
    have hbx : univariateBarrier p x ≤ ϕ := le_trans (hanti 0 x le_rfl hx) hphi
    have hev_q : q.eval x = p.eval x * (1 - univariateBarrier p x) := by
      dsimp only [q, univariateBarrier]
      rw [Polynomial.eval_sub]
      field_simp [ne_of_gt hpx]
    exact ⟨hpx, by rw [hev_q]; exact mul_pos hpx (by linarith)⟩
  refine ⟨hq_splits, hq_pos, hanti, ?_⟩
  have hchord := pick_ratio_convex_chord p (Polynomial.derivative p) hp0 hp_splits hp_neg huhp_ratio hΔ
  have hqΔ : 0 < q.eval Δ := (hq_pos Δ (le_of_lt hΔ)).2
  have hpΔ : 0 < p.eval Δ := (hq_pos Δ (le_of_lt hΔ)).1
  have hbΔ : univariateBarrier p Δ ≤ ϕ := le_trans (hanti 0 Δ le_rfl (le_of_lt hΔ)) hphi
  have hder_eq : (Polynomial.derivative q).eval Δ * p.eval Δ -
      q.eval Δ * (Polynomial.derivative p).eval Δ =
      -((Polynomial.derivative (Polynomial.derivative p) * p -
        Polynomial.derivative p * Polynomial.derivative p).eval Δ) := by
    dsimp only [q]
    simp only [Polynomial.derivative_sub, Polynomial.eval_sub, Polynomial.eval_mul]
    ring
  have hsplit_q : univariateBarrier q Δ - univariateBarrier p Δ =
      (-(Polynomial.derivative (Polynomial.derivative p) * p -
        Polynomial.derivative p * Polynomial.derivative p).eval Δ / (p.eval Δ) ^ 2) /
      (1 - univariateBarrier p Δ) := by
    dsimp only [univariateBarrier]
    have hq_eq' : q.eval Δ = p.eval Δ * (1 - (Polynomial.derivative p).eval Δ / p.eval Δ) := by
      dsimp only [q]; rw [Polynomial.eval_sub]; field_simp [ne_of_gt hpΔ]
    have hne_1m : 1 - (Polynomial.derivative p).eval Δ / p.eval Δ ≠ 0 := by
      dsimp only [univariateBarrier] at hbΔ; linarith
    rw [div_sub_div _ _ (ne_of_gt hqΔ) (ne_of_gt hpΔ), hder_eq, hq_eq']
    field_simp [ne_of_gt hpΔ, hne_1m]
  have hnum_nn : 0 ≤ -((Polynomial.derivative (Polynomial.derivative p) * p -
      Polynomial.derivative p * Polynomial.derivative p).eval Δ / (p.eval Δ) ^ 2) := by
    have hneg : (Polynomial.derivative (Polynomial.derivative p) * p -
        Polynomial.derivative p * Polynomial.derivative p).eval Δ / (p.eval Δ) ^ 2 ≤ 0 := by
      obtain ⟨_, q₁, S, c, hq₁, hc, _, hder'⟩ :=
        pick_lagrange_expansion p (Polynomial.derivative p) hp0 hp_splits hp_neg huhp_ratio
      rw [hder' Δ (le_of_lt hΔ)]
      have hs : 0 ≤ ∑ r ∈ S, c r / (Δ - r) ^ 2 := Finset.sum_nonneg fun r hr =>
        div_nonneg (le_of_lt (hc r hr).2) (sq_nonneg _)
      linarith
    linarith
  have h1m_le : 1 / (1 - univariateBarrier p Δ) ≤ Δ := by
    dsimp only [Δ]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hstep : univariateBarrier q Δ - univariateBarrier p Δ ≤
      Δ * (-((Polynomial.derivative (Polynomial.derivative p) * p -
        Polynomial.derivative p * Polynomial.derivative p).eval Δ / (p.eval Δ) ^ 2)) := by
    rw [hsplit_q, div_eq_mul_one_div, mul_comm, neg_div]
    exact mul_le_mul_of_nonneg_right h1m_le hnum_nn
  change univariateBarrier q Δ ≤ univariateBarrier p 0
  have hchord' : Δ * (-((Polynomial.derivative (Polynomial.derivative p) * p -
      Polynomial.derivative p * Polynomial.derivative p).eval Δ / (p.eval Δ) ^ 2)) ≤
      univariateBarrier p 0 - univariateBarrier p Δ := by
    simpa [univariateBarrier] using hchord
  linarith

-- Rank-1 determinant identity for `t • 1 + v vᵀ` over `ℝ` (`t ≠ 0`, `1 ≤ d`).
private theorem det_smul_one_add_rankOne {d : Nat} (hd : 1 ≤ d) {t : ℝ} (ht : t ≠ 0)
    (v : Fin d → ℝ) :
    (t • (1 : Matrix (Fin d) (Fin d) ℝ) + rankOneVec v).det =
      t ^ d + t ^ (d - 1) * (v ⬝ᵥ v) := by
  have hrep : ∀ u : Fin d → ℝ,
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v =
        Matrix.of fun i j => u i * v j := fun u => by
    ext i j; simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
  have hfac : t • (1 : Matrix (Fin d) (Fin d) ℝ) + rankOneVec v =
      (Matrix.scalar (Fin d) t) *
        (1 + Matrix.replicateCol Unit (t⁻¹ • v) * Matrix.replicateRow Unit v) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.scalar_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, rankOneVec, Matrix.of_apply, hrep, Pi.smul_apply]
    by_cases hij : i = j <;> simp [hij] <;> field_simp [ht]
  have hdet_sc : (Matrix.scalar (Fin d) t).det = t ^ d := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
  rw [hfac, Matrix.det_mul, hdet_sc, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : v ⬝ᵥ (t⁻¹ • v) = t⁻¹ * (v ⬝ᵥ v) := by simp [dotProduct_smul, smul_eq_mul]
  rw [hdot, mul_add, mul_one, ← mul_assoc, show t ^ d * t⁻¹ = t ^ (d - 1) by
    cases d with | zero => omega | succ k => simp [pow_succ, ht]]

-- Embed `Fin k` into `Fin m` via `hk : k ≤ m`.
private def embedIdx {k m : Nat} (hk : k ≤ m) (l : Fin k) : Fin m :=
  ⟨l.1, lt_of_lt_of_le l.isLt hk⟩

-- Expectation covariance matrix `A_i = (1 / r) ∑_j v_{i,j} v_{i,j}ᵀ`.
private noncomputable def avgMat {N m r : Nat} (v : Fin m → Fin r → Fin N → ℝ) (i : Fin m) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 / (r : ℝ)) • ∑ j : Fin r, rankOneVec (v i j)

-- Parametric matrix `∑_{i} f_i A_i - ∑_{l < k} v_{l, c l} v_{l, c l}ᵀ` over an `ℝ`-algebra `R`.
private noncomputable def shiftMatPoly {N m r : Nat} {R : Type*} [CommRing R] [Algebra ℝ R]
    (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k ≤ m) (f : Fin m → R)
    (c : Fin k → Fin r) : Matrix (Fin N) (Fin N) R :=
  (∑ i : Fin m, f i • (avgMat v i).map (algebraMap ℝ R)) -
    ∑ l : Fin k, (rankOneVec (v (embedIdx hk l) (c l))).map (algebraMap ℝ R)

-- Expected determinant `P_k(f)` over an `ℝ`-algebra `R`.
private noncomputable def ks2PAlg {N m r : Nat} {R : Type*} [CommRing R] [Algebra ℝ R]
    (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k ≤ m) (f : Fin m → R) : R :=
  algebraMap ℝ R ((r : ℝ) ^ k)⁻¹ *
    ∑ c : Fin k → Fin r, (shiftMatPoly v hk f c).det

-- Directional derivative `∂_{w_i} P_k(f)` over an `ℝ`-algebra `R`.
private noncomputable def ks2DPAlg {N m r : Nat} {R : Type*} [CommRing R] [Algebra ℝ R]
    (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k ≤ m) (i : Fin m) (f : Fin m → R) : R :=
  algebraMap ℝ R ((r : ℝ) ^ (k + 1))⁻¹ *
    ∑ c : Fin k → Fin r, ∑ j : Fin r,
      ((shiftMatPoly v hk f c + (rankOneVec (v i j)).map (algebraMap ℝ R)).det -
        (shiftMatPoly v hk f c).det)

-- Scalar barrier `Φ^i_{P_k}(w) = ∂_{w_i} P_k(w) / P_k(w)`.
private noncomputable def ks2Barrier {N m r : Nat} (v : Fin m → Fin r → Fin N → ℝ) {k : Nat}
    (hk : k ≤ m) (i : Fin m) (w : Fin m → ℝ) : ℝ :=
  ks2DPAlg v hk i w / ks2PAlg v hk w

private theorem shiftMatPoly_map {N m r : Nat} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℝ R] [Algebra ℝ S] (φ : R →+* S) (hφ : ∀ x : ℝ, φ (algebraMap ℝ R x) = algebraMap ℝ S x)
    (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k ≤ m) (f : Fin m → R) (c : Fin k → Fin r) :
    (shiftMatPoly v hk f c).map φ = shiftMatPoly v hk (fun i => φ (f i)) c := by
  ext a b
  simp only [shiftMatPoly, Matrix.map_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_sum, map_mul, hφ]

private theorem map_det_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {d : Nat} (M : Matrix (Fin d) (Fin d) R) : φ M.det = (M.map φ).det := by
  simp [Matrix.det_apply, map_sum, map_prod]

private theorem ks2PAlg_map {N m r : Nat} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℝ R] [Algebra ℝ S] (φ : R →+* S) (hφ : ∀ x : ℝ, φ (algebraMap ℝ R x) = algebraMap ℝ S x)
    (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k ≤ m) (f : Fin m → R) :
    φ (ks2PAlg v hk f) = ks2PAlg v hk (fun i => φ (f i)) := by
  simp only [ks2PAlg, map_mul, map_sum, hφ]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [map_det_ringHom φ (shiftMatPoly v hk f c), shiftMatPoly_map φ hφ]

private theorem ks2DPAlg_map {N m r : Nat} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℝ R] [Algebra ℝ S] (φ : R →+* S) (hφ : ∀ x : ℝ, φ (algebraMap ℝ R x) = algebraMap ℝ S x)
    (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k ≤ m) (i : Fin m) (f : Fin m → R) :
    φ (ks2DPAlg v hk i f) = ks2DPAlg v hk i (fun l => φ (f l)) := by
  simp only [ks2DPAlg, map_mul, map_sum, map_sub, hφ]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_)
  have hmap : (shiftMatPoly v hk f c + (rankOneVec (v i j)).map (algebraMap ℝ R)).map φ =
      shiftMatPoly v hk (fun l => φ (f l)) c + (rankOneVec (v i j)).map (algebraMap ℝ S) := by
    rw [Matrix.map_add _ (map_add φ), shiftMatPoly_map φ hφ]
    exact congrArg _ (Matrix.ext fun a b => by simp [Matrix.map_apply, hφ])
  rw [map_det_ringHom φ _, map_det_ringHom φ _, hmap, shiftMatPoly_map φ hφ]

-- Exact polynomial derivative of `det(C₀ + ∑_{p ∈ T} s_p v_p v_pᵀ)` over `K[X]`.
private theorem deriv_det_sum_rankOne {K : Type*} [Field K] [Algebra ℝ K]
    {N : Nat} {ι : Type*} [DecidableEq ι] (v_all : ι → Fin N → ℝ) (s : ι → Polynomial K) :
    ∀ (T : Finset ι) (C₀ : Matrix (Fin N) (Fin N) ℝ),
      let M := C₀.map (algebraMap ℝ (Polynomial K)) +
        ∑ p ∈ T, s p • (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))
      Polynomial.derivative M.det = ∑ p ∈ T, Polynomial.derivative (s p) *
        ((M + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))).det - M.det) := by
  intro T
  induction T using Finset.induction with
  | empty =>
      intro C₀ M
      have hC : M = (C₀.map (algebraMap ℝ K)).map Polynomial.C :=
        Matrix.ext fun a b => by simp [M, Matrix.map_apply]
      have hdet : M.det = Polynomial.C ((C₀.map (algebraMap ℝ K)).det) := by
        rw [hC, ← map_det_ringHom Polynomial.C _]
      rw [hdet, Polynomial.derivative_C, Finset.sum_empty]
  | @insert a S ha ih =>
      intro C₀ M
      let B : Matrix (Fin N) (Fin N) (Polynomial K) :=
        C₀.map (algebraMap ℝ (Polynomial K)) +
          ∑ p ∈ S, s p • (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))
      let rankK : ι → Fin N → Polynomial K := fun p i => algebraMap ℝ (Polynomial K) (v_all p i)
      have hrk : ∀ p, (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K)) = rankOneVec (rankK p) :=
        fun p => Matrix.ext fun x y => by simp [rankOneVec, rankK]
      have hM_eq : M = B + s a • rankOneVec (rankK a) := by
        dsimp only [M, B]; rw [Finset.sum_insert ha, hrk a]; abel
      have hMa_eq : M + rankOneVec (rankK a) = (B + rankOneVec (rankK a)) + s a • rankOneVec (rankK a) := by
        rw [hM_eq]; abel
      have hB_add : B + rankOneVec (rankK a) = (C₀ + rankOneVec (v_all a)).map (algebraMap ℝ (Polynomial K)) +
          ∑ p ∈ S, s p • (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K)) :=
        Matrix.ext fun x y => by
          dsimp only [B]; rw [← hrk a]; simp [Matrix.map_apply]; ring
      have ih0 := ih C₀
      have ih1 := ih (C₀ + rankOneVec (v_all a))
      dsimp only at ih0 ih1
      rw [← hB_add] at ih1
      have hM_det : M.det = B.det + s a * ((B + rankOneVec (rankK a)).det - B.det) := by
        rw [hM_eq]; exact det_add_rankOne_linear B (rankK a) (s a)
      have hder_M : Polynomial.derivative M.det =
          (Polynomial.C 1 - s a) * Polynomial.derivative B.det +
            s a * Polynomial.derivative (B + rankOneVec (rankK a)).det +
            Polynomial.derivative (s a) * ((B + rankOneVec (rankK a)).det - B.det) := by
        rw [hM_det, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.C_1]
        ring
      rw [hder_M, ih0, ih1, Finset.sum_insert ha, hrk a]
      have hdiff_a : (M + rankOneVec (rankK a)).det - M.det =
          (B + rankOneVec (rankK a)).det - B.det := by
        rw [hMa_eq, det_add_rankOne_linear (B + rankOneVec (rankK a)) (rankK a) (s a), hM_det]
        have hlin : B + rankOneVec (rankK a) + rankOneVec (rankK a) =
            B + (1 + 1 : Polynomial K) • rankOneVec (rankK a) :=
          Matrix.ext fun x y => by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hd1 : (B + rankOneVec (rankK a) + rankOneVec (rankK a)).det =
            B.det + (1 + 1) * ((B + rankOneVec (rankK a)).det - B.det) := by
          rw [hlin]; exact det_add_rankOne_linear B (rankK a) (1 + 1)
        rw [hd1]; ring
      rw [hdiff_a]
      have hterm_S : (Polynomial.C 1 - s a) * (∑ p ∈ S, Polynomial.derivative (s p) *
            ((B + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))).det - B.det)) +
          s a * (∑ p ∈ S, Polynomial.derivative (s p) *
            ((B + rankOneVec (rankK a) + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))).det -
              (B + rankOneVec (rankK a)).det)) =
          ∑ p ∈ S, Polynomial.derivative (s p) *
            ((M + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))).det - M.det) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h1 : (M + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))).det =
            (B + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))).det +
              s a * ((B + rankOneVec (rankK a) + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))).det -
                (B + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))).det) := by
          have heq : M + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K)) =
              (B + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K))) + s a • rankOneVec (rankK a) := by
            rw [hM_eq]; abel
          have heq1 : B + (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K)) +
              rankOneVec (rankK a) =
              B + rankOneVec (rankK a) +
                (rankOneVec (v_all p)).map (algebraMap ℝ (Polynomial K)) := by abel
          rw [heq, det_add_rankOne_linear _ (rankK a) (s a), heq1]
        rw [h1, hM_det]; simp only [Polynomial.C_1]; ring
      rw [hterm_S]; ring

-- Rewrites `shiftMatPoly + C₀.map _` into constant base + rank-1 sum over `Fin m × Fin r`.
private theorem shiftMatPoly_add_rankOne {K : Type*} [Field K] [Algebra ℝ K]
    {N m r : Nat} (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k ≤ m)
    (f : Fin m → Polynomial K) (c : Fin k → Fin r) (C₀ : Matrix (Fin N) (Fin N) ℝ) :
    shiftMatPoly v hk f c + C₀.map (algebraMap ℝ (Polynomial K)) =
      (C₀ - ∑ l : Fin k, rankOneVec (v (embedIdx hk l) (c l))).map (algebraMap ℝ (Polynomial K)) +
        ∑ p : Fin m × Fin r, (Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * f p.1) •
          (rankOneVec (v p.1 p.2)).map (algebraMap ℝ (Polynomial K)) := by
  refine Matrix.ext fun a b => ?_
  simp only [shiftMatPoly, avgMat, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    Fintype.sum_prod_type]
  have hl : ∑ i : Fin m, f i * ((algebraMap ℝ (Polynomial K)) (1 / (r : ℝ)) *
        ∑ j : Fin r, (algebraMap ℝ (Polynomial K)) (rankOneVec (v i j) a b)) =
      ∑ i : Fin m, ∑ j : Fin r, (Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * f i) *
        (algebraMap ℝ (Polynomial K)) (rankOneVec (v i j) a b) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change f i * (Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * _) = _
    ring
  rw [hl]; ring

-- Derivative of `(shiftMatPoly v hk f c + C₀.map _).det` for linear variable `f q = C x₀ + X`.
private theorem derivative_shiftMatPoly_add_det {K : Type*} [Field K] [Algebra ℝ K]
    {N m r : Nat} (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k ≤ m)
    (q : Fin m) (x₀ : K) (w : Fin m → K) (c : Fin k → Fin r)
    (C₀ : Matrix (Fin N) (Fin N) ℝ) :
    let f : Fin m → Polynomial K :=
      Function.update (fun l => Polynomial.C (w l)) q (Polynomial.C x₀ + Polynomial.X)
    Polynomial.derivative (shiftMatPoly v hk f c + C₀.map (algebraMap ℝ (Polynomial K))).det =
      Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * ∑ j : Fin r,
        (((shiftMatPoly v hk f c + C₀.map (algebraMap ℝ (Polynomial K))) +
            (rankOneVec (v q j)).map (algebraMap ℝ (Polynomial K))).det -
          (shiftMatPoly v hk f c + C₀.map (algebraMap ℝ (Polynomial K))).det) := by
  intro f
  have hsh := shiftMatPoly_add_rankOne v hk f c C₀
  have hder := deriv_det_sum_rankOne (fun p : Fin m × Fin r => v p.1 p.2)
    (fun p => Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * f p.1)
    Finset.univ (C₀ - ∑ l : Fin k, rankOneVec (v (embedIdx hk l) (c l)))
  dsimp only at hder
  rw [← hsh] at hder
  rw [hder, Fintype.sum_prod_type]
  have hq_only : ∀ i : Fin m,
      ∑ j : Fin r, Polynomial.derivative (Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * f i) *
        (((shiftMatPoly v hk f c + C₀.map (algebraMap ℝ (Polynomial K))) +
            (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial K))).det -
          (shiftMatPoly v hk f c + C₀.map (algebraMap ℝ (Polynomial K))).det) =
      if i = q then Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * ∑ j : Fin r,
        (((shiftMatPoly v hk f c + C₀.map (algebraMap ℝ (Polynomial K))) +
            (rankOneVec (v q j)).map (algebraMap ℝ (Polynomial K))).det -
          (shiftMatPoly v hk f c + C₀.map (algebraMap ℝ (Polynomial K))).det)
      else 0 := fun i => by
    have hcoeff : ∀ g : Polynomial K,
        Polynomial.derivative (Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * g) =
          Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * Polynomial.derivative g := fun g => by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    by_cases hiq : i = q
    · subst hiq
      have hfp : Polynomial.derivative (Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * f i) =
          Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) := by
        rw [hcoeff]
        have hfi : f i = Polynomial.C x₀ + Polynomial.X := Function.update_self i _ _
        rw [hfi, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
          zero_add, mul_one]
      simp only [↓reduceIte, hfp, ← Finset.mul_sum]
    · have hfp : Polynomial.derivative (Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * f i) = 0 := by
        rw [hcoeff]
        have hfi : f i = Polynomial.C (w i) := Function.update_of_ne hiq _ _
        rw [hfi, Polynomial.derivative_C, mul_zero]
      simp only [hiq, ↓reduceIte, hfp, zero_mul, Finset.sum_const_zero]
  simp only [hq_only, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

-- Derivative identity for `ks2PAlg` along a linear variable `f q = C x₀ + X`.
private theorem derivative_ks2PAlg {K : Type*} [Field K] [Algebra ℝ K]
    {N m r : Nat} (_hr : 1 ≤ r) (v : Fin m → Fin r → Fin N → ℝ)
    {k : Nat} (hk : k ≤ m) (q : Fin m) (x₀ : K) (w : Fin m → K) :
    let f : Fin m → Polynomial K :=
      Function.update (fun l => Polynomial.C (w l)) q (Polynomial.C x₀ + Polynomial.X)
    Polynomial.derivative (ks2PAlg v hk f) = ks2DPAlg v hk q f := by
  intro f
  have hderiv_each : ∀ c : Fin k → Fin r,
      Polynomial.derivative (shiftMatPoly v hk f c).det =
        Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) * ∑ j : Fin r,
          ((shiftMatPoly v hk f c +
              (rankOneVec (v q j)).map (algebraMap ℝ (Polynomial K))).det -
            (shiftMatPoly v hk f c).det) := fun c => by
    have hd := derivative_shiftMatPoly_add_det v hk q x₀ w c 0
    dsimp only at hd
    have hz : (0 : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ (Polynomial K)) = 0 :=
      Matrix.ext fun a b => by simp [Matrix.map_apply]
    simpa only [hz, add_zero] using hd
  unfold ks2PAlg ks2DPAlg
  rw [Polynomial.derivative_mul,
    show Polynomial.derivative (algebraMap ℝ (Polynomial K) ((r : ℝ) ^ k)⁻¹) = 0 from
      Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_sum]
  simp_rw [hderiv_each, ← Finset.mul_sum]
  have hfac : algebraMap ℝ (Polynomial K) ((r : ℝ) ^ k)⁻¹ *
        Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) =
      algebraMap ℝ (Polynomial K) ((r : ℝ) ^ (k + 1))⁻¹ := by
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    change Polynomial.C (algebraMap ℝ K ((r : ℝ) ^ k)⁻¹) *
        Polynomial.C (algebraMap ℝ K (1 / (r : ℝ))) =
      Polynomial.C (algebraMap ℝ K ((r : ℝ) ^ (k + 1))⁻¹)
    rw [← map_mul, ← map_mul]; congr 2; rw [pow_succ]; field_simp [hr0]
  rw [← mul_assoc, hfac]

private def equivSnoc (k r : Nat) : (Fin (k + 1) → Fin r) ≃ (Fin k → Fin r) × Fin r where
  toFun c := (fun l => c ⟨l.1, Nat.lt_succ_of_lt l.isLt⟩, c ⟨k, Nat.lt_succ_self k⟩)
  invFun p l := if hl : l.1 < k then p.1 ⟨l.1, hl⟩ else p.2
  left_inv c := by
    funext l
    by_cases hl : l.1 < k
    · simp [hl]
    · have hl_lt : l.1 < k + 1 := l.isLt
      have hle : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = l := Fin.ext (by dsimp; omega)
      simp only [hl, ↓reduceDIte]
      exact congrArg c hle
  right_inv p := by
    refine Prod.ext (funext fun l => ?_) ?_
    · simp [l.isLt]
    · simp

private theorem shiftMatPoly_snoc {N m r : Nat} {R : Type*} [CommRing R] [Algebra ℝ R]
    (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k + 1 ≤ m)
    (f : Fin m → R) (c : Fin k → Fin r) (j : Fin r) :
    shiftMatPoly v hk f ((equivSnoc k r).symm (c, j)) =
      shiftMatPoly v (Nat.le_of_succ_le hk) f c -
        (rankOneVec (v ⟨k, hk⟩ j)).map (algebraMap ℝ R) := by
  dsimp only [shiftMatPoly]
  rw [Fin.sum_univ_castSucc]
  have hpref : ∑ l : Fin k, (rankOneVec (v (embedIdx hk l.castSucc)
        ((equivSnoc k r).symm (c, j) l.castSucc))).map (algebraMap ℝ R) =
      ∑ l : Fin k, (rankOneVec (v (embedIdx (Nat.le_of_succ_le hk) l) (c l))).map
        (algebraMap ℝ R) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have hs : (equivSnoc k r).symm (c, j) l.castSucc = c l := by
      simp [equivSnoc, l.isLt]
    simp only [embedIdx, Fin.val_castSucc, hs]
  have hlast : (rankOneVec (v (embedIdx hk (Fin.last k))
        ((equivSnoc k r).symm (c, j) (Fin.last k)))).map (algebraMap ℝ R) =
      (rankOneVec (v ⟨k, hk⟩ j)).map (algebraMap ℝ R) := by
    have hs : (equivSnoc k r).symm (c, j) (Fin.last k) = j := by
      simp [equivSnoc]
    have he : embedIdx hk (Fin.last k) = ⟨k, hk⟩ := Fin.ext rfl
    rw [hs, he]
  rw [hpref, hlast, sub_add_eq_sub_sub]

-- Step recurrence `P_{k+1} = P_k - ∂_k P_k` and `∂_i P_{k+1} = (B - ∂_k B)`.
private theorem ks2_step_recurrence {N m r : Nat} (hr : 1 ≤ r)
    (v : Fin m → Fin r → Fin N → ℝ) {k : Nat} (hk : k + 1 ≤ m)
    (w : Fin m → ℝ) :
    let hk0 : k ≤ m := Nat.le_of_succ_le hk
    let k₀ : Fin m := ⟨k, hk⟩
    ks2PAlg v hk w = ks2PAlg v hk0 w - ks2DPAlg v hk0 k₀ w ∧
    ∀ i : Fin m, ∀ x₀ : ℝ,
      let f : Fin m → Polynomial ℝ :=
        Function.update (fun l => Polynomial.C (w l)) k₀ (Polynomial.C x₀ + Polynomial.X)
      ∀ y : ℝ, ks2DPAlg v hk i (Function.update w k₀ (x₀ + y)) =
        (ks2DPAlg v hk0 i f - Polynomial.derivative (ks2DPAlg v hk0 i f)).eval y := by
  intro hk0 k₀
  have hr_fac : ((r : ℝ) ^ (k + 1))⁻¹ = ((r : ℝ) ^ k)⁻¹ * (1 / (r : ℝ)) := by
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    rw [pow_succ]; field_simp [hr0]
  refine ⟨?_, ?_⟩
  · have hP : ks2PAlg v hk w =
        ((r : ℝ) ^ (k + 1))⁻¹ * ∑ c' : Fin (k + 1) → Fin r,
          (shiftMatPoly v hk w c').det := rfl
    have hrew : ∑ c' : Fin (k + 1) → Fin r, (shiftMatPoly v hk w c').det =
        ∑ p : (Fin k → Fin r) × Fin r,
          ((shiftMatPoly v hk0 w p.1).det -
            ((shiftMatPoly v hk0 w p.1 + rankOneVec (v k₀ p.2)).det -
              (shiftMatPoly v hk0 w p.1).det)) := by
      rw [Fintype.sum_equiv (equivSnoc k r) _
        (fun p => (shiftMatPoly v hk w ((equivSnoc k r).symm p)).det) (fun c' => by simp)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with ⟨c, j⟩
      have hback : shiftMatPoly v hk w ((equivSnoc k r).symm (c, j)) =
          shiftMatPoly v hk0 w c + (-1 : ℝ) • rankOneVec (v k₀ j) := by
        rw [shiftMatPoly_snoc v hk w c j]
        exact Matrix.ext fun a b => by simp [sub_eq_add_neg, k₀]
      rw [hback, det_add_rankOne_linear]; ring
    rw [hP, hrew, Fintype.sum_prod_type]
    have hconst : ∀ c : Fin k → Fin r,
        (1 / (r : ℝ)) * ∑ j : Fin r, ((shiftMatPoly v hk0 w c).det -
          ((shiftMatPoly v hk0 w c + rankOneVec (v k₀ j)).det -
            (shiftMatPoly v hk0 w c).det)) =
        (shiftMatPoly v hk0 w c).det - (1 / (r : ℝ)) * ∑ j : Fin r,
          ((shiftMatPoly v hk0 w c + rankOneVec (v k₀ j)).det -
            (shiftMatPoly v hk0 w c).det) := fun c => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      congr 1; field_simp [hr0]
    have hsimp : ∑ x : Fin k → Fin r, ((1 / (r : ℝ)) * ∑ y : Fin r,
          ((shiftMatPoly v hk0 w x).det -
            ((shiftMatPoly v hk0 w x + rankOneVec (v k₀ y)).det -
              (shiftMatPoly v hk0 w x).det))) =
        ∑ x : Fin k → Fin r, ((shiftMatPoly v hk0 w x).det -
          (1 / (r : ℝ)) * ∑ y : Fin r,
            ((shiftMatPoly v hk0 w x + rankOneVec (v k₀ y)).det -
              (shiftMatPoly v hk0 w x).det)) :=
      Finset.sum_congr rfl fun c _ => hconst c
    simp only [ks2PAlg, ks2DPAlg, Algebra.algebraMap_self]
    rw [hr_fac, mul_assoc, Finset.mul_sum, hsimp, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [← Finset.mul_sum, ← mul_assoc, ← hr_fac]
      rfl
  · intro i x₀ f y
    have heval_f : Function.update w k₀ (x₀ + y) =
        fun l => (Polynomial.evalRingHom y) (f l) := by
      ext l
      by_cases hl : l = k₀
      · subst hl; simp [f]
      · simp [f, Function.update_of_ne hl]
    rw [heval_f, ← ks2DPAlg_map (Polynomial.evalRingHom y)
      (fun x => Polynomial.eval_C) v hk i f]
    change Polynomial.eval y (ks2DPAlg v hk i f) =
      Polynomial.eval y (ks2DPAlg v hk0 i f - Polynomial.derivative (ks2DPAlg v hk0 i f))
    congr 1
    have hmat_deriv : ∀ c : Fin k → Fin r, ∀ j : Fin r,
        Polynomial.C (1 / (r : ℝ)) * ∑ l : Fin r,
          (((shiftMatPoly v hk0 f c -
                (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ)) +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c -
              (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det)) =
        ((shiftMatPoly v hk0 f c +
            (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
          (shiftMatPoly v hk0 f c).det) -
        Polynomial.derivative
          ((shiftMatPoly v hk0 f c +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c).det) := fun c j => by
      have hterm : ∀ l : Fin r,
          ((shiftMatPoly v hk0 f c -
                (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ)) +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c -
              (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det) =
          ((shiftMatPoly v hk0 f c +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c).det) -
          (((shiftMatPoly v hk0 f c +
                (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ)) +
              (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det) -
           ((shiftMatPoly v hk0 f c +
              (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c).det)) := fun l => by
        let M := shiftMatPoly v hk0 f c
        let Rij := (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))
        let Rkl : Fin N → Polynomial ℝ := fun a => Polynomial.C (v k₀ l a)
        have hRkl : (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ)) = rankOneVec Rkl :=
          Matrix.ext fun a b => by simp [rankOneVec, Rkl]
        have hM1 : M - rankOneVec Rkl + Rij = (M + Rij) + (-1 : Polynomial ℝ) • rankOneVec Rkl :=
          Matrix.ext fun a b => by simp; ring
        have hM2 : M - rankOneVec Rkl = M + (-1 : Polynomial ℝ) • rankOneVec Rkl :=
          Matrix.ext fun a b => by simp; ring
        rw [hRkl, hM1, hM2, det_add_rankOne_linear (M + Rij) Rkl (-1),
          det_add_rankOne_linear M Rkl (-1)]
        ring
      have hl_sum : ∑ l : Fin r,
          ((shiftMatPoly v hk0 f c -
                (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ)) +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c -
              (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det) =
          (r : Polynomial ℝ) *
            ((shiftMatPoly v hk0 f c +
                (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
              (shiftMatPoly v hk0 f c).det) -
          ∑ l : Fin r,
            (((shiftMatPoly v hk0 f c +
                  (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ)) +
                (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det -
              (shiftMatPoly v hk0 f c +
                (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det) -
             ((shiftMatPoly v hk0 f c +
                (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det -
              (shiftMatPoly v hk0 f c).det)) := by
        rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
      have hconst : Polynomial.C (1 / (r : ℝ)) * ((r : Polynomial ℝ) *
          ((shiftMatPoly v hk0 f c +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c).det)) =
          (shiftMatPoly v hk0 f c +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c).det := by
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, show Polynomial.C (1 / (r : ℝ)) * (r : Polynomial ℝ) = 1 by
          rw [show (r : Polynomial ℝ) = Polynomial.C (r : ℝ) by simp, ← map_mul]; simp [hr0],
          one_mul]
      have hd0 := derivative_shiftMatPoly_add_det v hk0 k₀ x₀ w c 0
      have hd1 := derivative_shiftMatPoly_add_det v hk0 k₀ x₀ w c (rankOneVec (v i j))
      dsimp only at hd0 hd1
      have hz0 : (0 : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ (Polynomial ℝ)) = 0 :=
        Matrix.ext fun a b => by simp [Matrix.map_apply]
      rw [hz0, add_zero] at hd0
      have hder_eq : Polynomial.derivative
          ((shiftMatPoly v hk0 f c +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk0 f c).det) =
          Polynomial.C (1 / (r : ℝ)) * ∑ l : Fin r,
            (((shiftMatPoly v hk0 f c +
                  (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ)) +
                (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det -
              (shiftMatPoly v hk0 f c +
                (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det) -
             ((shiftMatPoly v hk0 f c +
                (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det -
              (shiftMatPoly v hk0 f c).det)) := by
        rw [Polynomial.derivative_sub, hd1, hd0]
        change Polynomial.C (1 / (r : ℝ)) * (∑ l : Fin r, _) -
          Polynomial.C (1 / (r : ℝ)) * (∑ l : Fin r, _) = _
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hl_sum, mul_sub, hconst, hder_eq]
    simp only [ks2DPAlg]
    have hpow : ((r : ℝ) ^ (k + 2))⁻¹ = ((r : ℝ) ^ (k + 1))⁻¹ * (1 / (r : ℝ)) := by
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      rw [pow_succ]; field_simp [hr0]
    have hlhs : algebraMap ℝ (Polynomial ℝ) ((r : ℝ) ^ (k + 2))⁻¹ *
          ∑ c' : Fin (k + 1) → Fin r, ∑ j : Fin r,
            ((shiftMatPoly v hk f c' +
                (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
              (shiftMatPoly v hk f c').det) =
        algebraMap ℝ (Polynomial ℝ) ((r : ℝ) ^ (k + 1))⁻¹ * ∑ c : Fin k → Fin r, ∑ j : Fin r,
          (Polynomial.C (1 / (r : ℝ)) * ∑ l : Fin r,
            ((shiftMatPoly v hk0 f c -
                  (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ)) +
                (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
              (shiftMatPoly v hk0 f c -
                (rankOneVec (v k₀ l)).map (algebraMap ℝ (Polynomial ℝ))).det)) := by
      rw [Fintype.sum_equiv (equivSnoc k r) _ (fun p => ∑ j : Fin r,
          ((shiftMatPoly v hk f ((equivSnoc k r).symm p) +
              (rankOneVec (v i j)).map (algebraMap ℝ (Polynomial ℝ))).det -
            (shiftMatPoly v hk f ((equivSnoc k r).symm p)).det)) (fun c' => by simp),
        Fintype.sum_prod_type]
      simp_rw [← Prod.eta _, shiftMatPoly_snoc v hk f]
      rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm]
      simp only [hpow, map_mul, mul_assoc, Finset.mul_sum]
      rfl
    rw [show k + 1 + 1 = k + 2 by omega, hlhs]
    conv_lhs =>
      arg 2; arg 2; intro c; arg 2; intro j
      rw [hmat_deriv c j]
    conv_lhs =>
      arg 2; arg 2; intro c
      rw [Finset.sum_sub_distrib]
    conv_lhs =>
      arg 2
      rw [Finset.sum_sub_distrib]
    rw [mul_sub, Polynomial.derivative_mul,
      show Polynomial.derivative (algebraMap ℝ (Polynomial ℝ) ((r : ℝ) ^ (k + 1))⁻¹) = 0 from
        Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_sum]
    congr 2
    rw [Finset.sum_congr rfl fun c _ => Polynomial.derivative_sum]

-- Flattened vector family over `Fin (m * r)`.
private def flatVec {N m r : Nat} (v : Fin m → Fin r → Fin N → ℝ) (p : Fin (m * r)) : Fin N → ℝ :=
  v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

-- Multilinear weighted determinant polynomial `P_W(s)` over `Fin (m * r) → ℂ`.
private noncomputable def ks2MultW {N m r : Nat} (v : Fin m → Fin r → Fin N → ℝ)
    {k : Nat} (hk : k ≤ m) (W : Fin k → Fin r → ℝ) (s : Fin (m * r) → ℂ) : ℂ :=
  ∑ c : Fin k → Fin r, (∏ l : Fin k, (W l (c l) : ℂ)) *
    (∑ p : Fin (m * r), s p • (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ) -
      ∑ l : Fin k, (rankOneVec (v (embedIdx hk l) (c l))).map (algebraMap ℝ ℂ)).det

-- Entry-wise multiaffine expansion of `ks2MultW` in coordinate `q : Fin (m * r)`.
private theorem ks2MultW_affine {N m r : Nat} (v : Fin m → Fin r → Fin N → ℝ)
    {k : Nat} (hk : k ≤ m) (W : Fin k → Fin r → ℝ) (q : Fin (m * r)) (s : Fin (m * r) → ℂ) :
    ∃ a b : ℂ, ∀ z : ℂ, ks2MultW v hk W (Function.update s q z) = a + z * b := by
  let u : Fin N → ℂ := fun i => (flatVec v q i : ℂ)
  let B : (Fin k → Fin r) → Matrix (Fin N) (Fin N) ℂ := fun c =>
    (∑ p ∈ Finset.univ.erase q, s p • (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ)) -
      ∑ l : Fin k, (rankOneVec (v (embedIdx hk l) (c l))).map (algebraMap ℝ ℂ)
  refine ⟨∑ c : Fin k → Fin r, (∏ l : Fin k, (W l (c l) : ℂ)) * (B c).det,
    ∑ c : Fin k → Fin r, (∏ l : Fin k, (W l (c l) : ℂ)) *
      ((B c + rankOneVec u).det - (B c).det), fun z => ?_⟩
  simp only [ks2MultW, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hmat : (∑ p : Fin (m * r), Function.update s q z p •
        (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ)) -
      ∑ l : Fin k, (rankOneVec (v (embedIdx hk l) (c l))).map (algebraMap ℝ ℂ) =
      B c + z • rankOneVec u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q), Function.update_self]
    have her : ∑ p ∈ Finset.univ.erase q, Function.update s q z p •
          (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ) =
        ∑ p ∈ Finset.univ.erase q, s p • (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ) :=
      Finset.sum_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
    have hu : (rankOneVec (flatVec v q)).map (algebraMap ℝ ℂ) = rankOneVec u :=
      Matrix.ext fun a b => by simp [rankOneVec, u]
    rw [her, hu]; dsimp only [B]; abel
  rw [hmat, det_add_rankOne_linear (B c) u z]; ring

-- Upper-half-plane nonvanishing of `ks2MultW` for isotropic vector families and probability weights.
private theorem ks2MultW_uhp {N m r : Nat} (hr : 1 ≤ r) (v : Fin m → Fin r → Fin N → ℝ)
    (hiso : ∑ i : Fin m, avgMat v i = 1) :
    ∀ (k : Nat) (hk : k ≤ m) (W : Fin k → Fin r → ℝ),
      (∀ l j, 0 ≤ W l j) → (∀ l, ∑ j : Fin r, W l j = 1) →
      ∀ s : Fin (m * r) → ℂ, (∀ p, 0 < (s p).im) → ks2MultW v hk W s ≠ 0 := by
  intro k
  induction k with
  | zero =>
      intro hk W _ _ s hs hdet0
      have huniq : ks2MultW v hk W s =
          (∑ p : Fin (m * r), s p • (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ)).det := by
        simp [ks2MultW]
      rw [huniq] at hdet0
      obtain ⟨w, hw0, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have him0 : (dotProduct (star w) ((∑ p : Fin (m * r), s p •
          (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ)) *ᵥ w)).im = 0 := by
        rw [hMw, dotProduct_zero, Complex.zero_im]
      have hquad : ∀ u : Fin N → ℝ,
          dotProduct (star w) (((rankOneVec u).map (algebraMap ℝ ℂ)) *ᵥ w) =
            ((Complex.normSq (∑ a : Fin N, (u a : ℂ) * w a) : ℝ) : ℂ) := fun u => by
        rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
        simp only [dotProduct, Matrix.mulVec, rankOneVec, Matrix.map_apply, Matrix.of_apply,
          Pi.star_apply, map_mul, Complex.conj_ofReal, Complex.coe_algebraMap, Complex.star_def]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by push_cast; ring
      have hsum_im : (dotProduct (star w) ((∑ p : Fin (m * r), s p •
            (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ)) *ᵥ w)).im =
          ∑ p : Fin (m * r), (s p).im *
            Complex.normSq (∑ a : Fin N, (flatVec v p a : ℂ) * w a) := by
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.im_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      have hwnorm : 0 < ∑ a : Fin N, Complex.normSq (w a) := by
        obtain ⟨a₀, ha₀⟩ : ∃ a, w a ≠ 0 := by
          by_contra hall; push Not at hall; exact hw0 (funext hall)
        exact Finset.sum_pos' (fun a _ => Complex.normSq_nonneg _)
          ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
      have hiso_quad : ∑ p : Fin (m * r), Complex.normSq (∑ a : Fin N,
            (flatVec v p a : ℂ) * w a) = (r : ℝ) * ∑ a : Fin N, Complex.normSq (w a) := by
        have hre : (dotProduct (star w) ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ w)).re =
            ∑ a : Fin N, Complex.normSq (w a) := by
          simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum,
            Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
        have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) =
            ((1 / (r : ℝ) : ℝ) : ℂ) • ∑ p : Fin (m * r),
              (rankOneVec (flatVec v p)).map (algebraMap ℝ ℂ) := by
          have h1r : (1 : Matrix (Fin N) (Fin N) ℝ) = ∑ i : Fin m, avgMat v i := hiso.symm
          rw [show (1 : Matrix (Fin N) (Fin N) ℂ) = (1 : Matrix (Fin N) (Fin N) ℝ).map
            (algebraMap ℝ ℂ) from Matrix.ext fun a b => by
              by_cases hab : a = b <;> simp [Matrix.one_apply, hab], h1r]
          refine Matrix.ext fun a b => ?_
          simp only [avgMat, flatVec, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, Complex.coe_algebraMap, ← Finset.mul_sum]
          rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
          push_cast; rfl
        rw [h1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
          dotProduct_sum] at hre
        simp_rw [hquad] at hre
        rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr0] at hre; linarith
      have hpos_all : 0 < ∑ p : Fin (m * r),
          Complex.normSq (∑ a : Fin N, (flatVec v p a : ℂ) * w a) := by
        rw [hiso_quad]; positivity
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos_all)
      have hpos_sum : 0 < ∑ p : Fin (m * r), (s p).im *
          Complex.normSq (∑ a : Fin N, (flatVec v p a : ℂ) * w a) :=
        Finset.sum_pos' (fun p _ => mul_nonneg (le_of_lt (hs p)) (Complex.normSq_nonneg _))
          ⟨p₀, Finset.mem_univ p₀,
            mul_pos (hs p₀) (lt_of_le_of_ne (Complex.normSq_nonneg _) hp₀.symm)⟩
      linarith [hsum_im, him0]
  | succ k ih =>
      intro hk W hW0 hW1 s hs
      let hk0 : k ≤ m := Nat.le_of_succ_le hk
      let W0 : Fin k → Fin r → ℝ := fun l => W ⟨l.1, Nat.lt_succ_of_lt l.isLt⟩
      have hG0 : ks2MultW v hk0 W0 s ≠ 0 :=
        ih hk0 W0 (fun l => hW0 _) (fun l => hW1 _) s hs
      let qj : Fin r → Fin (m * r) := fun j => finProdFinEquiv (⟨k, hk⟩, j)
      let diff : Fin r → ℂ := fun j =>
        ks2MultW v hk0 W0 (Function.update s (qj j) (s (qj j) + 1)) - ks2MultW v hk0 W0 s
      have hstep : ks2MultW v hk W s =
          ks2MultW v hk0 W0 s * (1 - ∑ j : Fin r, (W ⟨k, Nat.lt_succ_self k⟩ j : ℂ) *
            (diff j / ks2MultW v hk0 W0 s)) := by
        have hsplit : ks2MultW v hk W s = ∑ j : Fin r, (W ⟨k, Nat.lt_succ_self k⟩ j : ℂ) *
            (ks2MultW v hk0 W0 s - diff j) := by
          unfold ks2MultW
          rw [Fintype.sum_equiv (equivSnoc k r) _ (fun p =>
            (∏ l : Fin (k + 1), (W l ((equivSnoc k r).symm p l) : ℂ)) *
              (∑ q : Fin (m * r), s q • (rankOneVec (flatVec v q)).map (algebraMap ℝ ℂ) -
                ∑ l : Fin (k + 1), (rankOneVec (v (embedIdx hk l)
                  ((equivSnoc k r).symm p l))).map (algebraMap ℝ ℂ)).det)
            (fun _ => by simp), Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [diff, ks2MultW]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hprod : ∏ l : Fin (k + 1), (W l ((equivSnoc k r).symm (c, j) l) : ℂ) =
              (W ⟨k, Nat.lt_succ_self k⟩ j : ℂ) * ∏ l : Fin k, (W0 l (c l) : ℂ) := by
            rw [Fin.prod_univ_castSucc, mul_comm]
            congr 1
            · simp [equivSnoc]; rfl
            · refine Finset.prod_congr rfl fun l _ => by simp [equivSnoc, W0, l.isLt]; rfl
          let M := ∑ q : Fin (m * r), s q • (rankOneVec (flatVec v q)).map (algebraMap ℝ ℂ) -
              ∑ l : Fin k, (rankOneVec (v (embedIdx hk0 l) (c l))).map (algebraMap ℝ ℂ)
          let uj : Fin N → ℂ := fun a => (v ⟨k, hk⟩ j a : ℂ)
          have hM1 : (∑ q : Fin (m * r), s q • (rankOneVec (flatVec v q)).map (algebraMap ℝ ℂ) -
              ∑ l : Fin (k + 1), (rankOneVec (v (embedIdx hk l)
                ((equivSnoc k r).symm (c, j) l))).map (algebraMap ℝ ℂ)) =
              M + (-1 : ℂ) • rankOneVec uj := by
            rw [Fin.sum_univ_castSucc]
            have hp1 : ∑ l : Fin k, (rankOneVec (v (embedIdx hk l.castSucc)
                  ((equivSnoc k r).symm (c, j) l.castSucc))).map (algebraMap ℝ ℂ) =
                ∑ l : Fin k, (rankOneVec (v (embedIdx hk0 l) (c l))).map (algebraMap ℝ ℂ) :=
              Finset.sum_congr rfl fun l _ => by
                simp only [embedIdx, Fin.val_castSucc, show (equivSnoc k r).symm (c, j)
                  l.castSucc = c l by simp [equivSnoc, l.isLt]]
            have hp2 : (rankOneVec (v (embedIdx hk (Fin.last k))
                  ((equivSnoc k r).symm (c, j) (Fin.last k)))).map (algebraMap ℝ ℂ) =
                rankOneVec uj := Matrix.ext fun a b => by
              simp [equivSnoc, embedIdx, rankOneVec, uj]
            rw [hp1, hp2]; exact Matrix.ext fun a b => by simp [M]; ring
          have hM2 : (∑ q : Fin (m * r), Function.update s (qj j) (s (qj j) + 1) q •
                (rankOneVec (flatVec v q)).map (algebraMap ℝ ℂ) -
              ∑ l : Fin k, (rankOneVec (v (embedIdx hk0 l) (c l))).map (algebraMap ℝ ℂ)) =
              M + rankOneVec uj := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (qj j)),
              Function.update_self]
            have her : ∑ q ∈ Finset.univ.erase (qj j), Function.update s (qj j) (s (qj j) + 1) q •
                  (rankOneVec (flatVec v q)).map (algebraMap ℝ ℂ) =
                ∑ q ∈ Finset.univ.erase (qj j), s q •
                  (rankOneVec (flatVec v q)).map (algebraMap ℝ ℂ) :=
              Finset.sum_congr rfl fun q hq => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
            have hq_u : (rankOneVec (flatVec v (qj j))).map (algebraMap ℝ ℂ) = rankOneVec uj :=
              Matrix.ext fun a b => by simp [flatVec, qj, rankOneVec, uj]
            rw [her, hq_u, add_smul, one_smul]
            have hM_un : M = s (qj j) • rankOneVec uj +
                (∑ q ∈ Finset.univ.erase (qj j), s q •
                  (rankOneVec (flatVec v q)).map (algebraMap ℝ ℂ)) -
                ∑ l : Fin k, (rankOneVec (v (embedIdx hk0 l) (c l))).map (algebraMap ℝ ℂ) := by
              dsimp only [M]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (qj j)), hq_u]
            rw [hM_un]; abel
          rw [hprod, hM1, hM2, det_add_rankOne_linear M uj (-1)]; ring
        rw [hsplit]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
          show (∑ j : Fin r, (W ⟨k, Nat.lt_succ_self k⟩ j : ℂ)) = 1 by
            rw [← Complex.ofReal_sum, hW1]; simp, one_mul, mul_one, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by field_simp [hG0]
      rw [hstep]
      refine mul_ne_zero hG0 ?_
      have hratio_im : ∀ j : Fin r, (diff j / ks2MultW v hk0 W0 s).im ≤ 0 ∧
          (diff j ≠ 0 → (diff j / ks2MultW v hk0 W0 s).im < 0) := fun j => by
        obtain ⟨a, b, hab⟩ := ks2MultW_affine v hk0 W0 (qj j) s
        have hG_eq : ks2MultW v hk0 W0 s = a + s (qj j) * b := by
          simpa [Function.update_eq_self] using hab (s (qj j))
        have hdiff_eq : diff j = b := by
          dsimp only [diff]; rw [hab (s (qj j) + 1), hG_eq]; ring
        rw [hdiff_eq]
        by_cases hb0 : b = 0
        · subst hb0; simp
        · have hneg_im : 0 < (ks2MultW v hk0 W0 s / b).im := by
            let z₀ : ℂ := -a / b
            have hz_root : ks2MultW v hk0 W0 (Function.update s (qj j) z₀) = 0 := by
              rw [hab z₀]; dsimp only [z₀]; field_simp [hb0]; ring
            have hz_le : z₀.im ≤ 0 := by
              by_contra hgt
              exact ih hk0 W0 (fun l => hW0 _) (fun l => hW1 _) (Function.update s (qj j) z₀)
                (fun p => by
                  by_cases hp : p = qj j
                  · subst hp; simpa using lt_of_not_ge hgt
                  · rw [Function.update_of_ne hp]; exact hs p) hz_root
            have hdiv : ks2MultW v hk0 W0 s / b = s (qj j) - z₀ := by
              rw [hG_eq]; dsimp only [z₀]; field_simp [hb0]; ring
            rw [hdiv, Complex.sub_im]; linarith [hs (qj j)]
          have hlt : (b / ks2MultW v hk0 W0 s).im < 0 := by
            rw [show b / ks2MultW v hk0 W0 s = (ks2MultW v hk0 W0 s / b)⁻¹ by field_simp [hb0, hG0]]
            exact complex_inv_im_neg hneg_im
          exact ⟨le_of_lt hlt, fun _ => hlt⟩
      by_cases hall : ∀ j : Fin r, W ⟨k, Nat.lt_succ_self k⟩ j = 0 ∨ diff j = 0
      · have hz : ∑ j : Fin r, (W ⟨k, Nat.lt_succ_self k⟩ j : ℂ) *
            (diff j / ks2MultW v hk0 W0 s) = 0 :=
          Finset.sum_eq_zero fun j _ => by rcases hall j with h0 | h0 <;> simp [h0]
        rw [hz, sub_zero]; exact one_ne_zero
      · push Not at hall
        obtain ⟨j₀, hWj₀, hdj₀⟩ := hall
        have hpos_im : 0 < (1 - ∑ j : Fin r, (W ⟨k, Nat.lt_succ_self k⟩ j : ℂ) *
            (diff j / ks2MultW v hk0 W0 s)).im := by
          rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.im_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
          · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, neg_nonneg]
            exact mul_nonpos_of_nonneg_of_nonpos (hW0 _ j) (hratio_im j).1
          · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, neg_pos]
            exact mul_neg_of_pos_of_neg
              (lt_of_le_of_ne (hW0 _ j₀) (Ne.symm hWj₀)) ((hratio_im j₀).2 hdj₀)
        intro h0; rw [h0, Complex.zero_im] at hpos_im; linarith

-- Univariate affine specialization of `ks2MultW`: if nonzero, it has no upper-half-plane roots.
private theorem ks2MultW_poly_uhp {N m r : Nat} (hr : 1 ≤ r) (v : Fin m → Fin r → Fin N → ℝ)
    (hiso : ∑ i : Fin m, avgMat v i = 1) {k : Nat} (hk : k ≤ m) (W : Fin k → Fin r → ℝ)
    (hW0 : ∀ l j, 0 ≤ W l j) (hW1 : ∀ l, ∑ j : Fin r, W l j = 1)
    (a : Fin (m * r) → ℝ) (ha : ∀ p, 0 ≤ a p) (b : Fin (m * r) → ℂ) (hb : ∀ p, 0 ≤ (b p).im) :
    let F : (Fin (m * r) → ℂ) → Polynomial ℂ := fun t =>
      ∑ c : Fin k → Fin r, Polynomial.C (∏ l : Fin k, (W l (c l) : ℂ)) *
        (∑ p : Fin (m * r), (Polynomial.C (a p : ℂ) * Polynomial.X + Polynomial.C (b p + t p)) •
            (rankOneVec (flatVec v p)).map (algebraMap ℝ (Polynomial ℂ)) -
          ∑ l : Fin k, (rankOneVec (v (embedIdx hk l) (c l))).map
            (algebraMap ℝ (Polynomial ℂ))).det
    F 0 ≠ 0 → ∀ z : ℂ, 0 < z.im → (F 0).eval z ≠ 0 := by
  intro F hF0
  have heval : ∀ t z, (F t).eval z = ks2MultW v hk W (fun p => (a p : ℂ) * z + b p + t p) := by
    intro t z
    simp only [F, ks2MultW, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
    rw [← Polynomial.coe_evalRingHom, map_det_ringHom (Polynomial.evalRingHom z)]
    congr 1; refine Matrix.ext fun i j => ?_
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ), Polynomial.eval_finsetSum, add_assoc]
  refine eval_zero_uhp_of_multiaffine_ne_zero F ?_ ?_ hF0
  · intro t q w
    let u : Fin N → Polynomial ℂ := fun i => Polynomial.C (flatVec v q i : ℂ)
    let B : (Fin k → Fin r) → Matrix (Fin N) (Fin N) (Polynomial ℂ) := fun c =>
      (Polynomial.C (a q : ℂ) * Polynomial.X + Polynomial.C (b q)) • rankOneVec u +
      (∑ p ∈ Finset.univ.erase q, (Polynomial.C (a p : ℂ) * Polynomial.X +
          Polynomial.C (b p + t p)) • (rankOneVec (flatVec v p)).map (algebraMap ℝ (Polynomial ℂ))) -
        ∑ l : Fin k, (rankOneVec (v (embedIdx hk l) (c l))).map (algebraMap ℝ (Polynomial ℂ))
    have hlin : ∀ z : ℂ, F (Function.update t q z) =
        ∑ c : Fin k → Fin r, Polynomial.C (∏ l : Fin k, (W l (c l) : ℂ)) *
          ((B c).det + Polynomial.C z * ((B c + rankOneVec u).det - (B c).det)) := fun z => by
      refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
      have hmat : (∑ p : Fin (m * r), (Polynomial.C (a p : ℂ) * Polynomial.X +
              Polynomial.C (b p + Function.update t q z p)) •
            (rankOneVec (flatVec v p)).map (algebraMap ℝ (Polynomial ℂ))) -
          ∑ l : Fin k, (rankOneVec (v (embedIdx hk l) (c l))).map (algebraMap ℝ (Polynomial ℂ)) =
          B c + Polynomial.C z • rankOneVec u := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q), Function.update_self]
        have her : ∑ p ∈ Finset.univ.erase q, (Polynomial.C (a p : ℂ) * Polynomial.X +
                Polynomial.C (b p + Function.update t q z p)) •
              (rankOneVec (flatVec v p)).map (algebraMap ℝ (Polynomial ℂ)) =
            ∑ p ∈ Finset.univ.erase q, (Polynomial.C (a p : ℂ) * Polynomial.X +
                Polynomial.C (b p + t p)) •
              (rankOneVec (flatVec v p)).map (algebraMap ℝ (Polynomial ℂ)) :=
          Finset.sum_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
        have hu : (rankOneVec (flatVec v q)).map (algebraMap ℝ (Polynomial ℂ)) = rankOneVec u :=
          Matrix.ext fun i j => by simp [rankOneVec, u]
        rw [her, hu, map_add, ← add_assoc, add_smul]; dsimp only [B]; abel
      rw [hmat, det_add_rankOne_linear (B c) u (Polynomial.C z)]
    rw [hlin w, hlin 0, hlin 1]
    simp only [map_zero, zero_mul, add_zero, map_one, one_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    generalize (B c).det = d0; generalize (B c + rankOneVec u).det = d1; ring
  · intro z t hz ht
    rw [heval]
    refine ks2MultW_uhp hr v hiso k hk W hW0 hW1 _ fun p => ?_
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    linarith [mul_nonneg (ha p) (le_of_lt hz), hb p, ht p]

-- Real-rootedness and Herglotz ratio property for `ks2PAlg` / `ks2DPAlg` along coordinate `q`.
private theorem ks2PAlg_line_splits_and_herglotz {N m r : Nat} (hr : 1 ≤ r)
    (v : Fin m → Fin r → Fin N → ℝ) (hiso : ∑ i : Fin m, avgMat v i = 1)
    {k : Nat} (hk : k ≤ m) (q : Fin m) (x₀ : ℝ) (w : Fin m → ℝ)
    (hA0 : ks2PAlg v hk (Function.update (fun l => Polynomial.C (w l)) q
      (Polynomial.C x₀ + Polynomial.X)) ≠ 0) :
    let f : Fin m → Polynomial ℝ :=
      Function.update (fun l => Polynomial.C (w l)) q (Polynomial.C x₀ + Polynomial.X)
    (ks2PAlg v hk f).Splits ∧
    ∀ i : Fin m, i ≠ q → ∀ y : ℂ, 0 < y.im →
      (((ks2DPAlg v hk i f).map (algebraMap ℝ ℂ)).eval y /
        ((ks2PAlg v hk f).map (algebraMap ℝ ℂ)).eval y).im ≤ 0 := by
  intro f
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  let W : Fin k → Fin r → ℝ := fun _ _ => 1 / (r : ℝ)
  have hW0 : ∀ l j, 0 ≤ W l j := fun _ _ => by positivity
  have hW1 : ∀ l, ∑ j : Fin r, W l j = 1 := fun _ => by simp [W, Finset.sum_const, hr0]
  have hlink : ∀ (a : Fin m → ℝ) (b : Fin m → ℂ),
      ks2PAlg v hk (fun l => Polynomial.C (a l : ℂ) * Polynomial.X + Polynomial.C (b l)) =
      ∑ c : Fin k → Fin r, Polynomial.C (∏ l : Fin k, (W l (c l) : ℂ)) *
        (∑ p : Fin (m * r), (Polynomial.C ((a (finProdFinEquiv.symm p).1 / r : ℝ) : ℂ) *
              Polynomial.X + Polynomial.C (b (finProdFinEquiv.symm p).1 / (r : ℂ) + 0)) •
            (rankOneVec (flatVec v p)).map (algebraMap ℝ (Polynomial ℂ)) -
          ∑ l : Fin k, (rankOneVec (v (embedIdx hk l) (c l))).map
            (algebraMap ℝ (Polynomial ℂ))).det := fun a b => by
    unfold ks2PAlg
    have hprod : ∀ c : Fin k → Fin r,
        Polynomial.C (∏ l : Fin k, (W l (c l) : ℂ)) =
          algebraMap ℝ (Polynomial ℂ) ((r : ℝ) ^ k)⁻¹ := fun _ => by
      simp only [W, Finset.prod_const, Finset.card_fin, one_div]
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ), Polynomial.algebraMap_eq]
      congr 1; push_cast; rw [inv_pow]
    simp_rw [hprod, ← Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun c _ => congrArg Matrix.det ?_
    refine Matrix.ext fun i j => ?_
    simp only [shiftMatPoly, avgMat, flatVec, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, add_zero, map_sum, map_mul]
    congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.symm_apply_apply]
    change (Polynomial.C (a l : ℂ) * Polynomial.X + Polynomial.C (b l)) *
        (Polynomial.C ((1 / (r : ℝ) : ℝ) : ℂ) * _) =
      (Polynomial.C (((a l / (r : ℝ) : ℝ) : ℂ)) * Polynomial.X +
        Polynomial.C (b l / (r : ℂ))) * _
    rw [show ((a l / (r : ℝ) : ℝ) : ℂ) = (a l : ℂ) * ((1 / (r : ℝ) : ℝ) : ℂ) by
      push_cast; ring,
      show b l / (r : ℂ) = b l * ((1 / (r : ℝ) : ℝ) : ℂ) by push_cast; ring,
      map_mul, map_mul]
    ring
  have hmap_A : (ks2PAlg v hk f).map (algebraMap ℝ ℂ) =
      ks2PAlg v hk (fun l => Polynomial.C (((if l = q then (1 : ℝ) else 0 : ℝ) : ℂ)) *
        Polynomial.X + Polynomial.C (if l = q then (x₀ : ℂ) else (w l : ℂ))) := by
    rw [← Polynomial.coe_mapRingHom, ks2PAlg_map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
      (fun x => by change Polynomial.map (algebraMap ℝ ℂ) (Polynomial.C x) = Polynomial.C (x : ℂ)
                   simp)]
    apply congrArg (ks2PAlg v hk); funext l
    by_cases hl : l = q
    · subst hl; simp [f, add_comm]
    · simp [f, hl]
  have hA_uhp : ∀ z : ℂ, 0 < z.im → ((ks2PAlg v hk f).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    have hA_ne : (ks2PAlg v hk f).map (algebraMap ℝ ℂ) ≠ 0 := fun h0 =>
      hA0 (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0))
    have hlnk := hlink (fun l => if l = q then 1 else 0) (fun l => if l = q then x₀ else w l)
    rw [hmap_A, hlnk] at hA_ne ⊢
    exact ks2MultW_poly_uhp hr v hiso hk W hW0 hW1
      (fun p => (if (finProdFinEquiv.symm p).1 = q then (1 : ℝ) else 0) / r)
      (fun p => by split_ifs <;> positivity)
      (fun p => (if (finProdFinEquiv.symm p).1 = q then (x₀ : ℂ)
        else (w (finProdFinEquiv.symm p).1 : ℂ)) / r)
      (fun p => by split_ifs <;> simp [Complex.div_im]) hA_ne
  refine ⟨real_splits_of_no_uhp_roots _ hA_uhp, fun i hiq y hy => ?_⟩
  let wy : Fin m → ℂ := Function.update (fun l => (w l : ℂ)) q ((x₀ : ℂ) + y)
  let fy : Fin m → Polynomial ℂ :=
    Function.update (fun l => Polynomial.C (wy l)) i (Polynomial.C (w i : ℂ) + Polynomial.X)
  let Q : Polynomial ℂ := ks2PAlg v hk fy
  have hQ_eq : Q = ks2PAlg v hk (fun l =>
      Polynomial.C ((if l = i then (1 : ℝ) else 0 : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C (wy l)) := by
    dsimp only [Q]; apply congrArg (ks2PAlg v hk); funext l
    by_cases hl : l = i
    · subst hl; simp [fy, wy, Function.update_of_ne hiq, add_comm]
    · simp [fy, hl]
  have hev : ∀ (z : ℂ) (x : ℝ),
      (Polynomial.evalRingHom z) (algebraMap ℝ (Polynomial ℂ) x) = algebraMap ℝ ℂ x := fun z x => by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ), Polynomial.algebraMap_eq]
    exact Polynomial.eval_C
  have hQ0 : Q.eval 0 = ((ks2PAlg v hk f).map (algebraMap ℝ ℂ)).eval y := by
    rw [hmap_A, ← Polynomial.coe_evalRingHom, ← Polynomial.coe_evalRingHom]
    dsimp only [Q]
    rw [ks2PAlg_map (Polynomial.evalRingHom (0 : ℂ)) (hev 0),
      ks2PAlg_map (Polynomial.evalRingHom y) (hev y)]
    apply congrArg (ks2PAlg v hk); funext l
    by_cases hli : l = i
    · subst hli; simp [fy, hiq]
    · by_cases hlq : l = q
      · subst hlq; simp [fy, wy, hli, add_comm]
      · simp [fy, wy, hli, hlq]
  have hQd0 : (Polynomial.derivative Q).eval 0 =
      ((ks2DPAlg v hk i f).map (algebraMap ℝ ℂ)).eval y := by
    have hd := derivative_ks2PAlg (K := ℂ) hr v hk i (w i : ℂ) wy
    dsimp only at hd; rw [show Q = ks2PAlg v hk fy from rfl, hd,
      ← Polynomial.coe_evalRingHom,
      ks2DPAlg_map (Polynomial.evalRingHom (0 : ℂ)) (hev 0),
      ← Polynomial.coe_mapRingHom,
      ks2DPAlg_map (Polynomial.mapRingHom (algebraMap ℝ ℂ)) (fun x => by
        change Polynomial.map (algebraMap ℝ ℂ) (Polynomial.C x) = Polynomial.C (x : ℂ); simp),
      ← Polynomial.coe_evalRingHom,
      ks2DPAlg_map (Polynomial.evalRingHom y) (hev y)]
    apply congrArg (ks2DPAlg v hk i); funext l
    by_cases hli : l = i
    · subst hli; simp [f, hiq]
    · by_cases hlq : l = q
      · subst hlq; simp [wy, f, hli]
      · simp [wy, f, hli, hlq]
  have hQ0_ne : Q.eval 0 ≠ 0 := by rw [hQ0]; exact hA_uhp y hy
  have hQ_ne : Q ≠ 0 := fun h0 => hQ0_ne (by simp [h0])
  have hQ_uhp : ∀ z : ℂ, 0 < z.im → Q.eval z ≠ 0 := by
    rw [hQ_eq, hlink (fun l => if l = i then 1 else 0) wy] at hQ_ne ⊢
    refine ks2MultW_poly_uhp hr v hiso hk W hW0 hW1
      (fun p => (if (finProdFinEquiv.symm p).1 = i then (1 : ℝ) else 0) / r)
      (fun p => by split_ifs <;> positivity)
      (fun p => wy (finProdFinEquiv.symm p).1 / r) (fun p => ?_) hQ_ne
    have hwi_im : 0 ≤ (wy (finProdFinEquiv.symm p).1).im := by
      dsimp only [wy]
      by_cases hq : (finProdFinEquiv.symm p).1 = q
      · rw [hq, Function.update_self]; simp [le_of_lt hy]
      · rw [Function.update_of_ne hq]; simp
    rw [show wy (finProdFinEquiv.symm p).1 / (r : ℂ) =
      wy (finProdFinEquiv.symm p).1 * (((r : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact mul_nonneg hwi_im (by positivity)
  rw [← hQ0, ← hQd0, splits_deriv_div_self Q hQ_ne (IsAlgClosed.splits Q) 0 hQ0_ne]
  suffices H : ∀ S : Multiset ℂ, (∀ rt ∈ S, rt.im ≤ 0) →
      ((S.map fun r_rt : ℂ => (0 - r_rt)⁻¹).sum).im ≤ 0 from
    H Q.roots fun rt hrt => by
      by_contra hgt; exact hQ_uhp rt (lt_of_not_ge hgt) (Polynomial.isRoot_of_mem_roots hrt)
  intro S
  induction S using Multiset.induction with
  | empty => intro _; simp
  | cons a s ih =>
      intro hS
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
      have ha_im : ((0 - a)⁻¹).im ≤ 0 := by
        rw [zero_sub, inv_neg, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_nonpos_of_nonpos_of_nonneg (hS a (Multiset.mem_cons_self a s))
          (Complex.normSq_nonneg a)
      linarith [ih fun rt hrt => hS rt (Multiset.mem_cons_of_mem hrt)]

-- Multivariate barrier induction: `ks2PAlg v le_rfl (fun _ => x) > 0` for `x ≥ (1 + √δ)^2`.
private theorem ks2_barrier_induction {N m r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (v : Fin m → Fin r → Fin N → ℝ) (hiso : ∑ i : Fin m, avgMat v i = 1)
    {δ : ℝ} (hnorm : ∀ i j, dotProduct (v i j) (v i j) ≤ δ) :
    ∀ x : ℝ, (1 + Real.sqrt δ) ^ 2 ≤ x → 0 < ks2PAlg v le_rfl (fun _ => x) := by
  have hδ : 0 < δ := by
    let e₀ : Fin N := ⟨0, hN⟩
    have h1 : (1 : ℝ) = ∑ i : Fin m, (1 / (r : ℝ)) * ∑ j : Fin r, (v i j e₀) ^ 2 := by
      have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M e₀ e₀) hiso.symm
      simpa only [Matrix.one_apply_eq, Matrix.sum_apply, avgMat, Matrix.smul_apply, smul_eq_mul,
        rankOneVec, Matrix.of_apply, sq] using he
    have hle : (1 : ℝ) ≤ (m : ℝ) * δ := by
      rw [h1]
      calc ∑ i : Fin m, (1 / (r : ℝ)) * ∑ j : Fin r, (v i j e₀) ^ 2
          ≤ ∑ i : Fin m, (1 / (r : ℝ)) * ∑ j : Fin r, δ :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ => le_trans (by
                have hsq : (v i j e₀) ^ 2 ≤ ∑ a : Fin N, v i j a * v i j a := by
                  rw [sq]
                  exact Finset.single_le_sum (fun a _ => mul_self_nonneg (v i j a))
                    (Finset.mem_univ e₀)
                exact hsq) (hnorm i j)) (by positivity)
        _ = (m : ℝ) * δ := by
            have hr0 : (r : ℝ) ≠ 0 := by positivity
            simp [Finset.sum_const, hr0]
    by_contra hle0; push Not at hle0
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hle0]
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  let t₀ : ℝ := δ + Real.sqrt δ
  let ϕ : ℝ := δ / t₀
  let Δ : ℝ := Real.sqrt δ + 1
  have ht₀ : 0 < t₀ := by positivity
  have hϕ1 : ϕ < 1 := (div_lt_one ht₀).mpr (by dsimp only [t₀]; linarith)
  have hΔ : 0 < Δ := by positivity
  have hinvϕ : 1 / (1 - ϕ) = Δ := by
    have h1m : 1 - ϕ = Real.sqrt δ / t₀ := by dsimp only [ϕ, t₀]; field_simp [ne_of_gt ht₀]; ring
    rw [h1m, one_div, inv_div]; dsimp only [t₀, Δ]
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ)
    field_simp [ne_of_gt hsδ]; nlinarith
  have htΔ : t₀ + Δ = (1 + Real.sqrt δ) ^ 2 := by
    dsimp only [t₀, Δ]; nlinarith [Real.sq_sqrt (le_of_lt hδ)]
  let boxPt : Nat → Fin m → ℝ := fun k l => if l.1 < k then t₀ + Δ else t₀
  have hmono : ∀ (k : Nat) (hk : k ≤ m)
      (hpos : ∀ w, (∀ l, boxPt k l ≤ w l) → 0 < ks2PAlg v hk w)
      (q : Fin m) (w₁ w₂ : Fin m → ℝ),
      (∀ l, boxPt k l ≤ w₁ l) → (∀ l, w₁ l ≤ w₂ l) →
      ks2Barrier v hk q w₂ ≤ ks2Barrier v hk q w₁ := fun k hk hpos q w₁ w₂ hw₁ hw₁₂ => by
    suffices H : ∀ (j : Nat) (hj : j ≤ m),
        ks2Barrier v hk q (fun l => if l.1 < j then w₂ l else w₁ l) ≤ ks2Barrier v hk q w₁ by
      simpa [Fin.isLt] using H m le_rfl
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        let j₀ : Fin m := ⟨j, hj⟩
        let u : Fin m → ℝ := fun l => if l.1 < j then w₂ l else w₁ l
        let d : ℝ := w₂ j₀ - w₁ j₀
        have hd0 : 0 ≤ d := sub_nonneg.mpr (hw₁₂ j₀)
        have hu_ge : ∀ l, boxPt k l ≤ u l := fun l => by
          dsimp only [u]
          split_ifs
          · exact le_trans (hw₁ l) (hw₁₂ l)
          · exact hw₁ l
        have hu_next : (fun l : Fin m => if l.1 < j + 1 then w₂ l else w₁ l) =
            Function.update u j₀ (u j₀ + d) := by
          funext l; by_cases hl : l = j₀
          · subst hl; simp [u, j₀, d]
          · have hlt : l.1 < j + 1 ↔ l.1 < j := by
              have hne : l.1 ≠ j := fun h => hl (Fin.ext h)
              omega
            simp [u, Function.update_of_ne hl, hlt]
        let f : Fin m → Polynomial ℝ :=
          Function.update (fun l => Polynomial.C (u l)) j₀ (Polynomial.C (u j₀) + Polynomial.X)
        let A : Polynomial ℝ := ks2PAlg v hk f
        have hA_eval : ∀ x : ℝ, A.eval x = ks2PAlg v hk (Function.update u j₀ (u j₀ + x)) := by
          intro x; dsimp only [A]
          rw [← Polynomial.coe_evalRingHom, ks2PAlg_map (Polynomial.evalRingHom x)
            (fun _ => Polynomial.eval_C)]
          apply congrArg (ks2PAlg v hk); funext l
          by_cases hl : l = j₀
          · subst hl; simp [f]
          · simp [f, hl]
        have hA_pos : ∀ x : ℝ, 0 ≤ x → 0 < A.eval x := fun x hx => by
          rw [hA_eval x]; refine hpos _ fun l => ?_
          by_cases hl : l = j₀
          · rw [hl, Function.update_self]; linarith [hu_ge j₀]
          · rw [Function.update_of_ne hl]; exact hu_ge l
        have hA0 : A ≠ 0 := fun h0 => ne_of_gt (hA_pos 0 le_rfl) (by simp [h0])
        have hA_neg : ∀ rt ∈ A.roots, rt < 0 := fun rt hrt =>
          lt_of_not_ge fun h0 => ne_of_gt (hA_pos rt h0) (Polynomial.isRoot_of_mem_roots hrt)
        obtain ⟨hAsp, hHerg⟩ := ks2PAlg_line_splits_and_herglotz hr v hiso hk j₀ (u j₀) u hA0
        have hstep_le : ks2Barrier v hk q (Function.update u j₀ (u j₀ + d)) ≤
            ks2Barrier v hk q u := by
          by_cases hqj : q = j₀
          · rw [hqj]
            have hder := derivative_ks2PAlg (K := ℝ) hr v hk j₀ (u j₀) u
            have hDP_ev : ∀ x : ℝ, (Polynomial.derivative A).eval x =
                ks2DPAlg v hk j₀ (Function.update u j₀ (u j₀ + x)) := fun x => by
              dsimp only [A]; rw [hder, ← Polynomial.coe_evalRingHom,
                ks2DPAlg_map (Polynomial.evalRingHom x) (fun _ => Polynomial.eval_C)]
              apply congrArg (ks2DPAlg v hk j₀); funext l
              by_cases hl : l = j₀
              · subst hl; simp
              · simp [hl]
            have hbar0 : ks2Barrier v hk j₀ u = univariateBarrier A 0 := by
              unfold ks2Barrier univariateBarrier
              rw [hDP_ev 0, hA_eval 0, add_zero, Function.update_eq_self]
            have hbard : ks2Barrier v hk j₀ (Function.update u j₀ (u j₀ + d)) =
                univariateBarrier A d := by
              unfold ks2Barrier univariateBarrier; rw [hDP_ev d, hA_eval d]
            rw [hbar0, hbard]
            have huhp_der : ∀ w : ℂ, 0 < w.im →
                (((Polynomial.derivative A).map (algebraMap ℝ ℂ)).eval w /
                  (A.map (algebraMap ℝ ℂ)).eval w).im ≤ 0 := fun w hw => by
              have hAw := real_splits_no_uhp_roots A hA0 hAsp w hw
              rw [← Polynomial.derivative_map,
                splits_deriv_div_self _ (Polynomial.map_ne_zero hA0) (IsAlgClosed.splits _) w hAw]
              suffices H : ∀ R : Multiset ℂ, (∀ rt ∈ R, 0 < (w - rt).im) →
                  (R.map fun rt => (w - rt)⁻¹).sum.im ≤ 0 from
                H _ fun rt hrt => by
                  rw [Complex.sub_im, map_real_splits_roots_im_zero hA0 hAsp hrt, sub_zero]; exact hw
              intro R; induction R using Multiset.induction with
              | empty => intro _; simp
              | cons a s ih =>
                  intro hR; rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
                  linarith [complex_inv_im_neg (hR a (Multiset.mem_cons_self a s)),
                    ih fun rt hrt => hR rt (Multiset.mem_cons_of_mem hrt)]
            exact pick_ratio_antitone A (Polynomial.derivative A) hA0 hAsp hA_neg huhp_der
              le_rfl hd0
          · let B : Polynomial ℝ := ks2DPAlg v hk q f
            have hB_ev : ∀ x : ℝ, B.eval x =
                ks2DPAlg v hk q (Function.update u j₀ (u j₀ + x)) := fun x => by
              dsimp only [B]
              rw [← Polynomial.coe_evalRingHom, ks2DPAlg_map (Polynomial.evalRingHom x)
                (fun _ => Polynomial.eval_C)]
              apply congrArg (ks2DPAlg v hk q); funext l
              by_cases hl : l = j₀
              · subst hl; simp [f]
              · simp [f, hl]
            have hrat := pick_ratio_antitone A B hA0 hAsp hA_neg (hHerg q hqj) le_rfl hd0
            unfold ks2Barrier
            rw [← hB_ev d, ← hA_eval d]
            simpa only [hB_ev 0, hA_eval 0, add_zero, Function.update_eq_self] using hrat
        rw [hu_next]; exact le_trans hstep_le (ih (Nat.le_of_succ_le hj))
  have hind : ∀ (k : Nat) (hk : k ≤ m),
      (∀ w, (∀ l, boxPt k l ≤ w l) → 0 < ks2PAlg v hk w) ∧
      (∀ i : Fin m, ks2Barrier v hk i (boxPt k) ≤ ϕ) := by
    intro k; induction k with
    | zero =>
        intro hk
        refine ⟨fun w hw => ?_, fun i => ?_⟩
        · have hM_eq : shiftMatPoly v hk w Fin.elim0 =
              t₀ • (1 : Matrix (Fin N) (Fin N) ℝ) + ∑ l : Fin m, (w l - t₀) • avgMat v l := by
            have h1 : t₀ • (1 : Matrix (Fin N) (Fin N) ℝ) = ∑ l : Fin m, t₀ • avgMat v l := by
              rw [← Finset.smul_sum, hiso]
            simp only [shiftMatPoly, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, h1,
              ← Finset.sum_add_distrib, ← add_smul, add_sub_cancel]
            rfl
          let M : Matrix (Fin N) (Fin N) ℝ := shiftMatPoly v hk w Fin.elim0
          have hM_herm : M.IsHermitian := by
            refine Matrix.IsHermitian.ext fun x z => ?_
            simp only [M, shiftMatPoly, avgMat, rankOneVec, Finset.univ_eq_empty, Finset.sum_empty,
              sub_zero, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
              smul_eq_mul, star_trivial, Algebra.algebraMap_self, RingHom.id_apply]
            refine Finset.sum_congr rfl fun l _ => congrArg _ (congrArg _
              (Finset.sum_congr rfl fun j _ => mul_comm _ _))
          have hM_quad_pos : ∀ y : Fin N → ℝ, dotProduct y y = 1 → 0 < dotProduct y (M *ᵥ y) := by
            intro y hy1
            change 0 < dotProduct y (shiftMatPoly v hk w Fin.elim0 *ᵥ y)
            rw [hM_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
              smul_eq_mul, Matrix.one_mulVec, hy1, mul_one]
            have hnn : 0 ≤ dotProduct y ((∑ l : Fin m, (w l - t₀) • avgMat v l) *ᵥ y) := by
              rw [Matrix.sum_mulVec, dotProduct_sum]
              refine Finset.sum_nonneg fun l _ => ?_
              rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
              refine mul_nonneg (sub_nonneg.mpr (by simpa [boxPt] using hw l)) ?_
              simp only [avgMat, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul,
                dotProduct_sum, smul_eq_mul]
              refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
              have hq : dotProduct y (rankOneVec (v l j) *ᵥ y) = (dotProduct (v l j) y) ^ 2 := by
                simp only [dotProduct, Matrix.mulVec, rankOneVec, Matrix.of_apply, sq]
                rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
              rw [hq]; positivity
            linarith
          have hdet_pos : 0 < M.det := by
            rw [hM_herm.det_eq_prod_eigenvalues]
            refine Finset.prod_pos fun a _ => ?_
            let e : Fin N → ℝ := WithLp.ofLp (hM_herm.eigenvectorBasis a)
            have he1 : dotProduct e e = 1 := by
              have h1 := hM_herm.eigenvectorBasis.orthonormal.1 a
              have hsq : ‖hM_herm.eigenvectorBasis a‖ ^ 2 = 1 := by rw [h1]; norm_num
              rw [EuclideanSpace.norm_sq_eq] at hsq
              simpa [e, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
            have hmul : M *ᵥ e = hM_herm.eigenvalues a • e := hM_herm.mulVec_eigenvectorBasis a
            have hpos_e := hM_quad_pos e he1
            rw [hmul, dotProduct_smul, smul_eq_mul, he1, mul_one] at hpos_e
            exact hpos_e
          have hdef0 : (default : Fin 0 → Fin r) = Fin.elim0 := funext fun x => Fin.elim0 x
          simpa [ks2PAlg, M, hdef0] using hdet_pos
        · have hsh0 : shiftMatPoly v hk (boxPt 0) Fin.elim0 =
              t₀ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
            refine Matrix.ext fun a b => ?_
            simp only [shiftMatPoly, boxPt, Nat.not_lt_zero, ↓reduceIte, Finset.univ_eq_empty,
              Finset.sum_empty, sub_zero, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
              smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, ← Finset.mul_sum]
            rw [← Matrix.sum_apply, hiso]
          have hdef0 : (default : Fin 0 → Fin r) = Fin.elim0 := funext fun x => Fin.elim0 x
          have hP0 : ks2PAlg v hk (boxPt 0) = t₀ ^ N := by
            simp [ks2PAlg, hdef0, hsh0]
          have hDP0 : ks2DPAlg v hk i (boxPt 0) ≤ t₀ ^ (N - 1) * δ := by
            have h1 : ks2DPAlg v hk i (boxPt 0) = (r : ℝ)⁻¹ * ∑ j : Fin r,
                (t₀ ^ (N - 1) * dotProduct (v i j) (v i j)) := by
              simp only [ks2DPAlg, zero_add, pow_one, Algebra.algebraMap_self, RingHom.id_apply,
                Finset.univ_unique, Finset.sum_singleton, hdef0, hsh0]
              congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              have hdj := det_smul_one_add_rankOne hN (ne_of_gt ht₀) (v i j)
              have hdt : (t₀ • (1 : Matrix (Fin N) (Fin N) ℝ)).det = t₀ ^ N := by simp
              have hmi : (rankOneVec (v i j)).map (RingHom.id ℝ) = rankOneVec (v i j) :=
                Matrix.ext fun _ _ => rfl
              rw [hmi, hdj, hdt]; ring
            rw [h1]
            calc (r : ℝ)⁻¹ * ∑ j : Fin r, (t₀ ^ (N - 1) * dotProduct (v i j) (v i j))
                ≤ (r : ℝ)⁻¹ * ∑ _j : Fin r, (t₀ ^ (N - 1) * δ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
                    mul_le_mul_of_nonneg_left (hnorm i j) (by positivity)) (by positivity)
              _ = t₀ ^ (N - 1) * δ := by
                  have hr0 : (r : ℝ) ≠ 0 := by positivity
                  simp [Finset.sum_const, hr0]
          unfold ks2Barrier; rw [hP0]
          have hpow : t₀ ^ N = t₀ ^ (N - 1) * t₀ := by
            conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
          calc ks2DPAlg v hk i (boxPt 0) / t₀ ^ N
              ≤ (t₀ ^ (N - 1) * δ) / (t₀ ^ (N - 1) * t₀) := by
                rw [hpow]; exact div_le_div_of_nonneg_right hDP0 (by positivity)
            _ = ϕ := by
                have htp : t₀ ^ (N - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt ht₀)
                dsimp only [ϕ]; field_simp [htp, ne_of_gt ht₀]
    | succ k ih =>
        intro hk
        let hk0 : k ≤ m := Nat.le_of_succ_le hk
        let k₀ : Fin m := ⟨k, hk⟩
        obtain ⟨hpos_k, hbar_k⟩ := ih hk0
        have hstep_pos : ∀ (w₀ : Fin m → ℝ), (∀ l, boxPt k l ≤ w₀ l) → w₀ k₀ = t₀ →
            let f : Fin m → Polynomial ℝ :=
              Function.update (fun l => Polynomial.C (w₀ l)) k₀ (Polynomial.C t₀ + Polynomial.X)
            let A : Polynomial ℝ := ks2PAlg v hk0 f
            A ≠ 0 ∧ A.Splits ∧ (∀ x : ℝ, 0 ≤ x → 0 < A.eval x) ∧
            univariateBarrier A 0 ≤ ϕ ∧
            (∀ y : ℝ, Δ ≤ y → 0 < ks2PAlg v hk (Function.update w₀ k₀ (t₀ + y))) := by
          intro w₀ hw₀ hwk₀ f A
          have hA_ev : ∀ x : ℝ, A.eval x = ks2PAlg v hk0 (Function.update w₀ k₀ (t₀ + x)) := by
            intro x; dsimp only [A]
            rw [← Polynomial.coe_evalRingHom, ks2PAlg_map (Polynomial.evalRingHom x)
              (fun _ => Polynomial.eval_C)]
            apply congrArg (ks2PAlg v hk0); funext l
            by_cases hl : l = k₀
            · subst hl; simp [f]
            · simp [f, hl]
          have hA_pos : ∀ x : ℝ, 0 ≤ x → 0 < A.eval x := fun x hx => by
            rw [hA_ev x]; refine hpos_k _ fun l => ?_
            by_cases hl : l = k₀
            · subst hl; simp [boxPt, k₀]; linarith
            · rw [Function.update_of_ne hl]; exact hw₀ l
          have hA0 : A ≠ 0 := fun h0 => ne_of_gt (hA_pos 0 le_rfl) (by simp [h0])
          obtain ⟨hAsp, _⟩ := ks2PAlg_line_splits_and_herglotz hr v hiso hk0 k₀ t₀ w₀ hA0
          have hAd_ev : ∀ x : ℝ, (Polynomial.derivative A).eval x =
              ks2DPAlg v hk0 k₀ (Function.update w₀ k₀ (t₀ + x)) := fun x => by
            dsimp only [A]; rw [derivative_ks2PAlg (K := ℝ) hr v hk0 k₀ t₀ w₀,
              ← Polynomial.coe_evalRingHom, ks2DPAlg_map (Polynomial.evalRingHom x)
                (fun _ => Polynomial.eval_C)]
            apply congrArg (ks2DPAlg v hk0 k₀); funext l
            by_cases hl : l = k₀
            · subst hl; simp
            · simp [hl]
          have hbar0_le : univariateBarrier A 0 ≤ ϕ := by
            have h0eq : Function.update w₀ k₀ (t₀ + 0) = w₀ := by
              rw [add_zero, ← hwk₀, Function.update_eq_self]
            have hb0 : univariateBarrier A 0 = ks2Barrier v hk0 k₀ w₀ := by
              unfold univariateBarrier ks2Barrier; rw [hAd_ev 0, hA_ev 0, h0eq]
            rw [hb0]
            exact le_trans (hmono k hk0 hpos_k k₀ (boxPt k) w₀ (fun _ => le_rfl) hw₀) (hbar_k k₀)
          have hA_neg : ∀ rt ∈ A.roots, rt < 0 := fun rt hrt =>
            lt_of_not_ge fun h0 => ne_of_gt (hA_pos rt h0) (Polynomial.isRoot_of_mem_roots hrt)
          refine ⟨hA0, hAsp, hA_pos, hbar0_le, fun y hy => ?_⟩
          have hsh := (univariateBarrier_antitone_convex_shift A hA0 hAsp hA_neg
            (hA_pos 0 le_rfl) hbar0_le hϕ1).2.1 y (le_trans (le_of_lt hΔ) hy)
          have heq : (A - Polynomial.derivative A).eval y =
              ks2PAlg v hk (Function.update w₀ k₀ (t₀ + y)) := by
            rw [Polynomial.eval_sub, hA_ev y, hAd_ev y, (ks2_step_recurrence hr v hk _).1]
          rw [← heq]; exact hsh.2
        refine ⟨fun w hw => ?_, fun i => ?_⟩
        · let w₀ : Fin m → ℝ := Function.update w k₀ t₀
          have hw₀ : ∀ l, boxPt k l ≤ w₀ l := fun l => by
            dsimp only [w₀]
            by_cases hl : l = k₀
            · subst hl; simp [boxPt, k₀]
            · rw [Function.update_of_ne hl]
              have hle : boxPt k l ≤ boxPt (k + 1) l := by
                dsimp only [boxPt]; split_ifs with h1 h2
                · exact le_rfl
                · omega
                · linarith
                · exact le_rfl
              exact le_trans hle (hw l)
          have hy : Δ ≤ w k₀ - t₀ := by
            have hwk : boxPt (k + 1) k₀ ≤ w k₀ := hw k₀
            simp only [boxPt, k₀, Nat.lt_succ_self, ↓reduceIte] at hwk; linarith
          have hpos_w := (hstep_pos w₀ hw₀ (Function.update_self k₀ t₀ w)).2.2.2.2 (w k₀ - t₀) hy
          have hup : Function.update w₀ k₀ (t₀ + (w k₀ - t₀)) = w := by
            ext l; by_cases hl : l = k₀
            · subst hl; simp [w₀]
            · simp [w₀, hl]
          rwa [hup] at hpos_w
        · have hbox_next : boxPt (k + 1) = Function.update (boxPt k) k₀ (t₀ + Δ) := by
            funext l; by_cases hl : l = k₀
            · subst hl; simp [boxPt, k₀]
            · have hiff : l.1 < k + 1 ↔ l.1 < k := by
                have hne : l.1 ≠ k := fun h => hl (Fin.ext h); omega
              simp [boxPt, Function.update_of_ne hl, hiff]
          obtain ⟨hA0, hAsp, hA_pos, hbar0_le, _⟩ :=
            hstep_pos (boxPt k) (fun _ => le_rfl) (by simp [boxPt, k₀])
          let f : Fin m → Polynomial ℝ :=
            Function.update (fun l => Polynomial.C (boxPt k l)) k₀ (Polynomial.C t₀ + Polynomial.X)
          let A : Polynomial ℝ := ks2PAlg v hk0 f
          have hA_ev : ∀ x : ℝ, A.eval x =
              ks2PAlg v hk0 (Function.update (boxPt k) k₀ (t₀ + x)) := fun x => by
            dsimp only [A]
            rw [← Polynomial.coe_evalRingHom, ks2PAlg_map (Polynomial.evalRingHom x)
              (fun _ => Polynomial.eval_C)]
            apply congrArg (ks2PAlg v hk0); funext l
            by_cases hl : l = k₀
            · subst hl; simp [f]
            · simp [f, hl]
          have hAd_ev : ∀ x : ℝ, (Polynomial.derivative A).eval x =
              ks2DPAlg v hk0 k₀ (Function.update (boxPt k) k₀ (t₀ + x)) := fun x => by
            dsimp only [A]; rw [derivative_ks2PAlg (K := ℝ) hr v hk0 k₀ t₀ (boxPt k),
              ← Polynomial.coe_evalRingHom, ks2DPAlg_map (Polynomial.evalRingHom x)
                (fun _ => Polynomial.eval_C)]
            apply congrArg (ks2DPAlg v hk0 k₀); funext l
            by_cases hl : l = k₀
            · subst hl; simp
            · simp [hl]
          have hP_next_ev : ∀ x : ℝ, (A - Polynomial.derivative A).eval x =
              ks2PAlg v hk (Function.update (boxPt k) k₀ (t₀ + x)) := fun x => by
            rw [Polynomial.eval_sub, hA_ev x, hAd_ev x, (ks2_step_recurrence hr v hk _).1]
          have hA_neg : ∀ rt ∈ A.roots, rt < 0 := fun rt hrt =>
            lt_of_not_ge fun h0 => ne_of_gt (hA_pos rt h0) (Polynomial.isRoot_of_mem_roots hrt)
          have huni := univariateBarrier_antitone_convex_shift A hA0 hAsp hA_neg
            (hA_pos 0 le_rfl) hbar0_le hϕ1
          rw [hbox_next]
          by_cases hik : i = k₀
          · rw [hik]
            have hpoly_eq : A - Polynomial.derivative A = ks2PAlg v hk f := by
              refine Polynomial.funext fun x => ?_
              rw [hP_next_ev x, ← Polynomial.coe_evalRingHom,
                ks2PAlg_map (Polynomial.evalRingHom x) (fun _ => Polynomial.eval_C)]
              apply congrArg (ks2PAlg v hk); funext l
              by_cases hl : l = k₀
              · subst hl; simp [f]
              · simp [f, hl]
            have hDP_next : (Polynomial.derivative (A - Polynomial.derivative A)).eval Δ =
                ks2DPAlg v hk k₀ (Function.update (boxPt k) k₀ (t₀ + Δ)) := by
              rw [hpoly_eq, derivative_ks2PAlg (K := ℝ) hr v hk k₀ t₀ (boxPt k),
                ← Polynomial.coe_evalRingHom, ks2DPAlg_map (Polynomial.evalRingHom Δ)
                  (fun _ => Polynomial.eval_C)]
              apply congrArg (ks2DPAlg v hk k₀); funext l
              by_cases hl : l = k₀
              · subst hl; simp
              · simp [hl]
            unfold ks2Barrier
            rw [← hDP_next, ← hP_next_ev Δ, ← hinvϕ]
            exact le_trans huni.2.2.2 hbar0_le
          · let B : Polynomial ℝ := ks2DPAlg v hk0 i f
            obtain ⟨_, hHerg⟩ :=
              ks2PAlg_line_splits_and_herglotz hr v hiso hk0 k₀ t₀ (boxPt k) hA0
            have hΔ_bar : univariateBarrier A Δ ≤ ϕ :=
              le_trans (huni.2.2.1 0 Δ le_rfl (le_of_lt hΔ)) hbar0_le
            have h1m_Δ : 0 < 1 - (Polynomial.derivative A).eval Δ / A.eval Δ := by
              change 0 < 1 - univariateBarrier A Δ; linarith
            have h1m_Δ_le : 1 / (1 - (Polynomial.derivative A).eval Δ / A.eval Δ) ≤ Δ := by
              change 1 / (1 - univariateBarrier A Δ) ≤ Δ
              have hle1 : 1 / (1 - univariateBarrier A Δ) ≤ 1 / (1 - ϕ) :=
                one_div_le_one_div_of_le (by linarith) (by linarith)
              rwa [hinvϕ] at hle1
            have hch := pick_ratio_shift_le A B hA0 hAsp hA_neg (hHerg i hik) hΔ
              (hA_pos Δ (le_of_lt hΔ)) h1m_Δ h1m_Δ_le
            have hDP_next : ks2DPAlg v hk i (Function.update (boxPt k) k₀ (t₀ + Δ)) =
                (B - Polynomial.derivative B).eval Δ :=
              (ks2_step_recurrence hr v hk (boxPt k)).2 i t₀ Δ
            have hB0 : B.eval 0 = ks2DPAlg v hk0 i (boxPt k) := by
              dsimp only [B]
              rw [← Polynomial.coe_evalRingHom, ks2DPAlg_map (Polynomial.evalRingHom (0 : ℝ))
                (fun _ => Polynomial.eval_C)]
              apply congrArg (ks2DPAlg v hk0 i); funext l
              by_cases hl : l = k₀
              · subst hl; simp [f, boxPt, k₀]
              · simp [f, hl]
            have hA0_eq : A.eval 0 = ks2PAlg v hk0 (boxPt k) := by
              rw [hA_ev 0, add_zero, show t₀ = boxPt k k₀ by simp [boxPt, k₀],
                Function.update_eq_self]
            unfold ks2Barrier
            rw [hDP_next, ← hP_next_ev Δ]
            exact le_trans hch (by rw [hB0, hA0_eq]; exact hbar_k i)
  intro x hx
  exact (hind m le_rfl).1 (fun _ => x) fun l => by
    simp only [boxPt, l.isLt, ↓reduceIte, htΔ]; exact hx

-- Weighted diagonal characteristic polynomial `∑_c (∏ W l (c l)) * charpoly(∑ v_l(c_l) v_l(c_l)ᵀ)`.
private noncomputable def ks2DiagPoly {N m r : Nat} (v : Fin m → Fin r → Fin N → ℝ)
    (W : Fin m → Fin r → ℝ) : Polynomial ℝ :=
  ∑ c : Fin m → Fin r, Polynomial.C (∏ l : Fin m, W l (c l)) *
    (∑ l : Fin m, rankOneVec (v l (c l))).charpoly

-- Rayleigh quotient bound from strict positivity of `charpoly` above `lam`.
private theorem rayleigh_le_of_charpoly_pos_above {N : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) {lam : ℝ} (hpos : ∀ x : ℝ, lam < x → 0 < A.charpoly.eval x)
    (w : Fin N → ℝ) : dotProduct w (A *ᵥ w) ≤ lam * dotProduct w w := by
  have heig_le : ∀ i : Fin N, hA.eigenvalues i ≤ lam := fun i => by
    by_contra hgt
    have h0 : A.charpoly.eval (hA.eigenvalues i) = 0 := by
      rw [hA.charpoly_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact ne_of_gt (hpos _ (lt_of_not_ge hgt)) h0
  let U : Matrix (Fin N) (Fin N) ℝ := hA.eigenvectorUnitary
  let y : Fin N → ℝ := Uᴴ *ᵥ w
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hvec : w ᵥ* U = y := by
    dsimp only [y]; rw [← Matrix.mulVec_transpose]; rfl
  have hy_norm : dotProduct y y = dotProduct w w := by
    calc dotProduct y y = dotProduct (w ᵥ* U) (Uᴴ *ᵥ w) := by rw [hvec]
      _ = dotProduct w (U *ᵥ (Uᴴ *ᵥ w)) := (Matrix.dotProduct_mulVec w U (Uᴴ *ᵥ w)).symm
      _ = dotProduct w w := by rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hq : dotProduct w (A *ᵥ w) = ∑ i : Fin N, hA.eigenvalues i * (y i) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hvec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec_diagonal, y, Matrix.conjTranspose_eq_transpose_of_trivial, sq]; ring
  rw [hq, ← hy_norm, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq]; exact mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)

-- Lifted block-diagonal vectors in `ℝ^{r * d}` for the `MSS '15b` `KS_2` reduction.
private noncomputable def liftVec {d r : Nat} (u : Fin d → ℝ) (j : Fin r) : Fin (r * d) → ℝ :=
  fun p => if (finProdFinEquiv.symm p).1 = j then Real.sqrt r * u (finProdFinEquiv.symm p).2 else 0

/-- **Marcus–Spielman–Srivastava `KS_2` Rank-1 Spectral Partition Theorem (`mss15b_ks2_main_theorem`):**
Given isotropic vectors `u_1, …, u_m ∈ ℝ^d` (`∑_i u_i u_iᵀ = I_d`) with `‖u_i‖² ≤ ε` and `r ≥ 1`,
there exists a partition `c : Fin m → Fin r` such that for every color `j : Fin r` and every
`w : Fin d → ℝ`, `∑_{i : c i = j} (u_i ⬝ᵥ w)² ≤ (1 / √r + √ε)² * (w ⬝ᵥ w)`. In particular, for
`r = 2` and `0 ≤ ε < (1 - 1 / √2)²`, every color class has spectral norm strictly less than `1`. -/
theorem mss15b_ks2_main_theorem {d m r : Nat} (hr : 1 ≤ r) (u : Fin m → Fin d → ℝ)
    (hiso : ∑ i : Fin m, rankOneVec (u i) = 1) {ε : ℝ}
    (hnorm : ∀ i : Fin m, dotProduct (u i) (u i) ≤ ε) :
    ∃ c : Fin m → Fin r,
      ∀ (j : Fin r) (w : Fin d → ℝ),
        ∑ i ∈ Finset.univ.filter (fun i => c i = j), (dotProduct (u i) w) ^ 2 ≤
          (1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct w w := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨fun _ => ⟨0, hr⟩, fun _ w => by simp [dotProduct]⟩
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  have hN : 1 ≤ r * d := Nat.mul_pos hr hd
  have hr_pos : (0 : ℝ) < r := by positivity
  let v : Fin m → Fin r → Fin (r * d) → ℝ := fun i j => liftVec (u i) j
  have hv_iso : ∑ i : Fin m, avgMat v i = 1 := by
    refine Matrix.ext fun p q => ?_
    simp only [Matrix.sum_apply, avgMat, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      rankOneVec, Matrix.of_apply, v, liftVec]
    rw [Finset.sum_comm]
    let p' := finProdFinEquiv.symm p; let q' := finProdFinEquiv.symm q
    by_cases h1 : p'.1 = q'.1
    · have hsum : ∑ j : Fin r, ∑ i : Fin m, (if p'.1 = j then Real.sqrt r * u i p'.2 else 0) *
          (if q'.1 = j then Real.sqrt r * u i q'.2 else 0) =
          (r : ℝ) * (∑ i : Fin m, rankOneVec (u i)) p'.2 q'.2 := by
        have hterm : ∀ j : Fin r, (∑ i : Fin m, (if p'.1 = j then Real.sqrt r * u i p'.2 else 0) *
              (if q'.1 = j then Real.sqrt r * u i q'.2 else 0)) =
            if j = p'.1 then (r : ℝ) * ∑ i : Fin m, u i p'.2 * u i q'.2 else 0 := fun j => by
          by_cases hjp : j = p'.1
          · subst hjp; simp only [↓reduceIte, h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr_pos)
            calc Real.sqrt r * u i p'.2 * (Real.sqrt r * u i q'.2)
                = (Real.sqrt r * Real.sqrt r) * (u i p'.2 * u i q'.2) := by ring
              _ = r * (u i p'.2 * u i q'.2) := by rw [hsq]
          · have hpj : p'.1 ≠ j := Ne.symm hjp; simp [hjp, hpj]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply,
          rankOneVec, Matrix.of_apply]
      rw [hsum, hiso]
      have hiff : p = q ↔ p'.2 = q'.2 := by
        constructor
        · intro hpq; subst hpq; rfl
        · intro h2; exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
      by_cases hpq : p = q
      · subst hpq; have h2 : p'.2 = q'.2 := hiff.mp rfl; rw [h2]; simp [ne_of_gt hr_pos]
      · have h2 : p'.2 ≠ q'.2 := fun h => hpq (hiff.mpr h)
        simp [hpq, h2]
    · have hpq : p ≠ q := fun h => h1 (by subst h; rfl)
      have hz : ∑ j : Fin r, ∑ i : Fin m, (if p'.1 = j then Real.sqrt r * u i p'.2 else 0) *
          (if q'.1 = j then Real.sqrt r * u i q'.2 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => by
          by_cases hjp : p'.1 = j
          · subst hjp; simp [Ne.symm h1]
          · simp [hjp]
      rw [hz, mul_zero]; simp [hpq]
  have hv_norm : ∀ i j, dotProduct (v i j) (v i j) ≤ (r : ℝ) * ε := fun i j => by
    have hdot : dotProduct (v i j) (v i j) = (r : ℝ) * dotProduct (u i) (u i) := by
      simp only [dotProduct, v, liftVec]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.mul_sum]
      have hrow : ∀ j' : Fin r, ∑ a : Fin d,
            (if j' = j then Real.sqrt r * u i a else 0) *
              (if j' = j then Real.sqrt r * u i a else 0) =
          if j' = j then ∑ a : Fin d, (r : ℝ) * (u i a * u i a) else 0 := fun j' => by
        by_cases hjj : j' = j
        · subst hjj; simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun a _ => ?_
          nlinarith [Real.mul_self_sqrt (le_of_lt hr_pos)]
        · simp [hjj]
      simp only [Equiv.symm_apply_apply, hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdot]; exact mul_le_mul_of_nonneg_left (hnorm i) (le_of_lt hr_pos)
  have hε0 : 0 ≤ ε := by
    have h0 : 0 ≤ dotProduct (v ⟨0, by
        by_contra hm; push Not at hm; have hm0 : m = 0 := Nat.eq_zero_of_le_zero (by omega)
        subst hm0; have := congrArg (fun M : Matrix (Fin (r * d)) (Fin (r * d)) ℝ =>
          M ⟨0, hN⟩ ⟨0, hN⟩) hv_iso; simp at this⟩ ⟨0, hr⟩) _ :=
      Finset.sum_nonneg fun a _ => mul_self_nonneg _
    have := hv_norm ⟨0, by
        by_contra hm; push Not at hm; have hm0 : m = 0 := Nat.eq_zero_of_le_zero (by omega)
        subst hm0; have := congrArg (fun M : Matrix (Fin (r * d)) (Fin (r * d)) ℝ =>
          M ⟨0, hN⟩ ⟨0, hN⟩) hv_iso; simp at this⟩ ⟨0, hr⟩
    nlinarith
  let lam : ℝ := (1 + Real.sqrt ((r : ℝ) * ε)) ^ 2
  have hW_monic : ∀ W : Fin m → Fin r → ℝ, (∀ l, ∑ j : Fin r, W l j = 1) →
      (ks2DiagPoly v W).Monic ∧ (ks2DiagPoly v W).natDegree = r * d := fun W hW1 => by
    have hsum1 : ∑ c : Fin m → Fin r, ∏ l : Fin m, W l (c l) = 1 := by
      rw [← Fintype.prod_sum]; simp [hW1]
    have hdeg_le : (ks2DiagPoly v W).natDegree ≤ r * d :=
      le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun c _ =>
        le_trans (Polynomial.natDegree_C_mul_le _ _) (by
          have hcd : (∑ l : Fin m, rankOneVec (v l (c l))).charpoly.natDegree = r * d := by
            simp [Matrix.charpoly_natDegree_eq_dim]
          omega))
    have hcoeff : (ks2DiagPoly v W).coeff (r * d) = 1 := by
      unfold ks2DiagPoly; rw [Polynomial.finsetSum_coeff]
      have hterm : ∀ c : Fin m → Fin r,
          (Polynomial.C (∏ l : Fin m, W l (c l)) *
            (∑ l : Fin m, rankOneVec (v l (c l))).charpoly).coeff (r * d) =
          ∏ l : Fin m, W l (c l) := fun c => by
        rw [Polynomial.coeff_C_mul]
        have hcd : (∑ l : Fin m, rankOneVec (v l (c l))).charpoly.natDegree = r * d := by
          simp [Matrix.charpoly_natDegree_eq_dim]
        have hlc : (∑ l : Fin m, rankOneVec (v l (c l))).charpoly.coeff (r * d) = 1 := by
          convert (Matrix.charpoly_monic (∑ l : Fin m, rankOneVec (v l (c l)))).coeff_natDegree
          exact hcd.symm
        rw [hlc, mul_one]
      rw [Finset.sum_congr rfl fun c _ => hterm c, hsum1]
    have hnd : (ks2DiagPoly v W).natDegree = r * d :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]; exact hcoeff, hnd⟩
  have hW_splits : ∀ W : Fin m → Fin r → ℝ,
      (∀ l j, 0 ≤ W l j) → (∀ l, ∑ j : Fin r, W l j = 1) → (ks2DiagPoly v W).Splits := by
    intro W hW0 hW1
    have hmap : (ks2DiagPoly v W).map (algebraMap ℝ ℂ) =
        ∑ c : Fin m → Fin r, Polynomial.C (∏ l : Fin m, (W l (c l) : ℂ)) *
          (∑ p : Fin (m * r), (Polynomial.C ((1 / (r : ℝ) : ℝ) : ℂ) * Polynomial.X +
                Polynomial.C ((0 : ℂ) + 0)) •
              (rankOneVec (flatVec v p)).map (algebraMap ℝ (Polynomial ℂ)) -
            ∑ l : Fin m, (rankOneVec (v (embedIdx le_rfl l) (c l))).map
              (algebraMap ℝ (Polynomial ℂ))).det := by
      unfold ks2DiagPoly; rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, ← Matrix.charpoly_map]
      congr 1
      · simp
      · rw [Matrix.charpoly, Matrix.charmatrix]
        congr 1; refine Matrix.ext fun a b => ?_
        have h1 : (∑ p : Fin (m * r), (Polynomial.C ((1 / (r : ℝ) : ℝ) : ℂ) * Polynomial.X +
              Polynomial.C ((0 : ℂ) + 0)) • (rankOneVec (flatVec v p)).map
                (algebraMap ℝ (Polynomial ℂ))) a b =
            ((Polynomial.X : Polynomial ℂ) •
              (1 : Matrix (Fin (r * d)) (Fin (r * d)) (Polynomial ℂ))) a b := by
          simp only [add_zero, map_zero, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
            smul_eq_mul, flatVec, ← Finset.mul_sum]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply]
          have h1ab : (∑ i : Fin m, ∑ j : Fin r,
                (algebraMap ℝ (Polynomial ℂ)) (rankOneVec (v i j) a b)) =
              Polynomial.C (r : ℂ) * (1 : Matrix (Fin (r * d)) (Fin (r * d)) (Polynomial ℂ)) a b := by
            have he := congrArg (fun M : Matrix (Fin (r * d)) (Fin (r * d)) ℝ => M a b) hv_iso
            simp only [Matrix.sum_apply, avgMat, Matrix.smul_apply, smul_eq_mul,
              ← Finset.mul_sum] at he
            have hsum_r : ∑ i : Fin m, ∑ j : Fin r, rankOneVec (v i j) a b =
                (r : ℝ) * (1 : Matrix (Fin (r * d)) (Fin (r * d)) ℝ) a b := by
              have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
              rw [← he]; field_simp [hr0]
            have hsum_map : (∑ i : Fin m, ∑ j : Fin r,
                (algebraMap ℝ (Polynomial ℂ)) (rankOneVec (v i j) a b)) =
                (algebraMap ℝ (Polynomial ℂ)) (∑ i : Fin m, ∑ j : Fin r, rankOneVec (v i j) a b) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_sum _ _ _).symm
            rw [hsum_map, hsum_r, map_mul]
            rw [IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ), Polynomial.algebraMap_eq]
            by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
          rw [h1ab, ← mul_assoc]
          have hcr : Polynomial.C ((1 / (r : ℝ) : ℝ) : ℂ) * Polynomial.X * Polynomial.C (r : ℂ) =
              Polynomial.X := by
            rw [mul_comm _ Polynomial.X, mul_assoc, ← map_mul]
            have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp [hr0]
          rw [hcr]
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
          Matrix.sum_apply, embedIdx, h1]
        by_cases hab : a = b <;>
          simp [hab, Matrix.sum_apply, Complex.ofReal_sum, map_sum,
            IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ)]
    have hne : (ks2DiagPoly v W).map (algebraMap ℝ ℂ) ≠ 0 := by
      have hm := (hW_monic W hW1).1.ne_zero
      exact fun h0 => hm (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        (by simpa using h0))
    refine real_splits_of_no_uhp_roots _ fun z hz => ?_
    rw [hmap] at hne ⊢
    exact ks2MultW_poly_uhp hr v hv_iso le_rfl W hW0 hW1 (fun _ => 1 / r)
      (fun _ => by positivity) (fun _ => 0) (fun _ => by simp) hne z hz
  have hbase : ∀ x : ℝ, lam < x → 0 < (ks2DiagPoly v (fun _ _ => 1 / r)).eval x := fun x hx => by
    have heq : (ks2DiagPoly v (fun _ _ => 1 / r)).eval x = ks2PAlg v le_rfl (fun _ => x) := by
      unfold ks2DiagPoly ks2PAlg
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.prod_const, Finset.card_fin, one_div, inv_pow, Algebra.algebraMap_self,
        RingHom.id_apply, ← Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.eval_charpoly]
      congr 1; refine Matrix.ext fun a b => ?_
      have hx1 : (Matrix.scalar (Fin (r * d)) x) a b =
          (∑ l : Fin m, x • avgMat v l) a b := by
        rw [← Finset.smul_sum, hv_iso, Matrix.scalar_apply, Matrix.diagonal_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b <;> simp [hab]
      simp only [shiftMatPoly, embedIdx, Matrix.sub_apply, hx1]
      rfl
    rw [heq]; exact ks2_barrier_induction hN hr v hv_iso hv_norm x (le_of_lt hx)
  have hsel : ∀ (k : Nat) (hk : k ≤ m), ∃ W : Fin m → Fin r → ℝ,
      (∀ l j, 0 ≤ W l j) ∧ (∀ l, ∑ j : Fin r, W l j = 1) ∧
      (∀ l : Fin m, l.1 < k → ∃ j : Fin r, ∀ j', W l j' = if j' = j then 1 else 0) ∧
      (∀ l : Fin m, k ≤ l.1 → ∀ j : Fin r, W l j = 1 / r) ∧
      (∀ x : ℝ, lam < x → 0 < (ks2DiagPoly v W).eval x) := by
    intro k; induction k with
    | zero =>
        intro _
        exact ⟨fun _ _ => 1 / r, fun _ _ => by positivity,
          fun _ => by simp [Finset.sum_const, ne_of_gt hr_pos],
          fun l hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ => rfl, hbase⟩
    | succ k ih =>
        intro hk
        obtain ⟨W, hW0, hW1, hdet, hunif, hpos⟩ := ih (Nat.le_of_succ_le hk)
        let k₀ : Fin m := ⟨k, hk⟩
        let fj : Fin r → Polynomial ℝ :=
          fun j => ks2DiagPoly v (Function.update W k₀ (fun j' => if j' = j then 1 else 0))
        have hlin : ∀ w : Fin r → ℝ,
            ∑ j : Fin r, Polynomial.C (w j) * fj j = ks2DiagPoly v (Function.update W k₀ w) := by
          intro w; unfold fj ks2DiagPoly
          simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_mul, ← map_sum]; congr 2
          have hterm : ∀ j : Fin r, w j * ∏ l : Fin m,
                Function.update W k₀ (fun j' => if j' = j then 1 else 0) l (c l) =
              if j = c k₀ then ∏ l : Fin m, Function.update W k₀ w l (c l) else 0 := fun j => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
              Function.update_self, Function.update_self]
            have her : ∀ l ∈ Finset.univ.erase k₀,
                Function.update W k₀ (fun j' => if j' = j then 1 else 0) l (c l) =
                  Function.update W k₀ w l (c l) := fun l hl => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hl).1,
                Function.update_of_ne (Finset.mem_erase.mp hl).1]
            rw [Finset.prod_congr rfl her]
            by_cases hjc : j = c k₀
            · subst hjc; simp
            · simp [hjc, Ne.symm hjc]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hWk₀ : W k₀ = fun _ => (1 : ℝ) / r := funext fun j => hunif k₀ le_rfl j
        have hpick := realStable_fin_maxRoot_selection hr fj
          (fun j => hW_monic _ fun l => by
            by_cases hl : l = k₀
            · subst hl; simp
            · rw [Function.update_of_ne hl]; exact hW1 l)
          (fun w hw0 hw1 => by
            rw [hlin w]
            refine hW_splits _ (fun l j => ?_) (fun l => ?_)
            · by_cases hl : l = k₀
              · subst hl; simp [hw0 j]
              · rw [Function.update_of_ne hl]; exact hW0 l j
            · by_cases hl : l = k₀
              · subst hl; simpa using hw1
              · rw [Function.update_of_ne hl]; exact hW1 l)
          (fun x hx => by
            rw [hlin (fun _ => 1 / r), ← hWk₀, Function.update_eq_self]; exact hpos x hx)
        obtain ⟨j₀, hj₀⟩ := hpick
        refine ⟨Function.update W k₀ (fun j' => if j' = j₀ then 1 else 0),
          fun l j => by
            by_cases hl : l = k₀
            · subst hl; simp; split_ifs <;> norm_num
            · rw [Function.update_of_ne hl]; exact hW0 l j,
          fun l => by
            by_cases hl : l = k₀
            · subst hl; simp
            · rw [Function.update_of_ne hl]; exact hW1 l,
          fun l hl => ?_,
          fun l hl j => by
            have hne : l ≠ k₀ := fun h => by subst h; dsimp [k₀] at hl; omega
            rw [Function.update_of_ne hne]; exact hunif l (by omega) j,
          hj₀⟩
        by_cases hlk : l.1 < k
        · have hne : l ≠ k₀ := fun h => by subst h; exact Nat.lt_irrefl k hlk
          obtain ⟨j, hj⟩ := hdet l hlk
          exact ⟨j, fun j' => by rw [Function.update_of_ne hne]; exact hj j'⟩
        · have hEq : l = k₀ := Fin.ext (by dsimp [k₀]; omega)
          subst hEq; exact ⟨j₀, fun j' => by simp⟩
  obtain ⟨W, _, _, hdet, _, hpos⟩ := hsel m le_rfl
  choose c hc using fun l : Fin m => hdet l l.isLt
  have hchar : ks2DiagPoly v W = (∑ l : Fin m, rankOneVec (v l (c l))).charpoly := by
    unfold ks2DiagPoly
    have hterm : ∀ c' : Fin m → Fin r,
        Polynomial.C (∏ l : Fin m, W l (c' l)) * (∑ l : Fin m, rankOneVec (v l (c' l))).charpoly =
        if c' = c then (∑ l : Fin m, rankOneVec (v l (c l))).charpoly else 0 := fun c' => by
      by_cases hcc : c' = c
      · subst hcc; simp [hc]
      · obtain ⟨l₀, hl₀⟩ : ∃ l, c' l ≠ c l := by
          by_contra hall; push Not at hall; exact hcc (funext hall)
        have hz : ∏ l : Fin m, W l (c' l) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hc l₀, hl₀])
        simp [hcc, hz]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hchar] at hpos
  let A : Matrix (Fin (r * d)) (Fin (r * d)) ℝ := ∑ l : Fin m, rankOneVec (v l (c l))
  have hA_herm : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun a b => ?_
    simp only [A, Matrix.sum_apply, rankOneVec, Matrix.of_apply, star_trivial]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨c, fun j w => ?_⟩
  let w' : Fin (r * d) → ℝ := fun p => if (finProdFinEquiv.symm p).1 = j then w (finProdFinEquiv.symm p).2 else 0
  have hray := rayleigh_le_of_charpoly_pos_above A hA_herm hpos w'
  have hw'_norm : dotProduct w' w' = dotProduct w w := by
    simp only [dotProduct, w']
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hrow : ∀ j' : Fin r, ∑ a : Fin d,
          (if j' = j then w a else 0) * (if j' = j then w a else 0) =
        if j' = j then ∑ a : Fin d, w a * w a else 0 := fun j' => by
      by_cases hjj : j' = j <;> simp [hjj]
    simp only [Equiv.symm_apply_apply, hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hw'_quad : dotProduct w' (A *ᵥ w') =
      (r : ℝ) * ∑ i ∈ Finset.univ.filter (fun i => c i = j), (dotProduct (u i) w) ^ 2 := by
    simp only [A, Matrix.sum_mulVec, dotProduct_sum]
    have hterm : ∀ i : Fin m, dotProduct w' (rankOneVec (v i (c i)) *ᵥ w') =
        if c i = j then (r : ℝ) * (dotProduct (u i) w) ^ 2 else 0 := fun i => by
      have hq : dotProduct w' (rankOneVec (v i (c i)) *ᵥ w') = (dotProduct (v i (c i)) w') ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, rankOneVec, Matrix.of_apply, sq]
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hq]
      have hdot : dotProduct (v i (c i)) w' = if c i = j then Real.sqrt r * dotProduct (u i) w else 0 := by
        simp only [dotProduct, v, liftVec, w']
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        have hrw : ∀ j' : Fin r, ∑ a : Fin d,
              (if j' = c i then Real.sqrt r * u i a else 0) * (if j' = j then w a else 0) =
            if j' = j ∧ c i = j then Real.sqrt r * ∑ a : Fin d, u i a * w a else 0 := fun j' => by
          by_cases h1 : j' = j <;> by_cases h2 : c i = j <;> simp [h1, h2, Finset.mul_sum, mul_assoc]
          · subst h1; simp [Ne.symm h2]
        simp only [Equiv.symm_apply_apply, hrw]
        by_cases hcj : c i = j <;> simp [hcj]
      rw [hdot]; by_cases hcj : c i = j
      · simp [hcj, mul_pow, Real.sq_sqrt (le_of_lt hr_pos)]
      · simp [hcj]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  rw [hw'_quad, hw'_norm] at hray
  have hbound : lam / (r : ℝ) = (1 / Real.sqrt r + Real.sqrt ε) ^ 2 := by
    dsimp only [lam]
    have hsr : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
    rw [Real.sqrt_mul (le_of_lt hr_pos)]
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (le_of_lt hr_pos)
    field_simp [hsr, ne_of_gt hr_pos]; nlinarith [hsq]
  have hdiv : ∑ i ∈ Finset.univ.filter (fun i => c i = j), (dotProduct (u i) w) ^ 2 ≤
      (lam / (r : ℝ)) * dotProduct w w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]; linarith
  rwa [hbound] at hdiv

/-- Gram matrix `G_{i,k} = u_i ⬝ᵥ u_k` of a frame `u : Fin m → Fin d → ℝ`. -/
def frameGramMat {d m : Nat} (u : Fin m → Fin d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k => dotProduct (u i) (u k)

/-- **Weaver '04 Paving Reduction from `KS_2` (`weaver04_ks2_to_paving_reduction`):**
For any isotropic frame `u : Fin m → Fin d → ℝ` (`∑ u_i u_iᵀ = I_d`) with `‖u_i‖² ≤ ε`, the
`KS_2` partition `c : Fin m → Fin r` yields a principal-submatrix paving of the projection Gram
matrix `G = frameGramMat u` with every block quadratic form bounded by `(1 / √r + √ε)² ‖y‖²`. -/
theorem weaver04_ks2_to_paving_reduction {d m r : Nat} (hr : 1 ≤ r) (u : Fin m → Fin d → ℝ)
    (hiso : ∑ i : Fin m, rankOneVec (u i) = 1) {ε : ℝ}
    (hnorm : ∀ i : Fin m, dotProduct (u i) (u i) ≤ ε) :
    ∃ c : Fin m → Fin r, ∀ (j : Fin r) (y : Fin m → ℝ),
      (∀ i, c i ≠ j → y i = 0) →
      dotProduct y (frameGramMat u *ᵥ y) ≤
        (1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct y y := by
  obtain ⟨c, hc⟩ := mss15b_ks2_main_theorem hr u hiso hnorm
  refine ⟨c, fun j y hy => ?_⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun i => c i = j)
  let w : Fin d → ℝ := fun a => ∑ i ∈ S, y i * u i a
  have hquad : dotProduct y (frameGramMat u *ᵥ y) = dotProduct w w := by
    simp only [dotProduct, Matrix.mulVec, frameGramMat, Matrix.of_apply, w]
    have hsupp : ∀ f : Fin m → ℝ, ∑ i : Fin m, y i * f i = ∑ i ∈ S, y i * f i := fun f => by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hy i hi]
    rw [hsupp]
    have hinner : ∀ i ∈ S, ∑ k : Fin m, (∑ a : Fin d, u i a * u k a) * y k =
        ∑ a : Fin d, u i a * ∑ k ∈ S, y k * u k a := fun i _ => by
      trans ∑ k ∈ S, (∑ a : Fin d, u i a * u k a) * y k
      · symm; refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [hy k hk]
      · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun i hi => by rw [hinner i hi]]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hww_eq : dotProduct w w = ∑ i ∈ S, y i * dotProduct (u i) w := by
    simp only [dotProduct, w, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have hcs : (dotProduct w w) ^ 2 ≤
      (∑ i ∈ S, (y i) ^ 2) * ∑ i ∈ S, (dotProduct (u i) w) ^ 2 := by
    rw [hww_eq]; exact Finset.sum_mul_sq_le_sq_mul_sq S y (fun i => dotProduct (u i) w)
  have hy_le : ∑ i ∈ S, (y i) ^ 2 ≤ dotProduct y y := by
    simp only [dotProduct, sq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => mul_self_nonneg (y i)
  have hks := hc j w
  have hww_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun a _ => mul_self_nonneg (w a)
  rw [hquad]
  rcases eq_or_lt_of_le hww_nn with h0 | hpos
  · rw [← h0]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
  · have hmul : (dotProduct w w) * (dotProduct w w) ≤
        ((1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct y y) * dotProduct w w := by
      calc (dotProduct w w) * (dotProduct w w) = (dotProduct w w) ^ 2 := (sq _).symm
        _ ≤ (∑ i ∈ S, (y i) ^ 2) * ∑ i ∈ S, (dotProduct (u i) w) ^ 2 := hcs
        _ ≤ dotProduct y y * ((1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct w w) :=
            mul_le_mul hy_le hks (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
        _ = ((1 / Real.sqrt r + Real.sqrt ε) ^ 2 * dotProduct y y) * dotProduct w w := by ring
    exact le_of_mul_le_mul_right hmul hpos

end BarrierShiftAndKS2

/-! ## Section 4: Choice-Free Concrete `KS_2` & Mixed-Charpoly `decide` Witnesses -/

section KS2ConcreteWitnesses

/-- Concrete 26-vector integer-scaled isotropic frame in `ℤ²` (`13` copies of `(2, 3)` and `13`
copies of `(3, -2)`, corresponding to `1 / 13`-scaled vectors in `ℚ²` with squared norm
`1 / 13 < (1 - 1 / √2)²`). -/
def ks2RationalFrame26 (i : Fin 26) (a : Fin 2) : Int :=
  if i.1 < 13 then (if a.1 = 0 then 2 else 3)
  else (if a.1 = 0 then 3 else -2)

/-- Explicit 2-coloring of `ks2RationalFrame26` (`7 + 6` vs `6 + 7` copies per direction). -/
def ks2RationalColor26 (i : Fin 26) : Bool :=
  decide (i.1 < 7 ∨ (13 ≤ i.1 ∧ i.1 < 19))

/-- Choice-free `decide` verification of the 26-vector `ℚ²` `KS_2` frame partition (scaled by `13`
into `ℤ²`, where `169 = 13²` is the identity scale): exact isotropy `∑ v_i v_iᵀ = 169 I₂`, uniform
norm² `13 / 169 = 1 / 13`, strict `KS_2` threshold `1 / 13 < (1 - 1 / √2)²` (witnessed by
`13 * 49 < 169 * 4` and `2 * 10² > 14²` i.e. `10/14 > 1/√2`), and both color-class matrices
dominated by `91 I₂` (`91 / 169 = 7 / 13 < 1`). -/
theorem ks2_rational_frame_partition_decide :
    (∀ i : Fin 26, ks2RationalFrame26 i 0 ^ 2 + ks2RationalFrame26 i 1 ^ 2 = 13) ∧
    (((List.finRange 26).map fun i => ks2RationalFrame26 i 0 * ks2RationalFrame26 i 0).sum = 169) ∧
    (((List.finRange 26).map fun i => ks2RationalFrame26 i 0 * ks2RationalFrame26 i 1).sum = 0) ∧
    (((List.finRange 26).map fun i => ks2RationalFrame26 i 1 * ks2RationalFrame26 i 1).sum = 169) ∧
    (∀ b : Bool,
      let m00 := ((List.finRange 26).map fun i => if ks2RationalColor26 i = b then
        ks2RationalFrame26 i 0 * ks2RationalFrame26 i 0 else 0).sum
      let m01 := ((List.finRange 26).map fun i => if ks2RationalColor26 i = b then
        ks2RationalFrame26 i 0 * ks2RationalFrame26 i 1 else 0).sum
      let m11 := ((List.finRange 26).map fun i => if ks2RationalColor26 i = b then
        ks2RationalFrame26 i 1 * ks2RationalFrame26 i 1 else 0).sum
      0 ≤ (91 - m00) ∧ 0 ≤ (91 - m11) ∧
      0 ≤ (91 - m00) * (91 - m11) - m01 * m01) ∧
    (91 < 169 ∧ 2 * 10 ^ 2 > 14 ^ 2 ∧ 14 ^ 2 < 13 * (14 - 10) ^ 2) := by
  decide

/-- Choice-free `decide` verification of the `2 × 2` mixed characteristic polynomial
`∏_{i=1}^3 (1 - ∂_{z_i}) det(x I + z₁ e₁e₁ᵀ + z₂ e₂e₂ᵀ + z₃ (e₁+e₂)(e₁+e₂)ᵀ)|_0 = (x - 1)(x - 3)`
evaluated across `x ∈ 0..4` via exact finite-difference expansion `∏ (2 - E_i)`. -/
theorem trivariate_mixed_charpoly_coeff_decide :
    ∀ x : Fin 5,
      let xi : Int := x.1
      let detS (b0 b1 b2 : Bool) : Int :=
        let a00 := xi + (if b0 then 1 else 0) + (if b2 then 1 else 0)
        let a01 := if b2 then 1 else 0
        let a11 := xi + (if b1 then 1 else 0) + (if b2 then 1 else 0)
        a00 * a11 - a01 * a01
      8 * detS false false false -
        4 * (detS true false false + detS false true false + detS false false true) +
        2 * (detS true true false + detS true false true + detS false true true) -
        detS true true true = (xi - 1) * (xi - 3) := by
  decide

end KS2ConcreteWitnesses

end PNP.MSS15KS2RealStableBarrierCore
