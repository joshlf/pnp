/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rauh17GraphDegreePolytopeCore
import PNP.Rauh17VerticesAndFacetsTheorem
import PNP.Rauh17ComplementSymmetryTheorem

/-!
# `k`-Star Density Polytopes: Non-Cyclic Projections, Repaired `Theorem 17`, and Unified Atlas

Completes the finite-`N` formalization of Johannes Rauh, *"The Polytope of `k`-star Densities"*,
*The Electronic Journal of Combinatorics* **24**(1) (2017), `#P1.4`, pp. 1–21
(`doi:10.37236/4471`) strictly over exact `ℚ` / `ℤ` / `ℕ` with zero direct Mathlib imports:

1. **Section 1 (`Lemma 18` & `k = 2` Rigidity, `Section 5`):** Proves trapezoid rigidity at
   `(2, 3)`, `k = 2` rigidity for odd `N ≥ 5` via edge-intersection invariants and `φ`-symmetry,
   and `Lemma 18` (`k ≥ 3`, odd `N ≥ 5`, `k < N`) via finite-minimum rational pivoting.
2. **Section 2 (Repaired `Theorem 17`):** Classifies `Aut_aff(P_{k;N})` for all odd `N ≥ 3`,
   `2 ≤ k ≤ N - 1`: `S_{(N+1)/2} × S_{(N-1)/2}` at `N = k + 1`, `(ℤ/2ℤ)^{(k+1)/2}` at odd
   `k ≥ 3, N = k + 2`, and `{id, φ}` for all `N ≥ k + 3`.
3. **Section 3 (Concrete Refutation / Cardinality Witnesses & Top-Level Atlas):** Packages exact
   finite witnesses (`|Aut(P̃_{3;5})| = |Aut(P_{3;5})| = 4`, `|Aut(P̃_{5;7})| = 8`,
   `|Aut(P̃_{4;6})| = 2`, `|Aut(P_{2;3})| = 2`, `|Aut(P_{4;5})| = 12`, `[3 - 1]_3 = 0`) and all
   theorems into `Rauh17KStarPolytopePackage` and `rauh17_kstar_polytope_atlas`.
-/
set_option autoImplicit false
open scoped Matrix Pointwise BigOperators
namespace PNP.Rauh17KStarPolytopeAtlas
open Polynomial Equiv
open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.Pashkovich14SymExtensionStructCore
open PNP.BogomolovFM14GaleEvennessAndCyclicCore
open PNP.Rauh17GraphDegreePolytopeCore
open PNP.Rauh17VerticesAndFacetsTheorem
open PNP.Rauh17ComplementSymmetryTheorem
/-! ## Section 1: `Lemma 18` & `k = 2` Rigidity (`P_{k;N}` for Odd `N ≥ 3`) -/
section Lemma18AndK2Rigidity
private lemma k2_odd_ge5_top_edge_unique {m N : ℕ} (hm : N = 2 * m + 1) (hm2 : 2 ≤ m)
    {M : Set (Fin 2 → ℚ)} {φM : AffineAuto 2}
    (hφM_M : φM.apply '' M = M)
    (hφM_p0 : φM.apply (momentPt 2 (0 : ℚ)) = momentPt 2 ((2 * m : ℕ) : ℚ))
    (hφM_t1 : ∀ c : Fin 2 → ℚ, (φM.lin.valᵀ *ᵥ c) 1 = c 1)
    (hext0 : IsExtremePoint M (momentPt 2 (0 : ℚ)))
    (hextM : IsExtremePoint M (momentPt 2 ((2 * m : ℕ) : ℚ)))
    (hext_q10 : IsExtremePoint M ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • momentPt 2 (1 : ℚ) +
      (1 / (N : ℚ)) • momentPt 2 (0 : ℚ)))
    (hM_b : ∀ x ∈ M, 0 ≤ x 0 ∧ x 0 ≤ (2 * m : ℚ) ∧ x 1 ≤ (2 * m : ℚ) * x 0 ∧ x 0 ≤ x 1 ∧
      2 * x 0 - x 1 ≤ ((N - 1 : ℕ) : ℚ) / (N : ℚ))
    (hM_secM : ∀ x ∈ M, (4 * m - 1 : ℚ) * x 0 - (2 * m * (2 * m - 1) : ℚ) ≤ x 1)
    (hE_top : IsEdgeLine M ![-(2 * m : ℚ), 1] 0)
    (hE_sec0 : IsEdgeLine M ![1, -1] 0)
    (hE_cut1 : IsEdgeLine M ![2, -1] (((N - 1 : ℕ) : ℚ) / (N : ℚ)))
    (hE_secM : IsEdgeLine M ![(4 * m - 1 : ℚ), -1] (2 * m * (2 * m - 1) : ℚ))
    (hedge_class : ∀ c γ, IsEdgeLine M c γ → (c 1 > 0 ∧ c 0 = -(2 * m : ℚ) * c 1 ∧ γ = 0) ∨ c 1 < 0) :
    ContainsAllEdgeIntersections M ![-(2 * m : ℚ), 1] 0 ∧
    (∀ c γ, IsEdgeLine M c γ → c 1 < 0 → ¬ ContainsAllEdgeIntersections M c γ) := by
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) := div_pos (Nat.cast_pos.mpr (by omega)) hNpos
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hNpos
  have hsumN := pred_div_add_inv_eq_one (by omega : 1 ≤ N)
  have hm0_0 : momentPt 2 (0 : ℚ) 0 = 0 := by simp [momentPt]
  have hm0_1 : momentPt 2 (0 : ℚ) 1 = 0 := by simp [momentPt]
  have hm1_0 : momentPt 2 (1 : ℚ) 0 = 1 := by simp [momentPt]
  have hm1_1 : momentPt 2 (1 : ℚ) 1 = 1 := by simp [momentPt]
  have hmM_0 : momentPt 2 ((2 * m : ℕ) : ℚ) 0 = (2 * m : ℚ) := by simp [momentPt]
  have hmM_1 : momentPt 2 ((2 * m : ℕ) : ℚ) 1 = (2 * m : ℚ) ^ 2 := by simp [momentPt]
  have hC_top : ContainsAllEdgeIntersections M ![-(2 * m : ℚ), 1] 0 := by
    intro c₁ γ₁ c₂ γ₂ z hE1 hE2 hz1 hz2 huniq
    have htop_z : ∀ (c : Fin 2 → ℚ) (γ : ℚ), c 1 > 0 → c 0 = -(2 * m : ℚ) * c 1 → γ = 0 →
        c ⬝ᵥ z = γ → -(2 * m : ℚ) * z 0 + 1 * z 1 ≤ 0 := fun c γ hc1 h0 hγ hcz => by
      have hcz' : c 0 * z 0 + c 1 * z 1 = γ := by simpa [dotProduct, Fin.sum_univ_two] using hcz
      rw [h0, hγ] at hcz'
      linarith [(mul_eq_zero.mp (show c 1 * (z 1 - (2 * m : ℚ) * z 0) = 0 by linarith)).resolve_left (ne_of_gt hc1)]
    rw [vec2_dot]
    rcases hedge_class c₁ γ₁ hE1 with ⟨hc1, h01, hγ1⟩ | hc1; · exact htop_z _ _ hc1 h01 hγ1 hz1
    rcases hedge_class c₂ γ₂ hE2 with ⟨hc2, h02, hγ2⟩ | hc2; · exact htop_z _ _ hc2 h02 hγ2 hz2
    have hlin : ∀ (c : Fin 2 → ℚ) (γ : ℚ), c 1 < 0 → IsEdgeLine M c γ → c ⬝ᵥ z = γ →
        ∃ (a b : ℚ) (u : Fin 2 → ℚ), (∀ w, c ⬝ᵥ w - γ = (-c 1) * (a * w 0 + b - w 1)) ∧
          z 1 = a * z 0 + b ∧ (∀ w ∈ M, a * w 0 + b ≤ w 1) ∧ u ∈ M ∧ u 1 = a * u 0 + b := fun c γ hc hE hcz => by
      have hnc : 0 < -c 1 := by linarith
      let a := c 0 / (-c 1); let b := -γ / (-c 1)
      have hl : ∀ w, c ⬝ᵥ w - γ = (-c 1) * (a * w 0 + b - w 1) := fun w => by
        simp only [dotProduct, Fin.sum_univ_two, a, b]
        rw [mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hnc), mul_div_cancel₀ _ (ne_of_gt hnc)]; ring
      obtain ⟨u, _, _, hu, _, hcu, _⟩ := hE.2.2
      refine ⟨a, b, u, hl, ?_, fun w hw => ?_, hu.1, ?_⟩
      · have h0 : (-c 1) * (a * z 0 + b - z 1) = 0 := by rw [← hl z, hcz, sub_self]
        linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt hnc)]
      · have h0 : (-c 1) * (a * w 0 + b - w 1) ≤ 0 := by rw [← hl w]; linarith [hE.2.1 w hw]
        linarith [nonpos_of_mul_nonpos_right h0 hnc]
      · have h0 : (-c 1) * (a * u 0 + b - u 1) = 0 := by rw [← hl u, hcu, sub_self]
        linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt hnc)]
    obtain ⟨a₁, b₁, u₁, hl1, hz1', hval1, hu1, hu1_eq⟩ := hlin c₁ γ₁ hc1 hE1 hz1
    obtain ⟨a₂, b₂, u₂, hl2, hz2', hval2, hu2, hu2_eq⟩ := hlin c₂ γ₂ hc2 hE2 hz2
    have ha_ne : a₁ ≠ a₂ := fun ha => by
      have hb_eq : b₂ = b₁ := by rw [← ha] at hz2'; linarith
      let z' : Fin 2 → ℚ := ![z 0 + 1, a₁ * (z 0 + 1) + b₁]
      have hz'0 : z' 0 = z 0 + 1 := rfl; have hz'1 : z' 1 = a₁ * (z 0 + 1) + b₁ := rfl
      have hz'1_eq : c₁ ⬝ᵥ z' = γ₁ := by have h := hl1 z'; rw [hz'0, hz'1] at h; linarith
      have hz'2_eq : c₂ ⬝ᵥ z' = γ₂ := by have h := hl2 z'; rw [hz'0, hz'1, ← ha, hb_eq] at h; linarith
      have hcontr := congrFun (huniq z' hz'1_eq hz'2_eq) 0; rw [hz'0] at hcontr; linarith
    have h12 : a₂ * u₁ 0 + b₂ ≤ a₁ * u₁ 0 + b₁ := hu1_eq ▸ hval2 u₁ hu1
    have h21 : a₁ * u₂ 0 + b₁ ≤ a₂ * u₂ 0 + b₂ := hu2_eq ▸ hval1 u₂ hu2
    have hzb : 0 ≤ z 0 ∧ z 0 ≤ (2 * m : ℚ) := by
      have hbu1 := hM_b u₁ hu1; have hbu2 := hM_b u₂ hu2
      have hda1 : 0 ≤ (a₂ - a₁) * (z 0 - u₁ 0) := by linarith
      have hda2 : 0 ≤ (a₂ - a₁) * (u₂ 0 - z 0) := by linarith
      rcases lt_or_gt_of_ne ha_ne with hlt | hgt
      · have hpos : 0 < a₂ - a₁ := sub_pos.mpr hlt
        exact ⟨by linarith [nonneg_of_mul_nonneg_right hda1 hpos, hbu1.1],
               by linarith [nonneg_of_mul_nonneg_right hda2 hpos, hbu2.2.1]⟩
      · have hpos : 0 < a₁ - a₂ := sub_pos.mpr hgt
        exact ⟨by linarith [nonneg_of_mul_nonneg_right (show 0 ≤ (a₁ - a₂) * (z 0 - u₂ 0) by linarith) hpos, hbu2.1],
               by linarith [nonneg_of_mul_nonneg_right (show 0 ≤ (a₁ - a₂) * (u₁ 0 - z 0) by linarith) hpos, hbu1.2.1]⟩
    have hb1_0 : b₁ ≤ 0 := by have := hval1 _ hext0.1; rw [hm0_0, hm0_1] at this; linarith
    have hb1_M : a₁ * (2 * m : ℚ) + b₁ ≤ (2 * m : ℚ) ^ 2 := by
      have := hval1 _ hextM.1; rw [hmM_0, hmM_1] at this; exact this
    have hscaled : (2 * m : ℚ) * (a₁ * z 0 + b₁) = ((2 * m : ℚ) - z 0) * b₁ + z 0 * (a₁ * (2 * m : ℚ) + b₁) := by ring
    have ht1 : ((2 * m : ℚ) - z 0) * b₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hzb.2]) hb1_0
    have ht2 : z 0 * (a₁ * (2 * m : ℚ) + b₁) ≤ z 0 * (2 * m : ℚ) ^ 2 := mul_le_mul_of_nonneg_left hb1_M hzb.1
    have hmul_le : (2 * m : ℚ) * (z 1 - (2 * m : ℚ) * z 0) ≤ 0 := by rw [hz1']; linarith
    linarith [nonpos_of_mul_nonpos_right hmul_le (show (0 : ℚ) < (2 * m : ℚ) by positivity)]
  have hC_p0_false : ∀ c γ, IsEdgeLine M c γ → c 1 < 0 → c ⬝ᵥ momentPt 2 (0 : ℚ) = γ →
      ¬ ContainsAllEdgeIntersections M c γ := fun c γ hE hc1 h0eq hC => by
    let a := c 0 / (-c 1); have hnc : 0 < -c 1 := by linarith
    have hγ0 : γ = 0 := by simp [dotProduct, Fin.sum_univ_two, hm0_0, hm0_1] at h0eq; exact h0eq.symm
    have hline : ∀ w, c ⬝ᵥ w = (-c 1) * (a * w 0 - w 1) := fun w => by
      simp only [dotProduct, Fin.sum_univ_two, a]; rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hnc)]; ring
    have hq10 := hE.2.1 _ hext_q10.1; rw [hline, hγ0] at hq10
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hm0_0, hm0_1, hm1_0, hm1_1, mul_zero, add_zero,
      mul_one] at hq10
    have hq10' := nonpos_of_mul_nonpos_right hq10 hnc
    have ha_le1 : a ≤ 1 := by
      linarith [nonpos_of_mul_nonpos_left (show (a - 1) * (((N - 1 : ℕ) : ℚ) / (N : ℚ)) ≤ 0 by linarith) hN1pos]
    obtain ⟨u, v, huv, hu, hv, hcu, hcv⟩ := hE.2.2
    have hu_eq : a * u 0 = u 1 := by
      have h0 : (-c 1) * (a * u 0 - u 1) = 0 := by rw [← hline u, hcu, hγ0]
      linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt hnc)]
    have hv_eq : a * v 0 = v 1 := by
      have h0 : (-c 1) * (a * v 0 - v 1) = 0 := by rw [← hline v, hcv, hγ0]
      linarith [(mul_eq_zero.mp h0).resolve_left (ne_of_gt hnc)]
    have ha1 : a = 1 := by
      have hge1 : ∀ w ∈ M, 0 < w 0 → a * w 0 = w 1 → a = 1 := fun w hw hw0 hweq => by
        linarith [nonneg_of_mul_nonneg_left (show 0 ≤ (a - 1) * w 0 by linarith [(hM_b w hw).2.2.2.1]) hw0]
      by_cases hu0 : u 0 = 0
      · refine hge1 v hv.1 (lt_of_le_of_ne (hM_b v hv.1).1 fun h => huv ?_) hv_eq
        have hv0' : v 0 = 0 := h.symm
        have hu1 : u 1 = 0 := by rw [← hu_eq, hu0, mul_zero]
        have hv1 : v 1 = 0 := by rw [← hv_eq, hv0', mul_zero]
        ext i; fin_cases i; exact hu0.trans hv0'.symm; exact hu1.trans hv1.symm
      · exact hge1 u hu.1 (lt_of_le_of_ne (hM_b u hu.1).1 (Ne.symm hu0)) hu_eq
    have hm2q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    have hden : (0 : ℚ) < 2 * (m : ℚ) - 2 := by linarith
    let x₁ : ℚ := -((((N - 1 : ℕ) : ℚ) / (N : ℚ)) / (2 * (m : ℚ) - 2)); let z₁ : Fin 2 → ℚ := ![x₁, (2 * m : ℚ) * x₁]
    have hx1_neg : x₁ < 0 := neg_lt_zero.mpr (div_pos hN1pos hden)
    have hx1_eq : (2 * (m : ℚ) - 2) * (-x₁) = ((N - 1 : ℕ) : ℚ) / (N : ℚ) := by
      dsimp only [x₁]; rw [neg_neg, mul_div_cancel₀ _ (ne_of_gt hden)]
    have hz1 := hC _ _ _ _ z₁ hE_top hE_cut1 (by rw [vec2_dot]; simp [z₁])
      (by rw [vec2_dot]; change 2 * x₁ + -1 * ((2 * (m : ℚ)) * x₁) = _; linarith) (fun z' h1 h2 => by
        rw [vec2_dot] at h1 h2
        have hx' : z' 0 = x₁ := by
          linarith [(mul_eq_zero.mp (show (2 * (m : ℚ) - 2) * (z' 0 - x₁) = 0 by linarith)).resolve_left
            (ne_of_gt hden)]
        ext i; fin_cases i; exact hx'; change z' 1 = (2 * m : ℚ) * x₁; linarith)
    rw [hline, hγ0, ha1] at hz1; change (-c 1) * (1 * x₁ - (2 * m : ℚ) * x₁) ≤ 0 at hz1
    have hpos : 0 < 1 * x₁ - (2 * m : ℚ) * x₁ := by
      rw [show 1 * x₁ - (2 * m : ℚ) * x₁ = (2 * (m : ℚ) - 1) * (-x₁) by ring]
      exact mul_pos (by linarith) (neg_pos.mpr hx1_neg)
    exact not_lt_of_ge hz1 (mul_pos hnc hpos)
  refine ⟨hC_top, fun c γ hE hc1 hC => ?_⟩
  by_cases h0eq : c ⬝ᵥ momentPt 2 (0 : ℚ) = γ
  · exact hC_p0_false c γ hE hc1 h0eq hC
  · by_cases hMeq : c ⬝ᵥ momentPt 2 ((2 * m : ℕ) : ℚ) = γ
    · refine hC_p0_false (φM.lin.valᵀ *ᵥ c) (γ - c ⬝ᵥ φM.trans) (isEdgeLine_pullback φM hφM_M hE) ?_ ?_
        (containsAllEdgeIntersections_pullback φM hφM_M hC)
      · rw [hφM_t1]; exact hc1
      · have hd := affineAuto_pullback_dot φM c γ (momentPt 2 (0 : ℚ)); rw [hφM_p0, hMeq] at hd; linarith
    · let a := c 0 / (-c 1); let b := -γ / (-c 1); have hnc : 0 < -c 1 := by linarith
      have hline : ∀ w, c ⬝ᵥ w - γ = (-c 1) * (a * w 0 + b - w 1) := fun w => by
        simp only [dotProduct, Fin.sum_univ_two, a, b]
        rw [mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hnc), mul_div_cancel₀ _ (ne_of_gt hnc)]; ring
      have hf0 : b < 0 := by
        have hlt : (-c 1) * (a * momentPt 2 (0 : ℚ) 0 + b - momentPt 2 (0 : ℚ) 1) < 0 := by
          rw [← hline]; linarith [lt_of_le_of_ne (hE.2.1 _ hext0.1) h0eq]
        rw [hm0_0, hm0_1] at hlt; simp only [mul_zero, zero_add, sub_zero] at hlt
        exact neg_of_mul_neg_right hlt (le_of_lt hnc)
      have hfM : a * (2 * m : ℚ) + b - (2 * m : ℚ) ^ 2 < 0 := by
        have hlt : (-c 1) * (a * momentPt 2 ((2 * m : ℕ) : ℚ) 0 + b - momentPt 2 ((2 * m : ℕ) : ℚ) 1) < 0 := by
          rw [← hline]; linarith [lt_of_le_of_ne (hE.2.1 _ hextM.1) hMeq]
        rw [hmM_0, hmM_1] at hlt; exact neg_of_mul_neg_right hlt (le_of_lt hnc)
      obtain ⟨u, _, _, hu, _, hcu, _⟩ := hE.2.2; have hbu := hM_b u hu.1; have hbs := hM_secM u hu.1
      have hm2q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
      have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
      have h2m1 : (0 : ℚ) < 2 * (m : ℚ) - 1 := by linarith
      have hden1 : (0 : ℚ) < (m : ℚ) * (2 * (m : ℚ) - 1) := mul_pos hm_pos h2m1
      have hden : (0 : ℚ) < 2 * (m : ℚ) * (2 * (m : ℚ) - 1) := by linarith
      let z_star : Fin 2 → ℚ := ![(m : ℚ), (m : ℚ)]
      have hz_le := hC _ _ _ _ z_star hE_sec0 hE_secM
        (by rw [vec2_dot]; simp [z_star]) (by rw [vec2_dot]; simp [z_star]; ring)
        (fun z' h1 h2 => by
          rw [vec2_dot] at h1 h2
          have hfac : (2 * (m : ℚ) - 1) * (z' 0 - (m : ℚ)) = 0 := by linarith
          have hx' : z' 0 = (m : ℚ) := by linarith [(mul_eq_zero.mp hfac).resolve_left (ne_of_gt h2m1)]
          have hy' : z' 1 = (m : ℚ) := by linarith
          ext i; fin_cases i
          · change z' 0 = (m : ℚ); exact hx'
          · change z' 1 = (m : ℚ); exact hy')
      have hfz : a * (m : ℚ) + b - (m : ℚ) ≤ 0 := by
        have hle : (-c 1) * (a * z_star 0 + b - z_star 1) ≤ 0 := by rw [← hline]; linarith
        have hz0 : z_star 0 = (m : ℚ) := rfl; have hz1 : z_star 1 = (m : ℚ) := rfl
        rw [hz0, hz1] at hle; exact nonpos_of_mul_nonpos_right hle hnc
      have hfu : a * u 0 + b - u 1 = 0 := by
        have h0 : (-c 1) * (a * u 0 + b - u 1) = 0 := by rw [← hline u, hcu, sub_self]
        exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hnc)
      let α₂ := (u 1 - u 0) / (2 * (m : ℚ) * (2 * (m : ℚ) - 1))
      let α₁ := (2 * (m : ℚ) * u 0 - u 1) / ((m : ℚ) * (2 * (m : ℚ) - 1))
      let α₀ := (u 1 - (4 * (m : ℚ) - 1) * u 0 + 2 * (m : ℚ) * (2 * (m : ℚ) - 1)) / (2 * (m : ℚ) * (2 * (m : ℚ) - 1))
      have hα0 : 0 ≤ α₀ := div_nonneg (by linarith) (le_of_lt hden)
      have hα1 : 0 ≤ α₁ := div_nonneg (by linarith) (le_of_lt hden1)
      have hα2 : 0 ≤ α₂ := div_nonneg (by linarith) (le_of_lt hden)
      have hcomb : α₀ * b + α₁ * (a * (m : ℚ) + b - (m : ℚ)) +
          α₂ * (a * (2 * m : ℚ) + b - (2 * m : ℚ) ^ 2) = a * u 0 + b - u 1 := mul_left_cancel₀ (ne_of_gt hden) (by
        have h1 : (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) * α₀ =
            u 1 - (4 * (m : ℚ) - 1) * u 0 + 2 * (m : ℚ) * (2 * (m : ℚ) - 1) := mul_div_cancel₀ _ (ne_of_gt hden)
        have h2 : (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) * α₁ = 2 * (2 * (m : ℚ) * u 0 - u 1) := by
          dsimp only [α₁]; rw [show 2 * (m : ℚ) * (2 * (m : ℚ) - 1) = 2 * ((m : ℚ) * (2 * (m : ℚ) - 1)) by ring,
            mul_assoc, mul_div_cancel₀ _ (ne_of_gt hden1)]
        have h3 : (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) * α₂ = u 1 - u 0 := mul_div_cancel₀ _ (ne_of_gt hden)
        linear_combination b * h1 + (a * (m : ℚ) + b - (m : ℚ)) * h2 + (a * (2 * m : ℚ) + b - (2 * m : ℚ) ^ 2) * h3)
      have hsum_α : α₀ + α₂ > 0 := by
        by_contra hle; push Not at hle
        have h00 : α₀ = 0 := by linarith
        have h20 : α₂ = 0 := by linarith
        have hu1 : u 1 = u 0 := by have := (div_eq_zero_iff.mp h20).resolve_right (ne_of_gt hden); linarith
        have hu0 : u 0 = (m : ℚ) := by
          have := (div_eq_zero_iff.mp h00).resolve_right (ne_of_gt hden)
          rcases mul_eq_zero.mp (show (2 * (m : ℚ) - 1) * (u 0 - (m : ℚ)) = 0 by linarith) with h | h <;> linarith
        linarith [hbu.2.2.2.2, show ((N - 1 : ℕ) : ℚ) / (N : ℚ) ≤ 1 by linarith [hsumN]]
      have ht1 : α₁ * (a * (m : ℚ) + b - (m : ℚ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα1 hfz
      have ht02 : α₀ * b + α₂ * (a * (2 * m : ℚ) + b - (2 * m : ℚ) ^ 2) < 0 :=
        if h0p : 0 < α₀ then add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg h0p hf0)
          (mul_nonpos_of_nonneg_of_nonpos hα2 (le_of_lt hfM))
        else add_lt_of_nonpos_of_lt (mul_nonpos_of_nonneg_of_nonpos hα0 (le_of_lt hf0))
          (mul_neg_of_pos_of_neg (by linarith) hfM)
      linarith
/-- **`k = 2` rigidity for odd `N ≥ 5` (`Lemma 18` / `Theorem 17` for `k = 2`):** every affine
automorphism of `P_{2;N}` is either `id` or `φ`. -/
theorem lemma18_k2_odd_ge5 {N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N) :
    ∀ κ : PolytopeAffAut (kStarPolytope 2 N), κ.1 = idAffineAuto 2 ∨ κ.1 = complementAuto 2 := by
  intro κ; rcases hNodd with ⟨m, hm⟩; have hm2 : 2 ≤ m := by omega
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) := div_pos (Nat.cast_pos.mpr (by omega)) hNpos
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hNpos
  have hsumN := pred_div_add_inv_eq_one (by omega : 1 ≤ N)
  obtain ⟨Lauto, hLauto⟩ := linearEquiv_to_affineAuto (stirlingLinearEquiv 2 N (by omega))
  let M : Set (Fin 2 → ℚ) := Lauto.symm.apply '' kStarPolytope 2 N
  let p : Fin N → Fin 2 → ℚ := fun d => momentPt 2 (d.val : ℚ)
  let qpt : Fin N → Fin N → Fin 2 → ℚ := fun o e => (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • p o + (1 / (N : ℚ)) • p e
  have hL_mom : ∀ d : Fin N, Lauto.apply (p d) = starCol 2 N d := fun d => by
    rw [hLauto, stirlingLinearEquiv_momentPt]
  have hLinv_col : ∀ d : Fin N, Lauto.symm.apply (starCol 2 N d) = p d := fun d => by
    rw [← hL_mom d, Lauto.symm_apply]
  have hLinv_pair : ∀ o e : Fin N, Lauto.symm.apply (starPairPt 2 N o e) = qpt o e := fun o e => by
    have h0 : Lauto.apply (qpt o e) = starPairPt 2 N o e := by
      rw [hLauto]; dsimp only [qpt]; rw [map_add, map_smul, map_smul,
        stirlingLinearEquiv_momentPt, stirlingLinearEquiv_momentPt]; rfl
    rw [← h0, Lauto.symm_apply]
  have hp0 : ∀ d : Fin N, p d 0 = (d.val : ℚ) := fun d => by simp [p, momentPt]
  have hp1 : ∀ d : Fin N, p d 1 = (d.val : ℚ) ^ 2 := fun d => by simp [p, momentPt]
  let genM : Set (Fin 2 → ℚ) :=
    {x | (∃ e : Fin N, Even e.val ∧ x = p e) ∨ (∃ o e : Fin N, Odd o.val ∧ Even e.val ∧ x = qpt o e)}
  have hM_hull : M = convexHull ℚ genM := by
    dsimp only [M]; rw [kStarPolytope_eq_convexHull_gen (by omega) ⟨m, hm⟩, affineAuto_image_convexHull]
    congr 1; ext y; constructor
    · rintro ⟨_, (⟨e, he, rfl⟩ | ⟨o, e, ho, he, rfl⟩), hy⟩
      · left; exact ⟨e, he, hy.symm.trans (hLinv_col e)⟩
      · right; exact ⟨o, e, ho, he, hy.symm.trans (hLinv_pair o e)⟩
    · rintro (⟨e, he, rfl⟩ | ⟨o, e, ho, he, rfl⟩)
      · exact ⟨starCol 2 N e, Or.inl ⟨e, he, rfl⟩, hLinv_col e⟩
      · exact ⟨starPairPt 2 N o e, Or.inr ⟨o, e, ho, he, rfl⟩, hLinv_pair o e⟩
  have hM_ext : ∀ x, IsExtremePoint M x ↔ IsExtremePoint (kStarPolytope 2 N) (Lauto.apply x) := fun x => by
    have h := affineAuto_isExtremePoint_image Lauto.symm (kStarPolytope 2 N) (Lauto.apply x)
    rw [Lauto.symm_apply] at h; exact h
  let d0 : Fin N := ⟨0, by omega⟩; let d1 : Fin N := ⟨1, by omega⟩; let d2 : Fin N := ⟨2, by omega⟩
  let dM : Fin N := ⟨2 * m, by omega⟩
  have hext_even : ∀ e : Fin N, Even e.val → IsExtremePoint M (p e) := fun e he =>
    (hM_ext _).mpr (by rw [hL_mom]; exact starCol_isExtremePoint_of_even (by omega) ⟨m, hm⟩ (by omega) (by omega) e he)
  have hext_q10 : IsExtremePoint M (qpt d1 d0) := (hM_ext _).mpr (by
    rw [← hLinv_pair d1 d0, Lauto.apply_symm, thm6_kStarPolytope_extremePoint_iff (by omega) ⟨m, hm⟩ (by omega) (by
      omega)]
    exact Or.inr ⟨d1, d0, ⟨⟨0, rfl⟩, ⟨0, rfl⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩, rfl⟩)
  have hext_q12 : IsExtremePoint M (qpt d1 d2) := (hM_ext _).mpr (by
    rw [← hLinv_pair d1 d2, Lauto.apply_symm, thm6_kStarPolytope_extremePoint_iff (by omega) ⟨m, hm⟩ (by omega) (by
      omega)]
    exact Or.inr ⟨d1, d2, ⟨⟨0, rfl⟩, ⟨1, rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩, rfl⟩)
  let φMat : Matrix (Fin 2) (Fin 2) ℚ := ![![-1, 0], ![-(4 * m : ℚ), 1]]
  have hφsq : φMat * φMat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      first | (rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]; simp [φMat])
            | (rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]; simp [φMat])
  let φM : AffineAuto 2 := ⟨⟨φMat, φMat, hφsq, hφsq⟩, ![(2 * m : ℚ), (4 * m ^ 2 : ℚ)]⟩
  have hφM_apply : ∀ x : Fin 2 → ℚ, φM.apply x = ![(2 * m : ℚ) - x 0, (4 * m ^ 2 : ℚ) - (4 * m : ℚ) * x 0 + x 1] :=
    fun x => funext fun i => by
      fin_cases i <;> (simp [φM, φMat, AffineAuto.apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; try ring)
  have hφM_p : ∀ d : Fin N, φM.apply (p d) = p ⟨2 * m - d.val, by omega⟩ := fun d => by
    have hdle : d.val ≤ 2 * m := by omega
    rw [hφM_apply]; ext i; fin_cases i
    · change (2 * (m : ℚ)) - p d 0 = p ⟨2 * m - d.val, by omega⟩ 0
      rw [hp0, hp0]; dsimp only; rw [Nat.cast_sub hdle]; push_cast; ring
    · change (4 * (m : ℚ) ^ 2) - (4 * (m : ℚ)) * p d 0 + p d 1 = p ⟨2 * m - d.val, by omega⟩ 1
      rw [hp0, hp1, hp1]; dsimp only; rw [Nat.cast_sub hdle]; push_cast; ring
  have hφM_M : φM.apply '' M = M := by
    have hsub : ∀ x ∈ genM, φM.apply x ∈ genM := by
      rintro _ (⟨e, ⟨r, hr⟩, rfl⟩ | ⟨o, e, ⟨r, hr⟩, ⟨s, hs⟩, rfl⟩)
      · have he_lt := e.isLt; exact Or.inl ⟨⟨2 * m - e.val, by omega⟩, ⟨m - r, by dsimp; omega⟩, hφM_p e⟩
      · have ho_lt := o.isLt; have he_lt := e.isLt
        refine Or.inr ⟨⟨2 * m - o.val, by omega⟩, ⟨2 * m - e.val, by omega⟩,
          ⟨m - 1 - r, by dsimp; omega⟩, ⟨m - s, by dsimp; omega⟩, ?_⟩
        dsimp only [qpt]
        rw [← show 1 - (((N - 1 : ℕ) : ℚ) / (N : ℚ)) = 1 / (N : ℚ) by linarith [hsumN],
          φM.apply_affine_comb, hφM_p o, hφM_p e]
    have hinv : ∀ x, φM.apply (φM.apply x) = x := fun x => by
      rw [hφM_apply, hφM_apply]; ext i; fin_cases i <;> (simp; try ring)
    rw [hM_hull, affineAuto_image_convexHull]; congr 1
    exact Set.ext fun y => ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hsub x hx, fun hy => ⟨φM.apply y, hsub y hy, hinv y⟩⟩
  have hdot_q : ∀ (a b : ℚ) (o e : Fin N), ![a, b] ⬝ᵥ qpt o e =
      (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * (a * (o.val : ℚ) + b * (o.val : ℚ) ^ 2) +
        (1 / (N : ℚ)) * (a * (e.val : ℚ) + b * (e.val : ℚ) ^ 2) := fun a b o e => by
    simp only [qpt, dotProduct_add, dotProduct_smul, smul_eq_mul, vec2_dot, hp0, hp1]
  have hM_le : ∀ (a b γ : ℚ), (∀ e : Fin N, Even e.val → a * (e.val : ℚ) + b * (e.val : ℚ) ^ 2 ≤ γ) →
      (∀ o e : Fin N, Odd o.val → Even e.val →
        (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * (a * (o.val : ℚ) + b * (o.val : ℚ) ^ 2) +
          (1 / (N : ℚ)) * (a * (e.val : ℚ) + b * (e.val : ℚ) ^ 2) ≤ γ) → ∀ x ∈ M, ![a, b] ⬝ᵥ x ≤ γ := fun a b γ he hq =>
    hM_hull ▸ convexHull_min (by
      rintro _ (⟨e, hev, rfl⟩ | ⟨o, e, ho, hev, rfl⟩)
      · change ![a, b] ⬝ᵥ p e ≤ γ; rw [vec2_dot, hp0, hp1]; exact he e hev
      · change ![a, b] ⬝ᵥ qpt o e ≤ γ; rw [hdot_q]; exact hq o e ho hev) (convex_le_dot ![a, b] γ)
  have hM_b : ∀ x ∈ M, 0 ≤ x 0 ∧ x 0 ≤ (2 * m : ℚ) ∧ x 1 ≤ (2 * m : ℚ) * x 0 ∧ x 0 ≤ x 1 ∧
      2 * x 0 - x 1 ≤ ((N - 1 : ℕ) : ℚ) / (N : ℚ) := by
    have hnat_sq : ∀ n : ℕ, (n : ℚ) ≤ (n : ℚ) ^ 2 := fun n => by
      have hq : (n : ℚ) ≤ ((n * n : ℕ) : ℚ) := by exact_mod_cast Nat.le_mul_self n
      push_cast at hq; nlinarith
    have hpt : ∀ d : Fin N, (d.val : ℚ) ^ 2 ≤ (2 * m : ℚ) * (d.val : ℚ) := fun d => by
      have : (d.val : ℚ) ≤ (2 * m : ℚ) := by exact_mod_cast (by omega : d.val ≤ 2 * m)
      nlinarith [Nat.cast_nonneg (α := ℚ) d.val]
    have he_le : ∀ e : Fin N, Even e.val → 2 * (e.val : ℚ) - (e.val : ℚ) ^ 2 ≤ 0 := fun e ⟨r, hr⟩ => by
      have hq : (e.val : ℚ) = 2 * (r : ℚ) := by exact_mod_cast (by omega : e.val = 2 * r)
      rw [hq]; nlinarith [hnat_sq r]
    have h1 := hM_le (-1) 0 0 (fun e _ => by linarith [Nat.cast_nonneg (α := ℚ) e.val])
      (fun o e _ _ => by nlinarith [Nat.cast_nonneg (α := ℚ) o.val, Nat.cast_nonneg (α := ℚ) e.val])
    have h3 := hM_le (-(2 * m : ℚ)) 1 0 (fun e _ => by linarith [hpt e]) (fun o e _ _ => by nlinarith [hpt o, hpt e])
    have h4 := hM_le 1 (-1) 0 (fun e _ => by linarith [hnat_sq e.val])
      (fun o e _ _ => by nlinarith [hnat_sq o.val, hnat_sq e.val])
    have h6 := hM_le 2 (-1) (((N - 1 : ℕ) : ℚ) / (N : ℚ)) (fun e he => by linarith [he_le e he])
      (fun o e _ he => by nlinarith [sq_nonneg ((o.val : ℚ) - 1), he_le e he])
    intro x hx; have b1 := h1 x hx; have b1' := h1 (φM.apply x) (hφM_M.subset ⟨x, hx, rfl⟩)
    have b3 := h3 x hx; have b4 := h4 x hx; have b6 := h6 x hx
    rw [vec2_dot] at b1 b1' b3 b4 b6; rw [hφM_apply] at b1'; simp only [Matrix.cons_val_zero] at b1'
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hM_secM : ∀ x ∈ M, (4 * m - 1 : ℚ) * x 0 - (2 * m * (2 * m - 1) : ℚ) ≤ x 1 := fun x hx => by
    have h := (hM_b (φM.apply x) (hφM_M.subset ⟨x, hx, rfl⟩)).2.2.2.1; rw [hφM_apply] at h; simp at h; linarith
  have hE_top : IsEdgeLine M ![-(2 * m : ℚ), 1] 0 :=
    ⟨fun h => by simpa using congrFun h 1, fun x hx => by rw [vec2_dot]; linarith [(hM_b x hx).2.2.1],
      p d0, p dM, fun h => by have := congrFun h 0; simp [hp0, d0, dM] at this; omega,
      hext_even d0 ⟨0, rfl⟩, hext_even dM ⟨m, by dsimp [dM]; omega⟩,
      by rw [vec2_dot, hp0, hp1]; simp [d0], by rw [vec2_dot, hp0, hp1]; simp [dM]; ring⟩
  have hE_sec0 : IsEdgeLine M ![1, -1] 0 :=
    ⟨fun h => by simpa using congrFun h 0, fun x hx => by rw [vec2_dot]; linarith [(hM_b x hx).2.2.2.1],
      p d0, qpt d1 d0, fun h => by have := congrFun h 0; simp [qpt, hp0, d0, d1] at this; linarith,
      hext_even d0 ⟨0, rfl⟩, hext_q10, by rw [vec2_dot, hp0, hp1]; simp [d0], by rw [hdot_q]; simp [d0, d1]⟩
  have hE_cut1 : IsEdgeLine M ![2, -1] (((N - 1 : ℕ) : ℚ) / (N : ℚ)) :=
    ⟨fun h => by have := congrFun h 1; norm_num at this, fun x hx => by rw [vec2_dot]; linarith [(hM_b x hx).2.2.2.2],
      qpt d1 d0, qpt d1 d2, fun h => by have := congrFun h 0; simp [qpt, hp0, d0, d1, d2] at this; linarith,
      hext_q10, hext_q12, by rw [hdot_q]; simp [d0, d1]; ring, by rw [hdot_q]; simp [d1, d2]; ring⟩
  have hE_secM : IsEdgeLine M ![(4 * m - 1 : ℚ), -1] (2 * m * (2 * m - 1) : ℚ) := by
    have h := isEdgeLine_pullback φM hφM_M hE_sec0
    have hc_eq : φM.lin.valᵀ *ᵥ ![1, -1] = ![(4 * m - 1 : ℚ), -1] := funext fun i => by
      fin_cases i
      · change (φM.lin.valᵀ *ᵥ ![1, -1]) 0 = 4 * (m : ℚ) - 1
        simp [φM, φMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose]; ring
      · change (φM.lin.valᵀ *ᵥ ![1, -1]) 1 = -1
        simp [φM, φMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose]
    have hγ_eq : 0 - ![1, -1] ⬝ᵥ φM.trans = (2 * m * (2 * m - 1) : ℚ) := by rw [vec2_dot]; simp [φM]; ring
    rwa [hc_eq, hγ_eq] at h
  have hedge_class : ∀ c γ, IsEdgeLine M c γ → (c 1 > 0 ∧ c 0 = -(2 * m : ℚ) * c 1 ∧ γ = 0) ∨ c 1 < 0 := by
    intro c γ ⟨hc0, hval, u, v, huv, hu, hv, hcu, hcv⟩
    have hm_pos : (0 : ℚ) < (2 * m : ℚ) := by positivity
    have hbu := hM_b u hu.1; have hbv := hM_b v hv.1
    have hnot_vert : c 1 ≠ 0 := fun hc1 => by
      have hc0' : c 0 ≠ 0 := fun h0 => hc0 (by ext i; fin_cases i <;> assumption)
      have hv_eq : ∀ w ∈ M, c 0 * w 0 ≤ γ := fun w hw => by simpa [dotProduct, Fin.sum_univ_two, hc1] using hval w hw
      have hu_eq : c 0 * u 0 = γ := by simpa [dotProduct, Fin.sum_univ_two, hc1] using hcu
      have hv_eq' : c 0 * v 0 = γ := by simpa [dotProduct, Fin.sum_univ_two, hc1] using hcv
      have hx_eq : u 0 = v 0 := mul_left_cancel₀ hc0' (hu_eq.trans hv_eq'.symm)
      by_cases hpos : 0 < c 0
      · have hM' := hv_eq (p dM) (hext_even dM ⟨m, by dsimp [dM]; omega⟩).1; rw [hp0] at hM'; simp only [dM] at hM';
        push_cast at hM'
        have huM : u 0 = (2 * m : ℚ) := le_antisymm hbu.2.1 (by nlinarith)
        have hvM : v 0 = (2 * m : ℚ) := hx_eq ▸ huM
        have hu1 : u 1 = (2 * m : ℚ) ^ 2 := by
          have hs := hM_secM u hu.1; rw [huM] at hs; have ht := hbu.2.2.1; rw [huM] at ht; linarith
        have hv1 : v 1 = (2 * m : ℚ) ^ 2 := by
          have hs := hM_secM v hv.1; rw [hvM] at hs; have ht := hbv.2.2.1; rw [hvM] at ht; linarith
        exact huv (by ext i; fin_cases i; exact huM.trans hvM.symm; exact hu1.trans hv1.symm)
      · have hneg : c 0 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc0'
        have h0' := hv_eq (p d0) (hext_even d0 ⟨0, rfl⟩).1; rw [hp0] at h0'
        simp only [d0, Nat.cast_zero, mul_zero] at h0'
        have hu0 : u 0 = 0 := le_antisymm (by nlinarith) hbu.1
        have hv0 : v 0 = 0 := hx_eq ▸ hu0
        have hu1 : u 1 = 0 := by have ht := hbu.2.2.1; have hl := hbu.2.2.2.1; rw [hu0] at ht hl; linarith
        have hv1 : v 1 = 0 := by have ht := hbv.2.2.1; have hl := hbv.2.2.2.1; rw [hv0] at ht hl; linarith
        exact huv (by ext i; fin_cases i; exact hu0.trans hv0.symm; exact hu1.trans hv1.symm)
    rcases lt_or_gt_of_ne hnot_vert with hlt | hgt
    · exact Or.inr hlt
    · left
      have h0 : 0 ≤ γ := by
        have := hval (p d0) (hext_even d0 ⟨0, rfl⟩).1; simp [dotProduct, Fin.sum_univ_two, hp0, hp1, d0] at this
        exact this
      have hM_nn : 0 ≤ γ - c 0 * (2 * m : ℚ) - c 1 * (2 * m : ℚ) ^ 2 := by
        have := hval (p dM) (hext_even dM ⟨m, by dsimp [dM]; omega⟩).1
        simp only [dotProduct, Fin.sum_univ_two, hp0, hp1, dM] at this; push_cast at this; linarith
      set B := γ - c 0 * (2 * m : ℚ) - c 1 * (2 * m : ℚ) ^ 2
      have hdecomp : ∀ x ∈ M, c ⬝ᵥ x = γ →
          ((2 * m : ℚ) - x 0) * γ = 0 ∧ x 0 * B = 0 ∧ x 1 = (2 * m : ℚ) * x 0 := fun x hx hcx => by
        have hbx := hM_b x hx
        have h1 : ((2 * m : ℚ) - x 0) * γ + x 0 * B + (2 * m : ℚ) * c 1 * ((2 * m : ℚ) * x 0 - x 1) = 0 := by
          have : c 0 * x 0 + c 1 * x 1 = γ := by simpa [dotProduct, Fin.sum_univ_two] using hcx
          dsimp [B]; linear_combination -(2 * (m : ℚ)) * this
        have ht1 : 0 ≤ ((2 * m : ℚ) - x 0) * γ := mul_nonneg (by linarith [hbx.2.1]) h0
        have ht2 : 0 ≤ x 0 * B := mul_nonneg hbx.1 hM_nn
        have ht3 : 0 ≤ (2 * m : ℚ) * c 1 * ((2 * m : ℚ) * x 0 - x 1) :=
          mul_nonneg (mul_nonneg (le_of_lt hm_pos) (le_of_lt hgt)) (by linarith [hbx.2.2.1])
        have hz3 : (2 * m : ℚ) * c 1 * ((2 * m : ℚ) * x 0 - x 1) = 0 := by linarith
        have hx1 : (2 * m : ℚ) * x 0 - x 1 = 0 := (mul_eq_zero.mp hz3).resolve_left (ne_of_gt (mul_pos hm_pos hgt))
        exact ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨h_u0, h_uM, hu_top⟩ := hdecomp u hu.1 hcu; obtain ⟨h_v0, h_vM, hv_top⟩ := hdecomp v hv.1 hcv
      have hγ0 : γ = 0 := by
        by_contra hγne
        have huM : u 0 = (2 * m : ℚ) := by linarith [(mul_eq_zero.mp h_u0).resolve_right hγne]
        have hvM : v 0 = (2 * m : ℚ) := by linarith [(mul_eq_zero.mp h_v0).resolve_right hγne]
        exact huv (funext fun i => by fin_cases i; exact huM.trans hvM.symm; simp [hu_top, hv_top, huM, hvM])
      have hB0 : B = 0 := by
        by_contra hne
        have hu0 : u 0 = 0 := (mul_eq_zero.mp h_uM).resolve_right hne
        have hv0 : v 0 = 0 := (mul_eq_zero.mp h_vM).resolve_right hne
        exact huv (funext fun i => by fin_cases i; exact hu0.trans hv0.symm; simp [hu_top, hv_top, hu0, hv0])
      have hc0_eq : (2 * m : ℚ) * (c 0 + (2 * m : ℚ) * c 1) = 0 := by dsimp [B] at hB0; linarith
      exact ⟨hgt, by linarith [(mul_eq_zero.mp hc0_eq).resolve_left (ne_of_gt hm_pos)], hγ0⟩
  have ⟨hC_top, hC_lower_false⟩ := k2_odd_ge5_top_edge_unique hm hm2 hφM_M
    (by simpa [p, d0, dM] using hφM_p d0)
    (fun c => by simp [φM, φMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose])
    (by simpa [p, d0] using hext_even d0 ⟨0, rfl⟩)
    (by simpa [p, dM] using hext_even dM ⟨m, by dsimp [dM]; omega⟩)
    (by simpa [qpt, p, d0, d1] using hext_q10)
    hM_b hM_secM hE_top hE_sec0 hE_cut1 hE_secM hedge_class
  let μ : AffineAuto 2 := compAffineAuto Lauto.symm (compAffineAuto κ.1 Lauto)
  have hμ_M : μ.apply '' M = M := by
    ext y; simp only [Set.mem_image, M, μ, compAffineAuto_apply]; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [Lauto.apply_symm]; exact ⟨κ.1.apply z, κ.2.subset ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩; obtain ⟨w, hw, hzw⟩ := κ.2.symm.subset hz
      exact ⟨Lauto.symm.apply w, ⟨w, hw, rfl⟩, by rw [Lauto.apply_symm, hzw]⟩
  have hpull_pos := (hedge_class _ _ (isEdgeLine_pullback μ hμ_M hE_top)).resolve_right
    fun hlt => hC_lower_false _ _ (isEdgeLine_pullback μ hμ_M hE_top) hlt
      (containsAllEdgeIntersections_pullback μ hμ_M hC_top)
  have hμ_fixes_top : ∀ x, (x = p d0 ∨ x = p dM) → μ.apply x = p d0 ∨ μ.apply x = p dM := fun x hx0M => by
    have hdot0 : ![-(2 * m : ℚ), 1] ⬝ᵥ μ.apply x = 0 := by
      have hd := affineAuto_pullback_dot μ ![-(2 * m : ℚ), 1] 0 x
      have hx_top : x 1 = (2 * m : ℚ) * x 0 := by rcases hx0M with rfl | rfl <;> simp [hp0, hp1, d0, dM]; ring
      have hL : (μ.lin.valᵀ *ᵥ ![-(2 * m : ℚ), 1]) ⬝ᵥ x = 0 := by
        simp only [dotProduct, Fin.sum_univ_two, hpull_pos.2.1, hx_top]; ring
      linarith [hpull_pos.2.2]
    have hx_ext : IsExtremePoint M x := hx0M.elim (fun h => h ▸ hext_even d0 ⟨0, rfl⟩)
      (fun h => h ▸ hext_even dM ⟨m, by dsimp [dM]; omega⟩)
    have hμx_gen : μ.apply x ∈ genM := mem_of_isExtremePoint_convexHull
      (hM_hull ▸ (affineAuto_isExtremePoint_iff μ hμ_M x).mpr hx_ext)
    rw [vec2_dot] at hdot0; rcases hμx_gen with ⟨e, _, heq⟩ | ⟨o, e, ho, _, heq⟩
    · rw [heq] at hdot0; simp only [hp0, hp1] at hdot0
      rcases mul_eq_zero.mp (show (e.val : ℚ) * ((e.val : ℚ) - (2 * m : ℚ)) = 0 by linarith) with h0 | hM'
      · left; rw [heq]; congr 1; exact Fin.ext (by exact_mod_cast h0)
      · right; rw [heq]; congr 1; exact Fin.ext (by
          have : (e.val : ℚ) = ((2 * m : ℕ) : ℚ) := by push_cast; linarith
          exact_mod_cast this)
    · exfalso; rw [heq] at hdot0; simp only [qpt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0, hp1] at hdot0
      have ho1 : 0 < (o.val : ℚ) ∧ (o.val : ℚ) < (2 * m : ℚ) := by
        rcases ho with ⟨r, hr⟩; exact ⟨Nat.cast_pos.mpr (by omega), by exact_mod_cast (by omega : o.val < 2 * m)⟩
      have ho_lt : (o.val : ℚ) ^ 2 < (2 * m : ℚ) * (o.val : ℚ) := by nlinarith
      have he_le : (e.val : ℚ) ^ 2 ≤ (2 * m : ℚ) * (e.val : ℚ) := by
        have : (e.val : ℚ) ≤ (2 * m : ℚ) := by exact_mod_cast (by omega : e.val ≤ 2 * m)
        nlinarith [Nat.cast_nonneg (α := ℚ) e.val]
      nlinarith
  have hfix_id : ∀ ν : AffineAuto 2, ν.apply '' M = M → ν.apply (p d0) = p d0 →
      ν.apply (p dM) = p dM → ν = idAffineAuto 2 := fun ν hνM hν0 hνM_pt =>
    k2_odd_ge5_fix_id hm hm2 hM_hull hM_b hE_sec0 hedge_class
      (by simpa [qpt, p, d0, d1] using hext_q10) hνM
      (by simpa [p, d0] using hν0) (by simpa [p, dM] using hνM_pt)
  rcases hμ_fixes_top (p d0) (Or.inl rfl) with h00 | h0M
  · left
    have hMM : μ.apply (p dM) = p dM := (hμ_fixes_top (p dM) (Or.inr rfl)).resolve_left fun h => by
      have := congrFun (μ.bijective.1 (h.trans h00.symm)) 0; simp [hp0, d0, dM] at this; omega
    have hμ_id := hfix_id μ hμ_M h00 hMM
    refine affineAuto_eq_of_eq_on_affIndep (starCol_affineIndependent (k := 2) (N := N) (by omega) (by omega)
      (fun i : Fin 3 => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))) fun i => ?_
    have h1 := congrArg
      (fun ν : AffineAuto 2 => Lauto.apply (ν.apply (Lauto.symm.apply (starCol 2 N ⟨i.val, by omega⟩)))) hμ_id
    dsimp only [μ] at h1; simpa [compAffineAuto_apply, Lauto.apply_symm, idAffineAuto_apply] using h1
  · right
    have hM0 : μ.apply (p dM) = p d0 := (hμ_fixes_top (p dM) (Or.inr rfl)).resolve_right fun h => by
      have := congrFun (μ.bijective.1 (h.trans h0M.symm)) 0; simp [hp0, d0, dM] at this; omega
    have hcomp_P := (thm15_complement_symmetry (k := 2) (N := N) (by omega) (by omega)).2.2
    let κ' : AffineAuto 2 := compAffineAuto (complementAuto 2) κ.1
    let ν : AffineAuto 2 := compAffineAuto Lauto.symm (compAffineAuto κ' Lauto)
    have hνM : ν.apply '' M = M := by
      ext y; simp only [Set.mem_image, M, ν, κ', compAffineAuto_apply]; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [Lauto.apply_symm]
        exact ⟨_, hcomp_P.subset ⟨κ.1.apply z, κ.2.subset ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩; obtain ⟨w, hw, hzw⟩ := κ.2.symm.subset (hcomp_P.subset ⟨z, hz, rfl⟩)
        exact ⟨Lauto.symm.apply w, ⟨w, hw, rfl⟩, by rw [Lauto.apply_symm, hzw, complementAuto_involution]⟩
    have hν0 : ν.apply (p d0) = p d0 := by
      have h1 : κ.1.apply (Lauto.apply (p d0)) = Lauto.apply (p dM) := by
        have := congrArg Lauto.apply h0M; dsimp only [μ] at this
        rwa [compAffineAuto_apply, compAffineAuto_apply, Lauto.apply_symm] at this
      dsimp only [ν, κ']; rw [compAffineAuto_apply, compAffineAuto_apply, compAffineAuto_apply, h1,
        hL_mom, complementAuto_starCol (by omega), hLinv_col]; congr 1; exact Fin.ext (by dsimp [dM, d0]; omega)
    have hνM_pt : ν.apply (p dM) = p dM := by
      have h1 : κ.1.apply (Lauto.apply (p dM)) = Lauto.apply (p d0) := by
        have := congrArg Lauto.apply hM0; dsimp only [μ] at this
        rwa [compAffineAuto_apply, compAffineAuto_apply, Lauto.apply_symm] at this
      dsimp only [ν, κ']; rw [compAffineAuto_apply, compAffineAuto_apply, compAffineAuto_apply, h1,
        hL_mom, complementAuto_starCol (by omega), hLinv_col]; congr 1; exact Fin.ext (by dsimp [dM, d0]; omega)
    have hν_id := hfix_id ν hνM hν0 hνM_pt
    refine affineAuto_eq_of_eq_on_affIndep (starCol_affineIndependent (k := 2) (N := N) (by omega) (by omega)
      (fun i : Fin 3 => ⟨i.val, by omega⟩) (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))) fun i => ?_
    have h1 := congrArg (fun τ : AffineAuto 2 =>
      (complementAuto 2).apply (Lauto.apply (τ.apply (Lauto.symm.apply (starCol 2 N ⟨i.val, by omega⟩))))) hν_id
    dsimp only [ν, κ'] at h1
    simpa [compAffineAuto_apply, Lauto.apply_symm, complementAuto_involution, idAffineAuto_apply] using h1
/-- **Purely order-theoretic maximal proper exposed face (facet) predicate on a polytope `P`.** -/
def IsFacetSet {k : ℕ} (P F : Set (Fin k → ℚ)) : Prop :=
  IsExposedFace P F ∧ F.Nonempty ∧ F ≠ P ∧ ∀ G, IsExposedFace P G → G ≠ P → F ⊆ G → G = F
private lemma exposedFace_relax_subset_galeFacet {k N : ℕ} (hN : 2 ≤ N) (_hk1 : 1 ≤ k) (hkN : k < N)
    {F : Set (Fin k → ℚ)} (hF : IsExposedFace (kStarRelaxPolytope k N) F)
    (hne : F.Nonempty) (hprop : F ≠ kStarRelaxPolytope k N) :
    ∃ S : Finset ℤ, IsGaleEven 0 (N - 1 : ℕ) k S ∧ F ⊆ {x ∈ kStarRelaxPolytope k N |
      polyStarNormal k N (galePoly 0 (N - 1 : ℕ) S) ⬝ᵥ x = (galePoly 0 (N - 1 : ℕ) S).coeff 0} := by
  obtain ⟨c, γ, hc_valid, rfl⟩ := hF
  have hc0 : c ≠ 0 := fun h0 => by
    subst h0; obtain ⟨x₀, _, hx₀⟩ := hne; simp only [zero_dotProduct] at hx₀; exact hprop (by ext x; simp [hx₀.symm])
  let T : Finset (Fin N) := Finset.univ.filter fun d : Fin N => c ⬝ᵥ starCol k N d = γ
  have hT_ne : T.Nonempty := by
    obtain ⟨x₀, hx₀P, hx₀eq⟩ := hne
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hset_emp : {v ∈ Set.range (starCol k N) | c ⬝ᵥ v = γ} = ∅ := Set.ext fun v => by
      simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨d, rfl⟩ hce
      exact absurd (show d ∈ T from Finset.mem_filter.mpr ⟨Finset.mem_univ d, hce⟩) (by simp [hemp])
    have hx_in : x₀ ∈ convexHull ℚ (∅ : Set (Fin k → ℚ)) := hset_emp ▸
      (exposedFace_convexHull_eq fun v hv => hc_valid v (subset_convexHull ℚ _ hv)) ▸ ⟨hx₀P, hx₀eq⟩; simp at hx_in
  let L := stirlingLinearEquiv k N hkN
  let y_bar : Fin k → ℚ := T.centerMass (fun _ => (1 : ℚ) / (T.card : ℚ)) (fun d => momentPt k (d.val : ℚ))
  have hw_sum : ∑ _d ∈ T, ((1 : ℚ) / (T.card : ℚ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hT_ne.card_pos))]
  have hLy_eq : L y_bar = T.centerMass (fun _ => (1 : ℚ) / (T.card : ℚ)) (starCol k N) := by
    dsimp only [y_bar, Finset.centerMass]; rw [hw_sum, inv_one, one_smul, one_smul, map_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [map_smul, stirlingLinearEquiv_momentPt hkN d]
  have hcy : c ⬝ᵥ L y_bar = γ := by
    rw [hLy_eq]; simp only [Finset.centerMass, hw_sum, inv_one, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, one_mul]
    rw [show ∑ i : Fin k, c i * ∑ d ∈ T, (1 / (T.card : ℚ)) * starCol k N d i =
        ∑ d ∈ T, (1 / (T.card : ℚ)) * (c ⬝ᵥ starCol k N d) by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2], ← Finset.sum_mul, hw_sum, one_mul]
  have hy_mem : y_bar ∈ cyclicPolyIcc 0 (N - 1 : ℕ) k :=
    Finset.centerMass_mem_convexHull T (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) (by linarith)
      fun d _ => by
        simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc]
        exact ⟨(d.val : ℤ), ⟨Int.natCast_nonneg _, by omega⟩, by norm_cast⟩
  have hpoly_eq := cyclicPolyIcc_eq_galePolyhedron (a := 0) (b := ((N - 1 : ℕ) : ℤ)) (d := k) (by omega) (by omega)
  have hy_gale : ∀ S ∈ galeSets 0 (N - 1 : ℕ) k, 0 ≤ polyEvalVec (galePoly 0 (N - 1 : ℕ) S) y_bar := by
    rwa [hpoly_eq] at hy_mem
  have hex_zero : ∃ S ∈ galeSets 0 (N - 1 : ℕ) k, polyEvalVec (galePoly 0 (N - 1 : ℕ) S) y_bar = 0 := by
    by_contra hall; push Not at hall; let v : Fin k → ℚ := L.symm c
    let Mval : ℚ := 1 + ∑ S ∈ galeSets 0 (N - 1 : ℕ) k, |polyCoeffsVec k (galePoly 0 (N - 1 : ℕ) S) ⬝ᵥ v|
    have hMpos : 0 < Mval := by
      dsimp only [Mval]; linarith [Finset.sum_nonneg fun S (_ : S ∈ galeSets 0 (N - 1 : ℕ) k) =>
        abs_nonneg (polyCoeffsVec k (galePoly 0 (N - 1 : ℕ) S) ⬝ᵥ v)]
    have hε_ex : ∃ ε : ℚ, 0 < ε ∧ ∀ S ∈ galeSets 0 (N - 1 : ℕ) k,
        0 ≤ polyEvalVec (galePoly 0 (N - 1 : ℕ) S) (y_bar + ε • v) := by
      by_cases hGne : (galeSets 0 (N - 1 : ℕ) k).Nonempty
      · obtain ⟨S₀, hS₀, hS₀min⟩ := (galeSets 0 (N - 1 : ℕ) k).exists_min_image
          (fun S => polyEvalVec (galePoly 0 (N - 1 : ℕ) S) y_bar) hGne
        let ε := polyEvalVec (galePoly 0 (N - 1 : ℕ) S₀) y_bar / Mval
        have hεpos : 0 < ε := div_pos (lt_of_le_of_ne (hy_gale S₀ hS₀) (Ne.symm (hall S₀ hS₀))) hMpos
        refine ⟨ε, hεpos, fun S hS => ?_⟩
        have hpe : polyEvalVec (galePoly 0 (N - 1 : ℕ) S) (y_bar + ε • v) =
            polyEvalVec (galePoly 0 (N - 1 : ℕ) S) y_bar - ε * (polyCoeffsVec k (galePoly 0 (N - 1 : ℕ) S) ⬝ᵥ v) := by
          simp only [polyEvalVec, polyCoeffsVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            mul_add, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
          have : ∑ i : Fin k, (galePoly 0 (N - 1 : ℕ) S).coeff (i.val + 1) * (ε * v i) =
              ε * ∑ i : Fin k, (galePoly 0 (N - 1 : ℕ) S).coeff (i.val + 1) * v i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          linarith
        have hleM : polyCoeffsVec k (galePoly 0 (N - 1 : ℕ) S) ⬝ᵥ v ≤ Mval := le_trans (le_abs_self _) (by
          have := Finset.single_le_sum (fun S' (_ : S' ∈ galeSets 0 (N - 1 : ℕ) k) =>
            abs_nonneg (polyCoeffsVec k (galePoly 0 (N - 1 : ℕ) S') ⬝ᵥ v)) hS; dsimp only [Mval]; linarith)
        have h1 := (mul_le_mul_of_nonneg_left hleM (le_of_lt hεpos)).trans
          (le_of_eq (div_mul_cancel₀ _ (ne_of_gt hMpos)))
        rw [hpe]; linarith [hS₀min S hS]
      · exact ⟨1, one_pos, fun S hS => absurd ⟨S, hS⟩ hGne⟩
    obtain ⟨ε, hεpos, hεmem⟩ := hε_ex
    have hstep_rel : L (y_bar + ε • v) ∈ kStarRelaxPolytope k N :=
      stirlingLinearEquiv_image_cyclicPolyIcc (by omega) hkN ▸ ⟨y_bar + ε • v, hpoly_eq.symm ▸ hεmem, rfl⟩
    have hcc : 0 < c ⬝ᵥ c := by
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by by_contra h; push Not at h; exact hc0 (funext h)
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg (c j)) (Finset.mem_univ i))
    have hval := hc_valid _ hstep_rel
    rw [map_add, map_smul, show L v = c from L.apply_symm_apply c, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hcy] at hval; nlinarith
  obtain ⟨S, hS_mem, hS_zero⟩ := hex_zero; have hS : IsGaleEven 0 (N - 1 : ℕ) k S := mem_galeSets_iff.mp hS_mem
  let pS := galePoly 0 (N - 1 : ℕ) S; have hdegS : pS.natDegree ≤ k := by rw [galePoly_natDegree, hS.2.1]
  have hT_sub : ∀ d ∈ T, polyStarNormal k N pS ⬝ᵥ starCol k N d = pS.coeff 0 := by
    have hsum0 : ∑ d ∈ T, ((1 : ℚ) / (T.card : ℚ)) * pS.eval (d.val : ℚ) = 0 := by
      rw [← hS_zero]; symm
      simp only [polyEvalVec, y_bar, Finset.centerMass, hw_sum, inv_one, one_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [show pS.coeff 0 = ∑ d ∈ T, (1 / (T.card : ℚ)) * pS.coeff 0 by rw [← Finset.sum_mul, hw_sum, one_mul],
        show ∑ i : Fin k, pS.coeff (i.val + 1) * ∑ d ∈ T, (1 / (T.card : ℚ)) * momentPt k (d.val : ℚ) i =
          ∑ d ∈ T, (1 / (T.card : ℚ)) * ∑ i : Fin k, pS.coeff (i.val + 1) * momentPt k (d.val : ℚ) i by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by rw [← polyEvalVec_momentPt hdegS]; unfold polyEvalVec; ring
    intro d hdT
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (by
      have hcast : ((e.val : ℤ) : ℚ) = (e.val : ℚ) := by norm_cast
      rw [← hcast]; exact galePoly_eval_nonneg hS (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by omega⟩))).mp hsum0 d hdT
    have hp0 := (mul_eq_zero.mp h0).resolve_left
      (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hT_ne.card_pos)))
    linarith [polyStarNormal_eval_starCol hkN hdegS d]
  refine ⟨S, hS, fun x hx => ⟨hx.1, ?_⟩⟩
  have hx_hull : x ∈ convexHull ℚ {v ∈ Set.range (starCol k N) | c ⬝ᵥ v = γ} :=
    (exposedFace_convexHull_eq fun v hv => hc_valid v (subset_convexHull ℚ _ hv)) ▸ hx
  have h1 : polyStarNormal k N pS ⬝ᵥ x ≤ pS.coeff 0 := convexHull_min (by
    rintro _ ⟨⟨d, rfl⟩, hcd⟩; exact le_of_eq (hT_sub d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hcd⟩)))
    (convex_le_dot _ _) hx_hull
  have h2 : (-polyStarNormal k N pS) ⬝ᵥ x ≤ -pS.coeff 0 := convexHull_min (by
    rintro _ ⟨⟨d, rfl⟩, hcd⟩; change (-polyStarNormal k N pS) ⬝ᵥ starCol k N d ≤ -pS.coeff 0
    rw [neg_dotProduct, hT_sub d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hcd⟩)]) (convex_le_dot _ _) hx_hull
  rw [neg_dotProduct] at h2; linarith
private lemma pair_vertex_in_special_facet {k N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N)
    (hk3 : 3 ≤ k) (hkN : k < N) {d d' : Fin N} (hv : IsThm6VertexPair k N d d') :
    ∃ F : Set (Fin k → ℚ), IsFacetSet (kStarPolytope k N) F ∧ starPairPt k N d d' ∈ F ∧
      ∀ e : Fin N, Even e.val → starCol k N e ∉ F := by
  classical
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) := div_pos (Nat.cast_pos.mpr (by omega)) hNpos
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hNpos
  have hsumN := pred_div_add_inv_eq_one (by omega : 1 ≤ N)
  have hd_odd : Odd d.val := hv.1; have hd'_ev : Even d'.val := hv.2.1
  have hdd' : d ≠ d' := fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd_odd)) hd'_ev
  have hex_poly : ∃ p : ℚ[X], p.natDegree ≤ k ∧ (∀ e : Fin N, 0 ≤ p.eval (e.val : ℚ)) ∧
      (∀ e : Fin N, p.eval (e.val : ℚ) = 0 ↔ e = d ∨ e = d') := by
    have hdeg_lin : ∀ a : ℚ, (X - C a).natDegree = 1 := natDegree_X_sub_C
    have hdeg_sq : ∀ a : ℚ, ((X - C a) ^ 2).natDegree ≤ 2 := fun a =>
      le_trans (natDegree_pow_le) (by rw [hdeg_lin])
    have hadj : ∀ (a b : Fin N), a.val + 1 = b.val →
        ∀ e : Fin N, 0 ≤ ((e.val : ℚ) - (a.val : ℚ)) * ((e.val : ℚ) - (b.val : ℚ)) := fun a b hab e => by
      by_cases hle : e.val ≤ a.val
      · have : (e.val : ℚ) ≤ (a.val : ℚ) := Nat.cast_le.mpr hle
        have : (e.val : ℚ) ≤ (b.val : ℚ) := Nat.cast_le.mpr (by omega); nlinarith
      · have : (a.val : ℚ) ≤ (e.val : ℚ) := Nat.cast_le.mpr (by omega)
        have : (b.val : ℚ) ≤ (e.val : ℚ) := Nat.cast_le.mpr (by omega); nlinarith
    rcases hv.2.2 with ⟨hk2, _⟩ | ⟨hk3', hcond⟩ | hk4; · omega
    · rcases hcond with h0 | hN1 | hprev | hnext
      · refine ⟨X * (X - C (d.val : ℚ)) ^ 2,
          le_trans natDegree_mul_le (by have := hdeg_sq (d.val : ℚ); rw [natDegree_X]; omega),
          fun e => by simp; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), fun e => by
            simp only [eval_mul, eval_X, eval_pow, eval_sub, eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
            exact ⟨fun h => h.elim (fun h => Or.inr (Fin.ext (by rw [h0]; exact_mod_cast h)))
              (fun h => Or.inl (Fin.ext (by exact_mod_cast h))),
              fun h => h.elim (fun h => Or.inr (by rw [h])) (fun h => Or.inl (by simp [h, h0]))⟩⟩
      · refine ⟨(C ((N - 1 : ℕ) : ℚ) - X) * (X - C (d.val : ℚ)) ^ 2,
          le_trans natDegree_mul_le (by have := hdeg_sq (d.val : ℚ)
                                        have : (C ((N - 1 : ℕ) : ℚ) - X).natDegree ≤ 1 :=
                                          le_trans (natDegree_sub_le _ _) (max_le (by simp) (by simp)); omega),
          fun e => by simp; exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (sq_nonneg _), fun e => by
            simp only [eval_mul, eval_sub, eval_C, eval_X, eval_pow, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
            exact ⟨fun h => h.elim (fun h => Or.inr (Fin.ext (by rw [hN1]; exact_mod_cast h.symm)))
              (fun h => Or.inl (Fin.ext (by exact_mod_cast h))),
              fun h => h.elim (fun h => Or.inr (by rw [h])) (fun h => Or.inl (by simp [h, hN1]))⟩⟩
      · refine ⟨(X - C (d'.val : ℚ)) * (X - C (d.val : ℚ)),
          le_trans natDegree_mul_le (by rw [hdeg_lin, hdeg_lin]; omega), fun e => by simpa using hadj d' d hprev e,
          fun e => by simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
                      exact ⟨fun h => h.elim (fun h => Or.inr (Fin.ext (by exact_mod_cast h)))
                        (fun h => Or.inl (Fin.ext (by exact_mod_cast h))),
                        fun h => h.elim (fun h => Or.inr (by rw [h])) (fun h => Or.inl (by rw [h]))⟩⟩
      · refine ⟨(X - C (d.val : ℚ)) * (X - C (d'.val : ℚ)),
          le_trans natDegree_mul_le (by rw [hdeg_lin, hdeg_lin]; omega), fun e => by simpa using hadj d d' hnext e,
          fun e => by simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
                      exact ⟨fun h => h.elim (fun h => Or.inl (Fin.ext (by exact_mod_cast h)))
                        (fun h => Or.inr (Fin.ext (by exact_mod_cast h))),
                        fun h => h.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h]))⟩⟩
    · refine ⟨(X - C (d.val : ℚ)) ^ 2 * (X - C (d'.val : ℚ)) ^ 2,
        le_trans natDegree_mul_le (by have := hdeg_sq (d.val : ℚ); have := hdeg_sq (d'.val : ℚ); omega),
        fun e => by simp; positivity, fun e => by
          simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
          exact ⟨fun h => h.elim (fun h => Or.inl (Fin.ext (by exact_mod_cast h)))
            (fun h => Or.inr (Fin.ext (by exact_mod_cast h))),
            fun h => h.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h]))⟩⟩
  obtain ⟨p, hpdeg, hpnn, hp0⟩ := hex_poly
  let cp := polyStarNormal k N p; let γp := p.coeff 0; let v := starPairPt k N d d'
  have hcp_col : ∀ e : Fin N, cp ⬝ᵥ starCol k N e ≤ γp := fun e => by
    linarith [polyStarNormal_eval_starCol hkN hpdeg e, hpnn e]
  have hcp_eq : ∀ e : Fin N, cp ⬝ᵥ starCol k N e = γp ↔ e = d ∨ e = d' := fun e => by
    have := polyStarNormal_eval_starCol hkN hpdeg e
    exact ⟨fun h => (hp0 e).mp (by linarith), fun h => by linarith [(hp0 e).mpr h]⟩
  have hcp_v : cp ⬝ᵥ v = γp := by
    simp only [v, starPairPt, dotProduct_add, dotProduct_smul, smul_eq_mul,
      (hcp_eq d).mpr (Or.inl rfl), (hcp_eq d').mpr (Or.inr rfl)]; linear_combination γp * hsumN
  let V : Finset (Fin k → ℚ) := ((Finset.univ.filter fun e : Fin N => Even e.val).image (starCol k N)) ∪
    (((Finset.univ.filter fun o : Fin N => Odd o.val) ×ˢ
      (Finset.univ.filter fun e : Fin N => Even e.val)).image fun q => starPairPt k N q.1 q.2)
  have hV_eq : (V : Set (Fin k → ℚ)) = kStarGenSet k N := Set.ext fun w => by
    simp only [V, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_product, Prod.exists, kStarGenSet]
    exact ⟨fun h => h.elim (fun ⟨e, he, hw⟩ => Or.inl ⟨e, he, hw.symm⟩)
        (fun ⟨o, e, ⟨ho, he⟩, hw⟩ => Or.inr ⟨o, e, ho, he, hw.symm⟩),
      fun h => h.elim (fun ⟨e, he, hw⟩ => Or.inl ⟨e, he, hw.symm⟩)
        (fun ⟨o, e, ho, he, hw⟩ => Or.inr ⟨o, e, ⟨ho, he⟩, hw.symm⟩)⟩
  have hP_hullV : kStarPolytope k N = convexHull ℚ (V : Set (Fin k → ℚ)) := by
    rw [hV_eq, kStarPolytope_eq_convexHull_gen (by omega) hNodd]
  have hv_in_V : v ∈ V := by rw [← Finset.mem_coe, hV_eq]; exact Or.inr ⟨d, d', hd_odd, hd'_ev, rfl⟩
  let u := starCol k N d - starCol k N d'
  have hu_pos : 0 < u ⬝ᵥ u := by
    have hu0 : u ≠ 0 := fun h => hdd' (starCol_injective (by omega) hkN (sub_eq_zero.mp h))
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu0 (funext h)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i))
  let W := V.filter fun w => w ≠ v ∧ w ≠ starCol k N d'
  have hW_lt : ∀ w ∈ W, cp ⬝ᵥ w < γp := fun w hw => by
    obtain ⟨hwV, hwv, hwd'⟩ := Finset.mem_filter.mp hw
    rcases (hV_eq ▸ Finset.mem_coe.mpr hwV) with ⟨e, he, rfl⟩ | ⟨o, e, ho, he, rfl⟩
    · exact lt_of_le_of_ne (hcp_col e) fun heq => ((hcp_eq e).mp heq).elim
        (fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd_odd)) he) (fun h => hwd' (by rw [h]))
    · refine lt_of_le_of_ne (dot_starPairPt_le (by omega) (hcp_col o) (hcp_col e)) fun heq => hwv ?_
      obtain ⟨h1, h2⟩ := dot_starPairPt_eq_iff (by omega) (hcp_col o) (hcp_col e) heq
      have ho_eq : o = d := ((hcp_eq o).mp h1).resolve_right fun h => (Nat.not_even_iff_odd.mpr (h ▸ ho)) hd'_ev
      have he_eq : e = d' := ((hcp_eq e).mp h2).resolve_left fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd_odd)) he
      rw [ho_eq, he_eq]
  have hε0_ex : ∃ ε : ℚ, 0 < ε ∧ ∀ w ∈ W, (cp + ε • u) ⬝ᵥ w ≤ (cp + ε • u) ⬝ᵥ v := by
    by_cases hWne : W.Nonempty
    · obtain ⟨w₀, hw₀, hw₀min⟩ := W.exists_min_image (fun w => γp - cp ⬝ᵥ w) hWne
      let Mval : ℚ := 1 + ∑ w ∈ W, |u ⬝ᵥ (w - v)|
      have hMpos : 0 < Mval := by
        dsimp only [Mval]; linarith [Finset.sum_nonneg fun w (_ : w ∈ W) => abs_nonneg (u ⬝ᵥ (w - v))]
      let ε := (γp - cp ⬝ᵥ w₀) / Mval; have hεpos : 0 < ε := div_pos (sub_pos.mpr (hW_lt w₀ hw₀)) hMpos
      refine ⟨ε, hεpos, fun w hw => ?_⟩
      have hleM : u ⬝ᵥ (w - v) ≤ Mval := le_trans (le_abs_self _) (by
        have := Finset.single_le_sum (fun w' (_ : w' ∈ W) => abs_nonneg (u ⬝ᵥ (w' - v))) hw; dsimp only [Mval]
        linarith)
      have h1 : ε * (u ⬝ᵥ (w - v)) ≤ γp - cp ⬝ᵥ w₀ :=
        (mul_le_mul_of_nonneg_left hleM (le_of_lt hεpos)).trans (le_of_eq (div_mul_cancel₀ _ (ne_of_gt hMpos)))
      rw [dotProduct_sub] at h1
      rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hcp_v]
      linarith [hw₀min w hw]
    · exact ⟨1, one_pos, fun w hw => absurd ⟨w, hw⟩ hWne⟩
  obtain ⟨ε₀, hε₀pos, hε₀W⟩ := hε0_ex; let c₀ := cp + ε₀ • u; let γ₀ := c₀ ⬝ᵥ v
  have hc0_valid : ∀ w ∈ V, c₀ ⬝ᵥ w ≤ γ₀ := fun w hw => by
    by_cases hwv : w = v; · rw [hwv]
    by_cases hwd' : w = starCol k N d'
    · rw [hwd']; dsimp only [c₀, γ₀]
      have hdot : u ⬝ᵥ starCol k N d' - u ⬝ᵥ v = -(((N - 1 : ℕ) : ℚ) / (N : ℚ)) * (u ⬝ᵥ u) := by
        rw [← dotProduct_sub, show starCol k N d' - v = -(((N - 1 : ℕ) : ℚ) / (N : ℚ)) • u from funext fun i => by
          simp only [v, starPairPt, u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
          linear_combination -starCol k N d' i * hsumN, dotProduct_smul, smul_eq_mul]
      have hneg : ε₀ * (u ⬝ᵥ starCol k N d' - u ⬝ᵥ v) ≤ 0 := by rw [hdot]; nlinarith [mul_pos hN1pos hu_pos]
      rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        hcp_v, (hcp_eq d').mpr (Or.inr rfl)]; linarith
    · exact hε₀W w (Finset.mem_filter.mpr ⟨hw, hwv, hwd'⟩)
  have hc0_d_gt : c₀ ⬝ᵥ starCol k N d > γ₀ := by
    dsimp only [c₀, γ₀]
    have hdot : u ⬝ᵥ starCol k N d - u ⬝ᵥ v = (1 / (N : ℚ)) * (u ⬝ᵥ u) := by
      rw [← dotProduct_sub, show starCol k N d - v = (1 / (N : ℚ)) • u from funext fun i => by
        simp only [v, starPairPt, u, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -starCol k N d i * hsumN, dotProduct_smul, smul_eq_mul]
    have hpos : 0 < ε₀ * (u ⬝ᵥ starCol k N d - u ⬝ᵥ v) := by rw [hdot]; positivity
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      hcp_v, (hcp_eq d).mpr (Or.inl rfl)]; linarith
  let A : Finset (Finset (Fin k → ℚ)) := V.powerset.filter fun S =>
    ∃ c γ, (∀ w ∈ V, c ⬝ᵥ w ≤ γ) ∧ v ∈ S ∧ (∀ w ∈ V, w ∈ S ↔ c ⬝ᵥ w = γ) ∧ c ⬝ᵥ starCol k N d > γ
  have hA_ne : A.Nonempty := ⟨V.filter fun w => c₀ ⬝ᵥ w = γ₀, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ V), c₀, γ₀, hc0_valid,
     Finset.mem_filter.mpr ⟨hv_in_V, rfl⟩, fun w hw => by simp [hw], hc0_d_gt⟩⟩
  obtain ⟨Smax, hSmax_mem, hSmax_max⟩ := A.exists_max_image Finset.card hA_ne
  obtain ⟨hSmax_sub, c, γ, hc_V, hvS, hS_iff, hc_d_gt⟩ := Finset.mem_filter.mp hSmax_mem
  have hSmax_sub' : Smax ⊆ V := Finset.mem_powerset.mp hSmax_sub
  have hc_P : ∀ x ∈ kStarPolytope k N, c ⬝ᵥ x ≤ γ :=
    hP_hullV ▸ convexHull_min (fun w hw => hc_V w (Finset.mem_coe.mp hw)) (convex_le_dot c γ)
  let F : Set (Fin k → ℚ) := {x ∈ kStarPolytope k N | c ⬝ᵥ x = γ}
  have hF_hull : F = convexHull ℚ (Smax : Set (Fin k → ℚ)) := by
    dsimp only [F]; rw [hP_hullV, exposedFace_convexHull_eq fun w hw => hc_V w (Finset.mem_coe.mp hw)]
    congr 1; ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun ⟨hwV, hweq⟩ => (hS_iff w hwV).mpr hweq, fun hwS => ⟨hSmax_sub' hwS, (hS_iff w (hSmax_sub' hwS)).mp hwS⟩⟩
  have hspec : ∀ e : Fin N, Even e.val → starCol k N e ∉ F := fun e he ⟨_, hce⟩ => by
    have hpair_le : c ⬝ᵥ starPairPt k N d e ≤ γ := hc_P _ (hP_hullV ▸ subset_convexHull ℚ _
      (by rw [hV_eq]; exact Or.inr ⟨d, e, hd_odd, he, rfl⟩))
    simp only [starPairPt, dotProduct_add, dotProduct_smul, smul_eq_mul, hce] at hpair_le
    have hγ : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * γ + (1 / (N : ℚ)) * γ = γ := by rw [← add_mul, hsumN, one_mul]
    nlinarith
  have hvF : v ∈ F := ⟨hP_hullV ▸ subset_convexHull ℚ _ (Finset.mem_coe.mpr hv_in_V), (hS_iff v hv_in_V).mp hvS⟩
  have hF_prop : F ≠ kStarPolytope k N := fun h => hspec ⟨0, by omega⟩ ⟨0, rfl⟩
    (h.symm ▸ hP_hullV ▸ subset_convexHull ℚ _ (by rw [hV_eq]; exact Or.inl ⟨⟨0, by omega⟩, ⟨0, rfl⟩, rfl⟩))
  refine ⟨F, ⟨⟨c, γ, hc_P, rfl⟩, ⟨v, hvF⟩, hF_prop, ?_⟩, hvF, hspec⟩; intro G ⟨c', γ', hc'_P, hGdef⟩ hGprop hFG
  let T : Finset (Fin k → ℚ) := V.filter fun w => c' ⬝ᵥ w = γ'
  have hc'_V : ∀ w ∈ V, c' ⬝ᵥ w ≤ γ' := fun w hw => hc'_P w (hP_hullV ▸ subset_convexHull ℚ _ hw)
  have hS_sub_T : Smax ⊆ T := fun w hw => Finset.mem_filter.mpr ⟨hSmax_sub' hw,
    (hGdef ▸ hFG ⟨hP_hullV ▸ subset_convexHull ℚ _ (hSmax_sub' hw), (hS_iff w (hSmax_sub' hw)).mp hw⟩).2⟩
  have hG_hull : G = convexHull ℚ (T : Set (Fin k → ℚ)) := by
    rw [hGdef, hP_hullV, exposedFace_convexHull_eq fun w hw => hc'_V w (Finset.mem_coe.mp hw)]
    congr 1; ext w; simp [T]
  by_cases hcd' : c' ⬝ᵥ starCol k N d > γ'
  · rw [hG_hull, hF_hull, (Finset.eq_of_subset_of_card_le hS_sub_T (hSmax_max T (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ V), c', γ', hc'_V, hS_sub_T hvS,
        fun w hw => by simp [T, hw], hcd'⟩))).symm]
  · exfalso
    have hVT_ne : (V \ T).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hGprop (by rw [hG_hull, show T = V from Finset.Subset.antisymm (Finset.filter_subset _ V) hemp, hP_hullV])
    have hden_pos : ∀ w ∈ V \ T, 0 < γ' - c' ⬝ᵥ w := fun w hw => by
      have ⟨hwV, hwT⟩ := Finset.mem_sdiff.mp hw
      exact sub_pos.mpr (lt_of_le_of_ne (hc'_V w hwV) fun heq => hwT (Finset.mem_filter.mpr ⟨hwV, heq⟩))
    have hnum_pos : ∀ w ∈ V \ T, 0 < γ - c ⬝ᵥ w := fun w hw => by
      have ⟨hwV, hwT⟩ := Finset.mem_sdiff.mp hw
      exact sub_pos.mpr (lt_of_le_of_ne (hc_V w hwV) fun heq => hwT (hS_sub_T ((hS_iff w hwV).mpr heq)))
    obtain ⟨w_star, hw_star, hmin⟩ := (V \ T).exists_min_image (fun w => (γ - c ⬝ᵥ w) / (γ' - c' ⬝ᵥ w)) hVT_ne
    let tmin := (γ - c ⬝ᵥ w_star) / (γ' - c' ⬝ᵥ w_star)
    have htmin_pos : 0 < tmin := div_pos (hnum_pos w_star hw_star) (hden_pos w_star hw_star)
    let c₁ := c - tmin • c'; let γ₁ := γ - tmin * γ'
    have hdot1 : ∀ x, γ₁ - c₁ ⬝ᵥ x = (γ - c ⬝ᵥ x) - tmin * (γ' - c' ⬝ᵥ x) := fun x => by
      dsimp only [c₁, γ₁]; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    have hc1_V : ∀ w ∈ V, c₁ ⬝ᵥ w ≤ γ₁ := fun w hw => by
      have hd := hdot1 w; by_cases hwT : w ∈ T
      · rw [(Finset.mem_filter.mp hwT).2, sub_self, mul_zero, sub_zero] at hd; linarith [hc_V w hw]
      · have := (le_div_iff₀ (hden_pos w (Finset.mem_sdiff.mpr ⟨hw, hwT⟩))).mp
          (hmin w (Finset.mem_sdiff.mpr ⟨hw, hwT⟩)); linarith
    let S₁ := V.filter fun w => c₁ ⬝ᵥ w = γ₁
    have hSmax_sub_S1 : Smax ⊆ S₁ := fun w hw => Finset.mem_filter.mpr ⟨hSmax_sub' hw, by
      have hd := hdot1 w
      rw [(hS_iff w (hSmax_sub' hw)).mp hw, (Finset.mem_filter.mp (hS_sub_T hw)).2] at hd; linarith⟩
    have hw_star_S1 : w_star ∈ S₁ := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw_star).1, by
      have h2 := div_mul_cancel₀ (γ - c ⬝ᵥ w_star) (ne_of_gt (hden_pos w_star hw_star)); linarith [hdot1 w_star]⟩
    have hS1_A : S₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ V),
      c₁, γ₁, hc1_V, hSmax_sub_S1 hvS, fun w hw => by simp [S₁, hw], by
        push Not at hcd'; nlinarith [hdot1 (starCol k N d)]⟩
    exact absurd (hSmax_max S₁ hS1_A) (not_le.mpr (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hSmax_sub_S1, fun heq => (Finset.mem_sdiff.mp hw_star).2 (hS_sub_T (heq ▸ hw_star_S1))⟩)))
private lemma affineAuto_preserves_exposedFace {k : ℕ} (μ : AffineAuto k)
    {P F : Set (Fin k → ℚ)} (hP : μ.apply '' P = P) (hF : IsExposedFace P F) :
    IsExposedFace P (μ.apply '' F) := by
  obtain ⟨c, γ, hc_val, rfl⟩ := hF; have hdot := affineAuto_pullback_dot μ.symm c γ
  refine ⟨μ.symm.lin.valᵀ *ᵥ c, γ - c ⬝ᵥ μ.symm.trans, fun y hy => by
    obtain ⟨x, hxP, rfl⟩ := hP.symm.subset hy; have := hdot (μ.apply x); rw [μ.symm_apply] at this
    linarith [hc_val x hxP], Set.ext fun y => by
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, ⟨hxP, hcx⟩, hxy⟩ => hxy ▸ ⟨hP.subset ⟨x, hxP, rfl⟩,
        by have := hdot (μ.apply x); rw [μ.symm_apply] at this; linarith⟩,
      fun ⟨hyP, hcy⟩ => by obtain ⟨x, hxP, rfl⟩ := hP.symm.subset hyP
                           exact ⟨x, ⟨hxP, by have := hdot (μ.apply x); rw [μ.symm_apply] at this; linarith⟩, rfl⟩⟩⟩
private lemma affineAuto_preserves_facet_special {k : ℕ} (μ : AffineAuto k)
    {P F : Set (Fin k → ℚ)} (hP : μ.apply '' P = P) (hF : IsFacetSet P F)
    (hspec : IsSimplexSet F ∨ IsNonTrivialVPMinkowskiSum F) :
    IsFacetSet P (μ.apply '' F) ∧ (IsSimplexSet (μ.apply '' F) ∨ IsNonTrivialVPMinkowskiSum (μ.apply '' F)) := by
  have hP' := affineAuto_symm_image μ hP
  refine ⟨⟨affineAuto_preserves_exposedFace μ hP hF.1, hF.2.1.image _,
    fun hEq => hF.2.2.1 (Set.image_injective.mpr μ.bijective.1 (hEq.trans hP.symm)),
    fun G hG hGprop hFG => by
      have hEq := hF.2.2.2 (μ.symm.apply '' G) (affineAuto_preserves_exposedFace μ.symm hP' hG)
        (fun h => hGprop (Set.image_injective.mpr μ.symm.bijective.1 (h.trans hP'.symm)))
        (fun x hx => ⟨μ.apply x, hFG ⟨x, hx, rfl⟩, μ.symm_apply x⟩)
      ext y; exact ⟨fun hy => ⟨μ.symm.apply y, hEq ▸ ⟨y, hy, rfl⟩, μ.apply_symm y⟩, fun hy => hFG hy⟩⟩, ?_⟩
  rcases hspec with ⟨m, v, hv_indep, hFv⟩ |
    ⟨Q₁, Q₂, ⟨S₁, hQ₁⟩, ⟨S₂, hQ₂⟩, ⟨u₁, u₂, hu12, hu1, hu2⟩, ⟨w₁, w₂, hw12, hw1, hw2⟩, hsum, hvp⟩
  · left
    have hind : AffineIndependent ℚ (fun i => μ.apply (v i)) := by
      convert hv_indep.map' (affineAutoToEquiv μ).toAffineMap (affineAutoToEquiv μ).injective using 1
      funext i; exact (affineAutoToEquiv_apply μ (v i)).symm
    exact ⟨m, fun i => μ.apply (v i), hind, by
      rw [hFv, affineAuto_image_convexHull]; congr 1; ext y; simp [Set.mem_range]⟩
  · right; let Lauto : AffineAuto k := ⟨μ.lin, 0⟩; let Q₁' := μ.apply '' Q₁; let Q₂' := Lauto.apply '' Q₂
    have hadd : ∀ a b, μ.apply a + Lauto.apply b = μ.apply (a + b) := fun a b => funext fun i => by
      simp only [AffineAuto.apply, Lauto, Pi.add_apply, Matrix.mulVec_add, add_zero]; ring
    have hsum' : μ.apply '' F = Q₁' + Q₂' := Set.ext fun y => by
      simp only [Set.mem_image, Set.mem_add, Q₁', Q₂', hsum]
      exact ⟨fun ⟨_, ⟨a, ha, b, hb, hab⟩, h⟩ =>
          h ▸ hab ▸ ⟨μ.apply a, ⟨a, ha, rfl⟩, Lauto.apply b, ⟨b, hb, rfl⟩, hadd a b⟩,
        fun ⟨_, ⟨a, ha, ha'⟩, _, ⟨b, hb, hb'⟩, h⟩ => h ▸ ha' ▸ hb' ▸ ⟨a + b, ⟨a, ha, b, hb, rfl⟩, (hadd a b).symm⟩⟩
    refine ⟨Q₁', Q₂',
      ⟨S₁.image μ.apply, by
        rw [show Q₁' = μ.apply '' Q₁ from rfl, hQ₁, affineAuto_image_convexHull]; congr 1; ext y; simp⟩,
      ⟨S₂.image Lauto.apply, by
        rw [show Q₂' = Lauto.apply '' Q₂ from rfl, hQ₂, affineAuto_image_convexHull]; congr 1; ext y; simp⟩,
      ⟨μ.apply u₁, μ.apply u₂, fun h => hu12 (μ.bijective.1 h),
        (affineAuto_isExtremePoint_image μ Q₁ u₁).mpr hu1, (affineAuto_isExtremePoint_image μ Q₁ u₂).mpr hu2⟩,
      ⟨Lauto.apply w₁, Lauto.apply w₂, fun h => hw12 (Lauto.bijective.1 h),
        (affineAuto_isExtremePoint_image Lauto Q₂ w₁).mpr hw1, (affineAuto_isExtremePoint_image Lauto Q₂ w₂).mpr hw2⟩,
      hsum', fun v' w' hv' hw' => by
        have hvQ := (affineAuto_isExtremePoint_image μ Q₁ _).mp (by rwa [μ.apply_symm])
        have hwQ := (affineAuto_isExtremePoint_image Lauto Q₂ _).mp (by rwa [Lauto.apply_symm])
        rw [← μ.apply_symm v', ← Lauto.apply_symm w', hadd]
        exact (affineAuto_isExtremePoint_image μ F _).mpr (hvp _ _ hvQ hwQ)⟩
/-- **`Lemma 18` (`k ≥ 3`, odd `N ≥ 5`, `k < N`):** Every affine automorphism `κ` of `P_{k;N}`
induces a parity-preserving permutation `σ ∈ S_N` of the degree columns and restricts from an
affine automorphism of the relaxed cyclic polytope `P̃_{k;N}`. -/
theorem lemma18_ge3 {k N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N) (hk3 : 3 ≤ k) (hkN : k < N)
    (κ : PolytopeAffAut (kStarPolytope k N)) :
    ∃ σ : Perm (Fin N), (∀ d : Fin N, κ.1.apply (starCol k N d) = starCol k N (σ d)) ∧
      (∀ d : Fin N, Even d.val ↔ Even (σ d).val) ∧
      κ.1.apply '' kStarRelaxPolytope k N = kStarRelaxPolytope k N := by
  classical
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) := div_pos (Nat.cast_pos.mpr (by omega)) hNpos
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hNpos
  have hsumN := pred_div_add_inv_eq_one (by omega : 1 ≤ N)
  have hfacet_spec_iff : ∀ F, IsFacetSet (kStarPolytope k N) F →
      ((∀ e : Fin N, Even e.val → starCol k N e ∉ F) ↔ (IsSimplexSet F ∨ IsNonTrivialVPMinkowskiSum F)) := fun F hF =>
        by
    constructor
    · intro hno; obtain ⟨_, _, _, _, _, _, _, _, _, _, hsor⟩ := prop7_special_faces hN hNodd hk3 hkN hF.1 hF.2.1 hno
      exact hsor
    · intro hsor
      by_contra hex; push Not at hex; obtain ⟨e₀, he0ev, he0F⟩ := hex
      obtain ⟨F_rel, hFrel_exp, hF_eq⟩ := (prop7_inherited_faces hN hNodd hk3 hkN).2.1 F hF.1 ⟨e₀, he0ev, he0F⟩
      have hFrel_prop : F_rel ≠ kStarRelaxPolytope k N := fun h => hF.2.2.1 (by
        rw [hF_eq, h]; exact Set.inter_eq_right.mpr (kStarPolytope_subset_relax (by omega)))
      obtain ⟨S, hS, hFrel_sub⟩ := exposedFace_relax_subset_galeFacet (by omega) (by omega) hkN
        hFrel_exp ⟨starCol k N e₀, (hF_eq ▸ he0F).1⟩ hFrel_prop
      let pS := galePoly 0 (N - 1 : ℕ) S
      let FS : Set (Fin k → ℚ) := {x ∈ kStarRelaxPolytope k N | polyStarNormal k N pS ⬝ᵥ x = pS.coeff 0}
      obtain ⟨hFShat_exp, _, hFS_ns, hFS_nvp⟩ := (prop7_inherited_faces hN hNodd hk3 hkN).2.2 S hS
      have hFShat_prop : FS ∩ kStarPolytope k N ≠ kStarPolytope k N := by
        obtain ⟨d, hdS⟩ : ∃ d : Fin N, (d.val : ℤ) ∉ S := by
          by_contra hall; push Not at hall
          have hcard : N ≤ S.card := by
            simpa using Fintype.card_le_of_injective (fun d : Fin N => (⟨(d.val : ℤ), hall d⟩ : S))
              (fun _ _ h => Fin.ext (by have := congrArg Subtype.val h; dsimp at this; omega))
          rw [hS.2.1] at hcard; omega
        have hdegS : pS.natDegree ≤ k := by rw [galePoly_natDegree, hS.2.1]
        have hp_pos : 0 < pS.eval (d.val : ℚ) := by
          rw [show (d.val : ℚ) = ((d.val : ℤ) : ℚ) by norm_cast,
            galePoly_eval_eq_prod_abs hS (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by omega⟩)]
          exact Finset.prod_pos fun j hjS => abs_pos.mpr
            (sub_ne_zero.mpr (by exact_mod_cast (show j ≠ (d.val : ℤ) from fun h => hdS (h ▸ hjS))))
        have hcol_lt : polyStarNormal k N pS ⬝ᵥ starCol k N d < pS.coeff 0 := by
          linarith [polyStarNormal_eval_starCol hkN hdegS d]
        intro hEq; rcases Nat.even_or_odd d.val with hdev | hdodd
        · exact absurd (hEq.symm ▸ kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸
            subset_convexHull ℚ _ (Or.inl ⟨d, hdev, rfl⟩) :
              starCol k N d ∈ FS ∩ kStarPolytope k N).1.2 (ne_of_lt hcol_lt)
        · have hmem : starPairPt k N d ⟨0, by omega⟩ ∈ FS ∩ kStarPolytope k N := hEq.symm ▸
            kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸ subset_convexHull ℚ _
              (Or.inr ⟨d, ⟨0, by omega⟩, hdodd, ⟨0, rfl⟩, rfl⟩)
          have h0_le : polyStarNormal k N pS ⬝ᵥ starCol k N ⟨0, by omega⟩ ≤ pS.coeff 0 := by
            have h0nn : 0 ≤ pS.eval ((0 : ℕ) : ℚ) := by
              rw [show ((0 : ℕ) : ℚ) = ((0 : ℤ) : ℚ) by norm_cast]
              exact galePoly_eval_nonneg hS (Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩)
            linarith [polyStarNormal_eval_starCol hkN hdegS ⟨0, by omega⟩]
          exact absurd (dot_starPairPt_eq_iff (by omega) (le_of_lt hcol_lt) h0_le hmem.1.2).1 (ne_of_lt hcol_lt)
      have hEq := hF.2.2.2 (FS ∩ kStarPolytope k N) hFShat_exp hFShat_prop
        (fun x hx => ⟨hFrel_sub (hF_eq ▸ hx).1, (hF_eq ▸ hx).2⟩)
      rw [← hEq] at hsor; exact hsor.elim hFS_ns hFS_nvp
  have hκ_even : ∀ e : Fin N, Even e.val → ∃ e' : Fin N, Even e'.val ∧ κ.1.apply (starCol k N e) = starCol k N e' :=
    fun e he => by
    have hext := (thm6_kStarPolytope_extremePoint_iff (by omega) hNodd (by omega) hkN _).mp
      ((affineAuto_isExtremePoint_iff κ.1 κ.2 _).mpr (starCol_isExtremePoint_of_even (by omega) hNodd (by omega) hkN e
        he))
    rcases hext with ⟨e', he'ev, heq⟩ | ⟨d, d', hpair, heq⟩; · exact ⟨e', he'ev, heq⟩
    · exfalso; obtain ⟨F, hFfac, hpairF, hFno⟩ := pair_vertex_in_special_facet hN hNodd hk3 hkN hpair
      obtain ⟨hF'fac, hF'spec⟩ := affineAuto_preserves_facet_special κ.1.symm (affineAuto_symm_image κ.1 κ.2)
        hFfac ((hfacet_spec_iff F hFfac).mp hFno)
      exact ((hfacet_spec_iff _ hF'fac).mpr hF'spec) e he ⟨_, hpairF, by rw [← heq, κ.1.symm_apply]⟩
  have hκ_pair : ∀ d d' : Fin N, IsThm6VertexPair k N d d' →
      ∃ o e : Fin N, Odd o.val ∧ Even e.val ∧ κ.1.apply (starPairPt k N d d') = starPairPt k N o e := fun d d' hpair =>
        by
    have hext := (thm6_kStarPolytope_extremePoint_iff (by omega) hNodd (by omega) hkN _).mp
      ((affineAuto_isExtremePoint_iff κ.1 κ.2 _).mpr ((thm6_kStarPolytope_extremePoint_iff (by omega) hNodd (by omega)
        hkN _).mpr (Or.inr ⟨d, d', hpair, rfl⟩)))
    rcases hext with ⟨e', he'ev, heq⟩ | ⟨o, e, hpo, heq⟩
    · exfalso; obtain ⟨F, hFfac, hpairF, hFno⟩ := pair_vertex_in_special_facet hN hNodd hk3 hkN hpair
      obtain ⟨hF'fac, hF'spec⟩ := affineAuto_preserves_facet_special κ.1 κ.2 hFfac ((hfacet_spec_iff F hFfac).mp hFno)
      exact ((hfacet_spec_iff _ hF'fac).mpr hF'spec) e' he'ev ⟨_, hpairF, heq⟩
    · exact ⟨o, e, hpo.1, hpo.2.1, heq⟩
  have hκ_odd : ∀ d : Fin N, Odd d.val → ∃ d₁ : Fin N, Odd d₁.val ∧ κ.1.apply (starCol k N d) = starCol k N d₁ := fun d
    ⟨r, hr⟩ => by
    have hd_lt : d.val + 1 < N := by rcases hNodd with ⟨m, hm⟩; omega
    let d0 : Fin N := ⟨0, by omega⟩; let dp : Fin N := ⟨d.val + 1, hd_lt⟩
    let p : ℚ[X] := X * (X - C (d.val : ℚ)) * (X - C (dp.val : ℚ))
    have hpdeg : p.natDegree ≤ k := by
      have h1 := natDegree_mul_le (p := X * (X - C (d.val : ℚ))) (q := X - C (dp.val : ℚ))
      have h2 := natDegree_mul_le (p := X) (q := X - C (d.val : ℚ))
      have h3 := natDegree_X (R := ℚ); have h4 := natDegree_X_sub_C (d.val : ℚ)
      have h5 := natDegree_X_sub_C (dp.val : ℚ); dsimp only [p]; omega
    have hpnn : ∀ e : Fin N, 0 ≤ p.eval (e.val : ℚ) := fun e => by
      simp only [p, eval_mul, eval_X, eval_sub, eval_C, mul_assoc]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      by_cases he : e.val ≤ d.val
      · have h1 : (e.val : ℚ) ≤ (d.val : ℚ) := Nat.cast_le.mpr he
        have h2 : (e.val : ℚ) ≤ (dp.val : ℚ) := Nat.cast_le.mpr (by dsimp [dp]; omega); nlinarith
      · have h1 : (d.val : ℚ) ≤ (e.val : ℚ) := Nat.cast_le.mpr (by omega)
        have h2 : (dp.val : ℚ) ≤ (e.val : ℚ) := Nat.cast_le.mpr (by dsimp [dp]; omega); nlinarith
    have hcp_col : ∀ e : Fin N, polyStarNormal k N p ⬝ᵥ starCol k N e ≤ p.coeff 0 := fun e => by
      linarith [polyStarNormal_eval_starCol hkN hpdeg e, hpnn e]
    have hcp_zero : ∀ e : Fin N, e = d0 ∨ e = d ∨ e = dp → polyStarNormal k N p ⬝ᵥ starCol k N e = p.coeff 0 := fun e
      he => by
      have hp0 : p.eval (e.val : ℚ) = 0 := by rcases he with rfl | rfl | rfl <;> simp [p, d0]
      linarith [polyStarNormal_eval_starCol hkN hpdeg e]
    let Fd : Set (Fin k → ℚ) := {x ∈ kStarPolytope k N | polyStarNormal k N p ⬝ᵥ x = p.coeff 0}
    have hFd_exp : IsExposedFace (kStarPolytope k N) Fd := ⟨polyStarNormal k N p, p.coeff 0, fun x hx =>
      convexHull_min (by rintro _ (⟨e, _, rfl⟩ | ⟨o, e, _, _, rfl⟩)
                         · exact hcp_col e
                         · exact dot_starPairPt_le (by omega) (hcp_col o) (hcp_col e))
        (convex_le_dot _ _) (kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸ hx), rfl⟩
    have hFd_prop : Fd ≠ kStarPolytope k N := by
      have hex_e : ∃ e : Fin N, Even e.val ∧ e ≠ d0 ∧ e ≠ dp := by
        rcases hNodd with ⟨m, hm⟩; by_cases hr0 : r = 0
        · exact ⟨⟨4, by omega⟩, ⟨2, rfl⟩, fun h => by have := congrArg Fin.val h; dsimp [d0] at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp [dp] at this; omega⟩
        · exact ⟨⟨2, by omega⟩, ⟨1, rfl⟩, fun h => by have := congrArg Fin.val h; dsimp [d0] at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp [dp] at this; omega⟩
      obtain ⟨e, heev, hed0, hedp⟩ := hex_e; intro hEq
      have hmem : starCol k N e ∈ Fd := hEq.symm ▸ (kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸
        subset_convexHull ℚ _ (Or.inl ⟨e, heev, rfl⟩))
      have hp0 : p.eval (e.val : ℚ) = 0 := by linarith [polyStarNormal_eval_starCol hkN hpdeg e, hmem.2]
      simp only [p, eval_mul, eval_X, eval_sub, eval_C, mul_eq_zero, sub_eq_zero] at hp0
      rcases hp0 with (h | h) | h
      · exact hed0 (Fin.ext (by exact_mod_cast h))
      · exact (Nat.not_even_iff_odd.mpr (by rw [show e = d from Fin.ext (by exact_mod_cast h)]; exact ⟨r, hr⟩)) heev
      · exact hedp (Fin.ext (by exact_mod_cast h))
    obtain ⟨e₁, he1ev, hκ0⟩ := hκ_even d0 ⟨0, rfl⟩; obtain ⟨e₂, he2ev, hκp⟩ := hκ_even dp ⟨r + 1, by dsimp [dp]; omega⟩
    have he12 : e₁ ≠ e₂ := fun h => by
      have := congrArg Fin.val (starCol_injective (by omega) hkN (κ.1.bijective.1 (hκ0.trans (h ▸ hκp.symm))))
      dsimp [d0, dp] at this; omega
    obtain ⟨d₁, a₁, hd1odd, ha1ev, hκd0⟩ := hκ_pair d d0 ⟨⟨r, hr⟩, ⟨0, rfl⟩,
      if h : k = 3 then Or.inr (Or.inl ⟨h, Or.inl rfl⟩) else Or.inr (Or.inr (by omega))⟩
    obtain ⟨d₂, a₂, hd2odd, ha2ev, hκdp⟩ := hκ_pair d dp ⟨⟨r, hr⟩, ⟨r + 1, by dsimp [dp]; omega⟩,
      if h : k = 3 then Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr rfl))⟩) else Or.inr (Or.inr (by omega))⟩
    have hd0_Fd : starCol k N d0 ∈ Fd := ⟨kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸
      subset_convexHull ℚ _ (Or.inl ⟨d0, ⟨0, rfl⟩, rfl⟩), hcp_zero d0 (Or.inl rfl)⟩
    have hdp_Fd : starCol k N dp ∈ Fd := ⟨kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸
      subset_convexHull ℚ _ (Or.inl ⟨dp, ⟨r + 1, by dsimp [dp]; omega⟩, rfl⟩), hcp_zero dp (Or.inr (Or.inr rfl))⟩
    have hpair_Fd : ∀ e : Fin N, Even e.val → (e = d0 ∨ e = dp) → starPairPt k N d e ∈ Fd := fun e hev he =>
      ⟨kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸ subset_convexHull ℚ _ (Or.inr ⟨d, e, ⟨r, hr⟩, hev, rfl⟩), by
        simp only [starPairPt, dotProduct_add, dotProduct_smul, smul_eq_mul,
          hcp_zero d (Or.inr (Or.inl rfl)), hcp_zero e (he.elim Or.inl (fun h => Or.inr (Or.inr h)))]
        linear_combination p.coeff 0 * hsumN⟩
    have hpair0_Fd := hpair_Fd d0 ⟨0, rfl⟩ (Or.inl rfl)
    have hpairp_Fd := hpair_Fd dp ⟨r + 1, by dsimp [dp]; omega⟩ (Or.inr rfl)
    obtain ⟨F', ⟨c', γ', hc'_rel, hF'def⟩, hG_eq⟩ :=
      (prop7_inherited_faces hN hNodd hk3 hkN).2.1 _ (affineAuto_preserves_exposedFace κ.1 κ.2 hFd_exp)
        ⟨e₁, he1ev, hκ0 ▸ ⟨_, hd0_Fd, rfl⟩⟩
    have hmemF' : ∀ u ∈ Fd, κ.1.apply u ∈ F' := fun u hu => by
      have hm : κ.1.apply u ∈ κ.1.apply '' Fd := ⟨u, hu, rfl⟩; rw [hG_eq] at hm; exact hm.1
    have hc'0 : c' ≠ 0 := fun h0 => by
      subst h0; have hγ0 : γ' = 0 := by have := (hF'def ▸ hmemF' _ hd0_Fd).2; simp at this; exact this.symm
      exact hFd_prop (Set.image_injective.mpr κ.1.bijective.1 (by
        rw [hG_eq, hF'def, κ.2]; ext x
        exact ⟨fun hx => hx.2, fun hx => ⟨⟨kStarPolytope_subset_relax (by omega) hx, by simp [hγ0]⟩, hx⟩⟩))
    let S' : Finset (Fin N) := Finset.univ.filter fun j : Fin N => c' ⬝ᵥ starCol k N j = γ'
    have hS'card : S'.card ≤ k := card_filter_starCol_eq_le hkN c' hc'0 γ'
    have hc'_col : ∀ j : Fin N, c' ⬝ᵥ starCol k N j ≤ γ' := fun j => hc'_rel _
      (subset_convexHull ℚ _ (Set.mem_range_self j))
    have he1S : e₁ ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF'def ▸ (hκ0 ▸ hmemF' _ hd0_Fd)).2⟩
    have he2S : e₂ ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF'def ▸ (hκp ▸ hmemF' _ hdp_Fd)).2⟩
    have hpair_mem_S : ∀ o e : Fin N, starPairPt k N o e ∈ F' → o ∈ S' ∧ e ∈ S' := fun o e hmem => by
      obtain ⟨h1, h2⟩ := dot_starPairPt_eq_iff (by omega) (hc'_col o) (hc'_col e) (hF'def ▸ hmem).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    obtain ⟨hd1S, ha1S⟩ := hpair_mem_S d₁ a₁ (hκd0 ▸ hmemF' _ hpair0_Fd)
    obtain ⟨hd2S, ha2S⟩ := hpair_mem_S d₂ a₂ (hκdp ▸ hmemF' _ hpairp_Fd)
    have haff_rel : starPairPt k N d₂ a₂ - starPairPt k N d₁ a₁ =
        (1 / (N : ℚ)) • (starCol k N e₂ - starCol k N e₁) := by
      rw [← hκdp, ← hκd0, ← hκp, ← hκ0, affineAuto_sub, affineAuto_sub, ← Matrix.mulVec_smul]
      congr 1; ext i; simp only [starPairPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    let L := S'.toList
    have hindep : AffineIndependent ℚ
      (fun i : Fin S'.card => starCol k N (L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩)) :=
      starCol_affineIndependent hkN (by omega) _ fun _ _ h => Fin.ext (by
        have h' := congrArg Fin.val ((List.Nodup.get_inj_iff (Finset.nodup_toList S')).mp h); exact h')
    let idxS : ∀ j : Fin N, j ∈ S' → Fin S'.card := fun j hj =>
      let idx := Classical.choose (List.mem_iff_get.mp (Finset.mem_toList.mpr hj))
      ⟨idx.val, by rw [← Finset.length_toList]; exact idx.isLt⟩
    have hidxS : ∀ j (hj : j ∈ S'), L.get ⟨(idxS j hj).val, by rw [Finset.length_toList]; exact (idxS j hj).isLt⟩ = j :=
      fun j hj => Classical.choose_spec (List.mem_iff_get.mp (Finset.mem_toList.mpr hj))
    let w : Fin S'.card → ℚ := fun i =>
      let j := L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩
      (if j = d₂ then ((N - 1 : ℕ) : ℚ) / (N : ℚ) else 0) + (if j = d₁ then -(((N - 1 : ℕ) : ℚ) / (N : ℚ)) else 0) +
      (if j = a₂ then 1 / (N : ℚ) else 0) + (if j = a₁ then -(1 / (N : ℚ)) else 0) +
      (if j = e₂ then -(1 / (N : ℚ)) else 0) + (if j = e₁ then 1 / (N : ℚ) else 0)
    have hne_idx : ∀ (j₀ : Fin N) (hj₀ : j₀ ∈ S') (i : Fin S'.card), i ≠ idxS j₀ hj₀ →
        L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩ ≠ j₀ := fun j₀ hj₀ i hi heq => hi (Fin.ext (by
      have h' := congrArg Fin.val ((List.Nodup.get_inj_iff (Finset.nodup_toList S')).mp (heq.trans (hidxS j₀ hj₀).symm))
      exact h'))
    have hsum_ite : ∀ (j₀ : Fin N) (hj₀ : j₀ ∈ S') (cval : ℚ),
        ∑ i : Fin S'.card, (if L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩ = j₀ then cval else 0) =
          cval := fun j₀ hj₀ cval => by
      rw [Finset.sum_eq_single (idxS j₀ hj₀)
        (fun i _ hi => by split_ifs with h; exact absurd h (hne_idx j₀ hj₀ i hi); rfl)
        (fun h => absurd (Finset.mem_univ _) h), hidxS j₀ hj₀]; simp
    have hsum_ite_vec : ∀ (j₀ : Fin N) (hj₀ : j₀ ∈ S') (cval : ℚ),
        ∑ i : Fin S'.card, (if L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩ = j₀ then cval else 0) •
          starCol k N (L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩) = cval • starCol k N j₀ :=
      fun j₀ hj₀ cval => by
        rw [Finset.sum_eq_single (idxS j₀ hj₀)
          (fun i _ hi => by split_ifs with h; exact absurd h (hne_idx j₀ hj₀ i hi); exact zero_smul _ _)
          (fun h => absurd (Finset.mem_univ _) h), hidxS j₀ hj₀]; simp
    have hw_sum0 : ∑ i : Fin S'.card, w i = 0 := by
      simp only [w, Finset.sum_add_distrib, hsum_ite d₂ hd2S, hsum_ite d₁ hd1S, hsum_ite a₂ ha2S,
        hsum_ite a₁ ha1S, hsum_ite e₂ he2S, hsum_ite e₁ he1S]; ring
    have hw_vec0 : ∑ i : Fin S'.card, w i • starCol k N (L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩) =
      0 := by
      simp only [w, add_smul, Finset.sum_add_distrib, hsum_ite_vec d₂ hd2S, hsum_ite_vec d₁ hd1S, hsum_ite_vec a₂ ha2S,
        hsum_ite_vec a₁ ha1S, hsum_ite_vec e₂ he2S, hsum_ite_vec e₁ he1S]
      ext idx; have hr := congrFun haff_rel idx
      simp only [starPairPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, neg_mul] at hr ⊢
      linarith
    have hw_all0 : ∀ i : Fin S'.card, w i = 0 := fun i => hindep Finset.univ w hw_sum0
        (by rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum0]; exact hw_vec0) i (Finset.mem_univ i)
    have hd12 : d₁ = d₂ := by
      by_contra hne; have h0 := hw_all0 (idxS d₁ hd1S)
      simp only [w, hidxS d₁ hd1S, hne, ↓reduceIte,
        show d₁ ≠ a₂ from fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd1odd)) ha2ev,
        show d₁ ≠ a₁ from fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd1odd)) ha1ev,
        show d₁ ≠ e₂ from fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd1odd)) he2ev,
        show d₁ ≠ e₁ from fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd1odd)) he1ev] at h0; linarith
    have ha1e1 : a₁ = e₁ := by
      by_contra hne; have h0 := hw_all0 (idxS e₁ he1S)
      simp only [w, hidxS e₁ he1S, he12, show e₁ ≠ d₂ from fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd2odd)) he1ev,
        show e₁ ≠ d₁ from fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd1odd)) he1ev,
        show e₁ ≠ a₁ from fun h => hne h.symm, ↓reduceIte] at h0
      split_ifs at h0 <;> linarith
    refine ⟨d₁, hd1odd, ?_⟩
    have h1sub : 1 - (((N - 1 : ℕ) : ℚ) / (N : ℚ)) = 1 / (N : ℚ) := by linarith [hsumN]
    have hcm := κ.1.apply_affine_comb (((N - 1 : ℕ) : ℚ) / (N : ℚ)) (starCol k N d) (starCol k N d0)
    rw [h1sub] at hcm; change κ.1.apply (starPairPt k N d d0) = _ at hcm; rw [hκd0, hκ0, ha1e1] at hcm
    ext idx; have hr := congrFun hcm idx; simp only [starPairPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
    exact mul_left_cancel₀ (ne_of_gt hN1pos) (by linarith)
  have hκ_all : ∀ d : Fin N, ∃ d' : Fin N, (Even d.val ↔ Even d'.val) ∧ κ.1.apply (starCol k N d) = starCol k N d' :=
    fun d => by
    rcases Nat.even_or_odd d.val with hdev | hdodd
    · obtain ⟨e', he'ev, heq⟩ := hκ_even d hdev; exact ⟨e', ⟨fun _ => he'ev, fun _ => hdev⟩, heq⟩
    · obtain ⟨d₁, hd1odd, heq⟩ := hκ_odd d hdodd
      exact ⟨d₁, ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hdodd), fun h => absurd h (Nat.not_even_iff_odd.mpr
        hd1odd)⟩, heq⟩
  let σFun : Fin N → Fin N := fun d => Classical.choose (hκ_all d)
  have hσ_par : ∀ d, Even d.val ↔ Even (σFun d).val := fun d => (Classical.choose_spec (hκ_all d)).1
  have hσ_eq : ∀ d, κ.1.apply (starCol k N d) = starCol k N (σFun d) := fun d => (Classical.choose_spec (hκ_all d)).2
  let σ : Perm (Fin N) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp fun a b h =>
    starCol_injective (by omega) hkN (κ.1.bijective.1 ((hσ_eq a).trans (h ▸ (hσ_eq b).symm))))
  refine ⟨σ, hσ_eq, hσ_par, ?_⟩; rw [kStarRelaxPolytope, affineAuto_image_convexHull]; congr 1
  ext y; simp only [Set.mem_image, Set.mem_range]; constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨σ d, (hσ_eq d).symm⟩
  · rintro ⟨d, rfl⟩; refine ⟨starCol k N (σ.symm d), ⟨σ.symm d, rfl⟩, ?_⟩
    rw [hσ_eq]; change starCol k N (σ (σ.symm d)) = starCol k N d; simp

end Lemma18AndK2Rigidity

/-! ## Section 2: Repaired `Theorem 17` (`Aut_aff(P_{k;N})` for Odd `N ≥ 3, 2 ≤ k ≤ N - 1`) -/

section RepairedTheorem17
private lemma perm_induces_kStarPolytope_aut {k N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N)
    (μ : AffineAuto k) (σ : Perm (Fin N)) (hσ_par : ∀ d : Fin N, Even d.val ↔ Even (σ d).val)
    (hσ_eq : ∀ d : Fin N, μ.apply (starCol k N d) = starCol k N (σ d)) :
    μ.apply '' kStarPolytope k N = kStarPolytope k N := by
  have h1sub : 1 - (((N - 1 : ℕ) : ℚ) / (N : ℚ)) = 1 / (N : ℚ) := by
    linarith [pred_div_add_inv_eq_one (by omega : 1 ≤ N)]
  have hpair : ∀ o e : Fin N, μ.apply (starPairPt k N o e) = starPairPt k N (σ o) (σ e) := fun o e => by
    have h := μ.apply_affine_comb (((N - 1 : ℕ) : ℚ) / (N : ℚ)) (starCol k N o) (starCol k N e)
    rw [h1sub, hσ_eq o, hσ_eq e] at h; exact h
  have hodd : ∀ d : Fin N, Odd d.val ↔ Odd (σ d).val := fun d => by
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hσ_par d]
  rw [kStarPolytope_eq_convexHull_gen hN hNodd, affineAuto_image_convexHull]; congr 1
  ext y; simp only [Set.mem_image, kStarGenSet]; constructor
  · rintro ⟨_, (⟨e, he, rfl⟩ | ⟨o, e, ho, he, rfl⟩), rfl⟩
    · exact Or.inl ⟨σ e, (hσ_par e).mp he, hσ_eq e⟩
    · exact Or.inr ⟨σ o, σ e, (hodd o).mp ho, (hσ_par e).mp he, hpair o e⟩
  · rintro (⟨e, he, rfl⟩ | ⟨o, e, ho, he, rfl⟩)
    · refine ⟨starCol k N (σ.symm e), Or.inl ⟨σ.symm e, (hσ_par _).mpr (by simpa using he), rfl⟩, ?_⟩
      rw [hσ_eq]; simp
    · refine ⟨starPairPt k N (σ.symm o) (σ.symm e),
        Or.inr ⟨σ.symm o, σ.symm e, (hodd _).mpr (by simpa using ho), (hσ_par _).mpr (by simpa using he), rfl⟩, ?_⟩
      rw [hpair]; simp
/-- **Repaired `Theorem 17` (Case 1 — `N = k + 1`, odd `N ≥ 3`, even `k ≥ 2`):**
`Aut_aff(P_{k; k + 1}) ≃ S_{(k+2)/2} × S_{k/2}`, with order `((N + 1)/2)! · ((N - 1)/2)!`
(recovering `|Aut(P_{2;3})| = 2` and `|Aut(P_{4;5})| = 12`). -/
theorem thm17_repaired_simplex_case {k : ℕ} (hk2 : 2 ≤ k) (hkeven : Even k) :
    Nonempty (PolytopeAffAut (kStarPolytope k (k + 1)) ≃
      Perm {d : Fin (k + 1) // Even d.val} × Perm {d : Fin (k + 1) // Odd d.val}) := by
  classical
  have hNodd : Odd (k + 1) := by rcases hkeven with ⟨r, hr⟩; exact ⟨r, by omega⟩
  let eR := relaxAutEquivMomentPerm hk2 (Nat.lt_succ_self k); have hall := (thm16_simplex_case hk2).2
  have hcol_indep : AffineIndependent ℚ (starCol k (k + 1)) :=
    starCol_affineIndependent (by omega) (le_refl _) id fun _ _ h => h
  have hκ_perm : ∀ κ : PolytopeAffAut (kStarPolytope k (k + 1)),
      ∃ σ : Perm (Fin (k + 1)), (∀ d, κ.1.apply (starCol k (k + 1) d) = starCol k (k + 1) (σ d)) ∧
        (∀ d, Even d.val ↔ Even (σ d).val) := fun κ => by
    by_cases hk2' : k = 2
    · subst hk2'; rcases thm17_k2_N3_trapezoid_aut κ with h | h
      · exact ⟨1, fun d => by rw [h, idAffineAuto_apply]; rfl, fun _ => Iff.rfl⟩
      · let rev3 : Perm (Fin 3) := ⟨fun d => ⟨2 - d.val, by omega⟩, fun d => ⟨2 - d.val, by omega⟩,
          fun d => Fin.ext (by dsimp; omega), fun d => Fin.ext (by dsimp; omega)⟩
        exact ⟨rev3, fun d => by rw [h]; exact complementAuto_starCol (by omega) d,
          fun d => by fin_cases d <;> simp [rev3]⟩
    · have hk4 : 4 ≤ k := by rcases hkeven with ⟨r, hr⟩; omega
      obtain ⟨σ, h1, h2, _⟩ := lemma18_ge3 (by omega) hNodd (by omega) (by omega) κ
      exact ⟨σ, h1, h2⟩
  let toPerm : PolytopeAffAut (kStarPolytope k (k + 1)) → Perm (Fin (k + 1)) := fun κ => Classical.choose (hκ_perm κ)
  have htoPerm_eq : ∀ κ d, κ.1.apply (starCol k (k + 1) d) = starCol k (k + 1) (toPerm κ d) :=
    fun κ => (Classical.choose_spec (hκ_perm κ)).1
  have htoPerm_par : ∀ κ d, Even d.val ↔ Even (toPerm κ d).val := fun κ => (Classical.choose_spec (hκ_perm κ)).2
  let fwd : PolytopeAffAut (kStarPolytope k (k + 1)) →
      Perm {d : Fin (k + 1) // Even d.val} × Perm {d : Fin (k + 1) // Odd d.val} := fun κ =>
    (Equiv.ofBijective (fun x => ⟨toPerm κ x.1, (htoPerm_par κ x.1).mp x.2⟩)
      (Finite.injective_iff_bijective.mp fun a b h => Subtype.ext ((toPerm κ).injective (congrArg Subtype.val h))),
     Equiv.ofBijective (fun x => ⟨toPerm κ x.1,
        Nat.not_even_iff_odd.mp (mt (htoPerm_par κ x.1).mpr (Nat.not_even_iff_odd.mpr x.2))⟩)
      (Finite.injective_iff_bijective.mp fun a b h => Subtype.ext ((toPerm κ).injective (congrArg Subtype.val h))))
  let joinP : Perm {d : Fin (k + 1) // Even d.val} × Perm {d : Fin (k + 1) // Odd d.val} →
      Perm (Fin (k + 1)) := fun ⟨σe, σo⟩ =>
    Equiv.ofBijective (fun d => if hd : Even d.val then (σe ⟨d, hd⟩).1 else (σo ⟨d, Nat.not_even_iff_odd.mp hd⟩).1)
      (Finite.injective_iff_bijective.mp fun a b h => by
        split_ifs at h with ha hb hb
        · exact congrArg Subtype.val (σe.injective (Subtype.ext h))
        · exfalso; exact absurd (σe ⟨a, ha⟩).2 (Nat.not_even_iff_odd.mpr (h ▸ (σo ⟨b, Nat.not_even_iff_odd.mp hb⟩).2))
        · exfalso; exact absurd (σe ⟨b, hb⟩).2
            (Nat.not_even_iff_odd.mpr (h.symm ▸ (σo ⟨a, Nat.not_even_iff_odd.mp ha⟩).2))
        · exact congrArg Subtype.val (σo.injective (Subtype.ext h)))
  have hjoin_par : ∀ p d, Even d.val ↔ Even (joinP p d).val := fun ⟨σe, σo⟩ d => by
    dsimp [joinP]; split_ifs with hd
    · exact ⟨fun _ => (σe ⟨d, hd⟩).2, fun _ => hd⟩
    · exact ⟨fun h => absurd h hd, fun h => absurd h (Nat.not_even_iff_odd.mpr (σo ⟨d, Nat.not_even_iff_odd.mp hd⟩).2)⟩
  let bwd : Perm {d : Fin (k + 1) // Even d.val} × Perm {d : Fin (k + 1) // Odd d.val} →
      PolytopeAffAut (kStarPolytope k (k + 1)) := fun p =>
    let κr := eR.symm ⟨joinP p, hall (joinP p)⟩
    ⟨κr.1, perm_induces_kStarPolytope_aut (by omega) hNodd κr.1 (joinP p) (hjoin_par p) (fun d => by
      have h1 := relaxAutPerm_apply_starCol hk2 (Nat.lt_succ_self k) κr d
      have h2 : relaxAutPerm hk2 (Nat.lt_succ_self k) κr = joinP p :=
        congrArg Subtype.val (eR.apply_symm_apply ⟨joinP p, hall (joinP p)⟩)
      rwa [h2] at h1)⟩
  have htoPerm_bwd : ∀ p d, toPerm (bwd p) d = joinP p d := fun p d =>
    starCol_injective (by omega) (by omega) ((htoPerm_eq (bwd p) d).symm.trans (by
      have h1 := relaxAutPerm_apply_starCol hk2 (Nat.lt_succ_self k) (eR.symm ⟨joinP p, hall (joinP p)⟩) d
      have h2 : relaxAutPerm hk2 (Nat.lt_succ_self k) (eR.symm ⟨joinP p, hall (joinP p)⟩) = joinP p :=
        congrArg Subtype.val (eR.apply_symm_apply _); exact h2 ▸ h1))
  refine ⟨⟨fwd, bwd, fun κ => Subtype.ext (affineAuto_eq_of_eq_on_affIndep hcol_indep fun d => ?_),
      fun ⟨σe, σo⟩ => Prod.ext
        (Equiv.ext fun x => Subtype.ext ((htoPerm_bwd (σe, σo) x.1).trans (by dsimp [joinP]; simp [x.2])))
        (Equiv.ext fun x => Subtype.ext ((htoPerm_bwd (σe, σo) x.1).trans
          (by dsimp [joinP]; simp [Nat.not_even_iff_odd.mpr x.2])))⟩⟩
  have h1 := relaxAutPerm_apply_starCol hk2 (Nat.lt_succ_self k) (eR.symm ⟨joinP (fwd κ), hall (joinP (fwd κ))⟩) d
  have h2 : relaxAutPerm hk2 (Nat.lt_succ_self k) (eR.symm ⟨joinP (fwd κ), hall (joinP (fwd κ))⟩) = joinP (fwd κ) :=
    congrArg Subtype.val (eR.apply_symm_apply _)
  dsimp only [bwd]; rw [h1, h2, htoPerm_eq]; congr 1; by_cases hd : Even d.val <;> simp [joinP, fwd]
/-- **Repaired `Theorem 17` (Case 2 — odd `k ≥ 3`, `N = k + 2`):**
`Aut_aff(P_{k; k + 2}) ≃ Aut_aff(P̃_{k; k + 2}) ≃ (ℤ/2ℤ)^{(k+1)/2}` of order `2^{(k+1)/2}`,
machine-refuting published `Theorem 17` at `(k, N) = (3, 5)` (true order `4`, not `2`). -/
theorem thm17_repaired_odd_k_add_two {k : ℕ} (hk3 : 3 ≤ k) (hkodd : Odd k) :
    Nonempty (PolytopeAffAut (kStarPolytope k (k + 2)) ≃ (Fin ((k + 1) / 2) → Bool)) := by
  have hNodd : Odd (k + 2) := by rcases hkodd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
  obtain ⟨⟨eRel⟩, hchar⟩ := thm16_repaired_odd_k_add_two hk3 hkodd
  have hrel_to_graph : ∀ κ : PolytopeAffAut (kStarRelaxPolytope k (k + 2)),
      κ.1.apply '' kStarPolytope k (k + 2) = kStarPolytope k (k + 2) := fun κ => by
    let σ := relaxAutPerm (by omega) (by omega) κ
    have hσ := (relaxAutEquivMomentPerm (by omega) (by omega) κ).2
    have hpar : ∀ d : Fin (k + 2), Even d.val ↔ Even (σ d).val := fun d => by
      rcases (hchar σ).mp hσ d with h1 | h1
      · rw [h1]
      · rcases hkodd with ⟨r, hr⟩; rw [h1]; dsimp
        constructor <;> (rintro ⟨a, ha⟩; exact ⟨r + 1 - a, by have := d.isLt; omega⟩)
    exact perm_induces_kStarPolytope_aut (by omega) hNodd κ.1 σ hpar
      (relaxAutPerm_apply_starCol (by omega) (by omega) κ)
  let ePG : PolytopeAffAut (kStarPolytope k (k + 2)) ≃ PolytopeAffAut (kStarRelaxPolytope k (k + 2)) :=
    ⟨fun κ => ⟨κ.1, (lemma18_ge3 (by omega) hNodd hk3 (by omega) κ).choose_spec.2.2⟩,
     fun κ => ⟨κ.1, hrel_to_graph κ⟩, fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
  exact ⟨ePG.trans eRel⟩
/-- **Repaired `Theorem 17` (Case 3 — odd `N ≥ k + 3`, `k ≥ 2`):**
`Aut_aff(P_{k;N}) = {id, φ}` (order `2`). -/
theorem thm17_repaired_order_two {k N : ℕ} (hk2 : 2 ≤ k) (hNodd : Odd N) (hN : k + 3 ≤ N) :
    ∀ κ : PolytopeAffAut (kStarPolytope k N), κ.1 = idAffineAuto k ∨ κ.1 = complementAuto k := by
  intro κ; by_cases hk2' : k = 2
  · subst hk2'; exact lemma18_k2_odd_ge5 (by omega) hNodd κ
  · have hrel := (lemma18_ge3 (by omega) hNodd (by omega) (by omega) κ).choose_spec.2.2
    exact thm16_repaired_large_N hk2 hN ⟨κ.1, hrel⟩

end RepairedTheorem17

/-! ## Section 3: Concrete Refutation / Cardinality Witnesses & Top-Level Atlas -/

section ConcreteWitnessesAndAtlas
private lemma polytopeAffAut_equiv_fin2 {k : ℕ} {P : Set (Fin k → ℚ)} (hk1 : 1 ≤ k)
    (hφ : (complementAuto k).apply '' P = P)
    (honly : ∀ κ : PolytopeAffAut P, κ.1 = idAffineAuto k ∨ κ.1 = complementAuto k) :
    Nonempty (PolytopeAffAut P ≃ Fin 2) := by
  classical
  have hid : (idAffineAuto k).apply '' P = P := by ext x; simp [idAffineAuto_apply]
  have hne : complementAuto k ≠ idAffineAuto k := complementAuto_ne_idAffineAuto hk1
  refine ⟨⟨fun κ => if κ.1 = idAffineAuto k then 0 else 1,
    fun i => if i = 0 then ⟨idAffineAuto k, hid⟩ else ⟨complementAuto k, hφ⟩,
    fun κ => Subtype.ext (by rcases honly κ with h | h <;> simp [h, hne]),
    fun i => by fin_cases i <;> simp [hne]⟩⟩
private lemma polytopeAffAut_fin4_has_non_compl {P : Set (Fin 3 → ℚ)}
    (e : PolytopeAffAut P ≃ (Fin 2 → Bool)) :
    Nonempty (PolytopeAffAut P ≃ Fin 4) ∧ ∃ κ : PolytopeAffAut P, κ.1 ≠ idAffineAuto 3 ∧ κ.1 ≠ complementAuto 3 := by
  classical
  refine ⟨⟨e.trans (Fintype.equivFinOfCardEq (by simp))⟩, ?_⟩
  let b0 : Fin 2 → Bool := fun _ => false; let b1 : Fin 2 → Bool := fun _ => true
  let b2 : Fin 2 → Bool := fun i => if i.val = 0 then true else false
  by_contra hno; push Not at hno
  have hall : ∀ b : Fin 2 → Bool, (e.symm b).1 = idAffineAuto 3 ∨ (e.symm b).1 = complementAuto 3 := fun b =>
    if h : (e.symm b).1 = idAffineAuto 3 then Or.inl h else Or.inr (hno (e.symm b) h)
  have hpair : ∀ a b : Fin 2 → Bool, a ≠ b → (e.symm a).1 ≠ (e.symm b).1 := fun a b hab h =>
    hab (e.symm.injective (Subtype.ext h))
  rcases hall b0 with h0 | h0 <;> rcases hall b1 with h1 | h1 <;> rcases hall b2 with h2 | h2
  all_goals first | exact hpair b0 b1 (by decide) (h0.trans h1.symm)
                  | exact hpair b0 b2 (by decide) (h0.trans h2.symm)
                  | exact hpair b1 b2 (by decide) (h1.trans h2.symm)
/-- **Concrete refutation witness `|Aut_aff(P̃_{3;5})| = 4` (with explicit non-complement swap).** -/
theorem witness_aut_relax_3_5 : Nonempty (PolytopeAffAut (kStarRelaxPolytope 3 5) ≃ Fin 4) ∧
    ∃ κ : PolytopeAffAut (kStarRelaxPolytope 3 5), κ.1 ≠ idAffineAuto 3 ∧ κ.1 ≠ complementAuto 3 :=
  let ⟨⟨e⟩, _⟩ := thm16_repaired_odd_k_add_two (k := 3) (le_refl 3) ⟨1, rfl⟩; polytopeAffAut_fin4_has_non_compl e
/-- **Concrete refutation witness `|Aut_aff(P_{3;5})| = 4` (with explicit non-complement swap).** -/
theorem witness_aut_graph_3_5 : Nonempty (PolytopeAffAut (kStarPolytope 3 5) ≃ Fin 4) ∧
    ∃ κ : PolytopeAffAut (kStarPolytope 3 5), κ.1 ≠ idAffineAuto 3 ∧ κ.1 ≠ complementAuto 3 :=
  let ⟨e⟩ := thm17_repaired_odd_k_add_two (k := 3) (le_refl 3) ⟨1, rfl⟩; polytopeAffAut_fin4_has_non_compl e
/-- **Concrete refutation witness `|Aut_aff(P̃_{5;7})| = 8` (`2^{(5+1)/2} = 8`).** -/
theorem witness_aut_relax_5_7 : Nonempty (PolytopeAffAut (kStarRelaxPolytope 5 7) ≃ Fin 8) := by
  obtain ⟨⟨e⟩, _⟩ := thm16_repaired_odd_k_add_two (k := 5) (by omega) ⟨2, rfl⟩
  exact ⟨e.trans (Fintype.equivFinOfCardEq (by simp))⟩
/-- **Concrete parity contrast witness `|Aut_aff(P̃_{4;6})| = 2` (even `k = 4, N = 6`).** -/
theorem witness_aut_relax_4_6 : Nonempty (PolytopeAffAut (kStarRelaxPolytope 4 6) ≃ Fin 2) :=
  polytopeAffAut_equiv_fin2 (by omega)
    (thm15_complement_symmetry (k := 4) (N := 6) (by omega) (by omega)).2.1
    (thm16_repaired_even_k_add_two (k := 4) (by omega) ⟨2, rfl⟩)
/-- **Concrete trapezoid refutation witness `|Aut_aff(P_{2;3})| = 2` (refuting `D_4` order `8`).** -/
theorem witness_aut_graph_2_3 : Nonempty (PolytopeAffAut (kStarPolytope 2 3) ≃ Fin 2) :=
  polytopeAffAut_equiv_fin2 (by omega)
    (thm15_complement_symmetry (k := 2) (N := 3) (by omega) (by omega)).2.2
    thm17_k2_N3_trapezoid_aut
/-- **Concrete simplex-intersection witness `|Aut_aff(P_{4;5})| = 12` (`|S_3 × S_2| = 6 · 2 = 12`).** -/
theorem witness_aut_graph_4_5 : Nonempty (PolytopeAffAut (kStarPolytope 4 5) ≃ Fin 12) := by
  classical
  obtain ⟨e⟩ := thm17_repaired_simplex_case (k := 4) (by omega) ⟨2, rfl⟩
  have hcard : Fintype.card (Perm {d : Fin 5 // Even d.val} × Perm {d : Fin 5 // Odd d.val}) = 12 := by
    have hev : Fintype.card {d : Fin 5 // Even d.val} = 3 := by decide
    have hodd : Fintype.card {d : Fin 5 // Odd d.val} = 2 := by decide
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, hev, hodd]; decide
  exact ⟨e.trans (Fintype.equivFinOfCardEq hcard)⟩
/-- **Top-level verification package for Johannes Rauh (2017), *"The Polytope of `k`-star Densities"*.** -/
structure Rauh17KStarPolytopePackage : Prop where
  -- `Theorem 3`: affine equivalence of `P̃_{k;N}` (and even-`N` `P_{k;N}`) onto `BogomolovFM14.cyclicPoly`.
  thm3_cyclic : (∀ {k N : ℕ}, 1 ≤ N → k < N → AffEquivSet (cyclicPoly N k) (kStarRelaxPolytope k N)) ∧
    (∀ {k N : ℕ}, 2 ≤ N → Even N → k < N → AffEquivSet (cyclicPoly N k) (kStarPolytope k N))
  -- Repaired `Eq. (4)` Minkowski sum for `D_N` (odd `N ≥ 3`) + refutation of literal `(1/N)` typo.
  repaired_eq4 : (∀ {N : ℕ}, 3 ≤ N → Odd N → degPolytope N =
      ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • probSimplex N) + ((1 / (N : ℚ)) • evenProbSimplex N)) ∧
    (∀ {N : ℕ}, 3 ≤ N → ∀ {q r}, q ∈ probSimplex N → r ∈ evenProbSimplex N →
      ((1 / (N : ℚ)) • q + (1 / (N : ℚ)) • r) ∉ probSimplex N)
  -- Rescaled `Proposition 4` rational bijection `D_{2m+1} ↔ Δ_m × Δ_m` and `Theorem 5` `f`-vector.
  prop4_thm5 : (∀ {m : ℕ}, 1 ≤ m → ∀ p ∈ degPolytope (2 * m + 1), prop4Backward m (prop4Forward m p) = p) ∧
    (∀ {m : ℕ}, 1 ≤ m → Fintype.card (Fin (m + 1) × Fin (m + 1)) = (m + 1) ^ 2)
  -- `Theorem 6`: exact extreme-point classification of `P_{k;N}` for odd `N ≥ 3`, `2 ≤ k < N`.
  thm6_vertices : ∀ {k N : ℕ}, 3 ≤ N → Odd N → 2 ≤ k → k < N → ∀ v,
    IsExtremePoint (kStarPolytope k N) v ↔ (∃ d : Fin N, Even d.val ∧ v = starCol k N d) ∨
      (∃ d d' : Fin N, IsThm6VertexPair k N d d' ∧ v = starPairPt k N d d')
  -- `Proposition 7` and `Lemma 8`: inherited vs. special face classification (`k ≥ 3`, odd `N ≥ 5`).
  prop7_lem8 : (∀ {k N : ℕ}, 5 ≤ N → Odd N → 3 ≤ k → k < N →
      ∀ {F'}, IsExposedFace (kStarPolytope k N) F' → F'.Nonempty →
        (∀ d : Fin N, Even d.val → starCol k N d ∉ F') → IsSimplexSet F' ∨ IsNonTrivialVPMinkowskiSum F') ∧
    (∀ {N : ℕ}, 5 ≤ N → Odd N → ∀ {F'}, IsExposedFace (kStarPolytope 3 N) F' → F'.Nonempty →
      (∀ d : Fin N, Even d.val → starCol 3 N d ∉ F') → IsSimplexSet F')
  -- `Lemma 12`: non-cyclic subset projections including concrete `I = {1, 3}` at `N = 4`.
  lem12_noncyclic : (¬ IsExtremePoint (subKStarPolytope {1, 3} 4) (subStarCol {1, 3} 4 ⟨1, by omega⟩)) ∧
    (∀ {N j : ℕ}, 4 ≤ j → j < N → ∀ I : Finset ℕ, (∀ i ∈ I, 1 ≤ i ∧ i ≤ N - 1) →
      (∀ r, 1 ≤ r → r < j → r ∈ I) → j ∉ I → (∃ k₀ ∈ I, j < k₀) →
      ∀ M, I.card < M → ¬ AffEquivSet (subKStarPolytope I N) (kStarRelaxPolytope I.card M))
  -- `Theorem 15`: graph-complement affine involution `φ^2 = id` and polytope invariance.
  thm15_complement : (∀ {k : ℕ} (x : Fin k → ℚ), (complementAuto k).apply ((complementAuto k).apply x) = x) ∧
    (∀ {k N : ℕ}, 2 ≤ N → k < N →
      (complementAuto k).apply '' kStarRelaxPolytope k N = kStarRelaxPolytope k N ∧
      (complementAuto k).apply '' kStarPolytope k N = kStarPolytope k N)
  -- Repaired `Theorem 16` (`Aut_aff(P̃_{k;N})` for `2 ≤ k ≤ N - 1`) + `[3 - 1]_3 = 0` guard.
  thm16_repaired : fallingFact ((3 - 1 : ℕ) : ℚ) 3 = 0 ∧
    (∀ {k : ℕ}, 2 ≤ k → Nonempty (PolytopeAffAut (kStarRelaxPolytope k (k + 1)) ≃ Perm (Fin (k + 1)))) ∧
    (∀ {k : ℕ}, 3 ≤ k → Odd k →
      Nonempty (PolytopeAffAut (kStarRelaxPolytope k (k + 2)) ≃ (Fin ((k + 1) / 2) → Bool))) ∧
    (∀ {k : ℕ}, 2 ≤ k → Even k → ∀ κ : PolytopeAffAut (kStarRelaxPolytope k (k + 2)),
      κ.1 = idAffineAuto k ∨ κ.1 = complementAuto k) ∧
    (∀ {k N : ℕ}, 2 ≤ k → k + 3 ≤ N → ∀ κ : PolytopeAffAut (kStarRelaxPolytope k N),
      κ.1 = idAffineAuto k ∨ κ.1 = complementAuto k)
  -- Repaired `Theorem 17` (`Aut_aff(P_{k;N})` for odd `N ≥ 3, 2 ≤ k ≤ N - 1`).
  thm17_repaired : (∀ {k : ℕ}, 2 ≤ k → Even k → Nonempty (PolytopeAffAut (kStarPolytope k (k + 1)) ≃
      Perm {d : Fin (k + 1) // Even d.val} × Perm {d : Fin (k + 1) // Odd d.val})) ∧
    (∀ {k : ℕ}, 3 ≤ k → Odd k →
      Nonempty (PolytopeAffAut (kStarPolytope k (k + 2)) ≃ (Fin ((k + 1) / 2) → Bool))) ∧
    (∀ {k N : ℕ}, 2 ≤ k → Odd N → k + 3 ≤ N → ∀ κ : PolytopeAffAut (kStarPolytope k N),
      κ.1 = idAffineAuto k ∨ κ.1 = complementAuto k)
  -- Concrete cardinality & refutation witnesses (`4, 4, 8, 2, 2, 12`).
  concrete_witnesses : Nonempty (PolytopeAffAut (kStarRelaxPolytope 3 5) ≃ Fin 4) ∧
    Nonempty (PolytopeAffAut (kStarPolytope 3 5) ≃ Fin 4) ∧
    Nonempty (PolytopeAffAut (kStarRelaxPolytope 5 7) ≃ Fin 8) ∧
    Nonempty (PolytopeAffAut (kStarRelaxPolytope 4 6) ≃ Fin 2) ∧
    Nonempty (PolytopeAffAut (kStarPolytope 2 3) ≃ Fin 2) ∧
    Nonempty (PolytopeAffAut (kStarPolytope 4 5) ≃ Fin 12)
/-- **Unified `Rauh17` `k`-Star Density Polytope Atlas (`rauh17_kstar_polytope_atlas`):**
Top-level theorem bundling all finite-`N` polyhedral theorems, repaired symmetry classifications,
and concrete refutation witnesses with zero direct Mathlib imports. -/
theorem rauh17_kstar_polytope_atlas : Rauh17KStarPolytopePackage where
  thm3_cyclic := ⟨fun hN hkN => thm3_kStarRelax_affEquiv_cyclicPoly hN hkN,
    fun hN hNe hkN => thm3_kStarPolytope_affEquiv_cyclicPoly_of_even hN hNe hkN⟩
  repaired_eq4 := ⟨fun hN hNo => degPolytope_eq_minkowskiSum_repaired hN hNo,
    fun {_} hN {_ _} hq hr => (published_eq4_typo_refutation hN hq hr).2⟩
  prop4_thm5 := ⟨fun hm p hp => ((prop4_degPolytope_rational_bijection hm).1 p hp).2.2, fun hm => by simp [pow_two]⟩
  thm6_vertices := fun hN hNo hk2 hkN => thm6_kStarPolytope_extremePoint_iff hN hNo hk2 hkN
  prop7_lem8 := ⟨fun {_ _} hN hNo hk3 hkN {_} hF hne hsp => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hsor⟩ := prop7_special_faces hN hNo hk3 hkN hF hne hsp; exact hsor,
    fun {_} hN hNo {_} hF hne hsp => by
      obtain ⟨_, _, _, _, _, _, _, hsimp⟩ := lemma8_k3_special_face_simplex hN hNo hF hne hsp; exact hsimp⟩
  lem12_noncyclic := ⟨lemma12_concrete_I13_N4.2.1,
    fun hj4 hjN I hsub hinit hj hgt M hM => (lemma12_part2_not_cyclic hj4 hjN I hsub hinit hj hgt).2.2.2 M hM⟩
  thm15_complement := ⟨fun {k} x => complementAuto_involution (k := k) x,
    fun hN hkN => (thm15_complement_symmetry hN hkN).2⟩
  thm16_repaired := ⟨thm16_zero_denom_guard_k3_N3, fun hk2 => (thm16_simplex_case hk2).1,
    fun hk3 hko => (thm16_repaired_odd_k_add_two hk3 hko).1,
    fun hk2 hke => thm16_repaired_even_k_add_two hk2 hke,
    fun hk2 hN => thm16_repaired_large_N hk2 hN⟩
  thm17_repaired := ⟨fun hk2 hke => thm17_repaired_simplex_case hk2 hke,
    fun hk3 hko => thm17_repaired_odd_k_add_two hk3 hko,
    fun hk2 hNo hN => thm17_repaired_order_two hk2 hNo hN⟩
  concrete_witnesses := ⟨witness_aut_relax_3_5.1, witness_aut_graph_3_5.1, witness_aut_relax_5_7,
    witness_aut_relax_4_6, witness_aut_graph_2_3, witness_aut_graph_4_5⟩

end ConcreteWitnessesAndAtlas

end PNP.Rauh17KStarPolytopeAtlas
