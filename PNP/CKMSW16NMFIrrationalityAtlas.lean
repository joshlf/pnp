/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CKMSW16BilinearNestedTriangleCore
import PNP.CKMSW16ConstraintPropAndIrrationalNMFTheorem
import PNP.CKMSW16StochasticNMFAndPolytopeCore
import PNP.KS86Chan96OutputSensitiveHullCore
import PNP.RationalPolyhedronBitSizeCore

/-!
# Nonnegative Matrix Factorization Requires Irrationality Atlas (CKMSW 2017)

This atlas module imports zero Mathlib modules directly and consolidates the complete Lean 4
formalization of Dmitry Chistikov, Stefan Kiefer, Ines Marušić, Mahsa Shirmohammadi, and James
Worrell, *"Nonnegative Matrix Factorization Requires Irrationality"* (*SIAGA* **1**(1):285–307,
2017, `doi:10.1137/16M1078835`; conf. *SODA* 2017, `doi:10.1137/1.9781611974782.84`, and
*ICALP* 2016, `doi:10.4230/LIPIcs.ICALP.2016.103`; `arXiv:1605.06848v2`), solving the
Cohen–Rothblum (1993) open problem (`rank_+(M; ℝ) = 5 < 6 = rank_+(M; ℚ)`) together with
Appendix A's full uniqueness theorem (`Proposition 16`) and constructive Appendix B
(`Proposition 17`), anchored to `PNP.KS86Chan96OutputSensitiveHullCore` and
`PNP.RationalPolyhedronBitSizeCore`:

1. **Flagship Cohen–Rothblum Separation & Restricted NMF Bundle (`Section 1`):**
   - `Theorem 2`: explicit `6 × 11` stochastic rational matrix `M = [M' | W_ε]` satisfying
     `nonnegRank ℝ matMReal = 5 < 6 = nonnegRank ℚ matM`, witnessed over `ℝ` by the exact
     `ℚ(√2)` stochastic factorization `M = W · [H' | H_ε]`.
   - `Remark 3`: exact restricted nonnegative rank separation
     `restrictedNonnegRank ℝ matMReal = 5 < 6 = restrictedNonnegRank ℚ matM`, witnessed over `ℚ`
     by the explicit 6-vertex polytope factorization `M = L₆ · R₆`.
2. **Proposition 4, Global 5D Uniqueness (`Prop. 16`), & Constraint Propagation (`Section 2`):**
   - Complete 4-part `Proposition 4` (Type-1 irrationality + non-existence of Types 2, 3, and 4).
   - Full `Proposition 16` uniqueness of BOTH `L` and `R` for every 5-dimensional stochastic NMF
     of `M` up to column/row permutation (`corollary_unique_5d_stochastic_nmf`).
   - Constructive `Lemma 8`, `Claim 7`, and Appendix B `Proposition 17`.
3. **Self-Contained Bilinear Nested-Triangle Geometry & Polyhedral Anchors (`Section 3`):**
   - Elementary bilinear-determinant proofs of `Lemma 5` (`P₀`) and `Lemma 6` (`P₁`) anchored to
     `PNP.KS86Chan96OutputSensitiveHullCore.direction` (eliminating external supporting-polygon
     black boxes and the `u = 5 / 8` algebraic pole).
   - Rational polyhedron membership `PNP.RationalPolyhedronBitSizeCore.IsRationalPolyhedron polyPQ`
     and exact 1-line Farkas refutations for Types 2 and 3.
4. **Audited Published Errata & Precision Repairs (`Section 4`):**
   - Constructive refutation `claim14_published_intermediate_ineq_false` of the literal intermediate
     inequality in Claim 14 alongside the repaired proof (`claim14_R52_R53_repaired`).
   - Explicit nonzero kernel vector `kerVecW` (`matW *ᵥ kerVecW = 0`) witnessing `rank(W) < 5`
     and confirming why `R`-uniqueness in Proposition 16 requires row-1/row-2 support restriction.
   - Exhaustive `(k, k₁, k₂, k₁₂)` type classification, field-preserving stochastic normalization,
     and explicit non-degeneracy determinants `63 / 352` and `1 / 3`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.CKMSW16StochasticNMFAndPolytopeCore
open PNP.CKMSW16BilinearNestedTriangleCore
open PNP.CKMSW16ConstraintPropAndIrrationalNMFTheorem
open PNP.KS86Chan96OutputSensitiveHullCore
open PNP.RationalPolyhedronBitSizeCore

namespace PNP.CKMSW16NMFIrrationalityAtlas

/-! ## Section 1: Flagship Cohen–Rothblum Separation (`Theorem 2`) & `Remark 3` -/

/-- **Flagship CKMSW (2017) Theorem 2 & Remark 3 Bundle:**
jointly packages the exact Cohen–Rothblum (1993) separation `rank_+(M; ℝ) = 5 < 6 = rank_+(M; ℚ)`,
the explicit stochastic `ℚ(√2)` witness `M = W · [H' | H_ε]`, the restricted nonnegative rank
separation `rank_+^{res}(M; ℝ) = 5 < 6 = rank_+^{res}(M; ℚ)`, and the irrationality of `W_{:,0}`. -/
theorem ckmsw16_cohen_rothblum_theorem2_bundle :
    (nonnegRank ℝ matMReal = 5 ∧ nonnegRank ℚ matM = 6 ∧
      nonnegRank ℝ matMReal < nonnegRank ℚ matM) ∧
    (IsStochasticMat matM ∧ IsStochasticMat matW ∧ IsStochasticMat matH ∧
      matW * matH = matMReal) ∧
    (restrictedNonnegRank ℝ matMReal = 5 ∧ restrictedNonnegRank ℚ matM = 6) ∧
    (¬ ∃ q : ℚ, matW 2 0 = (q : ℝ)) :=
  ⟨theorem2_cohen_rothblum_separation,
   ⟨matM_stochastic, matW_stochastic, matH_stochastic, matW_mul_matH_eq_matM⟩,
   remark3_restricted_nmf_separation,
   matW_col0_irrational⟩

/-! ## Section 2: `Proposition 4`, Full `Proposition 16` Uniqueness, & `Lemma 8` / `Prop. 17` -/

/-- **Complete Classification, Uniqueness, and Constraint-Propagation Bundle:**
packages all four parts of `Proposition 4`, global 5-dimensional stochastic NMF uniqueness of both
factors `(L, R)` (`Proposition 16`), `Lemma 8` for all Figure-6 perturbations, `Claim 7` for `W`,
and constructive Appendix B `Proposition 17`. -/
theorem ckmsw16_proposition4_and_uniqueness_bundle :
    (∀ (L : Matrix (Fin 6) (Fin 5) ℝ) (R : Matrix (Fin 5) (Fin 11) ℝ),
      IsStochasticMat L → IsStochasticMat R → L * R = matMReal →
      ∃ σ : Equiv.Perm (Fin 5),
        (∀ i j, L i j = matW i (σ j)) ∧ (∀ j c, R j c = matH (σ j) c)) ∧
    (∀ (d : ℕ) (L : Matrix (Fin 6) (Fin d) ℝ) (R : Matrix (Fin d) (Fin 11) ℝ),
      IsStochasticMat L → IsStochasticMat R → L * R = matMReal →
      (colSet0 L).card = 2 → (colSet1 L).card = 1 → False) ∧
    (∀ (d : ℕ) (L : Matrix (Fin 6) (Fin d) ℝ) (R : Matrix (Fin d) (Fin 11) ℝ),
      IsStochasticMat L → IsStochasticMat R → L * R = matMReal →
      (colSet0 L).card = 2 → (colSet2 L).card = 1 → False) ∧
    (∀ (Wt : Matrix (Fin 6) (Fin 5) ℝ) (L : Matrix (Fin 6) (Fin 5) ℝ)
      (R : Matrix (Fin 5) (Fin 5) ℝ),
      SatisfiesFig6 Wt → IsStochasticMat L → IsStochasticMat R → L * R = Wt →
      (colSet0 L).card = 3 → (colSet1 L).card = 1 → (colSet2 L).card = 1 → False) ∧
    (SatisfiesFig6 matWepsReal ∧ SatisfiesFig6 matW) ∧
    (∃ (Wrat : Matrix (Fin 6) (Fin 5) ℚ) (H : Matrix (Fin 5) (Fin 5) ℝ),
      IsStochasticMat Wrat ∧ IsStochasticMat H ∧ matW * H = ratMatToReal Wrat ∧
      ∀ (L : Matrix (Fin 6) (Fin 5) ℝ) (R : Matrix (Fin 5) (Fin 5) ℝ),
        IsStochasticMat L → IsStochasticMat R → L * R = ratMatToReal Wrat →
        (colSet0 L).card = 3 → (colSet1 L).card = 1 → (colSet2 L).card = 1 → False) :=
  ⟨fun _ _ hL hR hmul => corollary_unique_5d_stochastic_nmf hL hR hmul,
   proposition4_complete.2.1,
   proposition4_complete.2.2.1,
   fun _ _ _ hFig6 hL hR hmul hk0 hk1 hk2 => lemma8_no_type4_of_fig6 hFig6 hL hR hmul hk0 hk1 hk2,
   ⟨matWepsReal_satisfiesFig6, matW_satisfiesFig6⟩,
   prop17_exists_rat_no_type4_in_convW⟩

/-! ## Section 3: Self-Contained Nested-Triangle Geometry & Clean Polyhedral Anchors -/

/-- **Bilinear Nested-Triangle & Polyhedral Anchor Bundle:**
packages the `0`-BB `Lemma 5` (`P₀`) and `Lemma 6` (`P₁`) theorems, the exact orientation bridge to
`KS86Chan96OutputSensitiveHullCore.direction`, rational polyhedron membership in
`RationalPolyhedronBitSizeCore.IsRationalPolyhedron`, and the 1-line Farkas refutations for
Types 2 and 3. -/
theorem ckmsw16_nested_triangle_and_polytope_bundle :
    (∀ a b c : ℝ × ℝ, det3 a b c = -direction a b c ∧ det3 a b c = orientDet a b c) ∧
    IsRationalPolyhedron polyPQ ∧
    (∀ (u : ℝ) (q2 q3 : ℝ × ℝ), 0 ≤ u → u ≤ 1 → q2 ∈ polyP0 → q3 ∈ polyP0 →
      det3 (u, 0) q2 q3 ≠ 0 →
      InTriangle (u, 0) q2 q3 r1_2d → InTriangle (u, 0) q2 q3 r2_2d →
      InTriangle (u, 0) q2 q3 r3_2d →
      uStar ≤ u ∧
        (u = uStar → (q2 = q2Star2d ∧ q3 = q3Star2d) ∨ (q2 = q3Star2d ∧ q3 = q2Star2d))) ∧
    (∀ (u : ℝ) (q4 q5 : ℝ × ℝ), 0 ≤ u → u ≤ 1 → q4 ∈ polyP1 → q5 ∈ polyP1 →
      det3 (u, 0) q4 q5 ≠ 0 →
      InTriangle (u, 0) q4 q5 r4_2d → InTriangle (u, 0) q4 q5 r5_2d →
      InTriangle (u, 0) q4 q5 r6_2d →
      u ≤ uStar ∧
        (u = uStar → (q4 = q4Star2d ∧ q5 = q5Star2d) ∨ (q4 = q5Star2d ∧ q5 = q4Star2d))) ∧
    (∀ q3 : ℝ × ℝ, q3 ∈ polyP0 →
      InTriangle (0, 0) (1, 0) q3 r2_2d → InTriangle (0, 0) (1, 0) q3 r3_2d → False) ∧
    (∀ q3 : ℝ × ℝ, q3 ∈ polyP1 →
      InTriangle (0, 0) (1, 0) q3 r4_2d → InTriangle (0, 0) (1, 0) q3 r6_2d → False) :=
  ⟨fun a b c => ⟨rfl, det3_eq_orientDet a b c⟩,
   polyPQ_isRationalPolyhedron,
   fun _ _ _ hu0 hu1 hq2 hq3 hne h1 h2 h3 => lemma5_nested_triangle_P0 hu0 hu1 hq2 hq3 hne h1 h2 h3,
   fun _ _ _ hu0 hu1 hq4 hq5 hne h4 h5 h6 => lemma6_nested_triangle_P1 hu0 hu1 hq4 hq5 hne h4 h5 h6,
   fun _ hq h2 h3 => type2_farkas_refutation hq h2 h3,
   fun _ hq h4 h6 => type3_farkas_refutation hq h4 h6⟩

/-! ## Section 4: Audited Errata Refutations & Structural Precision Witnesses -/

/-- **Audited Errata & Precision Witness Bundle:**
simultaneously certifies:
1. The constructive counterexample refuting the literal intermediate `max` inequality in Claim 14;
2. The explicit nonzero kernel vector `kerVecW ∈ ker(W)` demonstrating `rank(W) < 5` (why
   Proposition 16's right-factor uniqueness uses row-1/row-2 support restriction rather than
   left-invertibility of `W`);
3. The non-degeneracy determinants `orientDet r₁ r₂ r₃ = 63 / 352` and
   `orientDet r₄ r₅ r₆ = 1 / 3` justifying the affine spans `V₀` and `V₁`;
4. The pole-free critical bilinear determinants on `P₀` and `P₁`, and exact endpoint matching
   `q3S u* = q3*`, `q2R u* = q2*`, `q5S u* = q5*`, `q4R u* = q4*`. -/
theorem ckmsw16_audited_errata_and_repairs_bundle :
    (∃ (a2 a3 a4 x y : ℝ), 0 ≤ x ∧ 0 ≤ y ∧
      max (max a2 (max a3 a4)) (2 * x - y) > max a2 (max a3 a4) + 2 * x) ∧
    (kerVecW ≠ 0 ∧ matW *ᵥ kerVecW = 0) ∧
    (orientDet r1_2d r2_2d r3_2d = 63 / 352 ∧ orientDet r4_2d r5_2d r6_2d = 1 / 3) ∧
    (q3S uStar = q3Star2d ∧ q2R uStar = q2Star2d ∧
      q5S uStar = q5Star2d ∧ q4R uStar = q4Star2d) ∧
    (∀ u : ℝ, 3 - 4 * u ≠ 0 → 20 - 11 * u ≠ 0 →
      det3 (q3S u) (q2R u) r2_2d =
        -(15 / 8) * (u ^ 2 - 4 * u + 2) / ((3 - 4 * u) * (20 - 11 * u))) ∧
    (∀ u : ℝ, 15 - 4 * u ≠ 0 → 6 * u - 1 ≠ 0 →
      det3 (q5S u) (q4R u) r5_2d =
        10 * (u ^ 2 - 4 * u + 2) / ((15 - 4 * u) * (6 * u - 1))) :=
  ⟨claim14_published_intermediate_ineq_false,
   ⟨kerVecW_ne_zero, matW_mulVec_kerVecW⟩,
   ⟨orientDet_r123, orientDet_r456⟩,
   ⟨q3S_uStar, q2R_uStar, q5S_uStar, q4R_uStar⟩,
   det3_q3S_q2R_r2,
   det3_q5S_q4R_r5⟩

end PNP.CKMSW16NMFIrrationalityAtlas
