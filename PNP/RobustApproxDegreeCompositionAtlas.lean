/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RobustParityMaclaurinCore
import PNP.MarkovBoundedPolyHomogeneousCore
import PNP.CoordinatedErrorCancellationCore
import PNP.BunThalerDualCompositionCore
import PNP.PatternMatrixMethodSherstovAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Making Polynomials Robust to Noise and Approximate-Degree Composition (Sherstov)

This atlas unifies the four-module formalization of Alexander A. Sherstov,
*"Making Polynomials Robust to Noise"*, *Theory of Computing* 9(18):593–615 (2013),
`doi:10.4086/toc.2013.v009a018` (preliminary version in *STOC 2012*, pp. 747–758,
`doi:10.1145/2213977.2214044`), resolving the noisy real-polynomial composition problem posed by
Buhrman, Newman, Röhrig, and de Wolf (*Theory of Computing Systems* 40(4):379–395, 2007,
`doi:10.1007/s00224-006-1313-z`), verified in Lean 4 against only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.RobustParityMaclaurinCore`: Maclaurin binomial expansion of `(1 - t)^(-1/2)`, exact
   multivariate parity series `∏_i sgn(x_i) = ∏_i x_i * ∑_d ξ_d(x)`, combinatorial tail bounds
   (`card_tupleDegEq`, `choose_add_mul_pow_ge_one`, `sum_tail_choose_geom_le`), `Theorem 3.2`
   explicit noise-robust parity polynomials (`theorem_3_2_robust_parity_poly`), and the
   exponentially accurate `ε = 7/9, N = 22 * n` instantiation on `([-4/3, -2/3] ∪ [2/3, 4/3])^n`
   (`robustParityPoly_one_third_cube_exp_error`).
2. `PNP.MarkovBoundedPolyHomogeneousCore`: univariate `ℓ₁` coefficient norm `polyL1Norm`,
   Lagrange interpolation on the uniform grid `{-1 + 2j/d}`, `Lemma 4.1` `4^d` coefficient norm
   bound (`lagrangeDeltaPoly_l1Norm_le`, `lemma_4_1_poly_l1_bound`), multilinear extension
   `mlExt` matching `HasDegreeLe` with `MvPolynomial.totalDegree`, hypercube convexity
   (`mlExt_cube_max_bound`), and `Theorem 4.2` homogeneous-part norm bounds
   (`theorem_4_2_homogPart_bound`).
3. `PNP.CoordinatedErrorCancellationCore`: coordinate-symmetric Boolean and real `A_v` averaging
   operators (`boolAOp_norm_le`, `boolAOp_fourierChar_layer`, `realAOp_norm_le`,
   `realAOp_fourierChar`), `n`-independent coordinated error cancellation (`Theorem 5.1`,
   `Theorem 5.2`, `Theorem 6.1`), explicit Chebyshev–Fejér odd step compression polynomials
   (`fejerPoly_eval_cos`, `stepCompressPoly_natDegree_le`, `stepCompressPoly_maps`), general
   noise-robust bounded polynomial approximation (`Theorem 6.2`, `Theorem 1.1`), cubic error
   amplification (`cubicAmpPoly_iter2_bound`), and approximate-degree block composition
   (`approxDeg_compBlock_one_third_le`, `approxDeg_compBlock_general_le`).
4. `PNP.RobustApproxDegreeCompositionAtlas` (this module): packages the full theorem suite into
   `RobustApproxDegreeCompositionPackage`, bridges to `BunThalerDualCompositionCore` (including
   exact `ℚ ↔ ℝ` transfer for composed approximate degree), `PatternMatrixMethodSherstovAtlas`,
   and the four Peano-free complexity barriers, and isolates the single Peano-dependent barrier
   capstone theorem (`robust_approx_degree_peano_capstone`).

## Cross-References & Deductive Scope

- **Dual block composition (`PNP.BunThalerDualCompositionCore`):** Complements the upper bound
  `deg̃_{1/3}(f ◦ g) ≤ O(deg̃_{1/3}(f) · deg̃_{1/3}(g))` proved here with the lower-bound dual
  composition machinery of Bun and Thaler (*Information and Computation* 243:2–25, 2015,
  `doi:10.1016/j.ic.2014.12.003`; *ICALP 2013*, `doi:10.1007/978-3-642-39206-1_26`) and
  rational-to-real transfer (`approxDeg_rat_eq_real`).
- **Pattern matrix lifting (`PNP.PatternMatrixMethodSherstovAtlas`):** Connects Sherstov's robust
  polynomial composition with his pattern matrix method (*SIAM J. Comput.* 40(6):1969–2000, 2011,
  `doi:10.1137/080733644`).
- **Honest scope notes:** The explicit degree constants in `Theorem 6.2`, `Theorem 1.1`, and
  `approxDeg_compBlock_one_third_le` (`102000`) are concrete, closed-form, and asymptotically
  optimal (`O((d + log(1/δ)) / (1 - ε))` and `O(deg̃_{1/3}(f) · deg̃_{1/3}(g))`), trading smaller
  constant factors for fully elementary Chebyshev–Fejér step proofs without external integration
  machinery. The Peano consistency hypothesis `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
  appears strictly in the standalone capstone `robust_approx_degree_peano_capstone`.
-/

set_option autoImplicit false

namespace PNP.RobustApproxDegreeCompositionAtlas

open PNP.FiniteSearch (Assignment)
open PNP.RobustParityMaclaurinCore
open PNP.MarkovBoundedPolyHomogeneousCore
open PNP.CoordinatedErrorCancellationCore
open PNP.BunThalerDualCompositionCore

/-- Master theorem bundle for Alexander A. Sherstov's robust polynomial construction and
approximate-degree block composition across Maclaurin parity approximation, Markov homogeneous-part
bounds, `n`-independent coordinated error cancellation, Chebyshev–Fejér noise compression,
`Theorem 6.2`, `Theorem 1.1`, and composition upper bounds. -/
structure RobustApproxDegreeCompositionPackage : Prop where
  -- Exact cardinality `|tupleDegEq n d| = C(d + n - 1, d)` for `1 ≤ n`.
  tuple_deg_card : type_of% @card_tupleDegEq
  -- Binomial growth inequality `1 ≤ C(N + n, N) * (N / (N + n))^N * ...` (`Eq. 2.1`).
  binomial_growth : type_of% @choose_add_mul_pow_ge_one
  -- Geometric binomial tail summation bound (`Lemma 3.1`).
  tail_choose_geom : type_of% @sum_tail_choose_geom_le
  -- Convergent Maclaurin series for the `n`-bit parity product on `|x_i^2 - 1| < 1`.
  maclaurin_parity_series : type_of% @hasSum_maclaurin_parity_prod
  -- Total-degree bound `≤ 2 * N + n` for `robustParityTruncPoly n N`.
  robust_parity_deg : type_of% @robustParityTruncPoly_totalDegree_le
  -- Explicit approximation error bound for `robustParityTruncPoly n N`.
  robust_parity_error : type_of% @robustParityTruncPoly_error_le
  -- `Theorem 3.2`: explicit noise-robust parity polynomials for arbitrary `0 < ε < 1`.
  theorem_3_2 : type_of% @theorem_3_2_robust_parity_poly
  -- Exponentially accurate `2^(-n)` robust parity polynomial on `([-4/3, -2/3] ∪ [2/3, 4/3])^n`.
  robust_parity_one_third_exp : type_of% @robustParityPoly_one_third_cube_exp_error
  -- Exact Lagrange interpolation identity on the uniform grid `{-1 + 2j/d}`.
  lagrange_interp : type_of% @lagrange_interp_grid
  -- `4^d` `ℓ₁` coefficient norm bound for uniform-grid Lagrange delta polynomials.
  lagrange_delta_l1 : type_of% @lagrangeDeltaPoly_l1Norm_le
  -- `Lemma 4.1`: `ℓ₁` coefficient norm of a degree-`≤ d` polynomial bounded by `M` on `[-1, 1]`.
  lemma_4_1 : type_of% @lemma_4_1_poly_l1_bound
  -- Multilinear extension agreement on `{-1, +1}^n`.
  mlext_bool : type_of% @mlExt_eval_boolPM
  -- Multilinear extension total-degree upper bound from `HasDegreeLe`.
  mlext_deg : type_of% @mlExt_totalDegree_le
  -- Realizing any multivariate polynomial on `{-1, +1}^n` within `HasDegreeLe`.
  has_degree_of_mv : type_of% @hasDegreeLe_of_mvPolynomial
  -- Multilinear convexity: maximum on `[-1, 1]^n` is controlled by the Boolean hypercube.
  mlext_cube_bound : type_of% @mlExt_cube_max_bound
  -- Exact decomposition of `φ` into homogeneous Fourier layers `homogPart φ i`.
  homog_part_sum : type_of% @sum_homogPart_eq
  -- `Theorem 4.2`: `4^d * M` uniform bound on every homogeneous part `homogPart φ i`.
  theorem_4_2 : type_of% @theorem_4_2_homogPart_bound
  -- Boolean averaging operator norm bound (`|boolAOp v φ x| ≤ M`).
  bool_aop_norm : type_of% @boolAOp_norm_le
  -- Exact action of `boolAOp` on homogeneous Fourier layers.
  bool_aop_fourier : type_of% @boolAOp_fourierChar_layer
  -- `Theorem 5.1`: `n`-independent coordinated cancellation over Boolean perturbations.
  theorem_5_1 : type_of% @theorem_5_1_boolean_error_cancellation
  -- Real averaging operator norm bound (`|realAOp ε v φ x| ≤ (1 + ε)^(d/2) * M`).
  real_aop_norm : type_of% @realAOp_norm_le
  -- Exact action of `realAOp` on degree-`d` Fourier characters (`Eq. 5.8`).
  real_aop_fourier : type_of% @realAOp_fourierChar
  -- `Theorem 5.2`: `n`-independent coordinated cancellation for real noisy inputs.
  theorem_5_2 : type_of% @theorem_5_2_real_error_cancellation
  -- `Theorem 6.1`: non-homogeneous coordinated Boolean error cancellation (`(4 e)^d`).
  theorem_6_1 : type_of% @theorem_6_1_boolean_cancellation
  -- Exact trigonometric identity for the Chebyshev–Fejér kernel polynomial.
  fejer_eval_cos : type_of% @fejerPoly_eval_cos
  -- Degree bound `≤ 52 / (1 - ε)` for the odd step compression polynomial `stepCompressPoly ε`.
  step_compress_deg : type_of% @stepCompressPoly_natDegree_le
  -- Sign-preserving range compression of `stepCompressPoly ε` into `[-1, -9/10] ∪ [9/10, 1]`.
  step_compress_maps : type_of% @stepCompressPoly_maps
  -- `Theorem 6.2`: general noise-robust polynomial approximation for all `0 < ε < 1, δ > 0`.
  theorem_6_2 : type_of% @theorem_6_2_robust_bounded_poly
  -- `Theorem 1.1`: explicit `O(d + log(1/δ))` robust approximation on `([-4/3,-2/3]∪[2/3,4/3])^n`.
  theorem_1_1 : type_of% @theorem_1_1_robust_bounded_poly_one_third
  -- Two-step cubic amplification `H(H(t))` mapping `1/3` error into `1/12` error inside `[-1, 1]`.
  cubic_amp_iter2 : type_of% @cubicAmpPoly_iter2_bound
  -- Pure multiplicative `(1/3)`-error approximate-degree composition upper bound.
  approx_deg_comp_one_third : type_of% @approxDeg_compBlock_one_third_le
  -- General `(ε, η)`-error approximate-degree composition upper bound.
  approx_deg_comp_general : type_of% @approxDeg_compBlock_general_le

/-- **Grand Atlas:** Every field of `RobustApproxDegreeCompositionPackage` is verified outright. -/
theorem robust_approx_degree_composition_grand_atlas : RobustApproxDegreeCompositionPackage where
  tuple_deg_card := @card_tupleDegEq
  binomial_growth := @choose_add_mul_pow_ge_one
  tail_choose_geom := @sum_tail_choose_geom_le
  maclaurin_parity_series := @hasSum_maclaurin_parity_prod
  robust_parity_deg := @robustParityTruncPoly_totalDegree_le
  robust_parity_error := @robustParityTruncPoly_error_le
  theorem_3_2 := @theorem_3_2_robust_parity_poly
  robust_parity_one_third_exp := @robustParityPoly_one_third_cube_exp_error
  lagrange_interp := @lagrange_interp_grid
  lagrange_delta_l1 := @lagrangeDeltaPoly_l1Norm_le
  lemma_4_1 := @lemma_4_1_poly_l1_bound
  mlext_bool := @mlExt_eval_boolPM
  mlext_deg := @mlExt_totalDegree_le
  has_degree_of_mv := @hasDegreeLe_of_mvPolynomial
  mlext_cube_bound := @mlExt_cube_max_bound
  homog_part_sum := @sum_homogPart_eq
  theorem_4_2 := @theorem_4_2_homogPart_bound
  bool_aop_norm := @boolAOp_norm_le
  bool_aop_fourier := @boolAOp_fourierChar_layer
  theorem_5_1 := @theorem_5_1_boolean_error_cancellation
  real_aop_norm := @realAOp_norm_le
  real_aop_fourier := @realAOp_fourierChar
  theorem_5_2 := @theorem_5_2_real_error_cancellation
  theorem_6_1 := @theorem_6_1_boolean_cancellation
  fejer_eval_cos := @fejerPoly_eval_cos
  step_compress_deg := @stepCompressPoly_natDegree_le
  step_compress_maps := @stepCompressPoly_maps
  theorem_6_2 := @theorem_6_2_robust_bounded_poly
  theorem_1_1 := @theorem_1_1_robust_bounded_poly_one_third
  cubic_amp_iter2 := @cubicAmpPoly_iter2_bound
  approx_deg_comp_one_third := @approxDeg_compBlock_one_third_le
  approx_deg_comp_general := @approxDeg_compBlock_general_le

/-- **Cross-Field Rational Composition Bridge:** Combines Sherstov's real-analytic approximate-degree
composition upper bound (`approxDeg_compBlock_one_third_le`) with Bun–Thaler's exact `ℚ ↔ ℝ`
approximate-degree transfer (`approxDeg_rat_eq_real`) to establish the same multiplicative bound
over `ℚ`. -/
theorem approxDeg_rat_compBlock_one_third_le {m n : ℕ}
    (f : Assignment m → Bool) (g : Assignment n → Bool) :
    approxDeg ℚ (compBlock f g) (1 / 3) ≤
      102000 * approxDeg ℚ f (1 / 3) * approxDeg ℚ g (1 / 3) := by
  have h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
  have hcast : ((1 / 3 : ℚ) : ℝ) = (1 / 3 : ℝ) := by norm_num
  rw [approxDeg_rat_eq_real (compBlock f g) h13, approxDeg_rat_eq_real f h13,
    approxDeg_rat_eq_real g h13, hcast]
  exact approxDeg_compBlock_one_third_le f g

/-- **Concrete Robust Parity Instantiation (`n = 1`):** On `[-4/3, -2/3] ∪ [2/3, 4/3]`, the
explicit Maclaurin polynomial `robustParityTruncPoly 1 22` has degree at most `45` and
approximates `realSgn (∏ i : Fin 1, x i)` to strict error `< 1 / 2`. -/
theorem robust_parity_concrete_n1 :
    (robustParityTruncPoly 1 22).totalDegree ≤ 45 ∧
      ∀ x : Fin 1 → ℝ,
        (∀ i : Fin 1, x i ∈ Set.Icc (-4 / 3 : ℝ) (-2 / 3) ∪ Set.Icc (2 / 3 : ℝ) (4 / 3)) →
        |realSgn (∏ i : Fin 1, x i) - (robustParityTruncPoly 1 22).eval x| < (1 / 2 : ℝ) := by
  obtain ⟨hdeg, herr⟩ := robustParityPoly_one_third_cube_exp_error (n := 1) (le_refl 1)
  refine ⟨hdeg, fun x hx => ?_⟩
  have hlt := herr x hx
  norm_num at hlt ⊢
  exact hlt

/-- **Published Cross-Module & Peano-Free Complexity Barrier Bridges:** Connects the robust
approximate-degree composition suite with Bun–Thaler dual block composition, Sherstov's pattern
matrix lifting atlas, and the four Peano-free complexity-theoretic barriers (relativization and
algebrization, Razborov–Rudich natural proofs, `VTC⁰` circuit lower-bound unprovability, and the
`V⁰`/`VTC⁰`/`VNC¹` witnessing contrast). -/
theorem robust_approx_degree_published_bridges :
    RobustApproxDegreeCompositionPackage ∧
    type_of% @approxDeg_rat_eq_real ∧
    type_of% @dualBlockCompose_l1Norm_eq ∧
    type_of% @dualBlockCompose_pureHighDeg ∧
    type_of% @dualBlockCompose_corr_general ∧
    type_of% @dualBlockCompose_one_sided_and_corr ∧
    type_of% @PNP.PatternMatrixMethodSherstovAtlas.pattern_matrix_method_sherstov_grand_atlas ∧
    type_of% @PNP.PatternMatrixMethodSherstovAtlas.sherstov_published_bridges ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast :=
  ⟨robust_approx_degree_composition_grand_atlas,
    @approxDeg_rat_eq_real,
    @dualBlockCompose_l1Norm_eq,
    @dualBlockCompose_pureHighDeg,
    @dualBlockCompose_corr_general,
    @dualBlockCompose_one_sided_and_corr,
    @PNP.PatternMatrixMethodSherstovAtlas.pattern_matrix_method_sherstov_grand_atlas,
    @PNP.PatternMatrixMethodSherstovAtlas.sherstov_published_bridges,
    @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
    @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-- **Standalone Peano-Consistent Capstone:** Isolates the sole
`FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano` dependency outside
`RobustApproxDegreeCompositionPackage`, connecting the robust approximate-degree composition suite
with the four-barrier and escape-route synthesis (`GrandBarrierSynthesis`) and the non-extensional
three-barrier counterexample (`AlgebrizationBarrier`). -/
theorem robust_approx_degree_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    RobustApproxDegreeCompositionPackage ∧
      type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis ∧
      type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample :=
  ⟨robust_approx_degree_composition_grand_atlas,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample⟩

end PNP.RobustApproxDegreeCompositionAtlas
