/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tomon25BlockyDegeneracyCore
import PNP.Tomon25SpectralGamma2LBCore
import PNP.Tomon25CHHS23OptimalUpgradeTheorem
import PNP.CHHS23PointLineCRTProtocolCore
import PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
import PNP.HadamardSchurGamma2ApproxDegCore
import PNP.SpectralSensitivityAdv1EquivCore
import PNP.GHR25BlockyCoverNDEqAndHDkTheorem
import PNP.GHR25Gamma2AndFourierSeparationTheorem
import PNP.CommunicationComplexityClassesCore
import PNP.CommComplexityClassesBFS86Atlas
import PNP.CommunicationLandscapeGPWAtlas
import PNP.LogRankSignRankAndPartitionBarriersAtlas
import PNP.FactorizationNormVsRandomizedCommAtlas
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Factorization Norms, `C₄`-Free Zarankiewicz Bounds, and `CHHS '23` Optimal Upgrade Atlas

Master synthesis of the rescoped formalization of István Tomon,
*"Factorization norms and Zarankiewicz problems"*
(`arXiv:2502.18429v2`, `https://arxiv.org/abs/2502.18429`,
`https://doi.org/10.48550/arXiv.2502.18429`), built strictly additive (`0` Black-Boxes,
`0` Specs, `0` placeholders, `0` Mathlib imports in the Atlas) across three core modules and united
with the repository's communication-complexity, approximate-degree, constructive `Type 0` clocked
decider, and four-barrier infrastructure:

1. **Module 1 — Blocky/Thin-Blocky Decompositions & Bounded-Degree Extraction
   (`PNP.Tomon25BlockyDegeneracyCore`):**
   - Formalizes Boolean degeneracy `dgc`, submatrix min-degree characterization
     (`exists_submatrix_minDeg_ge_dgc`), edge-splitting (`exists_degenerate_edge_split`), thin
     blocky matrices (`IsThinBlockyMatrix ⊆ GHR25.IsBlockyMatrix`), thin-blocky rank `thinBl`,
     and `bl ≤ thinBl`.
   - Proves `Claim 2.1` (`γ₂(boolMat M) ≤ 2 * √(dgc M)`), `Claim 2.2` with mandatory `[TOMON25-E4]`
     repair (`dgc M ≤ 2 * thinBl M` and `thinBl M ≤ 2 * dgc M`, plus strict `< 2 * thinBl M` when
     `M ≠ 0` alongside `M = 0` refutation `tomon25_e4_zero_counterexample`), and `Lemma 3.1`.
2. **Module 2 — `Lemma 4.6`, Spectral `γ₂` Lower Bound, `Theorem 1.4`, & Rescoped `Corollary 1.3`
   (`PNP.Tomon25SpectralGamma2LBCore`):**
   - Proves Hermitian submatrix Cauchy interlacing (`cauchy_interlacing_eigenvalues₀`), Schur/trace
     duality (`‖M‖_tr ≤ √(mn) · γ₂(M)`), and **`Lemma 4.6`** (`‖M‖₄⁴ ≥ ‖M‖₂⁶ / (mn · γ₂(M)²)`)
     directly from `Matrix.IsHermitian.eigenvalues` of `M * Mᵀ` with `0` Black-Boxes.
   - Proves **`Claim 3.3`**, **`Lemma 3.2`**, **`Theorem 1.4`**
     (`√(dgc M) / 350000 ≤ γ₂(boolMat M) ≤ 2 √(dgc M)` for every `C₄`-free Boolean matrix), and
     rescoped **`Corollary 1.3`** (`(2) ↔ (3)`, `(2) → (1)`, and `C₄`-free `(1) → (3)` directly
     from `Theorem 1.4`, giving full 3-way `(1) ↔ (2) ↔ (3)` for `C₄`-free families), enforcing
     mandatory errata fixes `[TOMON25-E1]` (`54 D² s`, `1053`, `C = 2200`, `4 C = 8800`) and
     `[TOMON25-E2]` (exact prefix cutoffs `L_t = ∑_{j > t} m_j`).
3. **Module 3 — Point–Line `Theorem 1.5` & Optimal `CHHS '23` `Ω(2^{n/6})` Separations
   (`PNP.Tomon25CHHS23OptimalUpgradeTheorem`):**
   - Proves `C₄`-freeness of `PL(q, p)` (`∀ q, p`) and prime `PLZp(q, p)` (`q ≤ p`), with the
     composite counterexample `¬ IsFourCycleFree (plZpPred 4 6)`.
   - Proves **`Theorem 1.5`** for `PLZp(q, p)` (`Θ(√q)`) and `PL(q, p)` (`Θ(min(√q, p^{1/4}))`),
     enforcing `[TOMON25-E3]` (`q₀ = min q √(p/2)` + peeling `dgc(PL(q, p)) ≤ min q √p` +
     `P(10, 11)` counterexample `127 < 275`, `dgc ≤ 3`).
   - Upgrades `CHHS '23` **`Theorem 3`** from `γ₂ > 2^{n/32}` (`^32`) to optimal
     `γ₂(M_n)^6 > 2^n / 2^114` (`Ω(2^{n/6})`) while preserving `theorem3Family ∈ InCoRPcc`,
     tightening **`Corollary 6`**, **`Corollaries 7–8`** (`n < 12 (m + d) + 114`), **`CLV '19`**
     (`n < 10 d + 114`), and upgrading **`Corollary 10`** (`IIP_t(2^n)`, `t ≥ 3`) to
     `γ₂^4 > 2^n / 2^79` (`Ω(2^{n/4})`) vs. `R^{10}(IIP_t) = O(t log n)`.
4. **Excluded Scope (`[TOMON25-SCOPE]`):**
   - General `Theorem 1.2`, general non-`C₄`-free `Corollary 1.3 (1) → (3)`, general `Theorem 1.6`
     (Girão–Hunter), and Section 4 apart from `Lemma 4.6` are intentionally excluded here and left
     outside this formalization scope.

## References

- István Tomon (2025), *Factorization norms and Zarankiewicz problems*,
  `arXiv:2502.18429v2`, `https://arxiv.org/abs/2502.18429`,
  `https://doi.org/10.48550/arXiv.2502.18429`.
- Tsun-Ming Cheung, Hamed Hatami, Kaave Hosseini, and Morgan Shirley (2023),
  *Separation of the Factorization Norm and Randomized Communication Complexity*, *38th CCC*,
  LIPIcs Vol. 264, pp. 1:1–1:16.
-/

set_option autoImplicit false

namespace PNP.Tomon25FactorizationZarankiewiczAtlas

open PNP.Tomon25BlockyDegeneracyCore
open PNP.Tomon25SpectralGamma2LBCore
open PNP.Tomon25CHHS23OptimalUpgradeTheorem
open PNP.CHHS23PointLineCRTProtocolCore (PLIdx plCoord plPred plZpPred boolMat iipPred)
open PNP.CHHS23Gamma2AndEqOracleSeparationTheorem
  (theorem3Family theorem3_hasCoRPCost theorem3_in_corpcc iip2_gamma2Norm_le)
open PNP.CommunicationComplexityClassesCore (HasCoRPCost InCoRPcc)
open PNP.HadamardSchurGamma2ApproxDegCore (gamma2Norm)

/-! ## Section 1: Core Modules 1–3 Unified Packages -/

/-- **Module 1 Package (`tomon25_module1_blocky_degeneracy_core`):**
Bundles all core definitions, degeneracy/min-degree characterizations, thin-blocky/blocky bridges,
`Claim 2.1`, `[TOMON25-E4]`-repaired `Claim 2.2` + `M = 0` counterexample, and `Lemma 3.1`. -/
theorem tomon25_module1_blocky_degeneracy_core :
    (type_of% (@isFourCycleFree_submatrix.{0, 0, 0, 0})) ∧
    (type_of% (@isFourCycleFree_transpose.{0, 0})) ∧
    (type_of% (@gamma2Norm_transpose.{0, 0})) ∧
    (type_of% (@boolMat_transpose.{0, 0})) ∧
    (type_of% @dgc_le_of_isDegenerate) ∧
    (type_of% @isDegenerate_dgc) ∧
    (type_of% @dgc_transpose) ∧
    (type_of% @dgc_eq_zero_iff) ∧
    (type_of% @exists_submatrix_minDeg_ge_dgc) ∧
    (type_of% @exists_degenerate_edge_split) ∧
    (type_of% @isThinBlockyMatrix_to_isBlockyMatrix) ∧
    (type_of% @gamma2Norm_boolMat_le_one_of_isBlockyMatrix) ∧
    (type_of% @hasThinBlockyDecomp_to_hasBlockyPMDecomp) ∧
    (type_of% @isThinBlockyMatrix_of_rowDeg_le_one) ∧
    (type_of% @isThinBlockyMatrix_of_colDeg_le_one) ∧
    (type_of% @exists_hasThinBlockyDecomp_two_mul) ∧
    (type_of% @bl_le_thinBl) ∧
    (type_of% @gamma2Norm_boolMat_le_bl) ∧
    (type_of% @gamma2Norm_boolMat_le_thinBl) ∧
    (type_of% @claim2_1_gamma2_le_two_sqrt_dgc) ∧
    (type_of% @thinBlocky_subNNZ_le) ∧
    (type_of% @claim2_2_thinBl_bounds) ∧
    (type_of% @tomon25_e4_zero_counterexample) ∧
    (type_of% @lemma3_1_dense_bounded_deg_submatrix) :=
  ⟨@isFourCycleFree_submatrix.{0, 0, 0, 0},
   @isFourCycleFree_transpose.{0, 0},
   @gamma2Norm_transpose.{0, 0},
   @boolMat_transpose.{0, 0},
   @dgc_le_of_isDegenerate,
   @isDegenerate_dgc,
   @dgc_transpose,
   @dgc_eq_zero_iff,
   @exists_submatrix_minDeg_ge_dgc,
   @exists_degenerate_edge_split,
   @isThinBlockyMatrix_to_isBlockyMatrix,
   @gamma2Norm_boolMat_le_one_of_isBlockyMatrix,
   @hasThinBlockyDecomp_to_hasBlockyPMDecomp,
   @isThinBlockyMatrix_of_rowDeg_le_one,
   @isThinBlockyMatrix_of_colDeg_le_one,
   @exists_hasThinBlockyDecomp_two_mul,
   @bl_le_thinBl,
   @gamma2Norm_boolMat_le_bl,
   @gamma2Norm_boolMat_le_thinBl,
   @claim2_1_gamma2_le_two_sqrt_dgc,
   @thinBlocky_subNNZ_le,
   @claim2_2_thinBl_bounds,
   @tomon25_e4_zero_counterexample,
   @lemma3_1_dense_bounded_deg_submatrix⟩

/-- **Module 2 Package (`tomon25_module2_spectral_gamma2_core`):**
Bundles Cauchy interlacing, Schur/trace-norm duality, `0`-BB **`Lemma 4.6`** fourth-moment trace
bound, `[TOMON25-E1]` (`C = 2200`, `1053`), `Claim 3.3`, `[TOMON25-E2]` prefix cutoffs `L_t`,
`Lemma 3.2`, **`Theorem 1.4`**, and rescoped **`Corollary 1.3`** for `C₄`-free families. -/
theorem tomon25_module2_spectral_gamma2_core :
    (type_of% (@isHermitian_submatrix_symm.{0, 0})) ∧
    (type_of% (@cauchy_interlacing_card_ge.{0})) ∧
    (type_of% (@cauchy_interlacing_eigenvalues₀.{0})) ∧
    (type_of% (@sum_sqrt_mul_transpose_eigenvalues_hadamard_le_gamma2Norm.{0, 0})) ∧
    (type_of% (@sum_sqrt_mul_transpose_eigenvalues_le_sqrt_mul_gamma2Norm.{0, 0})) ∧
    (type_of% (@sum_eigenvalues_mul_transpose_eq_frobNormSq.{0, 0})) ∧
    (type_of% (@sum_sq_eigenvalues_mul_transpose_eq_fourthMoment.{0, 0})) ∧
    (type_of% (@fourthMoment_eq_sum_sq_gram.{0, 0})) ∧
    (type_of% (@lemma4_6_fourth_moment_trace_lb.{0, 0})) ∧
    (type_of% @tomon25_e1_c2000_vs_c2200_check) ∧
    (type_of% @claim3_3_bucket_eigenvalue_count) ∧
    (type_of% @tomon25_e2_prefix_cutoff_sum_le) ∧
    (type_of% @lemma3_2_c4free_subAvgDeg_gamma2_lb) ∧
    (type_of% @lemma3_2_c4free_avgDeg_gamma2_lb) ∧
    (type_of% @thm1_4_c4free_gamma2_theta_sqrt_dgc) ∧
    (type_of% (@cor1_3_rescoped_thinBl_iff_dgc.{0})) ∧
    (type_of% (@cor1_3_rescoped_thinBl_imp_gamma2.{0})) ∧
    (type_of% (@cor1_3_c4free_gamma2_imp_dgc.{0})) ∧
    (type_of% (@cor1_3_c4free_three_way_equiv.{0})) :=
  ⟨@isHermitian_submatrix_symm.{0, 0},
   @cauchy_interlacing_card_ge.{0},
   @cauchy_interlacing_eigenvalues₀.{0},
   @sum_sqrt_mul_transpose_eigenvalues_hadamard_le_gamma2Norm.{0, 0},
   @sum_sqrt_mul_transpose_eigenvalues_le_sqrt_mul_gamma2Norm.{0, 0},
   @sum_eigenvalues_mul_transpose_eq_frobNormSq.{0, 0},
   @sum_sq_eigenvalues_mul_transpose_eq_fourthMoment.{0, 0},
   @fourthMoment_eq_sum_sq_gram.{0, 0},
   @lemma4_6_fourth_moment_trace_lb.{0, 0},
   @tomon25_e1_c2000_vs_c2200_check,
   @claim3_3_bucket_eigenvalue_count,
   @tomon25_e2_prefix_cutoff_sum_le,
   @lemma3_2_c4free_subAvgDeg_gamma2_lb,
   @lemma3_2_c4free_avgDeg_gamma2_lb,
   @thm1_4_c4free_gamma2_theta_sqrt_dgc,
   @cor1_3_rescoped_thinBl_iff_dgc.{0},
   @cor1_3_rescoped_thinBl_imp_gamma2.{0},
   @cor1_3_c4free_gamma2_imp_dgc.{0},
   @cor1_3_c4free_three_way_equiv.{0}⟩

/-- **Module 3 Package (`tomon25_module3_chhs23_upgrade_core`):**
Bundles `PL`/`PLZp` `C₄`-freeness (`plZpPred 4 6` negative control), `[TOMON25-E3]` `P(10, 11)`
witness and peeling degeneracy bound, **`Theorem 1.5`** (`PLZp` and `PL`), and the optimal
`Ω(2^{n/6})` **`Theorem 3`** + **`Corollaries 6–8, CLV '19, 10`** upgrades over `CHHS '23`. -/
theorem tomon25_module3_chhs23_upgrade_core :
    (type_of% @plPred_isFourCycleFree) ∧
    (type_of% @plZpPred_isFourCycleFree) ∧
    (type_of% @tomon25_plZp_composite_not_c4free) ∧
    (type_of% @plZpPred_rowDeg) ∧
    (type_of% @plZpPred_colDeg) ∧
    (type_of% @plZpPred_dgc_eq) ∧
    (type_of% @plPred_rowDeg_le) ∧
    (type_of% @plPred_dgc_le_min_sqrt) ∧
    (type_of% @plPred_boolNNZ_eq_sum) ∧
    (type_of% @plPred_boolNNZ_ge_half) ∧
    (type_of% @tomon25_e3_p10_11_witness) ∧
    (type_of% @plPred_gamma2Norm_half_lb) ∧
    (type_of% @thm1_5_plZp_optimal_gamma2) ∧
    (type_of% @thm1_5_pl_optimal_gamma2) ∧
    (type_of% @theorem3_gamma2Norm_pow6_gt) ∧
    (type_of% @corollary6_approxGamma2_poly_vs_gamma2_exp_optimal) ∧
    (type_of% @corollaries7_8_upeq_linear_lb_optimal) ∧
    (type_of% @corollary_clv19_deq_linear_lb_optimal) ∧
    (type_of% @corollary10_iip_ge3_separation_optimal) :=
  ⟨@plPred_isFourCycleFree,
   @plZpPred_isFourCycleFree,
   @tomon25_plZp_composite_not_c4free,
   @plZpPred_rowDeg,
   @plZpPred_colDeg,
   @plZpPred_dgc_eq,
   @plPred_rowDeg_le,
   @plPred_dgc_le_min_sqrt,
   @plPred_boolNNZ_eq_sum,
   @plPred_boolNNZ_ge_half,
   @tomon25_e3_p10_11_witness,
   @plPred_gamma2Norm_half_lb,
   @thm1_5_plZp_optimal_gamma2,
   @thm1_5_pl_optimal_gamma2,
   @theorem3_gamma2Norm_pow6_gt,
   @corollary6_approxGamma2_poly_vs_gamma2_exp_optimal,
   @corollaries7_8_upeq_linear_lb_optimal,
   @corollary_clv19_deq_linear_lb_optimal,
   @corollary10_iip_ge3_separation_optimal⟩

/-! ## Section 2: Flat Headline Separations & Published Cross-Module Bridges -/

/-- **Flat Headline Summary (`tomon25_headline_separations`):**
Explicit flat projection of the core Tomon `'25` theorems and `CHHS '23` exponent upgrades:
1. **`Theorem 1.4` & `Claim 2.1` (`C₄`-free `γ₂ = Θ(√dgc)`):**
   `√(dgc M) / 350000 ≤ γ₂(boolMat M) ≤ 2 √(dgc M)`;
2. **Rescoped `Corollary 1.3` (`C₄`-free `(1) ↔ (2) ↔ (3)`):**
   uniform boundedness of `γ₂`, `thinBl`, and `dgc` coincide on any `C₄`-free family;
3. **`Theorem 1.5` (`PLZp` & `PL`):** tight `Θ(√q)` for prime `PLZp(q, p)` (`1 ≤ q ≤ p`) and
   `Θ(min(√q, p^{1/4}))` for `PL(q, p)` (`1 ≤ q`, `2 ≤ p`);
4. **Upgraded `CHHS '23` `Theorem 3` & `Corollaries 6–8, 10`:**
   `theorem3Family ∈ InCoRPcc` while `γ₂(theorem3Family.fn n)^6 > 2^n / 2^114` (`n ≥ 133`),
   `γ̃₂^{1/3} ≤ poly(n)`, `UP^{eq}` `n < 12 (m + d) + 114`, `D^{eq}` `n < 10 d + 114`, and
   `IIP_t(2^n)` (`t ≥ 3, n ≥ 4`) satisfies `γ₂^4 > 2^n / 2^79` vs. `IIP_2`: `γ₂ ≤ 27`, `D^{eq} ≤ 3`. -/
theorem tomon25_headline_separations :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → Bool},
      IsFourCycleFree M →
      Real.sqrt (dgc M : ℝ) / 350000 ≤ gamma2Norm (boolMat M) ∧
        gamma2Norm (boolMat M) ≤ 2 * Real.sqrt (dgc M : ℝ)) ∧
    (∀ {ι : Type} (Fam : ι → BoolMatrixInst),
      (∀ i : ι, IsFourCycleFree (Fam i).mat) →
      ((∃ γ : ℝ, ∀ i : ι, gamma2Norm (boolMat (Fam i).mat) ≤ γ) ↔
        (∃ b : ℕ, ∀ i : ι, thinBl (Fam i).mat ≤ b)) ∧
      ((∃ b : ℕ, ∀ i : ι, thinBl (Fam i).mat ≤ b) ↔
        (∃ d : ℕ, ∀ i : ι, dgc (Fam i).mat ≤ d))) ∧
    ((∀ {q p : ℕ}, p.Prime → 1 ≤ q → q ≤ p →
      Real.sqrt q / 350000 ≤ gamma2Norm (boolMat (plZpPred q p)) ∧
        gamma2Norm (boolMat (plZpPred q p)) ≤ 2 * Real.sqrt q) ∧
     (∀ {q p : ℕ}, 1 ≤ q → 2 ≤ p →
      min (Real.sqrt q) (Real.sqrt (Real.sqrt p)) / 1000000 ≤ gamma2Norm (boolMat (plPred q p)) ∧
        gamma2Norm (boolMat (plPred q p)) ≤ 2 * min (Real.sqrt q) (Real.sqrt (Real.sqrt p)))) ∧
    (InCoRPcc theorem3Family ∧
      (∀ {n : ℕ}, 133 ≤ n →
        gamma2Norm (boolMat (theorem3Family.fn n)) ^ 6 > (2 : ℝ) ^ n / (2 : ℝ) ^ 114) ∧
      (∀ {n m d : ℕ}, 133 ≤ n →
        PNP.CHHS23PointLineCRTProtocolCore.HasUPeqCost (theorem3Family.fn n) m d →
        n < 12 * (m + d) + 114) ∧
      (∀ {n d : ℕ}, 133 ≤ n →
        PNP.CHHS23PointLineCRTProtocolCore.HasDeqCost (theorem3Family.fn n) d →
        n < 10 * d + 114) ∧
      (∀ m : ℕ, PNP.CHHS23PointLineCRTProtocolCore.HasDeqCost (iipPred 2 m) 3 ∧
        gamma2Norm (boolMat (iipPred 2 m)) ≤ 27) ∧
      (∀ {t n : ℕ}, 3 ≤ t → 4 ≤ n →
        gamma2Norm (boolMat (iipPred t (2 ^ n))) ^ 4 > (2 : ℝ) ^ n / (2 : ℝ) ^ 79 ∧
        HasCoRPCost (iipPred t (2 ^ n))
          ((t + 1) * PNP.CHHS23PointLineCRTProtocolCore.crtPrimeBits
            (Nat.log 2 (t * (2 ^ n) ^ 2 + 1) + 1) + 1))) :=
  ⟨fun hc4 => thm1_4_c4free_gamma2_theta_sqrt_dgc hc4,
   fun Fam hc4 => cor1_3_c4free_three_way_equiv Fam hc4,
   ⟨fun hp hq hqp => thm1_5_plZp_optimal_gamma2 hp hq hqp,
    fun hq hp => thm1_5_pl_optimal_gamma2 hq hp⟩,
   ⟨theorem3_in_corpcc,
    fun hn => theorem3_gamma2Norm_pow6_gt hn,
    fun hn hup => corollaries7_8_upeq_linear_lb_optimal hn hup,
    fun hn hdeq => corollary_clv19_deq_linear_lb_optimal hn hdeq,
    fun m => ⟨PNP.CHHS23PointLineCRTProtocolCore.iip2_deq_le_three m, iip2_gamma2Norm_le m⟩,
    fun ht hn => ⟨(corollary10_iip_ge3_separation_optimal ht hn).1,
      (corollary10_iip_ge3_separation_optimal ht hn).2.2⟩⟩⟩

/-- **Published Cross-Module Anchors Bridge (`tomon25_cross_module_anchors_bridge`):**
Connects the Tomon `'25` formalization directly to the live `CHHS '23`, `GHR '25`, `BFS '86`,
`GPW '18`, log-rank/sign-rank, and `ABKRT '21` spectral-sensitivity/approximate-degree atlases. -/
theorem tomon25_cross_module_anchors_bridge :
    (type_of% @PNP.FactorizationNormVsRandomizedCommAtlas.factorization_norm_vs_rand_comm_peano_free_master_atlas) ∧
    (type_of% @PNP.FactorizationNormVsRandomizedCommAtlas.chhs23_flagship_separations_headline) ∧
    (type_of% @PNP.CommComplexityClassesBFS86Atlas.comm_complexity_classes_bfs86_atlas) ∧
    (type_of% @PNP.CommComplexityClassesBFS86Atlas.comm_complexity_classes_bfs86_headline) ∧
    (type_of% @PNP.CommunicationComplexityClassesCore.bfs_inclusion_chain) ∧
    (type_of% @PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas) ∧
    (type_of% @PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_and_partition_barriers_atlas) ∧
    (type_of% @PNP.GHR25BlockyCoverNDEqAndHDkTheorem.thm12_bpp0_not_subset_npeq) ∧
    (type_of% @PNP.GHR25BlockyCoverNDEqAndHDkTheorem.cor5_rankOne_not_in_PHDkcc) ∧
    (type_of% @PNP.GHR25Gamma2AndFourierSeparationTheorem.thm4_bpp0_not_subset_peq) ∧
    (type_of% @PNP.GHR25Gamma2AndFourierSeparationTheorem.cor19_rankOne_pdt_size_exp_lb) ∧
    (type_of% (@PNP.HadamardSchurGamma2ApproxDegCore.matOpNorm_hadamardProd_le_gamma2Norm.{0, 0})) ∧
    (type_of% @PNP.HadamardSchurGamma2ApproxDegCore.abkrt21_thm18_one_third) ∧
    (type_of% @PNP.HadamardSchurGamma2ApproxDegCore.abkrt21_thm10_lambda_le_deg) ∧
    (type_of% @PNP.SpectralSensitivityAdv1EquivCore.abkrt21_thm28_spectral_adv1_equiv) :=
  ⟨@PNP.FactorizationNormVsRandomizedCommAtlas.factorization_norm_vs_rand_comm_peano_free_master_atlas,
   @PNP.FactorizationNormVsRandomizedCommAtlas.chhs23_flagship_separations_headline,
   @PNP.CommComplexityClassesBFS86Atlas.comm_complexity_classes_bfs86_atlas,
   @PNP.CommComplexityClassesBFS86Atlas.comm_complexity_classes_bfs86_headline,
   @PNP.CommunicationComplexityClassesCore.bfs_inclusion_chain,
   @PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas,
   @PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_and_partition_barriers_atlas,
   @PNP.GHR25BlockyCoverNDEqAndHDkTheorem.thm12_bpp0_not_subset_npeq,
   @PNP.GHR25BlockyCoverNDEqAndHDkTheorem.cor5_rankOne_not_in_PHDkcc,
   @PNP.GHR25Gamma2AndFourierSeparationTheorem.thm4_bpp0_not_subset_peq,
   @PNP.GHR25Gamma2AndFourierSeparationTheorem.cor19_rankOne_pdt_size_exp_lb,
   @PNP.HadamardSchurGamma2ApproxDegCore.matOpNorm_hadamardProd_le_gamma2Norm.{0, 0},
   @PNP.HadamardSchurGamma2ApproxDegCore.abkrt21_thm18_one_third,
   @PNP.HadamardSchurGamma2ApproxDegCore.abkrt21_thm10_lambda_le_deg,
   @PNP.SpectralSensitivityAdv1EquivCore.abkrt21_thm28_spectral_adv1_equiv⟩

/-! ## Section 3: Constructive `Type 0` Clocked Deciders & `decide` Errata Witnesses -/

section Type0AndBarriers

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]
          cases wordBitBool idx w <;> rfl

private def pl22LeafBool (acc : Nat) : Bool :=
  let x : Nat := (acc / 8) % 2 + 1
  let x' : Nat := (acc / 4) % 2
  let y : Nat := (acc / 2) % 2 + 1
  let y' : Nat := acc % 2
  decide (x * y + x' = y')

private def plZp22LeafBool (acc : Nat) : Bool :=
  let x : Nat := (acc / 8) % 2 + 1
  let x' : Nat := (acc / 4) % 2
  let y : Nat := (acc / 2) % 2 + 1
  let y' : Nat := acc % 2
  decide ((x * y + x') % 2 = y' % 2)

/-- Constructive `Type 0` Boolean decider on `Word` evaluating `PL(2, 2)` on encoded 4-bit inputs
`[x₀, x₁, y₀, y₁]`, where `(x₀, x₁) ↦ ((x₀ ? 1 : 0) + 1, x₁ ? 1 : 0)` and
`(y₀, y₁) ↦ ((y₀ ? 1 : 0) + 1, y₁ ? 1 : 0)`. -/
def pl22BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval pl22LeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` evaluating `PLZp(2, 2)` on encoded 4-bit inputs
`[x₀, x₁, y₀, y₁]`. -/
def plZp22BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval plZp22LeafBool 0 4 0 w

/-- Concrete embedding of two bits into `PLIdx 2 2 = Fin 2 × Fin 2`. -/
def wordBitsToPL2Idx (b₀ b₁ : Bool) : PLIdx 2 2 :=
  (⟨if b₀ then 1 else 0, by cases b₀ <;> decide⟩,
   ⟨if b₁ then 1 else 0, by cases b₁ <;> decide⟩)

private def bool4All : List (Bool × Bool × Bool × Bool) :=
  ([false, true] : List Bool).flatMap fun x₀ =>
    ([false, true] : List Bool).flatMap fun x₁ =>
      ([false, true] : List Bool).flatMap fun y₀ =>
        ([false, true] : List Bool).map fun y₁ => (x₀, x₁, y₀, y₁)

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for both
`pl22BitWord` and `plZp22BitWord` (zero `OracleRAM`). -/
theorem tomon25_type0_deciders_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [pl22BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [pl22BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [pl22BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [plZp22BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [plZp22BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [plZp22BitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [pl22BitWord w]) :=
    core_bitTreeEval pl22LeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [plZp22BitWord w]) :=
    core_bitTreeEval plZp22LeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- Kernel-checked `decide` witnesses spanning `Type 0` agreement and `[TOMON25-E1..E4]`:
1. Exact pointwise agreement of `pl22BitWord` and `plZp22BitWord` with `plPred 2 2` and
   `plZpPred 2 2` across all `16` 4-bit inputs;
2. Incidence density contrast on `[4] × [4]`: `PL(2, 2)` has `1` one-entry vs. `PLZp(2, 2)` having `8`;
3. `[TOMON25-E1]` pure integer arithmetic verification (`81 + 18 * 54 = 1053`, `2000 < 2 * 1053`,
   `2 * 1053 ≤ 2200`, `4 * (2200 - 1053 - 550) ≥ 2200`, `4 * 2200 = 8800`);
4. `[TOMON25-E3]` `P(10, 11)` counterexample (`127 < 275`), `PLZp(4, 6)` composite `C₄` witness, and
   `[TOMON25-E4]` `1 × 1` zero-matrix counterexample. -/
theorem tomon25_type0_and_decide_errata_witnesses :
    (∀ x₀ x₁ y₀ y₁ : Bool,
      pl22BitWord [x₀, x₁, y₀, y₁] =
        plPred 2 2 (wordBitsToPL2Idx x₀ x₁) (wordBitsToPL2Idx y₀ y₁)) ∧
    (∀ x₀ x₁ y₀ y₁ : Bool,
      plZp22BitWord [x₀, x₁, y₀, y₁] =
        plZpPred 2 2 (wordBitsToPL2Idx x₀ x₁) (wordBitsToPL2Idx y₀ y₁)) ∧
    ((bool4All.filter (fun p => pl22BitWord [p.1, p.2.1, p.2.2.1, p.2.2.2])).length = 1 ∧
     (bool4All.filter (fun p => plZp22BitWord [p.1, p.2.1, p.2.2.1, p.2.2.2])).length = 8) ∧
    (81 + 18 * 54 = 1053 ∧ 2000 < 2 * 1053 ∧ 2 * 1053 ≤ 2200 ∧
     4 * (2200 - 1053 - 550) ≥ 2200 ∧ 4 * 2200 = 8800) ∧
    (plZpPred 4 6 (⟨1, by decide⟩, ⟨2, by decide⟩) (⟨0, by decide⟩, ⟨4, by decide⟩) = true ∧
     plZpPred 4 6 (⟨1, by decide⟩, ⟨2, by decide⟩) (⟨3, by decide⟩, ⟨4, by decide⟩) = true ∧
     plZpPred 4 6 (⟨3, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨4, by decide⟩) = true ∧
     plZpPred 4 6 (⟨3, by decide⟩, ⟨0, by decide⟩) (⟨3, by decide⟩, ⟨4, by decide⟩) = true) ∧
    (boolNNZ (plPred 10 11) = 127 ∧ boolNNZ (plPred 10 11) < 10 ^ 2 * 11 / 4) ∧
    (let M₀ : Fin 1 → Fin 1 → Bool := fun _ _ => false
     dgc M₀ = 0 ∧ thinBl M₀ = 0 ∧ ¬ (dgc M₀ < 2 * thinBl M₀)) := by
  refine ⟨fun x₀ x₁ y₀ y₁ => ?_, fun x₀ x₁ y₀ y₁ => ?_,
    ⟨by decide, by decide⟩, by decide,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨tomon25_e3_p10_11_witness.1, tomon25_e3_p10_11_witness.2.1⟩,
    ⟨tomon25_e4_zero_counterexample.1, tomon25_e4_zero_counterexample.2.1,
     tomon25_e4_zero_counterexample.2.2.1⟩⟩
  · cases x₀ <;> cases x₁ <;> cases y₀ <;> cases y₁ <;> decide
  · cases x₀ <;> cases x₁ <;> cases y₀ <;> cases y₁ <;> decide

/-! ## Section 4: Peano-Free Four-Barrier Fence, Master Atlas, & Isolated Capstone -/

/-- **Peano-Free Four-Barrier Fence & `Type 0` Lattice Bridge
(`tomon25_four_barriers_and_type0_peano_free`):**
Couples the constructive `Type 0` deciders and `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`
with relativization/algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs
(`NaturalProofsBarrier`), Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability
(`PichVTC0AndVNC1Unprovability`), and choice-free constructive separations
(`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`), with zero
`Peano` consistency assumptions. -/
theorem tomon25_four_barriers_and_type0_peano_free :
    (type_of% @tomon25_type0_deciders_clocked_polytime) ∧
    (type_of% @tomon25_type0_and_decide_errata_witnesses) ∧
    (type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@tomon25_type0_deciders_clocked_polytime,
   @tomon25_type0_and_decide_errata_witnesses,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-- Master **Tomon (`arXiv:2502.18429v2`) Factorization Norms, Zarankiewicz Bounds, & `CHHS '23`
Upgrade Package** uniting Modules 1–3, flat headline separations, published cross-module anchors,
`Type 0` clocked `BMPolyTimeFn` deciders + `decide` errata witnesses, and the Peano-free
four-barrier fence. -/
structure Tomon25FactorizationZarankiewiczPackage : Prop where
  -- Module 1 (`Claims 2.1–2.2`, `[TOMON25-E4]`, `Lemma 3.1`, thin-blocky/degeneracy equivalence).
  module1BlockyDegeneracy : type_of% @tomon25_module1_blocky_degeneracy_core
  -- Module 2 (`Lemma 4.6`, `[TOMON25-E1..E2]`, `Claim 3.3`, `Lemma 3.2`, `Thm 1.4`, `Cor 1.3`).
  module2SpectralGamma2 : type_of% @tomon25_module2_spectral_gamma2_core
  -- Module 3 (`Thm 1.5`, `[TOMON25-E3]`, `CHHS '23` `Ω(2^{n/6})` & `IIP_t` `Ω(2^{n/4})` upgrades).
  module3CHHS23Upgrade : type_of% @tomon25_module3_chhs23_upgrade_core
  -- Flat headline separations (`Theorem 1.4`, `Corollary 1.3`, `Theorem 1.5`, `CHHS '23`).
  headline : type_of% @tomon25_headline_separations
  -- Published anchors (`CHHS '23`, `BFS '86`, `GPW '18`, `GHR '25`, `ABKRT '21`).
  crossModuleAnchors : type_of% @tomon25_cross_module_anchors_bridge
  -- Constructive `Type 0` clocked deciders, `decide` witnesses, and Peano-free 4-barrier fence.
  type0AndBarriersPeanoFree : type_of% @tomon25_four_barriers_and_type0_peano_free

/-- **Peano-Free Master Atlas (`tomon25_factorization_zarankiewicz_peano_free_atlas`):**
Constructive witness of `Tomon25FactorizationZarankiewiczPackage` over standard Lean foundations
with zero Peano consistency assumption. -/
theorem tomon25_factorization_zarankiewicz_peano_free_atlas :
    Tomon25FactorizationZarankiewiczPackage where
  module1BlockyDegeneracy := tomon25_module1_blocky_degeneracy_core
  module2SpectralGamma2 := tomon25_module2_spectral_gamma2_core
  module3CHHS23Upgrade := tomon25_module3_chhs23_upgrade_core
  headline := tomon25_headline_separations
  crossModuleAnchors := tomon25_cross_module_anchors_bridge
  type0AndBarriersPeanoFree := tomon25_four_barriers_and_type0_peano_free

/-- **Isolated Peano-Consistent Grand Capstone
(`tomon25_factorization_zarankiewicz_grand_capstone`):**
The **sole** theorem in the Tomon `'25` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`Tomon25FactorizationZarankiewiczPackage` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem tomon25_factorization_zarankiewicz_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Tomon25FactorizationZarankiewiczPackage ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨tomon25_factorization_zarankiewicz_peano_free_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Tomon25FactorizationZarankiewiczAtlas
