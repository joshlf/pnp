/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SherstovApproxDegreeDualCore
import PNP.SherstovPatternMatrixSpectrumCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.CriticalBlockSensitivityAtlas
import PNP.Depth3TC0AndPRFFrontier

/-!
# Atlas: The Pattern Matrix Method (Sherstov)

This atlas unifies the four-module formalization of Alexander A. Sherstov,
*"The Pattern Matrix Method"*, *SIAM Journal on Computing* 40(6):1969–2000 (2011),
`doi:10.1137/080733644` (preliminary version in *STOC 2008*, pp. 85–94,
`doi:10.1145/1374376.1374392`), verified unconditionally in Lean 4 using only the standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.SherstovApproxDegreeDualCore`: Boolean Fourier expansion, Parseval and Plancherel
   identities, exact equivalence between degree-`≤ d` multilinear polynomials and Fourier support
   at most `d`, Hahn–Banach LP strong duality characterizations for both approximate degree
   `deg_ε(f)` (`approxDeg_gt_iff_exists_dual`) and threshold degree `deg_±(f)`
   (`thresholdDeg_gt_iff_exists_dual`), constant-factor error amplification
   `approxDeg_two_thirds_le_81_mul_one_third`, Markov Brothers' inequality `markov_deriv_bound`,
   symmetrization, and concrete dual witnesses and lower bounds for `OR_n`, `AND_n`, `PARITY_n`,
   and the Minsky–Papert depth-2 DNF `OR_m ∘ AND_{4m^2}`.
2. `PNP.SherstovPatternMatrixSpectrumCore`: the pattern matrix operator
   `patternMatrix n t φ` (`PM(n * t, n, φ)`) via block-selector extraction `pmExtract`, exact
   block-orthogonal Gram eigendecomposition `patternMatrix_gram_decomp`, explicit eigenvectors
   `pmEigenvec`, exact operator-norm upper bound and attainment (`patternMatrix_spectralNorm_le`,
   `patternMatrix_spectralNorm_attained`), Parseval Frobenius identity, and the dual spectral
   bound `patternMatrix_dual_spectral_bound`.
3. `PNP.SherstovDiscrepancyAndCommLB`: the generalized discrepancy method for randomized
   communication, approximate rank (`rank_le_iff_exists_mul`,
   `approxRank_generalized_discrepancy_lb`), monochromatic partition number, 55-fold independent
   majority amplification (`randProtocol_majority_amp`), private-coin `PP^{cc}` and Paturi–Simon
   (`paturi_simon_signRank_le_two_pow_pp`), Forster's isotropic balancing theorem
   (`forster_subspace_balancing`) proved cleanly via spectral ordering, compact orthonormal limits,
   and exponent majorization, generalized smooth Forster sign-rank lower bounds
   (`generalized_forster_signRank_lb`), smooth threshold-degree pattern matrix lifting
   (`sherstov_patternMatrix_smooth_signRank_and_pp_lb`), and unconditional lower bounds for
   lifted `OR_n`, `AND_n`, and `PARITY_n`.
4. `PNP.PatternMatrixMethodSherstovAtlas` (this module): packages the full theorem suite into
   `PatternMatrixMethodSherstovAtlasPackage`, bridges to published lifting and circuit-barrier
   modules (`sherstov_published_bridges`), and provides concrete numeric instantiations.

## Honest Scope Notes

- **Unconditional verification:** Every theorem in this 4-module development is verified
  outright against `propext`, `Classical.choice`, and `Quot.sound` only, with no unproved
  axioms or placeholders.
- **Public-coin vs. private-coin `PP^{cc}`:** The unbounded-error communication model
  `PrivRandProtocol` / `PrivComputesPP` and Paturi–Simon bound
  (`paturi_simon_signRank_le_two_pow_pp`, `rank_±((-1)^F) ≤ 2^{P.cost}`) are formulated with
  independent private random seeds (`SeedA`, `SeedB`). Relating public-coin `PP^{cc}` to
  private-coin `PP^{cc}` up to additive `O(log n)` bits (Newman's simulation) is standard and
  outside this four-module chain.
- **Smooth threshold-degree duals:** `sherstov_patternMatrix_smooth_signRank_and_pp_lb`
  requires an explicit `(Z_bad, η, ρ)`-smooth threshold dual witness (`η / 2^n ≤ |ψ z|` off an
  exceptional set `Z_bad` of size at most `ρ · 2^n`), instantiated unconditionally on `PARITY_n`
  via the flat dual `parityDual n` (`η = 1, ρ = 0, Z_bad = ∅`). Extracting explicit smooth
  duals for `OR_m ∘ AND_{4m^2}` beyond Hahn–Banach existence (`minskyPapert_exists_thresholdDual`)
  is left modular via that smoothness interface.
- **Polynomial lifting scope:** This development formalizes pattern-matrix lifting (`PM(n * t, n, f)`)
  for approximate rank, deterministic communication/partition number, `1/3`-error randomized
  communication, and smooth sign-rank / `PP^{cc}`; query-to-communication lifting for `AND`-OR
  `XOR` gadgets beyond block-selection pattern matrices is outside scope here.
-/

namespace PNP.PatternMatrixMethodSherstovAtlas

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol MonoRectPartition)
open PNP.GoosPitassiCBSLiftingEngine (RandProtocol)
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovPatternMatrixSpectrumCore
open PNP.SherstovDiscrepancyAndCommLB

/-- Master theorem bundle for Alexander A. Sherstov's Pattern Matrix Method across Boolean Fourier
duality, pattern-matrix spectral bounds, generalized discrepancy, randomized amplification,
Forster balancing, smooth sign-rank / `PP^{cc}`, and concrete separations for `OR_n`, `AND_n`,
and `PARITY_n`. -/
structure PatternMatrixMethodSherstovAtlasPackage : Prop where
  -- Boolean Fourier inversion formula.
  fourier_inversion : type_of% @fourier_expansion
  -- Parseval identity for real functions on the Boolean hypercube.
  parseval : type_of% @parseval_identity
  -- Characterization of degree-`≤ d` polynomials via vanishing high-degree Fourier coefficients.
  poly_equiv_fourier : type_of% @mem_polySubmodule_iff_fourier
  -- Characterization of degree-`≤ d` polynomials via multilinear `{0, 1}` monomial sums.
  poly_equiv_mlSum : type_of% @mem_polySubmodule_iff_mlSum
  -- Exact LP strong duality for approximate degree `deg_ε(f) > d`.
  approx_deg_duality : type_of% @approxDeg_gt_iff_exists_dual
  -- Exact LP strong duality for threshold degree `deg_±(f) > d`.
  threshold_deg_duality : type_of% @thresholdDeg_gt_iff_exists_dual
  -- Constant-factor error amplification `deg_{1/3}(f) ≤ 81 · deg_{2/3}(f)`.
  approx_deg_amp_81 : type_of% @approxDeg_two_thirds_le_81_mul_one_third
  -- Markov Brothers' derivative inequality `|P'(x)| ≤ 2 d^2 M` on `[-1, 1]`.
  markov_ineq : type_of% @markov_deriv_bound
  -- Single-symmetrization theorem collapsing multivariate polynomials to univariate degree `≤ d`.
  single_symm : type_of% @single_symmetrize_exists
  -- Block-symmetrization theorem for `m`-block functions.
  block_symm : type_of% @block_symmetrize_univariate_exists
  -- Nisan–Szegedy `Ω(√n)` approximate-degree lower bound for `OR_n`.
  or_approx_deg_lb : type_of% @or_not_hasApproxDegLe_of_eight_sq_lt
  -- Dual polynomial witness existence for `OR_n`.
  or_dual_witness : type_of% @or_exists_approxDual
  -- Nisan–Szegedy `Ω(√n)` approximate-degree lower bound for `AND_n`.
  and_approx_deg_lb : type_of% @and_not_hasApproxDegLe_of_eight_sq_lt
  -- Exact `PARITY_n` approximate-degree and threshold-degree lower bounds.
  parity_deg_lb : type_of% @parity_deg_exact_lb
  -- Smooth flat dual specification `parityDual` for `PARITY_n`.
  parity_dual_spec : type_of% @parityDual_spec
  -- Minsky–Papert `Ω(N^{1/3})` threshold-degree lower bound for `OR_m ∘ AND_{4m^2}`.
  minsky_papert_threshold_deg_lb : type_of% @minskyPapert_thresholdDeg_lb
  -- Threshold-degree dual polynomial witness existence for Minsky–Papert.
  minsky_papert_dual_witness : type_of% @minskyPapert_exists_thresholdDual
  -- Exact Walsh decomposition of pattern matrices `PM(n * t, n, φ)`.
  pm_walsh_decomp : type_of% @patternMatrix_eq_sum_walsh
  -- Exact orthogonal Gram eigendecomposition of pattern matrices.
  pm_gram_decomp : type_of% @patternMatrix_gram_decomp
  -- Sherstov spectral-norm upper bound for pattern matrices.
  pm_spectral_norm_le : type_of% @patternMatrix_spectralNorm_le
  -- Tight attainment of Sherstov's spectral norm via `pmEigenvec`.
  pm_spectral_norm_attained : type_of% @patternMatrix_spectralNorm_attained
  -- Exact Parseval Frobenius norm squared identity for pattern matrices.
  pm_frobenius_sq : type_of% @patternMatrix_frobenius_sq
  -- Exact `ℓ₁`, lifted correlation, and spectral bound for `pmDualMatrix`.
  pm_dual_spectral_bound : type_of% @patternMatrix_dual_spectral_bound
  -- Weighted discrepancy correlation bound for Boolean rectangles.
  corr_le_weighted_bound : type_of% @corr_le_weighted
  -- Monochromatic rectangle partition correlation bound.
  mono_rect_partition_corr : type_of% @monoRectPartition_weighted_corr_le
  -- Generalized discrepancy lower bound for public-coin randomized communication.
  rand_comm_generalized_disc : type_of% @randComm_generalized_discrepancy_lb
  -- 55-fold independent majority amplification (`1/3 → 2/15`) for randomized protocols.
  rand_majority_amp_55 : type_of% @randProtocol_majority_amp
  -- Rank factorization equivalence `M.rank ≤ r ↔ M = A * B`.
  rank_factorization_iff : type_of% @rank_le_iff_exists_mul
  -- Spectral discrepancy lower bound for approximate rank.
  approx_rank_generalized_disc : type_of% @approxRank_generalized_discrepancy_lb
  -- Pattern matrix lifting for monochromatic rectangle partition number.
  pm_mono_rect_partition_lb : type_of% @sherstov_patternMatrix_monoRectPartition_lb
  -- Pattern matrix lifting for deterministic communication complexity.
  pm_det_comm_lb : type_of% @sherstov_patternMatrix_detComm_lb
  -- Pattern matrix lifting for general `γ`-approximate rank.
  pm_approx_rank_lb : type_of% @sherstov_patternMatrix_approxRank_lb
  -- Pattern matrix lifting for `(1/3)` and `(1/6)` approximate rank.
  pm_approx_rank_one_third_lb : type_of% @sherstov_patternMatrix_approxRank_oneThird_lb
  -- Pattern matrix lifting for general-error public-coin randomized communication.
  pm_rand_comm_lb : type_of% @sherstov_patternMatrix_randComm_lb
  -- Pattern matrix lifting for `(1/3)`-error randomized communication (`Theorem 4.7`).
  pm_rand_comm_one_third_lb : type_of% @sherstov_patternMatrix_randComm_oneThird_lb
  -- Paturi–Simon reduction `rank_±((-1)^F) ≤ 2^{P.cost}` for private-coin `PP^{cc}`.
  paturi_simon_pp_to_sign_rank : type_of% @paturi_simon_signRank_le_two_pow_pp
  -- Forster's isotropic subspace balancing theorem.
  forster_balancing : type_of% @forster_subspace_balancing
  -- Generalized Forster spectral sign-rank lower bound with smooth exception sets.
  generalized_forster_lb : type_of% @generalized_forster_signRank_lb
  -- Smooth threshold-degree pattern matrix sign-rank and `PP^{cc}` lower bound.
  pm_smooth_threshold_lb : type_of% @sherstov_patternMatrix_smooth_signRank_and_pp_lb
  -- Concrete unconditional `OR_n` pattern matrix lower bounds.
  or_pm_unconditional_lb : type_of% @or_patternMatrix_unconditional_lb
  -- Concrete unconditional `AND_n` pattern matrix lower bounds.
  and_pm_unconditional_lb : type_of% @and_patternMatrix_unconditional_lb
  -- Concrete unconditional `PARITY_n` randomized, sign-rank, and `PP^{cc}` lower bounds.
  parity_pm_unconditional_lb : type_of% @parity_patternMatrix_unconditional_lb

/-- **Grand Atlas:** Every field of `PatternMatrixMethodSherstovAtlasPackage` holds unconditionally. -/
theorem pattern_matrix_method_sherstov_grand_atlas : PatternMatrixMethodSherstovAtlasPackage where
  fourier_inversion := @fourier_expansion
  parseval := @parseval_identity
  poly_equiv_fourier := @mem_polySubmodule_iff_fourier
  poly_equiv_mlSum := @mem_polySubmodule_iff_mlSum
  approx_deg_duality := @approxDeg_gt_iff_exists_dual
  threshold_deg_duality := @thresholdDeg_gt_iff_exists_dual
  approx_deg_amp_81 := @approxDeg_two_thirds_le_81_mul_one_third
  markov_ineq := @markov_deriv_bound
  single_symm := @single_symmetrize_exists
  block_symm := @block_symmetrize_univariate_exists
  or_approx_deg_lb := @or_not_hasApproxDegLe_of_eight_sq_lt
  or_dual_witness := @or_exists_approxDual
  and_approx_deg_lb := @and_not_hasApproxDegLe_of_eight_sq_lt
  parity_deg_lb := @parity_deg_exact_lb
  parity_dual_spec := @parityDual_spec
  minsky_papert_threshold_deg_lb := @minskyPapert_thresholdDeg_lb
  minsky_papert_dual_witness := @minskyPapert_exists_thresholdDual
  pm_walsh_decomp := @patternMatrix_eq_sum_walsh
  pm_gram_decomp := @patternMatrix_gram_decomp
  pm_spectral_norm_le := @patternMatrix_spectralNorm_le
  pm_spectral_norm_attained := @patternMatrix_spectralNorm_attained
  pm_frobenius_sq := @patternMatrix_frobenius_sq
  pm_dual_spectral_bound := @patternMatrix_dual_spectral_bound
  corr_le_weighted_bound := @corr_le_weighted
  mono_rect_partition_corr := @monoRectPartition_weighted_corr_le
  rand_comm_generalized_disc := @randComm_generalized_discrepancy_lb
  rand_majority_amp_55 := @randProtocol_majority_amp
  rank_factorization_iff := @rank_le_iff_exists_mul
  approx_rank_generalized_disc := @approxRank_generalized_discrepancy_lb
  pm_mono_rect_partition_lb := @sherstov_patternMatrix_monoRectPartition_lb
  pm_det_comm_lb := @sherstov_patternMatrix_detComm_lb
  pm_approx_rank_lb := @sherstov_patternMatrix_approxRank_lb
  pm_approx_rank_one_third_lb := @sherstov_patternMatrix_approxRank_oneThird_lb
  pm_rand_comm_lb := @sherstov_patternMatrix_randComm_lb
  pm_rand_comm_one_third_lb := @sherstov_patternMatrix_randComm_oneThird_lb
  paturi_simon_pp_to_sign_rank := @paturi_simon_signRank_le_two_pow_pp
  forster_balancing := @forster_subspace_balancing
  generalized_forster_lb := @generalized_forster_signRank_lb
  pm_smooth_threshold_lb := @sherstov_patternMatrix_smooth_signRank_and_pp_lb
  or_pm_unconditional_lb := @or_patternMatrix_unconditional_lb
  and_pm_unconditional_lb := @and_patternMatrix_unconditional_lb
  parity_pm_unconditional_lb := @parity_patternMatrix_unconditional_lb

/-- **Published Cross-Module Bridges:** Connects Sherstov's pattern-matrix lifting suite with
the deterministic GPW lifting atlas, the critical block sensitivity atlas (discrepancy and
Tseitin lower bounds), and the depth-3 `TC⁰` circuit barrier and non-natural evasion atlas. -/
theorem sherstov_published_bridges :
    type_of% @PNP.DeterministicLiftingAndPartitionAtlas.gpw_deterministic_lifting_grand_atlas ∧
    type_of% @PNP.CriticalBlockSensitivityAtlas.critical_block_sensitivity_gp18_grand_atlas ∧
    type_of% @PNP.Depth3TC0AndPRFFrontier.g10_chokepoint2b_depth3_tc0_barrier_and_evasion :=
  ⟨@PNP.DeterministicLiftingAndPartitionAtlas.gpw_deterministic_lifting_grand_atlas,
    @PNP.CriticalBlockSensitivityAtlas.critical_block_sensitivity_gp18_grand_atlas,
    @PNP.Depth3TC0AndPRFFrontier.g10_chokepoint2b_depth3_tc0_barrier_and_evasion⟩

/-! ## Concrete Instantiations -/

/-- Concrete `OR_9` pattern-matrix instantiation (`n = 9, d = 1, t = 4`): every `(1/3)`-error
randomized protocol computing `OR_9 ∘ pmExtract` satisfies `16 < 225 * 4^(55 * P.cost)`, and
every `(1/6)`-approximate rank realization has `16 < 49 * r` and `1 ≤ r`. -/
theorem or_patternMatrix_concrete_9_1_4 :
    (∀ P : RandProtocol (PMRow 9 4) (PMCol 9 4) Bool,
      P.ErrLe (fun x vw v => v = orBool (pmExtract x vw)) (1 / 3) →
      (16 : ℝ) < 225 * (4 : ℝ) ^ (55 * P.cost)) ∧
    (∀ r : ℕ, HasApproxRankLe
        (fun (x : PMRow 9 4) (vw : PMCol 9 4) => sgn (orBool (pmExtract x vw))) (1 / 6) r →
      (16 : ℝ) < 49 * (r : ℝ) ∧ 1 ≤ r) := by
  have h := or_patternMatrix_unconditional_lb (n := 9) (d := 1) (t := 4)
    (by decide) (by decide)
  refine ⟨fun P hP => ?_, fun r hr => ?_⟩
  · have h1 := (h.1 P hP).1
    norm_num at h1 ⊢
    exact h1
  · have h1 := h.2.2 r hr
    norm_num at h1
    refine ⟨h1, ?_⟩
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    norm_num at h1

/-- Concrete `AND_9` pattern-matrix instantiation (`n = 9, d = 1, t = 4`): every `(1/3)`-error
randomized protocol computing `AND_9 ∘ pmExtract` satisfies `16 < 225 * 4^(55 * P.cost)`, and
every `(1/6)`-approximate rank realization has `16 < 49 * r` and `1 ≤ r`. -/
theorem and_patternMatrix_concrete_9_1_4 :
    (∀ P : RandProtocol (PMRow 9 4) (PMCol 9 4) Bool,
      P.ErrLe (fun x vw v => v = andBool (pmExtract x vw)) (1 / 3) →
      (16 : ℝ) < 225 * (4 : ℝ) ^ (55 * P.cost)) ∧
    (∀ r : ℕ, HasApproxRankLe
        (fun (x : PMRow 9 4) (vw : PMCol 9 4) => sgn (andBool (pmExtract x vw))) (1 / 6) r →
      (16 : ℝ) < 49 * (r : ℝ) ∧ 1 ≤ r) := by
  have h := and_patternMatrix_unconditional_lb (n := 9) (d := 1) (t := 4)
    (by decide) (by decide)
  refine ⟨fun P hP => ?_, fun r hr => ?_⟩
  · have h1 := (h.1 P hP).1
    norm_num at h1 ⊢
    exact h1
  · have h1 := h.2.2 r hr
    norm_num at h1
    refine ⟨h1, ?_⟩
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    norm_num at h1

/-- Concrete `PARITY_8` pattern-matrix instantiation (`n = 8, t = 4`): establishes
`65536 < 225 * 4^(55 * P.cost)` for `(1/3)`-error randomized communication, `256 ≤ r` for exact
sign-rank, and `8 ≤ P.cost` (`65536 ≤ 4^{P.cost}`) for private-coin `PP^{cc}`. -/
theorem parity_patternMatrix_concrete_8_4 :
    (∀ P : RandProtocol (PMRow 8 4) (PMCol 8 4) Bool,
      P.ErrLe (fun x vw v => v = parityBool (pmExtract x vw)) (1 / 3) →
      (65536 : ℝ) < 225 * (4 : ℝ) ^ (55 * P.cost)) ∧
    (∀ r : ℕ, HasSignRankLe
        (fun (x : PMRow 8 4) (vw : PMCol 8 4) => sgn (parityBool (pmExtract x vw))) r →
      256 ≤ r) ∧
    (∀ P : PrivRandProtocol (PMRow 8 4) (PMCol 8 4) Bool,
      PrivComputesPP P (fun x vw => parityBool (pmExtract x vw)) →
      (65536 : ℝ) ≤ (4 : ℝ) ^ P.cost ∧ 8 ≤ P.cost) := by
  have h := parity_patternMatrix_unconditional_lb (n := 8) (t := 4) (by decide) (by decide)
  refine ⟨fun P hP => ?_, fun r hr => ?_, fun P hP => ?_⟩
  · have h1 := (h.1 P hP).1
    norm_num at h1 ⊢
    exact h1
  · have h1 := h.2.1 r hr
    norm_num at h1
    exact_mod_cast h1
  · obtain ⟨hpp, hcost⟩ := h.2.2 P hP
    have hpp' : (65536 : ℝ) ≤ (4 : ℝ) ^ P.cost := by norm_num at hpp ⊢; exact hpp
    norm_num at hcost
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [h4] at hcost
    norm_num at hcost
    exact ⟨hpp', by exact_mod_cast hcost⟩

/-- Concrete Minsky–Papert `OR_5 ∘ AND_{100}` instantiation (`m = 5`, `500` input bits):
no degree-`≤ 4` polynomial computes its sign and an explicit threshold-degree dual exists. -/
theorem minskyPapert_concrete_5_and_dual :
    ¬ HasThresholdDegLe (sgnFn (minskyPapertBool 5)) 4 ∧
    ∃ ψ : (Fin (5 * (4 * 5 ^ 2)) → Bool) → ℝ,
      IsThresholdDual (sgnFn (minskyPapertBool 5)) 4 ψ :=
  ⟨minskyPapert_thresholdDeg_lb (by decide) (by decide),
    minskyPapert_exists_thresholdDual (by decide) (by decide)⟩

end PNP.PatternMatrixMethodSherstovAtlas
