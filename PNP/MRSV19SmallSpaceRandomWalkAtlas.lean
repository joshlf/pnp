/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRSV19SpectralApproxAndZigZagCore
import PNP.MRSV19IrregularDerandSquaringCore
import PNP.MRSV19SmallSpaceWalkPowerTheorem
import PNP.RV05DerandomizedSquaringCore
import PNP.INW94SpectralExpanderCore
import PNP.AKLLR79GraphRandomWalkCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# MRSV '19 Small-Space Random Walk Approximation, Conductance, & All-Size Expanders Atlas

Capstone synthesis of Jack Murtagh, Omer Reingold, Aaron Sidford, and Salil Vadhan, *Deterministic
Approximation of Random Walks in Small Space*, *APPROX/RANDOM 2019*, LIPIcs Vol. 145, Art. 42,
pp. 42:1–42:22 (`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2019.42`; full version
`https://arxiv.org/abs/1903.06361`), incorporating all six verified errata and simplifications
(`[MRSV19-E1]`–`[MRSV19-E3]` and `[MRSV19-P2-1]`–`[MRSV19-P2-3]`) with zero direct Mathlib imports
in this atlas module and zero external black-boxes (excluding the Section 5.2 randomized Laplacian
solver time corollary):

1. **Pillar 1 — Spectral Approximation, Directed Polarization, RVW Zig-Zag, & All-Size Uniform
   Expanders (`PNP.MRSV19SpectralApproxAndZigZagCore`):**
   - Formalizes `SpectralApprox`, `DirectedApprox`, Proposition 2.2 (`prop2_2_symm`, `prop2_2_trans`,
     `prop2_2_conj`, `prop2_2_add_same`, `prop2_2_add`, `prop2_2_smul`, `prop2_2_finset_sum_smul`),
     `lemma2_4_portGraph_iff`, and Appendix B kernel invariance (`appB_kernel_invariance`).
   - Eliminates Moore–Penrose pseudoinverses `L^{†/2}` via 3-line algebraic polarization
     (`lemma2_7_directedApprox_abs`, `lemma2_8_directed_imp_symm`,
     `lemma2_9_symm_directed_iff_spectral`) and eliminates simultaneous diagonalization via exact
     sum-of-squares power factorizations (`lemma4_2_pow_even_step`, `lemma4_2_step_pow_even`,
     `[MRSV19-P2-2]`), alongside Appendix C Claims C.1–C.3 (`claimC_1_one_add_approx`,
     `claimC_2_blockTwo_approx`, `claimC_3_blockTwo_min`).
   - Constructs the self-contained RVW zig-zag tower (`zigZagPortGraph_isSpectral`,
     `rvwTower_isSpectral`), fixes `[MRSV19-P2-1]` via the uniform constant-degree `2 ^ 200`
     power-of-2 tensor (`pow2UniformExpander_isSpectral`), repairs `[MRSV19-E1]` with 0-indexed
     pairing and exact Cauchy–Schwarz PSD proof (`mergedComplete_spectralApprox_half`, concrete
     `-1 / 40` negative-entry counterexample `mrsv19_e1_negative_entry_counterexample` at
     `n = 4, m = 5`), and proves Repaired Theorem 3.3 (`theorem3_3_all_size_expanders`,
     `theorem3_3_all_size_expanders_real`).

2. **Pillar 2 — Irregular Multigraph Random Walk Calculus, Derandomized Product (`Theorem 3.2`), &
   Squaring Lemma (`Lemma 4.1`) (`PNP.MRSV19IrregularDerandSquaringCore`):**
   - Enforces explicit positive-degree guard `HasPosDeg` (`[MRSV19-P2-3]`), exact power similarity
     `M ^ r = D^{-1/2} T ^ r D^{1/2}` (`normWalkMat_pow_eq_conj_transMat_pow`), universal spectral
     contraction `‖M‖ ≤ 1` (`normWalkMat_contraction`), `selfLoopGraph`, `dupGraph`, and
     `lazyStepGraph` (`lazyStepGraph_normWalkMat`).
   - Constructs the irregular derandomized product `G₀ ⓢ_H G₁` (`derandProd`, `derandProdProp`) and
     proves Theorem 3.2 (`theorem3_2_derandProd_spectralApprox`,
     `theorem3_2_derandProdProp_spectralApprox`, `theorem3_2_derandSquare_spectralApprox`) plus
     Lemma 4.1 (`lemma4_1_sq_approx`, `lemma4_1_sq_approx_of_contraction`).

3. **Pillar 3 — Repaired Lemma 4.3, PSD `G₀` (`Lemma 4.4`), Algorithm 4.1 (`Lemma 4.5`), Clocked
   `SpaceMachine` (`Lemma 4.6`, `Theorem 1.4`), `sqrt`-Free Conductance (`Theorem 1.2`), & Matrix
   Polynomials (`Corollary 5.2`) (`PNP.MRSV19SmallSpaceWalkPowerTheorem`):**
   - Repairs Lemma 4.3 (`[MRSV19-E2]`, exact `(2 * i + 1) * ε` induction in
     `lemma4_3_pow_approx_tight` / `lemma4_3_pow_approx`, plus base-case failure witness
     `mrsv19_e2_published_base_case_failure`).
   - Proves Lemma 4.4 (`lemma4_4_psd_base_graph`) and Repaired Algorithm 4.1 / Lemma 4.5
     (`[MRSV19-E3]`, explicit `r ∈ {0, 1}` guards, exact `(13 / 32) * ε` midpoint, `(461 / 1024) * ε`
     final bound, and published `ε / 3` counterexample `mrsv19_e3_published_third_bound_false`).
   - Constructs the genuine input-reading `Type 0` `SpaceMachine`
     (`mrsv19ConductanceThresholdMachine`, `mrsv19ConductanceThresholdMachine_accepts_iff`,
     `mrsv19ConductanceThresholdMachine_space_le`) satisfying the explicit
     `O(log N + (log r) * log(1 / ε) + (log r) * log log r)` space bound (`Theorem 1.4`,
     `theorem1_4_small_space_walk_approx`), `sqrt`-free rational conductance approximation
     (`Theorem 1.2`, `approxConductance_eq_quadForm`, `theorem1_2_conductance_approx`,
     `[MRSV19-P2-2]`), and convex random walk matrix polynomials (`Corollary 5.2`,
     `corollary5_2_rw_matrix_poly`, `[MRSV19-P2-3]`).

4. **Comparative `RV05`/`INW94`/`AKLLR79` Bridge, Peano-Free Four-Barrier Fence, & Isolated Peano
   Capstone (`Sections 1–3`):**
   - Pairs MRSV '19 alongside `RV05DerandomizedSquaringCore`, `INW94SpectralExpanderCore`, and
     `AKLLR79GraphRandomWalkCore`, packages the Peano-free four-barrier fence, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `mrsv19_peano_consistent_grand_barrier_capstone`.

## References

- Jack Murtagh, Omer Reingold, Aaron Sidford, and Salil Vadhan (2019), *Deterministic Approximation
  of Random Walks in Small Space*, *APPROX/RANDOM 2019*, LIPIcs Vol. 145, Art. 42, pp. 42:1–42:22
  (`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2019.42`; `https://arxiv.org/abs/1903.06361`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MRSV19SmallSpaceRandomWalkAtlas

/-! ## Section 1: Pillars 1–3, Flagship Headline, & `RV05`/`INW94`/`AKLLR79` Comparative Bridge -/

/-- **Pillar 1 (`mrsv19_pillar1_spectral_approx_and_all_size_expanders`):**
spectral approximation algebra (`Proposition 2.2`, `Lemma 2.4`, Appendix B kernel invariance),
pseudoinverse-free directed polarization (`Lemmas 2.7–2.9`, `[MRSV19-P2-2]`), Appendix C block
identities (`Claims C.1–C.3`), sum-of-squares power factorizations (`Lemma 4.2`, `[MRSV19-P2-2]`),
RVW zig-zag tower, uniform `2 ^ 200` power-of-2 tensor (`[MRSV19-P2-1]`), repaired vertex-merging
with concrete `-1 / 40` counterexample (`[MRSV19-E1]`), and Repaired `Theorem 3.3`. -/
theorem mrsv19_pillar1_spectral_approx_and_all_size_expanders :
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.prop2_2_symm) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.prop2_2_trans) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.prop2_2_conj) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.prop2_2_finset_sum_smul) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.lemma2_4_portGraph_iff) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.lemma2_7_directedApprox_abs) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.lemma2_8_directed_imp_symm) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.lemma2_9_symm_directed_iff_spectral) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.appB_kernel_invariance) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.claimC_1_one_add_approx) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.claimC_2_blockTwo_approx) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.claimC_3_blockTwo_min) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.lemma4_2_pow_even_step) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.lemma4_2_step_pow_even) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.zigZagPortGraph_isSpectral) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.rvwTower_isSpectral) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.pow2UniformExpander_isSpectral) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.mrsv19_e1_negative_entry_counterexample) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.theorem3_3_all_size_expanders) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.theorem3_3_all_size_expanders_real) :=
  ⟨@PNP.MRSV19SpectralApproxAndZigZagCore.prop2_2_symm,
   @PNP.MRSV19SpectralApproxAndZigZagCore.prop2_2_trans,
   @PNP.MRSV19SpectralApproxAndZigZagCore.prop2_2_conj,
   @PNP.MRSV19SpectralApproxAndZigZagCore.prop2_2_finset_sum_smul,
   @PNP.MRSV19SpectralApproxAndZigZagCore.lemma2_4_portGraph_iff,
   @PNP.MRSV19SpectralApproxAndZigZagCore.lemma2_7_directedApprox_abs,
   @PNP.MRSV19SpectralApproxAndZigZagCore.lemma2_8_directed_imp_symm,
   @PNP.MRSV19SpectralApproxAndZigZagCore.lemma2_9_symm_directed_iff_spectral,
   @PNP.MRSV19SpectralApproxAndZigZagCore.appB_kernel_invariance,
   @PNP.MRSV19SpectralApproxAndZigZagCore.claimC_1_one_add_approx,
   @PNP.MRSV19SpectralApproxAndZigZagCore.claimC_2_blockTwo_approx,
   @PNP.MRSV19SpectralApproxAndZigZagCore.claimC_3_blockTwo_min,
   @PNP.MRSV19SpectralApproxAndZigZagCore.lemma4_2_pow_even_step,
   @PNP.MRSV19SpectralApproxAndZigZagCore.lemma4_2_step_pow_even,
   @PNP.MRSV19SpectralApproxAndZigZagCore.zigZagPortGraph_isSpectral,
   @PNP.MRSV19SpectralApproxAndZigZagCore.rvwTower_isSpectral,
   @PNP.MRSV19SpectralApproxAndZigZagCore.pow2UniformExpander_isSpectral,
   @PNP.MRSV19SpectralApproxAndZigZagCore.mrsv19_e1_negative_entry_counterexample,
   @PNP.MRSV19SpectralApproxAndZigZagCore.theorem3_3_all_size_expanders,
   @PNP.MRSV19SpectralApproxAndZigZagCore.theorem3_3_all_size_expanders_real⟩

/-- **Pillar 2 (`mrsv19_pillar2_irregular_derand_squaring_and_lemma41`):**
irregular multigraph walk similarity (`M ^ r = D^{-1/2} T ^ r D^{1/2}`), universal contraction
`‖M‖ ≤ 1`, lazy-step graph (`lazyStepGraph_normWalkMat`), irregular derandomized product
`Theorem 3.2` (equal-degree, proportional-degree, and squaring forms), and `Lemma 4.1` (standard
and contraction forms). -/
theorem mrsv19_pillar2_irregular_derand_squaring_and_lemma41 :
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.normWalkMat_pow_eq_conj_transMat_pow) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.normWalkMat_contraction) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.one_sub_normWalkMat_pow_isSymmPSD) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.lazyStepGraph_normWalkMat) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandProd_spectralApprox) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandProdProp_spectralApprox) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandSquare_spectralApprox) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.lemma4_1_sq_approx) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.lemma4_1_sq_approx_of_contraction) :=
  ⟨@PNP.MRSV19IrregularDerandSquaringCore.normWalkMat_pow_eq_conj_transMat_pow,
   @PNP.MRSV19IrregularDerandSquaringCore.normWalkMat_contraction,
   @PNP.MRSV19IrregularDerandSquaringCore.one_sub_normWalkMat_pow_isSymmPSD,
   @PNP.MRSV19IrregularDerandSquaringCore.lazyStepGraph_normWalkMat,
   @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandProd_spectralApprox,
   @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandProdProp_spectralApprox,
   @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandSquare_spectralApprox,
   @PNP.MRSV19IrregularDerandSquaringCore.lemma4_1_sq_approx,
   @PNP.MRSV19IrregularDerandSquaringCore.lemma4_1_sq_approx_of_contraction⟩

/-- **Pillar 3 (`mrsv19_pillar3_walk_powers_conductance_and_matrix_poly`):**
repaired `Lemma 4.3` (`[MRSV19-E2]`), PSD base graph `Lemma 4.4`, repaired Algorithm 4.1 and
`Lemma 4.5` (`[MRSV19-E3]`), symbolic degree-multiplier log bound (`Lemma 4.6`), genuine `Type 0`
`SpaceMachine` soundness and space bound (`Theorem 1.4`), `sqrt`-free rational conductance
(`Theorem 1.2`, `[MRSV19-P2-2]`), and convex random walk matrix polynomials (`Corollary 5.2`,
`[MRSV19-P2-3]`). -/
theorem mrsv19_pillar3_walk_powers_conductance_and_matrix_poly :
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19_e2_published_base_case_failure) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_3_pow_approx_tight) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_3_pow_approx) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_4_psd_base_graph) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19_e3_published_third_bound_false) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_5_alg41_spectralApprox_tight) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_5_alg41_spectralApprox) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.log2_alg41Mult_le) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19ConductanceThresholdMachine_accepts_iff) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19ConductanceThresholdMachine_space_le) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_4_small_space_walk_approx) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.conductance_eq_quadForm) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.approxConductance_eq_quadForm) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_2_conductance_approx) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.corollary5_2_rw_matrix_poly) :=
  ⟨@PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19_e2_published_base_case_failure,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_3_pow_approx_tight,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_3_pow_approx,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_4_psd_base_graph,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19_e3_published_third_bound_false,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_5_alg41_spectralApprox_tight,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_5_alg41_spectralApprox,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.log2_alg41Mult_le,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19ConductanceThresholdMachine_accepts_iff,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19ConductanceThresholdMachine_space_le,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_4_small_space_walk_approx,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.conductance_eq_quadForm,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.approxConductance_eq_quadForm,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_2_conductance_approx,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.corollary5_2_rw_matrix_poly⟩

/-- **Flagship MRSV '19 Headline Theorem (`mrsv19_flagship_small_space_random_walk_headline`):**
flat projection uniting `Theorem 1.2`, `Theorem 1.4`, `Theorem 3.2`, `Theorem 3.3`, `Lemma 4.1`,
`Lemma 4.2`, `Lemma 4.3`, `Lemma 4.4`, `Lemma 4.5`, `Corollary 5.2`, and all three verified errata
counterexamples (`[MRSV19-E1]`–`[MRSV19-E3]`). -/
theorem mrsv19_flagship_small_space_random_walk_headline :
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.theorem3_3_all_size_expanders) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandProd_spectralApprox) ∧
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.lemma4_1_sq_approx) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.lemma4_2_pow_even_step) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_3_pow_approx) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_4_psd_base_graph) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_5_alg41_spectralApprox) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_4_small_space_walk_approx) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_2_conductance_approx) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.corollary5_2_rw_matrix_poly) ∧
    (type_of% @PNP.MRSV19SpectralApproxAndZigZagCore.mrsv19_e1_negative_entry_counterexample) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19_e2_published_base_case_failure) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19_e3_published_third_bound_false) :=
  ⟨@PNP.MRSV19SpectralApproxAndZigZagCore.theorem3_3_all_size_expanders,
   @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandProd_spectralApprox,
   @PNP.MRSV19IrregularDerandSquaringCore.lemma4_1_sq_approx,
   @PNP.MRSV19SpectralApproxAndZigZagCore.lemma4_2_pow_even_step,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_3_pow_approx,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_4_psd_base_graph,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.lemma4_5_alg41_spectralApprox,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_4_small_space_walk_approx,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_2_conductance_approx,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.corollary5_2_rw_matrix_poly,
   @PNP.MRSV19SpectralApproxAndZigZagCore.mrsv19_e1_negative_entry_counterexample,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19_e2_published_base_case_failure,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.mrsv19_e3_published_third_bound_false⟩

/-- **Comparative `RV05` / `INW94` / `AKLLR79` Bridge
(`mrsv19_vs_rv05_inw94_akllr79_comparative_bridge`):**
pairs MRSV '19's irregular derandomized squaring, all-size expanders, and small-space random-walk
approximation directly alongside their upstream small-space derandomization anchors:
1. `RV05DerandomizedSquaringCore` (regular derandomized squaring `rv05_derandSquare_isSpectral` and
   `USTCON` `SpaceMachine` `rv05_ustcon_derand_sound_complete`),
2. `INW94SpectralExpanderCore` (`cubeExpander_isSpectral`, `exists_cube_expander_small_lambda`),
3. `AKLLR79GraphRandomWalkCore` (`stationaryDist_isStationary`, `akllr79_edge_commute_le_two_m`). -/
theorem mrsv19_vs_rv05_inw94_akllr79_comparative_bridge :
    (type_of% @PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandSquare_spectralApprox) ∧
    (type_of% @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_4_small_space_walk_approx) ∧
    (type_of% @PNP.RV05DerandomizedSquaringCore.rv05_derandSquare_isSpectral) ∧
    (type_of% @PNP.RV05DerandomizedSquaringCore.rv05_ustcon_derand_sound_complete) ∧
    (type_of% @PNP.INW94SpectralExpanderCore.cubeExpander_isSpectral) ∧
    (type_of% @PNP.INW94SpectralExpanderCore.exists_cube_expander_small_lambda) ∧
    (type_of% @PNP.AKLLR79GraphRandomWalkCore.stationaryDist_isStationary) ∧
    (type_of% @PNP.AKLLR79GraphRandomWalkCore.akllr79_edge_commute_le_two_m) :=
  ⟨@PNP.MRSV19IrregularDerandSquaringCore.theorem3_2_derandSquare_spectralApprox,
   @PNP.MRSV19SmallSpaceWalkPowerTheorem.theorem1_4_small_space_walk_approx,
   @PNP.RV05DerandomizedSquaringCore.rv05_derandSquare_isSpectral,
   @PNP.RV05DerandomizedSquaringCore.rv05_ustcon_derand_sound_complete,
   @PNP.INW94SpectralExpanderCore.cubeExpander_isSpectral,
   @PNP.INW94SpectralExpanderCore.exists_cube_expander_small_lambda,
   @PNP.AKLLR79GraphRandomWalkCore.stationaryDist_isStationary,
   @PNP.AKLLR79GraphRandomWalkCore.akllr79_edge_commute_le_two_m⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`mrsv19_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem mrsv19_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **MRSV '19 Small-Space Random Walk Approximation Atlas** package uniting Pillars 1–3,
the flagship headline projection, the `RV05`/`INW94`/`AKLLR79` comparative bridge, and the
Peano-free four-barrier fence. -/
structure MRSV19SmallSpaceRandomWalkAtlasPackage : Prop where
  -- Pillar 1: spectral approx, directed polarization, Lemma 4.2, RVW zig-zag, & Theorem 3.3.
  pillar1SpectralAndExpanders : type_of% @mrsv19_pillar1_spectral_approx_and_all_size_expanders
  -- Pillar 2: irregular random walks, derandomized product (Theorem 3.2), & squaring (Lemma 4.1).
  pillar2IrregularDerandSquaring : type_of% @mrsv19_pillar2_irregular_derand_squaring_and_lemma41
  -- Pillar 3: Lemmas 4.3–4.6, Theorem 1.4, sqrt-free Theorem 1.2, & Corollary 5.2.
  pillar3WalkPowersAndConductance : type_of% @mrsv19_pillar3_walk_powers_conductance_and_matrix_poly
  -- Flat flagship projection of main MRSV '19 theorems and all three errata witnesses.
  headline : type_of% @mrsv19_flagship_small_space_random_walk_headline
  -- Side-by-side bridge with `RV05`, `INW94`, and `AKLLR79`.
  rv05Inw94Akllr79Bridge : type_of% @mrsv19_vs_rv05_inw94_akllr79_comparative_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @mrsv19_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`mrsv19_peano_free_master_atlas`):**
constructive witness of `MRSV19SmallSpaceRandomWalkAtlasPackage` over standard Lean foundations
with zero Peano consistency assumptions. -/
theorem mrsv19_peano_free_master_atlas : MRSV19SmallSpaceRandomWalkAtlasPackage where
  pillar1SpectralAndExpanders := mrsv19_pillar1_spectral_approx_and_all_size_expanders
  pillar2IrregularDerandSquaring := mrsv19_pillar2_irregular_derand_squaring_and_lemma41
  pillar3WalkPowersAndConductance := mrsv19_pillar3_walk_powers_conductance_and_matrix_poly
  headline := mrsv19_flagship_small_space_random_walk_headline
  rv05Inw94Akllr79Bridge := mrsv19_vs_rv05_inw94_akllr79_comparative_bridge
  fourBarriersPeanoFree := mrsv19_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Errata Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying every sharp MRSV '19 numerical checkpoint
across `[MRSV19-E1]`–`[MRSV19-E3]` and `[MRSV19-P2-1]`:
1. `[MRSV19-E1]` negative-entry witness at `(n = 4, m = 5)`: `1 / 10 - 1 / 8 = -1 / 40`
   (`8 < 10`, `10 - 8 = 2`, `2 * 40 = 8 * 10`), and base-expander contraction `(11 / 16) ^ 3 < 1 / 2`
   (`2 * 11 ^ 3 < 16 ^ 3`, `1 / 8 + 1 / 2 + 1 / 16 = 11 / 16`);
2. `[MRSV19-P2-1]` uniform constant degree `2 ^ 200` before merging (`120 + 80 = 200`),
   `2 ^ 201` after merging (`200 + 1 = 201`), and polynomial degree exponent `201 * 3 = 603`;
3. `[MRSV19-E2]` Lemma 4.3 base-case repair (`2 * 0 < 1` vs `2 * 0 + 1 = 1`);
4. `[MRSV19-E3]` Lemma 4.5 midpoint failure (`3 * 3 > 8 * 1`, i.e. `1 / 8 + 1 / 4 > 1 / 3`),
   repaired midpoint (`4 + 8 + 1 = 13`, i.e. `(13 / 32) * ε`), and final odd-`r` bound
   (`32 + 13 * 32 + 13 = 461` and `461 < 1024`, i.e. `(461 / 1024) * ε < ε`). -/
theorem mrsv19_numerical_and_errata_decide_witnesses :
    (8 < 10) ∧
    (10 - 8 = 2) ∧
    (2 * 40 = 8 * 10) ∧
    (2 * 11 ^ 3 < 16 ^ 3) ∧
    (2 + 8 + 1 = 11) ∧
    (120 + 80 = 200) ∧
    (200 + 1 = 201) ∧
    (201 * 3 = 603) ∧
    (2 * 0 < 1) ∧
    (2 * 0 + 1 = 1) ∧
    (8 * 1 < 3 * 3) ∧
    (4 + 8 + 1 = 13) ∧
    (32 + 13 * 32 + 13 = 461) ∧
    (461 < 1024) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`mrsv19_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the MRSV '19 four-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem mrsv19_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @mrsv19_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@mrsv19_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.MRSV19SmallSpaceRandomWalkAtlas
