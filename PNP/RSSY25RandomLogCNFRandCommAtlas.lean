/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSSY25AdaptiveBernsteinAndSubcubeCore
import PNP.RSSY25ExpanderClosureAndBipartiteCore
import PNP.RSSY25RandomCNFPartitionCore
import PNP.Sokolov24RandomLogCNFCuttingPlanes
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# RSSY25 Random `(log n)`-CNF Randomized Communication Lower Bound Atlas

Capstone synthesis of Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, and Weiqiang Yuan
(ECCC Report TR25-096, `https://eccc.weizmann.ac.il/report/2025/096/`,
`https://doi.org/10.48550/arXiv.2507.12124`), proving that for a randomly sampled unsatisfiable
`Θ(log n)`-CNF formula `φ ~ 𝔉(m, n, Δ)` and uniform variable partition `(V_x, V_y)`, the
randomized two-party communication complexity of finding a falsified clause in `φ` (`Search_φ`) is
`Ω(n)`:

1. **Pillar 1 — Adaptive Bernstein & General-to-Subcube Conversion
   (`PNP.RSSY25AdaptiveBernsteinAndSubcubeCore`):**
   - Formalizes `γ`-spread / `(I, γ)`-structured variables bridged to GPW block min-entropy
     (`blockMinEntropyDense_iff_isSpread_two`) and greedy density-restoring partition
     (`densityRestoringPartition_spec`).
   - Proves the adaptive martingale Bernstein bound (`adaptive_bernstein_bound`) via sequential
     exponential-moment backward induction and uniform protocol padding (`padDetCommProtocol_isUniformDepth`),
     converting any depth-`≤ d` deterministic protocol into a `γ`-subcube-like protocol of
     codimension `≤ 7 * d / (1 - γ)` covering at least `1 - exp (-d)` fraction of inputs
     (`general_to_subcube`, `Theorem 11`).
2. **Pillar 2 — Monotone Expander Closure & Bipartite Search Lower Bound
   (`PNP.RSSY25ExpanderClosureAndBipartiteCore`):**
   - Constructs greedy monotone residual closures (`expander_closure_build`, `Lemma 22` /
     `Lemma 26`) without tree edge-splitting, preserving `coveredPairs` and protocol soundness.
   - Proves the subcube-like bipartite CNF falsification error bound
     (`subcube_bipartite_cnf_error_le`, `Lemma 23`) and derives the general bipartite deterministic
     protocol bound (`bipartite_cnf_comm_error_le`, `Theorem 7`, and
     `bipartite_cnf_comm_error_le_at_alpha` at `γ = α`) with `exp (-5) < 1 / 140`
     (`exp_neg_five_lt`).
3. **Pillar 3 — Random `Θ(log n)`-CNF Partition Cleanup, Yao Averaging, & `Theorem 4`
   (`PNP.RSSY25RandomCNFPartitionCore`):**
   - Discharges RSSY25 `Lemma 6` uniformly across all `c * log₂ n ≤ Δ ≤ n`
     (`rssy25_lem6_random_cnf_expander`), establishes `Lemma 8` partition cleanup
     (`rssy25_lem8_random_partition`), proves finite Yao averaging (`yao_avg_search_exists`),
     and proves `Theorem 4` across both the strengthened `c ≥ 40` regime (`δ = 1 / 5`,
     `α = 1 / 10`, `γ = 4 / 5`, `rssy25_theorem4_c_ge_40`) and the original paper `c > 800`
     regime (`δ = 1 / 10`, `α = γ = 1 / 20`, `rssy25_theorem4_c_gt_800`), plus a non-vacuous
     canonical unsatisfiable `(40 * ⌈log₂ n⌉)`-CNF instantiation (`rssy25_theorem4_canonical_log_cnf`).
4. **Cross-Paper `Sokolov24` Link, Peano-Free Four-Barrier Fence, & Peano Capstone (`Sections 1–3`):**
   - Connects randomized tree-like `Ω(n)` communication (`RSSY25 Theorem 4`) directly with
     deterministic dag-like Cutting Planes `2 ^ Ω(n)` refutation lower bounds
     (`Sokolov24RandomLogCNFCuttingPlanes.sokolov24_thm13_thm42_tight_c_gt_800`,
     `sokolov24_thm13_canonical_log_cnf`, `https://doi.org/10.1145/3618260.3649636`).
   - Packages the Peano-free four-barrier fence (relativization, algebrization, natural proofs,
     Pich `VTC⁰`/`VNC¹` unprovability) and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly to `rssy25_peano_consistent_grand_barrier_capstone`.

## References

- Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, and Weiqiang Yuan (2025),
  *Searching for Falsified Clause in Random `(log n)`-CNFs is Hard for Randomized Communication*,
  ECCC Report TR25-096 (`https://eccc.weizmann.ac.il/report/2025/096/`,
  `https://doi.org/10.48550/arXiv.2507.12124`).
- Dmitry Sokolov (2024), *Random `(log n)`-CNF Are Hard for Cutting Planes (Again)*,
  *STOC 2024*, pp. 2008–2015 (`https://doi.org/10.1145/3618260.3649636`).
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `https://doi.org/10.1137/16M1082007`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RSSY25RandomLogCNFRandCommAtlas

/-! ## Section 1: Pillars 1–3, Headline Separations, and `Sokolov24` Comparison -/

/-- **Pillar 1 (`rssy25_pillar1_adaptive_subcube`):**
GPW block-min-entropy equivalence, density-restoring partition, uniform depth padding, adaptive
martingale Bernstein concentration, and general-to-subcube conversion (`Theorem 11`). -/
theorem rssy25_pillar1_adaptive_subcube :
    (type_of% @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.blockMinEntropyDense_iff_isSpread_two) ∧
    (type_of% @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.densityRestoringPartition_spec) ∧
    (type_of% @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.padDetCommProtocol_isUniformDepth) ∧
    (type_of% @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.adaptive_bernstein_bound) ∧
    (type_of% @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.general_to_subcube) :=
  ⟨@PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.blockMinEntropyDense_iff_isSpread_two,
   @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.densityRestoringPartition_spec,
   @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.padDetCommProtocol_isUniformDepth,
   @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.adaptive_bernstein_bound,
   @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.general_to_subcube⟩

/-- **Pillar 2 (`rssy25_pillar2_expander_closure_bipartite`):**
monotone bipartite expander closure (`Lemma 22` / `Lemma 26`), subcube-like CNF falsification
error bound (`Lemma 23`), tight `exp (-5) < 1 / 140` bound, and bipartite CNF communication lower
bound (`Theorem 7`, both general `γ` and `γ = α`). -/
theorem rssy25_pillar2_expander_closure_bipartite :
    (type_of% @PNP.RSSY25ExpanderClosureAndBipartiteCore.expander_closure_build) ∧
    (type_of% @PNP.RSSY25ExpanderClosureAndBipartiteCore.subcube_bipartite_cnf_error_le) ∧
    (type_of% @PNP.RSSY25ExpanderClosureAndBipartiteCore.exp_neg_five_lt) ∧
    (type_of% @PNP.RSSY25ExpanderClosureAndBipartiteCore.bipartite_cnf_comm_error_le) ∧
    (type_of% @PNP.RSSY25ExpanderClosureAndBipartiteCore.bipartite_cnf_comm_error_le_at_alpha) :=
  ⟨@PNP.RSSY25ExpanderClosureAndBipartiteCore.expander_closure_build,
   @PNP.RSSY25ExpanderClosureAndBipartiteCore.subcube_bipartite_cnf_error_le,
   @PNP.RSSY25ExpanderClosureAndBipartiteCore.exp_neg_five_lt,
   @PNP.RSSY25ExpanderClosureAndBipartiteCore.bipartite_cnf_comm_error_le,
   @PNP.RSSY25ExpanderClosureAndBipartiteCore.bipartite_cnf_comm_error_le_at_alpha⟩

/-- **Pillar 3 (`rssy25_pillar3_random_cnf_comm_lb`):**
numerical entropy bounds, unrestricted `Lemma 6`, `Lemma 8` partition cleanup, finite Yao averaging,
parametric linear randomized communication lower bound, concrete `c ≥ 40` and `c > 800`
instantiations of `Theorem 4`, and the canonical unsatisfiable `(40 * ⌈log₂ n⌉)`-CNF theorem. -/
theorem rssy25_pillar3_random_cnf_comm_lb :
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.binEntropy_one_fifth_lt) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.binEntropy_one_tenth_lt) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_lem6_random_cnf_expander) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_lem8_random_partition) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.yao_avg_search_exists) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_random_cnf_comm_lb_parametric) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_ge_40) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_gt_800) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_canonical_log_cnf) :=
  ⟨@PNP.RSSY25RandomCNFPartitionCore.binEntropy_one_fifth_lt,
   @PNP.RSSY25RandomCNFPartitionCore.binEntropy_one_tenth_lt,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_lem6_random_cnf_expander,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_lem8_random_partition,
   @PNP.RSSY25RandomCNFPartitionCore.yao_avg_search_exists,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_random_cnf_comm_lb_parametric,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_ge_40,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_gt_800,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_canonical_log_cnf⟩

/-- **Flagship RSSY25 Headline Theorem (`rssy25_flagship_separations_headline`):**
flat projection combining `general_to_subcube` (`Theorem 11`), `bipartite_cnf_comm_error_le`
(`Theorem 7`), `rssy25_theorem4_c_ge_40`, `rssy25_theorem4_c_gt_800`, and
`rssy25_theorem4_canonical_log_cnf`. -/
theorem rssy25_flagship_separations_headline :
    (type_of% @PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.general_to_subcube) ∧
    (type_of% @PNP.RSSY25ExpanderClosureAndBipartiteCore.bipartite_cnf_comm_error_le) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_ge_40) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_gt_800) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_canonical_log_cnf) :=
  ⟨@PNP.RSSY25AdaptiveBernsteinAndSubcubeCore.general_to_subcube,
   @PNP.RSSY25ExpanderClosureAndBipartiteCore.bipartite_cnf_comm_error_le,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_ge_40,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_gt_800,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_canonical_log_cnf⟩

/-- **RSSY25 vs. `Sokolov24` Random `Θ(log n)`-CNF Comparison (`rssy25_vs_sokolov24_random_cnf_bridge`):**
simultaneously exhibits:
1. Randomized tree-like `Ω(n)` communication lower bounds for `Search_φ` on random `(log n)`-CNFs
   (`c ≥ 40`, `c > 800`, and canonical `Δ = ⌈40 * log₂ n⌉`), and
2. Deterministic dag-like triangle-DAG and Cutting Planes `2 ^ Ω(n)` refutation lower bounds for
   random `(log n)`-CNFs (`Sokolov24RandomLogCNFCuttingPlanes.sokolov24_thm13_thm42_tight_c_gt_800`
   and `sokolov24_thm13_canonical_log_cnf`). -/
theorem rssy25_vs_sokolov24_random_cnf_bridge :
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_ge_40) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_gt_800) ∧
    (type_of% @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_canonical_log_cnf) ∧
    (type_of% @PNP.Sokolov24RandomLogCNFCuttingPlanes.sokolov24_thm13_thm42_tight_c_gt_800) ∧
    (type_of% @PNP.Sokolov24RandomLogCNFCuttingPlanes.sokolov24_thm13_canonical_log_cnf) :=
  ⟨@PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_ge_40,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_c_gt_800,
   @PNP.RSSY25RandomCNFPartitionCore.rssy25_theorem4_canonical_log_cnf,
   @PNP.Sokolov24RandomLogCNFCuttingPlanes.sokolov24_thm13_thm42_tight_c_gt_800,
   @PNP.Sokolov24RandomLogCNFCuttingPlanes.sokolov24_thm13_canonical_log_cnf⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`rssy25_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem rssy25_four_barriers_peano_free :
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

/-- Master **RSSY25 Random `(log n)`-CNF Randomized Communication Atlas** package uniting
Pillars 1–3, the flat headline projection, the `Sokolov24` Cutting Planes / triangle-DAG bridge,
and the Peano-free four-barrier fence. -/
structure RSSY25RandomLogCNFRandCommAtlasPackage : Prop where
  -- Pillar 1: GPW bridge, density-restoring partition, adaptive Bernstein, and `general_to_subcube`.
  pillar1AdaptiveSubcube : type_of% @rssy25_pillar1_adaptive_subcube
  -- Pillar 2: greedy expander closure, subcube CNF bound (`Lemma 23`), and `Theorem 7`.
  pillar2ExpanderBipartite : type_of% @rssy25_pillar2_expander_closure_bipartite
  -- Pillar 3: `Lemma 6`, `Lemma 8`, Yao averaging, `c ≥ 40` and `c > 800` `Theorem 4`, canonical UNSAT.
  pillar3RandomCNFCommLB : type_of% @rssy25_pillar3_random_cnf_comm_lb
  -- Flat flagship projection of the main theorems across M1–M3.
  headline : type_of% @rssy25_flagship_separations_headline
  -- Side-by-side bridge with `Sokolov24` Cutting Planes / triangle-DAG lower bounds.
  sokolov24Bridge : type_of% @rssy25_vs_sokolov24_random_cnf_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @rssy25_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`rssy25_peano_free_master_atlas`):**
constructive witness of `RSSY25RandomLogCNFRandCommAtlasPackage` over standard Lean foundations
with zero Peano consistency assumptions. -/
theorem rssy25_peano_free_master_atlas : RSSY25RandomLogCNFRandCommAtlasPackage where
  pillar1AdaptiveSubcube := rssy25_pillar1_adaptive_subcube
  pillar2ExpanderBipartite := rssy25_pillar2_expander_closure_bipartite
  pillar3RandomCNFCommLB := rssy25_pillar3_random_cnf_comm_lb
  headline := rssy25_flagship_separations_headline
  sokolov24Bridge := rssy25_vs_sokolov24_random_cnf_bridge
  fourBarriersPeanoFree := rssy25_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Boundary Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying all tight RSSY25 numerical thresholds:
1. Strengthened `c = 40` regime (`δ = 1 / 5, α_7 = 1 / 10, γ = 4 / 5, τ = 1 / 40`):
   - `5 ^ 40 < 2 ^ 29 * 4 ^ 32` (`H(1 / 5) < 29 / 40`),
   - `40 * (40 - 8 - 29 - 1) = 80 > 40` (`c * (1 - δ - H(δ) - τ) > 1`),
   - `4 * 40 = 160 > 100 = 4 * 5 * 5` (`γ * δ * c > 4`);
2. Original paper `c > 800` regime (`c = 801, δ = 1 / 10, α_7 = 1 / 20, γ = 1 / 20, τ = 1 / 10`):
   - `10 ^ 100 < 2 ^ 47 * 9 ^ 90` (`H(1 / 10) < 47 / 100`),
   - `801 * (100 - 10 - 47 - 10) > 100`,
   - `801 > 4 * 20 * 10 = 800` (`γ * δ * c > 4`);
3. Error-budget arithmetic for `Theorem 7` + `Theorem 4`:
   - `27 ^ 5 > 140 * 10 ^ 5` (`exp (5) > 2.7 ^ 5 = 143.48907 > 140`, so `exp (-5) < 1 / 140`),
   - `2 * 140 + 800 < 8 * 140` (`1 / 800 + 1 / 140 + 1 / 800 = 27 / 2800 < 1 / 100`). -/
theorem rssy25_numerical_and_threshold_decide_witnesses :
    (5 ^ 40 < 2 ^ 29 * 4 ^ 32) ∧
    (40 * (40 - 8 - 29 - 1) > 40) ∧
    (4 * 40 > 4 * 5 * 5) ∧
    (10 ^ 100 < 2 ^ 47 * 9 ^ 90) ∧
    (801 * (100 - 10 - 47 - 10) > 100) ∧
    (801 > 4 * 20 * 10) ∧
    (27 ^ 5 > 140 * 10 ^ 5) ∧
    (2 * 140 + 800 < 8 * 140) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`rssy25_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the RSSY25 four-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem rssy25_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @rssy25_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@rssy25_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.RSSY25RandomLogCNFRandCommAtlas
