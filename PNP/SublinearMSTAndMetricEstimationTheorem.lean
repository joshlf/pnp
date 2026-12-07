/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CRT05SublinearMSTComponentCore
import PNP.CRT05SublinearMSTQueryLBCore
import PNP.CzumajSohlerMetricMSTRingCore
import PNP.GraphStreamingSpaceBarriersAtlas
import PNP.DistributedInteractiveProofsAndMPCWallCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Sublinear-Time MST Weight & Metric Estimation Regime Trichotomy Synthesis Theorem

This zero-direct-Mathlib synthesis module unifies the four-module sublinear Minimum Spanning Tree
(MST) suite (`CRT05SublinearMSTComponentCore`, `CRT05SublinearMSTQueryLBCore`,
`CzumajSohlerMetricMSTRingCore`, and this theorem) with the repository's live graph-streaming,
distributed local-certification, information-theoretic divergence, and classical complexity-barrier
infrastructure:

1. **The Sublinear MST Regime Trichotomy (`Section 1`):**
   Synthesizes the sharp query-complexity trichotomy across three oracle models:
   - **Regime I — Bounded-Degree Adjacency-List Graphs (`CRT '05` `doi:10.1137/S0097539702403244`
     & `BKM '14` `doi:10.1016/j.ipl.2014.05.008`):** `n`-independent
     **`O(d W ε^{-2} log(dW/ε))`** `(1 + ε)`-MST weight estimation (with `BKM '14`'s `log d`-free
     **`O(d ε^{-2} log(1/ε))`** dyadic halving per-level component sharpening) paired with the
     matching **`Ω(d W ε^{-2})`** Yao distributional lower bound, strictly enforcing all three
     mandatory hypothesis guards:
     * connectedness `c(G) = 1` vs. `+W(c(G) - 1)` disconnected MSF overcount slack (`+5` witness
       at `c(G) = 2, W = 5`),
     * positive weights `w(e) ≥ 1` vs. `w = 0` multiplicative interval collapse, and
     * non-degenerate weights `W ≥ 2` vs. `W = 1` `0`-query constant collapse (`w(MST) = n - 1`),
     contrasting `o(m)` sublinear weight estimation with `Ω(m)` exact MSF / edge output.
   - **Regime II — Black-Box Metric Distance Matrices (`CS '09` `doi:10.1137/060672121`):**
     `W`-free metric ball-component sandwich + nested dyadic Ring-Sampling in **`Õ(n / ε^{O(1)})`**
     queries (`o(n²)` sublinear in the `Θ(n²)` distance matrix) paired with the sharp **`Ω(n)`**
     (`q ≥ n / 6`) single-outlier metric lower bound (`M = n²`, exact ratio `n + 2`, `418 / 19 =
     22 > 20` at `n = 20`), refuting `o(n)` / `poly(log n)` black-box metric claims.
   - **Regime III — Euclidean Geometric Oracles (`CEF+ '05` `doi:10.1137/S0097539703435297`):**
     **`Õ(√n · poly(1/ε))`** Euclidean MST strictly under `boundingCube + orthogonalRange + coneANN`
     geometric queries, detecting the `1D` `M = n²` outlier in `O(1)` queries and strictly
     separating geometric-oracle `Õ(√n)` from black-box metric `Θ̃(n)` and matrix scan `Θ(n²)`.

2. **Cross-Trunk Bridges (`Section 2`):**
   - `GraphStreamingSpaceBarriersAtlas` (`unconditional_graph_streaming_space_barriers_atlas`):
     contrasts `o(m)` sublinear MST weight query complexity with `1`-pass streaming `Ω(n)` space
     barriers and `LNW '14` non-turnstile edge-arrival separation.
   - `DistributedInteractiveProofsAndMPCWallCore` (`witness_kkp_spanning_tree_3node` and
     `witness_mpc_s5_tree_eval`): contrasts local spanning-tree proof-labeling certificates
     (rejecting all `3^6 = 729` certificates on disconnected `disc3Graph`) with sublinear MSF
     estimation under `+W(c(G) - 1)` disconnected slack.
   - `QuantumPinskerSDPEntropyCore` (`klDiv_nonneg`, `sub_le_mul_log_div`): pairs the continuous
     `KL`/Bregman divergence engine with the pure-rational `4 · TV² ≤ χ²` and Yao minimax lower
     bounds of Modules 2–3.
   - `AlgebrizationBarrier` (`three_barriers_p_vs_np_synthesis`) & `NaturalProofsBarrier`
     (`razborov_rudich_natural_proofs_barrier`): explicitly fences all relativizing query lower
     bounds (`Ω(d W ε^{-2})`, `Ω(n)`, `Ω(m)`) from unconditional `P ≠ NP` or `P/poly` lower bounds.

3. **Master Peano-Free Synthesis & Single Isolated Grand Barrier Capstone (`Sections 3–4`):**
   - `sublinear_mst_and_metric_estimation_theorem` unifies all four modules without any Peano
     consistency assumption.
   - `sublinear_mst_grand_barrier_peano_capstone` is the SOLE declaration assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, bridging
     `PNP.GrandBarrierSynthesis`.

## Prior-Art Credit & Scope Distinction

- Bernard Chazelle, Ronitt Rubinfeld, and Luca Trevisan, *Approximating the Minimum Spanning Tree
  Weight in Sublinear Time*, *SIAM Journal on Computing* 34(6):1370–1379, 2005,
  `doi:10.1137/S0097539702403244`.
- Petra Berenbrink, Bruce Krayenhoff, and Frederik Mallmann-Trenn, *Estimating the number of
  connected components in sublinear time*, *Information Processing Letters* 114(11):639–642, 2014,
  `doi:10.1016/j.ipl.2014.05.008`.
- Artur Czumaj, Funda Ergün, Lance Fortnow, Avner Magen, Ilan Newman, Ronitt Rubinfeld, and
  Christian Sohler, *Approximating the Weight of the Euclidean Minimum Spanning Tree in Sublinear
  Time*, *SIAM Journal on Computing* 35(1):91–109, 2005, `doi:10.1137/S0097539703435297`.
- Artur Czumaj and Christian Sohler, *Estimating the Weight of Metric Minimum Spanning Trees in
  Sublinear Time*, *SIAM Journal on Computing* 39(3):904–922, 2009, `doi:10.1137/060672121`.
- Credits and explicitly distinguishes external Lean 4 formalizations:
  * https://github.com/cslib-community/cslib-frontier (`Ω(m)` comparison-based exact Minimum
    Spanning Forest, distributed `GHS` MST, and dense-graph `PropertyTesting/DenseGraph/*`);
  * https://github.com/google-deepmind/formal-papers (`TolerantGraphTesting`);
  * https://github.com/facebookresearch/atlas-lean (`TerminalSteinerMST`).
- **Barrier Honesty:** Adjacency-list, pairwise-distance, and geometric-oracle query lower bounds
  relativize and do not establish unconditional `P ≠ NP` or non-uniform `P/poly` lower bounds.
-/

set_option autoImplicit false

namespace PNP.SublinearMSTAndMetricEstimationTheorem

open scoped BigOperators
open PNP.CRT05SublinearMSTComponentCore
open PNP.CRT05SublinearMSTQueryLBCore
open PNP.CzumajSohlerMetricMSTRingCore

/-! ## Section 1: The Sublinear MST Regime Trichotomy & Mandatory Guards -/

/-- **Four-Level Asymptotic MST Query Trichotomy (`sublinear_mst_four_level_ordering`):**
For bounded-degree adjacency-list budget `B_adj = crt05MSTQueryBudget d W invEps logTerm`,
Euclidean geometric-oracle overhead `Cgeo > 0`, and black-box metric Ring-Sampling overhead
`Cmet > 0`, whenever `n = s²` satisfies `B_adj < Cgeo · s`, `Cgeo < s · Cmet`, and
`4 · Cmet + 1 ≤ s²`, the four MST regimes satisfy the strict separation:
`B_adj` (`CRT '05` `O(d W ε^{-2} log(dW/ε))`) `<`
`Cgeo · √n` (`CEF+ '05` geometric cone-ANN) `<`
`Cmet · n` (`CS '09` black-box metric Ring-Sampling) `<`
`n(n - 1) / 2` (`Θ(n²)` full distance matrix / exact MSF). -/
theorem sublinear_mst_four_level_ordering (d W invEps logTerm s : ℕ) (Cgeo Cmet : ℚ)
    (hCgeo : 0 < Cgeo) (hCmet : 0 < Cmet)
    (hAdj : (crt05MSTQueryBudget d W invEps logTerm : ℚ) < Cgeo * (s : ℚ))
    (hs1 : Cgeo < (s : ℚ) * Cmet)
    (hs2 : 4 * Cmet + 1 ≤ ((s * s : ℕ) : ℚ)) :
    (crt05MSTQueryBudget d W invEps logTerm : ℚ) < Cgeo * (s : ℚ) ∧
    Cgeo * (s : ℚ) < Cmet * ((s * s : ℕ) : ℚ) ∧
    Cmet * ((s * s : ℕ) : ℚ) < (((s * s : ℕ) : ℚ) * (((s * s : ℕ) : ℚ) - 1)) / 2 := by
  have htri := metric_vs_euclidean_vs_matrix_query_trichotomy s Cgeo Cmet hCgeo hCmet hs1 hs2
  exact ⟨hAdj, htri.1, htri.2⟩

/-- **Concrete `n = 10,000` (`s = 100`) Four-Level Regime Separation Witness
(`sublinear_mst_concrete_regime_witness`):**
At `d = 4, W = 2, invEps = 4, logTerm = 6`, `Cgeo = Cmet = 10`, and `n = 100² = 10,000`:
`768` (`CRT '05` adj-list) `<` `1,000` (`CEF+ '05` geometric `√n`) `<`
`100,000` (`CS '09` metric `n`) `<` `49,995,000` (`Θ(n²)` matrix). -/
theorem sublinear_mst_concrete_regime_witness :
    (crt05MSTQueryBudget 4 2 4 6 : ℚ) = 768 ∧
    (crt05MSTQueryBudget 4 2 4 6 : ℚ) < (10 : ℚ) * (100 : ℕ) ∧
    (10 : ℚ) * (100 : ℕ) < (10 : ℚ) * ((100 * 100 : ℕ) : ℚ) ∧
    (10 : ℚ) * ((100 * 100 : ℕ) : ℚ) <
      (((100 * 100 : ℕ) : ℚ) * (((100 * 100 : ℕ) : ℚ) - 1)) / 2 := by
  have hord := sublinear_mst_four_level_ordering 4 2 4 6 100 10 10
    (by norm_num) (by norm_num) (by unfold crt05MSTQueryBudget; norm_num)
    (by norm_num) (by norm_num)
  exact ⟨by unfold crt05MSTQueryBudget; norm_num, hord.1, hord.2.1, hord.2.2⟩

/-- **`CRT '05` & `BKM '14` Complete Adjacency-List Synthesis with All Three Guards
(`crt05_bkm14_complete_adjacency_synthesis`):**
Unifies the exact `CRT '05` threshold-subgraph MSF identity (`crt05_msf_threshold_identity`),
connected specialization `c(G) = 1`, disconnected overcount slack `+W(c(G) - 1)` (`+5` witness),
`w = 0` multiplicative collapse guard, `W = 1` `0`-query collapse guard, reciprocal component
identity, truncated-BFS bias `≤ n / (B + 1)`, `CRT '05` joint second-moment bound, `BKM '14`
`O(d ε^{-2} log(1/ε))` dyadic halving sharpening, matching `Ω(d W ε^{-2})` query lower bound
(`2 ≤ W`), and `Ω(m)` exact MSF chord-inspection contrast. -/
theorem crt05_bkm14_complete_adjacency_synthesis :
    (type_of% @crt05_msf_threshold_identity) ∧
    (type_of% @crt05_disconnected_overcount_slack) ∧
    (type_of% crt05_zero_weight_multiplicative_collapse) ∧
    (type_of% @crt05_W_eq_one_zero_query_collapse) ∧
    (type_of% @reciprocal_component_size_sum_eq_numComponents) ∧
    (type_of% @truncated_bfs_bias_le_div_succ) ∧
    (type_of% @crt05_joint_second_moment_bound) ∧
    (type_of% @bkm14_dyadic_halving_component_sharpening) ∧
    (type_of% @crt05_omega_d_W_invEpsSq_query_lb) ∧
    (type_of% @exact_msf_chord_inspection_omega_m) ∧
    (edgeSetWeight (kruskalMSF witnessConn5Graph) = 7 ∧
      crtConnectedFormula witnessDisc6Graph 5 -
        (edgeSetWeight (kruskalMSF witnessDisc6Graph) : ℤ) = 5 ∧
      edgeSetWeight (kruskalMSF (crtHardGraph 3 4 witnessHardBits3 witnessHardBg6)) = 11) :=
  ⟨@crt05_msf_threshold_identity,
   @crt05_disconnected_overcount_slack,
   crt05_zero_weight_multiplicative_collapse,
   @crt05_W_eq_one_zero_query_collapse,
   @reciprocal_component_size_sum_eq_numComponents,
   @truncated_bfs_bias_le_div_succ,
   @crt05_joint_second_moment_bound,
   @bkm14_dyadic_halving_component_sharpening,
   @crt05_omega_d_W_invEpsSq_query_lb,
   @exact_msf_chord_inspection_omega_m,
   ⟨witness_crt05_connected_mst_5node.2.2.2.2.1,
    witness_disconnected_overcount_plus_five.2.2.2.2,
    witness_crt_hard_graph_mst_11.2.2⟩⟩

/-- **`CS '09` Metric Ring-Sampling vs. `Ω(n)` Outlier LB vs. `CEF+ '05` Geometric Oracle Synthesis
(`cs09_vs_cef05_metric_euclidean_synthesis`):**
Unifies `CS '09`'s `W`-free metric ball-component sandwich, dyadic Ring-Sampling geometric sum
`Õ(n / ε^{O(1)}) < n(n - 1)/2`, exact `M = n²` single-outlier MST ratio `n + 2` (`418 / 19 = 22 >
20` at `n = 20`), sharp `Ω(n)` black-box refutation (`q ≥ n / 6`), and `CEF+ '05`'s `O(1)`
geometric-oracle outlier detection. -/
theorem cs09_vs_cef05_metric_euclidean_synthesis :
    (type_of% @metric_weight_discretization_approx) ∧
    (type_of% @cs09_metric_ball_component_sandwich) ∧
    (type_of% @cs09_ring_sampling_landmark_sum) ∧
    (type_of% @outlierMetric_mst_weight_exact) ∧
    (type_of% @blackbox_metric_mst_omega_n_lb) ∧
    (type_of% @refute_sublinear_o_n_blackbox_metric_mst) ∧
    (type_of% @cef05_geometric_oracle_detects_outlier_O1) ∧
    ((418 : ℚ) / 19 = 22 ∧ (20 : ℚ) < 418 / 19) :=
  ⟨@metric_weight_discretization_approx,
   @cs09_metric_ball_component_sandwich,
   @cs09_ring_sampling_landmark_sum,
   @outlierMetric_mst_weight_exact,
   @blackbox_metric_mst_omega_n_lb,
   @refute_sublinear_o_n_blackbox_metric_mst,
   @cef05_geometric_oracle_detects_outlier_O1,
   ⟨witness_n20_outlier_22x_jump.2.2.1, witness_n20_outlier_22x_jump.2.2.2.1⟩⟩

/-! ## Section 2: Cross-Trunk Bridges (Streaming, Local Proofs, Divergence, & Barriers) -/

/-- **Bridge 1 — Graph Streaming Space Barriers & Distributed Spanning-Tree Local Certification
(`bridge1_streaming_and_distributed_spanning_tree_wall`):**
Contrasts `o(m)` sublinear MST weight estimation (`crt05MSTQueryBudget 4 2 4 6 = 768 < 10000`) and
explicit disconnected `+W(c(G) - 1)` MSF slack (`witness_disconnected_overcount_plus_five`) with:
- `GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas` (`1`-pass
  streaming `Ω(n)` barriers, `VY '11` `Gap-Cycle-Counting`, `LNW '14` non-turnstile separation);
- `DistributedInteractiveProofsAndMPCWallCore.witness_kkp_spanning_tree_3node` (local spanning-tree
  proof labeling rejecting all `3^6 = 729` certificates on disconnected `disc3Graph`) and
  `witness_mpc_s5_tree_eval`. -/
theorem bridge1_streaming_and_distributed_spanning_tree_wall :
    (type_of% PNP.GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas) ∧
    (type_of% PNP.DistributedInteractiveProofsAndMPCWallCore.witness_kkp_spanning_tree_3node) ∧
    (type_of% PNP.DistributedInteractiveProofsAndMPCWallCore.witness_mpc_s5_tree_eval) ∧
    (crt05MSTQueryBudget 4 2 4 6 < 10000 ∧
      crtConnectedFormula witnessDisc6Graph 5 -
        (edgeSetWeight (kruskalMSF witnessDisc6Graph) : ℤ) = 5) :=
  ⟨PNP.GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas,
   PNP.DistributedInteractiveProofsAndMPCWallCore.witness_kkp_spanning_tree_3node,
   PNP.DistributedInteractiveProofsAndMPCWallCore.witness_mpc_s5_tree_eval,
   ⟨witness_crt_lb_and_sublinear_contrast.2.2,
    witness_disconnected_overcount_plus_five.2.2.2.2⟩⟩

/-- **Bridge 2 — Information-Theoretic Divergence Engine (`KL` / Bregman & Pure-Rational `χ²`)
(`bridge2_info_theoretic_divergence_and_query_lb`):**
Unifies `QuantumPinskerSDPEntropyCore`'s real-valued Gibbs / Bregman divergence inequalities
(`klDiv_nonneg`, `sub_le_mul_log_div`) with the pure-rational `4 · TV² ≤ χ²` Cauchy-Schwarz bound
(`four_mul_tv_sq_le_chiSq`), product `1 + χ²` multiplicativity (`prod_one_add_chiSq_eq`), Yao's
minimax principle (`yao_minimax_distributional_lb`), `CRT '05` `Ω(d W ε^{-2})` query lower bound,
and `CS '09` `Ω(n)` black-box metric outlier lower bound. -/
theorem bridge2_info_theoretic_divergence_and_query_lb :
    (type_of% @PNP.QuantumPinskerSDPEntropyCore.sub_le_mul_log_div) ∧
    (type_of% @PNP.QuantumPinskerSDPEntropyCore.klDiv_nonneg) ∧
    (type_of% @four_mul_tv_sq_le_chiSq) ∧
    (type_of% @prod_one_add_chiSq_eq) ∧
    (type_of% @yao_minimax_distributional_lb) ∧
    (type_of% @crt05_omega_d_W_invEpsSq_query_lb) ∧
    (type_of% @blackbox_metric_mst_omega_n_lb) :=
  ⟨@PNP.QuantumPinskerSDPEntropyCore.sub_le_mul_log_div,
   @PNP.QuantumPinskerSDPEntropyCore.klDiv_nonneg,
   @four_mul_tv_sq_le_chiSq,
   @prod_one_add_chiSq_eq,
   @yao_minimax_distributional_lb,
   @crt05_omega_d_W_invEpsSq_query_lb,
   @blackbox_metric_mst_omega_n_lb⟩

/-- **Bridge 3 — Classical Complexity Barriers & Relativizing Query-LB Fence
(`bridge3_classical_complexity_barriers_fence`):**
Pairs the three unconditional sublinear-query lower bounds (`CRT '05` `Ω(d W ε^{-2})`, `CS '09`
`Ω(n)` single-outlier metric, and `Ω(m)` exact MSF chord inspection) with
`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`, recording that black-box query
lower bounds relativize and imply zero unconditional `P ≠ NP` or `P/poly` lower bounds. -/
theorem bridge3_classical_complexity_barriers_fence :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @crt05_omega_d_W_invEpsSq_query_lb) ∧
    (type_of% @refute_sublinear_o_n_blackbox_metric_mst) ∧
    (type_of% @exact_msf_chord_inspection_omega_m) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @crt05_omega_d_W_invEpsSq_query_lb,
   @refute_sublinear_o_n_blackbox_metric_mst,
   @exact_msf_chord_inspection_omega_m⟩

/-! ## Section 3: Master Peano-Free Four-Module Synthesis Theorem -/

/-- **Master Peano-Free Sublinear MST & Metric Estimation Trichotomy Theorem
(`sublinear_mst_and_metric_estimation_theorem`):**
Unifies all six pillars of the four-module sublinear MST formalization without any Peano-arithmetic
consistency hypothesis:
1. `CRT '05` & `BKM '14` adjacency-list threshold identity, all three mandatory guards (`c(G) = 1`
   vs. `+W(c(G) - 1)`, `w(e) ≥ 1` vs. `w = 0`, `W ≥ 2` vs. `W = 1`), reciprocal component sum,
   `n / (B + 1)` truncated-BFS bias, `O(d W ε^{-2} log(dW/ε))` UB, `O(d ε^{-2} log(1/ε))` `BKM '14`
   sharpening, matching `Ω(d W ε^{-2})` Yao LB, and `o(m)` vs. `Ω(m)` exact MSF contrast;
2. `CS '09` `W`-free Ring-Sampling `Õ(n / ε^{O(1)})`, sharp `Ω(n)` `M = n²` outlier refutation,
   and `CEF+ '05` `Õ(√n · poly(1/ε))` geometric-oracle outlier bypass;
3. Concrete four-level query separation (`768 < 1,000 < 100,000 < 49,995,000` at `n = 10,000`);
4. Streaming & distributed spanning-tree bridge (`GraphStreamingSpaceBarriersAtlas`,
   `DistributedInteractiveProofsAndMPCWallCore`);
5. Information-theoretic divergence bridge (`QuantumPinskerSDPEntropyCore`);
6. Relativization, algebrization, and natural-proofs barrier fence (`AlgebrizationBarrier`,
   `NaturalProofsBarrier`). -/
theorem sublinear_mst_and_metric_estimation_theorem :
    (type_of% crt05_bkm14_complete_adjacency_synthesis) ∧
    (type_of% cs09_vs_cef05_metric_euclidean_synthesis) ∧
    (type_of% sublinear_mst_concrete_regime_witness) ∧
    (type_of% bridge1_streaming_and_distributed_spanning_tree_wall) ∧
    (type_of% bridge2_info_theoretic_divergence_and_query_lb) ∧
    (type_of% bridge3_classical_complexity_barriers_fence) :=
  ⟨crt05_bkm14_complete_adjacency_synthesis,
   cs09_vs_cef05_metric_euclidean_synthesis,
   sublinear_mst_concrete_regime_witness,
   bridge1_streaming_and_distributed_spanning_tree_wall,
   bridge2_info_theoretic_divergence_and_query_lb,
   bridge3_classical_complexity_barriers_fence⟩

/-! ## Section 4: Single Isolated Peano-Conditional `GrandBarrierSynthesis` Capstone -/

/-- **Single Isolated Peano-Conditional Grand Barrier Capstone
(`sublinear_mst_grand_barrier_peano_capstone`):**
The SOLE declaration across this four-module sublinear MST suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unified sublinear MST
regime trichotomy with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).
Unrelativized `P vs NP` remains open and is not claimed. -/
theorem sublinear_mst_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (edgeSetWeight (kruskalMSF witnessConn5Graph) = 7 ∧
      crtConnectedFormula witnessDisc6Graph 5 -
        (edgeSetWeight (kruskalMSF witnessDisc6Graph) : ℤ) = 5 ∧
      (418 : ℚ) / 19 = 22 ∧
      (crt05MSTQueryBudget 4 2 4 6 : ℚ) < (10 : ℚ) * (100 : ℕ) ∧
      (10 : ℚ) * (100 : ℕ) < (10 : ℚ) * ((100 * 100 : ℕ) : ℚ)) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   ⟨witness_crt05_connected_mst_5node.2.2.2.2.1,
    witness_disconnected_overcount_plus_five.2.2.2.2,
    witness_n20_outlier_22x_jump.2.2.1,
    sublinear_mst_concrete_regime_witness.2.1,
    sublinear_mst_concrete_regime_witness.2.2.1⟩⟩

end PNP.SublinearMSTAndMetricEstimationTheorem
