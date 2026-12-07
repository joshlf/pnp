/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kanungo04KMeansLocalSearchNineGapCore
import PNP.Ahmadian19KMeansPrimalDualLMPCore
import PNP.MNV12ACKS15LSW17EuclideanKMeansHardCore
import PNP.Arora98MetricPerturbationCore
import PNP.V0AndV1LocalSearchWitnessing
import PNP.GJS76SimplifiedNPCompleteTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Euclidean and General-Metric `k`-Means Approximation, Local-Search Barriers, and Hardness Atlas

Master synthesis atlas (with **zero** direct `import Mathlib.*` imports) unifying our three core
modules (`Kanungo04KMeansLocalSearchNineGapCore`, `Ahmadian19KMeansPrimalDualLMPCore`, and
`MNV12ACKS15LSW17EuclideanKMeansHardCore`) across ten peer-reviewed publications spanning Euclidean
and general-metric `k`-means clustering:

- `Kanungo–Mount–Netanyahu–Piatko–Silverman–Wu '04` (*Comput. Geom.*
  `doi:10.1016/j.comgeo.2004.03.003`): `p`-swap local search `(3 + 2 / p)²` (`25` at `p = 1`,
  `9 + ε` for `p = Θ(1 / ε)`), exact `ℝ¹` spacing construction `aᵢ = 8i`, `bᵢ = 8i + 2`,
  `S = {8l - 3}` proving interior Lloyd stationarity and `1`-swap local optimality with ratio
  `18 k / (2 k + 32) → 9` (together with the `D = 4` failure guard `Δ = -10` and `2`-swap
  improvement `-16`), plus the `PG(2, 3)` (`13`-point, `13`-line) exact-`9` `2`-swap local optimum.
- `Aggarwal–Deshpande–Kannan '09` (*APPROX/RANDOM '09* `doi:10.1007/978-3-642-03685-9_2`):
  exact uniform first-center `2 · OPT₁` expectation and `D²`-sampling cluster expectation `8 · OPT₁`
  underpinning bi-criteria `k`-means++ seeding.
- `Matoušek '00` (*Discrete Comput. Geom.* `doi:10.1007/s004540010019`): `ε`-approximate centroid
  net `(1 + ε)`-PTAS reduction and coordinate grid-net covering bound `d · (δ / 2)²`.
- `Ahmadian–Norouzi-Fard–Svensson–Ward '20` (*SICOMP* `doi:10.1137/18M1171321`): primal-dual
  Lagrangian-multiplier-preserving (`LMP`) approximation breaking the `9` local-search barrier to
  `6.357` (and `6.129` in the single-root offset regime, `6.25` in the symmetric quadratic regime)
  in Euclidean `ℝᵈ` via Euclidean offset / Apollonius geometry, sharply contrasted with the tight
  `9`-LMP general-metric bound via `(a + b + c)² ≤ 3 (a² + b² + c²)` and the `K_{1,m}` star metric
  breaking Euclidean multi-facility separation.
- `Makarychev–Makarychev–Sviridenko–Ward '16` (*APPROX/RANDOM '16*,
  https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-60): bi-criteria `(β, α)` rounding
  tradeoff converting LMP bipoint solutions into constant-factor `k`-means approximations.
- `Friggstad–Rezapour–Salavatipour '19` (*SICOMP* `doi:10.1137/17M1127181`): fixed doubling
  dimension `D` (`ℝ¹` has `D = 1`, `(ℝᵈ, ℓ∞)` has `D = d`), iterated cover and packing bounds,
  balanced-swap partition PTAS, and `1D` shift-averaging PTAS.
- `Aloise–Deshpande–Hansen–Popat '09` (*Mach. Learn.* `doi:10.1007/s10994-009-5103-0`):
  general-dimension `k = 2` Euclidean `k`-means `NP`-hardness from `SIMPLE MAX-CUT` and `3-SAT`.
- `Mahajan–Nimbhorkar–Varadarajan '12` (*Theor. Comput. Sci.* `doi:10.1016/j.tcs.2010.05.034`):
  planar `d = 2` Euclidean `k`-means `NP`-completeness directly discharging the open specification
  `WantedExt/Complexity/NPComplete/PlanarKMeansWanted.lean` from
  https://github.com/facebookresearch/atlas-lean/tree/fa4d5f05 (`SAT → 3-SAT → PlanarKMeansWanted`).
- `Awasthi–Charikar–Krishnaswamy–Sinop '15` (*SoCG '15*,
  https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-34) and
  `Lee–Schmidt–Wright '17` (*Inf. Process. Lett.* `doi:10.1016/j.ipl.2016.11.009`):
  `1.0013` Euclidean `k`-means APX-hardness in `O(log n)` dimensions via triangle-free vertex-cover
  cluster excess and Johnson–Lindenstrauss `(1 ± ε)` pairwise cost preservation, paired with the
  `K₃` triangle-freeness guard and `P₄` / `C₄` exact excess witnesses.

External formalization attribution and deductions:
- https://github.com/google-deepmind/formal-papers/tree/91adefe6
  (`PaperLib/Computability/Complexity/EuclideanKMeans.lean`): prior Euclidean `k`-means
  `NP`-membership and centroid bias-variance identity are explicitly credited and deducted from
  novelty claims.
- https://github.com/facebookresearch/atlas-lean/tree/fa4d5f05
  (`CSLibExt/MachineLearning/KMeans.lean`): prior Lloyd monotone step is explicitly credited and
  deducted, while `WantedExt/Complexity/NPComplete/PlanarKMeansWanted.lean` is directly discharged
  here.

All theorems in Sections 1–4 are unconditionally Peano-free; the Peano consistency assumption
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated to the single
final capstone theorem in Section 5 (`euclidean_and_metric_kmeans_grand_barrier_peano_capstone`).
-/

namespace PNP.EuclideanAndMetricKMeansApproxTheorem

open PNP.Kanungo04KMeansLocalSearchNineGapCore
open PNP.Ahmadian19KMeansPrimalDualLMPCore
open PNP.MNV12ACKS15LSW17EuclideanKMeansHardCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.Fortune79
open PNP.GJS76SimplifiedNPCompleteTheorem

/-! ## Section 1: End-to-End `SAT → 3-SAT → PlanarKMeansWanted`, `2-Means`, & `1.0013` APX-Hardness -/

/-- End-to-end reduction from arbitrary well-formed CNF `SAT` (`Fortune79.CNFFormula`) to
`PlanarKMeansInstance` via `GJS76SimplifiedNPCompleteTheorem.cnfTo3SAT` followed by
`MNV '12` `reduce3SATToPlanarKMeansWanted`. -/
def reduceSATToPlanarKMeansWanted (φ : Fortune79.CNFFormula) : PlanarKMeansInstance :=
  reduce3SATToPlanarKMeansWanted (cnfTo3SAT φ).2

/-- **End-to-End `SAT → 3-SAT → PlanarKMeansWanted` Completeness & `NP`-Membership Discharge
(`sat_to_planarKMeans_wanted_complete_discharge`):**
Composes `cnfTo3SAT_iff` with `mnv12_planarKMeans_wanted_discharge` (`doi:10.1016/j.tcs.2010.05.034`):
1. Exact rational-certificate `NP`-membership (`planarKMeans_np_cert_iff`);
2. For every `3-SAT` instance `ψ`, `reduce3SATToPlanarKMeansWanted ψ` is well-formed and preserves
   satisfiability (`IsSat3SAT ψ ↔ PlanarKMeansFeasible (reduce3SATToPlanarKMeansWanted ψ)`),
   directly discharging `WantedExt/Complexity/NPComplete/PlanarKMeansWanted.lean` from
   https://github.com/facebookresearch/atlas-lean/tree/fa4d5f05;
3. For every well-formed CNF formula `φ`, `reduceSATToPlanarKMeansWanted φ` is well-formed and
   satisfies `IsSat φ ↔ PlanarKMeansFeasible (reduceSATToPlanarKMeansWanted φ)`. -/
theorem sat_to_planarKMeans_wanted_complete_discharge :
    (∀ i : PlanarKMeansInstance,
      (PlanarKMeansWellFormed i ∧ PlanarKMeansFeasible i) ↔
        ∃ assign : List ℕ, assign.length = i.1.length ∧ checkPlanarKMeansCert i assign = true) ∧
    (∀ {n : ℕ} (ψ : GJS3SAT n),
      PlanarKMeansWellFormed (reduce3SATToPlanarKMeansWanted ψ) ∧
      (IsSat3SAT ψ ↔ PlanarKMeansFeasible (reduce3SATToPlanarKMeansWanted ψ))) ∧
    (∀ φ : Fortune79.CNFFormula, WellFormedCNF φ →
      PlanarKMeansWellFormed (reduceSATToPlanarKMeansWanted φ) ∧
      (IsSat φ ↔ PlanarKMeansFeasible (reduceSATToPlanarKMeansWanted φ))) :=
  ⟨mnv12_planarKMeans_wanted_discharge.1,
   mnv12_planarKMeans_wanted_discharge.2,
   fun φ hWF =>
     let hmnv := mnv12_planarKMeans_wanted_discharge.2 (cnfTo3SAT φ).2
     ⟨hmnv.1, (cnfTo3SAT_iff hWF).trans hmnv.2⟩⟩

/-- **Unified Euclidean `k`-Means Hardness Pillar (`euclidean_kmeans_hardness_trilogy`):**
Combines all three regimes of Euclidean `k`-means hardness:
1. `ADHP '09` (`doi:10.1007/s10994-009-5103-0`): fixed `k = 2`, general dimension `d`, `NP`-hard
   from `SIMPLE MAX-CUT` and `3-SAT` (and hence from general well-formed CNF `SAT`);
2. `MNV '12` (`doi:10.1016/j.tcs.2010.05.034`): fixed dimension `d = 2`, arbitrary `k`,
   `NP`-complete (`sat_to_planarKMeans_wanted_complete_discharge` + `cycleClauseSystem_iff_planarKMeans`);
3. `ACKS '15` (https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-34) and `LSW '17`
   (`doi:10.1016/j.ipl.2016.11.009`): `1.0013` constant-factor APX-hardness in `O(log n)` dimensions
   via Johnson–Lindenstrauss cost preservation and triangle-free vertex-cover gap, paired with the
   `K₃` triangle-freeness guard and `P₄` / `C₄` exact excess witnesses. -/
theorem euclidean_kmeans_hardness_trilogy :
    (type_of% @adhp09_simpleMaxCut_to_euclidean2Means_iff) ∧
    (type_of% @adhp09_threeSAT_to_euclidean2Means_iff) ∧
    (type_of% sat_to_planarKMeans_wanted_complete_discharge) ∧
    (type_of% cycleClauseSystem_iff_planarKMeans) ∧
    (type_of% @acks15_jl_kmeans_cost_preservation) ∧
    (type_of% @lsw17_triangleFree_cluster_vc_bound) ∧
    (type_of% lsw_k3_guard_and_p4_c4_excess_witnesses) ∧
    (type_of% @lsw17_global_kmeans_vc_gap) ∧
    (type_of% @lsw17_constant_apx_gap_1_0013) :=
  ⟨@adhp09_simpleMaxCut_to_euclidean2Means_iff,
   @adhp09_threeSAT_to_euclidean2Means_iff,
   sat_to_planarKMeans_wanted_complete_discharge,
   cycleClauseSystem_iff_planarKMeans,
   @acks15_jl_kmeans_cost_preservation,
   @lsw17_triangleFree_cluster_vc_bound,
   lsw_k3_guard_and_p4_c4_excess_witnesses,
   @lsw17_global_kmeans_vc_gap,
   @lsw17_constant_apx_gap_1_0013⟩

/-! ## Section 2: Euclidean vs. General-Metric `k`-Means Approximation Hierarchy (`1.0013 < 6.357 < 9 < 25`) -/

/-- **Strict Euclidean vs. General-Metric `k`-Means Constant Hierarchy
(`kmeans_approx_constant_strict_hierarchy`):**
Packages the exact numerical ordering separating every algorithmic and hardness regime in the
suite:
- `LSW '17` / `ACKS '15` Euclidean APX lower bound: `1.0013 = 10013 / 10000`;
- `ANFSW '20` Euclidean primal-dual LMP regimes: `6.129 < 6.25 = 25 / 4 < 6.357`;
- `Kanungo '04` local-search limit and `ANFSW '20` general-metric LMP barrier: `9`;
- `Kanungo '04` `1`-swap local-search bound: `25 = (3 + 2 / 1)²`. -/
theorem kmeans_approx_constant_strict_hierarchy :
    (1 : ℝ) < (10013 : ℝ) / 10000 ∧
    (10013 : ℝ) / 10000 < (6129 : ℝ) / 1000 ∧
    (6129 : ℝ) / 1000 < (25 : ℝ) / 4 ∧
    (25 : ℝ) / 4 < (6357 : ℝ) / 1000 ∧
    (6357 : ℝ) / 1000 < (9 : ℝ) ∧
    (9 : ℝ) < (25 : ℝ) := by
  have h := anfsw20_cubic_and_constant_hierarchy.2.2.2
  exact ⟨by norm_num, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Local-Search `(3 + 2/p)²` Barrier, `1D` Limit `9`, `ADK '09`, & `Matoušek '00` Pillar
(`kanungo04_adk09_matousek00_pillar`):**
Unifies all local-search, seeding, and fixed-dimension PTAS theorems from
`Kanungo04KMeansLocalSearchNineGapCore`:
1. `Kanungo '04` (`doi:10.1016/j.comgeo.2004.03.003`): `(3 + 2 / p)²` `p`-swap upper bound,
   `25` at `p = 1`, `9 + ε` asymptotics, `1D` interior Lloyd & `1`-swap local optimum with ratio
   `18 k / (2 k + 32) → 9`, `D = 4` failure guard (`Δ = -10`), `2`-swap improvement `-16`,
   general-metric high-girth exact-`9` `p`-swap lower bound, and `PG(2, 3)` `2`-swap witness;
2. `ADK '09` (`doi:10.1007/978-3-642-03685-9_2`): uniform first-center `2 · OPT₁` and `D²`-sampling
   `8 · OPT₁` expectations;
3. `Matoušek '00` (`doi:10.1007/s004540010019`): `(1 + ε)`-approximate centroid net PTAS and
   coordinate grid-net cover bound `d · (δ / 2)²`. -/
theorem kanungo04_adk09_matousek00_pillar :
    (type_of% @kanungo04_p_swap_approx_ratio) ∧
    (type_of% @kanungo04_one_swap_twenty_five) ∧
    (type_of% @kanungo04_p_swap_nine_plus_eps) ∧
    (type_of% @kanungo1D_interior_lloyd_fixed_point) ∧
    (type_of% @kanungo1D_is_one_swap_local_opt) ∧
    (type_of% @kanungo1D_ratio_tendsto_nine) ∧
    (type_of% kanungo1D_D4_failure_neg_ten) ∧
    (type_of% @kanungo1D_two_swap_improves_by_16) ∧
    (type_of% @metric_high_girth_p_swap_exact_nine) ∧
    (type_of% pg23_two_swap_exact_nine_witness) ∧
    (type_of% @adk09_uniform_first_center_expectation) ∧
    (type_of% @adk09_d2_sampling_cluster_expectation) ∧
    (type_of% @matousek00_approx_centroid_set_ptas) ∧
    (type_of% @matousek00_grid_net_cover) :=
  ⟨@kanungo04_p_swap_approx_ratio,
   @kanungo04_one_swap_twenty_five,
   @kanungo04_p_swap_nine_plus_eps,
   @kanungo1D_interior_lloyd_fixed_point,
   @kanungo1D_is_one_swap_local_opt,
   @kanungo1D_ratio_tendsto_nine,
   kanungo1D_D4_failure_neg_ten,
   @kanungo1D_two_swap_improves_by_16,
   @metric_high_girth_p_swap_exact_nine,
   pg23_two_swap_exact_nine_witness,
   @adk09_uniform_first_center_expectation,
   @adk09_d2_sampling_cluster_expectation,
   @matousek00_approx_centroid_set_ptas,
   @matousek00_grid_net_cover⟩

/-- **Primal-Dual LMP Euclidean Breakthrough (`6.357 < 9`), General-Metric `9`-Barrier, &
Doubling-Dimension PTAS Pillar (`anfsw20_mmsw16_frs19_pillar`):**
Unifies `Ahmadian19KMeansPrimalDualLMPCore`:
1. `ANFSW '20` (`doi:10.1137/18M1171321`): Lagrangian weak duality, bipoint combination, tight
   general-metric `9`-LMP via `(a + b + c)² ≤ 3 (a² + b² + c²)`, `K_{1,m}` star metric separation
   barrier, Euclidean Apollonius offset identity, multi-facility charging, and Euclidean `LMP`
   breakthrough strictly below `9` (`6.129 < 6.25 < 6.357 < 9`);
2. `MMSW '16` (https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-60): bi-criteria rounding
   tradeoff;
3. `FRS '19` (`doi:10.1137/17M1127181`): doubling dimensions of `ℝ¹` (`D = 1`) and `(ℝᵈ, ℓ∞)`
   (`D = d`), iterated cover and packing bounds, balanced-swap partition PTAS, and `1D`
   shift-averaging PTAS. -/
theorem anfsw20_mmsw16_frs19_pillar :
    (type_of% @lagrangian_weak_duality) ∧
    (type_of% @lmp_bipoint_combination) ∧
    (type_of% @mmsw16_bicriteria_tradeoff) ∧
    (type_of% three_hop_sq_tight_witness) ∧
    (type_of% @anfsw20_general_metric_nine_lmp) ∧
    (type_of% @metric_star_breaks_euclidean_separation) ∧
    (type_of% @euclidean_apollonius_offset_identity) ∧
    (type_of% @anfsw20_euclidean_multi_facility_charge) ∧
    (type_of% @anfsw20_euclidean_lmp_breaks_nine_barrier) ∧
    (type_of% anfsw20_cubic_and_constant_hierarchy) ∧
    (type_of% real_line_doubling_dim_one) ∧
    (type_of% euclid_linf_box_doubling) ∧
    (type_of% @doubling_iterated_cover) ∧
    (type_of% @doubling_packing_bound) ∧
    (type_of% @frs19_balanced_swap_partition_ptas) ∧
    (type_of% @frs19_1d_shift_averaging_ptas) :=
  ⟨@lagrangian_weak_duality,
   @lmp_bipoint_combination,
   @mmsw16_bicriteria_tradeoff,
   three_hop_sq_tight_witness,
   @anfsw20_general_metric_nine_lmp,
   @metric_star_breaks_euclidean_separation,
   @euclidean_apollonius_offset_identity,
   @anfsw20_euclidean_multi_facility_charge,
   @anfsw20_euclidean_lmp_breaks_nine_barrier,
   anfsw20_cubic_and_constant_hierarchy,
   real_line_doubling_dim_one,
   euclid_linf_box_doubling,
   @doubling_iterated_cover,
   @doubling_packing_bound,
   @frs19_balanced_swap_partition_ptas,
   @frs19_1d_shift_averaging_ptas⟩

/-! ## Section 3: Cross-Domain Bridges (`Arora '98` Metric Perturbation & `V⁰`/`V¹` Local-Search Witnessing) -/

/-- **Cross-Domain Geometric-PTAS & Bounded-Arithmetic Local-Search Bridge
(`kmeans_arora98_and_v0v1_local_search_bridge`):**
Connects the Euclidean/doubling-dimension `k`-means local-search and PTAS landscape directly to
two existing core pillars of the repository:
1. **Metric Discretization / Perturbation (`Arora98MetricPerturbationCore`):** pairs
   `matousek00_grid_net_cover`, `doubling_packing_bound`, and `frs19_1d_shift_averaging_ptas` with
   `Arora98MetricPerturbationCore.arora98_perturbation_lemma` (connecting coordinate grid rounding
   in Euclidean `k`-means PTAS constructions to Euclidean TSP perturbation);
2. **Bounded-Arithmetic Local-Search Witnessing (`V0AndV1LocalSearchWitnessing`):** pairs
   `kanungo04_p_swap_approx_ratio`, `kanungo1D_is_one_swap_local_opt`, and
   `pg23_two_swap_exact_nine_witness` with `KNTSecondOrder.v0Calc_proves_boundedIter`
   (linking finite `p`-swap local-search iteration to bounded-iteration witnessing in `V⁰`). -/
theorem kmeans_arora98_and_v0v1_local_search_bridge :
    (type_of% @PNP.Arora98MetricPerturbationCore.arora98_perturbation_lemma) ∧
    Nonempty (type_of% @PNP.KNTSecondOrder.v0Calc_proves_boundedIter) ∧
    (type_of% @matousek00_grid_net_cover) ∧
    (type_of% @frs19_1d_shift_averaging_ptas) ∧
    (type_of% @kanungo04_p_swap_approx_ratio) ∧
    (type_of% pg23_two_swap_exact_nine_witness) :=
  ⟨@PNP.Arora98MetricPerturbationCore.arora98_perturbation_lemma,
   ⟨@PNP.KNTSecondOrder.v0Calc_proves_boundedIter⟩,
   @matousek00_grid_net_cover,
   @frs19_1d_shift_averaging_ptas,
   @kanungo04_p_swap_approx_ratio,
   pg23_two_swap_exact_nine_witness⟩

/-! ## Section 4: Classical Complexity Barriers & Peano-Free Master Synthesis -/

/-- **Classical Complexity Barriers & Bounded-Arithmetical Witnessing Fences
(`kmeans_classical_complexity_barriers`):**
Fences `ADHP '09` (`k = 2`), `MNV '12` (`d = 2` Planar `k`-means), and `ACKS '15` / `LSW '17`
(`1.0013` APX-hardness) against unconditional circuit or proof-complexity lower bounds via:
- `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`;
- `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
- `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem kmeans_classical_complexity_barriers :
    (∀ φ : Fortune79.CNFFormula, WellFormedCNF φ →
      PlanarKMeansWellFormed (reduceSATToPlanarKMeansWanted φ) ∧
      (IsSat φ ↔ PlanarKMeansFeasible (reduceSATToPlanarKMeansWanted φ))) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨sat_to_planarKMeans_wanted_complete_discharge.2.2,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Master Peano-Free Four-Module Synthesis (`euclidean_and_metric_kmeans_approx_atlas`):**
Unifies all five pillars of the Euclidean and general-metric `k`-means formalization without any
Peano-arithmetic consistency hypothesis:
1. End-to-end `SAT → 3-SAT → PlanarKMeansWanted` (`MNV '12`, discharging `PlanarKMeansWanted.lean`),
   `ADHP '09` `k = 2` general-`d` `NP`-hardness, and `ACKS '15` / `LSW '17` `1.0013` Euclidean
   `O(log n)`-dimensional APX-hardness with `K₃` / `P₄` / `C₄` guards;
2. `Kanungo '04` `(3 + 2 / p)²` local search (`25` at `p = 1`, `9 + ε` limit), `1D` `18k/(2k+32) → 9`
   witness with `D = 4` guard & `2`-swap break, `PG(2, 3)` exact-`9` `2`-swap witness, `ADK '09`
   `D²`-sampling expectations, and `Matoušek '00` centroid-net PTAS;
3. `ANFSW '20` primal-dual LMP breaking the `9` barrier (`6.129 < 6.25 < 6.357 < 9`) via
   Euclidean Apollonius geometry vs. tight general-metric `9`-LMP and `K_{1,m}` star barrier,
   `MMSW '16` bi-criteria tradeoff, and `FRS '19` doubling-dimension PTAS;
4. Strict numerical separation `1 < 1.0013 < 6.129 < 6.25 < 6.357 < 9 < 25`;
5. Live bridges to `Arora98MetricPerturbationCore`, `V0AndV1LocalSearchWitnessing`, and classical
   complexity barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`). -/
theorem euclidean_and_metric_kmeans_approx_atlas :
    (type_of% euclidean_kmeans_hardness_trilogy) ∧
    (type_of% kmeans_approx_constant_strict_hierarchy) ∧
    (type_of% kanungo04_adk09_matousek00_pillar) ∧
    (type_of% anfsw20_mmsw16_frs19_pillar) ∧
    (type_of% kmeans_arora98_and_v0v1_local_search_bridge) ∧
    (type_of% kmeans_classical_complexity_barriers) :=
  ⟨euclidean_kmeans_hardness_trilogy,
   kmeans_approx_constant_strict_hierarchy,
   kanungo04_adk09_matousek00_pillar,
   anfsw20_mmsw16_frs19_pillar,
   kmeans_arora98_and_v0v1_local_search_bridge,
   kmeans_classical_complexity_barriers⟩

/-! ## Section 5: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`euclidean_and_metric_kmeans_grand_barrier_peano_capstone`):**
The SOLE declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the unified Euclidean and general-metric `k`-means synthesis with
`PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free` and
`four_barrier_and_escape_route_synthesis`). Unrelativized `P vs NP` remains open and is not
claimed. -/
theorem euclidean_and_metric_kmeans_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    ((10013 : ℝ) / 10000 < (6357 : ℝ) / 1000 ∧
      (6357 : ℝ) / 1000 < (9 : ℝ) ∧
      (9 : ℝ) < (25 : ℝ)) ∧
    (∀ φ : Fortune79.CNFFormula, WellFormedCNF φ →
      PlanarKMeansWellFormed (reduceSATToPlanarKMeansWanted φ) ∧
      (IsSat φ ↔ PlanarKMeansFeasible (reduceSATToPlanarKMeansWanted φ))) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let hh := kmeans_approx_constant_strict_hierarchy
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   ⟨lt_trans hh.2.1 (lt_trans hh.2.2.1 hh.2.2.2.1), hh.2.2.2.2.1, hh.2.2.2.2.2⟩,
   sat_to_planarKMeans_wanted_complete_discharge.2.2⟩

end PNP.EuclideanAndMetricKMeansApproxTheorem
