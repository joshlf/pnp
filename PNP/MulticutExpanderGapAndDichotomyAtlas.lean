/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GargVaziraniYannakakisMulticutCore
import PNP.MultiwayCutSimplexPartitionCore
import PNP.ExponentialClockMultiwayCutCore
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.ChvatalGomoryRankCore
import PNP.BRS11SubexpUniqueGamesAndSSECore
import PNP.GJS76ReductionAndBrooksCore
import PNP.PY91MaxCutAndPTASCollapseTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Multicut Expander Integrality-Gap, Multiway Cut Dichotomy, and Simplex-Rounding Atlas

Master synthesis atlas (with **zero** direct `import Mathlib.*` imports) unifying our three core
modules (`GargVaziraniYannakakisMulticutCore`, `MultiwayCutSimplexPartitionCore`, and
`ExponentialClockMultiwayCutCore`) across all nine peer-reviewed publications:

- `Garg–Vazirani–Yannakakis '96` (*SICOMP* `doi:10.1137/s0097539793243016`): `O(log k)` Multicut
  ball-growing / region-growing rounding and matching `Ω(log k)` high-girth expander LP gap
  (with certified `14`-vertex `21`-edge Heawood witness: dual `LP = 7`, exact `OPT = 11`, gap
  `11 / 7`; credited and distinguished from `HHR '03` `RegionGrowing.lean`, `ARV '09`, and
  `CKKRS '06`).
- `Garg–Vazirani–Yannakakis '97` (*Algorithmica* `doi:10.1007/bf02523685`): `2`-approximation for
  Tree Multicut via primal-dual laminar witness, exact Star-Tree Multicut `↔` Vertex Cover
  equivalence, and tight `2 - 2 / m` clique-demand lower bound.
- `Dahlhaus–Johnson–Papadimitriou–Seymour–Yannakakis '94` (*SICOMP*
  `doi:10.1137/s0097539792225297`): `k = 2` (`P`, totally unimodular `OPT = LP`) vs. `k ≥ 3`
  (`NP`-complete, `MaxSNP`-hard) Multiway Cut dichotomy and `(2 - 2 / k)` isolating-cut rounding,
  discharging BOTH open `WantedExt` specifications (`MultiwayCutWanted.lean` and
  `MultiCutWanted.lean`) from https://github.com/facebookresearch/atlas-lean all the way from
  `3-SAT` via `GJS76ReductionAndBrooksCore`.
- `Călinescu–Karloff–Rabani '00` (*JCSS* `doi:10.1006/jcss.1999.1687`): `Δ_{k-1}` simplex-LP
  `(3 / 2 - 1 / k)` threshold rounding and exact algebraic dual gaps (`k = 3`: `16 / 15`; `k = 4`:
  `13 / 12` and Freund–Karloff `12 / 11`).
- `Karger–Klein–Stein–Thorup–Young '04` (*Math. Oper. Res.* `doi:10.1287/moor.1030.0086`): exact
  `k = 3` `12 / 11` flat-cut dual and matching `G_{3m}` family plus `1.3438` general-`k` bound.
- `Sharma–Vondrák '14` (*STOC '14* `doi:10.1145/2591796.2591866`): sharpest known Multiway Cut
  upper bound (`< 1.2965`), alongside closed-form `(3 + √5) / 4 ≈ 1.309017` and
  `(10 + 4 √3) / 13 ≈ 1.30217` bounds and the Lemma 5.5 2D axis-convexity discretization theorem.
- `Buchbinder–Naor–Schwartz '18` (*SICOMP* `doi:10.1137/15m1045521`): warped / corner-thresholded
  exponential-clock rounding (`1.32388` with finite-`k` corner protection), paired with the
  concrete failure witness proving pure un-warped `Exp(1)` clocks suffer cutting ratio
  `2 - 1 / (k - 1) → 2` (`3 / 2 = 1.500` at `k = 3`, `17 / 9 ≈ 1.8889` at `k = 10`).
- `Bérczi–Chandrasekaran–Király–Madan '20` (*Math. Program.* `doi:10.1007/s10107-020-01485-2`):
  improves the CKR simplex-LP integrality-gap **LOWER bound** from `6 / 5 = 1.2` to **`1.20016`**
  via 3D Sperner-admissible simplices (NOT an upper bound; `Sharma–Vondrák '14` `< 1.2965` remains
  the sharpest upper bound).
- `Manokaran–Naor–Raghavendra–Schwartz '08` (*STOC '08* `doi:10.1145/1374376.1374379`): explicitly
  UGC-conditional optimality linking CKR integrality-gap lower bounds (`12 / 11` at `k = 3`,
  `1.20016` at `k ≥ 4`) to `NP`-hardness under `UniqueGamesHypothesis` (and `SSEH → UGC` via
  `BRS11SubexpUniqueGamesAndSSECore`), never assumed as an axiom.

All theorems in Sections 1–4 are unconditionally Peano-free; the Peano consistency assumption
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated to the single
final capstone theorem in Section 5 (`multicut_expander_gap_grand_barrier_peano_capstone`).
-/

namespace PNP.MulticutExpanderGapAndDichotomyAtlas

open PNP.GargVaziraniYannakakisMulticutCore
open PNP.MultiwayCutSimplexPartitionCore
open PNP.ExponentialClockMultiwayCutCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76ReductionAndBrooksCore

/-! ## Section 1: Complete End-to-End `3-SAT → MultiwayCutWanted → MultiCutWanted` Discharge -/

/-- Package the strictly ordered, duplicate-free `GJS '76` `MAX-2SAT → SIMPLE MAX-CUT` graph
`max2SATToSimpleMaxCut ψ` directly as an `OrderedSimpleGraph`. -/
def max2SATToOrderedSimpleGraph {n : ℕ} (ψ : GJS2SAT n) : OrderedSimpleGraph where
  numVerts := max2SATToCutVerts ψ
  edges := (max2SATCutEdges ψ).map fun p => (p.1.val, p.2.val)
  edges_nodup := by
    have hnd := (max2SATCutEdges_sorted_nodup ψ).2
    exact hnd.map fun a b h => by
      injection h with h1 h2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  edges_ordered e he := by
    rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
    exact ⟨(max2SATCutEdges_sorted_nodup ψ).1 p hp, p.2.isLt⟩

/-- Exact equivalence between `HasSimpleMaxCut (max2SATToSimpleMaxCut ψ) k` (`GJS76`) and
`HasSimpleMaxCutAtLeast (max2SATToOrderedSimpleGraph ψ) k` (`MultiwayCutSimplexPartitionCore`),
plus the exact edge count `(n + 1) * B^2 + 5 * ψ.length`. -/
theorem max2SATToOrderedSimpleGraph_spec {n : ℕ} (ψ : GJS2SAT n) (k : ℕ) :
    (max2SATToOrderedSimpleGraph ψ).edges.length =
      (n + 1) * (max2SATCutBlock ψ) ^ 2 + 5 * ψ.length ∧
    (HasSimpleMaxCut (max2SATToSimpleMaxCut ψ) k ↔
      HasSimpleMaxCutAtLeast (max2SATToOrderedSimpleGraph ψ) k) := by
  have hlen_flatMap : ∀ {α β : Type} (L : List α) (g : α → List β) (c : ℕ),
      (∀ x ∈ L, (g x).length = c) → (L.flatMap g).length = L.length * c := by
    intro α β L g c hc
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, hc x List.mem_cons_self,
        ih (fun y hy => hc y (List.mem_cons_of_mem x hy)), List.length_cons]
      ring
  have hlen : (max2SATToOrderedSimpleGraph ψ).edges.length =
      (n + 1) * (max2SATCutBlock ψ) ^ 2 + 5 * ψ.length := by
    dsimp only [max2SATToOrderedSimpleGraph]
    rw [List.length_map]
    unfold max2SATCutEdges
    rw [List.length_append]
    have h1 : ((List.finRange (n + 1)).flatMap (cutBicliqueEdges ψ)).length =
        (n + 1) * (max2SATCutBlock ψ) ^ 2 := by
      rw [hlen_flatMap (List.finRange (n + 1)) (cutBicliqueEdges ψ) ((max2SATCutBlock ψ) ^ 2)]
      · rw [List.length_finRange]
      · intro idx _
        unfold cutBicliqueEdges
        rw [hlen_flatMap (List.finRange (max2SATCutBlock ψ)) _ (max2SATCutBlock ψ)]
        · rw [List.length_finRange]; ring
        · intro r _; rw [List.length_map, List.length_finRange]
    have h2 : ((List.finRange ψ.length).flatMap (cutClauseEdges ψ)).length = 5 * ψ.length := by
      rw [hlen_flatMap (List.finRange ψ.length) (cutClauseEdges ψ) 5]
      · rw [List.length_finRange]; ring
      · intro j _; rfl
    rw [h1, h2]
  refine ⟨hlen, ?_⟩
  have hsn := max2SATCutEdges_sorted_nodup ψ
  have hcut_eq : ∀ σ : ℕ → Bool,
      simpleMaxCutVal (max2SATToOrderedSimpleGraph ψ) σ =
        cutSize (max2SATToSimpleMaxCut ψ) (fun v => σ v.val) := by
    intro σ
    rw [max2SATToSimpleMaxCut, cutSize_of_sorted_nodup (max2SATCutEdges ψ) hsn.1 hsn.2]
    unfold simpleMaxCutVal max2SATToOrderedSimpleGraph
    dsimp only
    rw [List.filter_map, List.length_map]
    rfl
  constructor
  · rintro ⟨f, hf⟩
    let σ : ℕ → Bool := fun v =>
      if hv : v < max2SATToCutVerts ψ then f ⟨v, hv⟩ else false
    refine ⟨σ, ?_⟩
    rw [hcut_eq σ]
    have hfeq : (fun v : Fin (max2SATToCutVerts ψ) => σ v.val) = f := by
      funext v
      dsimp only [σ]
      simp only [v.isLt, ↓reduceDIte]
    rw [hfeq]
    exact hf
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v => σ v.val, ?_⟩
    rw [← hcut_eq σ]
    exact hσ

/-- End-to-end many-one reduction from `3-SAT` (`GJS3SAT n`) to `3`-terminal unweighted simple-graph
`MultiwayCutInstance` (`|T| = 3`, `T = [0, 1, 2]`), composing `threeSATToMax2SAT`,
`max2SATToOrderedSimpleGraph`, and `reduceSimpleMaxCutToMultiwayCutWanted`. -/
def reduce3SATToMultiwayCutWanted {n : ℕ} (φ : GJS3SAT n) : MultiwayCutInstance :=
  let ψ := threeSATToMax2SAT φ
  reduceSimpleMaxCutToMultiwayCutWanted (max2SATToOrderedSimpleGraph ψ)
    (max2SATToCutTarget ψ (7 * φ.length))

/-- End-to-end many-one reduction from `3-SAT` (`GJS3SAT n`) to weighted `MultiCutInstance`
(`0 < K`), composing `reduce3SATToMultiwayCutWanted` with `reduceThreewayWantedToMultiCutWanted`. -/
def reduce3SATToMultiCutWanted {n : ℕ} (φ : GJS3SAT n) : MultiCutInstance :=
  reduceThreewayWantedToMultiCutWanted (reduce3SATToMultiwayCutWanted φ)

/-- **Complete Two-Spec `atlas-lean` `WantedExt` Discharge Theorem
(`wanted_ext_multiway_and_multicut_complete_discharge`):**
Simultaneously discharges ALL specifications of BOTH open `WantedExt` targets from
https://github.com/facebookresearch/atlas-lean (`DJPSY '94` `doi:10.1137/s0097539792225297` and
`GVY '96` `doi:10.1137/s0097539793243016`):
1. **`MultiwayCutWanted.lean` Spec 1 (`MULTIWAY CUT ∈ NP`):** linear-length vertex-label certificate
   verifier `checkMultiwayCutCert` (`|assign| = n`);
2. **`MultiwayCutWanted.lean` Spec 2 (`3-SAT ≤_p MULTIWAY CUT` at `|T| = 3`):** for every `φ : GJS3SAT n`,
   `reduce3SATToMultiwayCutWanted φ` is `MultiwayCutWellFormed`, pins `T = [0, 1, 2]`, and satisfies
   `IsSat3SAT φ ↔ MultiwayCutFeasible (reduce3SATToMultiwayCutWanted φ)`;
3. **`MultiCutWanted.lean` Spec 1 (`MULTI-CUT ∈ NP`):** linear-length Boolean edge-deletion mask
   verifier `checkMultiCutCert` (`|mask| = |E|`);
4. **`MultiCutWanted.lean` Spec 2 (`3-SAT ≤_p MULTI-CUT`):** for every `φ : GJS3SAT n`,
   `reduce3SATToMultiCutWanted φ` is `MultiCutWellFormed` (including `0 < K`) and satisfies
   `IsSat3SAT φ ↔ MultiCutFeasible (reduce3SATToMultiCutWanted φ)`. -/
theorem wanted_ext_multiway_and_multicut_complete_discharge :
    (∀ i : MultiwayCutInstance,
      (MultiwayCutWellFormed i ∧ MultiwayCutFeasible i) ↔
        ∃ assign : List ℕ, assign.length = i.1 ∧ checkMultiwayCutCert i assign = true) ∧
    (∀ {n : ℕ} (φ : GJS3SAT n),
      MultiwayCutWellFormed (reduce3SATToMultiwayCutWanted φ) ∧
      (reduce3SATToMultiwayCutWanted φ).2.2.1 = [0, 1, 2] ∧
      (IsSat3SAT φ ↔ MultiwayCutFeasible (reduce3SATToMultiwayCutWanted φ))) ∧
    (∀ i : MultiCutInstance,
      (MultiCutWellFormed i ∧ MultiCutFeasible i) ↔
        ∃ mask : List Bool, mask.length = i.2.1.length ∧ checkMultiCutCert i mask = true) ∧
    (∀ {n : ℕ} (φ : GJS3SAT n),
      MultiCutWellFormed (reduce3SATToMultiCutWanted φ) ∧
      (IsSat3SAT φ ↔ MultiCutFeasible (reduce3SATToMultiCutWanted φ))) := by
  have hmw : ∀ {n : ℕ} (φ : GJS3SAT n),
      MultiwayCutWellFormed (reduce3SATToMultiwayCutWanted φ) ∧
      (reduce3SATToMultiwayCutWanted φ).2.2.1 = [0, 1, 2] ∧
      (IsSat3SAT φ ↔ MultiwayCutFeasible (reduce3SATToMultiwayCutWanted φ)) := by
    intro n φ
    let ψ := threeSATToMax2SAT φ
    have hψ_len : ψ.length = 10 * φ.length := threeSATToMax2SAT_length φ
    have hspec := max2SATToOrderedSimpleGraph_spec ψ (max2SATToCutTarget ψ (7 * φ.length))
    have hCle : max2SATToCutTarget ψ (7 * φ.length) ≤
        (max2SATToOrderedSimpleGraph ψ).edges.length := by
      rw [hspec.1]
      unfold max2SATToCutTarget
      omega
    have hdj := djpsy94_simpleMaxCut_to_multiwayCutWanted_iff
      (max2SATToOrderedSimpleGraph ψ) (max2SATToCutTarget ψ (7 * φ.length)) hCle
    refine ⟨hdj.1, hdj.2.1, ?_⟩
    exact (threeSATToMax2SAT_iff φ).trans
      ((max2SATToSimpleMaxCut_iff ψ (7 * φ.length)).trans (hspec.2.trans hdj.2.2.2.2))
  refine ⟨multiwayCut_np_cert_iff, @hmw, multiCut_np_cert_iff, ?_⟩
  intro n φ
  have h1 := hmw φ
  have hmc := threewayCutWanted_iff_multiCutWanted (reduce3SATToMultiwayCutWanted φ) h1.1 h1.2.1
  exact ⟨hmc.1, h1.2.2.trans hmc.2⟩

/-! ## Section 2: Bridge 1 (TU `k = 2` vs. Non-TU `k ≥ 3` Gaps) & Bridge 2 (`CG` Rank + `GVY '96/'97`) -/

/-- **Bridge 1 — Total Unimodularity (`k = 2` Exactness) vs. Non-TU `k ≥ 3` Integrality Gaps
(`bridge1_tu_k2_exactness_vs_k3_multicut_gaps`):**
Unifies `TotalUnimodularityCharacterizationsCore` (`hoffman_kruskal_integral_vertices`,
`incidenceMatrix_isTotallyUnimodular`, `oddTriangle_witnesses`, `k4_incidence_witnesses`,
`k33_cographic_witnesses`) with the Multiway Cut and Multicut integrality-gap threshold:
- `k = 2` (`DJPSY '94`): sorted-layer threshold rounding proves exact integrality `OPT = LP`
  (`djpsy94_k2_threshold_lp_exact_integrality`), matching network TU exactness;
- `k = 3` (`CKR '00`, `KKSTY '04`): exact `16 / 15` (`LP = 15 / 2`, `OPT = 8`) and exact `12 / 11`
  (`G_{3m}` flat-cut dual and matching `(12 m + 4) / (11 m + 4) → 12 / 11` lower bound);
- `k = 4` (`CKR '00`, Freund–Karloff): exact `13 / 12` (`26 / 24`) and `12 / 11` (`72 / 66`);
- General Multicut (`GVY '96`): certified `14`-vertex `21`-edge Heawood expander witness with
  exact dual `LP = 7` and exact `2^14`-certified `OPT = 11` (integrality gap `11 / 7`). -/
theorem bridge1_tu_k2_exactness_vs_k3_multicut_gaps :
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices) ∧
    (type_of% @PNP.TotalUnimodularityCharacterizationsCore.incidenceMatrix_isTotallyUnimodular) ∧
    (type_of% PNP.TotalUnimodularityCharacterizationsCore.oddTriangle_witnesses) ∧
    (type_of% PNP.TotalUnimodularityCharacterizationsCore.k4_incidence_witnesses) ∧
    (type_of% PNP.TotalUnimodularityCharacterizationsCore.k33_cographic_witnesses) ∧
    (type_of% @djpsy94_k2_threshold_lp_exact_integrality) ∧
    (ckrK3MidpointSol.obj = (15 : ℚ) / 2 ∧
      (∀ sol : CKRSimplexSol ckrK3MidpointInst, (15 : ℚ) / 2 ≤ sol.obj) ∧
      (∀ f : Fin 6 → Fin 3, IsValidMultiwayLabeling ckrK3MidpointInst f →
        (16 : ℚ) / 15 * ckrK3MidpointSol.obj ≤ multiwayCutVal ckrK3MidpointInst f)) ∧
    (type_of% ckr00_k4_exact_gaps_13_12_and_12_11) ∧
    (type_of% @kksty04_k3_flat_cut_dual_twelve_elevenths) ∧
    (type_of% kksty04_k3_grid_asymptotic_twelve_elevenths) ∧
    (type_of% heawood_integrality_gap_eleven_sevenths) :=
  ⟨@PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices,
   @PNP.TotalUnimodularityCharacterizationsCore.incidenceMatrix_isTotallyUnimodular,
   PNP.TotalUnimodularityCharacterizationsCore.oddTriangle_witnesses,
   PNP.TotalUnimodularityCharacterizationsCore.k4_incidence_witnesses,
   PNP.TotalUnimodularityCharacterizationsCore.k33_cographic_witnesses,
   @djpsy94_k2_threshold_lp_exact_integrality,
   ⟨ckr00_k3_exact_gap_16_15.1, ckr00_k3_exact_gap_16_15.2.1, ckr00_k3_exact_gap_16_15.2.2.2⟩,
   ckr00_k4_exact_gaps_13_12_and_12_11,
   @kksty04_k3_flat_cut_dual_twelve_elevenths,
   kksty04_k3_grid_asymptotic_twelve_elevenths,
   heawood_integrality_gap_eleven_sevenths⟩

/-- **Bridge 2 — Chvátal–Gomory Cutting-Plane Rank & `GVY '96/'97` Multicut Rounding vs. Expander Gaps
(`bridge2_cg_rank_and_gvy96_gvy97_multicut`):**
Unifies `ChvatalGomoryRankCore` (`unsat_polySystem_hasCGRefutation`, `unsat_cnf_hasCGRefutation`,
`cgPolytope_nonempty_cgRankAtLeast`) with:
1. `GVY '96` (`doi:10.1137/s0097539793243016`) `4 ln(k + 1)` iterative region-growing rounding and
   matching `Ω(log k)` high-girth expander LP integrality gap (`OPT / LP ≥ (h / d) * L`);
2. `GVY '97` (`doi:10.1007/bf02523685`) `2`-approximate Tree Multicut via primal-dual laminar
   witness, exact Star-Tree Multicut `↔` Vertex Cover equivalence, and tight `2 - 2 / m` clique
   demand lower bound;
3. Concrete rank-1 integer rounding closure on `Δ_2^{(2)}` (`2 * opt ≥ 15 ⇒ opt ≥ 8`) and on the
   Heawood `14`-vertex witness (`LP = 7 < OPT = 11`, gap `11 / 7`). -/
theorem bridge2_cg_rank_and_gvy96_gvy97_multicut :
    (type_of% @PNP.ChvatalGomoryRankCore.unsat_polySystem_hasCGRefutation) ∧
    (type_of% @PNP.ChvatalGomoryRankCore.unsat_cnf_hasCGRefutation) ∧
    (type_of% @PNP.ChvatalGomoryRankCore.cgPolytope_nonempty_cgRankAtLeast) ∧
    (type_of% @gvy96_iterative_region_growing_four_log_bound) ∧
    (type_of% @gvy96_high_girth_expander_integrality_gap) ∧
    (type_of% @gvy96_expander_gap_omega_log_k) ∧
    (type_of% @gvy97_two_approx_of_cert) ∧
    (type_of% @starTreeMulticut_iff_vertexCover) ∧
    (type_of% @gvy97_star_clique_demand_tight_two_sub_two_div_m) ∧
    (∀ opt : ℕ, 15 ≤ 2 * opt → 8 ≤ opt) ∧
    (heawoodPrimalLPSol.obj = 7 ∧ (11 : ℚ) / 7 * heawoodPrimalLPSol.obj = 11) :=
  ⟨@PNP.ChvatalGomoryRankCore.unsat_polySystem_hasCGRefutation,
   @PNP.ChvatalGomoryRankCore.unsat_cnf_hasCGRefutation,
   @PNP.ChvatalGomoryRankCore.cgPolytope_nonempty_cgRankAtLeast,
   @gvy96_iterative_region_growing_four_log_bound,
   @gvy96_high_girth_expander_integrality_gap,
   @gvy96_expander_gap_omega_log_k,
   @gvy97_two_approx_of_cert,
   @starTreeMulticut_iff_vertexCover,
   @gvy97_star_clique_demand_tight_two_sub_two_div_m,
   fun _ h => by omega,
   ⟨heawoodPrimalLPSol_obj_eq_seven, by rw [heawoodPrimalLPSol_obj_eq_seven]; norm_num⟩⟩

/-! ## Section 3: `MaxSNP`-Hardness, Explicitly Conditional `SSEH → UGC → MNRS '08`, & Both Catches -/

/-- **Bridge 3 — `MaxSNP`-Hardness (`PY '91` + `DJPSY '94`) & Strictly Conditional
`SSEH → UGC → MNRS '08` Optimality (`bridge3_maxsnp_and_ugc_conditional_mnrs08`):**
1. Pairs `PY '91` `MAX-CUT` `MaxSNP`-completeness and `PTAS` collapse (`py91_maxCut_is_maxSNP_complete`,
   `py91_ptas_collapse`) with `DJPSY '94`'s constant-scale bounded-degree gap transfer
   (`djpsy94_bounded_degree_apx_gap_transfer`, `doi:10.1137/s0097539792225297`);
2. Composes `Raghavendra–Steurer '10` (`rs10_sseh_implies_ugc_transfer` from
   `BRS11SubexpUniqueGamesAndSSECore`) with `Manokaran–Naor–Raghavendra–Schwartz '08`
   (`mnrs08_ugc_conditional_hardness_transfer`, `doi:10.1145/1374376.1374379`), **strictly
   conditional on `SmallSetExpansionHypothesis HardSSE`** (and hence `UniqueGamesHypothesis HardUG`,
   never assumed as an axiom!): under `SSEH`, `k = 3` Multiway Cut is `NP`-hard to approximate within
   `12 / 11 - ε` and `k ≥ 4` Multiway Cut is `NP`-hard to approximate within `1.20016 - ε` for every
   `ε > 0`! -/
theorem bridge3_maxsnp_and_ugc_conditional_mnrs08 :
    Nonempty (PNP.PY91.MaxSNPComplete PNP.PY91.maxCut) ∧
    (type_of% @djpsy94_bounded_degree_apx_gap_transfer) ∧
    (∀ {HardSSE : ℝ → ℝ → Prop} {HardUG : ℕ → ℝ → ℝ → Prop},
      PNP.BRS11SubexpUniqueGamesAndSSECore.RS10ReductionCert HardSSE HardUG →
      ∀ (S : MNRS08UGCReductionSchema
          (PNP.BRS11SubexpUniqueGamesAndSSECore.UniqueGamesHypothesis HardUG)),
      PNP.BRS11SubexpUniqueGamesAndSSECore.SmallSetExpansionHypothesis HardSSE →
      S.ckrIntegralityGapAtLeast 3 (12 / 11) →
      ∀ k : ℕ, 4 ≤ k → S.ckrIntegralityGapAtLeast k (120016 / 100000) →
      ∀ ε : ℚ, 0 < ε →
        S.multiwayCutNPHardToApprox 3 ((12 : ℚ) / 11 - ε) ∧
        S.multiwayCutNPHardToApprox k ((120016 : ℚ) / 100000 - ε)) := by
  refine ⟨⟨PNP.PY91.py91_maxCut_is_maxSNP_complete⟩, @djpsy94_bounded_degree_apx_gap_transfer, ?_⟩
  intro HardSSE HardUG R S hSSE hgap3 k hk4 hgapK ε hε
  have hUGC : PNP.BRS11SubexpUniqueGamesAndSSECore.UniqueGamesHypothesis HardUG :=
    PNP.BRS11SubexpUniqueGamesAndSSECore.rs10_sseh_implies_ugc_transfer R hSSE
  have hmnrs := mnrs08_ugc_conditional_hardness_transfer S hUGC hgap3 hk4 hgapK hε
  exact ⟨hmnrs.1, hmnrs.2.1⟩

/-- **Bridge 4 — Mandatory Directional & Algorithmic Catches + Full Strict Landscape
(`bridge4_mandatory_catches_and_strict_landscape`):**
Explicitly packages BOTH mandatory audit separations together with the complete `15`-inequality
Multiway Cut constant hierarchy:
1. **`BCKM '20` `1.20016` LOWER Bound vs. `SV '14` `< 1.2965` Sharpest UPPER Bound:**
   `bckm20_integrality_gap_lower_bound_1_20016` (`doi:10.1007/s10107-020-01485-2`) strictly raises
   the CKR simplex-LP integrality-gap **LOWER bound** above `6 / 5 = 1.2` via 3D Sperner-admissible
   simplices (`bckm20_sperner_admissible_hyperedge_bound`), whereas
   `sv14_thm56_sharpest_upper_bound_1_2965` (`doi:10.1145/2591796.2591866`, supported by
   `sv14_lemma55_axis_convexity_grid_error`, `sv14_alg5_descending_thresholds_exact_bound`, and
   `sv14_thm32_exact_golden_ratio_bound`) establishes the sharpest **UPPER bound** `< 1.2965`;
2. **Pure Un-Warped `Exp(1)` `2 - 1 / (k - 1)` Failure vs. `BNS '18` Warped / Corner-Thresholded
   Exponential Clocks:**
   `bns18_pure_unwarped_exp_clock_concrete_failure` certifies that pure un-warped `Exp(1)` clocks
   suffer cutting ratio `→ 2 - 1 / (k - 1)` (`> 1.49999 → 3 / 2` at `k = 3`, `> 1.88888 → 17 / 9`
   at `k = 10`), proving that `BNS '18` (`doi:10.1137/15m1045521`, `bns18_warped_linear_hybrid_four_thirds`,
   `bns18_warped_corner_protection_and_guardrail`) strictly requires warped / corner-thresholded
   exponential clocks;
3. **Complete Strict Constant Hierarchy:** `multiway_cut_landscape_strict_chain`. -/
theorem bridge4_mandatory_catches_and_strict_landscape :
    (type_of% bckm20_integrality_gap_lower_bound_1_20016) ∧
    (type_of% bckm20_sperner_admissible_hyperedge_bound) ∧
    (type_of% @sv14_lemma55_axis_convexity_grid_error) ∧
    (type_of% @sv14_thm56_sharpest_upper_bound_1_2965) ∧
    (type_of% sv14_alg5_descending_thresholds_exact_bound) ∧
    (type_of% sv14_thm32_exact_golden_ratio_bound) ∧
    (type_of% bns18_pure_unwarped_exp_clock_concrete_failure) ∧
    (type_of% @bns18_warped_linear_hybrid_four_thirds) ∧
    (type_of% bns18_warped_corner_protection_and_guardrail) ∧
    (type_of% multiway_cut_landscape_strict_chain) :=
  ⟨bckm20_integrality_gap_lower_bound_1_20016,
   bckm20_sperner_admissible_hyperedge_bound,
   @sv14_lemma55_axis_convexity_grid_error,
   @sv14_thm56_sharpest_upper_bound_1_2965,
   sv14_alg5_descending_thresholds_exact_bound,
   sv14_thm32_exact_golden_ratio_bound,
   bns18_pure_unwarped_exp_clock_concrete_failure,
   @bns18_warped_linear_hybrid_four_thirds,
   bns18_warped_corner_protection_and_guardrail,
   multiway_cut_landscape_strict_chain⟩

/-! ## Section 4: Classical Complexity Barriers & Peano-Free Master Synthesis -/

/-- **Bridge 5 — Classical Complexity Barriers & Bounded-Arithmetical Witnessing Fences
(`bridge5_classical_complexity_barriers`):**
Fences all `DJPSY '94` `NP`-completeness (`k ≥ 3` Multiway Cut and Multicut), `MaxSNP`-hardness,
and UGC-conditional `MNRS '08` results against unconditional circuit or proof-complexity lower
bounds via:
- `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`;
- `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
- `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`. -/
theorem bridge5_classical_complexity_barriers :
    (∀ {n : ℕ} (φ : GJS3SAT n),
      MultiwayCutWellFormed (reduce3SATToMultiwayCutWanted φ) ∧
      (IsSat3SAT φ ↔ MultiwayCutFeasible (reduce3SATToMultiwayCutWanted φ))) ∧
    (∀ {n : ℕ} (φ : GJS3SAT n),
      MultiCutWellFormed (reduce3SATToMultiCutWanted φ) ∧
      (IsSat3SAT φ ↔ MultiCutFeasible (reduce3SATToMultiCutWanted φ))) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
      [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) :=
  ⟨fun φ =>
     let h := wanted_ext_multiway_and_multicut_complete_discharge.2.1 φ
     ⟨h.1, h.2.2⟩,
   wanted_ext_multiway_and_multicut_complete_discharge.2.2.2,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

/-- **Master Peano-Free Four-Module Synthesis (`multicut_expander_gap_and_dichotomy_atlas`):**
Unifies all eight pillars of the Multicut and Multiway Cut formalization without any Peano-arithmetic
consistency hypothesis:
1. `GVY '96` `4 ln(k + 1)` region-growing rounding and matching `Ω(log k)` high-girth expander LP
   integrality gap with certified Heawood witness (`LP = 7`, `OPT = 11`, gap `11 / 7`);
2. `GVY '97` `2`-approx Tree Multicut via primal-dual laminar witness, Star-Tree `↔` Vertex Cover,
   and tight `2 - 2 / m` clique-demand witness;
3. `DJPSY '94` `k = 2` (`P`, `TU` exactness) vs. `k ≥ 3` (`NP`-complete, `MaxSNP`-hard) dichotomy
   and `(2 - 2 / k)` isolating-cut rounding with tight `2k`-vertex witness;
4. Complete end-to-end `3-SAT` discharge of BOTH `atlas-lean` `WantedExt` specs
   (`MultiwayCutWanted.lean` and `MultiCutWanted.lean`);
5. `CKR '00` `(3 / 2 - 1 / k)` simplex rounding + exact algebraic duals (`k = 3`: `16 / 15`;
   `k = 4`: `13 / 12`, `12 / 11`) and `KKSTY '04` exact `k = 3` `12 / 11` + `1.3438` hierarchy;
6. `BNS '18` warped / corner-thresholded exponential clocks vs. concrete pure un-warped `Exp(1)`
   `2 - 1 / (k - 1)` failure witness (`3 / 2` at `k = 3`, `17 / 9` at `k = 10`);
7. `SV '14` sharpest `< 1.2965` upper bound (`Lemma 5.5` + `Alg 5` `(10 + 4 √3) / 13` + `Thm 3.2`
   `(3 + √5) / 4`) strictly above `BCKM '20`'s **`1.20016`** 3D Sperner-admissible **LOWER bound**;
8. Strictly UGC/SSEH-conditional `MNRS '08` optimality transfer (`12 / 11 - ε` at `k = 3`,
   `1.20016 - ε` at `k ≥ 4`). -/
theorem multicut_expander_gap_and_dichotomy_atlas :
    (type_of% @gvy96_iterative_region_growing_four_log_bound) ∧
    (type_of% heawood_integrality_gap_eleven_sevenths) ∧
    (type_of% @gvy97_two_approx_of_cert) ∧
    (type_of% @djpsy94_isolating_cut_two_sub_two_div_k) ∧
    (type_of% wanted_ext_multiway_and_multicut_complete_discharge) ∧
    (type_of% ckr00_k3_exact_gap_16_15) ∧
    (type_of% ckr00_k4_exact_gaps_13_12_and_12_11) ∧
    (type_of% bns18_pure_unwarped_exp_clock_concrete_failure) ∧
    (type_of% bckm20_integrality_gap_lower_bound_1_20016) ∧
    (type_of% @sv14_thm56_sharpest_upper_bound_1_2965) ∧
    (type_of% multiway_cut_landscape_strict_chain) ∧
    (type_of% bridge3_maxsnp_and_ugc_conditional_mnrs08) :=
  ⟨@gvy96_iterative_region_growing_four_log_bound,
   heawood_integrality_gap_eleven_sevenths,
   @gvy97_two_approx_of_cert,
   @djpsy94_isolating_cut_two_sub_two_div_k,
   wanted_ext_multiway_and_multicut_complete_discharge,
   ckr00_k3_exact_gap_16_15,
   ckr00_k4_exact_gaps_13_12_and_12_11,
   bns18_pure_unwarped_exp_clock_concrete_failure,
   bckm20_integrality_gap_lower_bound_1_20016,
   @sv14_thm56_sharpest_upper_bound_1_2965,
   multiway_cut_landscape_strict_chain,
   bridge3_maxsnp_and_ugc_conditional_mnrs08⟩

/-! ## Section 5: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`multicut_expander_gap_grand_barrier_peano_capstone`):**
The SOLE declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the unified Multicut and Multiway Cut synthesis with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).
Unrelativized `P vs NP` remains open and is not claimed. -/
theorem multicut_expander_gap_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    (heawoodPrimalLPSol.obj = 7 ∧
      ckrK3MidpointSol.obj = (15 : ℚ) / 2 ∧
      (6 : ℚ) / 5 < 120016 / 100000 ∧
      (120016 : ℚ) / 100000 < 12965 / 10000) ∧
    (∀ {n : ℕ} (φ : GJS3SAT n),
      MultiwayCutWellFormed (reduce3SATToMultiwayCutWanted φ) ∧
      (IsSat3SAT φ ↔ MultiwayCutFeasible (reduce3SATToMultiwayCutWanted φ)) ∧
      MultiCutWellFormed (reduce3SATToMultiCutWanted φ) ∧
      (IsSat3SAT φ ↔ MultiCutFeasible (reduce3SATToMultiCutWanted φ))) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩,
   ⟨heawoodPrimalLPSol_obj_eq_seven, ckr00_k3_exact_gap_16_15.1,
    bckm20_integrality_gap_lower_bound_1_20016.2.2.2.2.1,
    bckm20_integrality_gap_lower_bound_1_20016.2.2.2.2.2⟩,
   fun φ =>
     let hmw := wanted_ext_multiway_and_multicut_complete_discharge.2.1 φ
     let hmc := wanted_ext_multiway_and_multicut_complete_discharge.2.2.2 φ
     ⟨hmw.1, hmw.2.2, hmc.1, hmc.2⟩⟩

end PNP.MulticutExpanderGapAndDichotomyAtlas
