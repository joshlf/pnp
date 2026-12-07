/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.JainVazirani01KMedianBiPointCore
import PNP.Arya04KMedianPSwapLocalityGapCore
import PNP.LiSvensson16PseudoApproxKMedianCore
import PNP.V0AndV1LocalSearchWitnessing
import PNP.BCEIPBlackBoxPLSSeparationsCore
import PNP.FeigeMaxKCoverAndBarrierBridgeAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Metric `k`-Median Approximation Hierarchy, `p`-Swap Local Search, & Complexity-Barrier Synthesis

This synthesis module (carrying **zero direct `Mathlib` imports**) unites the complete metric
`k`-median approximation and local-search theory developed in the three companion core modules with
the live `V⁰` bounded-arithmetic local-search witnessing, black-box `PLS`/`PPA`/`PPAD` `TFNP`
separations, conditional Set-Cover hardness, and classical complexity-barrier theorems:

1. **Metric `k`-Median Approximation Hierarchy & Conditional `1 + 2 / e` Set-Cover Bridge
   (`Section 1`, `metric_kmedian_approx_hierarchy_and_set_cover_bridge`):**
   - Exact tree dynamic programming (`Kariv–Hakimi '79`, `doi:10.1137/0137041`) versus unbounded
     greedy suboptimality (`Cornuéjols–Fisher–Nemhauser '77`, `doi:10.1287/mnsc.23.8.789`);
   - Standard-LP integrality gaps (`(k + 1)`-star `2k / (k + 1) → 2` and `{1, 3}` bipartite
     incidence `1 + 2 (1 - 1 / k)^k → 1 + 2 / e`), `6⅔` LP rounding (`Charikar–Guha–Tardos–Shmoys
     '02`, `doi:10.1006/jcss.2002.1882`), `(1, 2)`-LMP bi-point `6`-approx / `4`-approx
     (`Jain–Mahdian–Saberi '02`, `doi:10.1145/509907.510012`), `3.25` dependent rounding
     (`Charikar–Li '12`, `doi:10.1007/978-3-642-31594-7_17`), `1 + √3 + ε ≈ 2.732` bi-point
     pseudo-approximation and sparse-star conversion (`Li–Svensson '16`, `doi:10.1137/130938645`),
     and `2.675 + ε` positive-correlation rounding (`Byrka–Pensyl–Rybicki–Srinivasan–Trinh '17`,
     `doi:10.1145/2981561`);
   - Conditional `1 + 2 / e` Set-Cover hardness threshold bridged to
     `FeigeMaxKCoverAndBarrierBridgeAtlas.set_cover_vs_max_k_cover_dughmi_vondrak_bridge` and
     `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`.

2. **`Arya '04` `p`-Swap Local Search ↔ `V⁰` Witnessing & Black-Box `TFNP` / `PLS` Separations
   (`Section 2`, `metric_kmedian_local_search_pls_and_v0_bridge`):**
   - `Arya–Garg–Khandekar–Meyerson–Munagala–Pandit '04` (`doi:10.1137/S0097539702416402`) universal
     `3 + 2 / p` (`5` at `p = 1`, `4` at `p = 2`) locality gap theorem;
   - Exact geometric separation between `ℝ¹` `L₁` `D = 2` (`4k / (2k + 4) → 2`, with `D = 3`
     failure guard `Δ = -2`) and Floyd–Warshall bipartite graph `1`-swap tightness
     (`3m / (m + 2)` and `3 - 1 / m → 3`);
   - Live bounded-arithmetic local-search witnessing `V⁰ ⊢ Bounded-Domain ITER`
     (`V0AndV1LocalSearchWitnessing.v0Calc_proves_boundedIter`) and unconditional black-box `TFNP`
     separations (`BCEIPBlackBoxPLSSeparationsCore`: `PIGEON ∉ PLS`, `LONELY ∉ PLS`,
     `END-OF-LINE ∉ PLS`, `PYRAMID ∈ PLS`, `PYRAMID ∉ PPA`, `PYRAMID ∉ PPAD`).

3. **Complexity-Barrier & Bounded-Arithmetic Scope Fence
   (`Section 3`, `metric_kmedian_complexity_barriers_and_bounded_arith_fence`):**
   - Packages `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (relativization, natural
     proofs, algebrization), `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`, and
     `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`.

4. **Unconditional Atlas & Single Isolated `Peano`-Consistency Capstone (`Section 4`):**
   - `metric_kmedian_bipoint_and_swap_unconditional_atlas` packages Sections 1–3 unconditionally
     without assuming `Peano` consistency;
   - `metric_kmedian_grand_barrier_peano_capstone` is the sole declaration in this module assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional atlas
     with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## References & External Lean 4 Prior-Art Credits

- Gerard Cornuejols, Marshall L. Fisher, and George L. Nemhauser (1977), *"Exceptional Paper—Location
  of Bank Accounts to Optimize Float: An Analytic Study of Exact and Approximate Algorithms"*,
  *Management Science* 23(8):789–810, `doi:10.1287/mnsc.23.8.789`.
- O. Kariv and S. L. Hakimi (1979), *"An Algorithmic Approach to Network Location Problems. II: The
  p-Medians"*, *SIAM Journal on Applied Mathematics* 37(3):539–560, `doi:10.1137/0137041`.
- Moses Charikar, Sudipto Guha, Éva Tardos, and David B. Shmoys (2002), *"A Constant-Factor
  Approximation Algorithm for the k-Median Problem"*, *Journal of Computer and System Sciences*
  65(1):129–149, `doi:10.1006/jcss.2002.1882`.
- Kamal Jain, Mohammad Mahdian, and Amin Saberi (2002), *"A new greedy approach for facility
  location problems"*, *STOC '02*, pp. 731–740, `doi:10.1145/509907.510012`.
- Vijay Arya, Naveen Garg, Rohit Khandekar, Adam Meyerson, Kamesh Munagala, and Vinayaka Pandit
  (2004), *"Local Search Heuristics for k-Median and Facility Location Problems"*, *SIAM Journal on
  Computing* 33(3):544–562, `doi:10.1137/S0097539702416402`.
- Moses Charikar and Shi Li (2012), *"A Dependent LP-Rounding Approach for the k-Median Problem"*,
  *ICALP '12*, LNCS, pp. 194–205, `doi:10.1007/978-3-642-31594-7_17`.
- Shi Li and Ola Svensson (2016), *"Approximating k-Median via Pseudo-Approximation"*, *SIAM
  Journal on Computing* 45(2):530–547, `doi:10.1137/130938645`.
- Jarosław Byrka, Thomas Pensyl, Bartosz Rybicki, Aravind Srinivasan, and Khoa Trinh (2017),
  *"An Improved Approximation for k-Median and Positive Correlation in Budgeted Optimization"*,
  *ACM Transactions on Algorithms* 13(2):1–31, `doi:10.1145/2981561`.
- External Lean 4 prior art credited (disjoint scope — decision `NP`-completeness only):
  - https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886
    (`PaperLib/Computability/Complexity/MetricMedianHardness.lean` and
    `PaperLib/Computability/Complexity/KMedian/Completeness.lean`: Turing-machine decision
    `NP`-completeness of Metric `k`-Median only, explicitly deducted from our scope);
  - https://github.com/facebookresearch/atlas-lean/tree/fa4d5f056bd2b77bc77c17525b987f51a42d1cdb
    (`WantedExt/Complexity/NPComplete/KFacilityLocationWanted.lean`: open decision `NP`-completeness
    wanted specification in `facebookresearch/atlas-lean`).
-/

namespace PNP.MetricKMedianBiPointAndSwapTheorem

open PNP.JainVazirani01KMedianBiPointCore
open PNP.Arya04KMedianPSwapLocalityGapCore
open PNP.LiSvensson16PseudoApproxKMedianCore

/-! ## Section 1: Metric `k`-Median Approximation Hierarchy & `1 + 2 / e` Set-Cover Bridge -/

/-- **Bridge 1 — Metric `k`-Median Approximation Hierarchy & Conditional `1 + 2 / e` Set-Cover
Hardness (`metric_kmedian_approx_hierarchy_and_set_cover_bridge`):**
Synthesizes:
1. Exact tree DP (`kariv_hakimi_79_tree_dp_exact` + concrete `5`-vertex witness) vs. `CFN '77`
   unbounded greedy failure (`cfn77_greedy_kmedian_unbounded_ratio`);
2. Standard-LP integrality gaps (`2k / (k + 1) → 2`, `1 + 2 (1 - 1 / k)^k → 1 + 2 / e`),
   `CGTS '02` `6⅔` LP rounding, `JV '01` / `JMS '02` `(1, 2)`-LMP `4`-approx & bi-point rounding,
   `Charikar–Li '12` `3.25` dependent rounding, `Li–Svensson '16` `1 + √3 + ε` pseudo-approximation
   and sparse-star conversion, `BPRST '17` `2.675 + ε` positive-correlation rounding, and the
   complete certified strict numeric hierarchy `1 + 2 / e < 2 < 2.675 < 1 + √3 < 3 < 3.25 < 4 < 5 < 6 < 20 / 3`;
3. `JMS '02` `{1, 3}` bipartite Set-Cover-to-`k`-Median `1 + 2 / e` threshold bridged directly to
   `FeigeMaxKCoverAndBarrierBridgeAtlas.set_cover_vs_max_k_cover_dughmi_vondrak_bridge` and
   `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`. -/
theorem metric_kmedian_approx_hierarchy_and_set_cover_bridge :
    -- (1) Tree DP exactness vs. greedy failure:
    ((∀ (M : ℚ) (hM : 2 ≤ M),
        let hM0 : 0 ≤ M := by linarith
        let inst := cfnPathInst M hM0
        kMedianCost inst {1} (Finset.singleton_nonempty 1) = 2 * M ∧
        kMedianCost inst {0, 1} (by simp) = M ∧
        kMedianCost inst {0, 2} (by simp) = 1) ∧
      (karivHakimiTreeDP concreteFiveTreeDist concreteFiveVertexTree 1 = some 38 ∧
        karivHakimiTreeDP concreteFiveTreeDist concreteFiveVertexTree 2 = some 15)) ∧
    -- (2) Standard-LP integrality gaps + certified approximation hierarchy:
    ((∀ (k : ℕ) (hk : 1 ≤ k),
        IsThreeHopMetric (starGapInst k) ∧
        (2 : ℚ) / (starGapLPSol k hk).lpCost = (2 * (k : ℚ)) / ((k : ℚ) + 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        |((1 : ℝ) + 2 * (1 - 1 / (k : ℝ)) ^ k) - (1 + 2 * Real.exp (-1))| < ε) ∧
      ((1735758882 / 1000000000 : ℝ) < 1 + 2 * Real.exp (-1) ∧
        1 + 2 * Real.exp (-1) < (1735758883 / 1000000000 : ℝ) ∧
        (1735758883 / 1000000000 : ℝ) < 2 ∧
        (2 : ℝ) < 1 + Real.sqrt (14 / 5) ∧
        1 + Real.sqrt (14 / 5) < (2675 / 1000 : ℝ) ∧
        (2675 / 1000 : ℝ) < 1 + Real.sqrt 3 ∧
        1 + Real.sqrt 3 < (2732051 / 1000000 : ℝ) ∧
        (2732051 / 1000000 : ℝ) < 3 ∧
        (3 : ℝ) < 13 / 4 ∧ (13 / 4 : ℝ) < 4 ∧ (4 : ℝ) < 5 ∧ (5 : ℝ) < 6 ∧ (6 : ℝ) < 20 / 3) ∧
      (∀ {s : ℕ}, 1 ≤ s → ∀ (f : ℚ) (α d : Fin s → ℚ) (r : Fin s → Fin s → ℚ),
        (∀ j, 0 ≤ d j) →
        (∀ (i l : Fin s), i.val < l.val → α l ≤ r i l + d i + d l) →
        (∀ l : Fin s,
          (∑ i : Fin s, if i.val < l.val then max 0 (r i l - d i) else 0) +
          (∑ j : Fin s, if l.val ≤ j.val then max 0 (α l - d j) else 0) ≤ f) →
        (∑ l : Fin s, α l) ≤ f + 2 * (∑ j : Fin s, d j)) ∧
      (∀ s : ℚ, 3 + s * (1 - s) ≤ (13 / 4 : ℚ)) ∧
      (∀ b : ℝ, (1 + 2 * b) / (1 + 2 * b ^ 2) ≤ (1 + Real.sqrt 3) / 2)) ∧
    -- (3) Conditional `1 + 2 / e` Set-Cover hardness bridge via `¬ satExists`:
    ((∀ {m n : ℕ}, 1 ≤ n → ∀ (sets : Fin m → Finset (Fin n)) {α : ℝ},
        α < 1 + 2 * Real.exp (-1) →
        ∀ (I : Finset (Fin m)) (hI : I.Nonempty),
          (kMedianCost (setCoverKMedianInst sets) I hI : ℝ) ≤ α * (n : ℝ) →
          (setCoverUncovered sets I : ℝ) / (n : ℝ) < Real.exp (-1)) ∧
      ((¬ SATCertificate.satExists.Evalb (M := Nat) ![]) →
        (∀ (C : PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.SetCoverCodec) {ε : ℝ},
          Nonempty (PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.DinurSteurerProjGameReduction C ε) →
          ¬ PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.PolyTimeSetCoverGapDecider C
              (fun N => (1 - ε) * Real.log (N : ℝ))) ∧
        (∀ (C : PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.MaxKCoverCodec) {ε : ℝ},
          Nonempty (PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.FeigeProjGameReduction C ε) →
          ¬ PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.PolyTimeMaxKCoverGapDecider C
              (fun N => (1 - Real.exp (-1) + ε) * (N : ℝ))))) := by
  have h5 := kariv_hakimi_5vertex_concrete_witness
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have hFeige := PNP.FeigeMaxKCoverAndBarrierBridgeAtlas.set_cover_vs_max_k_cover_dughmi_vondrak_bridge
  refine ⟨⟨fun M hM =>
      ⟨(cfn77_greedy_kmedian_unbounded_ratio M hM).1,
       (cfn77_greedy_kmedian_unbounded_ratio M hM).2.2.2.1,
       (cfn77_greedy_kmedian_unbounded_ratio M hM).2.2.2.2.2.1⟩,
      ⟨h5.2.2.1, h5.2.2.2⟩⟩,
    ⟨fun k hk => ⟨(cgts02_star_lp_integrality_gap k hk).1,
        (cgts02_star_lp_integrality_gap k hk).2.2.2⟩,
      one_plus_two_pow_tendsto_one_plus_two_div_e,
      metric_kmedian_approximation_hierarchy_certified,
      fun hs f α d r hd htri hopen => (jms02_star_two_lmp_bound hs f α d r hd htri hopen).2.2,
      charikarLi12_quadratic_ceiling.2.1,
      liSvensson16_bipoint_one_plus_sqrt3_half.1⟩,
    ⟨fun hn sets _ hα I hI happrox =>
        ((jms02_set_cover_bipartite_kmedian_threshold hn sets).2.2.2 hα I hI happrox).2,
      fun hNotSat =>
        let hNotP : ¬ SATCertificate.InP SATCertificate.satWord := h7.1.mpr hNotSat
        ⟨fun C _ hDS => hFeige.1.2.1 C hNotP hDS,
         fun C _ hF => hFeige.1.2.2 C hNotP hF⟩⟩⟩

/-! ## Section 2: `Arya '04` `p`-Swap Local Search ↔ `V⁰` Witnessing & Black-Box `PLS` Separations -/

/-- **Bridge 2 — `Arya '04` `p`-Swap Local Search ↔ `V⁰` Witnessing & `TFNP` / `PLS` Separations
(`metric_kmedian_local_search_pls_and_v0_bridge`):**
Synthesizes:
1. `Arya–Garg–Khandekar–Meyerson–Munagala–Pandit '04` (`doi:10.1137/S0097539702416402`) universal
   `3 + 2 / p` (`5` at `p = 1`) locality gap theorem, `ℝ¹` `L₁` `D = 2` (`4k / (2k + 4) → 2`) vs.
   `D = 3` (`Δ = -2`) guard, and Floyd–Warshall bipartite graph `1`-swap tightness (`→ 3`);
2. Live `V⁰` bounded-arithmetic local-search witnessing (`v0Calc_proves_boundedIter`);
3. Live unconditional black-box `TFNP` separations separating `PLS` from `PPP`, `PPA`, and `PPAD`
   (`pigeon_not_in_pls`, `lonely_not_in_pls`, `endOfLine_not_in_pls`, `pyr_in_pls`,
   `pyr_not_in_ppa`, `pyr_not_in_ppad`). -/
theorem metric_kmedian_local_search_pls_and_v0_bridge :
    -- (1) `Arya '04` `3 + 2 / p` theorem + `ℝ¹` `L₁` vs. Floyd–Warshall bipartite graph separation:
    ((∀ {V : Type} {m n k p : ℕ}, 1 ≤ p →
        ∀ (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
          (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
          {S O : Finset (Fin m)} (hS : S.Nonempty) (hO : O.Nonempty),
          IsPSwapLocalOpt (KMedianInstance.ofMetricEmbedding M fac cli w hw) k p S hS →
          O.card = k →
          kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) S hS ≤
            (3 + 2 / (p : ℚ)) *
              kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) O hO) ∧
      (∀ (k : ℕ) (hk : 2 ≤ k), ∀ r : Fin k, ∀ x : ℚ,
        (4 : ℚ) * (k : ℚ) ≤
          lineChainCost 2 k (by omega) (replaceCenter (fun l => lineLocalCenter 2 l.val) r x)) ∧
      (∀ (k : ℕ) (hk : 3 ≤ k),
        lineChainCost 3 k (by omega)
            (replaceCenter (fun l => lineLocalCenter 3 l.val) ⟨1, by omega⟩ 16) ≤
          lineChainCost 3 k (by omega) (fun l => lineLocalCenter 3 l.val) - 2) ∧
      (kMedianCost (bipartiteInstA 5) (bipartiteLocalS 5) (bipartiteLocalS_nonempty 5) = 15 ∧
        kMedianCost (bipartiteInstA 5) (bipartiteOptO 5) (bipartiteOptO_nonempty 5) = 7 ∧
        kMedianCost (bipartiteInstB 2) (bipartiteLocalS 2) (bipartiteLocalS_nonempty 2) = 5 ∧
        kMedianCost (bipartiteInstB 2) (bipartiteOptO 2) (bipartiteOptO_nonempty 2) = 2) ∧
      (∀ u v : Fin 8,
        floydWarshall 8 (bipartiteEdgeWeight 2 (fun _ => 2)) u v =
        bipartiteTreeDist (fun _ => 2) (decodeBipartiteNode 2 u) (decodeBipartiteNode 2 v))) ∧
    -- (2) `V⁰` bounded-arithmetic local-search witnessing (`V⁰ ⊢ Bounded-Domain ITER`):
    (∀ I : PNP.KNTSecondOrder.BoundedIterInstance,
      Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof [] [] [.bExStr 1 I.mTerm I.paddedVer])) ∧
    -- (3) Unconditional black-box `PLS` / `PPA` / `PPAD` / `PPP` separations:
    (¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.pigeonProblem ∧
      ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.lonelyProblem ∧
      ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.endOfLineProblem ∧
      PNP.QueryTFNP.InPLS PNP.BCEIPTFNP.pyrSearchProblem ∧
      ¬ PNP.QueryTFNP.InPPA PNP.BCEIPTFNP.pyrSearchProblem ∧
      ¬ PNP.QueryTFNP.InPPAD PNP.BCEIPTFNP.pyrSearchProblem) := by
  have hsep := arya04_R1_vs_bipartite_graph_separation
  refine ⟨⟨fun hp M fac cli w hw _ _ hS hO hLoc hOcard =>
        arya04_pswap_three_plus_two_div_p hp M fac cli w hw hS hO hLoc hOcard,
      hsep.1, hsep.2.1,
      ⟨hsep.2.2.1.1, hsep.2.2.1.2.1, hsep.2.2.1.2.2.2.1, hsep.2.2.1.2.2.2.2.1⟩,
      floydWarshall_matches_bipartite_families_decide.1⟩,
    fun I => ⟨PNP.KNTSecondOrder.v0Calc_proves_boundedIter I⟩,
    ⟨PNP.BCEIPTFNP.pigeon_not_in_pls,
      PNP.BCEIPTFNP.lonely_not_in_pls,
      PNP.BCEIPTFNP.endOfLine_not_in_pls,
      PNP.BCEIPTFNP.pyr_in_pls,
      PNP.BCEIPTFNP.pyr_not_in_ppa,
      PNP.BCEIPTFNP.pyr_not_in_ppad⟩⟩

/-! ## Section 3: Complexity-Barrier & Bounded-Arithmetic Scope Fence -/

/-- **Bridge 3 — Complexity-Barrier & Bounded-Arithmetic Scope Fence
(`metric_kmedian_complexity_barriers_and_bounded_arith_fence`):**
Pairs the unconditional three classical `P vs. NP` barriers
(`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`) with the unconditional bounded
arithmetic witnessing contrast (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`,
`PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`), framing why
`1 + 2 / e` metric `k`-median hardness remains strictly conditional on `P ≠ NP` (`¬ InP satWord`). -/
theorem metric_kmedian_complexity_barriers_and_bounded_arith_fence :
    -- (1) Relativization + Algebrization collapse/separation pair:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (2) Razborov–Rudich Natural-Proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) Unconditional `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast:
    ((IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
            (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hpich := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  exact ⟨⟨h3.1.1, h3.2.2.2.2.2⟩,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨hpich.1.2.2.2.2.2, hpich.1.2.2.2.1, hpich.2.1⟩⟩

/-! ## Section 4: Unconditional Atlas & Single Isolated `Peano`-Consistency Capstone -/

/-- **Unconditional Metric `k`-Median Bi-Point, Local-Search, & Barrier Atlas
(`metric_kmedian_bipoint_and_swap_unconditional_atlas`):**
Master unconditional synthesis combining:
1. Exact tree DP vs. greedy failure, standard-LP integrality gaps (`2`, `1 + 2 / e`), certified
   approximation hierarchy (`1 + 2 / e < 2 < 2.675 < 1 + √3 < 3 < 3.25 < 4 < 5 < 6 < 20 / 3`),
   and conditional `1 + 2 / e` Set-Cover hardness (`metric_kmedian_approx_hierarchy_and_set_cover_bridge`);
2. `Arya '04` `3 + 2 / p` `p`-swap locality gap, `ℝ¹` `L₁` vs. Floyd–Warshall bipartite graph
   separation, `V⁰ ⊢ Bounded-Domain ITER`, and black-box `PLS`/`PPA`/`PPAD` separations
   (`metric_kmedian_local_search_pls_and_v0_bridge`);
3. Unconditional relativization, natural-proofs, algebrization, and `V⁰`/`VTC⁰`/`VNC¹` barrier
   scope fence (`metric_kmedian_complexity_barriers_and_bounded_arith_fence`).
Uses **zero** `Peano`-consistency assumptions. -/
theorem metric_kmedian_bipoint_and_swap_unconditional_atlas :
    -- (1) Approximation hierarchy & conditional `1 + 2 / e` Set-Cover bridge:
    ((karivHakimiTreeDP concreteFiveTreeDist concreteFiveVertexTree 1 = some 38 ∧
      karivHakimiTreeDP concreteFiveTreeDist concreteFiveVertexTree 2 = some 15) ∧
      ((1735758882 / 1000000000 : ℝ) < 1 + 2 * Real.exp (-1) ∧
        1 + 2 * Real.exp (-1) < (1735758883 / 1000000000 : ℝ) ∧
        (1735758883 / 1000000000 : ℝ) < 2 ∧
        (2 : ℝ) < 1 + Real.sqrt (14 / 5) ∧
        1 + Real.sqrt (14 / 5) < (2675 / 1000 : ℝ) ∧
        (2675 / 1000 : ℝ) < 1 + Real.sqrt 3 ∧
        1 + Real.sqrt 3 < (2732051 / 1000000 : ℝ) ∧
        (2732051 / 1000000 : ℝ) < 3 ∧
        (3 : ℝ) < 13 / 4 ∧ (13 / 4 : ℝ) < 4 ∧ (4 : ℝ) < 5 ∧ (5 : ℝ) < 6 ∧ (6 : ℝ) < 20 / 3) ∧
      (∀ s : ℚ, 3 + s * (1 - s) ≤ (13 / 4 : ℚ)) ∧
      (∀ b : ℝ, (1 + 2 * b) / (1 + 2 * b ^ 2) ≤ (1 + Real.sqrt 3) / 2)) ∧
    -- (2) `Arya '04` `3 + 2 / p` + `V⁰` witnessing + black-box `PLS` / `PPA` / `PPAD` separations:
    ((∀ {V : Type} {m n k p : ℕ}, 1 ≤ p →
        ∀ (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
          (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
          {S O : Finset (Fin m)} (hS : S.Nonempty) (hO : O.Nonempty),
          IsPSwapLocalOpt (KMedianInstance.ofMetricEmbedding M fac cli w hw) k p S hS →
          O.card = k →
          kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) S hS ≤
            (3 + 2 / (p : ℚ)) *
              kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) O hO) ∧
      (∀ I : PNP.KNTSecondOrder.BoundedIterInstance,
        Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof [] [] [.bExStr 1 I.mTerm I.paddedVer])) ∧
      (¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.pigeonProblem ∧
        ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.lonelyProblem ∧
        ¬ PNP.QueryTFNP.InPLS PNP.QueryTFNP.endOfLineProblem ∧
        PNP.QueryTFNP.InPLS PNP.BCEIPTFNP.pyrSearchProblem ∧
        ¬ PNP.QueryTFNP.InPPA PNP.BCEIPTFNP.pyrSearchProblem ∧
        ¬ PNP.QueryTFNP.InPPAD PNP.BCEIPTFNP.pyrSearchProblem)) ∧
    -- (3) Unconditional classical barriers & `V⁰` unprovability fence:
    ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  have h1 := metric_kmedian_approx_hierarchy_and_set_cover_bridge
  have h2 := metric_kmedian_local_search_pls_and_v0_bridge
  have h3 := metric_kmedian_complexity_barriers_and_bounded_arith_fence
  exact ⟨⟨h1.1.2, h1.2.1.2.2.1, h1.2.1.2.2.2.2.1, h1.2.1.2.2.2.2.2⟩,
    ⟨h2.1.1, h2.2.1, h2.2.2⟩,
    ⟨h3.1.2, h3.2.2.1⟩⟩

/-- **Single Isolated `Peano`-Consistency Capstone (`metric_kmedian_grand_barrier_peano_capstone`):**
The sole declaration in this module assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. Unites the unconditional Metric
`k`-Median approximation/local-search hierarchy (`metric_kmedian_bipoint_and_swap_unconditional_atlas`)
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (non-extensional oracle
counterexample `InPA` collapse, `Peano` unprovability of extensional oracle identity, and quartic
tableau size lower bound `200 * T ^ 4`). -/
theorem metric_kmedian_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unconditional Metric `k`-Median approximation hierarchy & `p`-swap local search:
    (((1735758882 / 1000000000 : ℝ) < 1 + 2 * Real.exp (-1) ∧
        1 + 2 * Real.exp (-1) < (1735758883 / 1000000000 : ℝ) ∧
        (1735758883 / 1000000000 : ℝ) < 2 ∧
        (2 : ℝ) < 1 + Real.sqrt (14 / 5) ∧
        1 + Real.sqrt (14 / 5) < (2675 / 1000 : ℝ) ∧
        (2675 / 1000 : ℝ) < 1 + Real.sqrt 3 ∧
        1 + Real.sqrt 3 < (2732051 / 1000000 : ℝ) ∧
        (2732051 / 1000000 : ℝ) < 3 ∧
        (3 : ℝ) < 13 / 4 ∧ (13 / 4 : ℝ) < 4 ∧ (4 : ℝ) < 5 ∧ (5 : ℝ) < 6 ∧ (6 : ℝ) < 20 / 3) ∧
      (∀ {V : Type} {m n k p : ℕ}, 1 ≤ p →
        ∀ (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
          (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
          {S O : Finset (Fin m)} (hS : S.Nonempty) (hO : O.Nonempty),
          IsPSwapLocalOpt (KMedianInstance.ofMetricEmbedding M fac cli w hw) k p S hS →
          O.card = k →
          kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) S hS ≤
            (3 + 2 / (p : ℚ)) *
              kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) O hO) ∧
      (PNP.QueryTFNP.InPLS PNP.BCEIPTFNP.pyrSearchProblem ∧
        ¬ PNP.QueryTFNP.InPPA PNP.BCEIPTFNP.pyrSearchProblem ∧
        ¬ PNP.QueryTFNP.InPPAD PNP.BCEIPTFNP.pyrSearchProblem)) ∧
    -- (2) `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (`Peano` consistent):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : ℕ),
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length)) := by
  have hu := metric_kmedian_bipoint_and_swap_unconditional_atlas
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hu.1.2.1, hu.2.1.1,
      ⟨hu.2.1.2.2.2.2.2.1, hu.2.1.2.2.2.2.2.2.1, hu.2.1.2.2.2.2.2.2.2⟩⟩,
    ⟨h4.1.1.1, h4.1.1.2.2.2.2.2.2, fun p x m T => (h4.2.2.1.1 p x m T).2⟩⟩

end PNP.MetricKMedianBiPointAndSwapTheorem
