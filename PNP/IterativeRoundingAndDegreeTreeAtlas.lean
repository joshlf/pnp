/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.JainSkewSupermodularUncrossingCore
import PNP.IterativeRoundingSndpAndKEcssCore
import PNP.SinghLauBoundedDegreeTreeCore
import PNP.ST17LaminarBlossomIsolationCore
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.ChvatalGomoryRankCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Iterative LP Rounding (`SNDP` / `k`-ECSS), Bounded-Degree Spanning Trees, & Polyhedral Sparsity Atlas

This zero-direct-Mathlib capstone module synthesizes the three iterative-LP core libraries
(`JainSkewSupermodularUncrossingCore`, `IterativeRoundingSndpAndKEcssCore`, and
`SinghLauBoundedDegreeTreeCore`) with the repository's live total-unimodularity, Chvátal–Gomory
rank, laminar blossom isolation, Rothvoß matching-polytope extended-formulation lower bound, and
complexity-barrier libraries:

1. **Polyhedral Sparsity & Integrality Spectrum (`Section 1`):**
   - Contrasts exact integrality of totally unimodular (`Δ(A) ≤ 1`, `CG`-rank `0`) polyhedra
     (`PNP.TotalUnimodularityCharacterizationsCore`: Hoffman–Kruskal basic-solution integrality,
     `maxSubdet ≤ 1`, and the cographic `M*(K_{3,3})` witness) against non-TU laminar-uncrossable
     cut and subtour polyhedra (`c5SingletonMat.det = 2`, `¬c5SingletonMat.IsTotallyUnimodular`)
     that nonetheless possess sparse laminar extreme-point bases (`|ℒ| ≤ 2n - 3`), `Jain '01`
     half-integrality (`∃ e, x*_e ≥ 1/2`), and `Singh–Lau '15` / `LNSS '09` additive degree
     relaxation.
   - Records the sharp necessity boundary of skew-supermodularity via the `K_5` balanced `2`-cut
     counterexample (`x*_e = 1/3 < 1/2` on all `10` edges) and the exact `Net+Outer` prism gap
     (`75` spanning trees, `30` of max-degree `≤ 2`, `OPT_LP(B = 2) = 5`, `OPT(B = 2) = 10`,
     `OPT(B = 3) = 0`).
   - Bridges directly into `PNP.ST17LaminarBlossomIsolationCore`,
     `PNP.RothvossMatchingPolytopeEFLBCore`, and `PNP.ChvatalGomoryRankCore`, juxtaposing local
     laminar odd-set faces (`|ℒ| ≤ n - 2` normalized, `tight_blossom_uncrossing_dichotomy`) and
     `CG`-rank `1` against Rothvoß's exponential `2 ^ Ω(n)` global LP extended-formulation lower
     bound on `PM(K_{2n})`.
2. **Iterative LP Rounding & Relaxation Landscape (`Section 2`):**
   - Unifies `Jain '01` `2`-approximation for skew-supermodular cut covers and general pairwise
     `SNDP` via residual skew-supermodularity `f'(S) = f(S) - |δ_F(S)|`;
   - Incorporates `Khuller–Vishkin '94` tree-carving lower bounds and bidirected `2`-approximation
     projection;
   - Enforces the strict unweighted scope guard for `Gabow–Goemans–Tardos–Williamson '09`:
     `ggtw09_unweighted_k_ecss_one_plus_two_div_k` achieves `< (1 + 2 / k) · OPT_LP` strictly for
     unweighted minimum-cardinality `k`-ECSS, paired with the `30`-vertex weighted `5`-ECSS witness
     `weighted_five_ecss_breaks_one_plus_two_div_k` (`OPT / OPT_LP = 8 / 5 > 7 / 5 = 1 + 2 / 5`),
     confirming that general edge-weighted `k`-ECSS requires `Jain '01`'s `2`-approximation;
   - Packages `Singh–Lau '15` `(OPT_LP, B + 1)` minimum bounded-degree spanning trees, its strict
     `Goemans '06` `(OPT_LP, B + 2)` corollary, unweighted `Fürer–Raghavachari '94` `Δ* + 1`, and
     `LNSS '09` `(2 · OPT_LP, 2 B + 3)` degree-bounded `SNDP`.
3. **`NP`-Completeness Discharges (`Section 3`):**
   - Discharges all `4` open `atlas-lean` `WantedExt/Complexity/NPComplete/` files (`7` specs):
     `GeneralizedSteinerNetworkWanted` (`1`), `MinimumKEdgeConnectedSubgraphWanted` (`2`),
     `DegreeConstrainedSpanningTreeWanted` (`2`), and `DegreeConstrainedSpanningTreeFixedKWanted`
     (`2`, for every fixed `K ≥ 2`).
4. **Peano-Free Unconditional Core & Barrier Fences (`Section 4`):**
   - Bundles Sections 1–3 with Peano-free relativization, natural-proofs, algebrization, and
     bounded-arithmetic `V⁰`/`VTC⁰`/`VNC¹` witnessing barriers (`PNP.AlgebrizationBarrier`,
     `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`, and
     `PNP.GrandBarrierSynthesis`).
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single
     optional grand capstone theorem (`iterative_rounding_and_degree_tree_grand_atlas`).

## Verified Literature (`8` Crossref DOIs, `0` Preprints)

- Kamal Jain, "A Factor 2 Approximation Algorithm for the Generalized Steiner Network Problem",
  *Combinatorica* 21(1):39–60, 2001 (`doi:10.1007/s004930170004`).
- Mohit Singh & Lap Chi Lau, "Approximating Minimum Bounded Degree Spanning Trees to within One
  of Optimal", *J. ACM* 62(2):16:1–16:19, 2015 (`doi:10.1145/2629366`).
- Lap Chi Lau, Joseph (Seffi) Naor, Mohammad R. Salavatipour, & Mohit Singh, "Survivable Network
  Design with Degree or Order Constraints", *SIAM J. Comput.* 39(3):1062–1087, 2009
  (`doi:10.1137/070700620`).
- Martin Fürer & Balaji Raghavachari, "Approximating the Minimum-Degree Steiner Tree to within
  One of Optimal", *J. Algorithms* 17(3):409–423, 1994 (`doi:10.1006/jagm.1994.1042`).
- Michel X. Goemans, "Minimum Bounded Degree Spanning Trees", *FOCS '06*, pp. 273–282, 2006
  (`doi:10.1109/focs.2006.48`).
- Samir Khuller & Uzi Vishkin, "Biconnectivity Approximations and Graph Carvings", *J. ACM*
  41(2):214–235, 1994 (`doi:10.1145/174652.174654`).
- Harold N. Gabow, Michel X. Goemans, Éva Tardos, & David P. Williamson, "Approximating the
  Smallest `k`-Edge Connected Spanning Subgraph by LP-Rounding", *Networks* 53(4):345–357, 2009
  (`doi:10.1002/net.20289`).
- Lap Chi Lau, R. Ravi, & Mohit Singh, *Iterative Methods in Combinatorial Optimization*,
  Cambridge University Press, 2011 (`doi:10.1017/cbo9780511977152`).

## Prior-Art Credits & Discharged External Specifications

- Prior Lean 4 laminar/network work is credited and distinguished from this suite:
  - `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`):
    `PaperLib/Combinatorics/Network/LaminarRounding.lean` (Nash–Williams two-laminar `1/n`
    circulation rounding), `PaperLib/Combinatorics/Hypergraph/CutUncrossing.lean` (hypergraph
    `k`-partition uncrossing), and `PaperLib/Optimization/Combinatorial/RobustNetworkApprox.lean`
    (`FRT` `144 log |V|` robust network design).
  - `https://github.com/TauCetiProject/TauCeti` (commit
    `268e28a4cce8667d4dcb4929416c9293537510ea`): `TauCeti/Data/Finset/Laminar.lean` (finset
    crossing predicates).
- Discharged external `NP`-completeness specifications from
  `https://github.com/facebookresearch/atlas-lean` (commit
  `fa4d5f056bd2b77bc77c17525b987f51a42d1cdb`):
  - `WantedExt/Complexity/NPComplete/GeneralizedSteinerNetworkWanted.lean`;
  - `WantedExt/Complexity/NPComplete/MinimumKEdgeConnectedSubgraphWanted.lean`;
  - `WantedExt/Complexity/NPComplete/DegreeConstrainedSpanningTreeWanted.lean`;
  - `WantedExt/Complexity/NPComplete/DegreeConstrainedSpanningTreeFixedKWanted.lean`.
-/

set_option autoImplicit false

namespace PNP.IterativeRoundingAndDegreeTreeAtlas

open scoped BigOperators
open PNP.JainSkewSupermodularUncrossingCore
open PNP.IterativeRoundingSndpAndKEcssCore
open PNP.SinghLauBoundedDegreeTreeCore

/-! ## Section 1: Polyhedral Sparsity Spectrum — TU vs. Laminar Uncrossing vs. Global `LP-EF` -/

section PolyhedralSpectrumBridge

/-- **Bridge 1 (`bridge_polyhedral_spectrum_tu_laminar_ef`):**
Contrasts the four canonical polyhedral integrality and extended-formulation regimes across our
three core modules and the repository's live `TU`, `CG`-rank, `ST '17`, and `Rothvoß '14` modules:
1. **Totally Unimodular (`Δ(A) ≤ 1`, `CG`-rank `0`):** every basic solution of `{A x ≤ b, x ≥ 0}`
   is integral (`hoffman_kruskal_integral_vertices`), `A.IsTotallyUnimodular ↔ maxSubdet A ≤ 1`,
   and `k33CographicRep` witnesses cographic total unimodularity.
2. **Non-TU Skew-Supermodular Laminar Extreme Points (`Jain '01`):** even when the tight cut matrix
   fails TU (`c5SingletonMat.det = 2`, `¬c5SingletonMat.IsTotallyUnimodular`), skew-supermodular
   uncrossing yields a laminar basis `|ℒ| ≤ 2n - 3` and guarantees `∃ e, x*_e ≥ 1/2` (tight at
   `C_5` with `LP = 5/2`, `OPT = 4`, `8/5`), whereas dropping skew-supermodularity breaks `1/2` on
   `K_5` (`x*_e = 1/3 < 1/2` on all `10` edges).
3. **Laminar Subtour + Degree Extreme Points (`Singh–Lau '15`, `LNSS '09`, `Net+Outer`):**
   strictly fractional extreme points yield a droppable degree constraint (`deg(v) ≤ B_rem v + 1`
   for MBDST; `deg(v) ≤ 4` for degree-bounded SNDP), matching the exact `Net+Outer` integrality gap
   (`75` spanning trees, `30` of max-degree `≤ 2`, `OPT_LP(B = 2) = 5`, `OPT(B = 2) = 10`,
   `OPT(B = 3) = 0`).
4. **Local Laminar Blossom Faces vs. Exponential Global `LP-EF` (`ST '17`, `Rothvoß '14`, `CG`):**
   local tight odd-set faces stay tiny (`|ℒ| ≤ n - 2` normalized, `CG`-rank `1` on `PM(K_{2n})`)
   while global static LP extended formulations require `exp(δ n) / n ≤ r` under Rothvoß's
   rectangle inequality and fractional `CGPolytope r P` survival obstructs `r`-round refutations. -/
theorem bridge_polyhedral_spectrum_tu_laminar_ef :
    -- (A) Total Unimodularity (`Δ(A) ≤ 1`, Hoffman–Kruskal exact integrality, `M*(K_{3,3})`):
    ((∀ {m n : Type} [Fintype n] [DecidableEq n] {A : Matrix m n ℤ},
        A.IsTotallyUnimodular → ∀ (b : m → ℤ) {x : n → ℚ},
        PNP.TotalUnimodularityCharacterizationsCore.IsBasicSolution
          (PNP.TotalUnimodularityCharacterizationsCore.hkSystem A) (Sum.elim b 0) x →
        ∀ j, ∃ z : ℤ, x j = z) ∧
     (∀ {m n : Nat} (A : Matrix (Fin m) (Fin n) ℤ),
        A.IsTotallyUnimodular ↔
          PNP.TotalUnimodularityCharacterizationsCore.maxSubdet A ≤ 1) ∧
     PNP.TotalUnimodularityCharacterizationsCore.k33CographicRep.IsTotallyUnimodular) ∧
    -- (B) Non-TU Laminar Skew-Supermodular Uncrossing, `Jain '01` `1/2`, `C_5` tightness, & `K_5` `1/3`:
    ((∀ {n m : Nat}, 2 ≤ n → ∀ (G : UndirEdgeSet n m) {ℒ : Finset (Finset (Fin n))},
        PNP.ST17LaminarBlossomIsolationCore.IsLaminar ℒ →
        LinearIndependent ℚ (fun S : ℒ => cutRowVec G S.1) → ℒ.card ≤ 2 * n - 3) ∧
     (∀ {n m : Nat}, 1 ≤ m → ∀ {G : UndirEdgeSet n m} {f : Finset (Fin n) → ℤ},
        IsSkewSupermodular f → ∀ {x : Fin m → ℚ}, IsCutCoverLPFeasible G f x →
        ((∃ e : Fin m, x e = 0 ∨ x e = 1) ∨
          Submodule.span ℚ
            {v : Fin m → ℚ | ∃ S : Finset (Fin n), IsTightCut G f x S ∧ cutRowVec G S = v} = ⊤) →
        (∃ e : Fin m, x e = 0) ∨ (∃ e : Fin m, (1 / 2 : ℚ) ≤ x e)) ∧
     (c5SingletonMat.det = 2 ∧ ¬c5SingletonMat.IsTotallyUnimodular ∧
        (∑ e : Fin 5, c5HalfVec e = (5 / 2 : ℚ)) ∧ (4 : ℚ) / (5 / 2 : ℚ) = 8 / 5) ∧
     (¬IsSkewSupermodular k5BalancedTwoCutReq ∧
        IsCutCoverLPFeasible k5Graph k5BalancedTwoCutReq k5ThirdVec ∧
        (∀ e : Fin 10, k5ThirdVec e < (1 / 2 : ℚ)) ∧ k5TwoCutMat.det ≠ 0)) ∧
    -- (C) `Singh–Lau '15` / `LNSS '09` BFS Dichotomies & `Net+Outer` Witness:
    ((∀ {n m k : Nat}, 1 ≤ k → ∀ {G : UndirEdgeSet n m} {F : Finset (Fin m)}
        {G_rem : UndirEdgeSet n k} {y : Fin k → ℚ},
        (∀ e : Fin k, 0 < y e) → (∀ e : Fin k, y e < 1) →
        ∀ {ℒ : Finset (Finset (Fin n))}, (∀ S ∈ ℒ, IsTightSubtour G F G_rem y S) →
        PNP.ST17LaminarBlossomIsolationCore.IsLaminar ℒ →
        ∀ {T : Finset (Fin n)} {B_rem : Fin n → Nat},
        (∀ v ∈ T, cutSum G_rem {v} y = (B_rem v : ℚ)) →
        LinearIndependent ℚ
          (Sum.elim (fun S : ℒ => internalRowVec G_rem S.1)
            (fun v : T => cutRowVec G_rem {v.1})) →
        ℒ.card + T.card = k → ∃ v ∈ T, cutCard G_rem {v} ≤ B_rem v + 1) ∧
     (∀ {n k : Nat}, 1 ≤ k → ∀ {G_rem : UndirEdgeSet n k} {f : Finset (Fin n) → ℤ}
        {y : Fin k → ℚ},
        (∀ e : Fin k, 0 < y e) → (∀ e : Fin k, y e < 1 / 2) →
        ∀ {ℒ : Finset (Finset (Fin n))}, PNP.ST17LaminarBlossomIsolationCore.IsLaminar ℒ →
        (∀ S ∈ ℒ, cutSum G_rem S y = (f S : ℚ) ∧ 1 ≤ f S ∧ S.Nonempty) →
        ∀ {T : Finset (Fin n)},
        LinearIndependent ℚ
          (Sum.elim (fun S : ℒ => cutRowVec G_rem S.1) (fun v : T => cutRowVec G_rem {v.1})) →
        ℒ.card + T.card = k → ∃ v ∈ T, cutCard G_rem {v} ≤ 4) ∧
     ((∑ a : Fin 16, ∑ b : Fin 32, if netOuterTreeMask (a.1 * 32 + b.1) then 1 else 0) = 75 ∧
      (∑ a : Fin 16, ∑ b : Fin 32,
        if netOuterTreeMask (a.1 * 32 + b.1) &&
          decide (∀ v : Fin 6, netOuterMaskDeg (a.1 * 32 + b.1) v ≤ 2) then 1 else 0) = 30 ∧
      (∑ e : Fin 9, netOuterCost e * netOuterFracVec e = 5) ∧
      (∃ T₂ : Finset (Fin 9), (graphOfEdgeSubset netOuterGraph T₂).IsTree ∧
        (∀ v : Fin 6, cutCardOn netOuterGraph T₂ {v} ≤ 2) ∧ ∑ e ∈ T₂, netOuterCost e = 10) ∧
      (∃ T₃ : Finset (Fin 9), (graphOfEdgeSubset netOuterGraph T₃).IsTree ∧
        (∀ v : Fin 6, cutCardOn netOuterGraph T₃ {v} ≤ 3) ∧ ∑ e ∈ T₃, netOuterCost e = 0))) ∧
    -- (D) Live `ST '17` Laminar Blossom Faces vs. `Rothvoß '14` `2 ^ Ω(n)` `LP-EF` & `CG`-Rank:
    ((∀ (n : Nat), 2 ≤ n →
        ∀ F : PNP.ST17LaminarBlossomIsolationCore.LaminarBlossomFace n, F.blossoms.card ≤ n - 2) ∧
     (∀ {n rCut k r : Nat} {δ : ℝ},
        1 ≤ n → Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
        PNP.RothvossMatchingPolytopeEFLBCore.RothvossRectInequality n rCut k δ →
        ∀ (eU : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)) ≃
            PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)
          (eM : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n)) ≃
            PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n),
          PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
            (fun i j => (PNP.RothvossMatchingPolytopeEFLBCore.matchingSlack (eU i).val (eM j) : ℝ)) r →
          Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ)) ∧
     (∀ {n r : Nat} {P : PNP.ChvatalGomoryRankCore.PolySystem n},
        (∃ x : Fin n → ℚ, PNP.ChvatalGomoryRankCore.CGPolytope r P x) →
        PNP.ChvatalGomoryRankCore.CGRankAtLeast (r + 1) P) ∧
     (∀ {n : Nat}, 0 < n → ∀ (cnf : PNP.PigeonholeTreeResolution.CNF n),
        (∀ c ∈ cnf, (c.map PNP.PigeonholeTreeResolution.Lit.var).Nodup) →
        cnf.Unsatisfiable →
        PNP.ChvatalGomoryRankCore.HasCGRefutation (n - 1)
          (PNP.ChvatalGomoryRankCore.cnfToPolySystem cnf))) :=
  ⟨⟨fun {_ _} _ _ {_} hA b {_} hx =>
      PNP.TotalUnimodularityCharacterizationsCore.hoffman_kruskal_integral_vertices hA b hx,
    fun A => PNP.TotalUnimodularityCharacterizationsCore.isTotallyUnimodular_iff_maxSubdet_le_one A,
    PNP.TotalUnimodularityCharacterizationsCore.k33_cographic_witnesses.1⟩,
   ⟨fun {_ _} hn G {_} hlam hli => laminar_li_cuts_card_le_two_n_sub_three hn G hlam hli,
    fun {_ _} hm {_ _} hf {_} hx hbfs => jain01_box_bfs_dichotomy hm hf hx hbfs,
    ⟨c5_half_bfs_and_eight_fifths_gap.2.2.2.2.1.1,
     c5_half_bfs_and_eight_fifths_gap.2.2.2.2.1.2,
     c5_half_bfs_and_eight_fifths_gap.2.2.1,
     c5_half_bfs_and_eight_fifths_gap.2.2.2.2.2.2.2.2.1⟩,
    ⟨k5_non_skew_supermodular_one_third_counterexample.1.2.2,
     k5_non_skew_supermodular_one_third_counterexample.2.1.1,
     k5_non_skew_supermodular_one_third_counterexample.2.1.2.2,
     k5_non_skew_supermodular_one_third_counterexample.2.2.1⟩⟩,
   ⟨fun {_ _ _} hk {_ _ _ _} hy_pos hy_lt {_} hℒ_t hℒ_l {_ _} hT_t hli hc =>
      singhLau15_bfs_dichotomy hk hy_pos hy_lt hℒ_t hℒ_l hT_t hli hc,
    fun {_ _} hk {_ _ _} hy_pos hy_half {_} hℒ_l hℒ_p {_} hli hc =>
      lnss09_bfs_dichotomy hk hy_pos hy_half hℒ_l hℒ_p hli hc,
    ⟨netOuter_witness_theorem.1, netOuter_witness_theorem.2.1,
     netOuter_witness_theorem.2.2.2.2.2.1.2.2.2.2,
     netOuter_witness_theorem.2.2.2.1, netOuter_witness_theorem.2.2.2.2.1⟩⟩,
   ⟨PNP.ST17LaminarBlossomIsolationCore.st17_local_laminar_face_vs_rothvoss_global_ef.1,
    PNP.ST17LaminarBlossomIsolationCore.st17_local_laminar_face_vs_rothvoss_global_ef.2.2.2.2.2.2.1,
    fun hne => PNP.ChvatalGomoryRankCore.cgPolytope_nonempty_cgRankAtLeast hne,
    fun hn cnf hnd hunsat =>
      PNP.ChvatalGomoryRankCore.unsat_nodup_cnf_hasCGRefutation hn cnf hnd hunsat⟩⟩

end PolyhedralSpectrumBridge

/-! ## Section 2: Iterative Rounding & Iterative Relaxation Algorithmic Landscape -/

section IterativeRoundingLandscapeBridge

/-- **Bridge 2 (`bridge_iterative_rounding_and_relaxation_landscape`):**
Unifies all iterative LP rounding and relaxation approximation guarantees alongside the exact
unweighted-vs.-weighted scope boundary for `k`-ECSS:
1. **`Jain '01` `SNDP` `2`-Approximation:** residual skew-supermodularity of
   `f'(S) = f(S) - |δ_F(S)|` yields `∑_{e ∈ F} c_e ≤ 2 · OPT_LP` for every skew-supermodular cut
   requirement and every symmetric pairwise `SNDP` instance (`jain01_iterative_rounding_two_approx`,
   `jain01_sndp_pairwise_two_approx`).
2. **`Khuller–Vishkin '94` Biconnectivity & Tree Carvings:** tree-carving `2(p - 1) ≤ |F|` lower
   bound and bidirected `2`-approx projection (`kv94_tree_carving_two_ecss_lower_bound`,
   `kv94_bidirected_projection_two_approx`).
3. **`GGTW '09` Unweighted `(1 + 2 / k)` vs. Weighted `k`-ECSS Scope Boundary:**
   `ggtw09_unweighted_k_ecss_one_plus_two_div_k` achieves `|F| < (1 + 2 / k) · OPT_LP` strictly
   for unweighted minimum-cardinality `k`-ECSS, whereas `weighted_five_ecss_breaks_one_plus_two_div_k`
   exhibits a `30`-vertex simple weighted `5`-ECSS graph with exact gap
   `OPT / OPT_LP = 8 / 5 > 7 / 5 = 1 + 2 / 5` (so general weighted `k`-ECSS uses `Jain '01` `2`).
4. **`Singh–Lau '15`, `Goemans '06`, `Fürer–Raghavachari '94`, & `LNSS '09`:**
   `(OPT_LP, B + 1)` MBDST beating `Goemans '06` `(OPT_LP, B + 2)` and matching unweighted
   `FR '94` `Δ* + 1`, plus `(2 · OPT_LP, 2 B + 3)` degree-bounded `SNDP`. -/
theorem bridge_iterative_rounding_and_relaxation_landscape :
    -- (A) `Jain '01` residual skew-supermodularity & `2`-approx `SNDP`:
    ((∀ {n m : Nat} (G : UndirEdgeSet n m) {f : Finset (Fin n) → ℤ},
        IsSkewSupermodular f → ∀ F : Finset (Fin m), IsSkewSupermodular (residualCutReq G f F)) ∧
     (∀ {n m : Nat} (G : UndirEdgeSet n m) {c : Fin m → ℚ}, (∀ e, 0 ≤ c e) →
        ∀ {f : Finset (Fin n) → ℤ}, IsSkewSupermodular f →
        ∀ {x : Fin m → ℚ}, IsCutCoverLPFeasible G f x →
        ∃ F : Finset (Fin m),
          (∀ S, f S ≤ (cutCardOn G F S : ℤ)) ∧ (∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x e) ∧
     (∀ {n m : Nat} (G : UndirEdgeSet n m) {c : Fin m → ℚ}, (∀ e, 0 ≤ c e) →
        ∀ (r : Fin n → Fin n → Nat), (∀ u v, r u v = r v u) →
        ∀ {x : Fin m → ℚ}, IsCutCoverLPFeasible G (sndpPairReq r) x →
        ∃ F : Finset (Fin m),
          (∀ S, sndpPairReq r S ≤ (cutCardOn G F S : ℤ)) ∧
          (∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x e)) ∧
    -- (B) `Khuller–Vishkin '94` tree-carving `2`-ECSS lower bound:
    (∀ {n m p : Nat} {G : UndirEdgeSet n m}, 2 ≤ p → TreeCarving G p →
      ∀ {F : Finset (Fin m)},
        (∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) → 2 ≤ cutCardOn G F S) →
        2 * (p - 1) ≤ F.card) ∧
    -- (C) `GGTW '09` unweighted `(1 + 2 / k)` `k`-ECSS & `30`-vertex weighted `5`-ECSS counterexample:
    ((∀ {n m k : Nat}, 2 ≤ n → 1 ≤ k → ∀ (G : UndirEdgeSet n m) {x : Fin m → ℚ},
        IsCutCoverLPFeasible G (uniformKCutReq n k) x →
        ∃ F : Finset (Fin m),
          (∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) → k ≤ cutCardOn G F S) ∧
          (F.card : ℚ) ≤ (∑ e : Fin m, x e) + (n : ℚ) - 1 ∧
          (F.card : ℚ) < (1 + 2 / (k : ℚ)) * ∑ e : Fin m, x e) ∧
     (IsCutCoverLPFeasible weighted5Ecss30Graph (uniformKCutReq 30 5) weighted5Ecss30FracVec ∧
      (∑ e : Fin 90, weighted5Ecss30Cost e * weighted5Ecss30FracVec e = (5 / 2 : ℚ)) ∧
      (∀ F : Finset (Fin 90),
        (∀ S : Finset (Fin 30), ¬(S = ∅ ∨ S = Finset.univ) →
          5 ≤ cutCardOn weighted5Ecss30Graph F S) →
        (4 : ℚ) ≤ ∑ e ∈ F, weighted5Ecss30Cost e) ∧
      (4 : ℚ) / (5 / 2 : ℚ) = 8 / 5 ∧ (1 + 2 / (5 : ℚ) < (8 / 5 : ℚ)))) ∧
    -- (D) `Singh–Lau '15` `(OPT_LP, B + 1)`, `Goemans '06` `B + 2`, `FR '94` `Δ* + 1`, & `LNSS '09`:
    ((∀ {n m : Nat}, 1 ≤ n → ∀ (G : UndirEdgeSet n m) (c : Fin m → ℚ) (B : Fin n → Nat)
        (W : Finset (Fin n)) {x₀ : Fin m → ℚ},
        (∀ e, 0 ≤ x₀ e ∧ x₀ e ≤ 1) → (∑ e : Fin m, x₀ e = (n : ℚ) - 1) →
        (∀ S : Finset (Fin n), S.Nonempty → internalSum G S x₀ ≤ (S.card : ℚ) - 1) →
        (∀ v ∈ W, cutSum G {v} x₀ ≤ (B v : ℚ)) →
        ∃ T_edges : Finset (Fin m), (graphOfEdgeSubset G T_edges).IsTree ∧
          T_edges.card = n - 1 ∧ (∑ e ∈ T_edges, c e) ≤ ∑ e : Fin m, c e * x₀ e ∧
          ∀ v ∈ W, cutCardOn G T_edges {v} ≤ B v + 1) ∧
     (∀ {n m : Nat}, 1 ≤ n → ∀ (G : UndirEdgeSet n m) (c : Fin m → ℚ) (B : Fin n → Nat)
        (W : Finset (Fin n)) {x₀ : Fin m → ℚ},
        (∀ e, 0 ≤ x₀ e ∧ x₀ e ≤ 1) → (∑ e : Fin m, x₀ e = (n : ℚ) - 1) →
        (∀ S : Finset (Fin n), S.Nonempty → internalSum G S x₀ ≤ (S.card : ℚ) - 1) →
        (∀ v ∈ W, cutSum G {v} x₀ ≤ (B v : ℚ)) →
        ∃ T_edges : Finset (Fin m), (graphOfEdgeSubset G T_edges).IsTree ∧
          (∑ e ∈ T_edges, c e) ≤ ∑ e : Fin m, c e * x₀ e ∧
          ∀ v ∈ W, cutCardOn G T_edges {v} ≤ B v + 2) ∧
     (∀ {n m : Nat}, 1 ≤ n → ∀ (G : UndirEdgeSet n m) (Δstar : Nat) {T_opt : Finset (Fin m)},
        IsSubtourAcyclic G T_opt → T_opt.card = n - 1 →
        (∀ v : Fin n, cutCardOn G T_opt {v} ≤ Δstar) →
        ∃ T_edges : Finset (Fin m), (graphOfEdgeSubset G T_edges).IsTree ∧
          ∀ v : Fin n, cutCardOn G T_edges {v} ≤ Δstar + 1) ∧
     (∀ {n m : Nat} (G : UndirEdgeSet n m) {f : Finset (Fin n) → ℤ},
        IsSkewSupermodular f → ∀ {c : Fin m → ℚ}, (∀ e, 0 ≤ c e) →
        ∀ (B : Fin n → Nat) (W : Finset (Fin n)) {x₀ : Fin m → ℚ},
        IsCutCoverLPFeasible G f x₀ → (∀ v ∈ W, cutSum G {v} x₀ ≤ (B v : ℚ)) →
        ∃ F : Finset (Fin m),
          (∀ S, f S ≤ (cutCardOn G F S : ℤ)) ∧
          (∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x₀ e ∧
          ∀ v ∈ W, cutCardOn G F {v} ≤ 2 * B v + 3)) :=
  ⟨⟨fun {_ _} G {_} hf F => residualCutReq_isSkewSupermodular G hf F,
    fun {_ _} G {_} hc {_} hf {_} hx => jain01_iterative_rounding_two_approx G hc hf hx,
    fun {_ _} G {_} hc r hr {_} hx => jain01_sndp_pairwise_two_approx G hc r hr hx⟩,
   fun {_ _ _ _} hp C {_} h2ec => kv94_tree_carving_two_ecss_lower_bound hp C h2ec,
   ⟨fun {_ _ _} hn hk G {_} hx => ggtw09_unweighted_k_ecss_one_plus_two_div_k hn hk G hx,
    ⟨weighted_five_ecss_breaks_one_plus_two_div_k.2.1,
     weighted_five_ecss_breaks_one_plus_two_div_k.2.2.1,
     weighted_five_ecss_breaks_one_plus_two_div_k.2.2.2.2.1.2.2,
     weighted_five_ecss_breaks_one_plus_two_div_k.2.2.2.2.2.1,
     weighted_five_ecss_breaks_one_plus_two_div_k.2.2.2.2.2.2⟩⟩,
   ⟨fun {_ _} hn G c B W {_} hbox htot hsub hdeg =>
      singhLau15_iterative_relaxation_opt_B_plus_one hn G c B W hbox htot hsub hdeg,
    fun {_ _} hn G c B W {_} hbox htot hsub hdeg =>
      goemans06_B_plus_two_corollary hn G c B W hbox htot hsub hdeg,
    fun {_ _} hn G Δstar {_} hacyc hcard hdeg =>
      furerRaghavachari94_unweighted_delta_plus_one hn G Δstar hacyc hcard hdeg,
    fun {_ _} G {_} hf {_} hc B W {_} hfeas hdeg =>
      lnss09_degree_bounded_sndp_two_twoB_plus_three G hf hc B W hfeas hdeg⟩⟩

end IterativeRoundingLandscapeBridge

/-! ## Section 3: Four Discharged `atlas-lean` `WantedExt` `NP`-Completeness Specifications -/

section AtlasLeanNPCompleteDischarges

/-- **Bridge 3 (`bridge_atlas_lean_np_complete_discharges`):**
Packages all four `NP`-completeness reductions (`7` total specifications across `atlas-lean`'s
`WantedExt/Complexity/NPComplete/` suite), proving both polynomial-time verifiable `NP` membership
and exact `3-SAT` many-one reductions via the shared Sipser `L = 3k + 3` directed Hamiltonian path
and Split-`3` gadgets:
1. `GeneralizedSteinerNetworkWanted` (`gsnFeasible_iff_exists_certificate`,
   `satisfiable3SAT_iff_gsnFeasible`);
2. `MinimumKEdgeConnectedSubgraphWanted` (`minKEdgeConnFeasible_iff_exists_certificate`,
   `satisfiable3SAT_iff_minKEdgeConnFeasible`);
3. `DegreeConstrainedSpanningTreeWanted` (`dcstFeasible_iff_exists_certificate`,
   `satisfiable3SAT_iff_dcstFeasible`);
4. `DegreeConstrainedSpanningTreeFixedKWanted` (`dcstFeasible_iff_exists_certificate`,
   `satisfiable3SAT_iff_dcstFixedKFeasible` for every fixed `K ≥ 2`). -/
theorem bridge_atlas_lean_np_complete_discharges :
    -- (1) `GeneralizedSteinerNetwork` (`NP` membership + `3-SAT` reduction):
    ((∀ {i : GeneralizedSteinerNetworkInstance},
        GeneralizedSteinerNetworkWellFormed i →
        (GeneralizedSteinerNetworkFeasible i ↔
          ∃ cert : GSNCertificate i, verifyGSNCertificate i cert = true)) ∧
     (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          GeneralizedSteinerNetworkFeasible (reduce3SATToGSN φ))) ∧
    -- (2) `MinimumKEdgeConnectedSubgraph` (`NP` membership + `3-SAT` reduction):
    ((∀ {i : MinimumKConnectedSubgraphInstance},
        MinimumKConnectedSubgraphWellFormed i →
        (MinimumKEdgeConnectedSubgraphFeasible i ↔
          ∃ cert : MinKEdgeConnCertificate i, verifyMinKEdgeConnCertificate i cert = true)) ∧
     (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          MinimumKEdgeConnectedSubgraphFeasible (reduce3SATToMinKEdgeConn φ))) ∧
    -- (3) `DegreeConstrainedSpanningTree` & `FixedK` (`∀ K ≥ 2`, `NP` membership + `3-SAT` reduction):
    ((∀ {i : DegreeConstrainedSpanningTreeInstance},
        DegreeConstrainedSpanningTreeWellFormed i →
        (DegreeConstrainedSpanningTreeFeasible i ↔
          ∃ cert : DCSTCertificate i,
            cert.edges.length ≤ i.2.1.length ∧ verifyDCSTCertificate i cert = true)) ∧
     (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          DegreeConstrainedSpanningTreeFeasible (reduce3SATToDCST φ)) ∧
     (∀ (K : Nat), 2 ≤ K → ∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          DegreeConstrainedSpanningTreeFeasible
            (dcstWithBound K (reduce3SATToDCSTFixedK K φ)))) :=
  ⟨⟨fun hwf => gsnFeasible_iff_exists_certificate hwf, satisfiable3SAT_iff_gsnFeasible⟩,
   ⟨fun hwf => minKEdgeConnFeasible_iff_exists_certificate hwf,
    satisfiable3SAT_iff_minKEdgeConnFeasible⟩,
   ⟨fun hwf => dcstFeasible_iff_exists_certificate hwf, satisfiable3SAT_iff_dcstFeasible,
    satisfiable3SAT_iff_dcstFixedKFeasible⟩⟩

end AtlasLeanNPCompleteDischarges

/-! ## Section 4: Unconditional Peano-Free Synthesis & Barrier Fences -/

section UnconditionalCore

/-- **Unconditional Peano-Free Master Synthesis
(`iterative_rounding_and_degree_tree_unconditional_core`):**
Unites the entire iterative-LP / bounded-degree-tree / `NP`-completeness suite with the
repository's **Peano-free** complexity-theoretic barrier fences (`AlgebrizationBarrier`,
`NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`) — with
**ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem iterative_rounding_and_degree_tree_unconditional_core :
    -- (1) TU vs. Non-TU Laminar `1/2`, `K_5` `1/3`, `Net+Outer`, & `ST '17` / `Rothvoß '14` EF:
    ((c5SingletonMat.det = 2 ∧ ¬c5SingletonMat.IsTotallyUnimodular) ∧
     (¬IsSkewSupermodular k5BalancedTwoCutReq ∧
       (∀ e : Fin 10, k5ThirdVec e < (1 / 2 : ℚ))) ∧
     ((∑ a : Fin 16, ∑ b : Fin 32, if netOuterTreeMask (a.1 * 32 + b.1) then 1 else 0) = 75 ∧
       (∑ e : Fin 9, netOuterCost e * netOuterFracVec e = 5)) ∧
     (∀ (n : Nat), 2 ≤ n →
       ∀ F : PNP.ST17LaminarBlossomIsolationCore.LaminarBlossomFace n, F.blossoms.card ≤ n - 2) ∧
     PNP.TotalUnimodularityCharacterizationsCore.k33CographicRep.IsTotallyUnimodular) ∧
    -- (2) `Jain '01` `2`-Approx, `GGTW '09` Unweighted vs. Weighted `5`-ECSS, `Singh–Lau`, & `LNSS`:
    ((∀ {n m : Nat} (G : UndirEdgeSet n m) {c : Fin m → ℚ}, (∀ e, 0 ≤ c e) →
        ∀ {f : Finset (Fin n) → ℤ}, IsSkewSupermodular f →
        ∀ {x : Fin m → ℚ}, IsCutCoverLPFeasible G f x →
        ∃ F : Finset (Fin m),
          (∀ S, f S ≤ (cutCardOn G F S : ℤ)) ∧ (∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x e) ∧
     (∀ {n m k : Nat}, 2 ≤ n → 1 ≤ k → ∀ (G : UndirEdgeSet n m) {x : Fin m → ℚ},
        IsCutCoverLPFeasible G (uniformKCutReq n k) x →
        ∃ F : Finset (Fin m),
          (∀ S : Finset (Fin n), ¬(S = ∅ ∨ S = Finset.univ) → k ≤ cutCardOn G F S) ∧
          (F.card : ℚ) ≤ (∑ e : Fin m, x e) + (n : ℚ) - 1 ∧
          (F.card : ℚ) < (1 + 2 / (k : ℚ)) * ∑ e : Fin m, x e) ∧
     ((4 : ℚ) / (5 / 2 : ℚ) = 8 / 5 ∧ (1 + 2 / (5 : ℚ) < (8 / 5 : ℚ))) ∧
     (∀ {n m : Nat}, 1 ≤ n → ∀ (G : UndirEdgeSet n m) (c : Fin m → ℚ) (B : Fin n → Nat)
        (W : Finset (Fin n)) {x₀ : Fin m → ℚ},
        (∀ e, 0 ≤ x₀ e ∧ x₀ e ≤ 1) → (∑ e : Fin m, x₀ e = (n : ℚ) - 1) →
        (∀ S : Finset (Fin n), S.Nonempty → internalSum G S x₀ ≤ (S.card : ℚ) - 1) →
        (∀ v ∈ W, cutSum G {v} x₀ ≤ (B v : ℚ)) →
        ∃ T_edges : Finset (Fin m), (graphOfEdgeSubset G T_edges).IsTree ∧
          T_edges.card = n - 1 ∧ (∑ e ∈ T_edges, c e) ≤ ∑ e : Fin m, c e * x₀ e ∧
          ∀ v ∈ W, cutCardOn G T_edges {v} ≤ B v + 1) ∧
     (∀ {n m : Nat} (G : UndirEdgeSet n m) {f : Finset (Fin n) → ℤ},
        IsSkewSupermodular f → ∀ {c : Fin m → ℚ}, (∀ e, 0 ≤ c e) →
        ∀ (B : Fin n → Nat) (W : Finset (Fin n)) {x₀ : Fin m → ℚ},
        IsCutCoverLPFeasible G f x₀ → (∀ v ∈ W, cutSum G {v} x₀ ≤ (B v : ℚ)) →
        ∃ F : Finset (Fin m),
          (∀ S, f S ≤ (cutCardOn G F S : ℤ)) ∧
          (∑ e ∈ F, c e) ≤ 2 * ∑ e : Fin m, c e * x₀ e ∧
          ∀ v ∈ W, cutCardOn G F {v} ≤ 2 * B v + 3)) ∧
    -- (3) All `4` Discharged `atlas-lean` `WantedExt` `NP`-Completeness Reductions:
    ((∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          GeneralizedSteinerNetworkFeasible (reduce3SATToGSN φ)) ∧
     (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          MinimumKEdgeConnectedSubgraphFeasible (reduce3SATToMinKEdgeConn φ)) ∧
     (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          DegreeConstrainedSpanningTreeFeasible (reduce3SATToDCST φ)) ∧
     (∀ (K : Nat), 2 ≤ K → ∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          DegreeConstrainedSpanningTreeFeasible
            (dcstWithBound K (reduce3SATToDCSTFixedK K φ)))) ∧
    -- (4) Peano-Free Classical & Bounded-Arithmetic Barrier Fences:
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
       ¬PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) :=
  ⟨⟨⟨bridge_polyhedral_spectrum_tu_laminar_ef.2.1.2.2.1.1,
     bridge_polyhedral_spectrum_tu_laminar_ef.2.1.2.2.1.2.1⟩,
    ⟨bridge_polyhedral_spectrum_tu_laminar_ef.2.1.2.2.2.1,
     bridge_polyhedral_spectrum_tu_laminar_ef.2.1.2.2.2.2.2.1⟩,
    ⟨bridge_polyhedral_spectrum_tu_laminar_ef.2.2.1.2.2.1,
     bridge_polyhedral_spectrum_tu_laminar_ef.2.2.1.2.2.2.2.1⟩,
    bridge_polyhedral_spectrum_tu_laminar_ef.2.2.2.1,
    bridge_polyhedral_spectrum_tu_laminar_ef.1.2.2⟩,
   ⟨bridge_iterative_rounding_and_relaxation_landscape.1.2.1,
    bridge_iterative_rounding_and_relaxation_landscape.2.2.1.1,
    ⟨bridge_iterative_rounding_and_relaxation_landscape.2.2.1.2.2.2.2.1,
     bridge_iterative_rounding_and_relaxation_landscape.2.2.1.2.2.2.2.2⟩,
    bridge_iterative_rounding_and_relaxation_landscape.2.2.2.1,
    bridge_iterative_rounding_and_relaxation_landscape.2.2.2.2.2.2⟩,
   ⟨bridge_atlas_lean_np_complete_discharges.1.2,
    bridge_atlas_lean_np_complete_discharges.2.1.2,
    bridge_atlas_lean_np_complete_discharges.2.2.2.1,
    bridge_atlas_lean_np_complete_discharges.2.2.2.2⟩,
   ⟨⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1.1,
     PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone
(`iterative_rounding_and_degree_tree_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `iterative_rounding_and_degree_tree_unconditional_core` with the live
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample` capstones. -/
theorem iterative_rounding_and_degree_tree_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Iterative-LP polyhedral sparsity, `C_5`, `K_5`, `Net+Outer`, & `GGTW` scope guard:
    ((c5SingletonMat.det = 2 ∧ ¬c5SingletonMat.IsTotallyUnimodular) ∧
     (¬IsSkewSupermodular k5BalancedTwoCutReq ∧
       (∀ e : Fin 10, k5ThirdVec e < (1 / 2 : ℚ))) ∧
     ((∑ a : Fin 16, ∑ b : Fin 32, if netOuterTreeMask (a.1 * 32 + b.1) then 1 else 0) = 75 ∧
       (4 : ℚ) / (5 / 2 : ℚ) = 8 / 5 ∧ (1 + 2 / (5 : ℚ) < (8 / 5 : ℚ)))) ∧
    -- (2) All `4` `atlas-lean` `WantedExt` `NP`-completeness discharges:
    ((∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          GeneralizedSteinerNetworkFeasible (reduce3SATToGSN φ)) ∧
     (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          MinimumKEdgeConnectedSubgraphFeasible (reduce3SATToMinKEdgeConn φ)) ∧
     (∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          DegreeConstrainedSpanningTreeFeasible (reduce3SATToDCST φ)) ∧
     (∀ (K : Nat), 2 ≤ K → ∀ φ : PNP.GJ78StrongNP.Formula3SAT,
        PNP.GJ78StrongNP.Satisfiable3SAT φ ↔
          DegreeConstrainedSpanningTreeFeasible
            (dcstWithBound K (reduce3SATToDCSTFixedK K φ)))) ∧
    -- (3) Consistency-scoped `GrandBarrierSynthesis` & non-extensional barrier counterexamples:
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨⟨iterative_rounding_and_degree_tree_unconditional_core.1.1,
    iterative_rounding_and_degree_tree_unconditional_core.1.2.1,
    ⟨iterative_rounding_and_degree_tree_unconditional_core.1.2.2.1.1,
     iterative_rounding_and_degree_tree_unconditional_core.2.1.2.2.1.1,
     iterative_rounding_and_degree_tree_unconditional_core.2.1.2.2.1.2⟩⟩,
   iterative_rounding_and_degree_tree_unconditional_core.2.2.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.IterativeRoundingAndDegreeTreeAtlas
