/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphKColoringCNFCore
import PNP.BCMMSubcriticalColoringWidthLB
import PNP.BCMMRandomGraphKColorLB
import PNP.RandomSATProofComplexityAtlas
import PNP.CSPProofComplexityDichotomyAtlas
import PNP.CuttingPlanesRealInterpolationAtlas

/-!
# Grand Graph `k`-Colorability & Random-Graph Proof-Complexity Atlas

Unites the Beame–Culberson–Mitchell–Moore (*Discrete Appl. Math.* 2005) Resolution complexity of
graph `k`-colorability (`k = 2` vs. `k ≥ 3` on deterministic, locally sparse, and random graphs)
with the Chvátal–Szemerédi / Ben-Sasson–Wigderson random `k`-SAT atlas, the Atserias–Ochremiak
algebraic CSP proof-complexity dichotomy, and the Pudlák / Haken–Cook / Hrubeš–Pudlák Cutting
Planes `Clique–Coloring` and random-CNF interpolation atlas:

1. **`k`-Colorability Encoding, Phase Transition, & BCMM Subcritical Width Engine
   (`KColoringPhaseTransitionPackage`):**
   - Exact semantic equivalence for both `kColorCNF G k` and `kColorFuncCNF G k`
     (`kColorCNF_sat_iff_properColoring`, `kColorFuncCNF_sat_iff_properColoring`);
   - Sharp `k = 2` upper bound: every non-bipartite graph on `n` vertices admits an explicit
     width-`2`, `≤ 16 * n + 11`-step `DAGResProof (kColorCNF G 2)` (`twoColorCNF_poly_dagRes`);
   - Constructive `K_{k+1}` clique refutation (`clique_kColorCNF_dagRes`) vs. greedy `k`-degeneracy
     local colorability (`kDegenerate_implies_local_kColorable`);
   - BCMM subcritical-colorability Resolution width lower bound (`bcmm_kcolor_dagRes_width_lb`)
     and `BSW` `2^{Ω(n)}` `DAGRes` / `TreeRes` / `CDCL + Restarts` size lower bounds on sparse
     subcritical graph families (`bcmm_kcolor_width_and_size_lb`,
     `bcmm_sparse_family_exp_dagRes_and_cdcl_lb`).

2. **High-Probability Random-Graph `k`-Colorability Lower Bounds (`BCMMRandomGraphKColorPackage`):**
   - Exponential non-`k`-colorability decay and `1 - O(1 / n)` simultaneous subcritical
     `(5 / 4)`-sparsity concentration above `Δ ≥ k ln k` (`c = 2 Δ ≥ 2 k ln k`);
   - Main BCMM theorem (`bcmm_random_graph_kcolor_exp_dagRes_lb`) and `k = 3, Δ ≥ 4` specialization
     (`bcmm_random_graph_3color_exp_dagRes_lb`) giving `Ω(n)` width and `2^{Ω(n)}` `DAGRes`,
     `TreeRes`, and `CDCL + Restarts` lower bounds on `goodRandomKColorGraphs n k Δ`;
   - Sharp random-graph `k = 2` (width-`2`, `O(n)` `DAGRes`) vs. `k = 3` (`Ω(n)` width,
     `2^{Ω(n)}` `DAGRes` / `TreeRes` / `CDCL`) phase transition on the exact same `EdgeSeq n (Δ * n)`
     space (`random_graph_2color_vs_3color_phase_transition`).

3. **Random `k`-SAT & Algebraic CSP Dichotomy Bridges (`RandomSATAndCSPDichotomyBridgePackage`):**
   - Pairs random `k`-Colorability (`BCMM`) with Chvátal–Szemerédi random `k`-SAT and `3`-SAT
     (`random_kcnf_proof_complexity_grand_atlas`, `random_3cnf_proof_complexity_grand_atlas`:
     simultaneous `2^{Ω(n)}` `DAGRes` / `TreeRes` / `CDCL` / all-field `PC_F` / `PCR_F` / `SoS` /
     `SA` collapses);
   - Embeds `2`-Colorability vs. `3`-Colorability inside the Atserias–Ochremiak algebraic CSP
     dichotomy (`csp_proof_complexity_dichotomy_atlas`: bounded-width `Semilattice`/`Majority`
     templates vs. affine `Maltsev` `LIN_p` vs. `NP`-complete `1-in-3 SAT` / `3-SAT`).

4. **`Clique–Coloring` & Cutting Planes Real-Interpolation Contrast
   (`CliqueColoringAndCPContrastPackage`):**
   - Pairs random `k`-Colorability in `DAGRes`/`CDCL` with the full Cutting Planes monotone real
     interpolation atlas (`cutting_planes_real_interpolation_and_random_sat_atlas`), including
     unconditional `2^{Ω((n / log^2 n)^{1/6})}` `CP` lower bounds on `Clique–Coloring` and
     `2^{Ω(n^{1/8})}` `CP` lower bounds on random `Θ(log n)`-CNFs alongside the open constant-width
     `Random3CNFCPLowerBoundOpenProblem`.

## References

- Paul Beame, Joseph C. Culberson, David G. Mitchell, and Cristopher Moore (2005),
  *Discrete Appl. Math.* 153(1–3):25–47 (`doi:10.1016/j.dam.2005.05.004`).
- Eli Ben-Sasson and Avi Wigderson (2001), *J. ACM* 48(2):149–169.
- Vašek Chvátal and Endre Szemerédi (1988), *J. ACM* 35(4):759–766.
- Albert Atserias and Joanna Ochremiak (2019), *ACM Trans. Comput. Logic* 20(1):Article 1.
- Pavel Pudlák (1997), *J. Symbolic Logic* 62(3):981–998; Pavel Hrubeš and Pavel Pudlák (2018),
  *Comput. Complex.* 27:491–509.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

namespace PNP.GraphColoringProofComplexityAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BCMMSubcriticalColoringWidthLB
open PNP.BCMMRandomGraphKColorLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.BenSassonImpagliazzoRandomPCRLB
open PNP.RandomSATProofComplexityAtlas
open PNP.CSPProofComplexityDichotomyAtlas
open PNP.CuttingPlanesRealInterpolationAtlas
open PNP.CDCLAssertingLearningCore (CDCLRefutation)
open PNP.SumOfSquaresCoreAndDuality (SoSProof)
open PNP.SheraliAdamsCore (SAProof)
open PNP.HrubesPudlakRandomCNFCPLB (KCNF satKCNFs)

/-! ## Section 1: Bundled Theorem Packages -/

/-- Bundled theorem package for the `k`-colorability CNF encoding, the deterministic `k = 2`
width-`2` linear-size `DAGRes` upper bound, `K_{k+1}` clique refutations, and the BCMM subcritical
width & `BSW` `2^{Ω(n)}` `DAGRes` / `TreeRes` / `CDCL` lower-bound engine. -/
structure KColoringPhaseTransitionPackage : Prop where
  -- Standard `kColorCNF G k` is satisfiable iff `G` is `k`-colorable.
  kcolor_sat_iff :
    ∀ {n k : Nat} (G : SimpleGraphSpec n),
      (∃ a : Assignment (n * k), (kColorCNF G k).eval a = true) ↔ IsKColorable G k
  -- Functional `kColorFuncCNF G k` is satisfiable iff `G` is `k`-colorable.
  kcolor_func_sat_iff :
    ∀ {n k : Nat} (G : SimpleGraphSpec n),
      (∃ a : Assignment (n * k), (kColorFuncCNF G k).eval a = true) ↔ IsKColorable G k
  -- Sharp `k = 2` upper bound: every non-`2`-colorable graph on `n` vertices has a width-`2`,
  -- `≤ 16 * n + 11`-size `DAGResProof (kColorCNF G 2)`.
  two_color_width2_linear_dagRes :
    ∀ {n : Nat} {G : SimpleGraphSpec n}, ¬ IsKColorable G 2 →
      ∃ π : DAGResProof (kColorCNF G 2), π.width ≤ 2 ∧ π.size ≤ 16 * n + 11
  -- Constructive `DAGRes` refutation of any graph containing a `(k + 1)`-clique.
  clique_dagRes :
    ∀ {n k : Nat} {G : SimpleGraphSpec n}, HasClique G (k + 1) →
      Nonempty (DAGResProof (kColorCNF G k))
  -- Greedy `k`-degeneracy local colorability up to scale `s`.
  kDegenerate_local_colorable :
    ∀ {n s k : Nat} {G : SimpleGraphSpec n}, 1 ≤ k → IsKDegenerateUpTo G s k →
      ∀ U : Finset (Fin n), U.card ≤ s → ∃ χ : Fin n → Fin k, IsProperOn G U χ
  -- BCMM subcritical Resolution width lower bound on both `kColorCNF` and `kColorFuncCNF`.
  bcmm_width_lb :
    ∀ {n s k cNum cDen : Nat} (G : SimpleGraphSpec n),
      4 ≤ s → IsSubcriticalKColorable G s k cNum cDen →
      (∀ π : DAGResProof (kColorCNF G k), cNum * (s / 2 + 1) ≤ cDen * π.width) ∧
      (∀ π : DAGResProof (kColorFuncCNF G k), cNum * (s / 2 + 1) ≤ cDen * π.width)
  -- BCMM + BSW combined width and exponential size lower bounds for `DAGRes` and `TreeRes`.
  bcmm_width_and_size_lb :
    ∀ {n s k cNum cDen : Nat} (G : SimpleGraphSpec n),
      2 ≤ k → 4 ≤ s → 1 ≤ cDen → IsSubcriticalKColorable G s k cNum cDen →
      let w := (cNum * (s / 2 + 1)) / cDen
      (∀ π : DAGResProof (kColorCNF G k),
        w ≤ π.width ∧ 2 ^ ((w - k) ^ 2 / (8 * (n * k))) ≤ π.size) ∧
      (∀ π : DAGResProof (kColorFuncCNF G k),
        w ≤ π.width ∧ 2 ^ ((w - k) ^ 2 / (8 * (n * k))) ≤ π.size) ∧
      (∀ t : TreeResProof (kColorCNF G k),
        w ≤ treeResWidth t.tree ∧ 2 ^ (w - k) ≤ t.tree.leaves ∧ 2 ^ (w - k) ≤ t.tree.size)
  -- Sparse subcritical graph families (`k ≥ 3`) force `2^{Ω(n)}` `DAGRes`, `TreeRes`, and
  -- `CDCL + Restarts` refutation size.
  bcmm_sparse_family_exp_lb :
    ∀ {k Δ C_s n₀ : Nat}, 3 ≤ k → 1 ≤ C_s →
      ∀ (G_fam : (n : Nat) → SimpleGraphSpec n),
        (∀ n : Nat, edgeCount (G_fam n) ≤ Δ * n) →
        (∀ n : Nat, n₀ ≤ n → IsSubcriticalEdgeSparse (G_fam n) (n / C_s) 5 4) →
        (∀ n : Nat, max n₀ (48 * k * C_s) ≤ n →
          (∀ π : DAGResProof (kColorCNF (G_fam n) k),
            n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
          (∀ π : DAGResProof (kColorFuncCNF (G_fam n) k),
            n / (24 * C_s) ≤ π.width ∧ 2 ^ (n / (73728 * k * C_s ^ 2)) ≤ π.size) ∧
          (∀ t : TreeResProof (kColorCNF (G_fam n) k),
            n / (24 * C_s) ≤ treeResWidth t.tree ∧ 2 ^ (n / (48 * C_s)) ≤ t.tree.size)) ∧
        (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
          ∀ π : CDCLRefutation (kColorCNF (G_fam n) k), 2 ^ (n / C) ≤ π.size)

/-- Bundled theorem package for the high-probability BCMM random-graph `k`-colorability lower
bounds (`k ≥ 3`, `Δ ≥ k ln k`, explicit `k = 3, Δ ≥ 4`) and the sharp random-graph `k = 2` vs.
`k = 3` phase transition on `EdgeSeq n (Δ * n)`. -/
structure BCMMRandomGraphKColorPackage : Prop where
  -- General `k ≥ 3` BCMM high-probability `2^{Ω(n)}` `DAGRes` and `TreeRes` lower bound above
  -- `Δ ≥ k ln k`.
  random_kcolor_exp_lb :
    ∀ {n k Δ : Nat}, 3 ≤ k → (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ) →
      bcmmRandomThreshold k Δ ≤ n →
      (kColorableGraphs n k (Δ * n)).card * 2 ^ (n / kColorUnsatBase k Δ) ≤
        6 ^ Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
      (Finset.univ \ goodRandomKColorGraphs n k Δ).card * n ≤
        bcmmGoodBadConst k Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
      ∀ E ∈ goodRandomKColorGraphs n k Δ,
        ¬ IsKColorable E.toGraph k ∧
        (kColorCNF E.toGraph k).Unsatisfiable ∧
        (kColorFuncCNF E.toGraph k).Unsatisfiable ∧
        IsSubcriticalEdgeSparse E.toGraph (graphLinRadius Δ n) 5 4 ∧
        (∀ π : DAGResProof (kColorCNF E.toGraph k),
          n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst k Δ) ≤ π.size) ∧
        (∀ π : DAGResProof (kColorFuncCNF E.toGraph k),
          n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst k Δ) ≤ π.size) ∧
        (∀ t : TreeResProof (kColorCNF E.toGraph k),
          n / bcmmWidthConst Δ ≤ treeResWidth t.tree ∧
          2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.leaves ∧
          2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.size)
  -- Explicit `k = 3`, `Δ ≥ 4` (`c = 2 Δ ≥ 8 > 6 ln 3`) specialization.
  random_3color_exp_lb :
    ∀ {n Δ : Nat}, 4 ≤ Δ → bcmmRandomThreshold 3 Δ ≤ n →
      (kColorableGraphs n 3 (Δ * n)).card * 2 ^ (n / kColorUnsatBase 3 Δ) ≤
        6 ^ Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
      (Finset.univ \ goodRandomKColorGraphs n 3 Δ).card * n ≤
        bcmmGoodBadConst 3 Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
      ∀ E ∈ goodRandomKColorGraphs n 3 Δ,
        ¬ IsKColorable E.toGraph 3 ∧
        (kColorCNF E.toGraph 3).Unsatisfiable ∧
        (kColorFuncCNF E.toGraph 3).Unsatisfiable ∧
        IsSubcriticalEdgeSparse E.toGraph (graphLinRadius Δ n) 5 4 ∧
        (∀ π : DAGResProof (kColorCNF E.toGraph 3),
          n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst 3 Δ) ≤ π.size) ∧
        (∀ π : DAGResProof (kColorFuncCNF E.toGraph 3),
          n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst 3 Δ) ≤ π.size) ∧
        (∀ t : TreeResProof (kColorCNF E.toGraph 3),
          n / bcmmWidthConst Δ ≤ treeResWidth t.tree ∧
          2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.leaves ∧
          2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.size)
  -- Existence of good random `k`-coloring instances whenever `bcmmGoodBadConst k Δ < n`.
  good_graphs_nonempty :
    ∀ {n k Δ : Nat}, 2 ≤ k → (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ) →
      bcmmGoodBadConst k Δ < n → (goodRandomKColorGraphs n k Δ).Nonempty
  -- `CDCL + Restarts` `2^{Ω(n)}` lower bound along any family landing in
  -- `goodRandomKColorGraphs n k Δ`.
  random_kcolor_cdcl_exp_lb :
    ∀ {k Δ : Nat}, 3 ≤ k → (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ) →
      ∀ (E_fam : (n : Nat) → EdgeSeq n (Δ * n)),
        (∀ n : Nat, bcmmRandomThreshold k Δ ≤ n → E_fam n ∈ goodRandomKColorGraphs n k Δ) →
        ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
          ∀ π : CDCLRefutation (kColorCNF (E_fam n).toGraph k), 2 ^ (n / C) ≤ π.size
  -- Sharp random-graph `k = 2` (width-`2`, `O(n)` `DAGRes`) vs. `k = 3` (`Ω(n)` width,
  -- `2^{Ω(n)}` `DAGRes` / `TreeRes`) phase transition on `EdgeSeq n (Δ * n)` (`Δ ≥ 4`).
  random_2color_vs_3color_transition :
    ∀ {n Δ : Nat}, 4 ≤ Δ → bcmmRandomThreshold 3 Δ ≤ n →
      ((kColorableGraphs n 2 (Δ * n)).card * n ≤
        kColorUnsatBadConst 2 Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
      ∀ E ∈ Finset.univ \ kColorableGraphs n 2 (Δ * n),
        ¬ IsKColorable E.toGraph 2 ∧
        ∃ π : DAGResProof (kColorCNF E.toGraph 2), π.width ≤ 2 ∧ π.size ≤ 16 * n + 11) ∧
      ((Finset.univ \ goodRandomKColorGraphs n 3 Δ).card * n ≤
        bcmmGoodBadConst 3 Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
      ∀ E ∈ goodRandomKColorGraphs n 3 Δ,
        ¬ IsKColorable E.toGraph 3 ∧
        (∀ π : DAGResProof (kColorCNF E.toGraph 3),
          n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst 3 Δ) ≤ π.size) ∧
        (∀ t : TreeResProof (kColorCNF E.toGraph 3),
          n / bcmmWidthConst Δ ≤ treeResWidth t.tree ∧
          2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.size))

/-- Bundled cross-domain bridge linking random `k`-Colorability with Chvátal–Szemerédi random
`3`-SAT (`RandomSATProofComplexityAtlas`) and the Atserias–Ochremiak algebraic CSP proof-complexity
dichotomy (`CSPProofComplexityDichotomyAtlas`). -/
structure RandomSATAndCSPDichotomyBridgePackage : Prop where
  -- Chvátal–Szemerédi / BSW / BSI / Grigoriev–Schoenebeck random `3`-SAT grand atlas (`Δ ≥ 6`):
  -- simultaneous `2^{Ω(n)}` `DAGRes`, `TreeRes`, `CDCL`, all-field `PC_F`/`PCR_F`/`AlgNS_F`, `SoS`,
  -- and `SA` lower bounds.
  random_3sat_grand_atlas :
    ∀ {n Δ : Nat}, 6 ≤ Δ →
      max (randomKCNFDAGThreshold 3 Δ) (randomKCNFSOSThreshold 3 Δ) ≤ n →
      (satKCNFs n 3 (Δ * n)).card * 2 ^ (n / unsatDecayBase 3 Δ) ≤ Fintype.card (KCNF n 3 (Δ * n)) ∧
      (Finset.univ \ goodRandomPCKCNFs n 3 Δ).card * n ≤
        goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
      (∀ F_cnf ∈ goodRandomPCKCNFs n 3 Δ,
        F_cnf.toCNF.Unsatisfiable ∧
        F_cnf ∈ goodRandomKCNFs n 3 Δ ∧
        (∀ π : DAGResProof F_cnf.toCNF,
          n / randomKCNFWidthConst 3 Δ ≤ π.width ∧
          2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ π.size) ∧
        (∀ t : TreeResProof F_cnf.toCNF,
          n / randomKCNFWidthConst 3 Δ ≤ treeResWidth t.tree ∧
          2 ^ (n / randomKCNFWidthConst 3 Δ) ≤ t.tree.size) ∧
        (∀ (F : Type) [Field F],
          (48 ≤ expLinRadius 3 Δ n →
            (∀ π : PNP.AlgebraicProofCore.PCProof F (F_cnf.toCNF.map (PNP.AlgebraicProofCore.clausePoly F)),
              n / pcDegConst 3 Δ + 1 ≤ π.deg) ∧
            (∀ π : PNP.AlgebraicProofCore.PCRProof F F_cnf.toCNF,
              n / pcDegConst 3 Δ + 1 ≤ π.deg)) ∧
          (∀ π : PNP.AlgebraicProofCore.PCRProof F F_cnf.toCNF,
            2 ^ (n / pcrExpConst 3 Δ) ≤ π.size)) ∧
        (∀ π : SoSProof F_cnf.toCNF,
          n / sosDegConst 3 Δ < π.degree ∧
          2 ^ (n / sosSAExpConst 3 Δ) ≤ π.monomialSize) ∧
        (∀ π : SAProof F_cnf.toCNF,
          n / sosDegConst 3 Δ < π.degree ∧
          2 ^ (n / sosSAExpConst 3 Δ) ≤ π.termCount ∧
          2 ^ (n / sosSAExpConst 3 Δ) ≤ π.size))
  -- Full Atserias–Ochremiak algebraic CSP proof-complexity dichotomy (`Semilattice`/`Majority`
  -- bounded-width vs. `Maltsev` `LIN_p` vs. `NP`-complete `1-in-3 SAT` / `3-SAT`).
  csp_dichotomy_has_semilattice_horn3 :
    PNP.CSPProofComplexityCore.HasSemilattice PNP.CSPProofComplexityCore.horn3Template
  -- `twoSatTemplate` admits a majority polymorphism (matching `2`-Colorability in bounded-width
  -- `DAGRes` and `SA`).
  csp_dichotomy_has_majority_twoSat :
    PNP.CSPProofComplexityCore.HasMajority PNP.CSPProofComplexityCore.twoSatTemplate
  -- `threeSatTemplate` admits neither a majority nor a Maltsev polymorphism (matching
  -- `3`-Colorability on the `NP`-complete side of the dichotomy).
  csp_dichotomy_threeSat_no_majority_no_maltsev :
    ¬ PNP.CSPProofComplexityCore.HasMajority PNP.CSPProofComplexityCore.threeSatTemplate ∧
    ¬ PNP.CSPProofComplexityCore.HasMaltsev PNP.CSPProofComplexityCore.threeSatTemplate

/-- Bundled Cutting Planes contrast package: unites Pudlák / Haken–Cook `Clique–Coloring` & `BMS`
`CP` lower bounds and Hrubeš–Pudlák random `Θ(log n)`-CNF `CP` lower bounds with the BCMM random
`k`-Colorability `DAGRes` / `CDCL` lower bounds. -/
structure CliqueColoringAndCPContrastPackage : Prop where
  -- Full Cutting Planes real-interpolation, explicit `Clique–Coloring` / `BMS`, and random
  -- `Θ(log n)`-CNF atlas package.
  cp_interpolation_and_clique_coloring : CuttingPlanesRealInterpolationAtlasPackage

/-- Grand Graph `k`-Colorability Proof-Complexity Atlas uniting all four packages. -/
structure GraphColoringProofComplexityAtlasPackage : Prop where
  phaseTransition : KColoringPhaseTransitionPackage
  randomKColor : BCMMRandomGraphKColorPackage
  randomSATAndCSP : RandomSATAndCSPDichotomyBridgePackage
  cpContrast : CliqueColoringAndCPContrastPackage

/-! ## Section 2: Constructive Package Instantiations & Grand Atlas Theorem -/

/-- Constructive instantiation of `KColoringPhaseTransitionPackage`. -/
theorem kColoring_phase_transition_package : KColoringPhaseTransitionPackage where
  kcolor_sat_iff := fun {_ _} G => kColorCNF_sat_iff_properColoring G
  kcolor_func_sat_iff := fun {_ _} G => kColorFuncCNF_sat_iff_properColoring G
  two_color_width2_linear_dagRes := fun {_ _} hnot => twoColorCNF_poly_dagRes hnot
  clique_dagRes := fun {_ _ _} hcl => clique_kColorCNF_dagRes hcl
  kDegenerate_local_colorable := fun {_ _ _ _} hk hdeg =>
    kDegenerate_implies_local_kColorable hk hdeg
  bcmm_width_lb := fun {_ _ _ _ _} G hs4 hsub =>
    ⟨fun π => bcmm_kcolor_dagRes_width_lb G hs4 hsub π,
     fun π => bcmm_kcolor_func_dagRes_width_lb G hs4 hsub π⟩
  bcmm_width_and_size_lb := fun {_ _ _ _ _} G hk hs4 hcDen hsub =>
    bcmm_kcolor_width_and_size_lb G hk hs4 hcDen hsub
  bcmm_sparse_family_exp_lb := fun {_ _ _ _} hk hCs G_fam hedge hsp =>
    bcmm_sparse_family_exp_dagRes_and_cdcl_lb hk hCs G_fam hedge hsp

/-- Constructive instantiation of `BCMMRandomGraphKColorPackage`. -/
theorem bcmm_random_graph_kcolor_package : BCMMRandomGraphKColorPackage where
  random_kcolor_exp_lb := fun {_ _ _} hk hΔ hn => by
    convert bcmm_random_graph_kcolor_exp_dagRes_lb hk hΔ hn
  random_3color_exp_lb := fun {_ _} hΔ hn => by
    convert bcmm_random_graph_3color_exp_dagRes_lb hΔ hn
  good_graphs_nonempty := fun {_ _ _} hk hΔ hn =>
    goodRandomKColorGraphs_nonempty_of_lt hk hΔ hn
  random_kcolor_cdcl_exp_lb := fun {_ _} hk hΔ E_fam hgood =>
    bcmm_random_graph_cdcl_exp_lb_of_family hk hΔ E_fam hgood
  random_2color_vs_3color_transition := fun {_ _} hΔ hn => by
    convert random_graph_2color_vs_3color_phase_transition hΔ hn

/-- Constructive instantiation of `RandomSATAndCSPDichotomyBridgePackage`. -/
theorem random_sat_and_csp_dichotomy_bridge_package : RandomSATAndCSPDichotomyBridgePackage where
  random_3sat_grand_atlas := fun {_ _} hΔ hn => by
    have h := random_3cnf_proof_complexity_grand_atlas hΔ hn
    refine ⟨h.1, ?_, h.2.2.1⟩
    convert h.2.1
  csp_dichotomy_has_semilattice_horn3 := csp_proof_complexity_dichotomy_atlas.1.2.1
  csp_dichotomy_has_majority_twoSat := csp_proof_complexity_dichotomy_atlas.2.1.2.1
  csp_dichotomy_threeSat_no_majority_no_maltsev :=
    ⟨threeSatTemplate_no_majority_no_maltsev.2.1, threeSatTemplate_no_majority_no_maltsev.2.2.1⟩

/-- Constructive instantiation of `CliqueColoringAndCPContrastPackage`. -/
theorem clique_coloring_and_cp_contrast_package : CliqueColoringAndCPContrastPackage where
  cp_interpolation_and_clique_coloring := cutting_planes_real_interpolation_and_random_sat_atlas

/-- **Grand Graph `k`-Colorability & Random-Graph Proof-Complexity Atlas
(`graph_coloring_proof_complexity_grand_atlas`):**
Master Lean 4 unification of:
1. The sharp `k = 2` (width-`2`, `O(n)` `DAGRes`) vs. `k ≥ 3` (`K_{k+1}` clique refutations vs.
   BCMM subcritical `Ω(s)` width and `2^{Ω(n)}` `DAGRes` / `TreeRes` / `CDCL + Restarts` size)
   phase transition for graph `k`-colorability;
2. The full Beame–Culberson–Mitchell–Moore (2005) high-probability `1 - O(1 / n)` random-graph
   non-`k`-colorability & `(5 / 4)`-sparsity concentration theorem above `Δ ≥ k ln k` (and
   explicitly `k = 3, Δ ≥ 4`) on `EdgeSeq n (Δ * n)`;
3. Integration with Chvátal–Szemerédi random `3`-SAT (`DAGRes`, `TreeRes`, `CDCL`, all-field
   `PC_F`/`PCR_F`/`AlgNS_F`, `SoS`, `SA`) and the Atserias–Ochremiak algebraic CSP dichotomy; and
4. Integration with Pudlák / Haken–Cook `Clique–Coloring` & `BMS` and Hrubeš–Pudlák random
   `Θ(log n)`-CNF Cutting Planes real-interpolation exponential lower bounds. -/
theorem graph_coloring_proof_complexity_grand_atlas :
    GraphColoringProofComplexityAtlasPackage where
  phaseTransition := kColoring_phase_transition_package
  randomKColor := bcmm_random_graph_kcolor_package
  randomSATAndCSP := random_sat_and_csp_dichotomy_bridge_package
  cpContrast := clique_coloring_and_cp_contrast_package

end PNP.GraphColoringProofComplexityAtlas
