/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.BISIndependentSetWidthAndSizeLB
import PNP.BISRandomGraphIndSetConcentration
import PNP.GraphColoringProofComplexityAtlas
import PNP.RandomSATDensityPhaseAtlas
import PNP.ParameterizedProofComplexityAtlas

/-!
# Grand Graph Independent-Set & Vertex-Cover Proof-Complexity Atlas

Unifies the Beame–Impagliazzo–Sabharwal (*CCC 2001* / *Computational Complexity* 16(3):245–297,
2007) Resolution and `CDCL + Restarts` proof-complexity theory for independent sets and vertex
covers in sparse and random graphs with the Beame–Culberson–Mitchell–Moore random `k`-colorability
atlas, the Chvátal–Szemerédi / Ben-Sasson–Wigderson / Beame–Karp–Pitassi–Saks random `k`-SAT
density phase-diagram atlas, and the Dantchev–Martin–Szeider / Beyersdorff–Galesi–Lauria
parameterized proof-complexity atlas:

1. **Canonical Encodings, Complement Duality, & Upper Bounds (`IndSetEncodingAndUpperBoundsPackage`):**
   - Choice-free semantic equivalences for `indSetCNF G k`, `indSetFuncCNF G k`,
     `vertexCoverDualCNF G (n - k)`, and the explicit `y_v`-variable encoding `vertexCoverCNF G s`,
     together with exact Gallai complement duality `indNumber G + vertexCoverNumber G = n`;
   - General `O(n ^ k)` / width-`(n + k)` `DAGRes` upper bound (`indSetCNF_general_dagRes_ub`)
     whenever `α(G) < k`, and polynomial `O(2 ^ (k - 1) · k · n ^ 2)` (`≤ 36 * n ^ 2 + 8 * n + 9`
     for `k = 3`) `DAGRes` collapse on `(k - 1)`-clique-cover graphs
     (`cliqueCover_indSetCNF_dagRes_ub`, `cliqueUnionGraph_3_indSetCNF_poly_dagRes`).

2. **Deterministic BIS Sparse-Graph Resolution & `CDCL` Lower-Bound Engine
   (`BISSparseGraphLowerBoundsPackage`):**
   - BIS bounded-neighborhood sparsity `IsBISSparseGraph G r a b`, bounded-degree embedding
     (`hasMaxDeg_implies_bisSparse`), and deterministic greedy independent sets in `≥ n / 2`
     subsets (`exists_indSet_in_large_subset_of_sparse`);
   - Unconditional Pascal's-triangle Prover–Delayer `Nat.choose (m + (k - 1)) (k - 1)`,
     `((n / 2) / (k - 1) + 1) ^ (k - 1)`, and `2 ^ (k - 1)` lower bounds for `TreeRes` and `DPLL`
     (`bis_indSet_treeRes_choose_lb`, `bis_indSet_treeRes_and_dpll_lb`);
   - Unconditional `2 ^ (n / (134217728 * Δ ^ 2))` `DAGRes`/`TreeRes` lower bounds on `indSetCNF`,
     `indSetFuncCNF`, and `vertexCoverDualCNF` (`bis_indSet_dagRes_exp_lb`),
     `2 ^ (n / (268435456 * Δ ^ 2))` directly on `vertexCoverCNF` (`bis_vertexCover_dagRes_exp_lb`),
     and `2 ^ Ω(n)` `CDCL + Restarts` lower bounds on sparse families
     (`bis_sparse_family_exp_dagRes_and_cdcl_lb`).

3. **High-Probability Random-Graph Concentration & Structural Contrasts
   (`BISRandomGraphConcentrationPackage`):**
   - Exact finite uniform `EdgeSeq n (Δ * n)` concentration: first-moment `α(G) < k` above
     `(4 * n * Real.log (3 * Δ)) / Δ + 1` with `≥ 1 - 2 ^ (- k)` probability
     (`random_graph_alpha_upper_bound`) and simultaneous `IsBISSparseGraph` concentration with
     `≥ 1 - 2 ^ (- (n / 4))` probability (`random_graph_bis_sparse_concentration`);
   - Main BIS (2007) random-graph `2 ^ Ω(n)` `DAGRes`, `TreeRes`, and `CDCL + Restarts` lower bounds
     on both `indSetCNF` and `vertexCoverCNF` (`bis_random_graph_indSet_res_exp_lb`,
     `bis_random_graph_vertexCover_res_exp_lb`, `bis_random_graph_concrete_k_exp_lb`,
     `bis_random_graph_cdcl_exp_lb_of_family`);
   - Direct structural contrast (`bis_random_vs_cliqueCover_and_turan_contrast`) separating random
     sparse graphs (`2 ^ Ω(n)` `DAGRes`/`CDCL`) from clique-cover graphs (`O(n ^ 2)` `DAGRes`) and
     Turán `k`-clique (`n ^ Ω(k)` `TreeRes` vs. `FPTDAGRes`).

4. **Cross-Domain Random-Graph, Random-SAT, & Parameterized Proof-Complexity Bridges
   (`CrossDomainRandomAndParamAtlasPackage`):**
   - Unites BIS random independent set with BCMM random `k`-colorability
     (`PNP.GraphColoringProofComplexityAtlas`), BKPS/CS/BSW random `k`-SAT across all four density
     regimes (`PNP.RandomSATDensityPhaseAtlas`), and DMS/BGL parameterized proof complexity
     (`PNP.ParameterizedProofComplexityAtlas`).

## References

- Paul Beame, Russell Impagliazzo, and Ashish Sabharwal (2007), *Computational Complexity*
  16(3):245–297 (`doi:10.1007/s00037-007-0230-0`; conf. *CCC 2001*).
- Paul Beame, Joseph C. Culberson, David G. Mitchell, and Cristopher Moore (2005), *Discrete Appl.
  Math.* 153(1–3):25–47 (`doi:10.1016/j.dam.2005.05.004`).
- Eli Ben-Sasson and Avi Wigderson (2001), *J. ACM* 48(2):149–169.
- Paul Beame, Richard Karp, Toniann Pitassi, and Michael Saks (2002), *SIAM J. Comput.*
  31(4):1048–1075.
- Stefan Dantchev, Barnaby Martin, and Stefan Szeider (2011), *Comput. Complex.* 20(1):51–85;
  Olaf Beyersdorff, Nicola Galesi, and Massimo Lauria (2013), *ACM Trans. Comput. Logic* 14(3):20.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

namespace PNP.GraphIndependentSetProofComplexityAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BCMMSubcriticalColoringWidthLB
open PNP.BCMMRandomGraphKColorLB
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.BISIndependentSetWidthAndSizeLB
open PNP.BISRandomGraphIndSetConcentration
open PNP.GraphColoringProofComplexityAtlas
open PNP.RandomSATDensityPhaseAtlas
open PNP.ParameterizedProofSystemsCore
open PNP.BeyersdorffGalesiLauriaCliqueDPLLLB
open PNP.ParameterizedProofComplexityAtlas
open PNP.CDCLAssertingLearningCore (CDCLRefutation)

/-! ## Section 1: Bundled Theorem Packages -/

/-- Bundled theorem package for the canonical propositional independent-set and vertex-cover CNF
encodings, choice-free semantic equivalence, complement duality, and general vs. clique-cover
`DAGRes` upper bounds. -/
structure IndSetEncodingAndUpperBoundsPackage : Prop where
  -- Choice-free semantic equivalence for `indSetCNF G k`.
  indSet_sat_iff :
    ∀ {n k : Nat} (G : SimpleGraphSpec n),
      (∃ a : Assignment (k * n), (indSetCNF G k).eval a = true) ↔ HasIndSet G k
  -- Choice-free semantic equivalence for `indSetFuncCNF G k`.
  indSetFunc_sat_iff :
    ∀ {n k : Nat} (G : SimpleGraphSpec n),
      (∃ a : Assignment (k * n), (indSetFuncCNF G k).eval a = true) ↔ HasIndSet G k
  -- Exact unsatisfiability criterion `α(G) < k`.
  indSet_unsat_iff :
    ∀ {n k : Nat} (G : SimpleGraphSpec n),
      (indSetCNF G k).Unsatisfiable ↔ indNumber G < k
  -- Exact complement duality `α(G) + τ(G) = n` and `HasVertexCover G s ↔ HasIndSet G (n - s)`.
  complement_duality :
    (∀ {n : Nat} (G : SimpleGraphSpec n), indNumber G + vertexCoverNumber G = n) ∧
    (∀ {n s : Nat} (G : SimpleGraphSpec n), HasVertexCover G s ↔ HasIndSet G (n - s))
  -- Choice-free semantic equivalence for both `vertexCoverDualCNF G s` and `vertexCoverCNF G s`.
  vertexCover_sat_iff :
    (∀ {n s : Nat} (G : SimpleGraphSpec n),
      (∃ a : Assignment ((n - s) * n), (vertexCoverDualCNF G s).eval a = true) ↔
        HasVertexCover G s) ∧
    (∀ {n s : Nat} (G : SimpleGraphSpec n),
      (∃ a : Assignment (n + (n - s) * n), (vertexCoverCNF G s).eval a = true) ↔
        HasVertexCover G s)
  -- General `O(n ^ k)` / width-`(n + k)` `DAGRes` refutation whenever `α(G) < k`.
  general_dagRes_ub :
    ∀ {n k : Nat} (G : SimpleGraphSpec n), indNumber G < k →
      ∃ π : DAGResProof (indSetCNF G k),
        π.width ≤ n + k ∧ π.size ≤ (n + 2) * (k + 1) * (n + 1) ^ k + 1
  -- Polynomial-in-`n` `O(2 ^ (k - 1) · k · n ^ 2)` `DAGRes` collapse on `(k - 1)`-clique covers.
  cliqueCover_dagRes_ub :
    ∀ {n k : Nat} (G : SimpleGraphSpec n), 2 ≤ k → HasCliqueCover G (k - 1) →
      ∃ π : DAGResProof (indSetCNF G k),
        π.size ≤ 2 ^ (k - 1) * (3 * k * n ^ 2 + 2 * n + 2) + 1
  -- Explicit `O(n ^ 2)` `DAGRes` collapse for `k = 3` on `cliqueUnionGraph n 2`.
  cliqueUnion3_poly_dagRes :
    ∀ n : Nat,
      ¬ HasIndSet (cliqueUnionGraph n 2) 3 ∧
      ∃ π : DAGResProof (indSetCNF (cliqueUnionGraph n 2) 3), π.size ≤ 36 * n ^ 2 + 8 * n + 9

/-- Bundled theorem package for the deterministic BIS sparse-graph Resolution and `CDCL + Restarts`
lower-bound engine (`TreeRes`, `DPLL`, `DAGRes`, and `CDCL` on `indSetCNF`, `indSetFuncCNF`,
`vertexCoverDualCNF`, and `vertexCoverCNF`). -/
structure BISSparseGraphLowerBoundsPackage : Prop where
  -- Bounded-degree graphs satisfy `IsBISSparseGraph`.
  maxDeg_implies_bisSparse :
    ∀ {n r D a b : Nat} {G : SimpleGraphSpec n},
      HasMaxDeg G D → b * (D + 1) * r ≤ a * n → IsBISSparseGraph G r a b
  -- Deterministic greedy independent set of size `≥ n / (36 * Δ)` in every `|W| ≥ n / 2` subset.
  sparse_subset_indSet :
    ∀ {n Δ : Nat} (G : SimpleGraphSpec n), 1 ≤ Δ → 1 ≤ n → edgeCount G ≤ Δ * n →
      ∀ W : Finset (Fin n), n ≤ 2 * W.card →
        ∃ I : Finset (Fin n), I ⊆ W ∧ IsIndSet G I ∧ n / (36 * Δ) ≤ I.card
  -- Unconditional Pascal's-triangle Prover–Delayer `TreeRes` lower bound.
  treeRes_choose_lb :
    ∀ {n k m : Nat} (G : SimpleGraphSpec n), 1 ≤ k →
      (∀ I : Finset (Fin n), I.card < k → (closedNbrs G I).card + m ≤ n) →
      (∀ t : TreeResProof (indSetFuncCNF G k),
        Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.leaves ∧
        Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.size) ∧
      (∀ t : TreeResProof (indSetCNF G k),
        Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.leaves ∧
        Nat.choose (m + (k - 1)) (k - 1) ≤ t.tree.size)
  -- `n ^ Ω(k)` and `2 ^ (k - 1)` `TreeRes` and `DPLL` lower bounds under `IsBISSparseGraph`.
  treeRes_and_dpll_lb :
    ∀ {n k : Nat} (G : SimpleGraphSpec n), 2 ≤ k → IsBISSparseGraph G k 1 2 →
      (∀ t : TreeResProof (indSetCNF G k),
        ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ t.tree.leaves ∧
        ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ t.tree.size) ∧
      (∀ d : DPLLRefutation (indSetCNF G k),
        ((n / 2) / (k - 1) + 1) ^ (k - 1) ≤ d.tree.leaves) ∧
      (2 * (k - 1) ≤ n →
        (∀ t : TreeResProof (indSetCNF G k), 2 ^ (k - 1) ≤ t.tree.leaves) ∧
        (∀ d : DPLLRefutation (indSetCNF G k), 2 ^ (k - 1) ≤ d.tree.leaves))
  -- Unconditional `2 ^ (n / (134217728 * Δ ^ 2))` `DAGRes` & `TreeRes` LB on `indSetCNF`.
  indSet_dagRes_exp_lb :
    ∀ {n k Δ : Nat} (G : SimpleGraphSpec n), 1 ≤ Δ → 8192 * Δ ≤ n → edgeCount G ≤ Δ * n →
      IsBISSparseGraph G (n / (512 * Δ)) 1 4 → n / (512 * Δ) ≤ k → k ≤ n →
      (∀ π : DAGResProof (indSetFuncCNF G k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (indSetCNF G k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (vertexCoverDualCNF G (n - k)), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (indSetCNF G k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size)
  -- Unconditional `2 ^ (n / (268435456 * Δ ^ 2))` `DAGRes` & `TreeRes` LB directly on `vertexCoverCNF`.
  vertexCover_dagRes_exp_lb :
    ∀ {n k Δ : Nat} (G : SimpleGraphSpec n), 1 ≤ Δ → 8192 * Δ ≤ n → edgeCount G ≤ Δ * n →
      IsBISSparseGraph G (n / (512 * Δ)) 1 4 → n / (512 * Δ) ≤ k → k ≤ n →
      (∀ π : DAGResProof (vertexCoverCNF G (n - k)), 2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (vertexCoverCNF G (n - k)), 2 ^ (n / (268435456 * Δ ^ 2)) ≤ t.tree.size)
  -- `2 ^ Ω(n)` `DAGRes`, `TreeRes`, and `CDCL + Restarts` LBs on sparse BIS graph families.
  sparse_family_exp_lb :
    ∀ {Δ n₀ : Nat}, 1 ≤ Δ →
      ∀ (G_fam : (n : Nat) → SimpleGraphSpec n) (k_fam : (n : Nat) → Nat),
        (∀ n : Nat, edgeCount (G_fam n) ≤ Δ * n) →
        (∀ n : Nat, n₀ ≤ n → IsBISSparseGraph (G_fam n) (n / (512 * Δ)) 1 4) →
        (∀ n : Nat, n₀ ≤ n → n / (512 * Δ) ≤ k_fam n) →
        (∀ n : Nat, k_fam n ≤ n) →
        (∀ n : Nat, max n₀ (8192 * Δ) ≤ n →
          (∀ π : DAGResProof (indSetCNF (G_fam n) (k_fam n)),
            2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
          (∀ π : DAGResProof (vertexCoverDualCNF (G_fam n) (n - k_fam n)),
            2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
          (∀ π : DAGResProof (vertexCoverCNF (G_fam n) (n - k_fam n)),
            2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
          (∀ t : TreeResProof (indSetCNF (G_fam n) (k_fam n)),
            2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size)) ∧
        (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
          ∀ π : CDCLRefutation (indSetCNF (G_fam n) (k_fam n)), 2 ^ (n / C) ≤ π.size) ∧
        (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
          ∀ π : CDCLRefutation (vertexCoverCNF (G_fam n) (n - k_fam n)), 2 ^ (n / C) ≤ π.size)

/-- Bundled theorem package for the finite uniform `EdgeSeq n (Δ * n)` concentration bounds,
main BIS (2007) random-graph independent-set & vertex-cover `2 ^ Ω(n)` Resolution / `CDCL` lower
bounds, and structural contrasts against clique-cover and Turán `k`-clique formulas. -/
structure BISRandomGraphConcentrationPackage : Prop where
  -- Exponential first-moment `α(G) < k` bound above `(4 * n * Real.log (3 * Δ)) / Δ + 1`.
  alpha_upper_bound :
    ∀ {n k Δ : Nat}, 2 ≤ Δ → 2 ≤ k → k ≤ n →
      (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ) →
      (hasIndSetGraphs n k (Δ * n)).card * 2 ^ k ≤ Fintype.card (EdgeSeq n (Δ * n))
  -- Exponential `1 - 2 ^ (- (n / 4))` BIS local neighborhood-sparsity concentration.
  bis_sparse_concentration :
    ∀ {n Δ : Nat}, 1 ≤ Δ → 8192 * Δ ≤ n →
      (badBISNbrGraphs n Δ).card * 2 ^ (n / 4) ≤ Fintype.card (EdgeSeq n (Δ * n))
  -- Main BIS (2007) random-graph independent-set `2 ^ Ω(n)` `DAGRes` & `TreeRes` lower bound.
  random_indSet_res_exp_lb :
    ∀ {n k Δ : Nat}, 2 ≤ Δ → 8192 * Δ ≤ n → 2 ≤ k → k ≤ n →
      (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ) →
      (hasIndSetGraphs n k (Δ * n)).card * 2 ^ k ≤ Fintype.card (EdgeSeq n (Δ * n)) ∧
      (badBISNbrGraphs n Δ).card * 2 ^ (n / 4) ≤ Fintype.card (EdgeSeq n (Δ * n)) ∧
      (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1) ≤
        Fintype.card (EdgeSeq n (Δ * n)) ∧
      (goodBISRandomGraphs n k Δ).Nonempty ∧
      ∀ E ∈ goodBISRandomGraphs n k Δ,
        ¬ HasIndSet E.toGraph k ∧
        indNumber E.toGraph < k ∧
        (indSetCNF E.toGraph k).Unsatisfiable ∧
        (indSetFuncCNF E.toGraph k).Unsatisfiable ∧
        (vertexCoverDualCNF E.toGraph (n - k)).Unsatisfiable ∧
        IsBISSparseGraph E.toGraph (n / (512 * Δ)) 1 4 ∧
        (∀ π : DAGResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ π : DAGResProof (indSetFuncCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ π : DAGResProof (vertexCoverDualCNF E.toGraph (n - k)),
          2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ t : TreeResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size)
  -- Main BIS (2007) random-graph `vertexCoverCNF` `2 ^ Ω(n)` `DAGRes` & `TreeRes` lower bound.
  random_vertexCover_res_exp_lb :
    ∀ {n k Δ : Nat}, 2 ≤ Δ → 8192 * Δ ≤ n → 2 ≤ k → k ≤ n →
      (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ) →
      (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1) ≤
        Fintype.card (EdgeSeq n (Δ * n)) ∧
      (goodBISRandomGraphs n k Δ).Nonempty ∧
      ∀ E ∈ goodBISRandomGraphs n k Δ,
        ¬ HasVertexCover E.toGraph (n - k) ∧
        (vertexCoverCNF E.toGraph (n - k)).Unsatisfiable ∧
        (∀ π : DAGResProof (vertexCoverCNF E.toGraph (n - k)),
          2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
        (∀ t : TreeResProof (vertexCoverCNF E.toGraph (n - k)),
          2 ^ (n / (268435456 * Δ ^ 2)) ≤ t.tree.size)
  -- `CDCL + Restarts` `2 ^ Ω(n)` lower bound along any family landing in `goodBISRandomGraphs`.
  random_cdcl_exp_lb :
    ∀ {Δ : Nat}, 2 ≤ Δ →
      ∀ (E_fam : (n : Nat) → EdgeSeq n (Δ * n)) (k_fam : (n : Nat) → Nat),
        (∀ n : Nat, 8192 * Δ ≤ n → n / (512 * Δ) ≤ k_fam n) →
        (∀ n : Nat, k_fam n ≤ n) →
        (∀ n : Nat, 8192 * Δ ≤ n → E_fam n ∈ goodBISRandomGraphs n (k_fam n) Δ) →
        (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
          ∀ π : CDCLRefutation (indSetCNF (E_fam n).toGraph (k_fam n)), 2 ^ (n / C) ≤ π.size) ∧
        (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
          ∀ π : CDCLRefutation (vertexCoverCNF (E_fam n).toGraph (n - k_fam n)),
            2 ^ (n / C) ≤ π.size)
  -- Direct structural contrast: random sparse graphs vs. clique-cover `O(n ^ 2)` `DAGRes` and
  -- Turán `k`-clique (`TreeRes` `n ^ Ω(k)` vs. `FPTDAGRes`).
  random_vs_cliqueCover_and_turan :
    (∀ n : Nat,
      (indSetCNF (cliqueUnionGraph n 2) 3).Unsatisfiable ∧
      ∃ π : DAGResProof (indSetCNF (cliqueUnionGraph n 2) 3), π.size ≤ 36 * n ^ 2 + 8 * n + 9) ∧
    (∀ n k : Nat, 2 ≤ k →
      (∀ t : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        (n / (k - 1)) ^ (k - 1) ≤ t.tree.size) ∧
      (∃ π : DAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3)) ∧
    (InFPTDAGRes turanCliqueFam ∧ ¬ InFPTTreeRes turanCliqueFam) ∧
    (∀ {n Δ : Nat}, 64 ≤ Δ → 8192 * Δ ≤ n →
      let k := bisAlphaK n Δ
      k ≤ n / 2 + 2 ∧
      (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1) ≤
        Fintype.card (EdgeSeq n (Δ * n)) ∧
      (goodBISRandomGraphs n k Δ).Nonempty ∧
      ∀ E ∈ goodBISRandomGraphs n k Δ,
        indNumber E.toGraph < k ∧
        (indSetCNF E.toGraph k).Unsatisfiable ∧
        (vertexCoverCNF E.toGraph (n - k)).Unsatisfiable ∧
        (∀ π : DAGResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ π : DAGResProof (vertexCoverCNF E.toGraph (n - k)),
          2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
        (∀ t : TreeResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size))

/-- Cross-domain bridge package uniting BIS random independent set with BCMM random
`k`-colorability, the full 4-regime random `k`-SAT density phase diagram, and the DMS/BGL
parameterized proof-complexity hierarchy. -/
structure CrossDomainRandomAndParamAtlasPackage : Prop where
  -- Complete BCMM random-graph `k`-colorability grand atlas.
  graphColoringAtlas : GraphColoringProofComplexityAtlasPackage
  -- Complete 4-regime random `k`-SAT density phase-diagram atlas.
  randomSATDensityAtlas : RandomSATDensityPhaseDiagramPackage
  -- Parameterized proof-system hierarchy (`FPTTreeRes ⊊_fpt FPTDAGRes ≤_fpt FPTCP`) & Turán `k`-clique.
  param_hierarchy_and_turan :
    StrictlyFPTDominates fptDAGResSystem fptTreeResSystem ∧
    StrictlyFPTDominates fptCPSystem fptTreeResSystem ∧
    (InFPTDAGRes turanCliqueFam ∧ ¬ InFPTTreeRes turanCliqueFam)

/-- **Grand Graph Independent-Set & Vertex-Cover Proof-Complexity Atlas Package
(`GraphIndependentSetProofComplexityAtlasPackage`):** unites all four packages into a single
kernel-checked structure. -/
structure GraphIndependentSetProofComplexityAtlasPackage : Prop where
  encodingAndUB : IndSetEncodingAndUpperBoundsPackage
  sparseLB : BISSparseGraphLowerBoundsPackage
  randomConcentration : BISRandomGraphConcentrationPackage
  crossDomain : CrossDomainRandomAndParamAtlasPackage

/-! ## Section 2: Constructive Package Instantiations & Grand Atlas Theorem -/

/-- Constructive instantiation of `IndSetEncodingAndUpperBoundsPackage`. -/
theorem indSet_encoding_and_upper_bounds_package : IndSetEncodingAndUpperBoundsPackage where
  indSet_sat_iff := fun {_ _} G => indSetCNF_sat_iff_exists_indSet G
  indSetFunc_sat_iff := fun {_ _} G => indSetFuncCNF_sat_iff_exists_indSet G
  indSet_unsat_iff := fun {_ _} G => indSetCNF_unsat_iff_alpha_lt_k G
  complement_duality :=
    ⟨fun {_} G => indNumber_add_vertexCoverNumber G,
     fun {_ _} G => hasVertexCover_iff_hasIndSet_sub G⟩
  vertexCover_sat_iff :=
    ⟨fun {_ _} G => vertexCoverDualCNF_sat_iff_hasVertexCover G,
     fun {_ _} G => vertexCoverCNF_sat_iff_hasVertexCover G⟩
  general_dagRes_ub := fun {_ _} G hα =>
    indSetCNF_general_dagRes_ub G ((indNumber_lt_iff_not_hasIndSet G).mp hα)
  cliqueCover_dagRes_ub := fun {_ _} G hk hcc => cliqueCover_indSetCNF_dagRes_ub G hk hcc
  cliqueUnion3_poly_dagRes := cliqueUnionGraph_3_indSetCNF_poly_dagRes

/-- Constructive instantiation of `BISSparseGraphLowerBoundsPackage`. -/
theorem bis_sparse_graph_lower_bounds_package : BISSparseGraphLowerBoundsPackage where
  maxDeg_implies_bisSparse := fun hdeg hcap => hasMaxDeg_implies_bisSparse hdeg hcap
  sparse_subset_indSet := fun G hΔ hn hedge W hW =>
    exists_indSet_in_large_subset_of_sparse G hΔ hn hedge W hW
  treeRes_choose_lb := fun G hk hfree => bis_indSet_treeRes_choose_lb G hk hfree
  treeRes_and_dpll_lb := fun G hk hsp => bis_indSet_treeRes_and_dpll_lb G hk hsp
  indSet_dagRes_exp_lb := fun G hΔ hn hedge hsp hk_lo hk_hi =>
    bis_indSet_dagRes_exp_lb G hΔ hn hedge hsp hk_lo hk_hi
  vertexCover_dagRes_exp_lb := fun G hΔ hn hedge hsp hk_lo hk_hi =>
    bis_vertexCover_dagRes_exp_lb G hΔ hn hedge hsp hk_lo hk_hi
  sparse_family_exp_lb := fun hΔ G_fam k_fam hedge hsp hk_lo hk_hi =>
    bis_sparse_family_exp_dagRes_and_cdcl_lb hΔ G_fam k_fam hedge hsp hk_lo hk_hi

/-- Constructive instantiation of `BISRandomGraphConcentrationPackage`. -/
theorem bis_random_graph_concentration_package : BISRandomGraphConcentrationPackage where
  alpha_upper_bound := fun hΔ hk2 hkn hthr => random_graph_alpha_upper_bound hΔ hk2 hkn hthr
  bis_sparse_concentration := fun hΔ hn => random_graph_bis_sparse_concentration hΔ hn
  random_indSet_res_exp_lb := fun hΔ hn hk2 hkn hthr => by
    convert bis_random_graph_indSet_res_exp_lb hΔ hn hk2 hkn hthr
  random_vertexCover_res_exp_lb := fun hΔ hn hk2 hkn hthr => by
    convert bis_random_graph_vertexCover_res_exp_lb hΔ hn hk2 hkn hthr
  random_cdcl_exp_lb := fun hΔ E_fam k_fam hk_lo hk_hi hgood =>
    bis_random_graph_cdcl_exp_lb_of_family hΔ E_fam k_fam hk_lo hk_hi hgood
  random_vs_cliqueCover_and_turan :=
    ⟨bis_random_vs_cliqueCover_and_turan_contrast.1,
     bis_random_vs_cliqueCover_and_turan_contrast.2.1,
     bis_random_vs_cliqueCover_and_turan_contrast.2.2.1,
     fun hΔ hn => by dsimp only; convert bis_random_vs_cliqueCover_and_turan_contrast.2.2.2 hΔ hn⟩

/-- Constructive instantiation of `CrossDomainRandomAndParamAtlasPackage`. -/
theorem cross_domain_random_and_param_atlas_package : CrossDomainRandomAndParamAtlasPackage where
  graphColoringAtlas := graph_coloring_proof_complexity_grand_atlas
  randomSATDensityAtlas := random_sat_density_phase_diagram_atlas
  param_hierarchy_and_turan :=
    ⟨fptDAGRes_strictlyDominates_fptTreeRes,
     fptCP_strictlyDominates_fptTreeRes_via_turanClique,
     ⟨turanCliqueFam_inFPTDAGRes, turanCliqueFam_not_inFPTTreeRes⟩⟩

/-- **Grand Graph Independent-Set & Vertex-Cover Proof-Complexity Atlas
(`graph_independent_set_proof_complexity_grand_atlas`):**
master Lean 4 unification of:
1. Canonical independent-set & vertex-cover CNF encodings (`indSetCNF`, `indSetFuncCNF`,
   `vertexCoverDualCNF`, `vertexCoverCNF`), choice-free semantic equivalences, Gallai complement
   duality, general `O(n ^ k)` `DAGRes` upper bounds, and `O(n ^ 2)` clique-cover `DAGRes` collapse;
2. The deterministic Beame–Impagliazzo–Sabharwal (2007) sparse-graph lower-bound engine for
   `TreeRes` / `DPLL` (`Nat.choose` / `n ^ Ω(k)` / `2 ^ (k - 1)`), `DAGRes`
   (`2 ^ (n / (134217728 * Δ ^ 2))` on `indSetCNF` and `2 ^ (n / (268435456 * Δ ^ 2))` on
   `vertexCoverCNF`), and `CDCL + Restarts` (`2 ^ Ω(n)`);
3. Exact finite uniform `EdgeSeq n (Δ * n)` concentration (`1 - 2 ^ (- Ω(n))`) establishing
   simultaneous `α(G) < k` unsatisfiability and `2 ^ Ω(n)` `DAGRes` / `TreeRes` / `CDCL` hardness
   on random graphs, contrasted directly against clique-cover polynomial `DAGRes` and Turán
   `k`-clique (`FPTTreeRes ⊊_fpt FPTDAGRes`); and
4. Cross-domain integration with BCMM random `k`-colorability, the 4-regime BKPS/CS/BSW random
   `k`-SAT density phase diagram, and the DMS/BGL parameterized proof-complexity hierarchy. -/
theorem graph_independent_set_proof_complexity_grand_atlas :
    GraphIndependentSetProofComplexityAtlasPackage where
  encodingAndUB := indSet_encoding_and_upper_bounds_package
  sparseLB := bis_sparse_graph_lower_bounds_package
  randomConcentration := bis_random_graph_concentration_package
  crossDomain := cross_domain_random_and_param_atlas_package

end PNP.GraphIndependentSetProofComplexityAtlas
