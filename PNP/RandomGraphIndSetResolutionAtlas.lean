/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSWWidthSizeAndExpanderRes
import PNP.PigeonholeTreeResolution
import PNP.MonotoneKCliqueRandomGraphAtlas
import PNP.AC0KCliqueLowerBoundAtlas
import PNP.BISIndependentSetCNFCore
import PNP.BISRandomGraphExtensionCore
import PNP.BISResolutionCliqueAndISLowerBounds

/-!
# Capstone Atlas: Resolution Complexity of Independent Sets, Cliques, & Vertex Covers (BIS 2007)

Packages the four-module Lean 4 mechanization of Paul Beame, Russell Impagliazzo, and Ashish
Sabharwal, *"The Resolution Complexity of Independent Sets and Vertex Covers in Random Graphs"*,
*Computational Complexity* **16**(3):245–297 (2007), `doi:10.1007/s00037-007-0230-0` (preliminary
conference version in *CCC 2001*, pp. 52–68, `doi:10.1109/ccc.2001.933872`), and unifies it with
the surrounding proof-complexity and circuit-complexity `k`-Clique / `k`-Independent-Set landscape
across **Monotone Circuits (`Rossman 2014`)**, **`AC⁰` (`Rossman 2008`)**, **Parameterized
`TreeRes` vs. `FPTDAGRes` (`Beyersdorff–Galesi–Lauria 2013`)**, **General Size–Width Resolution
(`Ben-Sasson–Wigderson 2001`)**, and **Pigeonhole `TreeRes`**.

## Architecture Across the Four Modules

1. `PNP.BISIndependentSetCNFCore`:
   - Exact round-trip equivalence between `UGraph n := UndirEdge n → Bool` and `SimpleGraphSpec n`
     (`uGraphToSimple`, `simpleToUGraph`, `edgeCount_uGraphToSimple`), complement involution
     (`complGraph`, `uGraphCompl`), and clique vs. independent-set duality
     (`hasClique_iff_hasIndSet_compl`, `hasClique_uGraphToSimple_iff_kCliqueBool`).
   - Canonical `k`-Clique CNF `cliqueCNF G k` and exact syntactic complement isomorphism
     `cliqueCNF G k = indSetCNF (complGraph G) k` (`cliqueCNF_eq_indSetCNF_compl`), exact soundness
     and completeness (`indSetCNF_sat_iff_hasIndSet`, `cliqueCNF_sat_iff_hasClique`), and explicit
     `O((n + 1) ^ k)` brute-force `TreeRes` and `DAGRes` refutation upper bounds whenever
     `α(G) < k` or `ω(G) < k`.

2. `PNP.BISRandomGraphExtensionCore`:
   - BIS `(s, t)`-local-extension properties `HasIndSetExtension G s t` and
     `HasCliqueExtension G s t`, closed-neighborhood equivalence, complement duality, and the
     deterministic implication from `IsBISSparseGraph`.
   - Exact finite Erdős–Rényi `G(n, p)` counting over `UGraph n` (`erProb_compl`,
     `erProb_isIndSet_eq`, `erProb_hasIndSet_le`, `bernoulliProb_forall_exists_disjoint`,
     `erProb_not_hasIndSetExtension_le`, `erProb_not_bisSparse_le`, `erProb_edgeCount_gt_le`),
     proving two unconditional probabilistic existence theorems:
     - Dense Ramsey `G(n, 1/2)` (`exists_ramsey_bis_graph_half`): `k = 2 ⌊log₂ n⌋ + 4` with
       simultaneous `NoKIndSet`, `NoKClique`, `HasIndSetExtension`, and `HasCliqueExtension`.
     - Sparse `G(n, d/n)` (`exists_sparse_bis_graph_erProb`): `d ≥ 64`, `Δ = 512 d`,
       `n ≥ 8192 Δ`, `k = bisSparseK n d = Θ((n/d) log d)` with simultaneous `NoKIndSet`,
       `edgeCount ≤ Δ n`, `IsBISSparseGraph`, and `HasIndSetExtension`.
   - Explicit deterministic families (`cliqueUnionGraph`, `turanSimpleGraph`, `paleyModGraph`, and
     the `5`-cycle witness `paleyModGraph_five_witness`) plus the BIS partial-assignment
     restriction operator `PartialISAssign` / `isRestrictDAGRes`.

3. `PNP.BISResolutionCliqueAndISLowerBounds`:
   - **Theorem 1 (`bis_treeRes_indSet_lb`, `bis_treeRes_clique_lb`, `bis_ramsey_half_treeRes_lb`):**
     unconditional Prover–Delayer Pascal-triangle `TreeRes` lower bounds
     `C(t + (s - 1), s - 1)`, `2 ^ (s - 1)`, and `(t / (s - 1) + 1) ^ (s - 1)` from
     `HasIndSetExtension G s t` (and `HasCliqueExtension G s t`).
   - **Theorem 2 (`bis_dagRes_extension_width_lb`, `bis_dagRes_width_and_size_lb`):**
     direct `(s, t)`-extension adversary `DAGRes` width lower bound `min s (t + 1)` via footprint
     shrinking, plus unconditional `G(n, d/n)` `Ω(n / d)` `DAGRes` width and
     `2 ^ Ω(n / d ^ 2)` `DAGRes` / `TreeRes` size lower bounds on both `indSetCNF G k` and
     `cliqueCNF Gᶜ k`.
   - **Theorem 3 (`bis_vertexCover_extension_lb`, `bis_vertexCover_dual_lb`):**
     clean dualization to both `vertexCoverDualCNF G (n - k)` (`Ω(n / d)` width and
     `2 ^ (n / (134217728 * Δ ^ 2))` size) and the explicit monotone edge-cover + cardinality
     encoding `vertexCoverCNF G (n - k)` (`2 ^ (n / (268435456 * Δ ^ 2))` `DAGRes` and `TreeRes`
     size).

4. `PNP.RandomGraphIndSetResolutionAtlas` (this module):
   - Packages Pillars 1–3 in `BIS07RandomGraphIndSetResolutionAtlas`, provides concrete deterministic
     witnesses (`paley5_and_turan_concrete_witnesses`), and proves the cross-model grand atlas
     `random_graph_indset_resolution_bis07_grand_atlas`.

## Honest Scope Notes on Parameter Regimes & Exponents

- **Monotone Circuits (`Rossman 2014`, `PNP.MonotoneKCliqueRandomGraphAtlas`):**
  Unconditional average-case lower bound `Ω_k(n ^ (k / 4 + 1 / 8))` (`> n ^ (k / 4)`) for EVERY
  **constant** `k ≥ 4` at the exact clique-existence threshold `p = Θ_k(n ^ (-2 / (k - 1)))`,
  contrasted against the `O(n ^ k)` brute-force `mNC¹` upper bound.
- **Non-Monotone `AC⁰` (`Rossman 2008`, `PNP.AC0KCliqueLowerBoundAtlas`):**
  At the same constant-`k` threshold `p = c · n ^ (-2 / (k - 1))`, the `Ω(n ^ 2)` wire lower bound
  and depth-2 `n ^ k + 1` upper bound are proved unconditionally; Rossman's `ω(n ^ (k / 4))` gate
  lower bound is formalized conditionally on the named `RossmanInvisibility` hypothesis (verified
  non-vacuous at size `C(n, k) + 1`).
- **Resolution (`BIS 2007`, this four-module development):**
  All results in `BIS07RandomGraphIndSetResolutionAtlas` are **100% unconditional** using only the
  three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), spanning three distinct
  `(n, k, p)` regimes:
  1. *Sparse Erdős–Rényi `G(n, d / n)` (`d ≥ 64`, `Δ = 512 d`, `n ≥ 8192 Δ`,
     `k = bisSparseK n d = Θ((n / d) log d)`):* unconditional **`2 ^ (n / (134217728 * Δ ^ 2))`**
     (`2 ^ Ω(n / d ^ 2)`) `DAGRes` and `TreeRes` size lower bounds and **`n / (512 * Δ) + 1`**
     (`Ω(n / d)`) `DAGRes` width lower bounds for `indSetCNF G k`, `cliqueCNF Gᶜ k`, and
     `vertexCoverDualCNF G (n - k)` (and `2 ^ (n / (268435456 * Δ ^ 2))` for `vertexCoverCNF`),
     valid with probability `≥ 1 / 2` over `G(n, d / n)`.
  2. *Dense Ramsey `G(n, 1 / 2)` (`n ≥ 16`, `k = 2 ⌊log₂ n⌋ + 4`, `s, t` with
     `2 ^ (s - 1) * ((s + t) * (⌊log₂ n⌋ + 2) + 4) ≤ n - (s - 1) - t`):* unconditional
     `(t / (s - 1) + 1) ^ (s - 1)` `TreeRes` lower bounds (giving `n ^ Ω(log n) = n ^ Ω(k)` when
     `s = Θ(log n)` and `t = Θ(√n)`) and `min s (t + 1)` `DAGRes` width lower bounds on BOTH
     `indSetCNF G k` and `cliqueCNF G k` simultaneously. Note that a super-polynomial `DAGRes` size
     lower bound for dense `G(n, 1/2)` at `k = Θ(log n)` is NOT claimed here; our unconditional
     exponential `DAGRes` size lower bounds hold in the sparse `G(n, d / n)` regime (and via
     `BISRandomGraphIndSetConcentration` in the `EdgeSeq n (Δ * n)` sparse model).
  3. *Structured / Parameterized Turán & Clique-Cover Graphs (`Beyersdorff–Galesi–Lauria 2013`):*
     `cliqueUnionGraph n (k - 1)` and `turanSimpleGraph n (k - 1)` satisfy `(k - 1, n / (k - 1) - 1)`
     extension, forcing `n ^ Ω(k)` `TreeRes` size, while admitting `FPT` `2 ^ k · poly(n)` `DAGRes`
     refutations — demonstrating why random-graph sparsity/pseudorandomness is essential for
     exponential `DAGRes` hardness.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomGraphIndSetResolutionAtlas

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore hiding HasClique
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.BISIndependentSetWidthAndSizeLB
open PNP.BISRandomGraphIndSetConcentration
open PNP.RossmanThresholdGraphPatternCore
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BeyersdorffGalesiLauriaCliqueDPLLLB
open PNP.ParameterizedProofSystemsCore
open PNP.MonotoneKCliqueRandomGraphAtlas
open PNP.RossmanAC0
open PNP.BISIndependentSetCNFCore
open PNP.BISRandomGraphExtensionCore
open PNP.BISResolutionCliqueAndISLowerBounds

/-! ## Section 1: Packaged BIS (2007) Four-Pillar Atlas Structure -/

/-- Structured capstone bundle collecting the unconditional core theorems across Modules 1–3 of
the Beame–Impagliazzo–Sabharwal (2007) Independent-Set, Clique, and Vertex-Cover Resolution
mechanization. -/
structure BIS07RandomGraphIndSetResolutionAtlas : Prop where
  -- M1: Exact syntactic complement isomorphism between `cliqueCNF` and `indSetCNF`.
  clique_indSet_cnf_compl_iso :
    ∀ {n k : Nat} (G : SimpleGraphSpec n),
      cliqueCNF G k = indSetCNF (complGraph G) k ∧
      ((∃ a : Assignment (k * n), (indSetCNF G k).eval a = true) ↔ HasIndSet G k) ∧
      ((∃ a : Assignment (k * n), (cliqueCNF G k).eval a = true) ↔ HasClique G k)
  -- M1: Explicit `O((n + 1) ^ k)` brute-force `TreeRes` and `DAGRes` upper bounds.
  brute_force_res_upper_bounds :
    (∀ {n k : Nat} (G : SimpleGraphSpec n), ¬ HasIndSet G k →
      (∃ t : TreeResProof (indSetCNF G k),
        t.tree.leaves ≤ (n + 1) ^ k ∧ t.tree.size ≤ 2 * (n + 1) ^ k ∧
        treeResWidth t.tree ≤ n + k) ∧
      (∃ π : DAGResProof (indSetCNF G k), π.size ≤ 2 * (n + 1) ^ k ∧ π.width ≤ n + k)) ∧
    (∀ {n k : Nat} (G : SimpleGraphSpec n), ¬ HasClique G k →
      (∃ t : TreeResProof (cliqueCNF G k),
        t.tree.leaves ≤ (n + 1) ^ k ∧ t.tree.size ≤ 2 * (n + 1) ^ k ∧
        treeResWidth t.tree ≤ n + k) ∧
      (∃ π : DAGResProof (cliqueCNF G k), π.size ≤ 2 * (n + 1) ^ k ∧ π.width ≤ n + k))
  -- M2: Unconditional dense Ramsey `G(n, 1/2)` existence over `UGraph n`.
  ramsey_half_existence :
    ∀ {n s t : Nat}, 16 ≤ n → 2 ≤ s → 1 ≤ t → s - 1 + t ≤ n →
      2 ^ (s - 1) * ((s + t) * (Nat.log2 n + 2) + 4) ≤ n - (s - 1) - t →
      let k := 2 * Nat.log2 n + 4
      (1 / 4 : ℝ) ≤ erProb n (1 / 2) (fun G =>
        NoKIndSet (uGraphToSimple G) k ∧
        NoKClique (uGraphToSimple G) k ∧
        HasIndSetExtension (uGraphToSimple G) s t ∧
        HasCliqueExtension (uGraphToSimple G) s t) ∧
      ∃ G : UGraph n,
        NoKIndSet (uGraphToSimple G) k ∧
        NoKClique (uGraphToSimple G) k ∧
        HasIndSetExtension (uGraphToSimple G) s t ∧
        HasCliqueExtension (uGraphToSimple G) s t
  -- M2: Unconditional sparse `G(n, d/n)` existence over `UGraph n`.
  sparse_erProb_existence :
    ∀ {n d : Nat}, 64 ≤ d → 8192 * (512 * d) ≤ n →
      let Δ := 512 * d
      let k := bisSparseK n d
      let p : ℝ := (d : ℝ) / (n : ℝ)
      n / (512 * Δ) ≤ k ∧ k ≤ n ∧
      (1 / 2 : ℝ) ≤ erProb n p (fun G =>
        NoKIndSet (uGraphToSimple G) k ∧
        edgeCount (uGraphToSimple G) ≤ Δ * n ∧
        IsBISSparseGraph (uGraphToSimple G) (n / (512 * Δ)) 1 4 ∧
        HasIndSetExtension (uGraphToSimple G) (n / (512 * Δ) + 1) (n / 2)) ∧
      ∃ G : UGraph n,
        NoKIndSet (uGraphToSimple G) k ∧
        edgeCount (uGraphToSimple G) ≤ Δ * n ∧
        IsBISSparseGraph (uGraphToSimple G) (n / (512 * Δ)) 1 4 ∧
        HasIndSetExtension (uGraphToSimple G) (n / (512 * Δ) + 1) (n / 2)
  -- M2: Size- and width-nonincreasing BIS partial-assignment restriction on `DAGResProof`.
  partial_is_restriction_preserves_bounds :
    ∀ {n k : Nat} (G : SimpleGraphSpec n) (ρ : PartialISAssign G k)
      (π : DAGResProof (indSetCNF G k)),
      (isRestrictDAGRes G ρ π).size ≤ π.size ∧ (isRestrictDAGRes G ρ π).width ≤ π.width
  -- M3 Theorem 1: Unconditional Prover–Delayer `TreeRes` LBs from `(s, t)`-extension.
  treeRes_extension_lbs :
    (∀ {n k s t : Nat} (G : SimpleGraphSpec n), 1 ≤ s → HasIndSetExtension G s t →
      ∀ tr : TreeResProof (indSetCNF G k),
        (Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves ∧ tr.tree.leaves ≤ tr.tree.size) ∧
        (s - 1 ≤ t → 2 ^ (s - 1) ≤ tr.tree.leaves ∧ 2 ^ (s - 1) ≤ tr.tree.size) ∧
        (2 ≤ s → (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.leaves ∧
          (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.size)) ∧
    (∀ {n k s t : Nat} (G : SimpleGraphSpec n), 1 ≤ s → HasCliqueExtension G s t →
      ∀ tr : TreeResProof (cliqueCNF G k),
        (Nat.choose (t + (s - 1)) (s - 1) ≤ tr.tree.leaves ∧ tr.tree.leaves ≤ tr.tree.size) ∧
        (s - 1 ≤ t → 2 ^ (s - 1) ≤ tr.tree.leaves ∧ 2 ^ (s - 1) ≤ tr.tree.size) ∧
        (2 ≤ s → (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.leaves ∧
          (t / (s - 1) + 1) ^ (s - 1) ≤ tr.tree.size))
  -- M3 Theorem 2a: Direct `(s, t)`-extension `DAGRes` width LB `min s (t + 1)`.
  dagRes_extension_width_lb :
    ∀ {n k s t : Nat} (G : SimpleGraphSpec n), 1 ≤ s → HasIndSetExtension G s t →
      (∀ π : DAGResProof (indSetCNF G k), min s (t + 1) ≤ π.width) ∧
      (∀ π : DAGResProof (cliqueCNF (complGraph G) k), min s (t + 1) ≤ π.width)
  -- M3 Theorem 2: Unconditional `G(n, d/n)` `Ω(n/d)` width & `2^Ω(n/d^2)` `DAGRes`/`TreeRes` LBs.
  sparse_dagRes_width_and_size_lb :
    ∀ {n d : Nat}, 64 ≤ d → 8192 * (512 * d) ≤ n →
      let Δ := 512 * d
      let k := bisSparseK n d
      let p : ℝ := (d : ℝ) / (n : ℝ)
      let Good : UGraph n → Prop := fun G =>
        NoKIndSet (uGraphToSimple G) k ∧
        NoKClique (uGraphToSimple (uGraphCompl G)) k ∧
        (∀ π : DAGResProof (indSetCNF (uGraphToSimple G) k),
          n / (512 * Δ) + 1 ≤ π.width ∧ 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ π : DAGResProof (cliqueCNF (uGraphToSimple (uGraphCompl G)) k),
          n / (512 * Δ) + 1 ≤ π.width ∧ 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ tr : TreeResProof (indSetCNF (uGraphToSimple G) k),
          2 ^ (n / (134217728 * Δ ^ 2)) ≤ tr.tree.size) ∧
        (∀ tr : TreeResProof (cliqueCNF (uGraphToSimple (uGraphCompl G)) k),
          2 ^ (n / (134217728 * Δ ^ 2)) ≤ tr.tree.size)
      (1 / 2 : ℝ) ≤ erProb n p Good ∧ ∃ G : UGraph n, Good G
  -- M3 Theorem 3: Unconditional `G(n, d/n)` Vertex-Cover Dual `DAGRes` & `TreeRes` LBs.
  sparse_vertexCover_dual_lb :
    ∀ {n d : Nat}, 64 ≤ d → 8192 * (512 * d) ≤ n →
      let Δ := 512 * d
      let k := bisSparseK n d
      let p : ℝ := (d : ℝ) / (n : ℝ)
      let GoodVC : UGraph n → Prop := fun G =>
        ¬ HasVertexCover (uGraphToSimple G) (n - k) ∧
        (∀ π : DAGResProof (vertexCoverDualCNF (uGraphToSimple G) (n - k)),
          n / (512 * Δ) + 1 ≤ π.width ∧ 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ π : DAGResProof (vertexCoverCNF (uGraphToSimple G) (n - k)),
          2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
        (∀ tr : TreeResProof (vertexCoverCNF (uGraphToSimple G) (n - k)),
          2 ^ (n / (268435456 * Δ ^ 2)) ≤ tr.tree.size)
      (1 / 2 : ℝ) ≤ erProb n p GoodVC ∧ ∃ G : UGraph n, GoodVC G

/-- Unconditional proof inhabiting `BIS07RandomGraphIndSetResolutionAtlas`. -/
theorem bis07_random_graph_indset_resolution_atlas : BIS07RandomGraphIndSetResolutionAtlas where
  clique_indSet_cnf_compl_iso G :=
    ⟨cliqueCNF_eq_indSetCNF_compl G _, indSetCNF_sat_iff_hasIndSet G,
      cliqueCNF_sat_iff_hasClique G⟩
  brute_force_res_upper_bounds :=
    ⟨fun G hno => ⟨indSetCNF_bruteForce_treeRes_ub G hno, indSetCNF_bruteForce_dagRes_ub G hno⟩,
     fun G hno => ⟨cliqueCNF_bruteForce_treeRes_ub G hno, cliqueCNF_bruteForce_dagRes_ub G hno⟩⟩
  ramsey_half_existence hn hs ht hsum hreg :=
    exists_ramsey_bis_graph_half hn hs ht hsum hreg
  sparse_erProb_existence hd hn :=
    exists_sparse_bis_graph_erProb hd hn
  partial_is_restriction_preserves_bounds G ρ π :=
    isRestrictDAGRes_size_and_width_le G ρ π
  treeRes_extension_lbs :=
    ⟨fun G hs hext tr => bis_treeRes_indSet_lb G hs hext tr,
     fun G hs hext tr => bis_treeRes_clique_lb G hs hext tr⟩
  dagRes_extension_width_lb G hs hext :=
    ⟨(bis_dagRes_extension_width_lb G hs hext).2.1,
     (bis_dagRes_extension_width_lb G hs hext).2.2⟩
  sparse_dagRes_width_and_size_lb hd hn :=
    bis_dagRes_width_and_size_lb hd hn
  sparse_vertexCover_dual_lb hd hn :=
    bis_vertexCover_dual_lb hd hn

/-! ## Section 2: Concrete Deterministic Witnesses (Paley `C_5` & Turán / Disjoint Cliques) -/

/-- **Concrete Deterministic Witnesses (`paley5_and_turan_concrete_witnesses`):**
1. The `5`-cycle Paley graph `paleyModGraph 5` has neither a `3`-independent set nor a `3`-clique,
   every `DAGResProof` of `indSetCNF (paleyModGraph 5) 3` or `cliqueCNF (paleyModGraph 5) 3` has
   width `≥ 2`, and every `TreeResProof` has at least `2` leaves;
2. For every `k ≥ 3` and `n ≥ k - 1`, `cliqueUnionGraph n (k - 1)` has no `k`-independent set and
   every `TreeResProof` of `indSetCNF (cliqueUnionGraph n (k - 1)) k` has size at least
   `((n / (k - 1) - 1) / (k - 2) + 1) ^ (k - 2)`, while `turanSimpleGraph n (k - 1)` has no
   `k`-clique and forces the identical `TreeRes` lower bound on `cliqueCNF`. -/
theorem paley5_and_turan_concrete_witnesses :
    (NoKIndSet (paleyModGraph 5) 3 ∧ NoKClique (paleyModGraph 5) 3 ∧
      (∀ π : DAGResProof (indSetCNF (paleyModGraph 5) 3), 2 ≤ π.width) ∧
      (∀ tr : TreeResProof (indSetCNF (paleyModGraph 5) 3), 2 ≤ tr.tree.leaves) ∧
      (∀ tr : TreeResProof (cliqueCNF (paleyModGraph 5) 3), 2 ≤ tr.tree.leaves)) ∧
    (∀ {n k : Nat}, 3 ≤ k → k - 1 ≤ n →
      NoKIndSet (cliqueUnionGraph n (k - 1)) k ∧
      NoKClique (turanSimpleGraph n (k - 1)) k ∧
      (∀ tr : TreeResProof (indSetCNF (cliqueUnionGraph n (k - 1)) k),
        ((n / (k - 1) - 1) / (k - 2) + 1) ^ (k - 2) ≤ tr.tree.size) ∧
      (∀ tr : TreeResProof (cliqueCNF (turanSimpleGraph n (k - 1)) k),
        ((n / (k - 1) - 1) / (k - 2) + 1) ^ (k - 2) ≤ tr.tree.size)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hnoI, hnoC, hextI, hextC⟩ := paleyModGraph_five_witness
    refine ⟨hnoI, hnoC, ?_, ?_, ?_⟩
    · intro π
      simpa using (bis_dagRes_extension_width_lb (k := 3) (paleyModGraph 5) (by omega) hextI).2.1 π
    · intro tr
      simpa using (bis_treeRes_indSet_lb (k := 3) (paleyModGraph 5) (by omega) hextI tr).1.1
    · intro tr
      simpa using (bis_treeRes_clique_lb (k := 3) (paleyModGraph 5) (by omega) hextC tr).1.1
  · intro n k hk hkn
    obtain ⟨hnoI, hextI⟩ := cliqueUnionGraph_noKIndSet_and_extension (by omega : 2 ≤ k) hkn
    obtain ⟨hnoC, hextC⟩ := turanSimpleGraph_noKClique_and_extension (by omega : 2 ≤ k) hkn
    have hsub : k - 1 - 1 = k - 2 := by omega
    refine ⟨hnoI, hnoC, ?_, ?_⟩
    · intro tr
      have h := ((bis_treeRes_indSet_lb (k := k) (cliqueUnionGraph n (k - 1))
        (by omega) hextI tr).2.2 (by omega)).2
      rwa [hsub] at h
    · intro tr
      have h := ((bis_treeRes_clique_lb (k := k) (turanSimpleGraph n (k - 1))
        (by omega) hextC tr).2.2 (by omega)).2
      rwa [hsub] at h

/-! ## Section 3: Cross-Model Grand Atlas (Monotone, `AC⁰`, & Resolution `k`-Clique / `k`-IS) -/

/-- **Grand Atlas (`random_graph_indset_resolution_bis07_grand_atlas`):**
Unifies the Beame–Impagliazzo–Sabharwal (2007) random-graph Independent-Set / Clique / Vertex-Cover
Resolution lower-bound theory (`BIS07RandomGraphIndSetResolutionAtlas`) with the surrounding
proof-complexity and circuit-complexity lower-bound pillars in `PNP`:
1. **`BIS07RandomGraphIndSetResolutionAtlas` (`BIS 2007`):** unconditional `G(n, d/n)`
   `2 ^ Ω(n / d ^ 2)` `DAGRes`/`TreeRes` size LBs & `Ω(n / d)` `DAGRes` width LBs for `indSetCNF`,
   `cliqueCNF`, `vertexCoverDualCNF`, and `vertexCoverCNF`, plus dense Ramsey `G(n, 1/2)` `TreeRes`
   LBs, `(s, t)`-extension Prover–Delayer & width engines, and `O((n + 1) ^ k)` brute-force UBs;
2. **General Ben-Sasson–Wigderson Size–Width Tradeoff (`BSW 2001`):** `bsw_general_width_size_tradeoff`
   for arbitrary `CNF n` formulas in both `TreeRes` and `DAGRes`;
3. **Pigeonhole `TreeRes` Exponential LB (`PNP.PigeonholeTreeResolution`):** `2 ^ n` leaves and
   nodes for `phpCNF n`;
4. **Parameterized `TreeRes` vs. `FPTDAGRes` & Clique-Cover Collapse Contrast
   (`Beyersdorff–Galesi–Lauria 2013` / `BISRandomGraphIndSetConcentration`):** `O(n ^ 2)` `DAGRes`
   collapse on `cliqueUnionGraph n 2`, `FPTTreeRes ⊊_fpt FPTDAGRes` on `turanCliqueFam`, and
   `2 ^ Ω(n)` resistance on `goodBISRandomGraphs`;
5. **Monotone Circuit `k`-Clique on Random Graphs (`Rossman 2014`,
   `PNP.MonotoneKCliqueRandomGraphAtlas`):** unconditional `Ω_k(n ^ (k / 4 + 1 / 8))` (`> n ^ (k / 4)`)
   average-case monotone circuit LB for every constant `k ≥ 4` at `p = Θ_k(n ^ (-2 / (k - 1)))`;
6. **Constant-Depth `AC⁰` `k`-Clique (`Rossman 2008`, `PNP.AC0KCliqueLowerBoundAtlas`):**
   unconditional depth-2 `n ^ k + 1` UB, `Ω(n ^ 2)` wire LB at threshold, and conditional
   `ω(n ^ (k / 4))` gate LB under `RossmanInvisibility` alongside `PARITY ∉ AC⁰`. -/
theorem random_graph_indset_resolution_bis07_grand_atlas :
    BIS07RandomGraphIndSetResolutionAtlas ∧
    -- (1) General Ben-Sasson–Wigderson (2001) `TreeRes` & `DAGRes` size–width tradeoff
    (∀ {n : Nat} (cnf : CNF n),
      (∀ t : TreeResProof cnf,
        2 ^ (minTreeResWidth cnf - cnfWidth cnf) ≤ t.tree.leaves ∧
        2 ^ (minTreeResWidth cnf - cnfWidth cnf) ≤ t.tree.size ∧
        minTreeResWidth cnf - cnfWidth cnf ≤ Nat.log2 t.tree.size) ∧
      (∀ π : DAGResProof cnf,
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size)) ∧
    -- (2) Pigeonhole `TreeRes` exponential lower bound (`2 ^ n` leaves and nodes)
    (∀ (n : Nat) (t : TreeResTree ((n + 1) * n)),
      t.isValid (phpCNF n) = true → t.rootClause = [] →
      2 ^ n ≤ t.leaves ∧ 2 ^ (n / 2) ≤ t.leaves ∧ 2 ^ n ≤ t.size) ∧
    -- (3) Structured clique-cover `O(n ^ 2)` collapse & Turán `FPTTreeRes ⊊_fpt FPTDAGRes`
    ((∀ n : Nat,
        (indSetCNF (cliqueUnionGraph n 2) 3).Unsatisfiable ∧
        ∃ π : DAGResProof (indSetCNF (cliqueUnionGraph n 2) 3), π.size ≤ 36 * n ^ 2 + 8 * n + 9) ∧
      (InFPTDAGRes turanCliqueFam ∧ ¬ InFPTTreeRes turanCliqueFam)) ∧
    -- (4) Rossman (2014) unconditional constant-`k` monotone circuit `k`-Clique random-graph atlas
    RossmanKCliqueRandomGraphAtlas ∧
    -- (5) Rossman (2008) `AC⁰` `k`-Clique atlas & `PARITY ∉ AC⁰`
    RossmanAC0KCliqueAtlas := by
  have hBGL := bis_random_vs_cliqueCover_and_turan_contrast
  refine ⟨bis07_random_graph_indset_resolution_atlas, ?_, ?_, ?_,
    rossmanKCliqueRandomGraphAtlas, rossman_ac0_kclique_atlas⟩
  · intro n cnf
    have h := bsw_general_width_size_tradeoff cnf
    exact ⟨h.1, h.2.1⟩
  · intro n t ht hnil
    exact php_tree_resolution_exp_lower_bound n t ht hnil
  · exact ⟨hBGL.1, hBGL.2.2.1⟩

end PNP.RandomGraphIndSetResolutionAtlas
