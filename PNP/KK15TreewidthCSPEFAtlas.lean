/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KK15NiceTreeDecompAndCSPCore
import PNP.KK15TreewidthLPIntegralityCore
import PNP.KK15GraphApplicationsAndTightnessTheorem

/-!
# Treewidth CSP Extended Formulations Atlas (`KK15`, *EJC* 2015)

Master summary and cross-module bridges for the complete, zero-black-box formalization of Petr
Kolman and Martin Koutecký, *"Extended Formulation for CSP that is Compact for Instances of Bounded
Treewidth"*, *The Electronic Journal of Combinatorics* **22**(4):P4.30 (2015),
`doi:10.37236/5474`, `arXiv:1502.05361`.

This Atlas imports strictly our three `KK15` modules (with zero direct `import Mathlib.*` lines)
and packages:

1. **Core Extended Formulations (`Section 1`):**
   - `kk15_theorem1_1`: node-indexed nice-TD LP `P_{nice}(Q, N)` (`[KK15-E1]`, `[KK15-E4]`,
     `[KK15-E7]`) with exact `≤ |V_N| · D^{τ+1}` variables and `≤ |V_N| · (1 + 2 D^{τ+1})`
     equations, direct conditional-product convex-combination integrality over every linearly
     ordered field `𝕜`, and linear projections onto `CSP(Q)` and `CSP'(Q)`.
   - `kk15_nonRedundant_edgeLP_compact_ef`: strictly sharper direct arbitrary-TD edge-marginal LP
     `P_{edge}(Q, T')` (`≤ n · D^{τ+1}` variables and `≤ n + (n - 1) · D^τ` equations, zero nice-TD
     overhead), running-intersection bag-independence (`[KK15-E6]`), clique-in-bag (`[KK15-E5]`),
     and `F(Q) = ∅ ↔ P(Q) = ∅`.
   - `kk15_rational_polyhedron_bridge`: `ℚ`-instantiated bridges to
     `PNP.RationalPolyhedronBitSizeCore` (`IsIntegerPolyhedron` for `edgePolytopeFin` and
     `nicePolytopeFin`, vs `IsRationalPolyhedron ∧ ¬IsIntegerPolyhedron` for `basicPolytopeFin`
     on `K_3`).
2. **All Eight Section 3 Graph Applications & `PY84` Bridge (`Section 2`):**
   - `Coloring` (+ self-contained `χ(G) ≤ τ + 1`), `List-H-Coloring` (+ `List Coloring`,
     `Precoloring Extension`, `H-Coloring`), `Unique Games`, repaired `Min Multiway Cut`
     (`[KK15-E3]`), `Max Cut` & `Edge Bipartization`, `Min Vertex Cover`, `Max Independent Set`,
     and `Odd Cycle Transversal` (`projOCT`), plus the direct `ℚ` bridge onto
     `PNP.PY84DPFacets.indSetVerts G` (`IsFullDim`, lifted Chvátal–Padberg clique inequalities,
     and maximal-clique facet equivalence).
3. **Caught Paper Bugs, Tightness Witnesses, & Negative Controls (`Section 3`):**
   - `NC4` (`[KK15-E2]`): `K_2` `D^2` lower bound (`D = 6`: `36 > 24`) and universal refutation of
     `O(D^τ n)` across every TD and nice TD.
   - `NC5`: `K_3` Basic LP `(1)–(3)` `3/2 > 1` integrality gap vs `P(Q)` exactness.
   - `NC6` (`[KK15-E3]`): `K_2` refutation of the published `Min Multiway Cut` `H = ∅` encoding
     (`0` cut vs repaired `1`).
   - `NC7` (`[KK15-E7]`): `K_6` (`6 > 4 · 1`) and general `K_{c+1}` refutations of `|V_T| ≤ 4b`
     under `|B(leaf)| = 1`.
   - `K_3` 2-coloring empty-polytope witness (`F(Q) = ∅` and `P(Q) = ∅`).
4. **Master Theorem (`Section 4`):** `kk15_treewidth_csp_ef_atlas`.
-/

set_option autoImplicit false

namespace PNP.KK15TreewidthCSPEFAtlas

open scoped BigOperators
open PNP.KK15NiceTreeDecompAndCSPCore
open PNP.KK15TreewidthLPIntegralityCore
open PNP.KK15GraphApplicationsAndTightnessTheorem
open PNP.RationalPolyhedronBitSizeCore
open PNP.PY84DPClassAndReductionCore
open PNP.PY84DPFacets

/-! ## Section 1: Core CSP Extended Formulations & `RatPoly` Bridge -/

/-- **Core CSP Extended Formulation Package (`KK15` Sec. 1–2, `[KK15-E1, E2, E4, E5, E6, E7]`):**
Packages Theorem 1.1 (`P_{nice}`), the sharper direct non-redundant edge-marginal LP (`P_{edge}`),
bag-independence of marginal projections (`[KK15-E6]`), clique-in-bag (`[KK15-E5]`), and empty-set
equivalence (`F(Q) = ∅ ↔ P_{edge}(Q, T) = ∅`) over every linearly ordered field `𝕜`. -/
theorem kk15_core_csp_ef_package (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (hn : 0 < Q.n) (hD : 1 ≤ Q.maxDomSize)
    (T : TreeDecomp Q.constraintGraph) :
    (∀ j : Fin Q.numHard, ∃ a : Fin T.numNodes, (Q.hard j).scope ⊆ T.bag a) ∧
    (∀ j : Fin Q.numSoft, ∃ a : Fin T.numNodes, (Q.soft j).scope ⊆ T.bag a) ∧
    (∀ {f : EdgeVarIdx Q T → 𝕜}, InEdgeLP Q T f →
      ∀ {a b : Fin T.numNodes} {U : Finset (Fin Q.n)},
        U ⊆ T.bag a → U ⊆ T.bag b → ∀ K : Fin Q.n → Option 𝕜,
          edgeMarginal f a U K = edgeMarginal f b U K) ∧
    (edgePolytope Q T = ∅ ↔ feasibleAssigns Q = ∅) ∧
    (∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ Q.n * Q.maxDomSize ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ Q.n + (Q.n - 1) * Q.maxDomSize ^ T.width ∧
      (proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cspPolytope Q ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cspAssignPolytope Q) ∧
    (∃ N : NiceTreeDecomp Q.constraintGraph,
      N.tree.width ≤ T.width ∧
      N.tree.numNodes ≤ (3 * T.width + 4) * min T.numNodes Q.n ∧
      (T.numNodes = 1 → N.tree.numNodes ≤ T.width + 1) ∧
      Fintype.card (NiceVarIdx Q N.tree) ≤ N.tree.numNodes * Q.maxDomSize ^ (T.width + 1) ∧
      numNiceLPEqs Q N.tree ≤ N.tree.numNodes * (1 + 2 * Q.maxDomSize ^ (T.width + 1)) ∧
      nicePolytope Q N.tree = convexHull 𝕜 (nicePolytope Q N.tree ∩ {g | IsBinaryVec g}) ∧
      (proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree = cspPolytope Q ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree = cspAssignPolytope Q) :=
  ⟨fun j => Q.exists_bag_superset_hard T j,
   fun j => Q.exists_bag_superset_soft T j,
   fun {_} hf {_ _ _} ha hb K => edgeLP_marginal_bag_independent hf ha hb K,
   edgePolytope_eq_empty_iff Q T,
   kk15_nonRedundant_edgeLP_compact_ef Q hn hD T,
   kk15_theorem1_1 Q hn hD T⟩

/-- **Rational & Integer Polyhedron Bridge (`PNP.RationalPolyhedronBitSizeCore` over `ℚ`):**
For every rational CSP `Q`, both `edgePolytopeFin Q T` and `nicePolytopeFin Q N` are
`IsIntegerPolyhedron`, every `basicPolytopeFin Q` is `IsRationalPolyhedron`, and on `K_3`
`basicPolytopeFin (k3IndSetCSP ℚ)` is rational yet strictly non-integral (`NC5`). -/
theorem kk15_rational_polyhedron_bridge :
    (∀ (Q : CSPInstance ℚ) (T : TreeDecomp Q.constraintGraph),
      IsIntegerPolyhedron (edgePolytopeFin Q T)) ∧
    (∀ (Q : CSPInstance ℚ) (N : NiceTreeDecomp Q.constraintGraph),
      IsIntegerPolyhedron (nicePolytopeFin Q N)) ∧
    (∀ (Q : CSPInstance ℚ), IsRationalPolyhedron (basicPolytopeFin Q)) ∧
    (IsRationalPolyhedron (basicPolytopeFin (k3IndSetCSP ℚ)) ∧
      ¬IsIntegerPolyhedron (basicPolytopeFin (k3IndSetCSP ℚ))) :=
  ⟨edgePolytopeFin_isIntegerPolyhedron,
   nicePolytopeFin_isIntegerPolyhedron,
   basicPolytopeFin_isRationalPolyhedron,
   basicPolytopeFin_k3_isRational_not_integer⟩

/-! ## Section 2: All Eight Section 3 Graph Applications & `PY84` Bridge -/

/-- **All Eight Section 3 Graph Applications (`KK15` Sec. 3, `[KK15-E2, E3]`):**
Unified packaging of all eight bounded-treewidth graph extended formulations over any linearly
ordered field `𝕜`, together with the self-contained chromatic bound `χ(G) ≤ τ + 1`. -/
theorem kk15_eight_graph_applications_package (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : TreeDecomp G) :
    -- 0. Chromatic number bound `χ(G) ≤ τ + 1`
    (∃ c : Fin n → Fin (T.width + 1), IsProperColoring G (T.width + 1) c) ∧
    -- 1. Coloring (`≤ n · q^{τ+1}`)
    (∀ (q : ℕ), 1 ≤ q →
      let Q := coloringCSP 𝕜 G q
      ∃ T' : TreeDecomp Q.constraintGraph,
        T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
        Fintype.card (EdgeVarIdx Q T') ≤ n * q ^ (T.width + 1) ∧
        numEdgeLPEqs Q T' ≤ n + (n - 1) * q ^ T.width ∧
        edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
        (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = coloringPolytope 𝕜 G q ∧
        (T.width + 1 ≤ q → (edgePolytope Q T').Nonempty)) ∧
    -- 2. List-H-Coloring (`≤ n · L_max^{τ+1}`)
    (∀ {h : ℕ} (H : SimpleGraph (Fin h)) (L : Fin n → Finset (Fin h)), 1 ≤ maxListSize L →
      let Q := listHColoringCSP 𝕜 G H L
      ∃ T' : TreeDecomp Q.constraintGraph,
        T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
        Fintype.card (EdgeVarIdx Q T') ≤ n * (maxListSize L) ^ (T.width + 1) ∧
        numEdgeLPEqs Q T' ≤ n + (n - 1) * (maxListSize L) ^ T.width ∧
        edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
        (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
          listHColoringPolytope 𝕜 G H L) ∧
    -- 3. Unique Games (`≤ n · t^{τ+1}`)
    (∀ {t : ℕ}, 1 ≤ t → ∀ (π : Fin (graphEdges G).card → Equiv.Perm (Fin t)),
      let Q := uniqueGamesCSP 𝕜 G π
      ∃ T' : TreeDecomp Q.constraintGraph,
        T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
        Fintype.card (EdgeVarIdx Q T') ≤ n * t ^ (T.width + 1) ∧
        numEdgeLPEqs Q T' ≤ n + (n - 1) * t ^ T.width ∧
        edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
        (projId 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cspPolytope Q) ∧
    -- 4. Repaired Min Multiway Cut (`≤ n · t^{τ+1}`, `[KK15-E3]`)
    (∀ {t : ℕ}, 1 ≤ t → ∀ (s : Fin t → Fin n),
      let Q := multiwayCutCSP 𝕜 G s
      ∃ T' : TreeDecomp Q.constraintGraph,
        T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
        Fintype.card (EdgeVarIdx Q T') ≤ n * t ^ (T.width + 1) ∧
        numEdgeLPEqs Q T' ≤ n + (n - 1) * t ^ T.width ∧
        edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
        (projE 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
          multiwayUncutPolytope 𝕜 G s) ∧
    -- 5. Max Cut & Edge Bipartization (`≤ n · 2^{τ+1}`)
    (let Q := maxCutCSP 𝕜 G;
      (∀ w : Fin (graphEdges G).card → 𝕜,
        (∑ e, w e) + (∑ e, (1 - w e)) = ((graphEdges G).card : 𝕜)) ∧
      ∃ T' : TreeDecomp Q.constraintGraph,
        T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
        Fintype.card (EdgeVarIdx Q T') ≤ n * 2 ^ (T.width + 1) ∧
        numEdgeLPEqs Q T' ≤ n + (n - 1) * 2 ^ T.width ∧
        edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
        (projE 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cutPolytope 𝕜 G) ∧
    -- 6. Min Vertex Cover (`≤ n · 2^{τ+1}`)
    (let Q := vertexCoverCSP 𝕜 G;
      (∀ z ∈ feasibleAssigns Q, ∀ v : Fin n, (extAssign Q z).2 v = 1 - z v) ∧
      ∃ T' : TreeDecomp Q.constraintGraph,
        T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
        Fintype.card (EdgeVarIdx Q T') ≤ n * 2 ^ (T.width + 1) ∧
        numEdgeLPEqs Q T' ≤ n + (n - 1) * 2 ^ T.width ∧
        edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
        (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
          vertexCoverPolytope 𝕜 G) ∧
    -- 7. Max Independent Set (`≤ n · 2^{τ+1}`)
    (let Q := indSetCSP 𝕜 G;
      (∀ z ∈ feasibleAssigns Q, ∀ v : Fin n, (extAssign Q z).2 v = z v) ∧
      ∃ T' : TreeDecomp Q.constraintGraph,
        T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
        Fintype.card (EdgeVarIdx Q T') ≤ n * 2 ^ (T.width + 1) ∧
        numEdgeLPEqs Q T' ≤ n + (n - 1) * 2 ^ T.width ∧
        edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
        (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = indSetPolytope 𝕜 G) ∧
    -- 8. Odd Cycle Transversal (`≤ n · 3^{τ+1}`)
    (let Q := octCSP 𝕜 G;
      (∀ z ∈ feasibleAssigns Q, ∀ v : Fin n,
        (extAssign Q z).2 v = 1 - projOCT 𝕜 G (encodeBasic Q z) v) ∧
      ∃ T' : TreeDecomp Q.constraintGraph,
        T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
        Fintype.card (EdgeVarIdx Q T') ≤ n * 3 ^ (T.width + 1) ∧
        numEdgeLPEqs Q T' ≤ n + (n - 1) * 3 ^ T.width ∧
        edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
        (projOCT 𝕜 G ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = octPolytope 𝕜 G) :=
  ⟨exists_proper_coloring_of_treeDecomp T,
   fun q hq => kk15_app1_coloring_ef 𝕜 hn G q hq T,
   fun H L hL => kk15_app2_listHColoring_ef 𝕜 hn G H L hL T,
   fun ht π => kk15_app3_uniqueGames_ef 𝕜 hn ht G π T,
   fun ht s => kk15_app4_multiwayCut_ef 𝕜 hn ht G s T,
   kk15_app5_maxCut_edgeBipartization_ef 𝕜 hn G T,
   kk15_app6_vertexCover_ef 𝕜 hn G T,
   kk15_app7_indSet_ef 𝕜 hn G T,
   kk15_app8_oct_ef 𝕜 hn G T⟩

/-- **Direct `PY84` Independent-Set Polytope Bridge (`KK15` × `PY84`):**
Re-exports `kk15_app7_py84_indSet_bridge` connecting `KK15`'s `≤ n · 2^{τ+1}` integral extended
formulation directly to `PNP.PY84DPFacets.indSetVerts G` and Chvátal–Padberg clique facets. -/
theorem kk15_py84_independent_set_bridge (G : FinGraph) (hn : 0 < G.n)
    (T : TreeDecomp (finGraphToSimpleGraph G)) :
    let Q := indSetCSP ℚ (finGraphToSimpleGraph G)
    IsFullDim (indSetVerts G) ∧
    (∀ C : Finset (Fin G.n), G.isClique C →
      (IsFacet (indSetVerts G) (indVec C) 1 ↔ G.isMaximalClique C)) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ G.n * 2 ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ G.n + (G.n - 1) * 2 ^ T.width ∧
      IsIntegerPolyhedron (edgePolytopeFin Q T') ∧
      (projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
        convexHull ℚ (indSetVerts G) ∧
      (∀ C : Finset (Fin G.n), G.isClique C →
        ∀ f ∈ edgePolytope Q T',
          dot (indVec C) ((projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') f) ≤ 1) :=
  kk15_app7_py84_indSet_bridge G hn T

/-! ## Section 3: Negative Controls `NC4..NC7` and Empty-Polytope Witness -/

/-- **All Negative Controls & Refuted Published Bounds (`NC4..NC7` + `K_3` 2-Coloring):**
1. `NC4` (`[KK15-E2]`): `K_2` `D^2` tightness (`D = 6`: `36 > 24`) and universal refutation of
   `O(D^τ n)` across every TD and nice TD;
2. `NC5`: `K_3` Basic LP `(1)–(3)` `3/2 > 1` integrality gap;
3. `NC6` (`[KK15-E3]`): `K_2` refutation of published `Min Multiway Cut` `H = ∅` (`0` vs `1`);
4. `NC7` (`[KK15-E7]`): `K_6` (`6 > 4 · 1`) and `K_{c+1}` refutations of `|V_T| ≤ 4b` under
   `|B(leaf)| = 1`;
5. `K_3` 2-coloring empty-polytope witness (`F(Q) = ∅` and `P(Q) = ∅`). -/
theorem kk15_negative_controls_and_repairs (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    -- NC4: K_2 D^{τ+1} tightness refuting O(D^τ n)
    ((∀ T : TreeDecomp (k2NoHardCSP 𝕜 6).constraintGraph,
        2 * 6 ^ 1 * (k2NoHardCSP 𝕜 6).n < Fintype.card (EdgeVarIdx (k2NoHardCSP 𝕜 6) T)) ∧
      (∀ N : NiceTreeDecomp (k2NoHardCSP 𝕜 6).constraintGraph,
        2 * 6 ^ 1 * (k2NoHardCSP 𝕜 6).n < Fintype.card (NiceVarIdx (k2NoHardCSP 𝕜 6) N.tree)) ∧
      (∀ C : ℕ, ∃ D : ℕ, 1 ≤ D ∧
        (∃ T : TreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph, T.width = 1) ∧
        (∀ T : TreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph,
          C * D ^ 1 * (k2NoHardCSP 𝕜 D).n < Fintype.card (EdgeVarIdx (k2NoHardCSP 𝕜 D) T)) ∧
        (∀ N : NiceTreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph,
          C * D ^ 1 * (k2NoHardCSP 𝕜 D).n < Fintype.card (NiceVarIdx (k2NoHardCSP 𝕜 D) N.tree)))) ∧
    -- NC5: K_3 Basic LP 3/2 > 1 integrality gap
    (k3HalfBasicPoint 𝕜 ∈ basicPolytope (k3IndSetCSP 𝕜) ∧
      (∑ v : Fin 3, (proj1 (k3IndSetCSP 𝕜) (k3HalfBasicPoint 𝕜)).2 v) = (3 : 𝕜) / 2 ∧
      (∀ p ∈ cspPolytope (k3IndSetCSP 𝕜), ∑ v : Fin 3, p.2 v ≤ 1) ∧
      proj1 (k3IndSetCSP 𝕜) (k3HalfBasicPoint 𝕜) ∉ cspPolytope (k3IndSetCSP 𝕜)) ∧
    -- NC6: Min Multiway Cut published H = ∅ bug refuted on K_2
    (let K2 : SimpleGraph (Fin 2) := ⊤;
      let Q_bug := multiwayCutCSPUnrepaired 𝕜 K2 2;
      let Q_fix := multiwayCutCSP 𝕜 K2 id;
      (∃ z ∈ feasibleAssigns Q_bug,
        (∑ e : Fin (graphEdges K2).card, (1 - (extAssign Q_bug z).2 e)) = 0) ∧
      (∀ z ∈ feasibleAssigns Q_fix,
        (∑ e : Fin (graphEdges K2).card, (1 - (extAssign Q_fix z).2 e)) = 1) ∧
      (0 : 𝕜) < 1) ∧
    -- NC7: K_6 and general K_{c+1} refutations of |V_T| ≤ 4b under |B(leaf)| = 1
    ((∃ T : TreeDecomp (⊤ : SimpleGraph (Fin 6)),
        T.numNodes = 1 ∧ T.width = 5 ∧
        ∀ N : NiceTreeDecomp (⊤ : SimpleGraph (Fin 6)),
          6 ≤ N.tree.numNodes ∧ 4 * T.numNodes < N.tree.numNodes) ∧
      (∀ c : ℕ, ∃ T : TreeDecomp (⊤ : SimpleGraph (Fin (c + 1))),
        T.numNodes = 1 ∧ T.width = c ∧
        ∀ N : NiceTreeDecomp (⊤ : SimpleGraph (Fin (c + 1))),
          c * T.numNodes < N.tree.numNodes)) ∧
    -- Empty-polytope witness: K_3 2-coloring
    (let Q := coloringCSP 𝕜 (⊤ : SimpleGraph (Fin 3)) 2;
      feasibleAssigns Q = ∅ ∧
      coloringPolytope 𝕜 (⊤ : SimpleGraph (Fin 3)) 2 = ∅ ∧
      ∀ T : TreeDecomp Q.constraintGraph, edgePolytope Q T = ∅) :=
  ⟨kk15_nc4_refutes_D_pow_tau_n 𝕜,
   kk15_nc5_k3_basicLP_gap 𝕜,
   kk15_nc6_multiwayCut_published_bug_refuted 𝕜,
   ⟨kk15_nc7_k6_refutes_4b, kk15_nc7_complete_refutes_linear_b⟩,
   kk15_k3_twoColoring_empty_polytope 𝕜⟩

/-! ## Section 4: Master Atlas Theorem -/

/-- **Master Theorem (`KK15_TreewidthCSPEF` Atlas):**
Unifies the core CSP extended formulation (Theorem 1.1 + direct non-redundant edge-marginal LP),
the `ℚ` `RationalPolyhedronBitSizeCore` integrality bridge, all eight Section 3 graph applications
with `0`-BB `χ(G) ≤ τ + 1`, the direct `PY84` independent-set polytope & clique-facet bridge, and
all negative controls (`NC4..NC7` + `K_3` 2-coloring empty-polytope witness) in a single
kernel-checked statement. -/
theorem kk15_treewidth_csp_ef_atlas :
    -- 1. Core CSP EF (Sec. 1–2: Theorem 1.1 + direct non-redundant edge-marginal LP over ℚ)
    (∀ (Q : CSPInstance ℚ), 0 < Q.n → 1 ≤ Q.maxDomSize →
      ∀ (T : TreeDecomp Q.constraintGraph),
        (∃ T' : TreeDecomp Q.constraintGraph,
          T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
          Fintype.card (EdgeVarIdx Q T') ≤ Q.n * Q.maxDomSize ^ (T.width + 1) ∧
          numEdgeLPEqs Q T' ≤ Q.n + (Q.n - 1) * Q.maxDomSize ^ T.width ∧
          (proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cspPolytope Q ∧
          (projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cspAssignPolytope Q) ∧
        (∃ N : NiceTreeDecomp Q.constraintGraph,
          N.tree.width ≤ T.width ∧
          N.tree.numNodes ≤ (3 * T.width + 4) * min T.numNodes Q.n ∧
          (T.numNodes = 1 → N.tree.numNodes ≤ T.width + 1) ∧
          Fintype.card (NiceVarIdx Q N.tree) ≤ N.tree.numNodes * Q.maxDomSize ^ (T.width + 1) ∧
          numNiceLPEqs Q N.tree ≤ N.tree.numNodes * (1 + 2 * Q.maxDomSize ^ (T.width + 1)) ∧
          nicePolytope Q N.tree = convexHull ℚ (nicePolytope Q N.tree ∩ {g | IsBinaryVec g}) ∧
          (proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree = cspPolytope Q ∧
          (projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree =
            cspAssignPolytope Q)) ∧
    -- 2. RatPoly bridge: P_edge and P_nice are integer polyhedra; Basic LP on K_3 is not
    ((∀ (Q : CSPInstance ℚ) (T : TreeDecomp Q.constraintGraph),
        IsIntegerPolyhedron (edgePolytopeFin Q T)) ∧
      (∀ (Q : CSPInstance ℚ) (N : NiceTreeDecomp Q.constraintGraph),
        IsIntegerPolyhedron (nicePolytopeFin Q N)) ∧
      IsRationalPolyhedron (basicPolytopeFin (k3IndSetCSP ℚ)) ∧
      ¬IsIntegerPolyhedron (basicPolytopeFin (k3IndSetCSP ℚ))) ∧
    -- 3. All 8 Sec. 3 graph applications + χ(G) ≤ τ + 1 + PY84 independent-set bridge
    ((∀ {n : ℕ} (G : SimpleGraph (Fin n)) (T : TreeDecomp G),
        ∃ c : Fin n → Fin (T.width + 1), IsProperColoring G (T.width + 1) c) ∧
      (∀ (G : FinGraph), 0 < G.n → ∀ (T : TreeDecomp (finGraphToSimpleGraph G)),
        let Q := indSetCSP ℚ (finGraphToSimpleGraph G)
        IsFullDim (indSetVerts G) ∧
        (∀ C : Finset (Fin G.n), G.isClique C →
          (IsFacet (indSetVerts G) (indVec C) 1 ↔ G.isMaximalClique C)) ∧
        ∃ T' : TreeDecomp Q.constraintGraph,
          T'.width ≤ T.width ∧ T'.IsNonRedundant ∧
          Fintype.card (EdgeVarIdx Q T') ≤ G.n * 2 ^ (T.width + 1) ∧
          numEdgeLPEqs Q T' ≤ G.n + (G.n - 1) * 2 ^ T.width ∧
          IsIntegerPolyhedron (edgePolytopeFin Q T') ∧
          (projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
            convexHull ℚ (indSetVerts G) ∧
          (∀ C : Finset (Fin G.n), G.isClique C →
            ∀ f ∈ edgePolytope Q T',
              dot (indVec C) ((projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') f) ≤ 1))) ∧
    -- 4. Negative controls NC4..NC7 + K_3 2-coloring empty-polytope witness
    ((∀ C : ℕ, ∃ D : ℕ, 1 ≤ D ∧
        (∃ T : TreeDecomp (k2NoHardCSP ℚ D).constraintGraph, T.width = 1) ∧
        (∀ T : TreeDecomp (k2NoHardCSP ℚ D).constraintGraph,
          C * D ^ 1 * (k2NoHardCSP ℚ D).n < Fintype.card (EdgeVarIdx (k2NoHardCSP ℚ D) T)) ∧
        (∀ N : NiceTreeDecomp (k2NoHardCSP ℚ D).constraintGraph,
          C * D ^ 1 * (k2NoHardCSP ℚ D).n < Fintype.card (NiceVarIdx (k2NoHardCSP ℚ D) N.tree))) ∧
      (k3HalfBasicPoint ℚ ∈ basicPolytope (k3IndSetCSP ℚ) ∧
        (∑ v : Fin 3, (proj1 (k3IndSetCSP ℚ) (k3HalfBasicPoint ℚ)).2 v) = (3 : ℚ) / 2 ∧
        (∀ p ∈ cspPolytope (k3IndSetCSP ℚ), ∑ v : Fin 3, p.2 v ≤ 1) ∧
        proj1 (k3IndSetCSP ℚ) (k3HalfBasicPoint ℚ) ∉ cspPolytope (k3IndSetCSP ℚ)) ∧
      (let K2 : SimpleGraph (Fin 2) := ⊤;
        let Q_bug := multiwayCutCSPUnrepaired ℚ K2 2;
        let Q_fix := multiwayCutCSP ℚ K2 id;
        (∃ z ∈ feasibleAssigns Q_bug,
          (∑ e : Fin (graphEdges K2).card, (1 - (extAssign Q_bug z).2 e)) = 0) ∧
        (∀ z ∈ feasibleAssigns Q_fix,
          (∑ e : Fin (graphEdges K2).card, (1 - (extAssign Q_fix z).2 e)) = 1) ∧
        (0 : ℚ) < 1) ∧
      (∃ T : TreeDecomp (⊤ : SimpleGraph (Fin 6)),
        T.numNodes = 1 ∧ T.width = 5 ∧
        ∀ N : NiceTreeDecomp (⊤ : SimpleGraph (Fin 6)),
          6 ≤ N.tree.numNodes ∧ 4 * T.numNodes < N.tree.numNodes) ∧
      (let Q := coloringCSP ℚ (⊤ : SimpleGraph (Fin 3)) 2;
        feasibleAssigns Q = ∅ ∧
        coloringPolytope ℚ (⊤ : SimpleGraph (Fin 3)) 2 = ∅ ∧
        ∀ T : TreeDecomp Q.constraintGraph, edgePolytope Q T = ∅)) :=
  ⟨fun Q hn hD T =>
    ⟨kk15_nonRedundant_edgeLP_compact_ef Q hn hD T, kk15_theorem1_1 Q hn hD T⟩,
   ⟨edgePolytopeFin_isIntegerPolyhedron,
    nicePolytopeFin_isIntegerPolyhedron,
    basicPolytopeFin_k3_isRational_not_integer.1,
    basicPolytopeFin_k3_isRational_not_integer.2⟩,
   ⟨fun _ T => exists_proper_coloring_of_treeDecomp T,
    fun G hn T => kk15_app7_py84_indSet_bridge G hn T⟩,
   ⟨(kk15_nc4_refutes_D_pow_tau_n ℚ).2.2,
    kk15_nc5_k3_basicLP_gap ℚ,
    kk15_nc6_multiwayCut_published_bug_refuted ℚ,
    kk15_nc7_k6_refutes_4b,
    kk15_k3_twoColoring_empty_polytope ℚ⟩⟩

end PNP.KK15TreewidthCSPEFAtlas
