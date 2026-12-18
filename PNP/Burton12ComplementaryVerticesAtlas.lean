/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Burton12JoinTrieAndRankCore

/-!
# Complementary Vertices and Adjacency Testing in Polytopes (Burton 2012) Atlas

Self-contained zero-Mathlib-import synthesis atlas integrating all formal results from
Benjamin A. Burton, *"Complementary Vertices and Adjacency Testing in Polytopes"*
(*COCOON 2012*, LNCS 7434, pp. 507-518, `doi:10.1007/978-3-642-32241-9_43`; expanded
preprint `arXiv:1202.4045v2`, 2012) across the five verified core modules:

- **M1 (`PNP.Burton12SimplePolytopeIncidenceCore`):** rational polytope minimal descriptions,
  standard-form zero-set lattice (`Lemma 3.5`), simple/simplicial polytope incidence graphs,
  and complementarity characterization via face joins.
- **M2 (`PNP.Burton12ComplementaryGraphCore`):** complementary/almost-complementary pairing graph,
  `Theorem 2.1` (disjoint complementary vertex pairs on simple `d >= 2` polytopes),
  `Corollary 2.4` (simplicial dual disjoint facet pairs), `Theorem 2.6` and `Corollary 2.7`
  (`f = 2d` parity theorems), and boundary counterexamples `[Burton12-E1]` / `[Burton12-E2]`.
- **M2b (`PNP.Burton12PolytopeWitnessesCore`):** concrete geometric witness suite covering
  `Observation 2.5` (triangular bipyramid and triangular prism), `Observation 2.8` (`3`-cube and
  truncated cube), and the `5`-facet pentagon parity boundary `[Burton12-E3]`.
- **M3 (`PNP.Burton12JoinMapAlgorithmCore`):** affine equivalence invariants, `Lemma 3.2`,
  `Theorem 3.3` (unique join edge characterization), join-map algorithm foundations
  (`Corollary 3.7` and `Corollary 3.8`).
- **M3b (`PNP.Burton12JoinTrieAndRankCore`):** standard-form boundary controls `[Burton12-E4]`
  and `[Burton12-P2-3]`, `JoinTrie` (`Lemma 3.9`), exact `Rat` Gaussian elimination
  (`[Burton12-P2-2]`), and `Theorem 3.1` (`O(n^2 V + n V^2)` precomputation, `O(n V^2)` space,
  and `O(n)` vertex adjacency query).
-/

set_option autoImplicit false

namespace PNP.Burton12

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore

/-! ## Section 1: Complementary Vertex and Facet Parity Bundle -/

/-- Theoretical parity and disjoint-pair package (`Theorem 2.1`, `Corollary 2.4`, `Theorem 2.6`,
`Corollary 2.7` of Burton 2012). -/
structure Burton12TheoryAtlas : Prop where
  -- Theorem 2.1: any complementary pair on a simple polytope of dim >= 2 forces two disjoint pairs.
  thm2_1 :
    forall {n : Nat} {P : Set (Fin n -> Rat)},
      IsRationalPolyhedron P -> IsBounded P -> 1 < affDim P -> IsSimple P ->
      forall {u v : Fin n -> Rat}, Complementary P u v ->
      Exists fun u1 : Fin n -> Rat => Exists fun v1 : Fin n -> Rat =>
        Exists fun u2 : Fin n -> Rat => Exists fun v2 : Fin n -> Rat =>
          Complementary P u1 v1 /\ Complementary P u2 v2 /\
          Disjoint ({u1, v1} : Finset (Fin n -> Rat)) {u2, v2}
  -- Corollary 2.4: dual result for disjoint facets on a simplicial polytope of dim >= 2.
  cor2_4 :
    forall {n : Nat} {P : Set (Fin n -> Rat)},
      IsRationalPolyhedron P -> IsBounded P -> 1 < affDim P -> IsSimplicial P ->
      forall {F G : Set (Fin n -> Rat)}, DisjointFacets P F G ->
      Exists fun F1 : Set (Fin n -> Rat) => Exists fun G1 : Set (Fin n -> Rat) =>
        Exists fun F2 : Set (Fin n -> Rat) => Exists fun G2 : Set (Fin n -> Rat) =>
          DisjointFacets P F1 G1 /\ DisjointFacets P F2 G2 /\
          Not (F1 = F2) /\ Not (F1 = G2) /\ Not (G1 = F2) /\ Not (G1 = G2)
  -- Theorem 2.6: simple polytopes with 2d facets have an even number of disjoint complementary pairs.
  thm2_6 :
    forall {n : Nat} {P : Set (Fin n -> Rat)},
      IsRationalPolyhedron P -> P.Nonempty -> IsBounded P ->
      1 < affDim P -> IsSimple P ->
      forall {fs : Finset (Set (Fin n -> Rat))},
      (forall F, Membership.mem fs F <-> IsFacet P F) ->
      fs.card = 2 * affDim P ->
      letI : DecidablePred (fun s : Finset (Fin n -> Rat) =>
        s.card = 2 /\ forall u v, Membership.mem s u -> Membership.mem s v -> Not (u = v) ->
          Complementary P u v) := Classical.decPred _
      Exists fun pairs : Finset (Finset (Fin n -> Rat)) =>
        (forall s : Finset (Fin n -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin n -> Rat)) /\ Complementary P u v) /\
        Even pairs.card /\
        (forall s1 s2, Membership.mem pairs s1 -> Membership.mem pairs s2 ->
          Not (s1 = s2) -> Disjoint s1 s2)
  -- Corollary 2.7: dual parity and disjointness for simplicial polytopes with 2d vertices.
  cor2_7 :
    forall {n : Nat} {P : Set (Fin n -> Rat)},
      IsRationalPolyhedron P -> P.Nonempty -> IsBounded P ->
      1 < affDim P -> IsSimplicial P ->
      forall {vs : Finset (Fin n -> Rat)},
      (forall v, Membership.mem vs v <-> IsVertex P v) ->
      vs.card = 2 * affDim P ->
      Exists fun facetPairs : Finset (Finset (Set (Fin n -> Rat))) =>
        (forall s : Finset (Set (Fin n -> Rat)), Membership.mem facetPairs s <->
          s.card = 2 /\ Exists fun F => Exists fun G =>
            Not (F = G) /\ s = ({F, G} : Finset (Set (Fin n -> Rat))) /\
            DisjointFacets P F G) /\
        Even facetPairs.card /\
        (forall s1 s2, Membership.mem facetPairs s1 -> Membership.mem facetPairs s2 ->
          Not (s1 = s2) -> Disjoint s1 s2)

/-- Verified instance of `Burton12TheoryAtlas` backed by M2 theorems. -/
theorem burton12_theory_atlas : Burton12TheoryAtlas where
  thm2_1 := @thm2_1_simple_complementary_disjoint
  cor2_4 := @cor2_4_simplicial_disjoint_facets
  thm2_6 := @thm2_6_simple_2d_facets_even
  cor2_7 := @cor2_7_simplicial_2d_vertices_even

/-! ## Section 2: Zero-Set Algebra, Join Characterization, Trie, Rank & Theorem 3.1 -/

/-- Algorithmic and structural join-map bundle (`Lemma 3.2`, `Theorem 3.3`, `Lemma 3.5`,
`Corollary 3.7`, `Corollary 3.8`, `Lemma 3.9`, `[Burton12-P2-2]`, and `Theorem 3.1`). -/
structure Burton12JoinAlgorithmAtlas : Prop where
  -- Lemma 3.5: standard-form zero-set antitone isomorphism and join-to-intersection formula.
  lem3_5 :
    forall {p n : Nat} (S : StdSys p n) {F G : Set (Fin n -> Rat)},
      IsFace S.poly F -> IsFace S.poly G -> F.Nonempty -> G.Nonempty ->
      (Set.Subset F G <-> zeroSet G <= zeroSet F) /\
      (F = G <-> zeroSet F = zeroSet G) /\
      (zeroSet (faceJoin S.poly F G) = Inter.inter (zeroSet F) (zeroSet G))
  -- Standard-form complementarity equivalence using Z(P) rather than empty intersection.
  zeroSet_join_poly_iff :
    forall {p n : Nat} (S : StdPolytope p n) {u v : Fin n -> Rat},
      IsVertex S.sys.poly u -> IsVertex S.sys.poly v ->
      (faceJoin S.sys.poly {u} {v} = S.sys.poly <->
        Inter.inter (zeroSet {u}) (zeroSet {v}) = zeroSet S.sys.poly)
  -- Lemma 3.2: complementarity is equivalent to the join being the whole polytope.
  lem3_2 :
    forall {n : Nat} {P : Set (Fin n -> Rat)},
      IsRationalPolyhedron P -> IsBounded P ->
      forall {u v : Fin n -> Rat},
      IsVertex P u -> IsVertex P v -> Not (u = v) ->
      (Complementary P u v <-> faceJoin P {u} {v} = P)
  -- Theorem 3.3: edges yield unique vertex join pairs, with converse on simple polytopes.
  thm3_3 :
    forall {n : Nat} {P F : Set (Fin n -> Rat)},
      IsRationalPolyhedron P -> IsBounded P -> IsFace P F ->
      (IsEdge P F ->
        Exists fun u : Fin n -> Rat => Exists fun v : Fin n -> Rat =>
          Not (u = v) /\ IsVertex P u /\ IsVertex P v /\ faceJoin P {u} {v} = F /\
          (forall x y : Fin n -> Rat, Not (x = y) -> IsVertex P x -> IsVertex P y ->
            faceJoin P {x} {y} = F -> (x = u /\ y = v) \/ (x = v /\ y = u))) /\
      (IsSimple P ->
        (Exists fun u : Fin n -> Rat => Exists fun v : Fin n -> Rat =>
          Not (u = v) /\ IsVertex P u /\ IsVertex P v /\ faceJoin P {u} {v} = F /\
          (forall x y : Fin n -> Rat, Not (x = y) -> IsVertex P x -> IsVertex P y ->
            faceJoin P {x} {y} = F -> (x = u /\ y = v) \/ (x = v /\ y = u))) ->
        IsEdge P F)
  -- Corollary 3.7: join-map characterization of vertex adjacency.
  cor3_7 :
    forall {p n : Nat} (P : StdPolytope p n) {u v : Fin n -> Rat},
      IsVertex P.sys.poly u -> IsVertex P.sys.poly v ->
      (IsAdjacent P.sys.poly u v ->
        Not (u = v) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) = 1) /\
      (IsSimple P.sys.poly ->
        Not (u = v) -> joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) = 1 ->
        IsAdjacent P.sys.poly u v)
  -- Corollary 3.8: degree characterization of simplicity via join-map counts.
  cor3_8 :
    forall {p n : Nat} (P : StdPolytope p n),
      IsSimple P.sys.poly <->
        forall u : Fin n -> Rat, IsVertex P.sys.poly u ->
          let verts := (finite_vertices P.sys.toLinSys).choose
          letI : DecidablePred (fun w => Not (w = u) /\
            joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1) := Classical.decPred _
          (verts.filter (fun w => Not (w = u) /\
            joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1)).card = affDim P.sys.poly
  -- Lemma 3.9: JoinTrie exactness with O(n V^2) nodes/build steps and O(n) lookup.
  lem3_9 :
    forall {p n : Nat} (P : StdPolytope p n) (vertsList : List (Fin n -> Rat)),
      vertsList.Nodup ->
      (forall v : Fin n -> Rat, Membership.mem vertsList v <-> IsVertex P.sys.poly v) ->
      let res := trieBuild vertsList
      let V := vertsList.length
      WellFormedTrie n res.1 /\
      res.1.nodes <= (V * (V - 1) / 2) * (n + 1) /\
      res.2 <= (V * (V - 1) / 2) * (2 * n + 1) /\
      (forall q : List Bool, res.1.lookupSteps q <= q.length + 1) /\
      (forall S : Finset (Fin n),
        res.1.lookup (finsetMask n S) = joinMap P S /\
        res.1.lookupSteps (finsetMask n S) <= n + 1)
  -- Stage (ii): exact Rat Gaussian elimination rank equals affDim P.sys.poly in O(n^2 V) steps.
  gaussRank_spec :
    forall {p n : Nat} (P : StdPolytope p n) (vertsList : List (Fin n -> Rat)),
      (forall v : Fin n -> Rat, Membership.mem vertsList v <-> IsVertex P.sys.poly v) ->
      let res := gaussRank vertsList
      res.1 = affDim P.sys.poly /\
      (diffRows vertsList).length * n <= n * vertsList.length /\
      res.2 <= 4 * n ^ 2 * vertsList.length
  -- Theorem 3.1: full precomputation and O(n) adjacency query algorithm.
  thm3_1 :
    forall {p n : Nat} (P : StdPolytope p n) (vertsList : List (Fin n -> Rat)),
      vertsList.Nodup ->
      (forall v : Fin n -> Rat, Membership.mem vertsList v <-> IsVertex P.sys.poly v) ->
      let pre := precompAdjacency vertsList
      let V := vertsList.length
      pre.dim = affDim P.sys.poly /\
      (pre.simple = true <-> IsSimple P.sys.poly) /\
      pre.trieNodes <= (V * (V - 1) / 2) * (n + 1) /\
      pre.matrixEntries <= n * V /\
      pre.precompSteps <= 4 * n ^ 2 * V + 6 * (n + 1) * V ^ 2 /\
      (forall u v : Fin n -> Rat,
        IsVertex P.sys.poly u -> IsVertex P.sys.poly v ->
        let q := queryAdjacency pre u v
        q.2 <= 3 * n + 3 /\
        (IsSimple P.sys.poly ->
          (q.1 = some true <-> IsAdjacent P.sys.poly u v) /\
          (q.1 = some false <-> Not (IsAdjacent P.sys.poly u v))) /\
        (q.1 = some true -> IsAdjacent P.sys.poly u v) /\
        (q.1 = some false -> Not (IsAdjacent P.sys.poly u v)) /\
        (q.1 = none -> Not (IsSimple P.sys.poly)))

/-- Verified instance of `Burton12JoinAlgorithmAtlas` backed by M1, M3, and M3b theorems. -/
theorem burton12_join_algorithm_atlas : Burton12JoinAlgorithmAtlas where
  lem3_5 := @lemma3_5_zeroSet
  zeroSet_join_poly_iff := @zeroSet_join_eq_poly_iff
  lem3_2 := @lem3_2_complementary_iff_faceJoin_eq_poly
  thm3_3 := @thm3_3_edge_iff_unique_join
  cor3_7 := @cor3_7_adj_joinMap
  cor3_8 := @cor3_8_join_simple
  lem3_9 := @lem3_9_joinTrie
  gaussRank_spec := @gaussRank_eq_affDim
  thm3_1 := @thm3_1_precomp_and_query

/-! ## Section 3: Concrete Witness Suite and Boundary Guards -/

/-- Non-vacuity and sharpness boundary-guard bundle covering `Observation 2.5`,
`Observation 2.8`, and boundary guards `[Burton12-E1]`..`[Burton12-E4]` and `[Burton12-P2-3]`. -/
structure Burton12BoundaryGuardsAtlas : Prop where
  -- Observation 2.5 (primal): triangular bipyramid (non-simple, unique complementary non-adjacent).
  obs2_5_bipyramid :
    Exists fun P : Set (Fin 3 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      1 < affDim P /\ Not (IsSimple P) /\
      (Exists fun fs : Finset (Set (Fin 3 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 6) /\
      (Exists fun vs : Finset (Fin 3 -> Rat) =>
        (forall v, Membership.mem vs v <-> IsVertex P v) /\ vs.card = 5) /\
      (Exists fun t : Fin 3 -> Rat => Exists fun b : Fin 3 -> Rat =>
        Complementary P t b /\ Not (IsAdjacent P t b) /\
        (forall pairs : Finset (Finset (Fin 3 -> Rat)),
          (forall s : Finset (Fin 3 -> Rat), Membership.mem pairs s <->
            s.card = 2 /\ Exists fun u => Exists fun v =>
              Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
          pairs = ({({t, b} : Finset (Fin 3 -> Rat))} : Finset (Finset (Fin 3 -> Rat))) /\
          pairs.card = 1 /\ Not (Even pairs.card))) /\
      Not (Exists fun u1 : Fin 3 -> Rat => Exists fun v1 : Fin 3 -> Rat =>
        Exists fun u2 : Fin 3 -> Rat => Exists fun v2 : Fin 3 -> Rat =>
          Complementary P u1 v1 /\ Complementary P u2 v2 /\
          Disjoint ({u1, v1} : Finset (Fin 3 -> Rat)) {u2, v2})
  -- Observation 2.5 (dual): triangular prism (non-simplicial, unique disjoint facet pair).
  obs2_5_prism :
    Exists fun P : Set (Fin 3 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      1 < affDim P /\ Not (IsSimplicial P) /\
      (Exists fun fs : Finset (Set (Fin 3 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 5) /\
      (Exists fun vs : Finset (Fin 3 -> Rat) =>
        (forall v, Membership.mem vs v <-> IsVertex P v) /\ vs.card = 6) /\
      (Exists fun F : Set (Fin 3 -> Rat) => Exists fun G : Set (Fin 3 -> Rat) =>
        DisjointFacets P F G /\
        (forall facetPairs : Finset (Finset (Set (Fin 3 -> Rat))),
          (forall s : Finset (Set (Fin 3 -> Rat)), Membership.mem facetPairs s <->
            s.card = 2 /\ Exists fun A => Exists fun B =>
              Not (A = B) /\ s = ({A, B} : Finset (Set (Fin 3 -> Rat))) /\
              DisjointFacets P A B) ->
          facetPairs = ({({F, G} : Finset (Set (Fin 3 -> Rat)))} :
            Finset (Finset (Set (Fin 3 -> Rat)))) /\
          facetPairs.card = 1 /\ Not (Even facetPairs.card))) /\
      Not (Exists fun F1 : Set (Fin 3 -> Rat) => Exists fun G1 : Set (Fin 3 -> Rat) =>
        Exists fun F2 : Set (Fin 3 -> Rat) => Exists fun G2 : Set (Fin 3 -> Rat) =>
          DisjointFacets P F1 G1 /\ DisjointFacets P F2 G2 /\
          Not (F1 = F2) /\ Not (F1 = G2) /\ Not (G1 = F2) /\ Not (G1 = G2))
  -- Observation 2.8 (positive): 3-cube has 6 = 2d facets and 4 disjoint complementary pairs.
  obs2_8_cube :
    Exists fun P : Set (Fin 3 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      affDim P = 3 /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 3 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 2 * affDim P) /\
      (Exists fun vs : Finset (Fin 3 -> Rat) =>
        (forall v, Membership.mem vs v <-> IsVertex P v) /\ vs.card = 8) /\
      (forall pairs : Finset (Finset (Fin 3 -> Rat)),
        (forall s : Finset (Fin 3 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 4 /\ Even pairs.card /\
        forall s1 s2, Membership.mem pairs s1 -> Membership.mem pairs s2 ->
          Not (s1 = s2) -> Disjoint s1 s2)
  -- Observation 2.8 (sharpness): truncated 3-cube has 7 facets and 9 non-disjoint pairs.
  obs2_8_truncated_cube :
    Exists fun P : Set (Fin 3 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      1 < affDim P /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 3 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 7) /\
      (Exists fun vs : Finset (Fin 3 -> Rat) =>
        (forall v, Membership.mem vs v <-> IsVertex P v) /\ vs.card = 10) /\
      (forall pairs : Finset (Finset (Fin 3 -> Rat)),
        (forall s : Finset (Fin 3 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 9 /\ Not (Even pairs.card)) /\
      Not (forall s1 s2 : Finset (Fin 3 -> Rat),
        (s1.card = 2 /\ Exists fun u => Exists fun v =>
          Not (u = v) /\ s1 = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
        (s2.card = 2 /\ Exists fun u => Exists fun v =>
          Not (u = v) /\ s2 = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
        Not (s1 = s2) -> Disjoint s1 s2)
  -- Guard E1: dimension 1 sharpness (1-simplex has 2d = 2 facets but unique complementary pair).
  e1_d1_sharpness :
    Exists fun P : Set (Fin 1 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\ affDim P = 1 /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 1 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 2 * affDim P) /\
      (Exists fun u : Fin 1 -> Rat => Exists fun v : Fin 1 -> Rat => Complementary P u v) /\
      (forall pairs : Finset (Finset (Fin 1 -> Rat)),
        (forall s : Finset (Fin 1 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 1 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 1 /\ Not (Even pairs.card)) /\
      Not (Exists fun u1 : Fin 1 -> Rat => Exists fun v1 : Fin 1 -> Rat =>
        Exists fun u2 : Fin 1 -> Rat => Exists fun v2 : Fin 1 -> Rat =>
          Complementary P u1 v1 /\ Complementary P u2 v2 /\
          Disjoint ({u1, v1} : Finset (Fin 1 -> Rat)) {u2, v2})
  -- Guard E2: unbounded 2D simple polyhedron with 2d = 4 facets and 1 complementary pair.
  e2_unbounded_2d_ce :
    Exists fun P : Set (Fin 2 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ Not (IsBounded P) /\
      1 < affDim P /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 2 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 2 * affDim P) /\
      (Exists fun A : Fin 2 -> Rat => Exists fun C : Fin 2 -> Rat =>
        Complementary P A C /\ Not (IsAdjacent P A C) /\ faceJoin P {A} {C} = P /\
        (forall u v : Fin 2 -> Rat, Complementary P u v ->
          (u = A /\ v = C) \/ (u = C /\ v = A)) /\
        (forall u v : Fin 2 -> Rat, IsVertex P u -> IsVertex P v -> Not (u = v) ->
          faceJoin P {u} {v} = P -> (u = A /\ v = C) \/ (u = C /\ v = A))) /\
      (forall pairs : Finset (Finset (Fin 2 -> Rat)),
        (forall s : Finset (Fin 2 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 2 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 1 /\ Not (Even pairs.card)) /\
      Not (Exists fun u1 : Fin 2 -> Rat => Exists fun v1 : Fin 2 -> Rat =>
        Exists fun u2 : Fin 2 -> Rat => Exists fun v2 : Fin 2 -> Rat =>
          Complementary P u1 v1 /\ Complementary P u2 v2 /\
          Disjoint ({u1, v1} : Finset (Fin 2 -> Rat)) {u2, v2})
  -- Guard E3: regular pentagon (2D, 5 facets != 2d) shows odd parity and degree-3 Gamma node.
  e3_pentagon_d2_guard :
    Exists fun P : Set (Fin 2 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      affDim P = 2 /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 2 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 5) /\
      (forall pairs : Finset (Finset (Fin 2 -> Rat)),
        (forall s : Finset (Fin 2 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 2 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 5 /\ Not (Even pairs.card)) /\
      (Exists fun Q : Polytope 2 => Q.sys.poly = P /\
        Exists fun hd : 1 < affDim Q.sys.poly => Exists fun hsimp : IsSimple Q.sys.poly =>
          let G := simplePolytopeIncidence Q hd hsimp
          Exists fun u0 : G.Node => Exists fun u1 : G.Node =>
            Exists fun u2 : G.Node => Exists fun u3 : G.Node =>
              G.adj u0 u1 /\
              (Exists fun nuB : GammaNode G => nuB.isTypeB /\ nuB.1 = ({u0, u1} : Finset G.Node) /\
                Exists fun mu1 : GammaNode G => Exists fun mu2 : GammaNode G =>
                  Not (mu1 = mu2) /\ GammaAdj G nuB mu1 /\ GammaAdj G nuB mu2) /\
              (Exists fun nuA1 : GammaNode G => Exists fun nuA2 : GammaNode G =>
                nuA1.isTypeA /\ nuA2.isTypeA /\
                nuA1.1 = ({u0, u2} : Finset G.Node) /\ nuA2.1 = ({u0, u3} : Finset G.Node) /\
                GammaAdj G nuA1 nuA2 /\ Not (Disjoint nuA1.1 nuA2.1)))
  -- Guard E4: standard-form bipyramid shows joinMap = 1 without simplicity fails adjacency.
  e4_nonsimple_cor3_7_guard :
    Exists fun P : StdPolytope 6 9 =>
      affDim P.sys.poly = 3 /\ Not (IsSimple P.sys.poly) /\
      zeroSet P.sys.poly = EmptyCollection.emptyCollection /\
      (Exists fun t : Fin 9 -> Rat => Exists fun b : Fin 9 -> Rat =>
        IsVertex P.sys.poly t /\ IsVertex P.sys.poly b /\ Not (t = b) /\
        Inter.inter (zeroSet {t}) (zeroSet {b}) = EmptyCollection.emptyCollection /\
        joinMap P (Inter.inter (zeroSet {t}) (zeroSet {b})) = 1 /\
        Not (IsAdjacent P.sys.poly t b)) /\
      (Exists fun v0 : Fin 9 -> Rat =>
        IsVertex P.sys.poly v0 /\
        let verts := (finite_vertices P.sys.toLinSys).choose
        letI : DecidablePred (fun w => Not (w = v0) /\
          joinMap P (Inter.inter (zeroSet {v0}) (zeroSet {w})) = 1) := Classical.decPred _
        (verts.filter (fun w => Not (w = v0) /\
          joinMap P (Inter.inter (zeroSet {v0}) (zeroSet {w})) = 1)).card = 4 /\
        Not ((verts.filter (fun w => Not (w = v0) /\
          joinMap P (Inter.inter (zeroSet {v0}) (zeroSet {w})) = 1)).card = affDim P.sys.poly))
  -- Guard P2-3: implicit-equality zero set Z(P) = {6, 7} != empty vs naive empty-intersection.
  p2_3_implicit_zero_set :
    Exists fun P : StdPolytope 5 9 =>
      affDim P.sys.poly = 3 /\ IsSimple P.sys.poly /\
      zeroSet P.sys.poly = ({6, 7} : Finset (Fin 9)) /\
      Not (zeroSet P.sys.poly = EmptyCollection.emptyCollection) /\
      (forall pairs : Finset (Finset (Fin 9 -> Rat)),
        (forall s : Finset (Fin 9 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 9 -> Rat)) /\
            IsVertex P.sys.poly u /\ IsVertex P.sys.poly v /\
            Inter.inter (zeroSet {u}) (zeroSet {v}) = zeroSet P.sys.poly) ->
        pairs.card = 4) /\
      (forall naivePairs : Finset (Finset (Fin 9 -> Rat)),
        (forall s : Finset (Fin 9 -> Rat), Membership.mem naivePairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 9 -> Rat)) /\
            IsVertex P.sys.poly u /\ IsVertex P.sys.poly v /\
            Inter.inter (zeroSet {u}) (zeroSet {v}) = EmptyCollection.emptyCollection) ->
        naivePairs.card = 0) /\
      (forall u v : Fin 9 -> Rat, IsVertex P.sys.poly u -> IsVertex P.sys.poly v ->
        (IsAdjacent P.sys.poly u v <->
          Not (u = v) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) = 1))

/-- Verified instance of `Burton12BoundaryGuardsAtlas` backed by M2, M2b, and M3b guards. -/
theorem burton12_boundary_guards_atlas : Burton12BoundaryGuardsAtlas where
  obs2_5_bipyramid := obs2_5_triangular_bipyramid
  obs2_5_prism := obs2_5_triangular_prism
  obs2_8_cube := obs2_8_cube_even
  obs2_8_truncated_cube := obs2_8_truncated_cube_odd
  e1_d1_sharpness := burton12_e1_d1_sharpness
  e2_unbounded_2d_ce := burton12_e2_unbounded_2d_ce
  e3_pentagon_d2_guard := burton12_e3_pentagon_d2_guard
  e4_nonsimple_cor3_7_guard := burton12_e4_nonsimple_cor3_7_guard
  p2_3_implicit_zero_set := burton12_p2_3_implicit_zero_set

/-! ## Section 4: Master Atlas Package -/

/-- Complete formal package of Burton (2012), uniting combinatorial parity/disjointness
results (`Section 1`), standard-form join-map theory and `O(n^2 V + n V^2)` / `O(n)`
adjacency testing (`Section 2`), and concrete geometric witness guards (`Section 3`). -/
structure Burton12ComplementaryVerticesAtlas : Prop where
  -- Combinatorial parity and disjoint-pair theorems (`Theorem 2.1`, `Cor 2.4`, `Thm 2.6`, `Cor 2.7`).
  theory : Burton12TheoryAtlas
  -- Join-map characterization, trie data structure, exact Gaussian rank, and `Theorem 3.1`.
  algorithm : Burton12JoinAlgorithmAtlas
  -- Non-vacuity witnesses (`Obs 2.5`, `Obs 2.8`) and sharpness guards (`E1`-`E4`, `P2-3`).
  guards : Burton12BoundaryGuardsAtlas

/-- Master theorem witnessing the complete formalized Burton (2012) theory, algorithmic
complexity guarantees, and sharpness/non-vacuity guards. -/
theorem burton12_complementary_vertices_adjacency_atlas :
    Burton12ComplementaryVerticesAtlas where
  theory := burton12_theory_atlas
  algorithm := burton12_join_algorithm_atlas
  guards := burton12_boundary_guards_atlas

end PNP.Burton12
