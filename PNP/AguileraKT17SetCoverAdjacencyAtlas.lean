/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AguileraKT17SetCoverPolyhedronCore
import PNP.AguileraKT17JointSatSufficiencyCore
import PNP.AguileraKT17RowCircularAdjacencyCore
import PNP.AguileraKT17CoreIdealCore
import PNP.AguileraKT17MinimallyNonidealTheorem

/-!
# Vertex Adjacencies in the Set-Covering Polyhedron: Complete Atlas

This standalone atlas unifies the complete formalization of Nestor E. Aguilera, Ricardo D. Katz,
and Paola B. Tolomei, *"Vertex adjacencies in the Set-Covering polyhedron"* (*Discrete Applied
Mathematics* 218:40-56, 2017; `doi:10.1016/j.dam.2016.10.024`, `arXiv:1406.6015v3`) together with
its Addendum (*Discrete Applied Mathematics* 242:125-130, 2018;
`doi:10.1016/j.dam.2017.12.034`, `arXiv:1710.02491v2`), bundling every theorem, proposition,
lemma, corollary, remark, concrete example, repaired invariant, and negative control across the
five upstream modules with zero direct `Mathlib` imports:

1. **Polyhedron Core and Addendum Truncation (`PNP.AguileraKT17SetCoverPolyhedronCore`):**
   - Basic Set-Covering polyhedra `Q(A)`, `Q^*(A)`, `QBar(A)`, `QStarBar(A)`, Remark 2.4,
     Proposition 2.5 / Addendum Proposition 2.2 adjacency equivalences, and Proposition 2.6.
   - Complete Addendum (Lemma 2.1, Lemma 3.1, Theorem 3.2, Corollaries 3.3, 3.5, 3.6, 3.8,
     Theorem 3.7, Claim 1.1 `QStarBar(A)` adjacency invariance, and the `C_3^2` Eq. (1.5)
     separation between `QBar(C_3^2)` and `Q(C_3^2)`).
2. **Joint Saturation Graph and Sufficiency (`PNP.AguileraKT17JointSatSufficiencyCore`):**
   - Joint saturation graph `G(A, T, T')`, contraction invariance (Remark 3.2), Remark 3.3,
     Lemmas 4.1-4.2, and Theorem 4.3 (partite-connectedness implies adjacency in `Q^*(A)`).
   - Circular-arc infrastructure and row-circular graph properties (Remark 5.4, Lemmas 5.5-5.7,
     and Lemma 5.9).
3. **Row-Circular Adjacency Characterization (`PNP.AguileraKT17RowCircularAdjacencyCore`):**
   - Lemmas 5.10-5.13, repaired contraction-minor cardinality bounds (`2 <= |rowSupp A t inter U| <= 3`
     for rows hitting `symmDiffFin T T'`), repaired almost-connected disjointness, Theorem 5.14
     (exact adjacency iff connected or almost-connected and disjoint), and Corollary 5.16.
   - Verified concrete examples: Example 5.15 (`C_15^6` Table 1, all six graph types and the
     singleton contraction-minor witness) and Example 5.17 (`PG(2,3)` non-row-circular witnesses).
4. **Core, Idealness, Halfspace Cuts, and `C_n^2` (`PNP.AguileraKT17CoreIdealCore`):**
   - Definition 6.1 (`IsIdeal`, `IsMNI`, `HasCore`), Proposition 6.5 halfspace-cut vertex
     trichotomy, Lemma 6.9 (`C_n^2` unique fractional vertex `f*` and binary characterization),
     explicit core-blocker midpoint identity, Lemma 6.7, Corollary 6.8, and direct MNI criterion
     `lemma66_cn2`.
5. **Infinite MNI Families and Negative Controls (`PNP.AguileraKT17MinimallyNonidealTheorem`):**
   - Proposition 6.10 (Cornuejols-Novick `C_n^2 + {i, j, l}` family), Lemmas 6.12-6.13, and
     Theorem 6.11 (`C_{3*nu}^2 + {a_0, a_1, a_2}` three-row circulant family).
   - Five concrete negative controls (`NC9`: `C_15^2 + M_5`, `NC10`: even `C_6^2`, `NC11`:
     `nu = 1`, `NC18`: `C_9^2 + {0, 2, 5}` even gap, `NC19`: endpoint domination).
-/

set_option autoImplicit false

namespace PNP.AguileraKT17SetCoverAdjacencyAtlas

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.AguileraKT17SetCoverPolyhedronCore
open PNP.AguileraKT17JointSatSufficiencyCore
open PNP.AguileraKT17RowCircularAdjacencyCore
open PNP.AguileraKT17CoreIdealCore
open PNP.AguileraKT17MinimallyNonidealTheorem

/-- Unified atlas bundling all 68 formalized theorems, propositions, lemmas, corollaries, remarks,
repaired invariants, concrete examples, and negative controls for Aguilera, Katz, and Tolomei
(2017) and its Addendum (2018). -/
structure AguileraKT17Atlas : Type where
  -- Section 2: Set-Covering polyhedron fundamentals (Remark 2.4, integer hull `Q^*(A)`, and
  -- minimal-transversal vertex characterization).
  sec2_set_cover_polyhedron_basics :
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A ->
      (forall T : Finset (Fin n), IsMinimalTransversal A T -> 2 <= T.card /\ T.card <= n - 1) /\
      (forall j : Fin n, exists T : Finset (Fin n), IsMinimalTransversal A T /\ Membership.mem T j)) /\
    (forall {m n : Nat} (A : BinMat m n),
      QStarPoly A = convexHull Rat {x | IsNonnegInt x /\ Membership.mem (QPoly A) x}) /\
    (forall {m n : Nat} (A : BinMat m n) (v : Fin n -> Rat),
      IsVertex (QStarPoly A) v <->
        exists T : Finset (Fin n), IsMinimalTransversal A T /\ v = charVec T)
  -- Section 2 & Addendum Section 2: up-monotone polyhedra (Addendum Lemma 2.1), Proposition 2.5 /
  -- Addendum Proposition 2.2 adjacency equivalences, and Proposition 2.6 non-adjacency criterion.
  sec2_addendum_upmonotone_adjacency :
    (forall {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> forall {xi x : Fin n -> Rat}, IsVertex R xi ->
      Membership.mem R x -> (forall j : Fin n, x j <= xi j) -> x = xi) /\
    (forall {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> forall {xi eta x mu : Fin n -> Rat},
      IsVertex R xi -> IsVertex R eta -> Ne xi eta ->
      Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x ->
      Membership.mem (nonnegOrthant n) mu ->
      Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (x + mu) -> mu = 0) /\
    (forall {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> forall {xi eta : Fin n -> Rat},
      Ne xi eta -> IsVertex R xi -> IsVertex R eta ->
      (IsAdjacent R xi eta <->
        exists (w : Fin n -> Rat) (b : Rat),
          (forall j : Fin n, 0 < w j) /\
          (forall x, Membership.mem R x -> b <= dotProduct w x) /\
          (forall x, Membership.mem R x ->
            (dotProduct w x = b <->
              Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) x))) /\
      (IsAdjacent R xi eta <->
        forall (l : Nat) (lam : Fin l -> Rat) (xs : Fin l -> Fin n -> Rat),
          (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
          (forall i, Membership.mem R (xs i)) ->
          Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat)))
            (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (xs i))) ->
          forall i, Membership.mem (convexHull Rat ({xi, eta} : Set (Fin n -> Rat))) (xs i)) /\
      (IsAdjacent R xi eta <->
        forall (l : Nat) (lam : Fin l -> Rat) (us : Fin l -> Fin n -> Rat),
          (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
          (forall i, IsVertex R (us i)) ->
          (forall j : Fin n, (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (us i))) j <=
            (1 / 2 : Rat) * (xi j + eta j)) ->
          forall i, us i = xi \/ us i = eta)) /\
    (forall {m n : Nat} (A : BinMat m n) {xi eta : Fin n -> Rat},
      Ne xi eta -> IsVertex (QPoly A) xi -> IsVertex (QPoly A) eta ->
      (IsAdjacent (QPoly A) xi eta <->
        forall (l : Nat) (lam : Fin l -> Rat) (us : Fin l -> Fin n -> Rat),
          (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
          (forall i, IsVertex (QPoly A) (us i)) ->
          (forall j : Fin n, (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (us i))) j <=
            (1 / 2 : Rat) * (xi j + eta j)) ->
          forall i, us i = xi \/ us i = eta)) /\
    (forall {m n : Nat} (A : BinMat m n) {xi eta : Fin n -> Rat},
      Ne xi eta -> IsVertex (QStarPoly A) xi -> IsVertex (QStarPoly A) eta ->
      (IsAdjacent (QStarPoly A) xi eta <->
        forall (l : Nat) (lam : Fin l -> Rat) (us : Fin l -> Fin n -> Rat),
          (forall i, 0 < lam i) -> Finset.sum Finset.univ lam = 1 ->
          (forall i, IsVertex (QStarPoly A) (us i)) ->
          (forall j : Fin n, (Finset.sum Finset.univ (fun i => HSMul.hSMul (lam i) (us i))) j <=
            (1 / 2 : Rat) * (xi j + eta j)) ->
          forall i, us i = xi \/ us i = eta)) /\
    (forall {m n : Nat} (A : BinMat m n) {v v' d d' : Fin n -> Rat},
      Ne v v' -> IsVertex (QStarPoly A) v -> IsVertex (QStarPoly A) v' ->
      (forall j : Fin n, 0 <= d j) -> (forall j : Fin n, d j <= v j) ->
      (forall j : Fin n, 0 <= d' j) -> Ne d' 0 -> dotProduct v d' = 0 ->
      Membership.mem (QStarPoly A) (v - d + d') ->
      Membership.mem (QStarPoly A) (v' - d' + d) ->
      IsBinary (v - d + d') -> Ne (v - d + d') v' ->
      Not (IsAdjacent (QStarPoly A) v v'))
  -- Addendum Section 3 and Claim 1.1: bounding with the unit hypercube, lift characterization,
  -- binary-vertex adjacency invariance, `QStarBarPoly` equivalence, and the `C_3^2` separation.
  addendum_unit_hypercube_truncation :
    (forall {n : Nat} {S T : Set (Fin n -> Rat)}, Set.Subset S T ->
      forall {xi : Fin n -> Rat}, IsVertex T xi -> Membership.mem S xi -> IsVertex S xi) /\
    (forall {n : Nat} {S T : Set (Fin n -> Rat)}, Set.Subset S T -> Convex Rat S ->
      forall {xi eta : Fin n -> Rat}, Membership.mem S xi -> Membership.mem S eta ->
      IsAdjacent T xi eta -> IsAdjacent S xi eta) /\
    (forall {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> (forall z, Membership.mem V z -> Membership.mem (unitCube n) z) ->
      forall {v : Fin n -> Rat}, IsVertex (Inter.inter R (unitCube n)) v ->
      exists (I : Finset (Fin n)) (z : Fin n -> Rat), IsVertex R z /\ v = liftPhi I z) /\
    (forall {n : Nat} {R S : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> (forall z, Membership.mem V z -> Membership.mem (unitCube n) z) ->
      Convex Rat S ->
      (forall (I : Finset (Fin n)) (z : Fin n -> Rat),
        Membership.mem V z -> Membership.mem S (liftPhi I z)) ->
      Set.Subset (Inter.inter R (unitCube n)) S) /\
    (forall {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> (forall z, Membership.mem V z -> IsBinary z) ->
      forall v : Fin n -> Rat,
        IsVertex (Inter.inter R (unitCube n)) v <->
          exists (I : Finset (Fin n)) (z : Fin n -> Rat), IsVertex R z /\ v = liftPhi I z) /\
    (forall {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> (forall z, Membership.mem V z -> IsBinary z) ->
      forall {v : Fin n -> Rat}, IsVertex (Inter.inter R (unitCube n)) v -> IsBinary v) /\
    (forall {n : Nat} {R : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> (forall z, Membership.mem V z -> IsBinary z) ->
      forall {xi eta : Fin n -> Rat}, Ne xi eta -> IsVertex R xi -> IsVertex R eta ->
      (IsAdjacent (Inter.inter R (unitCube n)) xi eta <-> IsAdjacent R xi eta)) /\
    (forall {n : Nat} {R S : Set (Fin n -> Rat)} {V : Finset (Fin n -> Rat)},
      IsUpMonotonePoly R V -> (forall z, Membership.mem V z -> IsBinary z) ->
      Convex Rat S -> Set.Subset S R ->
      (forall (I : Finset (Fin n)) (z : Fin n -> Rat),
        Membership.mem V z -> Membership.mem S (liftPhi I z)) ->
      forall {xi eta : Fin n -> Rat}, Ne xi eta -> IsVertex R xi -> IsVertex R eta ->
      (IsAdjacent S xi eta <-> IsAdjacent R xi eta)) /\
    (forall {m n : Nat} (A : BinMat m n),
      QStarBarPoly A = Inter.inter (QStarPoly A) (unitCube n)) /\
    (forall {m n : Nat} (A : BinMat m n) {u v : Fin n -> Rat},
      Ne u v -> IsVertex (QStarPoly A) u -> IsVertex (QStarPoly A) v ->
      (IsAdjacent (QStarBarPoly A) u v <-> IsAdjacent (QStarPoly A) u v)) /\
    (IsAdjacent (QBarPoly c32Mat) c32_xi c32_eta /\
      Not (IsAdjacent (QPoly c32Mat) c32_xi c32_eta) /\
      IsAdjacent (QStarPoly c32Mat) c32_xi c32_eta)
  -- Sections 3-4: joint saturation graph, contraction invariance (Remark 3.2), Remark 3.3,
  -- Lemmas 4.1-4.2, and Theorem 4.3 (partite-connectedness implies adjacency in `Q^*(A)`).
  sec3_sec4_joint_sat_sufficiency :
    (forall {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)},
      IsMinimalTransversal A T -> IsMinimalTransversal A T' -> Ne T T' ->
      (T \ T').Nonempty /\ (T' \ T).Nonempty /\ 2 <= (symmDiffFin T T').card /\
      ((symmDiffFin T T').card = 2 -> IsConnectedG A T T')) /\
    (forall {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)},
      IsMinimalTransversal A T -> IsMinimalTransversal A T' -> Ne T T' ->
      let U := Union.union T T'
      let A' := contractMinor A U
      let TK := projSubset U T
      let T'K := projSubset U T'
      IsMinimalTransversal A' TK /\ IsMinimalTransversal A' T'K /\
      (forall i j : Fin U.card,
        JointSatAdj A' TK T'K i j <->
          JointSatAdj A T T' (U.orderEmbOfFin rfl i) (U.orderEmbOfFin rfl j)) /\
      (IsAdjacent (QStarPoly A') (charVec TK) (charVec T'K) <->
        IsAdjacent (QStarPoly A) (charVec T) (charVec T'))) /\
    (forall {m n l : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
      {lam : Fin l -> Rat} {U : Fin l -> Finset (Fin n)},
      (forall k : Fin l, 0 < lam k) -> Finset.sum Finset.univ lam = 1 ->
      (forall k : Fin l, IsMinimalTransversal A (U k)) ->
      (forall j : Fin n,
        (Finset.sum Finset.univ fun k => HSMul.hSMul (lam k) (charVec (U k))) j <=
          (1 / 2 : Rat) * (charVec T j + charVec T' j)) ->
      (forall k : Fin l, LE.le (U k) (Union.union T T')) /\
      (forall k : Fin l, forall p q : Fin n, JointSatAdj A T T' p q ->
        (Membership.mem (U k) p /\ Not (Membership.mem (U k) q)) \/
        (Not (Membership.mem (U k) p) /\ Membership.mem (U k) q))) /\
    (forall {m n l : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
      {lam : Fin l -> Rat} {U : Fin l -> Finset (Fin n)},
      IsMinimalTransversal A T -> IsMinimalTransversal A T' -> Ne T T' ->
      IsPartiteConnected A T T' ->
      (forall k : Fin l, 0 < lam k) -> Finset.sum Finset.univ lam = 1 ->
      (forall k : Fin l, IsMinimalTransversal A (U k)) ->
      (forall j : Fin n,
        (Finset.sum Finset.univ fun k => HSMul.hSMul (lam k) (charVec (U k))) j <=
          (1 / 2 : Rat) * (charVec T j + charVec T' j)) ->
      forall k : Fin l, U k = T \/ U k = T') /\
    (forall {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)},
      IsMinimalTransversal A T -> IsMinimalTransversal A T' -> Ne T T' ->
      IsPartiteConnected A T T' -> IsAdjacent (QStarPoly A) (charVec T) (charVec T'))
  -- Section 5 (Part A): row-circular joint saturation graph structure (Remark 5.4, Lemmas 5.5,
  -- 5.6, 5.7(a)(b)(c)(e), and Lemma 5.9).
  sec5_row_circular_graph_structure :
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> forall {p q : Fin n}, JointSatAdj A T T' p q ->
      let U := Union.union T T'
      (IsNextIn U p q /\ Not (IsNextIn U q p)) \/ (IsNextIn U q p /\ Not (IsNextIn U p q))) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T : Finset (Fin n)}, IsMinimalTransversal A T -> forall t : Fin m,
      1 <= (Inter.inter (rowSupp A t) T).card /\
      (Inter.inter (rowSupp A t) T).card <= 2 /\
      ((Inter.inter (rowSupp A t) T).card = 2 ->
        exists a b : Fin n,
          Inter.inter (rowSupp A t) T = {a, b} /\ IsNextIn T a b /\
          LE.le (circArc a b) (rowSupp A t))) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T' ->
      forall {p : Fin n}, Membership.mem (T \ T') p -> IsIsolatedNode A T T' p ->
      forall {t : Fin m}, Inter.inter (rowSupp A t) T = {p} ->
      (Inter.inter (rowSupp A t) (T' \ T)).card = 2 /\
      Inter.inter (rowSupp A t) T' = Inter.inter (rowSupp A t) (T' \ T)) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T' ->
      forall {p1 p2 q : Fin n}, JointSatDir A T T' p1 q -> JointSatDir A T T' p2 q ->
      Ne p1 p2 -> IsNextIn T p1 p2 \/ IsNextIn T p2 p1) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> 2 < T.card -> forall {p1 p2 q : Fin n},
      JointSatDir A T T' p1 q -> JointSatDir A T T' p2 q -> IsNextIn T p1 p2 ->
      inArc p1 p2 q /\ Inter.inter (circArc p1 p2) (Union.union T T') = {p1, q, p2} /\
      IsNextIn (Union.union T T') p1 q /\ IsNextIn (Union.union T T') q p2) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> forall x : Fin n,
      (Finset.univ.filter fun y => JointSatAdj A T T' x y).card <= 2) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> forall {u v : Fin n} {L : List (Fin n)},
      JointSatWalk A T T' u v L -> L.Nodup -> 3 <= L.length -> JointSatAdj A T T' v u ->
      (forall x : Fin n, Membership.mem (Union.union T T') x -> Membership.mem L x) /\
      Inter.inter T T' = EmptyCollection.emptyCollection /\ IsConnectedG A T T') /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> forall {p1 p2 : Fin n}, IsNextIn T p1 p2 -> JointSatReach A T T' p1 p2 ->
      (forall q : Fin n, Not (JointSatAdj A T T' p1 q /\ JointSatAdj A T T' p2 q)) ->
      (forall x : Fin n, Membership.mem T x -> JointSatReach A T T' p1 x) /\
      Inter.inter T T' = EmptyCollection.emptyCollection)
  -- Section 5 (Part B): Lemmas 5.10-5.13, repaired contraction-minor cardinality bounds,
  -- repaired almost-connected disjointness, Theorem 5.14, and Corollary 5.16.
  sec5_row_circular_characterization :
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> forall {p1 p2 q1 q2 : Fin n}, IsNextIn T p1 p2 -> IsNextIn T' q1 q2 ->
      0 < cycDist p1 q1 -> cycDist p1 q1 < cycDist p1 q2 -> cycDist p1 q2 < cycDist p1 p2 ->
      (forall q0 : Fin n, IsNextIn T' q0 q1 -> JointSatDir A T T' p1 q0 ->
        JointSatDir A T T' p1 q1) /\
      (forall q3 : Fin n, IsNextIn T' q2 q3 -> JointSatDir A T T' p2 q3 ->
        JointSatDir A T T' p2 q2)) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' ->
      (forall p1 p2 : Fin n, Membership.mem T p1 -> Membership.mem T p2 ->
        JointSatReach A T T' p1 p2) ->
      IsConnectedG A T T' \/ (IsAlmostConnected A T T' /\ T.card = T'.card)) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      forall {t : Fin m}, IsMinProjRow A (Union.union T T') t ->
      (Inter.inter (rowSupp A t) (Union.union T T')).card <= 3) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      forall {t : Fin m}, IsMinProjRow A (Union.union T T') t ->
      (Inter.inter (rowSupp A t) (symmDiffFin T T')).Nonempty ->
      2 <= (Inter.inter (rowSupp A t) (Union.union T T')).card /\
      (Inter.inter (rowSupp A t) (Union.union T T')).card <= 3) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> (forall p q : Fin n, Not (JointSatAdj A T T' p q)) ->
      Not (IsAdjacent (QStarPoly A) (charVec T) (charVec T'))) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> IsAlmostConnected A T T' ->
      Inter.inter T T' = EmptyCollection.emptyCollection) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' ->
      (IsAdjacent (QStarPoly A) (charVec T) (charVec T') <->
        IsConnectedG A T T' \/
          (IsAlmostConnected A T T' /\ Inter.inter T T' = EmptyCollection.emptyCollection))) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' -> IsAdjacent (QStarPoly A) (charVec T) (charVec T') ->
      T.card <= T'.card + 1 /\ T'.card <= T.card + 1)
  -- Section 5 (Concrete Examples): Example 5.15 (`C_15^6` Table 1 six graph types + singleton
  -- contraction-minor row witness) and Example 5.17 (`PG(2,3)` non-row-circular witnesses).
  sec5_concrete_examples :
    (Assumptions23 c15_6Mat /\ IsRowCircular c15_6Mat) /\
    (IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T1) (charVec c15_T1') /\
      IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T2') /\
      IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T3') /\
      IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T4') /\
      IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T5') /\
      IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T6') /\
      IsAlmostConnected c15_6Mat c15_T2 c15_T4' /\
      Inter.inter c15_T2 c15_T5' = {5, 14} /\
      IsMinProjRow c15_6Mat (Union.union c15_T2 c15_T5') 0 /\
      (Inter.inter (rowSupp c15_6Mat 0) (Union.union c15_T2 c15_T5')).card = 1) /\
    (Assumptions23 pg23Mat /\ Not (IsRowCircular pg23Mat)) /\
    (IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp1) /\
      IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp2) /\
      IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp3) /\
      3 <= (Finset.univ.filter fun y => JointSatAdj pg23Mat pg23_v pg23_vp1 5 y).card /\
      pg23_vp2.card = pg23_v.card + 2 /\
      Not (IsPartiteConnected pg23Mat pg23_v pg23_vp3))
  -- Section 6 (Core & `C_n^2`): Proposition 6.5 halfspace-cut trichotomy, Lemma 6.9, core
  -- blockers and midpoint identity, Lemma 6.7, Corollary 6.8, and direct MNI criterion `lemma66_cn2`.
  sec6_core_halfspace_and_cn2 :
    (forall {q n : Nat} (S : LinSys 0 q n),
      S.recCone = nonnegOrthant n ->
      forall (a : Fin n -> Rat), (forall j : Fin n, 0 <= a j) -> forall (c0 : Rat) {v : Fin n -> Rat},
      IsVertex (Inter.inter S.poly {x | c0 <= dotProduct a x}) v ->
      (IsVertex S.poly v /\ c0 <= dotProduct a v) \/
      (exists (w w' : Fin n -> Rat) (alpha : Rat),
        IsAdjacent S.poly w w' /\ c0 < dotProduct a w /\ dotProduct a w' < c0 /\
        dotProduct a v = c0 /\ 0 < alpha /\ alpha < 1 /\
        v = HSMul.hSMul alpha w + HSMul.hSMul (1 - alpha) w') \/
      (exists (w : Fin n -> Rat) (beta : Rat) (h : Fin n),
        IsVertex S.poly w /\ 0 < beta /\ 0 < a h /\ dotProduct a w < c0 /\
        dotProduct a v = c0 /\ v = w + HSMul.hSMul beta (basisVec h))) /\
    (forall {n : Nat}, Odd n -> 3 <= n ->
      IsVertex (QPoly (circulantConsec n 2)) (fStar n) /\
      (forall v : Fin n -> Rat,
        IsVertex (QPoly (circulantConsec n 2)) v -> v = fStar n \/ IsBinary v) /\
      (forall T : Finset (Fin n),
        IsVertex (QPoly (circulantConsec n 2)) (charVec T) -> (n + 1) / 2 <= T.card) /\
      (forall T : Finset (Fin n),
        IsVertex (QPoly (circulantConsec n 2)) (charVec T) <->
          (forall j : Fin n, Membership.mem T j \/ Membership.mem T (finNext j)) /\
          (forall j : Fin n, Not (Membership.mem T j /\ Membership.mem T (finNext j) /\
            Membership.mem T (finNext (finNext j)))))) /\
    (forall {n : Nat}, Odd n -> 3 <= n -> forall k : Fin n,
      IsMinimalTransversal (circulantConsec n 2) (coreBlocker n k) /\
      (coreBlocker n k).card = (n + 1) / 2) /\
    (forall {n : Nat}, Odd n -> 3 <= n -> forall k : Fin n,
      fStar n + HSMul.hSMul (1 / 2 : Rat) (basisVec k) =
        HSMul.hSMul (1 / 2 : Rat) (charVec (coreBlocker n k)) +
          HSMul.hSMul (1 / 2 : Rat) (charVec (coreBlocker n (finPrev k))) /\
      Ne (charVec (coreBlocker n k)) (charVec (coreBlocker n (finPrev k)))) /\
    (forall {n : Nat}, Odd n -> 3 <= n -> forall T : Finset (Fin n),
      (IsMinimalTransversal (circulantConsec n 2) T /\ T.card = (n + 1) / 2) <->
        exists k : Fin n, T = coreBlocker n k) /\
    (forall {n : Nat}, Odd n -> 3 <= n -> forall u : Fin n -> Rat,
      IsAdjacent (QPoly (circulantConsec n 2)) (fStar n) u <->
        exists k : Fin n, u = charVec (coreBlocker n k)) /\
    (forall {n : Nat}, Odd n -> 3 <= n ->
      Inter.inter (QPoly (circulantConsec n 2))
        {x | (((n + 1) / 2 : Nat) : Rat) <= dotProduct (onesVec n) x} =
        QStarPoly (circulantConsec n 2)) /\
    (forall {m n : Nat} {A : BinMat m n} {s : Rat},
      Inter.inter (QPoly A) {x | s <= dotProduct (onesVec n) x} = QStarPoly A ->
      forall {v v' : Fin n -> Rat}, IsVertex (QPoly A) v -> IsVertex (QPoly A) v' ->
      s <= dotProduct (onesVec n) v -> s <= dotProduct (onesVec n) v' ->
      (s < dotProduct (onesVec n) v \/ s < dotProduct (onesVec n) v') ->
      (IsAdjacent (QPoly A) v v' <-> IsAdjacent (QStarPoly A) v v')) /\
    (forall {n : Nat}, Odd n -> 3 <= n -> forall {k1 k2 : Fin n}, Ne k1 k2 ->
      IsAdjacent (QStarPoly (circulantConsec n 2))
        (charVec (coreBlocker n k1)) (charVec (coreBlocker n k2)) /\
      (IsAdjacent (QPoly (circulantConsec n 2))
        (charVec (coreBlocker n k1)) (charVec (coreBlocker n k2)) <->
        Ne (Union.union (coreBlocker n k1) (coreBlocker n k2)) Finset.univ)) /\
    (forall {n : Nat}, Odd n -> 3 <= n -> forall {T T' : Finset (Fin n)},
      IsMinimalTransversal (circulantConsec n 2) T ->
      IsMinimalTransversal (circulantConsec n 2) T' -> Ne T T' ->
      (IsAdjacent (QPoly (circulantConsec n 2)) (charVec T) (charVec T') ->
        IsConnectedG (circulantConsec n 2) T T') /\
      (((n + 1) / 2 < T.card \/ (n + 1) / 2 < T'.card) ->
        (IsAdjacent (QPoly (circulantConsec n 2)) (charVec T) (charVec T') <->
          IsConnectedG (circulantConsec n 2) T T'))) /\
    (forall {m n : Nat}, Odd n -> 3 <= n -> forall {E : BinMat m n},
      Set.Subset (QPoly E) (QPoly (circulantConsec n 2)) ->
      Membership.mem (QPoly E) (fStar n) ->
      (forall k : Fin n, Membership.mem (QPoly E) (charVec (coreBlocker n k))) ->
      (forall v : Fin n -> Rat, IsVertex (QPoly E) v -> v = fStar n \/ IsBinary v) ->
      IsMNI E) /\
    (forall {n : Nat}, Odd n -> 3 <= n -> IsMNI (circulantConsec n 2)) /\
    (forall {k n : Nat}, Odd n -> 3 <= n -> forall (M : BinMat k n),
      HasNoDomRows (appendRows (circulantConsec n 2) M) ->
      (forall r : Fin k, 2 < (rowSupp M r).card) ->
      HasCore (appendRows (circulantConsec n 2) M) 2) /\
    (forall {k n : Nat}, Odd n -> 3 <= n -> forall (M : BinMat k n),
      HasNoDomRows (appendRows (circulantConsec n 2) M) ->
      (forall r : Fin k, 2 < (rowSupp M r).card) ->
      Membership.mem (QPoly (appendRows (circulantConsec n 2) M)) (fStar n) ->
      (forall c : Fin n,
        Membership.mem (QPoly (appendRows (circulantConsec n 2) M)) (charVec (coreBlocker n c))) ->
      (forall v : Fin n -> Rat,
        IsVertex (QPoly (appendRows (circulantConsec n 2) M)) v -> v = fStar n \/ IsBinary v) ->
      HasCore (appendRows (circulantConsec n 2) M) 2 /\
        IsMNI (appendRows (circulantConsec n 2) M))
  -- Section 6 (Infinite MNI Families): Proposition 6.10 (Cornuejols-Novick single-row family),
  -- Lemmas 6.12-6.13, and Theorem 6.11 (three-row circulant family).
  sec6_mni_infinite_families :
    (forall {n : Nat}, Odd n -> 9 <= n -> forall {i j l : Fin n},
      i.val < j.val -> j.val < l.val ->
      3 <= j.val - i.val -> Odd (j.val - i.val) ->
      3 <= l.val - j.val -> Odd (l.val - j.val) ->
      (Ne i.val 0 \/ Ne l.val (n - 1)) ->
      HasCore (prop610Mat n i j l) 2 /\ IsMNI (prop610Mat n i j l)) /\
    (forall {nu : Nat}, Odd nu -> 3 <= nu -> forall (i : Fin 3) (u : Fin (3 * nu) -> Rat),
      IsAdjacent (QPoly (circulantConsec (3 * nu) 2)) (wVec nu i) u <->
        exists j : Fin (3 * nu), j.val % 3 = i.val /\ u = charVec (uNeighborSet nu i j)) /\
    (forall {nu : Nat}, Odd nu -> 3 <= nu -> forall v : Fin (3 * nu) -> Rat,
      IsVertex (QPoly (thm611Mat nu)) v <->
        IsVertex (QPoly (circulantConsec (3 * nu) 2)) v /\
        Ne v (wVec nu 0) /\ Ne v (wVec nu 1) /\ Ne v (wVec nu 2)) /\
    (forall {nu : Nat}, Odd nu -> 3 <= nu ->
      HasCore (thm611Mat nu) 2 /\ IsMNI (thm611Mat nu))
  -- Section 6 (Negative Controls): sharpness witnesses `NC9`, `NC10`, `NC11`, `NC18`, and `NC19`.
  sec6_negative_controls :
    (IsVertex (QPoly nc9Mat) nc9_witness /\
      IsVertex (sliceZero (QPoly nc9Mat) 3) nc9_witness /\
      Not (IsIntegral nc9_witness) /\ Not (IsMNI nc9Mat)) /\
    (IsIdeal (circulantConsec 6 2) /\
      Not (IsVertex (QPoly (circulantConsec 6 2)) (fStar 6)) /\
      Not (IsMNI (circulantConsec 6 2))) /\
    (Not (Membership.mem (QPoly (thm611Mat 1)) (fStar 3)) /\
      Not (HasNoDomRows (thm611Mat 1))) /\
    (IsVertex (QPoly nc18Mat) nc18_witness /\
      IsVertex (sliceZero (QPoly nc18Mat) 2) nc18_witness /\
      Not (IsIntegral nc18_witness) /\ Not (IsMNI nc18Mat)) /\
    (forall {n : Nat} (hn : 3 <= n) (j : Fin n),
      Not (HasNoDomRows (prop610Mat n (Fin.mk 0 (by omega)) j (Fin.mk (n - 1) (by omega)))))

/-- Canonical instantiation of `AguileraKT17Atlas` assembling all 68 formalized results across
the five upstream modules. -/
def aguileraKT17_atlas : AguileraKT17Atlas where
  sec2_set_cover_polyhedron_basics :=
    And.intro (@remark24_transversal_bounds)
      (And.intro (@QStarPoly_eq_conv_nonnegInt) (@isVertex_QStarPoly_iff))
  sec2_addendum_upmonotone_adjacency :=
    And.intro (@addendum_lemma21_a)
      (And.intro (@addendum_lemma21_b)
        (And.intro (@prop25_and_addendum_prop22_equiv)
          (And.intro (@prop25_QPoly)
            (And.intro (@prop25_QStarPoly) (@prop26_nonadjacent)))))
  addendum_unit_hypercube_truncation :=
    And.intro (@addendum_lemma31_a)
      (And.intro (@addendum_lemma31_b)
        (And.intro (@addendum_thm32)
          (And.intro (@addendum_cor33)
            (And.intro (@addendum_cor35)
              (And.intro (@addendum_cor36)
                (And.intro (@addendum_thm37)
                  (And.intro (@addendum_cor38)
                    (And.intro (@addendum_claim11_QStarBar_eq)
                      (And.intro (@addendum_claim11_adjacency_iff)
                        addendum_eq15_c32_separation)))))))))
  sec3_sec4_joint_sat_sufficiency :=
    And.intro (@remark33_symmDiff_card_ge_two)
      (And.intro (@remark32_contraction_preserves_adjacency_and_graph)
        (And.intro (@lemma41_strict_combo)
          (And.intro (@lemma42_partite_connected) (@thm43_sufficient))))
  sec5_row_circular_graph_structure :=
    And.intro (@remark54_edge_isNextIn_union)
      (And.intro (@lemma55_row_inter_card_le_two)
        (And.intro (@lemma56_isolated_row_inter)
          (And.intro (@lemma57_a)
            (And.intro (@lemma57_b)
              (And.intro (@lemma57_c_deg_le_two)
                (And.intro (@lemma57_e_cycle_covers_union)
                  (@lemma59_same_component_no_common_neighbor)))))))
  sec5_row_circular_characterization :=
    And.intro (@lemma510_nested_arc_edges)
      (And.intro (@lemma511_support_in_component)
        (And.intro (@lemma512_minProjRow_card_le_three)
          (And.intro (@repaired_contraction_minProjRow_card_bounds)
            (And.intro (@lemma513_no_edges_nonadjacent)
              (And.intro (@almostConnected_implies_disjoint_of_rowCircular)
                (And.intro (@thm514_rowCircular_adjacency_iff) (@cor516_card_diff_le_one)))))))
  sec5_concrete_examples :=
    And.intro c15_6_assumptions23_and_rowCircular
      (And.intro example515_table1_six_types
        (And.intro pg23_assumptions23_and_not_rowCircular example517_pg23_witnesses))
  sec6_core_halfspace_and_cn2 :=
    And.intro (@prop65_halfspace_cut)
      (And.intro (@lemma69_cn2)
        (And.intro (@coreBlocker_isMinimalTransversal_and_card)
          (And.intro (@coreBlocker_midpoint_identity)
            (And.intro (@cn2_min_card_eq_coreBlocker)
              (And.intro (@cn2_fStar_adjacent_iff)
                (And.intro (@cn2_cut_eq_QStarPoly)
                  (And.intro (@lemma67_a)
                    (And.intro (@lemma67_cn2_b)
                      (And.intro (@cor68_cn2_adjacency)
                        (And.intro (@mni_of_unique_frac_and_core_feasible)
                          (And.intro (@cn2_isMNI)
                            (And.intro (@hasCore_appendRows_cn2) (@lemma66_cn2)))))))))))))
  sec6_mni_infinite_families :=
    And.intro (@prop610_cn2_plus_row_mni)
      (And.intro (@lem612_wi_adjacency_iff)
        (And.intro (@lem613_vertices_eq_diff_W) (@thm611_c3nu_plus_3rows_mni)))
  sec6_negative_controls :=
    And.intro nc9_c15_plus_M5_not_mni
      (And.intro nc10_even_c6_2_ideal_not_mni
        (And.intro nc11_nu_one_fStar_infeasible
          (And.intro nc18_c9_even_gap_not_mni (@nc19_endpoint_domination))))

/-- Master summary theorem uniting the headline characterizations of Aguilera-Katz-Tolomei (2017)
and its Addendum (2018): `QStarBarPoly` adjacency invariance (Claim 1.1), partite-connected
sufficiency (Theorem 4.3), exact row-circular adjacency characterization and cardinality bound
(Theorem 5.14 and Corollary 5.16), and both infinite `2`-core minimally nonideal families
(Proposition 6.10 and Theorem 6.11). -/
theorem aguileraKT17_set_cover_adjacency_summary :
    (forall {m n : Nat} (A : BinMat m n) {u v : Fin n -> Rat},
      Ne u v -> IsVertex (QStarPoly A) u -> IsVertex (QStarPoly A) v ->
      (IsAdjacent (QStarBarPoly A) u v <-> IsAdjacent (QStarPoly A) u v)) /\
    (forall {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)},
      IsMinimalTransversal A T -> IsMinimalTransversal A T' -> Ne T T' ->
      IsPartiteConnected A T T' -> IsAdjacent (QStarPoly A) (charVec T) (charVec T')) /\
    (forall {m n : Nat} {A : BinMat m n}, Assumptions23 A -> IsRowCircular A ->
      forall {T T' : Finset (Fin n)}, IsMinimalTransversal A T -> IsMinimalTransversal A T' ->
      Ne T T' ->
      (IsAdjacent (QStarPoly A) (charVec T) (charVec T') <->
        IsConnectedG A T T' \/
          (IsAlmostConnected A T T' /\ Inter.inter T T' = EmptyCollection.emptyCollection)) /\
      (IsAdjacent (QStarPoly A) (charVec T) (charVec T') ->
        T.card <= T'.card + 1 /\ T'.card <= T.card + 1)) /\
    (forall {n : Nat}, Odd n -> 9 <= n -> forall {i j l : Fin n},
      i.val < j.val -> j.val < l.val ->
      3 <= j.val - i.val -> Odd (j.val - i.val) ->
      3 <= l.val - j.val -> Odd (l.val - j.val) ->
      (Ne i.val 0 \/ Ne l.val (n - 1)) ->
      HasCore (prop610Mat n i j l) 2 /\ IsMNI (prop610Mat n i j l)) /\
    (forall {nu : Nat}, Odd nu -> 3 <= nu ->
      HasCore (thm611Mat nu) 2 /\ IsMNI (thm611Mat nu)) := by
  refine And.intro aguileraKT17_atlas.addendum_unit_hypercube_truncation.2.2.2.2.2.2.2.2.2.1 ?_
  refine And.intro aguileraKT17_atlas.sec3_sec4_joint_sat_sufficiency.2.2.2.2 ?_
  refine And.intro (fun {_ _ _} hA hc {_ _} hT hT' hne =>
    And.intro (aguileraKT17_atlas.sec5_row_circular_characterization.2.2.2.2.2.2.1 hA hc hT hT' hne)
      (aguileraKT17_atlas.sec5_row_circular_characterization.2.2.2.2.2.2.2 hA hc hT hT' hne)) ?_
  exact And.intro aguileraKT17_atlas.sec6_mni_infinite_families.1
    aguileraKT17_atlas.sec6_mni_infinite_families.2.2.2

/-- Computable `decide` receipt for `C_3^2` (Addendum Eq. (1.5)): verifies row cardinalities,
minimal transversals `{0, 1}` and `{1, 2}`, and the separation between `QBar(C_3^2)` and
`Q(C_3^2)`. -/
theorem receipt_c32_computable :
    (forall t : Fin 3, (rowSupp c32Mat t).card = 2) /\
    IsMinimalTransversal c32Mat ({0, 1} : Finset (Fin 3)) /\
    IsMinimalTransversal c32Mat ({1, 2} : Finset (Fin 3)) /\
    IsAdjacent (QBarPoly c32Mat) c32_xi c32_eta /\
    Not (IsAdjacent (QPoly c32Mat) c32_xi c32_eta) /\
    IsAdjacent (QStarPoly c32Mat) c32_xi c32_eta := by
  refine And.intro (by decide) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  exact aguileraKT17_atlas.addendum_unit_hypercube_truncation.2.2.2.2.2.2.2.2.2.2

/-- Computable `decide` receipt for `C_9^2 + {0, 3, 6}` (Proposition 6.10) and `C_9^2 + {a_0, a_1, a_2}`
(Theorem 6.11 at `nu = 3`), checking concrete row supports by `decide` and instantiating the
`2`-core MNI theorems. -/
theorem receipt_c9_plus_a_computable :
    (forall t : Fin 9, (rowSupp (prop610Mat 9 0 3 6) (Fin.mk t.val (by omega))).card = 2) /\
    rowSupp (prop610Mat 9 0 3 6) 9 = ({0, 3, 6} : Finset (Fin 9)) /\
    HasCore (prop610Mat 9 0 3 6) 2 /\
    IsMNI (prop610Mat 9 0 3 6) /\
    rowSupp (thm611Mat 3) 9 = ({0, 3, 6} : Finset (Fin 9)) /\
    rowSupp (thm611Mat 3) 10 = ({1, 4, 7} : Finset (Fin 9)) /\
    rowSupp (thm611Mat 3) 11 = ({2, 5, 8} : Finset (Fin 9)) /\
    HasCore (thm611Mat 3) 2 /\
    IsMNI (thm611Mat 3) := by
  have h610 := aguileraKT17_atlas.sec6_mni_infinite_families.1
    (Exists.intro 4 rfl) (by decide) (i := (0 : Fin 9)) (j := (3 : Fin 9)) (l := (6 : Fin 9))
    (by decide) (by decide) (by decide) (Exists.intro 1 rfl) (by decide) (Exists.intro 1 rfl)
    (Or.inr (by decide))
  have h611 := aguileraKT17_atlas.sec6_mni_infinite_families.2.2.2 (Exists.intro 1 rfl) (by decide)
  exact And.intro (by decide)
    (And.intro (by decide)
      (And.intro h610.1
        (And.intro h610.2
          (And.intro (by decide)
            (And.intro (by decide)
              (And.intro (by decide) (And.intro h611.1 h611.2)))))))

/-- Computable `decide` receipt for `C_15^6` Table 1 (Example 5.15): checks uniform row weight `6`,
all eight transversal supports by `decide`, the Type 5 overlap `{5, 14}` and singleton projected
row `0`, and links to the six adjacency witnesses. -/
theorem receipt_c15_6_table1_computable :
    (forall t : Fin 15, (rowSupp c15_6Mat t).card = 6) /\
    IsMinimalTransversal c15_6Mat c15_T1 /\
    IsMinimalTransversal c15_6Mat c15_T1' /\
    IsMinimalTransversal c15_6Mat c15_T2 /\
    IsMinimalTransversal c15_6Mat c15_T2' /\
    IsMinimalTransversal c15_6Mat c15_T3' /\
    IsMinimalTransversal c15_6Mat c15_T4' /\
    IsMinimalTransversal c15_6Mat c15_T5' /\
    IsMinimalTransversal c15_6Mat c15_T6' /\
    Inter.inter c15_T2 c15_T5' = ({5, 14} : Finset (Fin 15)) /\
    (Inter.inter (rowSupp c15_6Mat 0) (Union.union c15_T2 c15_T5')).card = 1 /\
    IsAlmostConnected c15_6Mat c15_T2 c15_T4' := by
  refine And.intro (by decide) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (by decide) ?_
  refine And.intro (by decide) ?_
  exact aguileraKT17_atlas.sec5_concrete_examples.2.1.2.2.2.2.2.2.1

/-- Computable `decide` receipt for `PG(2,3)` (Example 5.17): checks uniform line size `4`,
minimal-transversal status and cardinalities (`4`, `4`, `6`, `6`) by `decide`, and links to the
non-row-circular witnesses (degree `>= 3`, cardinality jump `+2`, and non-partite-connected
adjacency). -/
theorem receipt_pg23_computable :
    (forall t : Fin 13, (rowSupp pg23Mat t).card = 4) /\
    IsMinimalTransversal pg23Mat pg23_v /\
    IsMinimalTransversal pg23Mat pg23_vp1 /\
    IsMinimalTransversal pg23Mat pg23_vp2 /\
    IsMinimalTransversal pg23Mat pg23_vp3 /\
    pg23_v.card = 4 /\
    pg23_vp2.card = 6 /\
    pg23_vp3.card = 6 /\
    Not (IsRowCircular pg23Mat) /\
    Not (IsPartiteConnected pg23Mat pg23_v pg23_vp3) := by
  refine And.intro (by decide) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (isMinimalTransversal_iff_erase.mpr (by decide)) ?_
  refine And.intro (by decide) ?_
  refine And.intro (by decide) ?_
  refine And.intro (by decide) ?_
  exact And.intro aguileraKT17_atlas.sec5_concrete_examples.2.2.1.2
    aguileraKT17_atlas.sec5_concrete_examples.2.2.2.2.2.2.2.2

end PNP.AguileraKT17SetCoverAdjacencyAtlas
