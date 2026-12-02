/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSIWExpTreeVsLinearDAGSeparation
import PNP.ResolutionDepthComplexityAtlas
import PNP.ResolutionPebbleGameEquivAtlas
import PNP.SupercriticalTradeoffsAtlas

/-!
# Atlas: Tree-Like versus DAG-Like Resolution (Ben-Sasson–Impagliazzo–Wigderson)

This capstone collects the results of the three preceding modules on the comparison of tree-like
and general resolution, following Ben-Sasson, Impagliazzo, and Wigderson (*Combinatorica*
24(4):585–603, 2004), and places them next to published results on resolution depth, pebble
games, and the critical `2 ^ n` regime.

## Upper bounds (simulating DAG-like by tree-like refutations)

- Published: unwinding a refutation of depth `d` gives a tree-like refutation of height `≤ d` and
  at most `2 ^ d` leaves; every unsatisfiable CNF on `n` variables has a tree-like refutation with
  at most `2 ^ n` leaves.
- Cut simulation: for any cut set `K` with cut height `< D`, at most `∑_{i ≤ |K| + D} (n choose i)`
  leaves (Delayer-score counting).
- Valiant-based bound: for `S ≤ 2 ^ r` and `s ≤ r`, at most `∑_{i ≤ k + 2^(r-s)} (n choose i)`
  leaves with `k (r - s + 1) ≤ 2 s S`, and the real form `(e n / m) ^ m`.

## Lower bounds and separations

- The XOR Delayer: vertex-game value `k` forces `2 ^ k` leaves in every tree-like refutation of
  `pebXorCNF G`, while `pebXorCNF G` has DAG-like refutations of size `≤ 26 |G| + 6`.
- Unconditional instance: complete binary trees of height `h` have vertex-game value `≥ h - 1`.
- Conditional `2 ^ Ω(n / log n)` versus `O(n)` separation for any `HardVertexGameFamily`.
- Published contrast: the *unsubstituted* pebbling formulas `pebCNF G` are easy (linear
  DAG-like refutations of narrow width, and a 2-pebble Galesi–Thapen game win), so the XOR
  substitution is essential for the lower bound.

## Honest scope

- The upper bound is `exp(O(S (log log S)² / log S))` (for `n ≤ S`), one `log log S` factor above
  BSIW; the Hopcroft–Paul–Valiant pebbling route to the exact BSIW exponent is not formalized.
- The lower bound is stated in terms of the vertex-decision game value; the relation to the black
  pebbling price and the Paul–Tarjan–Celoni DAGs are recorded only as hypothesis interfaces
  (`HardBlackPebblingFamily`, `HardVertexGameFamily`), so the near-optimal separation is
  conditional. The binary-tree instance is unconditional but only polynomial.

## References

- Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson (2004), *Near optimal separation of
  tree-like and general resolution*, Combinatorica 24(4), 585–603.
- Nicola Galesi and Neil Thapen (2005), *Resolution and pebbling games*, SAT 2005, LNCS 3569.
- Leslie G. Valiant (1977), *Graph-theoretic arguments in low-level complexity*, MFCS 1977.
-/

namespace PNP

namespace TreeVsDAGNearOptimalResolutionAtlas

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResolutionDepthAndSearchTreeCore
open PNP.GalesiThapenPebbleGameCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.BSIWNearOptimalDAGToTreeSim
open PNP.BSIWExpTreeVsLinearDAGSeparation

/-- **Upper-bound landscape.** Published depth unwinding and the critical `2 ^ n` bound, together
with the cut simulation, the Valiant-based simulation, and its real-valued form. -/
theorem dag_to_tree_upper_bound_landscape :
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf), ∃ t : TreeResProof cnf,
      treeResProofHeight t ≤ dagResDepth π ∧ t.tree.leaves ≤ 2 ^ dagResDepth π) ∧
    (∀ {n : Nat} {cnf : CNF n}, CNF.Unsatisfiable cnf →
      ∃ t : TreeResProof cnf, t.tree.leaves ≤ 2 ^ n) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (K : Finset Nat) (D : Nat)
      (ht : Nat → Nat), IsCutHeight (proofDAG π) K D ht →
        ∃ T : TreeResProof cnf, T.tree.leaves ≤ binSum n (K.card + D)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (r s : Nat), π.size ≤ 2 ^ r → s ≤ r →
      ∃ (T : TreeResProof cnf) (k : Nat), k * (r - s + 1) ≤ 2 * s * π.size ∧
        T.tree.leaves ≤ binSum n (k + 2 ^ (r - s))) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (r s m : Nat), π.size ≤ 2 ^ r → s ≤ r →
      2 * s * π.size / (r - s + 1) + 2 ^ (r - s) ≤ m → m ≤ n →
        ∃ T : TreeResProof cnf, (T.tree.leaves : ℝ) ≤ (Real.exp 1 * n / m) ^ m) := by
  refine ⟨fun π => ?_, fun hu => ?_, fun π K D ht h => dagRes_to_treeRes_cut π K D ht h,
    fun π r s hS hs => bsiw_dagRes_to_treeRes_valiant π r s hS hs,
    fun π r s m hS hs hm hmn => bsiw_dagRes_to_treeRes_real_bound π r s m hS hs hm hmn⟩
  · obtain ⟨⟨t, h1, h2, _⟩, _⟩ := ResolutionDepthComplexityAtlas.treeRes_depth_space_size_hierarchy π
    exact ⟨t, h1, h2⟩
  · obtain ⟨t, _, _, h⟩ := SupercriticalTradeoffsAtlas.critical_and_parity_chain_atlas.1 hu
    exact ⟨t, h⟩

/-- **Lower-bound and separation landscape.** The XOR Delayer lower bound, linear DAG-like
refutations of XOR pebbling formulas, the unconditional binary-tree instance, the conditional
near-optimal separation, and the published contrast that unsubstituted pebbling formulas are
easy. -/
theorem tree_vs_dag_lower_bound_landscape :
    (∀ (G : PebDAG) (k : Nat), Surv G (emptyLab G) k →
      ∀ T : TreeResProof (pebXorCNF G), 2 ^ k ≤ T.tree.leaves ∧ 2 ^ k ≤ T.tree.size) ∧
    (∀ G : PebDAG,
      ∃ π : DAGResProof (pebXorCNF G), π.size ≤ 26 * G.numVerts + 6 ∧ π.width ≤ 6) ∧
    (∀ (h : Nat) (hh : 1 ≤ h), Surv (treePebDAG h hh) (emptyLab _) (h - 1) ∧
      ∀ T : TreeResProof (pebXorCNF (treePebDAG h hh)), 2 ^ (h - 1) ≤ T.tree.leaves) ∧
    (∀ (H : HardVertexGameFamily) (m : Nat),
      (∃ π : DAGResProof (pebXorCNF (H.G m)), π.size ≤ 26 * (H.sizeConst * (m + 1)) + 6) ∧
      ∀ T : TreeResProof (pebXorCNF (H.G m)),
        2 ^ (m / (H.gameConst * (Nat.log 2 m + 1))) ≤ T.tree.leaves) ∧
    (∀ G : PebDAG, GTPebbleGame (pebCNF G) 2 ∧
      ∃ π : DAGResProof (pebCNF G), π.size ≤ 3 * G.numVerts + 2) := by
  refine ⟨fun G k h T => pebXor_treeRes_lower_bound G k h T, pebXor_linear_dagRes,
    fun h hh => ⟨binary_tree_vertex_game h hh, (binary_tree_treeRes_lower_bound h hh).2⟩,
    fun H m => ?_, fun G => ?_⟩
  · obtain ⟨_, _, hπ, hT⟩ := bsiw_conditional_separation H m
    exact ⟨hπ, hT⟩
  · obtain ⟨_, hpeb, _⟩ := ResolutionPebbleGameEquivAtlas.gt_lop_and_pebbling_landscape.2.1 G
    obtain ⟨_, _, ⟨π, _, _, hπ⟩⟩ :=
      ResolutionPebbleGameEquivAtlas.gt_lop_and_pebbling_landscape.2.1 G
    exact ⟨hpeb, π, hπ⟩

/-- **Pebbling layer.** Valiant depth reduction on pebbling DAGs, topological black pebbling with
`numVerts` pebbles, and the published fact that a black pebbling with `s` pebbles yields a
Galesi–Thapen `s`-pebble win (and narrow resolution) on `pebCNF G`. -/
theorem pebbling_layer_landscape :
    (∀ (G : PebDAG) (r : Nat), G.numVerts ≤ 2 ^ r → ∀ s, s ≤ r →
      ∃ (K : Finset Nat) (ht : Nat → Nat),
        K.card * (r - s + 1) ≤ 2 * s * G.numVerts ∧
          IsCutHeight (pebToIdxDAG G) K (2 ^ (r - s)) ht) ∧
    (∀ G : PebDAG, BlackPebblable G G.numVerts) ∧
    (∀ (G : PebDAG) (s : Nat), BlackPebblable G s →
      GTPebbleGame (pebCNF G) s ∧ HasNarrowRes (pebCNF G) s) := by
  refine ⟨fun G r hN s hs => pebDAG_valiant_depth_reduction G r hN s hs,
    blackPebblable_numVerts, fun G s ⟨tr⟩ => ?_⟩
  exact ResolutionPebbleGameEquivAtlas.gt_lop_and_pebbling_landscape.2.2.1 G s tr

/-- **Both sides on XOR pebbling formulas.** For every pebbling DAG `G`, the Valiant-based
simulation of the linear DAG-like refutation bounds the tree-like size of `pebXorCNF G` from
above, while any vertex-game value bounds it from below. -/
theorem xor_pebbling_two_sided (G : PebDAG) (r s k' : Nat) (hr : 26 * G.numVerts + 6 ≤ 2 ^ r)
    (hs : s ≤ r) (hk' : Surv G (emptyLab G) k') :
    (∃ (T : TreeResProof (pebXorCNF G)) (k : Nat),
      k * (r - s + 1) ≤ 2 * s * (26 * G.numVerts + 6) ∧
        T.tree.leaves ≤ binSum (2 * G.numVerts) (k + 2 ^ (r - s))) ∧
    ∀ T : TreeResProof (pebXorCNF G), 2 ^ k' ≤ T.tree.leaves :=
  pebXor_tree_size_sandwich G r s k' hr hs hk'

/-- **Grand atlas.** The upper-bound landscape, the lower-bound and separation landscape, the
pebbling layer, and the Paul–Tarjan–Celoni hypothesis interface (which, if instantiated, gives the
black pebbling price sandwich `Ω(m / log m) ≤ price ≤ O(m)`). -/
theorem tree_vs_dag_near_optimal_resolution_grand_atlas :
    ((∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf), ∃ t : TreeResProof cnf,
      treeResProofHeight t ≤ dagResDepth π ∧ t.tree.leaves ≤ 2 ^ dagResDepth π) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (r s : Nat), π.size ≤ 2 ^ r → s ≤ r →
      ∃ (T : TreeResProof cnf) (k : Nat), k * (r - s + 1) ≤ 2 * s * π.size ∧
        T.tree.leaves ≤ binSum n (k + 2 ^ (r - s)))) ∧
    ((∀ (G : PebDAG) (k : Nat), Surv G (emptyLab G) k →
      ∀ T : TreeResProof (pebXorCNF G), 2 ^ k ≤ T.tree.leaves ∧ 2 ^ k ≤ T.tree.size) ∧
    (∀ G : PebDAG,
      ∃ π : DAGResProof (pebXorCNF G), π.size ≤ 26 * G.numVerts + 6 ∧ π.width ≤ 6) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      ∀ T : TreeResProof (pebXorCNF (treePebDAG h hh)), 2 ^ (h - 1) ≤ T.tree.leaves)) ∧
    (∀ G : PebDAG, BlackPebblable G G.numVerts) ∧
    (∀ (H : HardBlackPebblingFamily) (m : Nat),
      BlackPebblable (H.G m) (H.sizeConst * (m + 1)) ∧
      ∀ s, BlackPebblable (H.G m) s → m ≤ H.pebConst * (s + 1) * (Nat.log 2 m + 1)) := by
  obtain ⟨hU1, _, _, hU4, _⟩ := dag_to_tree_upper_bound_landscape
  obtain ⟨hL1, hL2, hL3, _, _⟩ := tree_vs_dag_lower_bound_landscape
  exact ⟨⟨hU1, hU4⟩, ⟨hL1, hL2, fun h hh => (hL3 h hh).2⟩, blackPebblable_numVerts,
    hardFamily_price_sandwich⟩

end TreeVsDAGNearOptimalResolutionAtlas

end PNP
