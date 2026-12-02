/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BenSassonDAGSizeSpaceTradeoffs
import PNP.ResolutionTimeSpaceTradeoffAtlas
import PNP.ResolutionDepthComplexityAtlas
import PNP.EstebanToranStrahlerTreeSpace

/-!
# Atlas: Ben-Sasson (2009) Size–Space Trade-Offs for Resolution

This capstone unifies the tree-like and general (DAG) Resolution size–space trade-off theory of
Eli Ben-Sasson (2009), *Size–Space Tradeoffs for Resolution*, SIAM J. Comput. 38(6), 2511–2525
(`doi:10.1137/080723880`, preliminary version STOC 2002), mechanized across
`PNP.BenSassonTreeVsDAGSpaceCore`, `PNP.BenSassonTreeSpaceLowerBounds`, and
`PNP.BenSassonDAGSizeSpaceTradeoffs`, together with the published Resolution time–space, depth, and
Strahler-rank atlases (`PNP.ResolutionTimeSpaceTradeoffAtlas`, `PNP.ResolutionDepthComplexityAtlas`,
and `PNP.EstebanToranStrahlerTreeSpace`).

**Pillars.**
1. *Tree-like vs. DAG Resolution space & pebbling foundations* (`tree_vs_dag_space_core_pillar`):
   exact Strahler-rank characterization of `TreeResBBProof` clause space, universal
   `DAGResSpace ≤ TreeResSpace + 1` compilation, reversible/black/black–white pebbling hierarchy
   `BWPeb ≤ BlackPeb ≤ RevPeb`, and exact black-pebbling lower bounds `h ≤ s` on pyramids
   `pyrPebDAG h` and complete binary trees `treePebDAG h`.
2. *Exact black-pebbling lower bounds for `TreeRes` on `pebORCNF`* (`treeRes_pebbling_lb_pillar`):
   every `TreeResProof` and `TreeResBBProof` of `pebORCNF G` extracts a pure black pebbling of
   space `≤ TreeResSpace`; on pyramids `pyrPebDAG h` (`N = tri h`), `TreeRes` requires clause space
   `≥ h = Ω(√N)` and `≥ 2 ^ (h - 1)` leaves while `DAGRes` refutes `pebORCNF (pyrPebDAG h)` in
   linear length `O(N)` and width `≤ 4`; on `treePebDAG h`, `TreeRes` requires space `≥ h` and
   `≥ 2 ^ (h - 1)` leaves.
3. *Strict `TreeRes` vs. `DAGRes` clause-space separation & universal `TreeRes` space–size bounds*
   (`tree_vs_dag_separation_pillar`):
   for every threshold `K`, `lineXorCNF (2 ^ K)` is an unsatisfiable `4`-CNF admitting a
   linear-length, width-`≤ 4` `DAGRes` refutation of **constant clause space `≤ 8`**, while every
   `TreeResProof` and `TreeResBBProof` requires tree-like clause space `> K` (`Ω(log N)`),
   alongside universal `TreeResSpace ≤ Nat.log2 leaves + 1` and `2 ^ (TreeResSpace - 1) ≤ leaves`.
4. *Unconditional exponential `DAGRes` (and `TreeRes`) size–space trade-offs*
   (`dagRes_exponential_tradeoff_pillar`):
   for every `d ≥ 1`, `pebXorCNF (iterSpineDAG m d)` (`m = 6 * (2 * d + 30) + 1`, `N = Θ(d³)`
   variables) admits BOTH a linear-length width-`≤ 6` refutation (`≤ 26 * numVerts + 5`) and a
   small-space width-`≤ 6` refutation (`≤ 2 * d + 30 = O(N^{1/3})`), yet every `ResConfigProof`
   and `ResSpaceProof` of clause space `≤ 2 * d + 30` requires **exponential length `> 2 ^ d`**
   (`2 ^ Ω(N^{1/3})`), together with the parametric trade-off for arbitrary `(m, d, q)` and the
   matching exponential `TreeRes` size–space trade-off.
5. *Regime distinctions & cross-atlas integration* (`BenSassonSizeSpaceAtlasPackage`):
   separates pebbling length–clause-space trade-offs (`iterSpineDAG`, `csTradeoffDAG`), width vs.
   clause-space separation (`pebXorCNF (treePebDAG h)`), and total literal space vs. clause space
   (`phpCNF n`, `bbiFormula n c`, universal ceilings), linked to
   `resolution_time_space_tradeoff_grand_atlas`, `resolution_depth_complexity_grand_atlas`, and
   `completeBinaryTree_requires_log_treeSpace`.

**Scope & Honest Boundaries.**
- The Paul–Tarjan–Celoni (1977) `Ω(n / log n)` black-pebbling lower bound on superconcentrators
  (used in Ben-Sasson's tightest `Ω(n / log n)` vs. `O(√n)` or `O(1)` separation) is **not**
  formalized here; our unconditional `TreeRes` vs. `DAGRes` clause-space separation achieves
  `Ω(log N)` vs. `O(1)` (`≤ 8`) on `lineXorCNF`, and our pyramid `pebORCNF` separation achieves
  `Ω(√N)` `TreeRes` space and `2 ^ Ω(√N)` `TreeRes` size vs. `O(N)` `DAGRes` size and width `≤ 4`.
- Our unconditional exponential `DAGRes` length–space trade-off uses the explicit `d`-stage
  iterated-spine DAG `iterSpineDAG m d` with `2-XOR` substitution (`6`-CNF, `N = Θ(d³)` variables,
  `O(N)` length, `O(N^{1/3})` space, and `2 ^ Ω(N^{1/3})` length penalty below the space
  threshold), complementing the constant-space polynomial trade-offs on `csTradeoffDAG` and
  `bbiFormula n c`. As noted in `PNP.ResolutionTimeSpaceTradeoffAtlas`, the Beame–Beck–Impagliazzo
  superpolynomial length lower bound for *superlinear* total space remains conditional on the
  formula-specific narrow-chain hardness hypothesis.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResolutionSizeSpaceTradeoffsBenSassonAtlas

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.TreeCPDensityCore (tri)
open PNP.BenSassonTreeVsDAGSpaceCore
open PNP.BenSassonTreeSpaceLowerBounds
open PNP.BenSassonDAGSizeSpaceTradeoffs
open PNP.ResolutionTimeSpaceTradeoffAtlas
open PNP.ResolutionDepthComplexityAtlas

/-- **Pillar 1 (`tree_vs_dag_space_core_pillar`):**
Exact Strahler characterization of `TreeResBBProof` clause space, compilation into general `DAGRes`
blackboard proofs with `DAGResSpace ≤ TreeResSpace + 1`, the pebbling hierarchy
`BWPeb ≤ BlackPeb ≤ RevPeb`, and exact black-pebbling lower bounds `h ≤ s` on pyramids `pyrPebDAG h`
and complete binary trees `treePebDAG h`. -/
theorem tree_vs_dag_space_core_pillar :
    (∀ {n : Nat} (cnf : CNF n),
      (∀ t : TreeResProof cnf,
        ∃ b : TreeResBBProof cnf, b.clauseSpace = strahlerRank (treeResToBinTree t.tree)) ∧
      (∀ b : TreeResBBProof cnf,
        ∃ t : TreeResProof cnf, strahlerRank (treeResToBinTree t.tree) ≤ b.clauseSpace)) ∧
    (∀ {n : Nat} {cnf : CNF n} (b : TreeResBBProof cnf),
      (∃ π : ResSpaceProof cnf, resClauseSpace π ≤ b.clauseSpace + 1) ∧
      (∃ π : ResConfigProof cnf, π.clauseSpace ≤ b.clauseSpace + 1)) ∧
    (∀ {G : PebDAG} {s : Nat} {P Q : Finset (Fin G.numVerts)},
      RevPebReachDAG G s P Q → BlackPebReachDAG G s P Q) ∧
    (∀ {G : PebDAG} {s : Nat},
      BlackPebReachDAG G s ∅ {G.sink} → bwPebCost G ≤ s) ∧
    (∀ (h : Nat) (hh : 1 ≤ h) {s : Nat},
      BlackPebReachDAG (pyrPebDAG h hh) s ∅ {(pyrPebDAG h hh).sink} → h ≤ s) ∧
    (∀ (h : Nat) (hh : 1 ≤ h) {s : Nat},
      BlackPebReachDAG (treePebDAG h hh) s ∅ {(treePebDAG h hh).sink} → h ≤ s) :=
  ⟨fun cnf =>
     let h := treeRes_clauseSpace_eq_strahler cnf
     ⟨fun t => let ⟨b, hb, _, _⟩ := h.1 t; ⟨b, hb⟩,
      fun b => let ⟨t, ht, _⟩ := h.2 b; ⟨t, ht⟩⟩,
   fun b => dagResSpace_le_treeResSpace b,
   fun h => revPeb_implies_blackPeb h,
   fun h => (blackPeb_implies_bwPeb h).2,
   fun h hh _ hr => pyrPebDAG_blackPeb_lb h hh hr,
   fun h hh _ hr => treePebDAG_blackPeb_lb h hh hr⟩

/-- **Pillar 2 (`treeRes_pebbling_lb_pillar`):**
Exact black-pebbling lower bound for `TreeRes` on `pebORCNF G`, linear-length width-`≤ 4` `DAGRes`
refutation of every `pebORCNF G`, and the resulting `Ω(√N)` space / `2 ^ Ω(√N)` size `TreeRes`
lower bounds on pyramids `pyrPebDAG h` and `Ω(log N)` space / `2 ^ (h - 1)` size lower bounds on
complete binary trees `treePebDAG h`. -/
theorem treeRes_pebbling_lb_pillar :
    (∀ G : PebDAG,
      (∀ π : TreeResProof (pebORCNF G),
        BlackPebReachDAG G (strahlerRank (treeResToBinTree π.tree)) ∅ {G.sink}) ∧
      (∀ b : TreeResBBProof (pebORCNF G),
        BlackPebReachDAG G b.clauseSpace ∅ {G.sink})) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      let G := pyrPebDAG h hh
      cnfWidth (pebORCNF G) ≤ 4 ∧
      CNF.Unsatisfiable (pebORCNF G) ∧
      G.numVerts = tri h ∧
      (∃ π : ResConfigProof (pebORCNF G), π.length ≤ 10 * G.numVerts + 4 ∧ π.maxWidth ≤ 4) ∧
      (∃ π : DAGResProof (pebORCNF G), π.size ≤ 10 * G.numVerts + 5 ∧ π.width ≤ 4) ∧
      (∀ π : TreeResProof (pebORCNF G),
        h ≤ strahlerRank (treeResToBinTree π.tree) ∧ 2 ^ (h - 1) ≤ π.tree.leaves) ∧
      (∀ b : TreeResBBProof (pebORCNF G), h ≤ b.clauseSpace)) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      let G := treePebDAG h hh
      (∀ π : TreeResProof (pebORCNF G),
        h ≤ strahlerRank (treeResToBinTree π.tree) ∧ 2 ^ (h - 1) ≤ π.tree.leaves) ∧
      (∀ b : TreeResBBProof (pebORCNF G), h ≤ b.clauseSpace)) :=
  ⟨fun G => treeRes_pebORCNF_to_blackPeb G,
   fun h hh =>
     let hpyr := pebORCNF_pyr_treeRes_space_and_size_lb h hh
     let hlin := pebORCNF_linear_dagRes_ub (pyrPebDAG h hh)
     ⟨hpyr.1, hpyr.2.1, rfl, hlin.1, hlin.2, hpyr.2.2.2.1, hpyr.2.2.2.2⟩,
   fun h hh => pebORCNF_tree_treeRes_space_and_size_lb h hh⟩

/-- **Pillar 3 (`tree_vs_dag_separation_pillar`):**
Strict unconditional `TreeRes` vs. `DAGRes` clause-space separation on `lineXorCNF` (`O(1)` space
`≤ 8` in `DAGRes` vs. arbitrarily large `Ω(log N)` space in `TreeRes`), together with the universal
Esteban–Torán / Ben-Sasson `TreeRes` space–size relations and `TreeRes` size–space trade-off on
`csTradeoffDAG`. -/
theorem tree_vs_dag_separation_pillar :
    (∀ K : Nat,
      let h := 2 ^ K
      cnfWidth (lineXorCNF h) ≤ 4 ∧
      CNF.Unsatisfiable (lineXorCNF h) ∧
      (∃ π : ResConfigProof (lineXorCNF h),
        π.clauseSpace ≤ 8 ∧ π.maxWidth ≤ 4 ∧ π.length = 12 * h + 7) ∧
      (∃ π : ResSpaceProof (lineXorCNF h),
        resClauseSpace π ≤ 8 ∧ π.steps.length = 12 * h + 7) ∧
      (∀ b : TreeResBBProof (lineXorCNF h), K < b.clauseSpace) ∧
      (∀ π : TreeResProof (lineXorCNF h), K < strahlerRank (treeResToBinTree π.tree))) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : TreeResProof cnf),
      let s := strahlerRank (treeResToBinTree π.tree)
      s ≤ Nat.log2 π.tree.leaves + 1 ∧
      s ≤ Nat.log2 π.tree.size + 1 ∧
      2 ^ (s - 1) ≤ π.tree.leaves ∧
      π.tree.leaves ≤ π.tree.size ∧
      (∃ b : ResSpaceProof cnf, resClauseSpace b ≤ s + 1 ∧ b.steps.length ≤ 2 * π.tree.size) ∧
      (∃ p : ResConfigProof cnf, p.clauseSpace ≤ s + 1 ∧ p.length ≤ 2 * π.tree.size)) ∧
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
        (π : TreeResProof (pebXorCNF (csTradeoffDAG k L m hk hL hm))) (q : Nat),
      q * (2 * (strahlerRank (treeResToBinTree π.tree) + 1)) < m →
      q * ((k - 2 * (strahlerRank (treeResToBinTree π.tree) + 1)) * L - 1) < 2 * π.tree.size) :=
  ⟨fun K => treeRes_vs_dagRes_clauseSpace_separation K,
   fun π => treeRes_space_size_universal π,
   fun k L m hk hL hm π q hq => treeRes_size_space_tradeoff_cs k L m hk hL hm π q hq⟩

/-- **Pillar 4 (`dagRes_exponential_tradeoff_pillar`):**
Unconditional exponential `DAGRes` (and `TreeRes`) length–space trade-offs on the iterated-spine
family `pebXorCNF (iterSpineDAG m d)`: simultaneous `O(N)` length and `O(d) = O(N^{1/3})` clause
space separately, against exponential length `> 2 ^ d` (`2 ^ Ω(N^{1/3})`) whenever clause space is
restricted to `≤ 2 * d + 30`. -/
theorem dagRes_exponential_tradeoff_pillar :
    (∀ (d : Nat) (hd : 1 ≤ d),
      let m := 6 * (2 * d + 30) + 1
      let hm : 1 ≤ m := by omega
      let G := iterSpineDAG m d hm hd
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      CNF.Unsatisfiable (pebXorCNF G) ∧
      G.numVerts = 1 + m + d * (m * m) ∧
      (∃ p1 : ResConfigProof (pebXorCNF G), p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
      (∃ p2 : ResConfigProof (pebXorCNF G), p2.clauseSpace ≤ 2 * d + 30 ∧ p2.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G), π.clauseSpace ≤ 2 * d + 30 → 2 ^ d < π.length) ∧
      (∀ π : ResSpaceProof (pebXorCNF G), resClauseSpace π ≤ 2 * d + 30 → 2 ^ d < π.steps.length)) ∧
    (∀ (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d),
      let G := iterSpineDAG m d hm hd
      (∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat), 1 ≤ q →
        (q + 1) * (2 * π.clauseSpace) < m → q ^ d * (m - 2 * π.clauseSpace - 1) < π.length) ∧
      (∀ (π : ResSpaceProof (pebXorCNF G)) (q : Nat), 1 ≤ q →
        (q + 1) * (2 * resClauseSpace π) < m →
          q ^ d * (m - 2 * resClauseSpace π - 1) < π.steps.length)) ∧
    (∀ (m d : Nat) (hm : 1 ≤ m) (hd : 1 ≤ d)
        (π : TreeResProof (pebXorCNF (iterSpineDAG m d hm hd)))
        (π_bb : TreeResBBProof (pebXorCNF (iterSpineDAG m d hm hd))),
      strahlerRank (treeResToBinTree π.tree) ≤ π_bb.clauseSpace →
      ∀ (q : Nat), 1 ≤ q → (q + 1) * (2 * (π_bb.clauseSpace + 1)) < m →
        q ^ d * (m - 2 * (π_bb.clauseSpace + 1) - 1) < 2 * π.tree.size) :=
  ⟨fun d hd => ben_sasson_dagRes_exponential_size_space_tradeoff d hd,
   fun m d hm hd =>
     let h := iterSpine_dagRes_exp_tradeoff m d hm hd
     ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
   fun m d hm hd π π_bb hmatch q hq1 hq =>
     iterSpine_treeRes_exp_tradeoff m d hm hd π π_bb hmatch q hq1 hq⟩

/-- Complete package bundling all pillars of the Ben-Sasson (2009) Resolution size–space trade-off
theory together with the regime map and published Resolution space, time–space, depth, and Strahler
atlases. -/
structure BenSassonSizeSpaceAtlasPackage : Prop where
  -- Pillar 1: TreeRes vs. DAGRes clause space, Strahler duality, and black/rev/BW pebbling core.
  core : type_of% @tree_vs_dag_space_core_pillar
  -- Pillar 2: Exact black-pebbling TreeRes lower bounds on `pebORCNF` (pyramids & trees).
  treePebblingLB : type_of% @treeRes_pebbling_lb_pillar
  -- Pillar 3: Strict TreeRes vs. DAGRes clause-space separation & universal TreeRes space–size bounds.
  treeVsDagSep : type_of% @tree_vs_dag_separation_pillar
  -- Pillar 4: Exponential DAGRes (and TreeRes) length–space trade-offs on `iterSpineDAG`.
  dagExpTradeoff : type_of% @dagRes_exponential_tradeoff_pillar
  -- Pillar 5: Formal distinction between pebbling clause-space, width–space, and total-space regimes.
  regimeDistinction : type_of% @resolution_space_tradeoff_regime_distinction
  -- Context: Published Resolution time–space trade-off grand atlas (BBI + pebbling + algebraic).
  timeSpaceAtlas : type_of% @resolution_time_space_tradeoff_grand_atlas
  -- Context: Published Resolution depth complexity grand atlas (Urquhart + depth–space bridge).
  depthAtlas : type_of% @resolution_depth_complexity_grand_atlas
  -- Context: Published Esteban–Torán tight logarithmic tree-space bound on complete binary trees.
  strahlerTight : type_of% @completeBinaryTree_requires_log_treeSpace

/-- **Ben-Sasson (2009) Resolution Size–Space Trade-Offs Grand Atlas
(`ben_sasson_size_space_tradeoffs_grand_atlas`):**
all five pillars of Ben-Sasson's tree-like and DAG Resolution size–space trade-off theory, together
with the published time–space, depth, and Strahler-rank atlases, hold unconditionally. -/
theorem ben_sasson_size_space_tradeoffs_grand_atlas : BenSassonSizeSpaceAtlasPackage where
  core := tree_vs_dag_space_core_pillar
  treePebblingLB := treeRes_pebbling_lb_pillar
  treeVsDagSep := tree_vs_dag_separation_pillar
  dagExpTradeoff := dagRes_exponential_tradeoff_pillar
  regimeDistinction := resolution_space_tradeoff_regime_distinction
  timeSpaceAtlas := resolution_time_space_tradeoff_grand_atlas
  depthAtlas := resolution_depth_complexity_grand_atlas
  strahlerTight := completeBinaryTree_requires_log_treeSpace

end PNP.ResolutionSizeSpaceTradeoffsBenSassonAtlas
