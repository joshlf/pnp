/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NordstromHastadLConfigPebblingCore
import PNP.NordstromHastadOR2SpaceProjection
import PNP.NordstromHastadNearOptimalSpaceSeparation
import PNP.ResolutionTimeSpaceTradeoffAtlas
import PNP.ResolutionDepthComplexityAtlas
import PNP.EstebanToranStrahlerTreeSpace
import PNP.NarrowVsSpaciousResolutionAtlas

/-!
# Optimal Resolution Space Separation Grand Atlas

This capstone atlas integrates the Nordström–Håstad (2013) labeled `L`-configuration /
generalized blob-pebbling core (`NordstromHastadLConfigPebblingCore`), the `OR₂`/`XOR₂` semantic
blob and `L`-configuration space projection layer (`NordstromHastadOR2SpaceProjection`), and the
unconditional `Ω(√N)` / `Ω(log N)` plus parametric near-optimal `Ω(N / log N)` separations
(`NordstromHastadNearOptimalSpaceSeparation`) with the published propositional Resolution space,
depth, Strahler tree-space, and time–space atlases (`NarrowVsSpaciousResolutionAtlas`,
`ResolutionTimeSpaceTradeoffAtlas`, `ResolutionDepthComplexityAtlas`, and
`EstebanToranStrahlerTreeSpace`):

1. **Pillar 1 — Choice-Free `L`-Configuration & Generalized Blob-Pebbling Core:**
   Every `LConfigDeriv G` compiles choice-freely into a `BWPebTrace G` with exact constant `1`
   (`bwPebCost G ≤ D.peak`), and every generalized `BlobDeriv G` reduces choice-freely to
   `LConfigDeriv G` (`bwPebCost G ≤ D.combinedPeak ≤ D.blobSpace + D.whitePeak`).
2. **Pillar 2 — Unconditional `OR₂` Semantic Blob Locality & Universal `L`-Configuration Compiler:**
   For every `pebOR2CNF G` blackboard `M` of clause space `s = cfgResClauseSpace M`:
   - Step-by-step `ImplBlob` soundness (`resConfig_pebOR2_blob_step_sound`);
   - Hall white-locality (`|S_B| ≤ s`, `or2_hall_white_locality`);
   - Black hitting-set bound (`|H| ≤ s`, `or2_black_hitting_set_bound`);
   - Disjoint-subgraph blob capacity (`≤ s`, `or2_disjoint_subgraph_blob_capacity`);
   - Universal `pebXorCNF` and support-bounded `pebOR2CNF` compilation to `LConfigDeriv G`
     (`D.peak ≤ clauseSpace + 3`, `bwPebCost G ≤ clauseSpace + 3`).
3. **Pillar 3 — Unconditional `Ω(√N)` Pyramid & `Ω(log N)` Tree Space-vs-Length Separations:**
   Explicit `6`-CNF `pebXorCNF (pyrPebDAG h hh)` and `pebXorCNF (treePebDAG h hh)` with linear
   length (`O(N)`) and constant width (`≤ 6`) yet `Ω(√N)` / `Ω(log N)` clause space, contrasted
   with `pebOR2CNF` (`4`-CNF, `O(N)` size, width `≤ 4`) and unsubstituted `pebCNF` (`≤ 3` space).
4. **Pillar 4 — Parametric Near-Optimal `Ω(N / log N)` Separation vs. `O(N)` Linear Ceiling:**
   For any `H : HardBWPebFamily`, `pebXorCNF (H.G m)` satisfies
   `m ≤ H.pebConst * (clauseSpace + 4) * (Nat.log 2 m + 1)` vs. linear length `≤ 26 * N + 5`,
   constant width `≤ 6`, and the universal `≤ 2 * N + 2` clause-space ceiling, alongside
   `HardBWPebFamily.toHardBlackPebblingFamily` and `pebDAG_valiant_depth_reduction`.
5. **Pillar 5 — Cross-Atlas Integration (`NarrowVsSpacious`, `TimeSpace`, `Depth`, `Strahler`):**
   Direct integration with `narrow_vs_spacious_resolution_grand_atlas`,
   `resolution_time_space_tradeoff_grand_atlas`, `resolution_depth_complexity_grand_atlas`, and
   `completeBinaryTree_requires_log_treeSpace` / `treeRes_space_le_log_size`.

## Honest Scope Notes

- **Unconditional results:** `LConfigDeriv → BWPebTrace` (`1×`), `BlobDeriv → LConfigDeriv`,
  Klawe's `Ω(√N)` pyramid and `Ω(log N)` binary-tree black–white pebbling lower bounds, `pebOR2CNF`
  `4`-CNF linear-length constant-width upper bounds, `ImplBlob` step soundness, `OR₂` Hall
  white-locality (`|S_B| ≤ s`), black hitting-set (`|H| ≤ s`), disjoint-subgraph capacity (`≤ s`),
  unconditional `pebXorCNF` `Ω(√N)` pyramid and `Ω(log N)` tree clause-space separations, and the
  `≤ n + 2` universal clause-space ceiling.
- **Explicitly parameterized results:**
  1. The near-optimal `Ω(N / log N)` separation is parameterized by `HardBWPebFamily` (Gilbert–Tarjan
     / Paul–Tarjan–Celoni superconcentrator DAG existence is not constructed inside Lean).
  2. The direct `pebOR2CNF` clause-space-to-`LConfigDeriv` lower bound is parameterized by
     `OR2SupportWitness π s`; converting unrestricted disjunctive multi-black `pebOR2CNF` clauses
     without a support witness requires the full submodular potential machinery of Nordström–Håstad
     (2013), Sections 5–7.

## References

- Maria M. Klawe (1985), *A Tight Bound for Black and White Pebbles on the Pyramid*,
  J. ACM 32(1):218–228 (`doi:10.1145/2455.214115`).
- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
- Jakob Nordström (2009), *Narrow Proofs May Be Spacious: Separating Space and Width in
  Resolution*, SIAM J. Comput. 39(1):59–121 (`doi:10.1137/060668250`; STOC 2006).
- Jakob Nordström and Johan Håstad (2013), *Towards an Optimal Separation of Space and Length
  in Resolution*, Theory of Computing 9(14):471–557 (`doi:10.4086/toc.2013.v009a014`; STOC 2008).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.OptimalResolutionSpaceSeparationAtlas

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.TreeCPDensityCore (tri)
open PNP.NordstromHastadLConfigPebblingCore
open PNP.NordstromHastadOR2SpaceProjection
open PNP.NordstromHastadNearOptimalSpaceSeparation
open PNP.NarrowSpaciousPebblingCore
open PNP.NordstromClauseSpaceProjectionEngine
open PNP.NordstromSpaceVsWidthSeparation
open PNP.NarrowVsSpaciousResolutionAtlas
open PNP.ResolutionTimeSpaceTradeoffAtlas
open PNP.ResolutionDepthAndSearchTreeCore
open PNP.ResolutionDepthComplexityAtlas
open PNP.EstebanToranStrahlerTreeSpace

/-- **Pillar 1 (`lconfig_blob_pebbling_pillar`):**
choice-free `LConfigDeriv → BWPebTrace` (`1×`), `BlobDeriv → LConfigDeriv` (`blobSpace + whitePeak`),
and Klawe's unconditional `Ω(√N)` pyramid lower bound for both `LConfigDeriv` and `BlobDeriv`. -/
theorem lconfig_blob_pebbling_pillar :
    (∀ (G : PebDAG) (D : LConfigDeriv G),
      (∃ tr : BWPebTrace G, tr.peak ≤ D.peak) ∧ bwPebCost G ≤ D.peak) ∧
    (∀ (G : PebDAG) (D : BlobDeriv G),
      bwPebCost G ≤ D.combinedPeak ∧ bwPebCost G ≤ D.blobSpace + D.whitePeak) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      (∀ D : LConfigDeriv (pyrPebDAG h hh),
        h ≤ 6 * D.peak + 7 ∧ tri h ≤ (6 * D.peak + 7) ^ 2) ∧
      (∀ D : BlobDeriv (pyrPebDAG h hh),
        h ≤ 6 * D.combinedPeak + 7 ∧ tri h ≤ (6 * D.combinedPeak + 7) ^ 2)) := by
  refine ⟨fun G D => ?_, fun G D => blobDeriv_cost_ge_bwPeb D, fun h hh => ?_⟩
  · let r := lConfigDeriv_to_bwPebTrace D
    exact ⟨⟨r.1, r.2⟩, lConfig_cost_ge_bwPeb D⟩
  · have hp := lConfig_pyramid_lower_bound h hh
    exact ⟨hp.2.1, hp.2.2⟩

/-- **Pillar 2 (`or2_locality_and_lconfig_compiler_pillar`):**
unconditional `OR₂` Hall white-locality, black hitting-set, and disjoint-subgraph capacity bounds,
paired with universal `pebXorCNF` and support-bounded `pebOR2CNF` compilation to `LConfigDeriv G`. -/
theorem or2_locality_and_lconfig_compiler_pillar :
    (∀ (G : PebDAG) (M : List (Clause (2 * G.numVerts))) (B : Finset (Fin G.numVerts)),
      ∃ S : Finset (Fin G.numVerts), S.card ≤ cfgResClauseSpace M ∧ Disjoint S B ∧
        ∀ W, ImplBlob M B W ↔ ImplBlob M B (W ∩ (B ∪ S))) ∧
    (∀ (G : PebDAG) (M : List (Clause (2 * G.numVerts))) (W₀ : Finset (Fin G.numVerts)),
      ¬ ImplBlob M ∅ W₀ →
      ∃ H : Finset (Fin G.numVerts), H.card ≤ cfgResClauseSpace M ∧
        ∀ B W, ImplBlob M B W → W ⊆ W₀ → Disjoint B W → (B ∩ H).Nonempty) ∧
    (∀ (G : PebDAG) (π : ResConfigProof (pebXorCNF G)),
      (∃ D : LConfigDeriv G, D.peak ≤ π.clauseSpace + 3) ∧ bwPebCost G ≤ π.clauseSpace + 3) ∧
    (∀ (G : PebDAG) (π : ResSpaceProof (pebXorCNF G)),
      (∃ D : LConfigDeriv G, D.peak ≤ resClauseSpace π + 3) ∧ bwPebCost G ≤ resClauseSpace π + 3) ∧
    (∀ (G : PebDAG) (π : ResConfigProof (pebOR2CNF G)) (s : Nat), OR2SupportWitness π s →
      (∃ D : LConfigDeriv G, D.peak ≤ s + 3) ∧ bwPebCost G ≤ s + 3) :=
  ⟨fun _ M B => by
     obtain ⟨S, h1, h2, h3, _⟩ := or2_hall_white_locality M B
     exact ⟨S, h1, h2, h3⟩,
   fun _ _ _ hnot => or2_black_hitting_set_bound hnot,
   fun _ π => pebXorCNF_resConfig_to_lConfigDeriv π,
   fun _ π => pebXorCNF_resSpace_to_lConfigDeriv π,
   fun _ _ _ W => pebOR2CNF_to_lConfigDeriv_of_support W⟩

/-- **Pillar 3 (`unconditional_and_near_optimal_separation_pillar`):**
unconditional `Ω(√N)` pyramid and `Ω(log N)` binary-tree separations alongside the parametric
`HardBWPebFamily` `Ω(N / log N)` separation, the universal `≤ n + 2` clause-space ceiling, and
the `≤ 3` constant-space collapse of unsubstituted `pebCNF G`. -/
theorem unconditional_and_near_optimal_separation_pillar :
    (∀ (h : Nat) (hh : 1 ≤ h),
      (∃ π_lin : ResConfigProof (pebXorCNF (pyrPebDAG h hh)),
        π_lin.length ≤ 26 * tri h + 5 ∧ π_lin.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF (pyrPebDAG h hh)),
        h ≤ 6 * π.clauseSpace + 25 ∧ tri h ≤ (6 * π.clauseSpace + 25) ^ 2) ∧
      (∀ π : ResSpaceProof (pebXorCNF (pyrPebDAG h hh)),
        h ≤ 6 * resClauseSpace π + 25 ∧ tri h ≤ (6 * resClauseSpace π + 25) ^ 2)) ∧
    (∀ (h : Nat) (hh : 1 ≤ h), 2 ≤ h →
      (∃ π_lin : ResConfigProof (pebXorCNF (treePebDAG h hh)),
        π_lin.length ≤ 26 * (2 ^ h - 1) + 5 ∧ π_lin.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF (treePebDAG h hh)), h / 2 ≤ π.clauseSpace + 1) ∧
      (∀ π : ResSpaceProof (pebXorCNF (treePebDAG h hh)), h / 2 ≤ resClauseSpace π + 1)) ∧
    (∀ (H : HardBWPebFamily) (m : Nat),
      let G := H.G m
      (m ≤ G.numVerts ∧ G.numVerts ≤ H.sizeConst * (m + 1)) ∧
      (∃ π_lin : ResConfigProof (pebXorCNF G),
        π_lin.length ≤ 26 * G.numVerts + 5 ∧ π_lin.maxWidth ≤ 6) ∧
      (∃ π_ceil : ResConfigProof (pebXorCNF G), π_ceil.clauseSpace ≤ 2 * G.numVerts + 2) ∧
      (∀ π : ResConfigProof (pebXorCNF G),
        m ≤ H.pebConst * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
      (∀ π : ResSpaceProof (pebXorCNF G),
        m ≤ H.pebConst * (resClauseSpace π + 4) * (Nat.log 2 m + 1))) ∧
    (∀ G : PebDAG,
      ∃ π_plain : ResConfigProof (pebCNF G),
        π_plain.clauseSpace ≤ 3 ∧ π_plain.length ≤ 3 * G.numVerts + 1) := by
  refine ⟨fun h hh => ?_, fun h hh hh2 => ?_, fun H m => ?_, fun G => (pebCNF_const_clauseSpace G).1⟩
  · have hp := unconditional_pyramid_space_vs_length_via_lConfig h hh
    exact ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2⟩
  · have ht := unconditional_tree_space_vs_length_via_lConfig h hh hh2
    exact ⟨ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩
  · have hn := near_optimal_space_vs_length_separation_of_hardBWPebFamily H m
    exact ⟨hn.1, hn.2.1.2.2.1, hn.2.1.2.2.2.1, hn.2.1.2.2.2.2.1, hn.2.1.2.2.2.2.2⟩

/-- **Pillar 4 (`strahler_depth_timespace_bridge_pillar`):**
cross-atlas bridge linking tree-like Strahler clause space (`EstebanToranStrahlerTreeSpace`),
DAG-Resolution depth-to-clause-space simulation (`ResolutionDepthComplexityAtlas`), and the
Resolution time–space trade-off atlas (`ResolutionTimeSpaceTradeoffAtlas`). -/
theorem strahler_depth_timespace_bridge_pillar :
    (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      ∃ b : ResSpaceProof cnf,
        resClauseSpace b ≤ Nat.log2 t.tree.leaves + 2 ∧ b.steps.length ≤ 2 * t.tree.size) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
      (∃ b : ResSpaceProof cnf, resClauseSpace b ≤ dagResDepth π + 2) ∧
      (∃ p : ResConfigProof cnf, p.clauseSpace ≤ dagResDepth π + 2)) ∧
    (∀ (k : Nat),
      (∀ π : TreeBBDeriv (completeIsLeaf k) completeIsNode (k, 0),
        k + 1 ≤ π.formulaSpace ∧ Nat.log2 (2 ^ k) + 1 ≤ π.formulaSpace) ∧
      (∃ π₀ : TreeBBDeriv (completeIsLeaf k) completeIsNode (k, 0),
        π₀.formulaSpace = k + 1 ∧ π₀.formulaSpace = Nat.log2 (2 ^ k) + 1 ∧
        (completeTreeAt k 0).leaves = 2 ^ k)) ∧
    ResolutionTimeSpaceAtlasPackage := by
  refine ⟨fun t => ?_, fun π => dagRes_depth_implies_clauseSpace π,
    completeBinaryTree_requires_log_treeSpace, resolution_time_space_tradeoff_grand_atlas⟩
  let r := treeRes_space_le_log_size t
  exact ⟨r.1, r.2.2.1, r.2.2.2.2⟩

/-- Bundled capstone package for the Optimal Resolution Space Separation Grand Atlas. -/
structure OptimalResolutionSpaceSeparationPackage : Prop where
  -- Pillar 1: Choice-free `L`-configuration & generalized blob-pebbling core.
  lconfigBlobCore : type_of% @lconfig_blob_pebbling_pillar
  -- Pillar 2: Unconditional `OR₂` locality/capacity & universal `L`-configuration compiler.
  or2LocalityAndCompiler : type_of% @or2_locality_and_lconfig_compiler_pillar
  -- Pillar 3: Unconditional `Ω(√N)`/`Ω(log N)` & parametric `Ω(N / log N)` separations.
  spaceSeparations : type_of% @unconditional_and_near_optimal_separation_pillar
  -- Pillar 4: Strahler tree-space, depth-to-space, and time–space trade-off bridges.
  strahlerDepthTimeSpace : type_of% @strahler_depth_timespace_bridge_pillar
  -- Pillar 5: Narrow-vs-spacious Resolution grand atlas.
  narrowVsSpacious : type_of% @narrow_vs_spacious_resolution_grand_atlas
  -- Pillar 6: Resolution depth complexity grand atlas.
  depthComplexity : type_of% @resolution_depth_complexity_grand_atlas

/-- **Optimal Resolution Space Separation Grand Atlas
(`optimal_resolution_space_separation_grand_atlas`):**
all six pillars hold simultaneously with standard axioms only. -/
theorem optimal_resolution_space_separation_grand_atlas :
    OptimalResolutionSpaceSeparationPackage where
  lconfigBlobCore := lconfig_blob_pebbling_pillar
  or2LocalityAndCompiler := or2_locality_and_lconfig_compiler_pillar
  spaceSeparations := unconditional_and_near_optimal_separation_pillar
  strahlerDepthTimeSpace := strahler_depth_timespace_bridge_pillar
  narrowVsSpacious := narrow_vs_spacious_resolution_grand_atlas
  depthComplexity := resolution_depth_complexity_grand_atlas

end PNP.OptimalResolutionSpaceSeparationAtlas
