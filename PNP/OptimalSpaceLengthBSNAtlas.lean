/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSNOptimalNOverLogNSeparation
import PNP.SuperconcentratorPebblingAtlas
import PNP.NarrowVsSpaciousResolutionAtlas
import PNP.ResolutionSizeSpaceTradeoffsBenSassonAtlas
import PNP.UnifiedPropositionalSpaceABSRWAtlas
import PNP.TreeVsDAGNearOptimalResolutionAtlas

/-!
# Capstone Atlas: Ben-Sasson & Nordström (2008) Optimal Separation of Space and Length in Resolution

This capstone atlas packages all four modules formalizing Ben-Sasson & Nordström (*FOCS 2008*,
pp. 709–718, `doi:10.1109/focs.2008.42`) and Nordström (*LMCS* 9(3):15, 2013,
`doi:10.2168/lmcs-9(3:15)2013`), connecting them to the published Resolution space, size–space,
blackboard-space, and tree-vs-DAG atlases:

## Pillars assembled

1. **General `f`-Substituted Pebbling Formulas (`BSNSubstitutionPebblingCore`):**
   - Arbitrary `k`-ary Boolean substitution `pebSubstCNF G f` (`≤ N * 2^(3k) + 2^k` clauses of
     width `≤ 3k`), unsatisfiability (`pebSubstCNF_unsat`), and linear-length constant-width
     refutations across `ResConfigProof`, `DAGResProof`, and `ResSpaceProof`.
   - Non-authoritarian / non-forcing gadget classification `IsNonAuthoritarian` with concrete
     discharges for `xorGadget k` (`k ≥ 2`), `xnorGadget k` (`k ≥ 2`), `eq2Gadget`, and
     `maj3Gadget`.
2. **Universal Clause-Space-to-Black–White-Pebbling Projection (`BSNUniversalSpaceProjectionCore`):**
   - `bsn_nonAuth_clauseSpace_ge_bwPeb`: for EVERY fan-in-2 DAG `G : PebDAG` and EVERY
     non-authoritarian gadget `f`, `bwPebCost G ≤ π.clauseSpace + 3` for every `ResConfigProof`,
     `resClauseSpace π + 3` for every `ResSpaceProof`, and `π.size + 3` for every `DAGResProof`.
   - Sharp authoritarian threshold contrast (`authoritarian_collapses_space`): `idGadget` (`≤ 3`),
     `and2Gadget` (`≤ 9`), `dictator2Gadget` (`≤ 33`), and single-cube gadgets collapse to
     `O(1)` clause space across ALL DAGs.
3. **Tight `Θ(N / log N)` Black–White Pebbling on Linear-Size Superconcentrator Stacks
   (`BSNOptimalNOverLogNSeparation`):**
   - Gilbert–Tarjan / Paul–Tarjan–Celoni black–white interval accounting (`ptc_bw_interval_lemma`)
     yielding `m ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * (Nat.log 2 m + 1)`, paired with the
     matching `O(m / log m)` upper bound (`ptcPebDAG_bw_pebbling_tight`).
4. **Optimal `Ω(N / log N)` Clause-Space vs. `O(N)` Length & `O(1)` Width Separation
   (`bsn_optimal_space_vs_length_width_separation`):**
   - Unconditional separation for EVERY `IsNonAuthoritarian f` on `ptcPebDAG m`, concretely
     instantiated for `xorGadget 2` (`6`-CNF), `eq2Gadget` (`6`-CNF), and `maj3Gadget` (`9`-CNF),
     contrasted with authoritarian `O(1)` collapse on the exact same DAG family.
5. **General Non-Authoritarian Simultaneous Time–Space Trade-Offs:**
   - Length- and space-preserving `XORRefutation` extraction (`bsn_nonAuth_resConfig_to_xorRefutation`)
     lifting exponential (`iterSpineDAG`) and parametric (`csTradeoffDAG`) length–space trade-offs
     from `2-XOR` to EVERY `IsNonAuthoritarian f`.
6. **Pyramid `Ω(√N)` vs. Superconcentrator `Ω(N / log N)` Contrast & Published Atlases:**
   - Direct contrast (`pyramid_vs_superconcentrator_separation_contrast`) between Nordström's
     2009 pyramid `Ω(√N)` separation (`NarrowVsSpaciousResolutionAtlas`) and Ben-Sasson–Nordström's
     2008 optimal `Ω(N / log N)` separation, alongside `ResolutionSizeSpaceTradeoffsBenSassonAtlas`,
     `UnifiedPropositionalSpaceABSRWAtlas`, `TreeVsDAGNearOptimalResolutionAtlas`, and
     `SuperconcentratorPebblingAtlas`.

## Honest scope

- **General-DAG `O(N / log N)` Resolution clause-space ceiling:** On `ptcPebDAG m` itself, both the
  `Ω(m / log m)` black–white pebbling lower bound and matching `O(m / log m)` black-to-black–white
  pebbling upper bound (`ptcPebDAG_bw_pebbling_tight`), as well as the `O(m)`-length width-`O(k)`
  Resolution refutation (`pebSubstCNF_linear_length_const_width`), are proved unconditionally. The
  general Hopcroft–Paul–Valiant (1977) `O(N / log N)` pebbling simulation over arbitrary `PebDAG`s
  (compared against Valiant depth reduction's `O(N log log N / log N)` bound already in
  `SuperconcentratorPebblingAtlas`) and the Esteban–Torán general `O(N / log N)` clause-space
  ceiling over arbitrary linear-length Resolution refutations are not formalized here.
- **Gadget threshold nuance:** `IsNonAuthoritarian f` is proved sufficient for the universal
  `bwPebCost` lower bound (`bsn_nonAuth_clauseSpace_ge_bwPeb`), while concrete single-cube
  authoritarian gadgets (`idGadget`, `and2Gadget`, `dictator2Gadget`) collapse to `O(1)` space;
  as recorded in `authoritarian_collapses_space`, `or2Gadget` is authoritarian under the
  `1`-fixing definition yet `pebOR2CNF` still projects to `bwPebCost`.
- **Small-scale edge values:** All universal theorems hold for all `m : Nat`; asymptotic dominance
  of the `m / (Nat.log 2 m + 1)` bound over the additive `+ 4` slack applies cleanly once `m` is
  sufficiently large.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP

namespace OptimalSpaceLengthBSNAtlas

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.BenSassonDAGSizeSpaceTradeoffs
open PNP.TreeCPDensityCore (tri)
open PNP.BSIWGraphPebblingHardDAGCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.SuperconcentratorGraphCore
open PNP.PTCPebblingExpansionSubgraphCore
open PNP.PTCOmegaNOverLogNPebblingLB
open PNP.SuperconcentratorPebblingAtlas
open PNP.NarrowVsSpaciousResolutionAtlas
open PNP.ResolutionSizeSpaceTradeoffsBenSassonAtlas
open PNP.UnifiedPropositionalSpaceABSRWAtlas
open PNP.TreeVsDAGNearOptimalResolutionAtlas
open PNP.BSNSubstitutionPebblingCore
open PNP.BSNUniversalSpaceProjectionCore
open PNP.BSNOptimalNOverLogNSeparation

/-- **Pillar 1 (`bsn_substitution_pebbling_pillar`):**
general `pebSubstCNF G f` encoding, unsatisfiability, clause-count and width bounds, linear-length
constant-width refutations, and verified non-authoritarian gadget instances (`xorGadget`,
`xnorGadget`, `eq2Gadget`, `maj3Gadget`). -/
theorem bsn_substitution_pebbling_pillar :
    (∀ (G : PebDAG) {k : Nat} (f : (Fin k → Bool) → Bool),
      CNF.Unsatisfiable (pebSubstCNF G f) ∧
      cnfWidth (pebSubstCNF G f) ≤ 3 * k ∧
      (pebSubstCNF G f).length ≤ G.numVerts * 2 ^ (3 * k) + 2 ^ k ∧
      (∃ π : ResConfigProof (pebSubstCNF G f),
        π.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
        π.maxWidth ≤ 3 * k) ∧
      (∃ π : DAGResProof (pebSubstCNF G f),
        π.size ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) + 1 ∧
        π.width ≤ 3 * k) ∧
      (∃ π : ResSpaceProof (pebSubstCNF G f),
        π.steps.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1))) ∧
    (∀ k, 2 ≤ k → IsNonAuthoritarian (xorGadget k)) ∧
    (∀ k, 2 ≤ k → IsNonAuthoritarian (xnorGadget k)) ∧
    IsNonAuthoritarian eq2Gadget ∧
    IsNonAuthoritarian maj3Gadget :=
  ⟨fun G _ f => ⟨pebSubstCNF_unsat G f, cnfWidth_pebSubstCNF_le G f, pebSubstCNF_length_le G f,
      pebSubstCNF_linear_length_const_width G f, pebSubstCNF_dagRes_linear_const_width G f,
      pebSubstCNF_resSpace_linear_const_width G f⟩,
   fun _ hk => xorGadget_isNonAuthoritarian hk,
   fun _ hk => isNonForcing_mono (by omega) (xnorGadget_isNonForcing_pred (by omega)),
   eq2Gadget_isNonAuthoritarian,
   maj3Gadget_isNonAuthoritarian⟩

/-- **Pillar 2 (`bsn_universal_projection_pillar`):**
universal clause-space-to-black–white-pebbling projection (`bwPebCost G ≤ space + 3`) for every
non-authoritarian gadget across `ResConfigProof`, `ResSpaceProof`, and `DAGResProof`, paired with
universal `O(1)` space collapse for single-cube and concrete authoritarian gadgets. -/
theorem bsn_universal_projection_pillar :
    (∀ (G : PebDAG) {k : Nat} {f : (Fin k → Bool) → Bool}, IsNonAuthoritarian f →
      (∀ π : ResConfigProof (pebSubstCNF G f),
        (∃ tr : BWPebTrace G, tr.peak ≤ π.clauseSpace + 3) ∧
        bwPebCost G ≤ π.clauseSpace + 3) ∧
      (∀ π : ResSpaceProof (pebSubstCNF G f),
        (∃ tr : BWPebTrace G, tr.peak ≤ resClauseSpace π + 3) ∧
        bwPebCost G ≤ resClauseSpace π + 3) ∧
      (∀ π : DAGResProof (pebSubstCNF G f), bwPebCost G ≤ π.size + 3)) ∧
    type_of% @authoritarian_collapses_space ∧
    (∀ {k : Nat} (_hk : 1 ≤ k) {f : (Fin k → Bool) → Bool} (ρ : Fin k → Option Bool),
      IsSingleCube f ρ → ∃ B : Nat, ∀ G : PebDAG,
        ∃ π : ResConfigProof (pebSubstCNF G f), π.clauseSpace ≤ B) :=
  ⟨fun _ _ _ hf =>
      ⟨fun π => ⟨bsn_nonAuth_bwPebTrace hf π, bsn_nonAuth_clauseSpace_ge_bwPeb hf π⟩,
       fun π => bsn_nonAuth_resSpace_ge_bwPeb hf π,
       fun π => bsn_nonAuth_dagRes_size_ge_bwPeb hf π⟩,
   authoritarian_collapses_space,
   fun hk _ ρ hcube => ⟨_, fun G => singleCubeGadget_const_clauseSpace hk ρ hcube G⟩⟩

/-- **Pillar 3 (`pyramid_vs_superconcentrator_separation_contrast`):**
contrasts the `Ω(√N)` pyramid space separation (Nordström 2009) against Ben-Sasson &
Nordström's optimal `Ω(N / log N)` superconcentrator separation (`bsn_optimal_space_vs_length_width_separation`),
plus `pebCNF` `O(1)` collapse vs. `O(N / log N)` black–white pebbling bounds. -/
theorem pyramid_vs_superconcentrator_separation_contrast :
    (∀ (h : Nat) (hh : 1 ≤ h),
      let G := pyrPebDAG h hh
      G.numVerts = tri h ∧
      h ≤ 6 * bwPebCost G + 7 ∧
      (∃ π : DAGResProof (pebXorCNF G), π.size ≤ 26 * tri h + 6 ∧ π.width ≤ 6) ∧
      (∀ π : ResSpaceProof (pebXorCNF G),
        h ≤ 6 * resClauseSpace π + 25 ∧ tri h ≤ (6 * resClauseSpace π + 25) ^ 2)) ∧
    (∀ m : Nat,
      let G := ptcPebDAG m
      m ≤ G.numVerts ∧ G.numVerts ≤ 205002 * (m + 1) ∧
      m ≤ 2 * (bwPebCost G + 1) * (Nat.log 2 m + 1) ∧
      bwPebCost G ≤ 206000 * (m / (Nat.log 2 m + 1) + 1) + 4) ∧
    (∀ {k : Nat} {f : (Fin k → Bool) → Bool}, IsNonAuthoritarian f → ∀ m : Nat,
      let G := ptcPebDAG m
      let F := pebSubstCNF G f
      cnfWidth F ≤ 3 * k ∧ CNF.Unsatisfiable F ∧
      (∃ π : ResConfigProof F,
        π.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
        π.maxWidth ≤ 3 * k) ∧
      (∀ π : ResConfigProof F, m ≤ 2 * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
      (∀ π : ResSpaceProof F, m ≤ 2 * (resClauseSpace π + 4) * (Nat.log 2 m + 1))) ∧
    (∀ m : Nat,
      (∃ π : ResConfigProof (pebCNF (ptcPebDAG m)),
        π.clauseSpace ≤ 3 ∧ π.length ≤ 3 * (ptcPebDAG m).numVerts + 1) ∧
      (∃ π' : ResSpaceProof (pebCNF (ptcPebDAG m)),
        resClauseSpace π' ≤ 3 ∧ π'.steps.length ≤ 3 * (ptcPebDAG m).numVerts + 1)) := by
  have hnar := narrow_vs_spacious_resolution_grand_atlas
  refine ⟨fun h hh => ⟨rfl, hnar.2.2.1 h hh⟩, ptcPebDAG_bw_pebbling_tight, ?_,
    fun m => hnar.2.2.2.2.1.2.2 (ptcPebDAG m)⟩
  intro k f hf m
  have h := bsn_optimal_space_vs_length_width_separation hf m
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-- Complete package bundling Pillars 1–3 of the Ben-Sasson & Nordström (2008) formalization with
simultaneous non-authoritarian time–space trade-offs, pyramid-vs-superconcentrator contrast, and
published Resolution space/trade-off atlases. -/
structure OptimalSpaceLengthBSNPackage : Prop where
  -- Pillar 1: general `pebSubstCNF G f` encoding, linear length / constant width UB, gadgets.
  substitutionCore : type_of% @bsn_substitution_pebbling_pillar
  -- Pillar 2: universal `IsNonAuthoritarian` BW-pebbling projection and authoritarian collapse.
  universalProjection : type_of% @bsn_universal_projection_pillar
  -- Pillar 3: superconcentrator BW bottleneck & tight `Θ(N / log N)` BW pebbling on `ptcPebDAG`.
  tightBWPebbling : type_of% @ptcPebDAG_bw_pebbling_tight
  -- Pillar 4: optimal `Ω(N / log N)` space vs. `O(N)` length / `O(1)` width separation.
  optimalSeparation :
    ∀ {k : Nat} {f : (Fin k → Bool) → Bool}, IsNonAuthoritarian f → ∀ m : Nat,
      type_of% (@bsn_optimal_space_vs_length_width_separation k f _ m)
  -- Concrete `xorGadget 2`, `eq2Gadget`, and `maj3Gadget` optimal separations + authoritarian contrast.
  concreteAndCollapse :
    type_of% @bsn_optimal_sep_xor2 ∧
    type_of% @bsn_optimal_sep_eq2 ∧
    type_of% @bsn_optimal_sep_maj3 ∧
    type_of% @bsn_ptc_authoritarian_collapse_contrast
  -- Pillar 5: general non-authoritarian simultaneous exponential & parametric time–space trade-offs.
  nonAuthTradeoffs :
    (∀ {k : Nat} {f : (Fin k → Bool) → Bool}, IsNonAuthoritarian f →
      ∀ (d : Nat) (hd : 1 ≤ d),
        let m := 6 * (2 * d + 30) + 1
        let G := iterSpineDAG m d (by omega) hd
        let F := pebSubstCNF G f
        (∃ p1 : ResConfigProof F,
          p1.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
          p1.maxWidth ≤ 3 * k) ∧
        (∀ π : ResConfigProof F, π.clauseSpace ≤ 2 * d + 30 → 2 ^ d < π.length) ∧
        (∀ π : ResSpaceProof F, resClauseSpace π ≤ 2 * d + 30 → 2 ^ d < π.steps.length)) ∧
    (∀ {k0 : Nat} {f : (Fin k0 → Bool) → Bool}, IsNonAuthoritarian f →
      ∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
        let G := csTradeoffDAG k L m hk hL hm
        let F := pebSubstCNF G f
        (∀ (π : ResConfigProof F) (q : Nat),
          q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
        (∀ (π : ResSpaceProof F) (q : Nat),
          q * (2 * resClauseSpace π) < m →
            q * ((k - 2 * resClauseSpace π) * L - 1) < π.steps.length))
  -- Pillar 6: direct pyramid `Ω(√N)` vs. superconcentrator `Ω(N / log N)` contrast.
  pyramidContrast : type_of% @pyramid_vs_superconcentrator_separation_contrast
  -- Pillar 7: published Resolution space, size–space, ABSRW, tree-vs-DAG, and SC/PTC atlases.
  narrowVsSpacious : type_of% @narrow_vs_spacious_resolution_grand_atlas
  benSassonSizeSpace : type_of% @ben_sasson_size_space_tradeoffs_grand_atlas
  absrwAtlas : type_of% @unified_propositional_space_absrw_atlas
  treeVsDagAtlas : type_of% @tree_vs_dag_near_optimal_resolution_grand_atlas
  superconcentratorAtlas : type_of% @superconcentrator_pebbling_grand_atlas

/-- **Ben-Sasson & Nordström (2008) Optimal Resolution Space–Length Separation Grand Atlas
(`optimal_space_length_bsn08_grand_atlas`).** -/
theorem optimal_space_length_bsn08_grand_atlas : OptimalSpaceLengthBSNPackage where
  substitutionCore := bsn_substitution_pebbling_pillar
  universalProjection := bsn_universal_projection_pillar
  tightBWPebbling := ptcPebDAG_bw_pebbling_tight
  optimalSeparation := fun {_ _} hf m => bsn_optimal_space_vs_length_width_separation hf m
  concreteAndCollapse :=
    ⟨bsn_optimal_sep_xor2, bsn_optimal_sep_eq2, bsn_optimal_sep_maj3,
     bsn_ptc_authoritarian_collapse_contrast⟩
  nonAuthTradeoffs :=
    ⟨fun {_ _} hf d hd =>
       let h := bsn_nonAuth_iterSpine_exp_tradeoff hf d hd
       ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
     fun {_ _} hf k L m hk hL hm =>
       let h := bsn_nonAuth_csTradeoff_time_space hf k L m hk hL hm
       ⟨h.2.2.2.1, h.2.2.2.2⟩⟩
  pyramidContrast := pyramid_vs_superconcentrator_separation_contrast
  narrowVsSpacious := narrow_vs_spacious_resolution_grand_atlas
  benSassonSizeSpace := ben_sasson_size_space_tradeoffs_grand_atlas
  absrwAtlas := unified_propositional_space_absrw_atlas
  treeVsDagAtlas := tree_vs_dag_near_optimal_resolution_grand_atlas
  superconcentratorAtlas := superconcentrator_pebbling_grand_atlas

/-- **Headline Theorem: Ben-Sasson & Nordström (`FOCS 2008`) Optimal Space vs. Length & Width
Separation and Universal Substitution Projection (`optimal_space_length_bsn08_headline`).** -/
theorem optimal_space_length_bsn08_headline :
    (∀ m : Nat, m ≤ (ptcPebDAG m).numVerts ∧ (ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
      m ≤ 2 * (bwPebCost (ptcPebDAG m) + 1) * (Nat.log 2 m + 1) ∧
      bwPebCost (ptcPebDAG m) ≤ 206000 * (m / (Nat.log 2 m + 1) + 1) + 4) ∧
    (∀ {k : Nat} {f : (Fin k → Bool) → Bool}, IsNonAuthoritarian f → ∀ m : Nat,
      let G := ptcPebDAG m
      let F := pebSubstCNF G f
      cnfWidth F ≤ 3 * k ∧ CNF.Unsatisfiable F ∧
      (∃ π : ResConfigProof F,
        π.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
        π.maxWidth ≤ 3 * k) ∧
      (∀ π : ResConfigProof F, m ≤ 2 * (π.clauseSpace + 4) * (Nat.log 2 m + 1)) ∧
      (∀ π : DAGResProof F, m ≤ 2 * (π.size + 4) * (Nat.log 2 m + 1))) ∧
    (∀ {k : Nat} {f : (Fin k → Bool) → Bool}, IsNonAuthoritarian f →
      ∀ (d : Nat) (hd : 1 ≤ d),
        let m := 6 * (2 * d + 30) + 1
        let G := iterSpineDAG m d (by omega) hd
        let F := pebSubstCNF G f
        (∃ p1 : ResConfigProof F,
          p1.length ≤ G.numVerts * (2 ^ k * ((2 ^ k + 1) * 2 ^ (k + 1))) + 2 ^ (k + 1) ∧
          p1.maxWidth ≤ 3 * k) ∧
        (∀ π : ResConfigProof F, π.clauseSpace ≤ 2 * d + 30 → 2 ^ d < π.length)) := by
  refine ⟨ptcPebDAG_bw_pebbling_tight, fun {_ _} hf m => ?_, fun {_ _} hf d hd => ?_⟩
  · have h := bsn_optimal_space_vs_length_width_separation hf m
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · have h := bsn_nonAuth_iterSpine_exp_tradeoff hf d hd
    exact ⟨h.2.2.1, h.2.2.2.2.1⟩

end OptimalSpaceLengthBSNAtlas

end PNP
