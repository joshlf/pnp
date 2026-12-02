/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHPThKStrictHierarchyAndGaps
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.SemiDefiniteInterpolationHorizonAtlas
import PNP.DisjunctiveCuttingPlanesAtlas

/-!
# Proof-Complexity Hardness Amplification Atlas

Capstone package for the Beame–Huynh–Pitassi hardness-amplification development:

1. `PNP.DegreeKThresholdAndCCProofCore`: the systems `Th(k)`, `T^{cc}`, `R^{cc}`, their soundness,
   the embeddings `TreeCP ⊆ Th(1)`, `Th(k - 1) ⊆ T^{cc}(k)`, `T^{cc} ⊆ R^{cc}`, and the rank and
   size proof-to-protocol simulations;
2. `PNP.BHPLiftingTreeResToThKRank`: the two-party lifting theorems from tree-resolution depth
   to `R^{cc}` / `Th(1)` rank and tree-like `T^{cc}` / `Th(1)` / Cutting Planes size, via the
   Göös–Pitassi–Watson lifting theorem, with pigeonhole and pyramid-pebbling instances and the
   general-`k` step under an explicit number-on-forehead hypothesis;
3. `PNP.BHPThKStrictHierarchyAndGaps`: the rank separation `Th(1) ⊊ Th(2)` (unconditional) and
   `Th(k - 1) ⊊ Th(k)` (under an explicit NOF hypothesis), and rank-closure gaps;
4. the neighbouring atlases `PNP.DeterministicLiftingAndPartitionAtlas` (deterministic lifting
   and partition numbers), `PNP.SemiDefiniteInterpolationHorizonAtlas` (Lovász–Schrijver and
   semidefinite interpolation), and `PNP.DisjunctiveCuttingPlanesAtlas` (`R(CP)` frontier).

`proof_hardness_amplification_atlas` proves the package. `hardness_amplification_headline`
restates the headline consequences in elementary terms.

## Scope

The general-`k` (`k ≥ 3`) lower bounds are conditional on the explicit hypotheses
`∀ π, SolvesSearch … π → L ≤ π.cost` (`bhp_nof_thK_bounds_of_search_lb`) and `NOFSearchLB k n L`;
multiparty discrepancy bounds that would discharge them are not formalized. All two-party results
are unconditional. Weights are bounded (`2 W < 2 ^ b`), matching deterministic
`O(log W)`-bit evaluation of threshold lines.

## References

- Paul Beame, Trinh Huynh, and Toniann Pitassi, *Hardness amplification in proof complexity*,
  STOC 2010, pp. 87–96, `doi:10.1145/1806689.1806703`.
- Mika Göös, Toniann Pitassi, and Thomas Watson, *Deterministic communication vs. partition
  number*, SIAM J. Comput. 47(6):2435–2450, 2018.
- Toniann Pitassi and Nathan Segerlind, *Exponential lower bounds and integrality gaps for
  tree-like Lovász–Schrijver procedures*, SIAM J. Comput. 41(1):128–159, 2012.
-/

set_option maxHeartbeats 1600000

namespace PNP.ProofHardnessAmplificationAtlas

open PNP.FiniteSearch (Assignment)
open PNP.DegreeKThresholdAndCCProofCore
open PNP.BHPLiftingTreeResToThKRank
open PNP.BHPThKStrictHierarchyAndGaps
open PNP.TreeCPDensityCore (tri pebPyrCNF)

/-- The hardness-amplification theorem package. Each field records the statement of the named
theorem; the three last fields are the neighbouring atlas packages. -/
structure ProofHardnessAmplificationAtlasPackage : Prop where
  -- Soundness of semantic refutations.
  sound : type_of% @semTree_sound
  -- `T^{cc} ⊆ R^{cc}` on the same tree.
  tccInRcc : type_of% @tcc_embeds_into_rcc
  -- Party-partition embedding `Th(k - 1) ⊆ T^{cc}(k, k b)`.
  thKInTcc : type_of% @thK_embeds_into_tcc
  -- Tree-like Cutting Planes embeds into tree-like `Th(1)`.
  treeCPInTh1 : type_of% @treeCP_embeds_into_treeTh1
  -- Rank simulation: depth-`d` `R^{cc}` refutations give cost-`c d` search protocols.
  rankSim : type_of% @rcc_rank_protocol
  -- Size simulation: tree-like `T^{cc}` refutations give cost-`c (t + 3)` protocols.
  sizeSim : type_of% @tcc_size_protocol
  -- Tree-resolution depth equals decision-tree depth.
  treeResDT : type_of% @treeRes_rank_eq_dt_depth
  -- Lifting preserves unsatisfiability.
  liftUnsat : type_of% @liftCNF_unsat_iff
  -- Two-party `R^{cc}` rank lifting.
  rankLifting : type_of% @bhp_rank_lifting_lb
  -- Two-party tree-like `T^{cc}` size lifting.
  sizeLifting : type_of% @bhp_tree_tcc_size_lb
  -- `Th(1)` rank lifting.
  th1RankLifting : type_of% @bhp_th1_rank_lb
  -- Tree-like `Th(1)` size lifting.
  th1SizeLifting : type_of% @bhp_tree_th1_size_lb
  -- Tree-like Cutting Planes size lifting.
  cpSizeLifting : type_of% @bhp_tree_cp_size_lb
  -- Lifted pigeonhole bounds.
  php : type_of% @php_lift_th1_bounds
  -- Lifted pyramid-pebbling bounds.
  pebbling : type_of% @pebPyr_lift_th1_bounds
  -- General-`k` NOF step under an explicit hypothesis.
  nofStep : type_of% @bhp_nof_thK_bounds_of_search_lb
  -- The strict rank hierarchy.
  hierarchy : type_of% @bhp_thk_strict_hierarchy
  -- The equal-weight exponential rank gap `Th(1) ⊊ Th(2)`.
  th1Th2Gap : type_of% @th1_th2_rank_gap
  -- Rank-closure consistency below the rank lower bound.
  closureGap : type_of% @rank_gap_closure_consistent
  -- Deterministic lifting and partition-number atlas.
  gpwAtlas : PNP.DeterministicLiftingAndPartitionAtlas.GPWDeterministicLiftingAtlasPackage
  -- Lovász–Schrijver and semidefinite interpolation atlas.
  sdpAtlas : type_of% @PNP.SemiDefiniteInterpolationHorizonAtlas.ls_lsplus_dag_interpolation_grand_atlas
  -- Disjunctive Cutting Planes atlas.
  dcpAtlas : PNP.DisjunctiveCuttingPlanesAtlas.DisjunctiveCuttingPlanesAtlasPackage

/-- **Proof-complexity hardness amplification atlas (`proof_hardness_amplification_atlas`).** -/
theorem proof_hardness_amplification_atlas : ProofHardnessAmplificationAtlasPackage where
  sound := @semTree_sound
  tccInRcc := @tcc_embeds_into_rcc
  thKInTcc := @thK_embeds_into_tcc
  treeCPInTh1 := @treeCP_embeds_into_treeTh1
  rankSim := @rcc_rank_protocol
  sizeSim := @tcc_size_protocol
  treeResDT := @treeRes_rank_eq_dt_depth
  liftUnsat := @liftCNF_unsat_iff
  rankLifting := @bhp_rank_lifting_lb
  sizeLifting := @bhp_tree_tcc_size_lb
  th1RankLifting := @bhp_th1_rank_lb
  th1SizeLifting := @bhp_tree_th1_size_lb
  cpSizeLifting := @bhp_tree_cp_size_lb
  php := @php_lift_th1_bounds
  pebbling := @pebPyr_lift_th1_bounds
  nofStep := @bhp_nof_thK_bounds_of_search_lb
  hierarchy := bhp_thk_strict_hierarchy
  th1Th2Gap := @th1_th2_rank_gap
  closureGap := @rank_gap_closure_consistent
  gpwAtlas := PNP.DeterministicLiftingAndPartitionAtlas.gpw_deterministic_lifting_grand_atlas
  sdpAtlas := PNP.SemiDefiniteInterpolationHorizonAtlas.ls_lsplus_dag_interpolation_grand_atlas
  dcpAtlas := PNP.DisjunctiveCuttingPlanesAtlas.disjunctive_cutting_planes_atlas

/-- **Headline consequences (`hardness_amplification_headline`):**
1. for every `h ≥ 2`, with `m = (256 tri(h)) ^ 5`, the lifted pyramid-pebbling CNF has at most
   `tri(h) + (tri(h) + 1) m ^ 3` clauses, and every tree-like `Th(1)` refutation of it with
   weights `2 W < 2 ^ b` has `3 ^ t < 2 ^ t * L` axiom leaves whenever
   `12 (b + 2)(t + 3) < (h - 1) log₂ m`;
2. for every `s ≥ 2`, `H_{2, 2^s}` has a `Th(2)` refutation of weight `2 ^ s` and rank `s + 1`,
   while every `Th(1)` refutation of weight `≤ 2 ^ s` has rank `d` with `2 ^ s ≤ (s + 3) d`. -/
theorem hardness_amplification_headline :
    (∀ h : Nat, ∀ hh : 2 ≤ h, ∀ W b : Nat, 2 * W < 2 ^ b →
      (liftCNF (pebPyrCNF h (by omega)) ((256 * tri h) ^ 5)).length ≤
          tri h + (pebPyrCNF h (by omega)).length * ((256 * tri h) ^ 5) ^ 3 ∧
        ∀ T : SemTree (Assignment (2 * tri h * (256 * tri h) ^ 5)),
          ThKRefutation 1 W (cnfLines (liftCNF (pebPyrCNF h (by omega)) ((256 * tri h) ^ 5))) T →
          ∀ t, 12 * ((b + 2) * (t + 3)) < (h - 1) * Nat.log 2 ((256 * tri h) ^ 5) →
            3 ^ t < 2 ^ t * T.axLeaves) ∧
    (∀ s : Nat, 2 ≤ s →
      (∃ T : SemTree (HVar 2 (2 ^ s) → Bool), ThKRefutation 2 (2 ^ s) (hForm 2 (2 ^ s)) T ∧
        T.depth = s + 1) ∧
      ∀ T : SemTree (HVar 2 (2 ^ s) → Bool), ThKRefutation 1 (2 ^ s) (hForm 2 (2 ^ s)) T →
        2 ^ s ≤ (s + 3) * T.depth) := by
  refine ⟨fun h hh W b hb => ⟨liftCNF_length_le _ _ 3 (Nat.pow_pos (by
      have := PNP.TreeCPDensityCore.tri_pos (h := h) (by omega); omega))
      (pebPyrCNF_width_le h (by omega)), fun T hT t ht =>
      (pebPyr_lift_th1_bounds h hh hb hT).2.2 t ht⟩, fun s hs => ⟨?_, fun T hT =>
      ((th1_th2_rank_gap s hs).2 T hT).1⟩⟩
  obtain ⟨T, hT, hd, _⟩ := (th1_th2_rank_gap s hs).1
  exact ⟨T, hT, hd⟩

end PNP.ProofHardnessAmplificationAtlas
