/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.TreeLikeLSAndProtectionMatrixCore
import PNP.PitassiSegerlindDecisionTreeToLSLift
import PNP.PitassiSegerlindTreeLSExpLBAndGaps
import PNP.LiftAndProjectGrandAtlas
import PNP.LovaszSchrijverNOFLowerBoundsAtlas

/-!
# Tree-Like Lovász–Schrijver Exponential Lower Bounds & Integrality Gaps Atlas

Capstone synthesis package for Toniann Pitassi and Nathan Segerlind (2012),
*"Exponential Lower Bounds and Integrality Gaps for Tree-Like Lovász–Schrijver Procedures"*,
*SIAM Journal on Computing* **41**(1):128–159 (`doi:10.1137/100816833`; preliminary version
*SODA 2009*), integrated with the neighboring lift-and-project, semidefinite, cutting-planes,
Sherali–Adams, Sum-of-Squares, and multiparty-NOF proof-complexity atlases in `PNP`:

1. **`PNP.TreeLikeLSAndProtectionMatrixCore`:**
   - Exact rational `ℚ` formalization of Lovász–Schrijver protection matrices (`LSProtected`,
     `LS0Protected`, `LS0Polytope`, `LSPolytope`, `LSPlusMatPolytope`) and the strict refinement
     chain `N_+^r(P) ⊆ N^r(P) ⊆ N_0^r(P) ⊆ [0, 1]^n`.
   - Syntactic tree-like lift-and-project refutations (`TreeLS0Proof`, `TreeLSProof`,
     `TreeLSPlusProof`), single-step geometric branching violations (`ls0_singleStep_branch_violation`,
     `ls_singleStep_branch_violation`, `lsPlus_singleStep_branch_violation`), soundness against
     `LSPolytope`/`LSPlusMatPolytope` and `{0, 1}^n`, and tree-to-DAG flattening
     (`treeLS_simulation_chain`).
   - Tree-like branch-and-project proof calculus (`LSBranchTree`, `TreeLSBranchProof r`,
     `TreeLSPlusBranchProof r`), leaf obstruction by surviving protection points, soundness, and
     compilation back into syntactic tree-like `LS`/`LS₊` proofs (`compileLSBranch`).

2. **`PNP.PitassiSegerlindDecisionTreeToLSLift`:**
   - Direct protection-matrix Prover–Delayer adversary games (`ProtectionDelayer`,
     `AsymProtectionDelayer`, `OptProtectionDelayer`) forcing exponential leaf and node lower bounds
     `2 ^ pot(init) ≤ π.tree.leaves` without multiparty communication or coefficient-weight bounds.
   - Generic lifts from static Sum-of-Squares and Sherali–Adams pseudo-expectations to exponential
     tree-like `LS₊` and `LS` lower bounds (`sosPseudo_to_treeLSPlusBranch_exp_lb`,
     `saPseudo_to_treeLSBranch_exp_lb`).
   - Centroid-balanced compilation of single-variable-lift syntactic `TreeLS0Proof` and
     `TreeLSPlusSingleVarProof` trees into real communication protocols
     (`singleVarLift_to_realProtocol`, `treeLS0_exp_lb_of_realProtocol_depth`).
   - Optimization branch-and-project soundness (`LSBranchOptProof`, `lsBranchOptProof_sound`) and
     the complete FGLSS graph reduction from `k`-uniform `𝔽₂` linear systems to Vertex Cover
     (`fglssGraph`, `fglss_vertexCover_lb`, `fglss_pushforward_sosPseudo`,
     `fglss_treeLSPlusBranch_vc_gap_lb`).

3. **`PNP.PitassiSegerlindTreeLSExpLBAndGaps`:**
   - Unconditional exponential `TreeLSPlusBranchProof r` lower bounds on explicit `8`-uniform
     expander `𝔽₂` systems (`2 ^ (n / 4832)` leaves for `n ≥ 48320`, `r ≤ n / 2416`), hypercube
     `allCubeCNF n` (`2 ^ (n - (r + 2))`), and parity `unsatParityCNF n` (`2 ^ (n - (r + 2))`).
   - The `PHP_n` dichotomy: exponential `2 ^ ((n - 1) - (r + 1))` lower bound for linear
     `TreeLSBranchProof r` vs. an explicit `1`-leaf, `1`-round, `O(n³)`-step
     `TreeLSPlusBranchProof 1` and an explicit `O(n³)`-size syntactic `TreeLS0Proof`, establishing
     `TreeLSBranch(1) ⊊_p TreeLSPlusBranch(1)`, `TreeLSBranch(1) ≰_p DAG-LS₊`, and
     `DAGRes ≰_p TreeLSPlusBranch(1)`, `DAGRes ≰_p TreeLS0`.
   - Tree-vs-DAG separations and `DAGRes` incomparability: `2 ^ ((h - 4) / 3)` lower bounds for
     `TreeLS0Proof` and `TreeLSPlusSingleVarProof` on `pebIndCNF` (`TreeLS0 ⊊_p DAG-LS`,
     `TreeLS0 ⊊_p DAG-LS₊`, `TreeLSPlusSingleVar ⊊_p DAG-LS₊`, `TreeLS0 ⋈_p DAGRes`,
     `TreeLSPlusSingleVar ⋈_p DAGRes`) and `2 ^ (h - 2)` lower bounds for `TreeLSPlusBranchProof 1`
     on the `3`-bit XOR-lifted pyramid `pebPyr3XOR` (with `O(h²)` `DAGResProof`), yielding
     `TreeLSPlusBranch(1) ≰_p {DAGRes, DAG-LS₀, DAG-LS, DAG-LS₊}` and
     `TreeLSPlusBranch(1) ⋈_p DAGRes`.
   - Unconditional integrality gaps: `12 / 11` `MAX-8-XOR` gap (`n ≥ 48320`, `r ≤ n / 2416`),
     `1 + 1 / 1530` FGLSS Vertex Cover gap on `256 * n`-vertex expander graphs (`n ≥ 100000`,
     `r ≤ n / 40000`, `2 ^ (n / 40000)` leaves), `2 - 2 / n` LP and `n - 2`-round linear `LS`
     Vertex Cover gap on `K_n`, and the exact `7 / 6 - ε / 3` Vertex Cover / `2 - ε` `MAX-3-XOR`
     FGLSS transfer theorem for any `3`-uniform `𝔽₂` system admitting a degree-`D`
     `SoSPseudoExpectation`.

4. **Neighboring Published Atlases:**
   - `PNP.LiftAndProjectGrandAtlas` (dynamic DAG `LS`/`LS₊`, rational `L D Lᵀ` PSD duality,
     Chvátal–Gomory / Cutting Planes rank, `SA`/`TreeSA`, and `SoS`).
   - `PNP.LovaszSchrijverNOFLowerBoundsAtlas` (Beame–Pitassi–Segerlind multiparty NOF communication
     lower bounds for bounded-weight `Tree-LS`, `Tree-LS₊`, and `Tree-Th(d)`).
   - `PNP.TreeCPVsDAGCP` (real communication lifting and `Tree-CP ⊊_p DAG-CP`, `Tree-CP ⋈_p DAGRes`).

## Scope

- Every lower bound, separation, and integrality gap in this four-module chain is mechanized over
  exact rational `ℚ` arithmetic with zero `sorry`/`admit` and only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- Unlike the Beame–Pitassi–Segerlind multiparty NOF bounds in
  `PNP.LovaszSchrijverNOFLowerBoundsAtlas` (which require bounded integer coefficient weights), the
  protection-matrix / Prover–Delayer bounds here hold for arbitrary rational `ℚ` coefficients and
  pure CNFs.
- `TreeLSPlusBranchProof r` / `LSBranchOptProof r` allow arbitrary branching on `0`-`1` variables
  with `≤ r`-round `LS₊` refutations at every leaf; syntactic `TreeLS0Proof` and
  `TreeLSPlusSingleVarProof` restrict each inference node to single-variable lifts.
- The explicit unconditional `MAX-8-XOR` (`12 / 11`) and FGLSS Vertex Cover (`1 + 1 / 1530`) gaps
  use the explicit `8`-uniform boundary-expanding matrix `explicitExpanderMat n` from
  `PNP.ABSRWGenerator`. The tighter `7 / 6 - ε / 3` Vertex Cover and `2 - ε` `MAX-3-XOR` gap
  (`pitassi_segerlind_7_6_vc_and_2_max3xor_transfer`) is proved unconditionally as a general
  transfer theorem from any `3`-uniform `𝔽₂` matrix with a degree-`D` `SoSPseudoExpectation` and
  integral satisfaction bound `≤ K`; constructing an explicit `3`-uniform linear-degree `SoS`
  expander is left separate.

## References

- Toniann Pitassi and Nathan Segerlind (2012), *"Exponential Lower Bounds and Integrality Gaps for
  Tree-Like Lovász–Schrijver Procedures"*, *SIAM J. Comput.* 41(1):128–159
  (`doi:10.1137/100816833`, *SODA 2009*).
- László Lovász and Alexander Schrijver (1991), *"Cones of matrices and set-functions and 0-1
  optimization"*, *SIAM J. Optim.* 1(2):166–190.
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik (2002), *"Complexity of
  semi-algebraic proofs"*, *Moscow Math. J.* 2(4):647–679.
- Paul Beame, Toniann Pitassi, and Nathan Segerlind (2007), *"Lower bounds for Lovász–Schrijver
  systems and beyond follow from multiparty communication complexity"*, *SIAM J. Comput.*
  37(3):845–869.
- Grant Schoenebeck (2008), *"Linear level Lasserre lower bounds for certain `k`-CSPs"*,
  *FOCS 2008*, pp. 593–602.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.TreeLikeLovaszSchrijverGapsAtlas

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.BussFregePHP (PSimulates)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ChvatalGomoryRankCore (PolySystem FracSol cnfToPolySystem)
open PNP.ChvatalGomoryRankBounds (allCubeCNF unsatParityCNF)
open PNP.SumOfSquaresCoreAndDuality (SoSPseudoExpectation)
open PNP.LSAndLSPlusDAGProofCore (qSum pureLS0DAGSystem)
open PNP.LSPlusSemidefiniteCore (lsDAGSystem lsPlusDAGSystem)
open PNP.LSPlusProtectionAndPHPLowerBound (LSPlusMatPolytope)
open PNP.CliqueCardinalityLSPlusSeparation (LSPolytope)
open PNP.TreeLikeLSAndProtectionMatrixCore
open PNP.PitassiSegerlindDecisionTreeToLSLift
open PNP.PitassiSegerlindTreeLSExpLBAndGaps

/-- **Master Atlas Package (`TreeLikeLovaszSchrijverGapsAtlasPackage`):**
Collects every core theorem across the protection-matrix/calculus layer, the Prover–Delayer and
FGLSS decision-tree-to-LS lift layer, the unconditional exponential lower bounds, separations, and
integrality gaps layer, and the neighboring lift-and-project, NOF, and Cutting Planes atlases. -/
structure TreeLikeLovaszSchrijverGapsAtlasPackage : Prop where
  -- Strict protection polytope inclusion chain `N_+^r ⊆ N^r ⊆ N_0^r ⊆ [0, 1]^n`.
  protectionChain : type_of% @ls_protection_chain
  -- Single-step geometric branching violations for `LS₀`, `LS`, and `LS₊`.
  ls0SingleStepBranch : type_of% @ls0_singleStep_branch_violation
  -- Single-step linear `LS` branching violation via protection matrix columns.
  lsSingleStepBranch : type_of% @ls_singleStep_branch_violation
  -- Single-step semidefinite `LS₊` branching violation via PSD protection matrices.
  lsPlusSingleStepBranch : type_of% @lsPlus_singleStep_branch_violation
  -- Soundness of syntactic `TreeLSPlusTree` against `LSPlusMatPolytope`.
  treeLSPlusSoundMat : type_of% @treeLSPlusTree_sound_lsPlusMatPolytope
  -- Soundness of syntactic `TreeLSProof` against `LSPolytope`.
  treeLSSoundMat : type_of% @treeLSTree_sound_lsPolytope
  -- Boolean unsatisfiability soundness of syntactic `TreeLSPlusProof`.
  treeLSPlusSound : type_of% @treeLSPlusProof_sound
  -- Simulation chain from tree-like `LS₀`/`LS`/`LS₊` into DAG `LS`/`LS₊`.
  treeToDAGSimChain : type_of% @treeLS_simulation_chain
  -- Soundness of branch-and-project `TreeLSPlusBranchProof r`.
  treeLSPlusBranchSound : type_of% @treeLSPlusBranch_sound
  -- Soundness of linear branch-and-project `TreeLSBranchProof r`.
  treeLSBranchSound : type_of% @treeLSBranch_sound
  -- Generic protection-matrix Prover–Delayer exponential lower bound for `TreeLSPlusBranchProof r`.
  delayerTreeLSPlusLB : type_of% @protectionDelayer_treeLSPlusBranch_exp_lb
  -- Generic protection-matrix Prover–Delayer exponential lower bound for `TreeLSBranchProof r`.
  delayerTreeLSLB : type_of% @protectionDelayer_treeLSBranch_exp_lb
  -- Asymmetric protection-matrix Prover–Delayer lower bound.
  asymDelayerLB : type_of% @asymProtectionDelayer_branch_lb
  -- Lift from degree-`D` `SoSPseudoExpectation` to exponential `TreeLSPlusBranchProof r` LB.
  sosPseudoToTreeLSPlusLB : type_of% @sosPseudo_to_treeLSPlusBranch_exp_lb
  -- Lift from degree-`D` `SAPseudoExpectation` to exponential `TreeLSBranchProof r` LB.
  saPseudoToTreeLSLB : type_of% @saPseudo_to_treeLSBranch_exp_lb
  -- Centroid-balanced real-protocol exponential lower bound for `TreeLS0Proof` / single-var `LS₊`.
  singleVarRealProtoLB : type_of% @treeLS0_exp_lb_of_realProtocol_depth
  -- Soundness of optimization branch-and-project `LSBranchOptProof`.
  optBranchSound : type_of% @lsBranchOptProof_sound
  -- Optimization Prover–Delayer exponential lower bound.
  optDelayerLB : type_of% @optProtectionDelayer_exp_lb
  -- FGLSS integral Vertex Cover lower bound from `MAX-k-XOR` satisfaction bound.
  fglssVCLB : type_of% @fglss_vertexCover_lb
  -- FGLSS pushforward of degree-`D` `SoSPseudoExpectation` to Vertex Cover `LSBranchOptProof` LB.
  fglssVCGapLift : type_of% @fglss_treeLSPlusBranch_vc_gap_lb
  -- Unconditional exponential `TreeLSPlusBranchProof r` LB on explicit expander `𝔽₂` CNFs.
  expanderLinearRoundsLB : type_of% @explicitExpander_treeLSPlusBranch_linear_rounds_exp_lb
  -- Unconditional `Ω(n)` syntactic `TreeLSPlusProof` round lower bound on explicit expander CNFs.
  expanderRoundLB : type_of% @explicitExpander_treeLSPlus_round_lb
  -- Unconditional `2 ^ (n - (r + 2))` `TreeLSPlusBranchProof r` LB on `allCubeCNF n`.
  allCubeLB : type_of% @allCubeCNF_treeLSPlusBranch_exp_lb
  -- Unconditional `2 ^ (n - (r + 2))` `TreeLSPlusBranchProof r` LB on `unsatParityCNF n`.
  unsatParityLB : type_of% @unsatParityCNF_treeLSPlusBranch_exp_lb
  -- Unconditional `2 ^ ((n - 1) - (r + 1))` linear `TreeLSBranchProof r` LB on `phpCNF n`.
  phpLinearLSLB : type_of% @php_treeLSBranch_exp_lb
  -- Explicit `1`-leaf, `1`-round, `O(n³)` `TreeLSPlusBranchProof 1` refutation of `phpCNF n`.
  phpLSPlusOneLeaf : type_of% @php_treeLSPlusBranch_one_leaf
  -- Explicit `O(n³)` syntactic `TreeLS0Proof` comb refutation of `phpCNF n`.
  phpTreeLS0Poly : type_of% @php_treeLS0_poly_size
  -- Strict dominance `TreeLSBranch(1) ⊊_p TreeLSPlusBranch(1)` on `PHP_n`.
  treeLSBranchStrictDom : type_of% @treeLSBranch1_strictly_p_dominated_by_treeLSPlusBranch1
  -- Unconditional separation `TreeLSBranch(1) ≰_p DAG-LS₊` on `PHP_n`.
  treeLSBranchVsDAGLSPlus : type_of% @treeLSBranch1_cannot_p_simulate_lsPlusDAG
  -- Unconditional separations `DAGRes ≰_p TreeLSPlusBranch(1)` and `DAGRes ≰_p TreeLS0`.
  dagResVsTreeLSPlus1 : type_of% @dagRes_cannot_p_simulate_treeLSPlusBranch1
  -- Unconditional separation `DAGRes ≰_p TreeLS0` on `PHP_n`.
  dagResVsTreeLS0 : type_of% @dagRes_cannot_p_simulate_treeLS0
  -- Exponential `2 ^ ((h - 4) / 3)` LB for `TreeLS0Proof` on `pebIndCNF`.
  pebIndTreeLS0LB : type_of% @pebIndCNF_treeLS0_exp_lb
  -- Exponential `2 ^ ((h - 4) / 3)` LB for `TreeLSPlusSingleVarProof` on `pebIndCNF`.
  pebIndSingleVarLB : type_of% @pebIndCNF_singleVarLift_exp_lb
  -- `TreeLS0` DAG separations (`⊊_p DAG-LS`, `⊊_p DAG-LS₊`, `≰_p DAG-LS₀`, `⋈_p DAGRes`).
  treeLS0Separations : type_of% @treeLS0_dag_separations_and_incomparability
  -- `TreeLSPlusSingleVar` strict dominance `⊊_p DAG-LS₊` and incomparability `⋈_p DAGRes`.
  treeLSPlusSingleVarSeps : type_of% @treeLSPlusSingleVar_separations
  -- Explicit `O(h²)` `DAGResProof` of `pebPyr3XOR`.
  pebPyr3XORDAGResPoly : type_of% @pebPyr3XOR_dagRes_poly
  -- Exponential `2 ^ (h - 2)` `TreeLSPlusBranchProof 1` LB on `pebPyr3XOR`.
  pebPyr3XORTreeLSPlus1LB : type_of% @pebPyr3XOR_treeLSPlusBranch1_exp_lb
  -- `TreeLSPlusBranch(1)` DAG separations (`≰_p DAGRes/DAG-LS₀/DAG-LS/DAG-LS₊`) & `⋈_p DAGRes`.
  treeLSPlusBranch1Seps : type_of% @treeLSPlusBranch1_dag_separations_and_incomparability
  -- Hard right-hand side existence (`satCountF2 M b a ≤ 2 * n - n / 6`) for every `2n × n` `M`.
  hardRhsF2 : type_of% @exists_hard_rhs_f2
  -- Unconditional `12 / 11` `MAX-8-XOR` integrality gap for `TreeLSPlusBranchProof r`.
  expanderMax8XorGap : type_of% @expander_max8xor_treeLSPlus_integrality_gap
  -- Unconditional `1 + 1 / 1530` FGLSS Vertex Cover integrality gap for `LSBranchOptProof r`.
  expanderFglssVCGap : type_of% @expander_fglss_vc_treeLSPlus_integrality_gap
  -- Exact `7 / 6 - ε / 3` Vertex Cover & `2 - ε` `MAX-3-XOR` transfer for `3`-uniform `𝔽₂` systems.
  exact76VCTransfer : type_of% @pitassi_segerlind_7_6_vc_and_2_max3xor_transfer
  -- Complete graph `K_n` `2 - 2 / n` LP and `n - 2`-round linear `LS` Vertex Cover gap.
  completeGraphVCGap : type_of% @completeGraph_linear_ls_vc_gap
  -- Neighboring published DAG lift-and-project / `CG` / `SA` / `SoS` / `LS₊` grand atlas.
  dagLiftAndProjectAtlas :
    type_of% @PNP.LiftAndProjectGrandAtlas.lift_and_project_semidefinite_grand_atlas
  -- Neighboring published Beame–Pitassi–Segerlind multiparty NOF `Tree-LS`/`Tree-Th(d)` atlas.
  bpsNOFAtlas : PNP.LovaszSchrijverNOFLowerBoundsAtlas.LovaszSchrijverNOFLowerBoundsAtlasPackage
  -- Neighboring published `Tree-CP ⊊_p DAG-CP` and `Tree-CP ⋈_p DAGRes` separations.
  treeCPVsDAGCPSeps :
    type_of% @PNP.TreeCPVsDAGCP.treeCP_strictly_p_dominated_by_dagCP ∧
    type_of% @PNP.TreeCPVsDAGCP.treeCP_incomparable_dagRes

/-- **Master Tree-Like Lovász–Schrijver Lower Bounds & Integrality Gaps Atlas
(`tree_like_lovasz_schrijver_gaps_atlas`):**
Witnesses `TreeLikeLovaszSchrijverGapsAtlasPackage` unconditionally with zero `sorry`s and standard
Lean axioms only. -/
theorem tree_like_lovasz_schrijver_gaps_atlas : TreeLikeLovaszSchrijverGapsAtlasPackage where
  protectionChain := @ls_protection_chain
  ls0SingleStepBranch := @ls0_singleStep_branch_violation
  lsSingleStepBranch := @ls_singleStep_branch_violation
  lsPlusSingleStepBranch := @lsPlus_singleStep_branch_violation
  treeLSPlusSoundMat := @treeLSPlusTree_sound_lsPlusMatPolytope
  treeLSSoundMat := @treeLSTree_sound_lsPolytope
  treeLSPlusSound := @treeLSPlusProof_sound
  treeToDAGSimChain := @treeLS_simulation_chain
  treeLSPlusBranchSound := @treeLSPlusBranch_sound
  treeLSBranchSound := @treeLSBranch_sound
  delayerTreeLSPlusLB := @protectionDelayer_treeLSPlusBranch_exp_lb
  delayerTreeLSLB := @protectionDelayer_treeLSBranch_exp_lb
  asymDelayerLB := @asymProtectionDelayer_branch_lb
  sosPseudoToTreeLSPlusLB := @sosPseudo_to_treeLSPlusBranch_exp_lb
  saPseudoToTreeLSLB := @saPseudo_to_treeLSBranch_exp_lb
  singleVarRealProtoLB := @treeLS0_exp_lb_of_realProtocol_depth
  optBranchSound := @lsBranchOptProof_sound
  optDelayerLB := @optProtectionDelayer_exp_lb
  fglssVCLB := @fglss_vertexCover_lb
  fglssVCGapLift := @fglss_treeLSPlusBranch_vc_gap_lb
  expanderLinearRoundsLB := @explicitExpander_treeLSPlusBranch_linear_rounds_exp_lb
  expanderRoundLB := @explicitExpander_treeLSPlus_round_lb
  allCubeLB := @allCubeCNF_treeLSPlusBranch_exp_lb
  unsatParityLB := @unsatParityCNF_treeLSPlusBranch_exp_lb
  phpLinearLSLB := @php_treeLSBranch_exp_lb
  phpLSPlusOneLeaf := @php_treeLSPlusBranch_one_leaf
  phpTreeLS0Poly := @php_treeLS0_poly_size
  treeLSBranchStrictDom := @treeLSBranch1_strictly_p_dominated_by_treeLSPlusBranch1
  treeLSBranchVsDAGLSPlus := @treeLSBranch1_cannot_p_simulate_lsPlusDAG
  dagResVsTreeLSPlus1 := @dagRes_cannot_p_simulate_treeLSPlusBranch1
  dagResVsTreeLS0 := @dagRes_cannot_p_simulate_treeLS0
  pebIndTreeLS0LB := @pebIndCNF_treeLS0_exp_lb
  pebIndSingleVarLB := @pebIndCNF_singleVarLift_exp_lb
  treeLS0Separations := @treeLS0_dag_separations_and_incomparability
  treeLSPlusSingleVarSeps := @treeLSPlusSingleVar_separations
  pebPyr3XORDAGResPoly := @pebPyr3XOR_dagRes_poly
  pebPyr3XORTreeLSPlus1LB := @pebPyr3XOR_treeLSPlusBranch1_exp_lb
  treeLSPlusBranch1Seps := @treeLSPlusBranch1_dag_separations_and_incomparability
  hardRhsF2 := @exists_hard_rhs_f2
  expanderMax8XorGap := @expander_max8xor_treeLSPlus_integrality_gap
  expanderFglssVCGap := @expander_fglss_vc_treeLSPlus_integrality_gap
  exact76VCTransfer := @pitassi_segerlind_7_6_vc_and_2_max3xor_transfer
  completeGraphVCGap := @completeGraph_linear_ls_vc_gap
  dagLiftAndProjectAtlas := PNP.LiftAndProjectGrandAtlas.lift_and_project_semidefinite_grand_atlas
  bpsNOFAtlas := PNP.LovaszSchrijverNOFLowerBoundsAtlas.lovasz_schrijver_nof_lower_bounds_atlas
  treeCPVsDAGCPSeps :=
    ⟨PNP.TreeCPVsDAGCP.treeCP_strictly_p_dominated_by_dagCP,
     PNP.TreeCPVsDAGCP.treeCP_incomparable_dagRes⟩

/-- **Elementary Headline Theorem (`pitassi_segerlind_2012_headline`):**
Restates the four flagship unconditional results of this mechanization in self-contained terms:
1. **Exponential Tree-Like `LS`/`LS₊` Lower Bounds:** on explicit `8`-uniform expander `𝔽₂` CNFs
   (`2 ^ (n / 4832)` leaves for `n ≥ 48320`, `r ≤ n / 2416`), on `allCubeCNF n` and
   `unsatParityCNF n` (`2 ^ (n - (r + 2))` leaves), and on `phpCNF n` (linear `TreeLSBranchProof r`
   requires `2 ^ ((n - 1) - (r + 1))` leaves while `TreeLSPlusBranchProof 1` uses `1` leaf and
   `TreeLS0Proof` uses `≤ 2 * (n + 2)^3` nodes).
2. **Complete Tree-vs-DAG & Cross-System Separation Lattice:**
   - `TreeLSBranch(1) ⊊_p TreeLSPlusBranch(1)` and `TreeLSBranch(1) ≰_p DAG-LS₊`;
   - `TreeLS0 ⊊_p DAG-LS`, `TreeLS0 ⊊_p DAG-LS₊`, `TreeLS0 ≰_p DAG-LS₀`, `TreeLS0 ⋈_p DAGRes`;
   - `TreeLSPlusSingleVar ⊊_p DAG-LS₊` and `TreeLSPlusSingleVar ⋈_p DAGRes`;
   - `TreeLSPlusBranch(1) ≰_p {DAGRes, DAG-LS₀, DAG-LS, DAG-LS₊}` and
     `TreeLSPlusBranch(1) ⋈_p DAGRes`.
3. **Unconditional Tree-Like `LS₊` & Linear `LS` Integrality Gaps:**
   - `12 / 11` `MAX-8-XOR` gap on explicit `2n × n` expanders (`n ≥ 48320`, `r ≤ n / 2416`,
     `2 ^ (n / 4832)` leaves);
   - `1 + 1 / 1530` FGLSS Vertex Cover gap on `256 * n`-vertex expander graphs (`n ≥ 100000`,
     `r ≤ n / 40000`, `2 ^ (n / 40000)` `LSBranchOptProof` leaves);
   - `2 - 2 / n` LP and `n - 2`-round linear `LS` Vertex Cover gap on `K_n`.
4. **Exact `7 / 6 - ε / 3` Vertex Cover & `2 - ε` `MAX-3-XOR` Transfer:** for every `3`-uniform
   `𝔽₂` system admitting a degree-`D` `SoSPseudoExpectation` and integral satisfaction bound `≤ K`,
   the `4 * m`-vertex FGLSS graph has integral Vertex Cover `≥ 4 * m - K` while every
   `LSBranchOptProof r false` proving bound `B > 3 * m` requires `2 ^ ((D - 3 * (2 * r + 4)) / 6)`
   leaves. -/
theorem pitassi_segerlind_2012_headline :
    ((∀ (n r : Nat), 48320 ≤ n → r ≤ n / 2416 →
        ∀ (b : Fin (2 * n) → Bool)
          (π : TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b)),
          2 ^ (n / 4832) ≤ π.tree.leaves ∧ 2 ^ (n / 4832) ≤ π.tree.size) ∧
      (∀ (n r : Nat) (π : TreeLSPlusBranchProof r (allCubeCNF n)),
        2 ^ (n - (r + 2)) ≤ π.tree.leaves ∧ 2 ^ (n - (r + 2)) ≤ π.tree.size) ∧
      (∀ (n r : Nat) (π : TreeLSPlusBranchProof r (unsatParityCNF n)),
        2 ^ (n - (r + 2)) ≤ π.tree.leaves ∧ 2 ^ (n - (r + 2)) ≤ π.tree.size) ∧
      (∀ (n : Nat), 1 ≤ n →
        (∀ (r : Nat) (π : TreeLSBranchProof r (phpCNF n)),
          2 ^ ((n - 1) - (r + 1)) ≤ π.tree.leaves ∧ 2 ^ ((n - 1) - (r + 1)) ≤ π.tree.size) ∧
        (∃ π : TreeLSPlusBranchProof 1 (phpCNF n),
          π.tree.leaves = 1 ∧ π.tree.size = 1) ∧
        (∃ π : TreeLS0Proof (phpCNF n), π.tree.size ≤ 2 * (n + 2) ^ 3))) ∧
    ((PSimulates (treeLSPlusBranchSystem 1) (treeLSBranchSystem 1) ∧
        ¬ PSimulates (treeLSBranchSystem 1) (treeLSPlusBranchSystem 1) ∧
        ¬ PSimulates (treeLSBranchSystem 1) lsPlusDAGSystem) ∧
      (¬ PSimulates treeLS0System pureLS0DAGSystem ∧
        PSimulates lsDAGSystem treeLS0System ∧ ¬ PSimulates treeLS0System lsDAGSystem ∧
        PSimulates lsPlusDAGSystem treeLS0System ∧ ¬ PSimulates treeLS0System lsPlusDAGSystem ∧
        ¬ PSimulates treeLS0System dagResSystem ∧ ¬ PSimulates dagResSystem treeLS0System) ∧
      (PSimulates lsPlusDAGSystem treeLSPlusSingleVarSystem ∧
        ¬ PSimulates treeLSPlusSingleVarSystem lsPlusDAGSystem ∧
        ¬ PSimulates treeLSPlusSingleVarSystem dagResSystem ∧
        ¬ PSimulates dagResSystem treeLSPlusSingleVarSystem) ∧
      (¬ PSimulates (treeLSPlusBranchSystem 1) dagResSystem ∧
        ¬ PSimulates (treeLSPlusBranchSystem 1) pureLS0DAGSystem ∧
        ¬ PSimulates (treeLSPlusBranchSystem 1) lsDAGSystem ∧
        ¬ PSimulates (treeLSPlusBranchSystem 1) lsPlusDAGSystem ∧
        ¬ PSimulates dagResSystem (treeLSPlusBranchSystem 1))) ∧
    ((∀ (n : Nat), 48320 ≤ n →
        ∃ b : Fin (2 * n) → Bool,
          (∀ a : Fin n → Bool, satCountF2 (explicitExpanderMat n) b a ≤ 2 * n - n / 6) ∧
          (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
          (∀ r : Nat, r ≤ n / 2416 →
            (∃ x : Fin n → ℚ,
              LSPlusMatPolytope r
                (cnfToPolySystem (f2LinearSystemCNF (explicitExpanderMat n) b)) x) ∧
            (∀ π : TreeLSPlusBranchProof r (f2LinearSystemCNF (explicitExpanderMat n) b),
              2 ^ (n / 4832) ≤ π.tree.leaves ∧ 2 ^ (n / 4832) ≤ π.tree.size))) ∧
      (∀ (n : Nat), 100000 ≤ n →
        ∃ b : Fin (2 * n) → Bool,
          let M := explicitExpanderMat n
          let G := fglssGraph M b
          (fglssVerts M b).length = 256 * n ∧
          (∀ C : Finset (Fin (fglssVerts M b).length),
            IsVertexCoverSet G C → 254 * n + n / 6 ≤ C.card) ∧
          1531 * (254 * n) ≤ 1530 * (254 * n + n / 6) ∧
          (∀ (r : Nat), r ≤ n / 40000 → ∀ (B : ℚ), ((254 * n : Nat) : ℚ) < B →
            ∀ π : LSBranchOptProof r false (vcEdgeCNF G) (fun _ => 1) B,
              2 ^ (n / 40000) ≤ π.tree.leaves ∧ 2 ^ (n / 40000) ≤ π.tree.size)) ∧
      (∀ (n : Nat),
        (∀ C : Finset (Fin n), IsVertexCoverSet (completeGraphSpec n) C → n - 1 ≤ C.card) ∧
        (∀ r : Nat,
          let y : Fin n → ℚ := fun _ => 1 - 1 / ((r + 2 : Nat) : ℚ)
          LSPolytope r (cnfToPolySystem (vcEdgeCNF (completeGraphSpec n))) y ∧
          qSum (List.finRange n) (fun u => 1 * y u) =
            (n : ℚ) * (1 - 1 / ((r + 2 : Nat) : ℚ)) ∧
          (r + 2 < n →
            qSum (List.finRange n) (fun u => 1 * y u) < ((n - 1 : Nat) : ℚ))))) ∧
    (∀ {m n D K : Nat} (M : F2Matrix m n) (b : Fin m → Bool),
      (∀ i : Fin m, (f2RowSupp M i).length = 3) →
      SoSPseudoExpectation D (f2LinearSystemCNF M b) →
      (∀ a : Fin n → Bool, satCountF2 M b a ≤ K) →
      (fglssVerts M b).length = 4 * m ∧
      (∀ C : Finset (Fin (fglssVerts M b).length),
        IsVertexCoverSet (fglssGraph M b) C → 4 * m - K ≤ C.card) ∧
      (∀ (r : Nat) (B : ℚ), (3 * (m : ℚ)) < B →
        ∀ π : LSBranchOptProof r false (vcEdgeCNF (fglssGraph M b)) (fun _ => 1) B,
          2 ^ ((D - 3 * (2 * r + 4)) / 6) ≤ π.tree.leaves ∧
          2 ^ ((D - 3 * (2 * r + 4)) / 6) ≤ π.tree.size)) := by
  refine ⟨⟨fun n r hn hr b π =>
        explicitExpander_treeLSPlusBranch_linear_rounds_exp_lb n r hn hr b π,
      fun n r π => allCubeCNF_treeLSPlusBranch_exp_lb n r π,
      fun n r π => unsatParityCNF_treeLSPlusBranch_exp_lb n r π,
      fun n hn => ?_⟩,
    ⟨⟨treeLSBranch1_strictly_p_dominated_by_treeLSPlusBranch1.1,
        treeLSBranch1_strictly_p_dominated_by_treeLSPlusBranch1.2,
        treeLSBranch1_cannot_p_simulate_lsPlusDAG⟩,
      ⟨treeLS0_dag_separations_and_incomparability.1,
        treeLS0_dag_separations_and_incomparability.2.1.1,
        treeLS0_dag_separations_and_incomparability.2.1.2,
        treeLS0_dag_separations_and_incomparability.2.2.1.1,
        treeLS0_dag_separations_and_incomparability.2.2.1.2,
        treeLS0_dag_separations_and_incomparability.2.2.2.1,
        treeLS0_dag_separations_and_incomparability.2.2.2.2⟩,
      ⟨treeLSPlusSingleVar_separations.1.1,
        treeLSPlusSingleVar_separations.1.2,
        treeLSPlusSingleVar_separations.2.1,
        treeLSPlusSingleVar_separations.2.2⟩,
      treeLSPlusBranch1_dag_separations_and_incomparability⟩,
    ⟨fun n hn => expander_max8xor_treeLSPlus_integrality_gap n hn,
      fun n hn => expander_fglss_vc_treeLSPlus_integrality_gap n hn,
      fun n => completeGraph_linear_ls_vc_gap n⟩,
    fun M b hunif3 E hmax => pitassi_segerlind_7_6_vc_and_2_max3xor_transfer M b hunif3 E hmax⟩
  obtain ⟨π1, hleaves, hsz⟩ := php_treeLSPlusBranch_one_leaf n
  exact ⟨fun r π => php_treeLSBranch_exp_lb n r hn π,
    ⟨π1, hleaves, hsz⟩,
    php_treeLS0_poly_size n⟩

end PNP.TreeLikeLovaszSchrijverGapsAtlas
