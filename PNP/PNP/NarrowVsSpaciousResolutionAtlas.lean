/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NarrowSpaciousPebblingCore
import PNP.NordstromClauseSpaceProjectionEngine
import PNP.NordstromSpaceVsWidthSeparation
import PNP.ResolutionBlackboardSpaceCore
import PNP.PebblingDAGAndBWCore
import PNP.PebblingSubstitutionTimeSpace
import PNP.BCIPPebblingNSVsPCExponentialSep
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.ResolutionSpaceTimeGrandAtlas
import PNP.TotalSymbolSpaceLowerBoundsAndAtlas

/-!
# Narrow Proofs May Be Spacious: Unified Resolution Space-Width-Length Grand Atlas

This capstone module unifies the `OR₂`-substituted pebbling core (`NarrowSpaciousPebblingCore`),
the universal clause-space-to-black–white-pebbling projection engine
(`NordstromClauseSpaceProjectionEngine`), and the unconditional `Ω(√N)` pyramid and `Ω(log N)`
binary-tree Resolution clause-space separations (`NordstromSpaceVsWidthSeparation`) with the
broader blackboard proof-space landscape (`ResolutionBlackboardSpaceCore`, `PebblingDAGAndBWCore`,
`PebblingSubstitutionTimeSpace`, `AlgebraicVsSemiAlgebraicSpaceAtlas`,
`ResolutionSpaceTimeGrandAtlas`, and `TotalSymbolSpaceLowerBoundsAndAtlas`):

1. **Pyramid & Binary-Tree Dichotomy Summaries (`narrow_proofs_spacious_pyramid_summary`,
   `narrow_proofs_spacious_tree_summary`):**
   Side-by-side comparison on the exact same DAG `Π_h` (`N = tri h = Θ(h²)` vertices) and `T_h`
   (`N = 2^h - 1` vertices):
   - Unsubstituted `pebCNF G` collapses to **constant clause space `≤ 3`** and linear length
     `≤ 3 * N + 1`.
   - `OR₂`-substituted `pebOR2CNF G` is an unsatisfiable **`4`-CNF** (`cnfWidth ≤ 4`) with linear
     `DAGRes` size `≤ 10 * N + 5` and constant width `≤ 4`, with sound `SatOR2` step transitions
     and support-bounded BW-pebbling compilation.
   - `XOR₂`-substituted `pebXorCNF G` is an unsatisfiable **`6`-CNF** (`cnfWidth ≤ 6`) with linear
     `DAGRes` size `≤ 26 * N + 6` and constant width `≤ 6`, yet EVERY blackboard Resolution
     refutation (`ResConfigProof` or `ResSpaceProof`) requires clause space **`Ω(√N)` on pyramids**
     (`h ≤ 6 * clauseSpace + 25`, `tri h ≤ (6 * clauseSpace + 25) ^ 2`) and **`Ω(log N)` on
     complete binary trees** (`h / 2 ≤ clauseSpace + 1`).
2. **Unified Grand Atlas (`narrow_vs_spacious_resolution_grand_atlas`):**
   Combines all five pillars in a single unconditional capstone theorem:
   - Pillar 1: `OR₂`-pebbling `4`-CNF core and `SubcfgDeriv → BWPebTrace` compiler;
   - Pillar 2: Universal clause-space-to-BW-pebbling projection engine (`bwPebCost G ≤ s + 3`) for
     every `PebDAG G`;
   - Pillar 3: Klawe pyramid (`Ω(h) = Ω(√N)`) and tree (`Ω(h) = Ω(log N)`) black–white pebbling
     and Resolution clause-space separations;
   - Pillar 4: Strict non-reversibility of Atserias–Dalmau (`width - k ≤ clauseSpace` holds
     universally, while its converse fails by `Ω(√N)` vs `O(1)` even at linear length) together
     with `pebCNF` constant-space collapse (`≤ 3`);
   - Pillar 5: Integration with the published Resolution space–time–width atlas
     (`resolution_space_time_width_grand_atlas`) and total-symbol-space atlas
     (`propositional_proof_space_grand_atlas`).

## References

- Maria M. Klawe (1985), *A Tight Bound for Black and White Pebbles on the Pyramid*,
  J. ACM 32(1):218–228 (`doi:10.1145/2455.214115`).
- Albert Atserias and Víctor Dalmau (2008), *A Combinatorial Characterization of Resolution Width*,
  J. Comput. System Sci. 74(3):323–334.
- Eli Ben-Sasson and Jakob Nordström (2008), *Short Proofs May Be Spacious: An Optimal Separation
  of Space and Length in Resolution*, FOCS 2008, 709–718 (J. ACM 58(6), 2011).
- Jakob Nordström (2009), *Narrow Proofs May Be Spacious: Separating Space and Width in
  Resolution*, SIAM J. Comput. 39(1):59–121 (`doi:10.1137/060668250`; STOC 2006).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NarrowVsSpaciousResolutionAtlas

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.TreeCPDensityCore (tri)
open PNP.NarrowSpaciousPebblingCore
open PNP.NordstromClauseSpaceProjectionEngine
open PNP.NordstromSpaceVsWidthSeparation
open PNP.BCIPPebblingNSVsPCExponentialSep
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.ResolutionSpaceTimeGrandAtlas
open PNP.TotalSymbolSpaceLowerBoundsAndAtlas

/-- **Complete Pyramid DAG Dichotomy (`narrow_proofs_spacious_pyramid_summary`):**
on the height-`h` pyramid DAG `Π_h = pyrPebDAG h hh` (`N = tri h = Θ(h²)` vertices):
1. Klawe's black–white pebbling cost grows linearly in `h`: `h ≤ 6 * bwPebCost Π_h + 7`;
2. Unsubstituted `pebCNF Π_h` has constant clause space `≤ 3` and length `≤ 3 * N + 1`;
3. `OR₂`-substituted `pebOR2CNF Π_h` is an unsatisfiable `4`-CNF (`cnfWidth ≤ 4`) with `DAGRes`
   width `≤ 4` and linear size `≤ 10 * N + 5`;
4. `XOR₂`-substituted `pebXorCNF Π_h` is an unsatisfiable `6`-CNF (`cnfWidth ≤ 6`) with `DAGRes`
   width `≤ 6` and linear size `≤ 26 * N + 6`, yet every `ResConfigProof` and every `ResSpaceProof`
   requires `Ω(√N)` clause space (`h ≤ 6 * clauseSpace + 25` and `N ≤ (6 * clauseSpace + 25) ^ 2`). -/
theorem narrow_proofs_spacious_pyramid_summary (h : Nat) (hh : 1 ≤ h) :
    let G := pyrPebDAG h hh
    (h ^ 2 ≤ 2 * G.numVerts ∧ G.numVerts ≤ h ^ 2) ∧
    h ≤ 6 * bwPebCost G + 7 ∧
    (∃ π_plain : ResConfigProof (pebCNF G),
      π_plain.clauseSpace ≤ 3 ∧ π_plain.length ≤ 3 * tri h + 1) ∧
    (CNF.Unsatisfiable (pebOR2CNF G) ∧ cnfWidth (pebOR2CNF G) ≤ 4 ∧
      ∃ π_or : DAGResProof (pebOR2CNF G), π_or.size ≤ 10 * tri h + 5 ∧ π_or.width ≤ 4) ∧
    (CNF.Unsatisfiable (pebXorCNF G) ∧ cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ π_dag : DAGResProof (pebXorCNF G), π_dag.size ≤ 26 * tri h + 6 ∧ π_dag.width ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G),
        h ≤ 6 * π.clauseSpace + 25 ∧ tri h ≤ (6 * π.clauseSpace + 25) ^ 2) ∧
      (∀ π : ResSpaceProof (pebXorCNF G),
        h ≤ 6 * resClauseSpace π + 25 ∧ tri h ≤ (6 * resClauseSpace π + 25) ^ 2)) := by
  have hp := pebXorCNF_pyramid_space_vs_width_and_length h hh
  refine ⟨pyrPebDAG_numVerts_theta_sq h hh, bwPeb_pyramid_lower_bound h hh,
    (pebCNF_const_clauseSpace (pyrPebDAG h hh)).1,
    ⟨pebOR2CNF_unsat _, cnfWidth_pebOR2CNF_le_4 _,
      pebOR2CNF_dagRes_linear_const_width (pyrPebDAG h hh)⟩,
    ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2,
      fun π => pebXorCNF_pyramid_resSpace_clauseSpace_lb h hh π⟩⟩

/-- **Complete Binary-Tree DAG Dichotomy (`narrow_proofs_spacious_tree_summary`):**
on the height-`h` complete binary tree `T_h = treePebDAG h hh` (`h ≥ 2`, `N = 2^h - 1` vertices):
1. Black–white pebbling cost is `Ω(h) = Ω(log N)`: `h / 2 + 2 ≤ bwPebCost T_h`;
2. Unsubstituted `pebCNF T_h` has constant clause space `≤ 3` and length `≤ 3 * N + 1`;
3. `OR₂`-substituted `pebOR2CNF T_h` is an unsatisfiable `4`-CNF with `DAGRes` width `≤ 4` and
   linear size `≤ 10 * N + 5`;
4. `XOR₂`-substituted `pebXorCNF T_h` is an unsatisfiable `6`-CNF with `ResConfigProof` width `≤ 6`
   and linear length `≤ 26 * N + 5`, yet every `ResConfigProof` and every `ResSpaceProof` requires
   `Ω(log N)` clause space (`h / 2 ≤ clauseSpace + 1`). -/
theorem narrow_proofs_spacious_tree_summary (h : Nat) (hh : 1 ≤ h) (hh2 : 2 ≤ h) :
    let G := treePebDAG h hh
    h / 2 + 2 ≤ bwPebCost G ∧
    (∃ π_plain : ResConfigProof (pebCNF G),
      π_plain.clauseSpace ≤ 3 ∧ π_plain.length ≤ 3 * (2 ^ h - 1) + 1) ∧
    (CNF.Unsatisfiable (pebOR2CNF G) ∧ cnfWidth (pebOR2CNF G) ≤ 4 ∧
      ∃ π_or : DAGResProof (pebOR2CNF G), π_or.size ≤ 10 * (2 ^ h - 1) + 5 ∧ π_or.width ≤ 4) ∧
    (CNF.Unsatisfiable (pebXorCNF G) ∧ cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ π₀ : ResConfigProof (pebXorCNF G),
        π₀.length ≤ 26 * (2 ^ h - 1) + 5 ∧ π₀.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G), h / 2 ≤ π.clauseSpace + 1) ∧
      (∀ π : ResSpaceProof (pebXorCNF G), h / 2 ≤ resClauseSpace π + 1)) := by
  have ht := pebXorCNF_tree_space_vs_width_via_bwPeb h hh hh2
  refine ⟨bwPeb_tree_lower_bound h hh hh2, (pebCNF_const_clauseSpace (treePebDAG h hh)).1,
    ⟨pebOR2CNF_unsat _, cnfWidth_pebOR2CNF_le_4 _,
      pebOR2CNF_dagRes_linear_const_width (treePebDAG h hh)⟩,
    ht⟩

/-- **Narrow vs. Spacious Resolution Grand Atlas (`narrow_vs_spacious_resolution_grand_atlas`):**
unified capstone theorem bundling:
1. **Pillar 1 (`OR₂`-Pebbling `4`-CNF Core & Subconfiguration-to-BW-Pebbling Compiler):**
   every `G : PebDAG` yields an unsatisfiable `4`-CNF `pebOR2CNF G` of `DAGRes` width `≤ 4` and
   linear size `≤ 10 * G.numVerts + 5`, and every `SubcfgDeriv G` compiles to a complete
   `BWPebTrace G` with `tr.peak ≤ D.peak` (`bwPebCost G ≤ D.peak`).
2. **Pillar 2 (Universal Clause-Space-to-Black–White-Pebbling Projection Engine):**
   for every `G : PebDAG`, every `ResConfigProof (pebXorCNF G)` and every
   `ResSpaceProof (pebXorCNF G)` projects to a `BWPebTrace G` of peak `≤ clauseSpace + 3`, and
   every `OR2SupportWitness π s` on `pebOR2CNF G` projects to a `BWPebTrace G` of peak `≤ s + 3`.
3. **Pillar 3 (Klawe Pyramid `Ω(√N)` & Binary-Tree `Ω(log N)` Separations):**
   unconditional `Ω(√N)` clause-space lower bounds on `pebXorCNF (pyrPebDAG h hh)` alongside
   constant width `≤ 6` and linear size `≤ 26 * N + 6`, and `Ω(log N)` clause-space lower bounds on
   `pebXorCNF (treePebDAG h hh)`.
4. **Pillar 4 (Strict Non-Reversibility of Atserias–Dalmau & Substitution Necessity):**
   universal Atserias–Dalmau `w - k ≤ resClauseSpace π` side-by-side with the `Ω(√N)` vs `O(1)`
   counterexample family and the universal `clauseSpace ≤ 3` collapse of unsubstituted `pebCNF G`.
5. **Pillar 5 (Broader Space–Time–Width & Total-Symbol-Space Landscape):**
   direct integration with `resolution_space_time_width_grand_atlas` (Esteban–Torán TreeRes
   simulation, Ben-Sasson–Nordström time–space trade-off, Bonacina–Galesi–Thapen quadratic
   `Ω(n²)` total space on `phpCNF n`, and cross-system `CP`/`PCR`/`Res` dichotomies) and
   `propositional_proof_space_grand_atlas` (`TotalSymbolSpaceLowerBoundsAndAtlas`). -/
theorem narrow_vs_spacious_resolution_grand_atlas :
    -- Pillar 1: `OR₂`-pebbling `4`-CNF core & `SubcfgDeriv → BWPebTrace` compiler
    (∀ G : PebDAG,
      CNF.Unsatisfiable (pebOR2CNF G) ∧ cnfWidth (pebOR2CNF G) ≤ 4 ∧
      (∃ π : DAGResProof (pebOR2CNF G), π.size ≤ 10 * G.numVerts + 5 ∧ π.width ≤ 4) ∧
      (∀ D : SubcfgDeriv G, (∃ tr : BWPebTrace G, tr.peak ≤ D.peak) ∧ bwPebCost G ≤ D.peak)) ∧
    -- Pillar 2: Universal Clause-Space-to-BW-Pebbling Projection Engine
    (∀ G : PebDAG,
      (∀ π : ResConfigProof (pebXorCNF G),
        (∃ tr : BWPebTrace G, tr.peak ≤ π.clauseSpace + 3) ∧ bwPebCost G ≤ π.clauseSpace + 3) ∧
      (∀ π : ResSpaceProof (pebXorCNF G),
        (∃ tr : BWPebTrace G, tr.peak ≤ resClauseSpace π + 3) ∧
        bwPebCost G ≤ resClauseSpace π + 3) ∧
      (∀ (π : ResConfigProof (pebOR2CNF G)) (s : Nat), OR2SupportWitness π s →
        (∃ tr : BWPebTrace G, tr.peak ≤ s + 3) ∧ bwPebCost G ≤ s + 3)) ∧
    -- Pillar 3: Klawe Pyramid `Ω(√N)` & Complete Binary-Tree `Ω(log N)` Separations
    (∀ (h : Nat) (hh : 1 ≤ h),
      h ≤ 6 * bwPebCost (pyrPebDAG h hh) + 7 ∧
      (∃ π_dag : DAGResProof (pebXorCNF (pyrPebDAG h hh)),
        π_dag.size ≤ 26 * tri h + 6 ∧ π_dag.width ≤ 6) ∧
      (∀ π : ResSpaceProof (pebXorCNF (pyrPebDAG h hh)),
        h ≤ 6 * resClauseSpace π + 25 ∧ tri h ≤ (6 * resClauseSpace π + 25) ^ 2)) ∧
    (∀ (h : Nat) (hh : 1 ≤ h), 2 ≤ h →
      h / 2 + 2 ≤ bwPebCost (treePebDAG h hh) ∧
      (∀ π : ResSpaceProof (pebXorCNF (treePebDAG h hh)), h / 2 ≤ resClauseSpace π + 1)) ∧
    -- Pillar 4: Non-Reversibility of Atserias–Dalmau & Unsubstituted `pebCNF` Collapse
    ((∀ {n : Nat} {cnf : CNF n} (k w : Nat),
        cnfWidth cnf ≤ k → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
        ∀ π : ResSpaceProof cnf, w - k ≤ resClauseSpace π) ∧
      (∀ S : Nat, ∃ (n : Nat) (cnf : CNF n),
        CNF.Unsatisfiable cnf ∧ cnfWidth cnf ≤ 6 ∧
        (∃ π_dag : DAGResProof cnf, π_dag.width ≤ 6) ∧
        (∀ π : ResSpaceProof cnf, S < resClauseSpace π)) ∧
      (∀ G : PebDAG,
        (∃ π : ResConfigProof (pebCNF G), π.clauseSpace ≤ 3 ∧ π.length ≤ 3 * G.numVerts + 1) ∧
        (∃ π' : ResSpaceProof (pebCNF G),
          resClauseSpace π' ≤ 3 ∧ π'.steps.length ≤ 3 * G.numVerts + 1))) ∧
    -- Pillar 5: Integration with Published Space–Time–Width & Total-Symbol-Space Atlases
    ((∀ (n : Nat) (π : ResConfigProof (phpCNF n)),
        n ^ 2 / 4 ≤ π.totalSpace ∧ (8 ≤ n → n ^ 2 / 64 ≤ π.totalSpace)) ∧
      (∀ {n : Nat} {cnf : CNF n} (k w : Nat),
        cnfWidth cnf ≤ k → k ≤ w → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
        ∀ π_res : ResSpaceProof cnf,
          (w - k) ^ 2 / 8 ≤ resTotalSpace π_res ∧ w - k ≤ resClauseSpace π_res) ∧
      (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
        let G := csTradeoffDAG k L m hk hL hm
        cnfWidth (pebXorCNF G) ≤ 6 ∧
        (∃ p1 : ResConfigProof (pebXorCNF G),
          p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
        (∃ p2 : ResConfigProof (pebXorCNF G),
          p2.clauseSpace ≤ 34 ∧ p2.maxWidth ≤ 6) ∧
        (∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat),
          q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length)) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : ResSpaceProof cnf),
        ∃ π_cp : CPSpaceProof cnf, cpLineSpace π_cp ≤ resClauseSpace π + 3)) := by
  have had := atserias_dalmau_not_reversible
  have hst := resolution_space_time_width_grand_atlas
  have hts := propositional_proof_space_grand_atlas
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G
    exact ⟨pebOR2CNF_unsat G, cnfWidth_pebOR2CNF_le_4 G, pebOR2CNF_dagRes_linear_const_width G,
      fun D => ⟨subcfgDeriv_to_bwPebTrace D, bwPebCost_le_subcfgDeriv_peak D⟩⟩
  · intro G
    exact ⟨fun π => pebXorCNF_clauseSpace_to_bwPebble π,
      fun π => pebXorCNF_resSpace_clauseSpace_to_bwPebble π,
      fun π s W => pebOR2CNF_clauseSpace_to_bwPebble_of_support W⟩
  · intro h hh
    have hp := pebXorCNF_pyramid_space_vs_width_and_length h hh
    exact ⟨bwPeb_pyramid_lower_bound h hh, hp.2.2.2.1,
      fun π => pebXorCNF_pyramid_resSpace_clauseSpace_lb h hh π⟩
  · intro h hh hh2
    exact ⟨bwPeb_tree_lower_bound h hh hh2,
      (pebXorCNF_tree_space_vs_width_via_bwPeb h hh hh2).2.2.2.2⟩
  · exact ⟨had.1, had.2.2.2, fun G => pebCNF_const_clauseSpace G⟩
  · exact ⟨hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.1, hts.1⟩

end PNP.NarrowVsSpaciousResolutionAtlas
