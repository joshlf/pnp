/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BPTParityGameLowerBoundsAndHierarchy
import PNP.SubPSPACEGameHierarchyAtlas
import PNP.SecondOrderTFNPWitnessingAtlas

/-!
# Atlas: Parity Games, Propositional Proofs, and the Game-Induction Hierarchy

This module gathers into one statement (`parity_games_proof_complexity_atlas`) the results of
`PNP.ParityGamePropositionalCore`, `PNP.BPTParityGameUpperBounds`, and
`PNP.BPTParityGameLowerBoundsAndHierarchy` on the parity-game principles studied by Arnold Beckmann,
Pavel Pudlák, and Neil Thapen (*Parity games and propositional proofs*, ACM Trans. Comput. Logic
15(2), Article 17, 2014), together with the sub-`PSPACE` game-induction atlas of
`PNP.SubPSPACEGameHierarchyAtlas` and the `TFNP` witnessing atlas of
`PNP.SecondOrderTFNPWitnessingAtlas`.

Every conjunct is the exact statement of an already-proved theorem. The atlas adds no new
mathematics beyond assembling them in one place.

## Contents

1. **Encoding and semantics:** unsatisfiability of `PG(n, k)` (`pgCNF_unsat`), of the fixed-game
   disjointness formulas (`pgDisjointCNF_unsat`), and of the determinacy formulas
   (`pgDeterminacyCNF_unsat`); soundness and completeness of the order-witness clauses
   (`pgWinCNFOf_sound`, `pgWinCNFOf_sat_iff`); and polynomial size (`pgCNF_size`).
2. **Upper bounds:** the DAG-resolution composition theorem (`dagRes_compose`), polynomial DAG and
   Frege refutations of the `2`-priority hub family (`hubPG_dagRes_poly_ub`,
   `hubPG_frege_poly_ub`), totality of the parity-game witness problem (`pgWitness_total`), and the
   embedding of `GI_1` into `2`-priority parity games (`gi1_reduces_to_pg`).
3. **Lower bounds and hierarchy:** substitution transfer for tree-like resolution
   (`treeRes_subst_transfer`), the `2 ^ n` tree-resolution lower bound on the hub family
   (`hubPG_treeRes_exp_lb`), the tree/DAG separation on parity games
   (`hubPG_treeRes_vs_dagRes_separation`), and the priority-hierarchy bridge
   (`bpt_priority_hierarchy_bridge`).
4. **Context atlases:** `sub_pspace_game_induction_grand_atlas` and
   `second_order_tfnp_witnessing_atlas`.
-/

namespace PNP.ParityGamesProofComplexityAtlas

open PNP.ParityGamePropositionalCore
open PNP.BPTParityGameUpperBounds
open PNP.BPTParityGameLowerBoundsAndHierarchy

/-- **Parity games and propositional proofs atlas (`parity_games_proof_complexity_atlas`):**
1. `PG(n, k)`, fixed-game disjointness, and determinacy formulas are unsatisfiable; witness
   clauses are sound and complete (satisfiable iff the player wins); the formulas have polynomial
   size;
2. DAG-resolution composition; `O(n^4)` DAG-resolution and polynomial Frege refutations of the
   `2`-priority hub family; totality of the parity-game witness problem; `GI_1` embeds into
   `2`-priority parity games;
3. substitution transfer for tree-like resolution; the `2 ^ n` tree-resolution lower bound and the
   tree/DAG separation on the hub family; the priority-hierarchy bridge;
4. the sub-`PSPACE` game-induction atlas and the first- and second-order `TFNP` witnessing atlas. -/
theorem parity_games_proof_complexity_atlas :
    (type_of% @pgCNF_unsat) ∧
    (type_of% @pgDisjointCNF_unsat) ∧
    (type_of% @pgDeterminacyCNF_unsat) ∧
    (type_of% @pgWinCNFOf_sound) ∧
    (type_of% @pgWinCNFOf_sat_iff) ∧
    (type_of% @pgCNF_size) ∧
    (type_of% @dagRes_compose) ∧
    (type_of% @hubPG_dagRes_poly_ub) ∧
    (type_of% @hubPG_frege_poly_ub) ∧
    (type_of% @pgWitness_total) ∧
    (type_of% @gi1_reduces_to_pg) ∧
    (type_of% @treeRes_subst_transfer) ∧
    (type_of% @hubPG_treeRes_exp_lb) ∧
    (type_of% @hubPG_treeRes_vs_dagRes_separation) ∧
    (type_of% @bpt_priority_hierarchy_bridge) ∧
    (type_of% @PNP.SubPSPACEGameHierarchyAtlas.sub_pspace_game_induction_grand_atlas) ∧
    (type_of% @PNP.KNTSecondOrder.second_order_tfnp_witnessing_atlas) :=
  ⟨@pgCNF_unsat, @pgDisjointCNF_unsat, @pgDeterminacyCNF_unsat, @pgWinCNFOf_sound, @pgWinCNFOf_sat_iff,
    @pgCNF_size,
    @dagRes_compose, @hubPG_dagRes_poly_ub, @hubPG_frege_poly_ub, @pgWitness_total,
    @gi1_reduces_to_pg, @treeRes_subst_transfer, @hubPG_treeRes_exp_lb,
    @hubPG_treeRes_vs_dagRes_separation, @bpt_priority_hierarchy_bridge,
    @PNP.SubPSPACEGameHierarchyAtlas.sub_pspace_game_induction_grand_atlas,
    @PNP.KNTSecondOrder.second_order_tfnp_witnessing_atlas⟩

end PNP.ParityGamesProofComplexityAtlas
