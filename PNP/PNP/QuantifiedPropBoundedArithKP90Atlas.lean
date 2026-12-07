/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekPudlakReflectionAndCollapse
import PNP.VNC1AndQuantifiedPropAtlas
import PNP.FiniteDomainIncompletenessAtlas
import PNP.ViToQuantifiedFregeGi

/-!
# Atlas: Quantified Propositional Calculi and Bounded Arithmetic after Krajíček–Pudlák (1990)

This capstone collects, in a single verified statement (`quantified_prop_bounded_arith_kp90_atlas`),
the mechanized content around Jan Krajíček and Pavel Pudlák, *Quantified propositional calculi and
fragments of bounded arithmetic*, Zeitschrift für mathematische Logik und Grundlagen der Mathematik
**36**(1):29–46 (1990), `doi:10.1002/malq.19900360106`.

## Pillars

1. **Rank calculus and simulation order** (`PNP.KrajicekPudlakQPCWitnessCore`): closure of
   `Σ^q_o ∪ Π^q_o` under subformulas and quantifier-free instantiation, strict `Σ^q_{o+1}`
   formulas, the abstract simulation preorder `PSimOn`, the chain
   `G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G` (`g_hierarchy_chain`), and the level collapse lemma
   (`g_level_collapse`).
2. **Witnessing** (`PNP.KrajicekPudlakGiWitnessingTheorem`): from a tree-like proof with
   `Σ^q_o ∪ Π^q_o` cuts of a sequent with strict `Σ^q_{o+1}` succedent, a cubic-size oracle decision
   tree with `Σ^q_o ∪ Π^q_o` queries computes quantifier-free witnesses
   (`kp_low_cut_witnessing`); for `G_0^*` the tree uses only quantifier-free tests
   (`kp_g0Star_boolean_witnessing`).
3. **Reflection** (`PNP.KrajicekPudlakReflectionAndCollapse`): transfer of the Extended Frege
   reflection theory to `G_1^*`, the simulation–reflection duality
   (`kp_g1Star_simulation_reflection_duality`), the optimality criterion
   (`kp_g1Star_optimality_criterion`), and `G_1^*` proofs of the reflection principle of `EF`
   (`g1Star_proves_own_reflection`).
4. **Published quantified propositional results** (`PNP.QuantifiedFregeG0AndG1Star`,
   `PNP.QuantifiedFregeGEquiv`, `PNP.ViToQuantifiedFregeGi`): `G_0 ≡_p Frege`,
   `G_1^* ≡_p EF`, the translations `S^1_2 → G_1^*` and `T^1_2 → G_1 ≤_p G_2^*`, and the
   translation of second-order `V^i` proofs into polynomial-size `G_i^*` proofs.
5. **Published atlases**: the Cook–Morioka `VNC¹` and quantified propositional atlas
   (`vnc1_and_quantified_prop_grand_atlas`) and the finite-domain incompleteness atlas
   (`finite_domain_incompleteness_atlas`), which connects optimal proof systems and reflection to
   the conjectures of Pudlák and of Krajíček–Pudlák.

## Scope notes

* The witnessing theorem requires cut formulas in `Σ^q_o ∪ Π^q_o`. It covers all `G_o^*` proofs of
  strict `Σ^q_{o+1}` sequents. Krajíček–Pudlák witnessing for full `G_{o+1}^*` (cuts on strict
  `Σ^q_{o+1}` formulas, with witness composition and free-cut elimination) is not mechanized here.
* The reflection duality is mechanized for `G_1^*` against circuit-presented proof systems, using
  the published `EF` reflection theory; mixed size measures (symbol size for `G_1^* → EF`, node
  count for `EF → G_1^*`) are stated explicitly.
* The equivalences between simulations among `G_i`, `G_i^*` for `i ≥ 2` and provability of their
  reflection principles in `S^i_2` / `T^i_2` are not mechanized here.
-/

set_option autoImplicit false

namespace PNP.KrajicekPudlakQPC

open PNP.QuantifiedFregeG

/-- **Pillar 1: rank calculus and simulation order.** Oracle-class closure under instantiation,
strict `Σ^q_{o+1}` instantiation, the hierarchy chain at every level, and the level collapse. -/
theorem kp90_rank_and_simulation_pillar :
    (type_of% @isSigOrPi_openQ_ex) ∧ (type_of% @isSigOrPi_openQ_all) ∧
    (type_of% @isStrictSigmaQ_openQ) ∧ (type_of% @pSimOn_trans) ∧
    (type_of% @g_hierarchy_chain) ∧ (type_of% @g_level_collapse) ∧
    (type_of% @g_hierarchy_sound) :=
  ⟨@isSigOrPi_openQ_ex, @isSigOrPi_openQ_all, @isStrictSigmaQ_openQ, @pSimOn_trans,
    @g_hierarchy_chain, @g_level_collapse, @g_hierarchy_sound⟩

/-- **Pillar 2: witnessing.** Oracle-tree witnessing for low-rank cuts, its `G_o^*` and Boolean
`G_0^*` specializations, and the resulting constructive soundness. -/
theorem kp90_witnessing_pillar :
    (type_of% @kp_low_cut_witnessing) ∧ (type_of% @kp_gStar_witnessing_rank) ∧
    (type_of% @kp_g0Star_boolean_witnessing) ∧ (type_of% @kp_witness_certifies) :=
  ⟨@kp_low_cut_witnessing, @kp_gStar_witnessing_rank, @kp_g0Star_boolean_witnessing,
    @kp_witness_certifies⟩

/-- **Pillar 3: reflection.** Transfer of reflection proofs between `G_1^*` and `EF`, `G_1^*`
self-reflection for `EF`, the simulation–reflection duality, the optimality criterion, and
separation transfer in the `G` hierarchy. -/
theorem kp90_reflection_pillar :
    (type_of% @g1Star_rfn_to_ef_rfn) ∧ (type_of% @ef_rfn_to_g1Star_rfn) ∧
    (type_of% @g1Star_proves_own_reflection) ∧
    (type_of% @kp_g1Star_simulation_reflection_duality) ∧
    (type_of% @kp_g1Star_optimality_criterion) ∧ (type_of% @g_level_separation_transfer) :=
  ⟨@g1Star_rfn_to_ef_rfn, @ef_rfn_to_g1Star_rfn, @g1Star_proves_own_reflection,
    @kp_g1Star_simulation_reflection_duality, @kp_g1Star_optimality_criterion,
    @g_level_separation_transfer⟩

/-- **Pillar 4: published quantified propositional results.** `G_0 ≡_p Frege`, `G_1^* ≡_p EF`,
`S^1_2 → G_1^*`, `T^1_2 → G_1 ≤_p G_2^*`, and `V^i → G_i^*`. -/
theorem kp90_published_qpc_pillar :
    (type_of% @g0_p_equiv_ef_frege) ∧ (type_of% @g1Star_p_equiv_ef) ∧
    (type_of% @s12_translates_to_g1Star_and_ef) ∧ (type_of% @t12_translates_to_g1_and_g2Star) ∧
    (type_of% @PNP.SecondOrderPHHierarchy.vi_proof_translates_to_poly_gStar) :=
  ⟨@g0_p_equiv_ef_frege, @g1Star_p_equiv_ef, @s12_translates_to_g1Star_and_ef,
    @t12_translates_to_g1_and_g2Star, @PNP.SecondOrderPHHierarchy.vi_proof_translates_to_poly_gStar⟩

/-- **Atlas: quantified propositional calculi and bounded arithmetic after Krajíček–Pudlák.**
Bundles the three pillars of this development with the published quantified propositional
results, the Cook–Morioka `VNC¹` atlas, and the finite-domain incompleteness atlas. -/
theorem quantified_prop_bounded_arith_kp90_atlas :
    (type_of% kp90_rank_and_simulation_pillar) ∧ (type_of% kp90_witnessing_pillar) ∧
    (type_of% kp90_reflection_pillar) ∧ (type_of% kp90_published_qpc_pillar) ∧
    (type_of% PNP.CookMoriokaVNC1.vnc1_and_quantified_prop_grand_atlas) ∧
    (type_of% PNP.FiniteDomainIncompletenessAtlas.finite_domain_incompleteness_atlas) :=
  ⟨kp90_rank_and_simulation_pillar, kp90_witnessing_pillar, kp90_reflection_pillar,
    kp90_published_qpc_pillar, PNP.CookMoriokaVNC1.vnc1_and_quantified_prop_grand_atlas,
    PNP.FiniteDomainIncompletenessAtlas.finite_domain_incompleteness_atlas⟩

/-- **Concrete corollary: `G_1^*` and Extended Frege agree on reflection up to polynomials.**
Polynomial symbol-size `G_1^*` proofs of the reflection principle of a polynomial-size circuit
proof system give polynomial `EF` proofs, and polynomial `EF` proofs give polynomial-node `G_1^*`
proofs. -/
theorem kp90_g1Star_ef_reflection_agreement (P : PNP.EFReflectionPrinciple.CircuitProofSystem) :
    (HasPolyG1StarRfn P → PNP.EFReflectionPrinciple.HasPolyRfn P) ∧
    (PNP.EFReflectionPrinciple.HasPolyRfn P → HasPolyG1StarRfnLines P) :=
  ⟨hasPolyRfn_of_hasPolyG1StarRfn, hasPolyG1StarRfnLines_of_hasPolyRfn⟩

end PNP.KrajicekPudlakQPC
