/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CookMoriokaTreeRecVNC1Core
import PNP.CookMoriokaVNC1FregeTranslation
import PNP.CookMoriokaVNC1HierarchyAndWitness
import PNP.FormulaEvalAndNC1Atlas
import PNP.FregeTreeAndLogDepthEquiv
import PNP.QuantifiedFregeGEquiv
import PNP.SecondOrderTFNPWitnessingAtlas

/-!
# Grand Atlas: Cook–Morioka (2005) `VNC¹`, Quantified Propositional Calculus `G_i`, and `NC¹`

This capstone atlas unites our three-module formalization of Stephen Cook and Tsuyoshi Morioka's
*Quantified Propositional Calculus and a Second-Order Theory for `NC¹`* (*Archive for Mathematical
Logic* **44**(6):711–749, 2005; Cook–Nguyen, *Logical Foundations of Proof Complexity*,
Chapters IX–X) with four published repository atlases into a single verified theorem
(`vnc1_and_quantified_prop_grand_atlas`):

1. **Pillar 1 — `TreeRec` / `MFV` / `BFVP` & `VNC¹` Core (`PNP.CookMoriokaTreeRecVNC1Core`):**
   choice-free existence and uniqueness of complete binary tree evaluation traces
   (`treeEvalTrace_exists_unique`), syntactic `V⁰` uniqueness (`v0_proves_treeRec_unique`),
   `VNC1TreeRecProof := V⁰ + TreeRec` and faithful embedding into `VNC1Proof` (`vnc1_derives_treeRec`,
   `vnc1TreeRec_to_vnc1`), provable totality of `BFVP`, `MFV`, and carry-lookahead binary addition,
   and `AC⁰`/`NC¹` composition closure (`nc1_closed_under_ac0_comp`).
2. **Pillar 2 — `VNC¹ ↔ Frege / NC¹-Frege / G_0` Translation & Reflection
   (`PNP.CookMoriokaVNC1FregeTranslation`):**
   explicit `O(log n)`-depth polynomial-size propositional translation `‖φ‖_n` (`propTranslate`),
   `treeEvalFormula`, constructive `DAGFregeProof → GDAGProof 0` simulation (`g0OfDAGFrege`),
   polynomial-size `Frege` / `NC¹`-Frege / `TreeFrege` / `G_0` proof translation from both
   `VNC1Proof` and `VNC1TreeRecProof`, converse `VNC¹ ⊢ RFN(NC¹-Frege / Frege)`, `NC¹`-Frege
   self-reflection, `G_0 ≡_p Frege ≡_p TreeFrege ≡_p NC¹-Frege`, and superpolynomial `G_0`
   lower-bound transfer (`g0_superpoly_lb_implies_vnc1_unprovable`).
3. **Pillar 3 — `VNC¹ ↔ NC¹ / ALOGTIME` Witnessing & Complete Second-Order Chain
   (`PNP.CookMoriokaVNC1HierarchyAndWitness`):**
   exact `VNC¹` and `VNC1TreeRecProof` `Σ^B_1` witnessing in `NC¹` / `ALOGTIME`, exact
   equivalence `ProvablyDefinesLang .vnc1 L ↔ InUniformNC1 L ↔ InUniformAlogtime L`, converse
   `TreeRec` definability (`uniform_treeRec_definable_in_vnc1`), `VNC¹` provability of `PHP`,
   `Count_q`, `Majority`, `Parity`, and `NUMONES` matching `Frege`, unconditional strict
   separations `V⁰ ⊊ V⁰[2] ⊊ VTC⁰ ⊆ VNC¹` and `V⁰[p] ⊊ VTC⁰ ⊆ VNC¹`, and the full chain
   `V⁰ ⊊ V⁰[p] ⊊ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹ ⊆ U¹₂ ⊆ V¹₂` with reverse-mathematics
   collapse transfers.
4. **Pillar 4 — Buss `BFVP ∈ ALOGTIME = NC¹`, `CVP ↔ BFVP`, & `KRW`
   (`PNP.FormulaEvalAndNC1Atlas`):**
   `alogtime_bfvp_nc1_grand_atlas`.
5. **Pillar 5 — `TreeFrege ≡_p DAGFrege ≡_p NC¹-Frege` & `PHP` Phase Transition
   (`PNP.FregeTreeAndLogDepthEquiv`):**
   `frege_tree_dag_logdepth_grand_synthesis`.
6. **Pillar 6 — Krajíček–Pudlák Quantified Propositional Calculus `G_i` Hierarchy
   (`PNP.QuantifiedFregeGEquiv`):**
   `g_hierarchy_and_bounded_arith_synthesis`.
7. **Pillar 7 — First- and Second-Order `TFNP` Witnessing & Seven-Tier Lattice
   (`PNP.SecondOrderTFNPWitnessingAtlas`):**
   `second_order_tfnp_witnessing_atlas`.

All theorems rely solely on Lean's standard axioms (`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.CookMoriokaVNC1

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith

/-- **Cook–Morioka `TreeRec` Core and `VNC¹ ↔ Frege / G_0` Translation Pillar:**
Bundles the balanced tree-recursion core (`CookMoriokaTreeRecVNC1Core`) with the full
propositional translation, `G_0` simulation, reflection bridge, and lower-bound transfer
(`CookMoriokaVNC1FregeTranslation`). -/
theorem vnc1_treerec_and_frege_pillar :
    (type_of% treeEvalTrace_exists_unique) ∧
    (∀ (spec : TreeRecSpec) (Z₁ Z₂ : Nat),
      Nonempty (type_of% (v0_proves_treeRec_unique spec Z₁ Z₂))) ∧
    (∀ (spec : TreeRecSpec) (Z : Nat), spec.hasStrVar Z = false →
      Nonempty (VNC1Proof [] [] [.bExStr Z spec.lenTerm (treeRecForm spec Z)])) ∧
    (∀ L Γ Δ, Nonempty (VNC1TreeRecProof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
    (type_of% nc1_closed_under_ac0_comp) ∧
    (type_of% cook_morioka_vnc1_frege_correspondence) ∧
    (type_of% g0_superpoly_lb_implies_vnc1_unprovable) :=
  ⟨treeEvalTrace_exists_unique,
   fun spec Z₁ Z₂ => ⟨v0_proves_treeRec_unique spec Z₁ Z₂⟩,
   fun spec Z hZ => ⟨vnc1_derives_treeRec spec Z hZ⟩,
   fun _ _ _ => Nonempty.map vnc1TreeRec_to_vnc1,
   nc1_closed_under_ac0_comp,
   cook_morioka_vnc1_frege_correspondence,
   g0_superpoly_lb_implies_vnc1_unprovable⟩

/-- **Cook–Morioka Witnessing, `BFVP` Completeness, and Second-Order Hierarchy Pillar:**
Bundles the complete second-order inclusion chain (`cook_morioka_second_order_chain`),
`BFVP`/`MFV` provability and `NC¹`-completeness (`vnc1_bfvp_and_nc1_completeness`),
multi-bit `TreeRec` witnessing (`uniform_treeRec_fn_witnessed_and_definable`),
`majWord` uniformity (`majWord_in_uniform_tc0_and_nc1`), and unconditional prime-modulus
separations (`v0_strictly_below_v0ModP_strictly_below_vnc1`). -/
theorem vnc1_witnessing_and_hierarchy_pillar :
    (type_of% cook_morioka_second_order_chain) ∧
    (type_of% vnc1_bfvp_and_nc1_completeness) ∧
    (type_of% uniform_treeRec_fn_witnessed_and_definable) ∧
    (type_of% majWord_in_uniform_tc0_and_nc1) ∧
    (type_of% v0_strictly_below_v0ModP_strictly_below_vnc1) :=
  ⟨cook_morioka_second_order_chain,
   vnc1_bfvp_and_nc1_completeness,
   uniform_treeRec_fn_witnessed_and_definable,
   majWord_in_uniform_tc0_and_nc1,
   v0_strictly_below_v0ModP_strictly_below_vnc1⟩

/-- **Grand Capstone Atlas — Cook–Morioka (2005) `VNC¹`, Quantified Propositional Calculus `G_i`,
and `NC¹` (`vnc1_and_quantified_prop_grand_atlas`):**
Unifies all seven verified pillars:
1. Balanced tree recursion (`TreeRec` / `MFV` / `BFVP`), `VNC1TreeRecProof ⊆ VNC1Proof`, and
   `AC⁰`/`NC¹` closure;
2. `VNC¹ → Frege / NC¹-Frege / TreeFrege / G_0` propositional translation, converse reflection
   `VNC¹ ⊢ RFN(NC¹-Frege / Frege)`, and `G_0` lower-bound transfer;
3. `VNC¹ ↔ NC¹ / ALOGTIME` witnessing, converse `TreeRec` definability, `PHP` and `Count_q`
   provability matching `Frege`, and the full chain
   `V⁰ ⊊ V⁰[p] ⊊ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹ ⊆ U¹₂ ⊆ V¹₂`;
4. Buss `BFVP ∈ ALOGTIME = NC¹`, `CVP ↔ BFVP`, and `KRW` (`alogtime_bfvp_nc1_grand_atlas`);
5. Krajíček `TreeFrege ≡_p DAGFrege`, Bonet–Buss `NC¹`-Frege `≡_p` Frege, and `PHP` depth phase
   transition (`frege_tree_dag_logdepth_grand_synthesis`);
6. Krajíček–Pudlák quantified propositional calculus hierarchy `G_0 ≡_p Frege`, `G_1^* ≡_p EF`,
   `G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G`, `S¹₂ → G_1^*`, and `T¹₂ → G_1`
   (`g_hierarchy_and_bounded_arith_synthesis`);
7. First- and second-order `TFNP` witnessing and the seven-tier Cook–Nguyen lattice
   (`second_order_tfnp_witnessing_atlas`). -/
theorem vnc1_and_quantified_prop_grand_atlas :
    (type_of% vnc1_treerec_and_frege_pillar) ∧
    (type_of% vnc1_witnessing_and_hierarchy_pillar) ∧
    (type_of% PNP.FormulaEvalAndNC1Atlas.alogtime_bfvp_nc1_grand_atlas) ∧
    (type_of% PNP.FregeTreeAndLogDepth.frege_tree_dag_logdepth_grand_synthesis) ∧
    (type_of% PNP.QuantifiedFregeG.g_hierarchy_and_bounded_arith_synthesis) ∧
    (type_of% PNP.KNTSecondOrder.second_order_tfnp_witnessing_atlas) :=
  ⟨vnc1_treerec_and_frege_pillar,
   vnc1_witnessing_and_hierarchy_pillar,
   PNP.FormulaEvalAndNC1Atlas.alogtime_bfvp_nc1_grand_atlas,
   PNP.FregeTreeAndLogDepth.frege_tree_dag_logdepth_grand_synthesis,
   PNP.QuantifiedFregeG.g_hierarchy_and_bounded_arith_synthesis,
   PNP.KNTSecondOrder.second_order_tfnp_witnessing_atlas⟩

end PNP.CookMoriokaVNC1
