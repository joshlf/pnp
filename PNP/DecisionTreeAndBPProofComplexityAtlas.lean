/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BDK20DecisionTreeSequentCore
import PNP.BDK20Depth1LKSimTheorem
import PNP.BDK20LNDTNormalFormTheorem
import PNP.BDK20NondetDecisionTreeSimTheorem
import PNP.BDK20Depth2LKSimTheorem
import PNP.BDK20ExtendedBPCore
import PNP.BDK20LKFregeEquiv
import PNP.BDK20ExtendedBPFregeSimulationTheorem
import PNP.Segerlind08ReorderingAndResKCore
import PNP.Segerlind08TreeOBDDAndColGenCore
import PNP.Segerlind08OBDDVsResLogNSeparationTheorem
import PNP.OBDDReorderingSeparations
import PNP.FregeTreeAndLogDepthEquiv
import PNP.ResKCoreAndHierarchy
import PNP.UniformRefutersUnconditionalIS12Atlas

/-!
# Unified Decision-Tree, Branching-Program, and OBDD Proof Complexity Atlas

This atlas synthesizes two foundational proof-complexity works into the live `OBDD`, `Res(k)`,
and Frege/sequent-calculus hierarchy, fenced cleanly against the four classical `P` vs. `NP`
barriers without assuming Peano consistency (with a single strictly isolated Peano-conditional
grand capstone at the end):

1. **Buss–Das–Knop (CSL 2020, `https://doi.org/10.4230/LIPIcs.CSL.2020.12`):**
   - Decision-tree sequent calculus `LDT` and depth-1 sequent calculus `1-LK`:
     `LDT ≡_p 1-LK`, `Tree-1-LK ≤_p Tree-LDT`, and `Tree-LDT ≤_{qp} Tree-1-LK`
     (Theorems 3.9–3.10; `PNP.BDK20DecisionTreeSequentCore`, `PNP.BDK20Depth1LKSimTheorem`).
   - Nondeterministic decision-tree sequent calculus `LNDT`, normal-form reduction `LNDT_NF`
     (Proposition 4.5, Theorem 4.6; `PNP.BDK20LNDTNormalFormTheorem`), DAG-vs-tree equivalence
     `Tree-LNDT ≡_p LDT` (Theorem 4.7; `PNP.BDK20NondetDecisionTreeSimTheorem`), and depth-2
     sequent equivalence `LNDT ≡_p 2-LK` and `Tree-LNDT ≡_p Tree-2-LK` (Theorem 4.9;
     `PNP.BDK20Depth2LKSimTheorem`).
   - Extended branching-program sequent calculi `eLDT` and `eLNDT`, semantic equivalence with
     deterministic/nondeterministic branching programs including Example 5.5 and Lemmas 5.10–5.11
     (`PNP.BDK20ExtendedBPCore`), `LK ≡_p DAGFrege` (`PNP.BDK20LKFregeEquiv`), polynomial
     simulation `LK`/`DAGFrege ≤_p eLDT ≤_p eLNDT` (Theorem 6.1), and quasipolynomial
     simulation `eLDT ≤_p eLNDT ≤_{qp} LK`/`DAGFrege` (Theorem 6.2;
     `PNP.BDK20ExtendedBPFregeSimulationTheorem`).

2. **Segerlind (CCC 2008, `https://doi.org/10.1109/CCC.2008.34`) with Alon–Boppana
   (Combinatorica 1987, `https://doi.org/10.1007/BF02579196`):**
   - Substitution into bounded negative-width `Res(k)` without compound negations (Lemma 8,
     Corollary 9), prime-grid permutation blow-up (Lemma 12), and the Carter–Wegman Reordering
     Lemma 14 for both `OBDD(∧, ∃)` and `Tree-OBDD` (`PNP.Segerlind08ReorderingAndResKCore`,
     `PNP.Segerlind08TreeOBDDAndColGenCore`).
   - Opposite-direction separation `Tree-OBDD ≰_p DAGRes` over arbitrary variable orderings
     (Theorem 17) together with the generalized coloring `ColGen_d` tautologies (Lemma 18,
     Theorem 21, Corollary 23; `PNP.Segerlind08TreeOBDDAndColGenCore`).
   - Quasipolynomial `Res(O(log N))` refutations without compound negations for weak `WPHP`
     (Appendix C, Theorem 31) and `perm(WeakCliqCol)` combined with the Razborov–Alon–Boppana
     exponential monotone circuit lower bound and Krajíček monotone feasible interpolation to yield
     the opposite-direction separations `OBDD(∧, ∃) ≰_p Res(O(log N))` and
     `OBDD(∧, ∃) ≰_{qp} Res(O(log N))` over arbitrary variable orderings
     (`PNP.Segerlind08OBDDVsResLogNSeparationTheorem`).

3. **Live Proof-Complexity & Classical Barrier Bridge:**
   Pairs the new decision-tree, branching-program, and opposite-direction `OBDD` separation
   results with live `OBDD(∧, ∃)` vs. `DAGRes` and `OBDD(∧, ∃, reorder)` separations
   (`PNP.OBDDReorderingSeparations`), the `Res(k)` hierarchy (`PNP.ResKCoreAndHierarchy`),
   `TreeFrege ≡_p DAGFrege ≡_p NC¹-Frege` vs. `AC⁰`-Frege (`PNP.FregeTreeAndLogDepthEquiv`), and
   the Peano-free four-barrier fence (`PNP.UniformRefutersUnconditionalIS12Atlas`).
-/

namespace PNP.DecisionTreeAndBPProofComplexityAtlas

/-! ## Section 1: Buss–Das–Knop (CSL 2020) §§2–4 Decision-Tree Sequent Hierarchy -/

/-- **Buss–Das–Knop (CSL 2020) §§2–4 Decision-Tree & Nondeterministic Decision-Tree Atlas:**
unifies:
1. Soundness of `LDT`, `Tree-LDT`, `LNDT`, `Tree-LNDT`, and `LK`;
2. `LDT ≡_p 1-LK`, `Tree-1-LK ≤_p Tree-LDT`, and `Tree-LDT ≤_{qp} Tree-1-LK` (Theorems 3.9–3.10);
3. Normal-form reduction `LNDT ≤_p LNDT_NF` and `Tree-LNDT ≤_p Tree-LNDT_NF` (Theorem 4.6);
4. `Tree-LNDT ≡_p LDT` (Theorem 4.7);
5. `LNDT ≡_p 2-LK` and `Tree-LNDT ≡_p Tree-2-LK` (Theorem 4.9). -/
theorem bdk20_dt_sequent_hierarchy_atlas :
    (type_of% @PNP.BDK20DecisionTreeSequentCore.ldt_sound) ∧
    (type_of% @PNP.BDK20DecisionTreeSequentCore.TreeLDT.sound) ∧
    (type_of% @PNP.BDK20DecisionTreeSequentCore.bdkLK_sound) ∧
    (type_of% @PNP.BDK20Depth1LKSimTheorem.ldt_p_simulates_lk1) ∧
    (type_of% @PNP.BDK20Depth1LKSimTheorem.lk1_p_simulates_ldt) ∧
    (type_of% @PNP.BDK20Depth1LKSimTheorem.treeLDT_p_simulates_treeLK1) ∧
    (type_of% @PNP.BDK20Depth1LKSimTheorem.treeLK1_qp_simulates_treeLDT) ∧
    (type_of% @PNP.BDK20LNDTNormalFormTheorem.lndt_sound) ∧
    (type_of% @PNP.BDK20LNDTNormalFormTheorem.TreeLNDT.sound) ∧
    (type_of% @PNP.BDK20LNDTNormalFormTheorem.treeLNDT_to_NF) ∧
    (type_of% @PNP.BDK20LNDTNormalFormTheorem.dagLNDT_to_NF) ∧
    (type_of% @PNP.BDK20NondetDecisionTreeSimTheorem.treeLNDT_p_simulates_ldt) ∧
    (type_of% @PNP.BDK20NondetDecisionTreeSimTheorem.ldt_p_simulates_treeLNDT) ∧
    (type_of% @PNP.BDK20Depth2LKSimTheorem.lk2_p_simulates_lndt) ∧
    (type_of% @PNP.BDK20Depth2LKSimTheorem.treeLK2_p_simulates_treeLNDT) ∧
    (type_of% @PNP.BDK20Depth2LKSimTheorem.lndt_p_simulates_lk2) ∧
    (type_of% @PNP.BDK20Depth2LKSimTheorem.treeLNDT_p_simulates_treeLK2) :=
  ⟨@PNP.BDK20DecisionTreeSequentCore.ldt_sound,
   @PNP.BDK20DecisionTreeSequentCore.TreeLDT.sound,
   @PNP.BDK20DecisionTreeSequentCore.bdkLK_sound,
   PNP.BDK20Depth1LKSimTheorem.ldt_p_simulates_lk1,
   PNP.BDK20Depth1LKSimTheorem.lk1_p_simulates_ldt,
   PNP.BDK20Depth1LKSimTheorem.treeLDT_p_simulates_treeLK1,
   PNP.BDK20Depth1LKSimTheorem.treeLK1_qp_simulates_treeLDT,
   @PNP.BDK20LNDTNormalFormTheorem.lndt_sound,
   @PNP.BDK20LNDTNormalFormTheorem.TreeLNDT.sound,
   @PNP.BDK20LNDTNormalFormTheorem.treeLNDT_to_NF,
   @PNP.BDK20LNDTNormalFormTheorem.dagLNDT_to_NF,
   PNP.BDK20NondetDecisionTreeSimTheorem.treeLNDT_p_simulates_ldt,
   PNP.BDK20NondetDecisionTreeSimTheorem.ldt_p_simulates_treeLNDT,
   PNP.BDK20Depth2LKSimTheorem.lk2_p_simulates_lndt,
   PNP.BDK20Depth2LKSimTheorem.treeLK2_p_simulates_treeLNDT,
   PNP.BDK20Depth2LKSimTheorem.lndt_p_simulates_lk2,
   PNP.BDK20Depth2LKSimTheorem.treeLNDT_p_simulates_treeLK2⟩

/-! ## Section 2: Buss–Das–Knop (CSL 2020) §§5–6 Extended Branching-Program Calculi & Frege -/

/-- **Buss–Das–Knop (CSL 2020) §§5–6 Extended Branching-Program & Frege Atlas:**
unifies:
1. Soundness and hierarchy of `eLDT` and `eLNDT`, Example 5.5 (`atLeast2of4` OBDD/BP witness),
   and substitution/renaming Lemmas 5.10–5.11;
2. `LK ≡_p DAGFrege` polynomial simulation bridge;
3. Theorem 6.1 (`LK`/`DAGFrege ≤_p eLDT ≤_p eLNDT`) and Theorem 6.2
   (`eLDT ≤_p eLNDT ≤_{qp} LK`/`DAGFrege`) via `bdk20_extended_bp_frege_synthesis`. -/
theorem bdk20_extended_bp_frege_atlas :
    (type_of% @PNP.BDK20ExtendedBPCore.eldt_sound) ∧
    (type_of% @PNP.BDK20ExtendedBPCore.elndt_sound) ∧
    (type_of% @PNP.BDK20ExtendedBPCore.eLNDT_p_simulates_eLDT) ∧
    (type_of% @PNP.BDK20ExtendedBPCore.eLDT_p_simulates_ldt) ∧
    (type_of% @PNP.BDK20ExtendedBPCore.atLeast2of4_obdd_ordered) ∧
    (type_of% @PNP.BDK20ExtendedBPCore.atLeast2of4_edt_eval_eq) ∧
    (type_of% @PNP.BDK20ExtendedBPCore.atLeast2of4_bp_eval_eq) ∧
    (type_of% @PNP.BDK20ExtendedBPCore.lemma5_10_all) ∧
    (type_of% @PNP.BDK20ExtendedBPCore.lemma5_11_rename_equiv) ∧
    (type_of% @PNP.BDK20LKFregeEquiv.lk_p_simulates_dagFrege) ∧
    (type_of% @PNP.BDK20LKFregeEquiv.dagFrege_p_simulates_lk) ∧
    (type_of% @PNP.BDK20ExtendedBPFregeSimulation.bdk20_extended_bp_frege_synthesis) :=
  ⟨@PNP.BDK20ExtendedBPCore.eldt_sound,
   @PNP.BDK20ExtendedBPCore.elndt_sound,
   PNP.BDK20ExtendedBPCore.eLNDT_p_simulates_eLDT,
   PNP.BDK20ExtendedBPCore.eLDT_p_simulates_ldt,
   PNP.BDK20ExtendedBPCore.atLeast2of4_obdd_ordered,
   @PNP.BDK20ExtendedBPCore.atLeast2of4_edt_eval_eq,
   @PNP.BDK20ExtendedBPCore.atLeast2of4_bp_eval_eq,
   @PNP.BDK20ExtendedBPCore.lemma5_10_all,
   @PNP.BDK20ExtendedBPCore.lemma5_11_rename_equiv,
   PNP.BDK20LKFregeEquiv.lk_p_simulates_dagFrege,
   PNP.BDK20LKFregeEquiv.dagFrege_p_simulates_lk,
   PNP.BDK20ExtendedBPFregeSimulation.bdk20_extended_bp_frege_synthesis⟩

/-! ## Section 3: Segerlind (CCC 2008) Opposite-Direction OBDD Separations -/

/-- **Segerlind (CCC 2008) Opposite-Direction `Tree-OBDD` & `OBDD(∧, ∃)` Separation Atlas:**
unifies:
1. Bounded negative-width `Res(k)` substitution (Lemma 8), OR-ification (Corollary 9),
   prime-grid permutation blow-up (Lemma 12), and the Carter–Wegman Reordering Lemma 14
   for both `OBDD(∧, ∃)` and `Tree-OBDD`;
2. `Tree-OBDD ≰_p DAGRes` over arbitrary variable orderings (Theorem 17) and the `ColGen_d`
   generalized-coloring tautologies (Lemma 18, Theorem 21, Corollary 23);
3. Appendix C Theorem 31, the Razborov–Alon–Boppana exponential monotone circuit lower bound on
   weak `Clique–Coloring`, and the full opposite-direction separations
   `OBDD(∧, ∃) ≰_p Res(O(log N))` and `OBDD(∧, ∃) ≰_{qp} Res(O(log N))` over arbitrary variable
   orderings (`segerlind08_obdd_vs_resLogN_grand_synthesis`). -/
theorem segerlind08_obdd_separation_atlas :
    (type_of% @PNP.Segerlind08ReorderingAndResKCore.segerlind_lemma8_subst_resK) ∧
    (type_of% @PNP.Segerlind08ReorderingAndResKCore.segerlind_cor9_orify_resK) ∧
    (type_of% @PNP.Segerlind08ReorderingAndResKCore.segerlind_lemma12_permBlowup_resK) ∧
    (type_of% @PNP.Segerlind08ReorderingAndResKCore.segerlind_reordering_lemma14_obddProj) ∧
    (type_of% @PNP.Segerlind08TreeOBDDAndColGenCore.segerlind_reordering_lemma14_treeOBDD) ∧
    (type_of% @PNP.Segerlind08TreeOBDDAndColGenCore.treeOBDDAnyOrder_cannot_p_simulate_dagRes) ∧
    (type_of% @PNP.Segerlind08TreeOBDDAndColGenCore.segerlind_lemma18_colGen_satisfiability) ∧
    (type_of% @PNP.Segerlind08TreeOBDDAndColGenCore.segerlind_thm21_colGen_dagRes_negWidth4) ∧
    (type_of% @PNP.Segerlind08TreeOBDDAndColGenCore.segerlind_cor23_permColGen_dagRes_poly) ∧
    (type_of% @PNP.Segerlind08OBDDVsResLogNSeparationTheorem.segerlind08_obdd_vs_resLogN_grand_synthesis) :=
  ⟨@PNP.Segerlind08ReorderingAndResKCore.segerlind_lemma8_subst_resK,
   @PNP.Segerlind08ReorderingAndResKCore.segerlind_cor9_orify_resK,
   @PNP.Segerlind08ReorderingAndResKCore.segerlind_lemma12_permBlowup_resK,
   @PNP.Segerlind08ReorderingAndResKCore.segerlind_reordering_lemma14_obddProj,
   @PNP.Segerlind08TreeOBDDAndColGenCore.segerlind_reordering_lemma14_treeOBDD,
   PNP.Segerlind08TreeOBDDAndColGenCore.treeOBDDAnyOrder_cannot_p_simulate_dagRes,
   @PNP.Segerlind08TreeOBDDAndColGenCore.segerlind_lemma18_colGen_satisfiability,
   @PNP.Segerlind08TreeOBDDAndColGenCore.segerlind_thm21_colGen_dagRes_negWidth4,
   @PNP.Segerlind08TreeOBDDAndColGenCore.segerlind_cor23_permColGen_dagRes_poly,
   PNP.Segerlind08OBDDVsResLogNSeparationTheorem.segerlind08_obdd_vs_resLogN_grand_synthesis⟩

/-! ## Section 4: Live OBDD, `Res(k)`, Frege, and Classical Four-Barrier Bridge -/

/-- **Live `OBDD` / `Res(k)` / Frege Proof-Complexity & Peano-Free Four-Barrier Bridge:**
connects the new decision-tree, branching-program, and opposite-direction `OBDD` separation
results to:
1. Live `OBDD(∧, ∃)` vs. `DAGRes` and `OBDD(∧, ∃, reorder)` separations and feasible
   interpolation (`PNP.OBDDReorderingSeparations.obdd_proof_complexity_grand_synthesis`);
2. Live `Res(1) ≡_p DAGRes` and `Res(k) ≤_p Frege` hierarchy (`PNP.ResKCoreAndHierarchy`);
3. Live `TreeFrege ≡_p DAGFrege ≡_p NC¹-Frege` vs. `AC⁰`-Frege `PHP` lower bounds
   (`PNP.FregeTreeAndLogDepth.frege_tree_dag_logdepth_grand_synthesis`);
4. The Peano-free classical four-barrier fence
   (`PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`). -/
theorem live_obdd_resk_frege_and_barriers_bridge :
    (type_of% @PNP.OBDDReorderingSeparations.obdd_proof_complexity_grand_synthesis) ∧
    (type_of% @PNP.ResKCoreAndHierarchy.res1_p_equiv_dagRes) ∧
    (type_of% @PNP.ResKCoreAndHierarchy.resK_p_simulates_in_frege) ∧
    (type_of% @PNP.FregeTreeAndLogDepth.frege_tree_dag_logdepth_grand_synthesis) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨PNP.OBDDReorderingSeparations.obdd_proof_complexity_grand_synthesis,
   PNP.ResKCoreAndHierarchy.res1_p_equiv_dagRes,
   @PNP.ResKCoreAndHierarchy.resK_p_simulates_in_frege,
   PNP.FregeTreeAndLogDepth.frege_tree_dag_logdepth_grand_synthesis,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-! ## Section 5: Master Peano-Free Atlas & Isolated Peano-Conditional Grand Capstone -/

/-- **Unified Peano-Free Decision-Tree, Branching-Program, and OBDD Proof-Complexity Atlas:**
combines the complete Buss–Das–Knop (CSL 2020) `LDT`/`LNDT`/`eLDT`/`eLNDT` hierarchy, the
complete Segerlind (CCC 2008) opposite-direction `Tree-OBDD` and `OBDD(∧, ∃)` separation suite
against `DAGRes` and `Res(O(log N))`, and the live `OBDD`/`Res(k)`/Frege and four-barrier bridge
with zero Peano consistency assumptions. -/
theorem decision_tree_and_bp_proof_complexity_peano_free_atlas :
    (type_of% @bdk20_dt_sequent_hierarchy_atlas) ∧
    (type_of% @bdk20_extended_bp_frege_atlas) ∧
    (type_of% @segerlind08_obdd_separation_atlas) ∧
    (type_of% @live_obdd_resk_frege_and_barriers_bridge) :=
  ⟨bdk20_dt_sequent_hierarchy_atlas,
   bdk20_extended_bp_frege_atlas,
   segerlind08_obdd_separation_atlas,
   live_obdd_resk_frege_and_barriers_bridge⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all twelve modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`decision_tree_and_bp_proof_complexity_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and unrestricted Frege/Extended Frege superpolynomial lower bounds completely
neutral. -/
theorem decision_tree_and_bp_proof_complexity_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @decision_tree_and_bp_proof_complexity_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨decision_tree_and_bp_proof_complexity_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.DecisionTreeAndBPProofComplexityAtlas
