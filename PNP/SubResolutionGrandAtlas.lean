/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SubResolutionHierarchyCore
import PNP.OrderedResVsTreeResIncomparability
import PNP.LinearAndInputResSeparations
import PNP.PoolResolutionCore
import PNP.PoolResBeatsRegularRes
import PNP.CDCLRestartsEquivDAGRes
import PNP.BSWWidthSizeAndExpanderRes
import PNP.FirstOrderTreeVsDAGResolutionAtlas
import PNP.ResolutionSpaceTimeGrandAtlas
import PNP.WidthAndDegreeOptimalityAtlas

/-!
# Grand Atlas of the Complete Sub-Resolution Proof-Complexity Hierarchy

This synthesis module assembles the complete sub-Resolution proof-complexity hierarchy in Lean 4,
connecting:

1. **Equivalence of Unit & Input Resolution and the Horn / 2-SAT Dichotomy (Chang, *J. ACM* 1970;
   Goerdt, *SIAM J. Comput.* 1993, `doi:10.1137/0222044`):**
   `UnitRes ≡_p InputRes`, polynomial completeness on unsatisfiable Horn CNFs, and strict
   incompleteness on the unsatisfiable 2-CNF `fourClause2CNF`, yielding strict dominance
   `UnitRes ≡_p InputRes ⊊_p {TreeRes, OrderedRes, LinearRes}`.
2. **Mutual Incomparability `TreeRes ⋈_p OrderedRes` & Strict Diamond Below `RegularRes`
   (Buresh-Oppenheim & Pitassi, *J. Symbolic Logic* 72(4):1336–1352, 2007,
   `doi:10.2178/jsl/1203350789`; Goerdt, *SIAM J. Comput.* 1993):**
   `OrderedRes` polynomially refutes `lnpCNF` where `TreeRes` requires `2 ^ (n - 1)`, while
   `TreeRes` polynomially refutes `orderedSepCNF` where every global variable ordering `π` in
   `OrderedRes` requires `2 ^ (m / 2)`. Both embed cleanly below `RegularRes` (`TreeRes ⊊_p
   RegularRes`, `OrderedRes ⊊_p RegularRes`).
3. **Linear Resolution Branch (`UnitRes ≡_p InputRes ⊊_p TreeRes ⊊_p LinearRes ≤_p DAGRes`,
   Buresh-Oppenheim–Pitassi 2007):**
   DFS linearization gives `TreeRes ≤_p LinearRes` (`≤ 2 * leaves`), while `linSepCNF h` gives an
   explicit `O(h ^ 2)` `LinearRes` refutation against a `2 ^ (h - 1)` `TreeRes` lower bound.
4. **Upper Resolution & Proof-System Lattice (`RegularRes ⊊_p PoolRes ≤_p DAGRes ≡_p CDCL+Restarts
   ≡_p Res(1) ⊊_p Res(k) ⊊_p AC⁰-Frege`, Kullmann *Discrete Appl. Math.* 1999):**
   Bridges all sub-Resolution calculi directly to Pool Resolution, `CDCL+Restarts`, bounded-DNF
   Resolution `Res(k)`, `AC⁰`-Frege, BSW width–size / expander lower bounds, Riis's first-order
   gap dichotomy, and the Resolution space–time–width atlas.
-/

namespace PNP.SubResolutionGrandAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize (DAGResProof cnfWidth)
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.RegularResAndROBP (regularResSystem RegularResProof)
open PNP.PoolResolution (PoolResProof poolResSystem dagRes_p_simulates_poolRes
  poolRes_p_simulates_regularRes poolRes_p_simulates_treeRes)
open PNP.PoolResBeatsRegularRes (regularRes_strictly_p_dominated_by_poolRes)
open PNP.CDCLAssertingLearningCore (cdclSystem)
open PNP.CDCLRestartsEquivDAGRes (cdcl_p_simulates_poolRes cdcl_equiv_dagRes
  sat_solver_resolution_lattice_synthesis)
open PNP.SubResolutionHierarchyCore
open PNP.OrderedResVsTreeResIncomparability
open PNP.LinearAndInputResSeparations
open PNP.BSWWidthSizeAndExpanderRes (minDAGResWidth bsw_general_width_size_tradeoff
  expanderKCNF_families_exp_dagRes_lb)
open PNP.FirstOrderTreeVsDAGResolutionAtlas (first_order_resolution_gap_and_delayer_atlas)
open PNP.ResolutionSpaceTimeGrandAtlas (resolution_space_time_width_grand_atlas)
open PNP.WidthAndDegreeOptimalityAtlas (width_and_degree_tradeoff_optimality_grand_atlas)
open PNP.LeastNumberPrincipleSeparations (lnpCNF lnpCNF_exp_treeRes_lower_bound)
open PNP.GraphOrderingPrincipleCore (mgtCNF explicitMGTGraph)
open PNP.ResolutionBlackboardSpaceCore (ResConfigProof)

/-! ## Section 1: Transitive Strict Dominances Across Sub-Resolution Systems -/

private theorem strict_dom_lift_right {A B C : CNFProofSystem}
    (hAB : PSimulates B A ∧ ¬ PSimulates A B) (hBC : PSimulates C B) :
    PSimulates C A ∧ ¬ PSimulates A C :=
  ⟨PSimulates.trans hBC hAB.1, fun hAC => hAB.2 (PSimulates.trans hAC hBC)⟩

private theorem strict_dom_lift_left {A B C : CNFProofSystem}
    (hAB : PSimulates B A) (hBC : PSimulates C B ∧ ¬ PSimulates B C) :
    PSimulates C A ∧ ¬ PSimulates A C :=
  ⟨PSimulates.trans hBC.1 hAB, fun hAC => hBC.2 (PSimulates.trans hAB hAC)⟩

/-- **`UnitRes ⊊_p TreeRes`:** Tree Resolution strictly `p`-dominates Unit Resolution. -/
theorem unitRes_strictly_p_dominated_by_treeRes :
    PSimulates treeResSystem unitResSystem ∧ ¬ PSimulates unitResSystem treeResSystem :=
  strict_dom_lift_left chang_unitRes_p_equiv_inputRes.2 inputRes_strictly_p_dominated_by_treeRes

/-- **`UnitRes ⊊_p OrderedRes`:** Ordered Resolution strictly `p`-dominates Unit Resolution. -/
theorem unitRes_strictly_p_dominated_by_orderedRes :
    PSimulates orderedResSystem unitResSystem ∧ ¬ PSimulates unitResSystem orderedResSystem :=
  strict_dom_lift_left chang_unitRes_p_equiv_inputRes.2 inputRes_strictly_p_dominated_by_orderedRes

/-- **`UnitRes ⊊_p LinearRes`:** Linear Resolution strictly `p`-dominates Unit Resolution. -/
theorem unitRes_strictly_p_dominated_by_linearRes :
    PSimulates linearResSystem unitResSystem ∧ ¬ PSimulates unitResSystem linearResSystem :=
  strict_dom_lift_left chang_unitRes_p_equiv_inputRes.2 inputRes_strictly_p_dominated_by_linearRes

/-- **`InputRes ⊊_p RegularRes`:** Regular Resolution strictly `p`-dominates Input Resolution. -/
theorem inputRes_strictly_p_dominated_by_regularRes :
    PSimulates regularResSystem inputResSystem ∧ ¬ PSimulates inputResSystem regularResSystem :=
  strict_dom_lift_right inputRes_strictly_p_dominated_by_treeRes regularRes_p_simulates_treeRes

/-- **`InputRes ⊊_p PoolRes`:** Pool Resolution strictly `p`-dominates Input Resolution. -/
theorem inputRes_strictly_p_dominated_by_poolRes :
    PSimulates poolResSystem inputResSystem ∧ ¬ PSimulates inputResSystem poolResSystem :=
  strict_dom_lift_right inputRes_strictly_p_dominated_by_regularRes poolRes_p_simulates_regularRes

/-- **`InputRes ⊊_p DAGRes`:** General DAG Resolution strictly `p`-dominates Input Resolution. -/
theorem inputRes_strictly_p_dominated_by_dagRes :
    PSimulates dagResSystem inputResSystem ∧ ¬ PSimulates inputResSystem dagResSystem :=
  strict_dom_lift_right inputRes_strictly_p_dominated_by_poolRes dagRes_p_simulates_poolRes

/-- **`TreeRes ⊊_p PoolRes`:** Pool Resolution strictly `p`-dominates Tree-Like Resolution. -/
theorem treeRes_strictly_p_dominated_by_poolRes :
    PSimulates poolResSystem treeResSystem ∧ ¬ PSimulates treeResSystem poolResSystem :=
  strict_dom_lift_right treeRes_strictly_p_dominated_by_regularRes poolRes_p_simulates_regularRes

/-- **`TreeRes ⊊_p DAGRes`:** General DAG Resolution strictly `p`-dominates Tree-Like Resolution. -/
theorem treeRes_strictly_p_dominated_by_dagRes :
    PSimulates dagResSystem treeResSystem ∧ ¬ PSimulates treeResSystem dagResSystem :=
  strict_dom_lift_right treeRes_strictly_p_dominated_by_poolRes dagRes_p_simulates_poolRes

/-- **`OrderedRes ⊊_p PoolRes`:** Pool Resolution strictly `p`-dominates Ordered Resolution. -/
theorem orderedRes_strictly_p_dominated_by_poolRes :
    PSimulates poolResSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem poolResSystem :=
  strict_dom_lift_right orderedRes_strictly_p_dominated_by_regularRes poolRes_p_simulates_regularRes

/-- **`RegularRes ⊊_p DAGRes`:** General DAG Resolution strictly `p`-dominates Regular Resolution. -/
theorem regularRes_strictly_p_dominated_by_dagRes :
    PSimulates dagResSystem regularResSystem ∧ ¬ PSimulates regularResSystem dagResSystem :=
  strict_dom_lift_right regularRes_strictly_p_dominated_by_poolRes dagRes_p_simulates_poolRes

/-- **`OrderedRes ⊊_p DAGRes`:** General DAG Resolution strictly `p`-dominates Ordered Resolution. -/
theorem orderedRes_strictly_p_dominated_by_dagRes :
    PSimulates dagResSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem dagResSystem :=
  strict_dom_lift_right orderedRes_strictly_p_dominated_by_regularRes
    regularRes_strictly_p_dominated_by_dagRes.1

/-! ## Section 2: Unified Sub-Resolution Proof-Complexity Hierarchy Grand Atlas -/

/-- **Complete Sub-Resolution Proof-Complexity Hierarchy Grand Atlas:**
Unifies all sub-Resolution simulation, incomparability, Horn/2-SAT dichotomy, exponential
separation, Pool/CDCL/`Res(k)` lattice, width–size, first-order gap, and space–time results
inside Lean 4:
`UnitRes ≡_p InputRes ⊊_p {TreeRes ⋈_p OrderedRes} ⊊_p RegularRes ⊊_p PoolRes ≤_p DAGRes`
`≡_p CDCL+Restarts ≡_p Res(1) ⊊_p Res(2) ⊊_p ...`, alongside `InputRes ⊊_p TreeRes ⊊_p
LinearRes ≤_p DAGRes`. -/
theorem sub_resolution_proof_complexity_hierarchy_atlas :
    -- Tier A: Chang (1970) equivalence UnitRes ≡_p InputRes, Horn completeness & 2-SAT failure
    ((PSimulates unitResSystem inputResSystem ∧ PSimulates inputResSystem unitResSystem) ∧
      (∀ {n : Nat} (cnf : CNF n),
        (∃ _ : UnitResProof cnf, True) ↔ (∃ _ : InputResProof cnf, True)) ∧
      (∀ {n : Nat} {cnf : CNF n}, IsHornCNF cnf = true →
        (cnf.Unsatisfiable ↔ Nonempty (UnitResProof cnf)) ∧
        (cnf.Unsatisfiable ↔ Nonempty (InputResProof cnf))) ∧
      (∃ (n : Nat) (cnf : CNF n),
        Is2CNF cnf = true ∧ cnf.Unsatisfiable ∧
        ¬ Nonempty (UnitResProof cnf) ∧ ¬ Nonempty (InputResProof cnf))) ∧
    -- Tier B: Strict dominance InputRes ⊊_p {TreeRes, OrderedRes, LinearRes}
    ((PSimulates treeResSystem inputResSystem ∧ ¬ PSimulates inputResSystem treeResSystem) ∧
      (PSimulates orderedResSystem inputResSystem ∧ ¬ PSimulates inputResSystem orderedResSystem) ∧
      (PSimulates linearResSystem inputResSystem ∧ ¬ PSimulates inputResSystem linearResSystem)) ∧
    -- Tier C: Buresh-Oppenheim–Pitassi (2007) / Goerdt (1993) diamond TreeRes ⋈_p OrderedRes ⊊_p RegularRes
    ((¬ PSimulates treeResSystem orderedResSystem ∧
        ¬ PSimulates orderedResSystem treeResSystem) ∧
      (PSimulates regularResSystem treeResSystem ∧ ¬ PSimulates treeResSystem regularResSystem) ∧
      (PSimulates regularResSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem regularResSystem) ∧
      (∀ {n : Nat} (π : VarOrder n) (cnf : CNF n),
        (∀ p : OrderedResProof π cnf, ∃ B : OrderedSearchROBP π.reverse cnf, B.size ≤ p.size) ∧
        (∀ B : OrderedSearchROBP π.reverse cnf, ∃ p : OrderedResProof π cnf, p.size = B.size))) ∧
    -- Tier D: Linear Resolution branch InputRes ⊊_p TreeRes ⊊_p LinearRes ≤_p DAGRes
    ((PSimulates linearResSystem treeResSystem ∧ ¬ PSimulates treeResSystem linearResSystem) ∧
      PSimulates dagResSystem linearResSystem ∧
      (∀ (h : Nat) (hh : 1 ≤ h),
        ∃ (π : LinearResProof (linSepCNF h hh)), π.size ≤ 10 * (h + 1) ^ 2) ∧
      (∀ (h : Nat) (hh : 1 ≤ h) (t : TreeResProof (linSepCNF h hh)),
        2 ^ (h - 1) ≤ t.tree.leaves ∧ 2 ^ (h - 1) ≤ t.tree.size)) ∧
    -- Tier E: Kullmann / AJPU / CDCL upper lattice RegularRes ⊊_p PoolRes ≤_p DAGRes ≡_p CDCL ≡_p Res(1)
    ((PSimulates poolResSystem regularResSystem ∧
        ¬ PSimulates regularResSystem poolResSystem) ∧
      PSimulates dagResSystem poolResSystem ∧
      (PSimulates regularResSystem regularResSystem ∧
        PSimulates dagResSystem regularResSystem ∧
        ¬ PSimulates regularResSystem dagResSystem) ∧
      PSimulates cdclSystem poolResSystem ∧
      (PSimulates cdclSystem dagResSystem ∧ PSimulates dagResSystem cdclSystem) ∧
      (∀ k : Nat, 1 ≤ k →
        PSimulates (PNP.ResKCoreAndHierarchy.resKSystem (k + 1))
          (PNP.ResKCoreAndHierarchy.resKSystem k) ∧
        ¬ PSimulates (PNP.ResKCoreAndHierarchy.resKSystem k)
          (PNP.ResKCoreAndHierarchy.resKSystem (k + 1)))) ∧
    -- Tier F: Width-size tradeoff & expander LB
    ((∀ {n : Nat} (cnf : CNF n) (π : DAGResProof cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
        ∀ π : DAGResProof (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n),
          n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size)) := by
  refine ⟨⟨chang_unitRes_p_equiv_inputRes, chang_unitRes_iff_inputRes,
      fun hh => ⟨horn_unsat_iff_unitRes hh, horn_unsat_iff_inputRes hh⟩,
      ⟨2, fourClause2CNF, fourClause2CNF_is2CNF, fourClause2CNF_unsat,
        fourClause2CNF_no_unitRes, fourClause2CNF_no_inputRes⟩⟩,
    ⟨inputRes_strictly_p_dominated_by_treeRes,
      inputRes_strictly_p_dominated_by_orderedRes,
      inputRes_strictly_p_dominated_by_linearRes⟩,
    ⟨treeRes_orderedRes_incomparable,
      treeRes_strictly_p_dominated_by_regularRes,
      orderedRes_strictly_p_dominated_by_regularRes,
      fun π cnf => orderedRes_searchROBP_equiv π cnf⟩,
    ⟨treeRes_strictly_p_dominated_by_linearRes,
      dagRes_p_simulates_linearRes,
      fun h hh => linSepCNF_poly_linearRes_refutation h hh,
      fun h hh t => linSepCNF_exp_treeRes_lower_bound h hh t⟩,
    ⟨regularRes_strictly_p_dominated_by_poolRes,
      dagRes_p_simulates_poolRes,
      ⟨PSimulates.refl regularResSystem, regularRes_strictly_p_dominated_by_dagRes⟩,
      cdcl_p_simulates_poolRes,
      cdcl_equiv_dagRes,
      sat_solver_resolution_lattice_synthesis.2.2.2.2.2.1.2⟩,
    ⟨fun cnf π => (bsw_general_width_size_tradeoff cnf).2.1 π, ?_⟩⟩
  obtain ⟨C, hC, hExp⟩ := expanderKCNF_families_exp_dagRes_lb
  exact ⟨C, hC, fun n hn => (hExp n hn).2.2⟩

/-- **Cross-Atlas Bridge:** Connects `sub_resolution_proof_complexity_hierarchy_atlas` with
`orderedSepCNF` / `lnpCNF` concrete separations, `ajpuGtCNF` Pool-vs-Regular separation,
and `resolution_space_time_width_grand_atlas` / `width_and_degree_tradeoff_optimality_grand_atlas`. -/
theorem sub_resolution_to_full_resolution_atlases_bridge :
    (∀ (n : Nat) (t : TreeResProof (lnpCNF n)),
      2 ^ (n - 1) ≤ t.tree.leaves ∧ 2 ^ (n - 1) ≤ t.tree.size) ∧
    (∀ (D : Nat), 4 ≤ D → ∀ (π : VarOrder (sepTotal D))
        (p : OrderedResProof π (orderedSepCNF D)),
      2 ^ (sepM D / 2) ≤ p.size) ∧
    (∀ (k : Nat), 1 ≤ k →
      (∃ π : PoolResProof (PNP.RegularVsDAGResolution.ajpuGtCNF k),
        π.size ≤ 7000000000 * k ^ 6) ∧
      (∀ πr : RegularResProof (PNP.RegularVsDAGResolution.ajpuGtCNF k),
        2 ^ ((k - 4) / 6) ≤ πr.size)) ∧
    (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      ∃ π : ResConfigProof cnf,
        π.clauseSpace ≤ Nat.clog 2 (t.tree.size + 1) + 2 ∧ π.length ≤ 2 * t.tree.size) ∧
    (∀ (F : Type) [Field F] {n : Nat}, 12288 ≤ n →
      (mgtCNF (explicitMGTGraph n)).Unsatisfiable ∧
      (∃ π : RegularResProof (mgtCNF (explicitMGTGraph n)),
        π.size ≤ 3 * n ^ 3 + 3 * n)) ∧
    (∃ C : Nat, ∀ (n : Nat) (hn : 1 ≤ n),
      ∃ p : TreeResProof (PNP.RiisCombinatorialGapTheorem.relAECNF
        PNP.FirstOrderTreeVsDAGResolutionAtlas.constContradictionRelPrinciple n hn),
        p.tree.size ≤ C) := by
  refine ⟨fun n t => lnpCNF_exp_treeRes_lower_bound n t,
    fun D hD π p => orderedSepCNF_all_order_orderedRes_lb hD π p,
    fun k hk => ⟨PNP.PoolResBeatsRegularRes.ajpuGtCNF_poolRes_poly_refutation k hk,
      fun πr => PNP.RegularVsDAGResolution.ajpuGtCNF_regularRes_exp_lower_bound k πr⟩,
    fun t => resolution_space_time_width_grand_atlas.2.1 t,
    fun F _ n hn => ?_,
    first_order_resolution_gap_and_delayer_atlas.2.2.2.2.2⟩
  have hmgt := (width_and_degree_tradeoff_optimality_grand_atlas F hn).2.2.1
  exact ⟨hmgt.1, hmgt.2.2.2.1⟩

end PNP.SubResolutionGrandAtlas
