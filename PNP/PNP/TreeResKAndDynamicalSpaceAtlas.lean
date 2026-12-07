/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreeResKStrictSizeHierarchy

/-!
# `Tree-Res(k)` / `Res(k)` Size–Space Atlas

This module collects, in one statement, the tree-like `k`-DNF Resolution results formalized in
`TreeResKAndSpaceCore`, `DynamicalSatisfiabilityResKSpace`, and `TreeResKStrictSizeHierarchy`,
together with the existing `Res(k)` hierarchy of `ResKSwitchingAndSeparations`. The tree-like and
space results follow Juan Luis Esteban, Nicola Galesi, and Jochen Messner, *On the complexity of
resolution with bounded conjunctions*, *Theoretical Computer Science* 321(2–3):347–370 (2004),
`doi:10.1016/j.tcs.2004.04.004`.

## Lattice Summary

- `TreeRes ≡_p Tree-Res(1) ≤_p Tree-Res(2) ≤_p ⋯` (simulations only; the strictness of the
  tree-like hierarchy is **not** formalized here).
- `Tree-Res(k) ⊊_p Res(k)` for `k ≥ 1`; `DAGRes ⋠_p Tree-Res(k)` for every `k`;
  `Tree-Res(k) ⋡_p Res(k + 1)`; `Res(k) ⊊_p Res(k + 1)` (existing); `Tree-Res(k) ⊊_p AC⁰`-Frege.
- Space: Strahler scheduling (`clauseSpace ≤ Nat.log2 leaves + 2`), the generic dynamical
  satisfiability lower bound, and the `GT_n` instance (`clauseSpace > s` when
  `2 k (s - 1) + 2 ≤ n`), which yields `2 ^ m` leaves for `Tree-Res(k)` on `gtCNF (2 k m + 2)`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TreeResKAndDynamicalSpaceAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.TC0Frege
open PNP.OrderingPrincipleSeparation
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations
open PNP.EstebanToranStrahlerTreeSpace
open PNP.TreeResKAndSpaceCore
open PNP.DynamicalSatisfiabilityResKSpace
open PNP.TreeResKStrictSizeHierarchy

/-- **Size lattice for `Tree-Res(k)`.** Simulations `TreeRes ≡_p Tree-Res(1)` (both directions),
`Tree-Res(k) ≤_p Tree-Res(k + 1)`, `Tree-Res(k) ≤_p Res(k)`; separations `Tree-Res(k) ⊊_p Res(k)`
(`k ≥ 1`), `DAGRes ⋠_p Tree-Res(k)`, `Tree-Res(k) ⋡_p Res(k + 1)`, the existing strict
`Res(k) ⊊_p Res(k + 1)`, and `Tree-Res(k) ⊊_p AC⁰`-Frege (`k, d ≥ 1`). -/
theorem treeResK_size_lattice :
    PSimulates (treeResKSystem 1) BussFregePHP.treeResSystem ∧
    PSimulates BussFregePHP.treeResSystem (treeResKSystem 1) ∧
    (∀ k, PSimulates (treeResKSystem (k + 1)) (treeResKSystem k)) ∧
    (∀ k, PSimulates (resKSystem k) (treeResKSystem k)) ∧
    (∀ k, 1 ≤ k → ¬ PSimulates (treeResKSystem k) (resKSystem k)) ∧
    (∀ k, ¬ PSimulates (treeResKSystem k) dagResSystem) ∧
    (∀ k, ¬ PSimulates (treeResKSystem k) (resKSystem (k + 1))) ∧
    (∀ k, 1 ≤ k → PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
      ¬ PSimulates (resKSystem k) (resKSystem (k + 1))) ∧
    (∀ k d, 1 ≤ k → 1 ≤ d → PSimulates (ac0PKFregeSystem d) (treeResKSystem k) ∧
      ¬ PSimulates (treeResKSystem k) (ac0PKFregeSystem d)) :=
  ⟨treeResK1_p_simulates_treeRes, treeRes_p_simulates_treeResK1, treeResK_p_simulates_in_succ,
    resK_p_simulates_treeResK,
    fun k hk => (treeResK_strictly_p_dominated_by_dagResK k hk).2,
    dagRes_not_p_simulated_by_treeResK, treeResK_not_p_simulates_resK_succ,
    fun k hk => resK_strictly_p_dominated_by_succ k hk,
    fun k d hk hd => treeResK_strictly_p_dominated_by_ac0Frege k d hk hd⟩

/-- **Space facts for `Tree-Res(k)` and blackboard `Res(k)`.** Strahler scheduling, the
space-to-size transfer, the dynamical satisfiability lower bound, and its `GT_n` instance. -/
theorem treeResK_space_facts :
    (∀ (k n : Nat) (cnf : CNF n) (π : TreeResKProof k cnf),
      π.toSpace.clauseSpace ≤ strahlerRank π.tree + 1 ∧
      π.toSpace.clauseSpace ≤ Nat.log2 π.leaves + 2) ∧
    (∀ (k n s : Nat) (cnf : CNF n), (∀ σ : DAGResKSpaceProof k cnf, s < σ.clauseSpace) →
      ∀ π : TreeResKProof k cnf, 2 ^ (s - 1) ≤ π.leaves) ∧
    (∀ (k n s : Nat) (cnf : CNF n), DynSatFamily cnf k s →
      ∀ σ : DAGResKSpaceProof k cnf, s < σ.clauseSpace) ∧
    (∀ k s n, 2 * k * (s - 1) + 2 ≤ n →
      ∀ σ : DAGResKSpaceProof k (gtCNF n), s < σ.clauseSpace) ∧
    (∀ k m (π : TreeResKProof k (gtCNF (2 * k * m + 2))), 2 ^ m ≤ π.leaves) :=
  ⟨fun _ _ _ π => ⟨treeResK_space_le_strahler π, treeResK_space_le_log_leaves π⟩,
    fun _ _ _ _ hlb π => two_pow_le_leaves_of_space_lb hlb π,
    fun _ _ _ _ D σ => dynSat_implies_dagResK_space_lb D σ,
    fun k s n hn σ => gtCNF_resK_space_lb n k s hn σ,
    gtCNF_treeResK_leaves_lb⟩

/-- **Master synthesis** of the formalized `Tree-Res(k)` / `Res(k)` size and space results (the
conjunction of `treeResK_size_lattice` and `treeResK_space_facts`). -/
theorem esteban_galesi_messner_treeresk_space_grand_atlas :
    (PSimulates (treeResKSystem 1) BussFregePHP.treeResSystem ∧
      PSimulates BussFregePHP.treeResSystem (treeResKSystem 1) ∧
      (∀ k, PSimulates (treeResKSystem (k + 1)) (treeResKSystem k)) ∧
      (∀ k, PSimulates (resKSystem k) (treeResKSystem k)) ∧
      (∀ k, 1 ≤ k → ¬ PSimulates (treeResKSystem k) (resKSystem k)) ∧
      (∀ k, ¬ PSimulates (treeResKSystem k) dagResSystem) ∧
      (∀ k, ¬ PSimulates (treeResKSystem k) (resKSystem (k + 1))) ∧
      (∀ k, 1 ≤ k → PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
        ¬ PSimulates (resKSystem k) (resKSystem (k + 1))) ∧
      (∀ k d, 1 ≤ k → 1 ≤ d → PSimulates (ac0PKFregeSystem d) (treeResKSystem k) ∧
        ¬ PSimulates (treeResKSystem k) (ac0PKFregeSystem d))) ∧
    ((∀ (k n : Nat) (cnf : CNF n) (π : TreeResKProof k cnf),
        π.toSpace.clauseSpace ≤ strahlerRank π.tree + 1 ∧
        π.toSpace.clauseSpace ≤ Nat.log2 π.leaves + 2) ∧
      (∀ (k n s : Nat) (cnf : CNF n), (∀ σ : DAGResKSpaceProof k cnf, s < σ.clauseSpace) →
        ∀ π : TreeResKProof k cnf, 2 ^ (s - 1) ≤ π.leaves) ∧
      (∀ (k n s : Nat) (cnf : CNF n), DynSatFamily cnf k s →
        ∀ σ : DAGResKSpaceProof k cnf, s < σ.clauseSpace) ∧
      (∀ k s n, 2 * k * (s - 1) + 2 ≤ n →
        ∀ σ : DAGResKSpaceProof k (gtCNF n), s < σ.clauseSpace) ∧
      (∀ k m (π : TreeResKProof k (gtCNF (2 * k * m + 2))), 2 ^ m ≤ π.leaves)) :=
  ⟨treeResK_size_lattice, treeResK_space_facts⟩

end PNP.TreeResKAndDynamicalSpaceAtlas
