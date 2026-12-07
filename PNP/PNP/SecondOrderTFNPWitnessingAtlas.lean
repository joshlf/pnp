/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KNTConservationAndVTC0Search
import PNP.TFNPBoundedArithLattice
import PNP.CookNguyenSevenTierLatticeAtlas

/-!
# Atlas: First- and Second-Order `TFNP` Witnessing

This module gathers into one statement (`second_order_tfnp_witnessing_atlas`) the first-order `PV₁ + TFNP`
lattice of `PNP.TFNPBoundedArithLattice`, the second-order `AC⁰`-reducible `TFNP` and witnessing results of
`PNP.AC0ReducibleTFNPCore`, `PNP.V0AndV1LocalSearchWitnessing`, `PNP.V0V1SearchPrincipleExtensions`, and
`PNP.KNTConservationAndVTC0Search` (after Kołodziejczyk–Nguyen–Thapen, *Ann. Pure Appl. Logic*
162(6):419–445, 2011, `doi:10.1016/j.apal.2010.12.002`, and Cook–Morioka, *Arch. Math. Logic* 44(6):711–747,
2005, `doi:10.1007/s00153-005-0282-2`), and the seven-tier Cook–Nguyen lattice of
`PNP.CookNguyenSevenTierLatticeAtlas`.

Every conjunct is the exact statement of an already-proved theorem (or the inhabitedness of an already-built
reduction or derivation). The atlas adds no new mathematics beyond assembling them in one place.
-/

namespace PNP.KNTSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-- **First- and second-order `TFNP` witnessing atlas:**
1. first-order: `PV₁ + Ax ⊢ R` iff `R` lies in the `TFNP` subclass of `Ax`, and the `T¹₂`/`PLS` bridge;
2. second-order `AC⁰` reductions: `SoD ≤_{AC⁰} LOCAL-SEARCH`, `ITER ≤_{AC⁰} EoL`, and bounded `ITER` reduces
   to both `LOCAL-SEARCH` and `EoL`;
3. `V⁰` witnessing: closed `Σ^B_1` theorems of `V⁰` are `AC⁰`-witnessed and `AC⁰`-reducible to `ITER`;
4. `V⁰ ⊢ SoD`, `V¹ ⊢ LOCAL-SEARCH`, and the second-order search tower `V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ V¹`,
   `V⁰ + SoD ⊆ V⁰ + LOCAL-SEARCH ⊆ V¹` with `AC⁰`/`TC⁰`/`NC¹`/polynomial-time witnessing and the parity
   separation of `V⁰` from `V¹`;
5. the seven-tier Cook–Nguyen lattice atlas. -/
theorem second_order_tfnp_witnessing_atlas :
    (type_of% @PNP.TFNPBoundedArithLattice.pv1_plus_ax_iff_subclass) ∧
    (type_of% @PNP.TFNPBoundedArithLattice.t12_iff_pls_bridge) ∧
    Nonempty (AC0ManyOneReduces sodAC0Problem sodLocalSearch.toSearchProblem) ∧
    Nonempty (AC0ManyOneReduces iterAC0Problem iterToEoL.toSearchProblem) ∧
    (∀ I : BoundedIterInstance, Nonempty (type_of% (boundedIter_reduces_to_localSearch I))) ∧
    (∀ I : BoundedIterInstance, Nonempty (type_of% (boundedIter_reduces_to_eol I))) ∧
    (type_of% @v0Calc_witnessing_summary) ∧
    (∀ S : SoDAC0Instance, Nonempty (type_of% (v0Calc_proves_sod S))) ∧
    (∀ L : LocalSearchAC0Instance, Nonempty (V1Proof [] [] [.bExStr 1 L.stateLen L.exactLenVer])) ∧
    (type_of% knt_second_order_search_tower) ∧
    (type_of% PNP.VLVNLSecondOrder.cook_nguyen_seven_tier_lattice_atlas) :=
  ⟨@PNP.TFNPBoundedArithLattice.pv1_plus_ax_iff_subclass, @PNP.TFNPBoundedArithLattice.t12_iff_pls_bridge,
    ⟨sod_reduces_to_localSearch⟩, ⟨iter_reduces_to_eol⟩, fun I => ⟨boundedIter_reduces_to_localSearch I⟩,
    fun I => ⟨boundedIter_reduces_to_eol I⟩, @v0Calc_witnessing_summary, fun S => ⟨v0Calc_proves_sod S⟩,
    fun L => ⟨v1_proves_localSearch_exact L⟩, knt_second_order_search_tower,
    PNP.VLVNLSecondOrder.cook_nguyen_seven_tier_lattice_atlas⟩

end PNP.KNTSecondOrder
