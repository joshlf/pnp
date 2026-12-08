/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SupercriticalResSpaceWidthCore
import PNP.SupercriticalTradeoffsAtlas
import PNP.NarrowVsSpaciousResolutionAtlas
import PNP.ResolutionTimeSpaceTradeoffAtlas
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Supercritical Space-Width Trade-offs for Resolution

Packages the formalization of Berkholz & Nordström, *Supercritical Space-Width Trade-offs for
Resolution* (*ICALP '16*, `doi:10.4230/LIPIcs.ICALP.2016.57`; *SIAM J. Comput. '20*,
`doi:10.1137/16M1109072`, `arXiv:1612.07162`) and bridges it to the existing proof-complexity
atlases of this library.

1. **Boundary Expanders (`Definition 4.2`, `Lemmas 4.3–4.5`):** peeling, closure, and existence
   of `(r, d, 2)`-boundary expanders (`PNP.BoundaryExpanderPeelingAndClosureCore`).
2. **Recycled XORification & Condensation (`Definition 2.2`, `Observation 2.2`, `Lemma 4.6`,
   `Lemma 4.1`):** width transfer, homogeneous normalization, space-preserving reconstruction, and
   the hardness condensation lemma (`PNP.RecycledXORCondensationCore`).
3. **`Theorem 1.1`:** supercritical clause space for width-`ℓ`-refutable formulas once width is
   restricted to `ℓ log₂ n`, contrasted with the universal `n + 2` clause-space upper bound
   (`PNP.SupercriticalResSpaceWidthCore`).
4. **Bridges:** Razborov's supercritical width–depth trade-offs (`SupercriticalTradeoffsAtlas`),
   narrow-versus-spacious pebbling separations (`NarrowVsSpaciousResolutionAtlas`), and the
   Resolution time–space trade-off atlas (`ResolutionTimeSpaceTradeoffAtlas`).
5. **Barrier Fence:** all statements above are Peano-free; the four classical complexity
   barriers are attached via `four_barriers_peano_free_fence`, and a single capstone theorem is
   the only declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Relation to Other Formalizations
Pebbling-space and labelled-pebbling developments elsewhere (for example the `PebblingSpace`
module of `cslib-frontier`, the `TseitinPCRSpace` modules of `LeanPool`, and Nordström's
bounded labelled pebbling in `lluiseriksson`'s repository) treat pebble games and space for fixed
formula families; none of them formalizes hardness condensation, recycled XORification, or the
supercritical space–width trade-off packaged here.

## References
- C. Berkholz & J. Nordström (2016/2020), *Supercritical Space-Width Trade-offs for Resolution*,
  *ICALP '16* (`doi:10.4230/LIPIcs.ICALP.2016.57`), *SIAM J. Comput.* 49(1)
  (`doi:10.1137/16M1109072`).
-/

set_option autoImplicit false

namespace PNP.SupercriticalResSpaceWidthAtlas

open PNP.BoundaryExpanderPeelingAndClosureCore
open PNP.RecycledXORCondensationCore
open PNP.SupercriticalResSpaceWidthCore

/-! ## Section 1: Berkholz–Nordström Pillars -/

/-- **Boundary-Expander Pillar (`Lemmas 4.3–4.5`):** constructive peeling, closure, and existence
of boundary expanders with bounded left degree. -/
theorem boundary_expander_pillar :
    (type_of% @peeling_lemma) ∧ (type_of% @lemma_4_4_closure) ∧
    (type_of% @lemma_4_5_exists_boundary_expander) :=
  ⟨@peeling_lemma, @lemma_4_4_closure, @lemma_4_5_exists_boundary_expander⟩

/-- **Recycled XORification Pillar (`Definition 2.2`, `Observation 2.3`):** semantic equivalence,
unsatisfiability transfer, and the width transfer `w ↦ 2 d w` for degree-`d` graphs, together with
the singleton-matching embedding preserving width and clause space. -/
theorem recycled_xorification_pillar :
    (type_of% @xorifyCNF_eval) ∧ (type_of% @xorifyCNF_unsat) ∧ (type_of% @xorifyCNF_width_le) ∧
    (type_of% @obs_width_xorified) ∧ (type_of% @matching_width_lift) ∧
    (type_of% @xorifyCNF_of_matching_space) :=
  ⟨@xorifyCNF_eval, @xorifyCNF_unsat, @xorifyCNF_width_le, @obs_width_xorified,
    @matching_width_lift, @xorifyCNF_of_matching_space⟩

/-- **Condensation Pillar (`Observation 2.2`, `Lemma 4.6`, `Lemma 4.1`):** homogeneous
normalization in both directions, the space-preserving reconstruction lemma, and the hardness
condensation lemma. -/
theorem condensation_pillar :
    (type_of% @resConfig_to_homRes) ∧ (type_of% @homRes_to_resConfig) ∧
    (type_of% @lemma_4_6_reconstruction) ∧ (type_of% @lemma_4_1_hardness_condensation) :=
  ⟨@resConfig_to_homRes, @homRes_to_resConfig, @lemma_4_6_reconstruction,
    @lemma_4_1_hardness_condensation⟩

/-- **Supercritical Trade-off Pillar (`Theorem 1.1`):** padded pebbling base formulas, the
`Ω(N / log N)` space bound, the exact and explicit `n^{Ω(ℓ)}` / `o(ℓ log n)` supercritical
space–width trade-offs, and their contrast with the universal linear clause-space upper bound. -/
theorem supercritical_space_width_pillar :
    (type_of% @paddedPeb_spec) ∧ (type_of% @pebSpaceBound_ge) ∧ (type_of% @bn16_theorem_1_1) ∧
    (type_of% @bn16_theorem_1_1_supercritical) ∧ (type_of% @bn16_theorem_1_1_little_o) ∧
    (type_of% @bn16_supercritical_vs_linear_separation) :=
  ⟨@paddedPeb_spec, @pebSpaceBound_ge, @bn16_theorem_1_1,
    @bn16_theorem_1_1_supercritical, @bn16_theorem_1_1_little_o,
    @bn16_supercritical_vs_linear_separation⟩

/-! ## Section 2: Bridges to Existing Proof-Complexity Atlases -/

/-- **Supercritical Bridge:** places the Berkholz–Nordström space–width trade-off next to
Razborov's supercritical width–depth trade-off and the classical sub-critical trade-offs. -/
theorem supercritical_tradeoffs_bridge :
    (type_of% @bn16_theorem_1_1) ∧
    (type_of% @PNP.SupercriticalTradeoffsAtlas.supercritical_width_depth_atlas) ∧
    (type_of% @PNP.SupercriticalTradeoffsAtlas.classical_subcritical_atlas) ∧
    (type_of% @PNP.SupercriticalTradeoffsAtlas.supercritical_tradeoffs_grand_atlas) :=
  ⟨@bn16_theorem_1_1, @PNP.SupercriticalTradeoffsAtlas.supercritical_width_depth_atlas,
    @PNP.SupercriticalTradeoffsAtlas.classical_subcritical_atlas,
    @PNP.SupercriticalTradeoffsAtlas.supercritical_tradeoffs_grand_atlas⟩

/-- **Narrow-vs-Spacious Bridge:** the pebbling-based space–width separations (narrow proofs may
need large space) are the sub-critical counterpart of the supercritical trade-off. -/
theorem narrow_vs_spacious_bridge :
    (type_of% @bn16_supercritical_vs_linear_separation) ∧
    (type_of% @PNP.NarrowVsSpaciousResolutionAtlas.narrow_vs_spacious_resolution_grand_atlas) :=
  ⟨@bn16_supercritical_vs_linear_separation,
    @PNP.NarrowVsSpaciousResolutionAtlas.narrow_vs_spacious_resolution_grand_atlas⟩

/-- **Time–Space Bridge:** connects the space–width trade-off with the Resolution time–space
trade-off atlas. -/
theorem time_space_bridge :
    (type_of% @paddedPeb_spec) ∧
    (type_of% @PNP.ResolutionTimeSpaceTradeoffAtlas.resolution_time_space_tradeoff_grand_atlas) :=
  ⟨@paddedPeb_spec, @PNP.ResolutionTimeSpaceTradeoffAtlas.resolution_time_space_tradeoff_grand_atlas⟩

/-! ## Section 3: Peano-Free Master Atlas & Isolated Peano-Conditional Capstone -/

/-- **Peano-Free Four-Barrier Fence:** attaches the four classical complexity barriers recorded by
`four_barriers_peano_free_fence` (the relativization/natural-proofs/algebrization synthesis, the
Razborov–Rudich natural-proofs barrier, and the `VTC⁰` and `VNC¹` unprovability results) without
assuming consistency of Peano Arithmetic. -/
theorem four_barriers_peano_free_bridge :
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence

/-- **Peano-Free Master Atlas:** all Berkholz–Nordström pillars, the three atlas bridges, and the
four-barrier fence hold simultaneously, with no consistency assumption. -/
theorem supercritical_res_space_width_atlas :
    (type_of% @boundary_expander_pillar) ∧ (type_of% @recycled_xorification_pillar) ∧
    (type_of% @condensation_pillar) ∧ (type_of% @supercritical_space_width_pillar) ∧
    (type_of% @supercritical_tradeoffs_bridge) ∧ (type_of% @narrow_vs_spacious_bridge) ∧
    (type_of% @time_space_bridge) ∧ (type_of% @four_barriers_peano_free_bridge) :=
  ⟨boundary_expander_pillar, recycled_xorification_pillar, condensation_pillar,
    supercritical_space_width_pillar, supercritical_tradeoffs_bridge, narrow_vs_spacious_bridge,
    time_space_bridge, four_barriers_peano_free_bridge⟩

/-- **Isolated Peano-Conditional Capstone:** the only declaration in this development assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`; it pairs the master atlas with the
library's constructive-separation and barrier/escape-route syntheses, leaving `P` versus `NP`
itself open. -/
theorem supercritical_res_space_width_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @supercritical_res_space_width_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨supercritical_res_space_width_atlas,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SupercriticalResSpaceWidthAtlas
