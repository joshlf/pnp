/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.AlgebrizationBarrier
import PNP.ElusiveFunctionsArithmeticAtlas
import PNP.GrandBarrierSynthesis
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.Raz10BaurStrassenUArith
import PNP.Raz10CutObstructionAndNormalForms
import PNP.Raz10ElusiveCoeffLiftAndDepthLB
import PNP.Raz10UniversalCircuitParametrization
import PNP.Raz10UniversalDepth4Parametrization
import PNP.RazElusiveToCircuitLowerBounds

/-!
# Raz (2010) `CutHypothesis` Discharge, Universal Arithmetic Parametrization, & Depth-`⌊d/3⌋` Atlas

This zero-direct-Mathlib synthesis atlas integrates the formal refutation of the wire-cut
hypothesis `CutHypothesis` (for `L ≥ s + 1`, `r ≥ 1`) together with a complete formalization of
**Ran Raz's (2010)** universal-graph and monomial-coefficient-lifting program from
*"Elusive Functions and Lower Bounds for Arithmetic Circuits"*, *Theory of Computing*
6(7):135–177 (2010), `doi:10.4086/toc.2010.v006a007`:

1. **`PNP.Raz10CutObstructionAndNormalForms`**:
   - Formal disproof of `PNP.RazElusiveToCircuitLowerBounds.CutHypothesis f L s r` whenever an
     `(s, r)`-elusive map `f` is computed by a multi-output circuit of size `≤ L`
     (`not_cutHypothesis_of_elusive_circuit`), with explicit counterexample families over arbitrary
     and infinite fields (`coordEmbed_refutes_cutHypothesis`, `momentCurve_refutes_cutHypothesis`,
     `powerPair_refutes_cutHypothesis`), while proving that the complementary `L ≤ s` regime is
     already covered unconditionally by `elusive_map_to_single_poly`
     (`cutHypothesis_of_le`, `cutHypothesis_le_subsumed_by_elusive_map_to_single_poly`);
   - Unbounded-fanin edge-weighted arithmetic circuits `UArithCircuit` and circuit-graphs
     `UArithGraph`, together with Raz (2010) Section 2 normal forms: homogeneous normal form
     (`raz_prop_2_3_normalHomogForm`, `raz_prop_2_3_normalHomogForm_nonvar`, Proposition 2.3) and
     `[r/3, 2r/3]`-balanced depth-4 normal form (`raz_prop_2_7_pair_decomp`,
     `raz_prop_2_7_normalDepth4`, Proposition 2.7).
2. **`PNP.Raz10UniversalCircuitParametrization`**:
   - Division-free circuit linearization (`linearizeCircuit_spec`) over arbitrary commutative rings,
     canonical degree-`r` monomial coefficient isomorphisms (`coeffIsoSingle`, `coeffIsoVec`,
     `coeffIsoTuple`), the universal edge-label polynomial map `Γ_G` (`gammaGraph`, Propositions
     3.1, 3.2, 3.4), and the universal homogeneous circuit-graph `univHomogGraph` (Propositions 2.8
     and 3.3, `univHomogGraph_spec`, with `G.sumEdges ≤ 192 * (s₀ + n + 1)² * r⁷` and
     `Γ_G` homogeneous of degree `2r - 1`).
3. **`PNP.Raz10UniversalDepth4Parametrization`**:
   - Depth-2-weighted edge-label polynomial map `Γ_D` (`gammaDepth4`, Propositions 5.1 and 5.2),
     the universal depth-4 circuit-graph `univDepth4Graph` (Propositions 2.9 and 5.3,
     `univDepth4Graph_spec`, with `depth2SumEdges ≤ 6 * (s₀ + 1) * r³ * C(n + ⌊2r/3⌋ - 1, ⌊2r/3⌋)`
     and `Γ_D` homogeneous of degree `2` with `{0, 1}` integer coefficients), and an explicit
     formal contrast against Valiant's (1976) Boolean universal circuits
     (`valiant76_contrasted_with_raz10`).
4. **`PNP.Raz10BaurStrassenUArith`**:
   - Depth-preserving Baur–Strassen reverse-mode gradient on `UArithCircuit` for binary products
     (`uCircGradBinary_spec`: `size ≤ 5 * E`, `depth ≤ 3 * D`) and arbitrary product fanin
     (`uCircBinarizeProd_spec`, `uCircGradGeneral_spec`: `size ≤ 10 * E`,
     `depth ≤ 3 * ceilLog2(max 2 B) * D`), plus `uCircOfAlgCircuit_spec` bridging `AlgCircuit`
     (`InVP` / `InAlgPolySize`) to `UArithCircuit`.
5. **`PNP.Raz10ElusiveCoeffLiftAndDepthLB`**:
   - Raz (2010) Lemma 4.1 explicit degree-`5d` elusive map `razModMap n d` (`raz_claim_4_3`,
     `razModMap_elusive_of_params`, `raz_lemma_4_1`, `razModMap_refutes_cutHypothesis`);
   - Monomial-coefficient liftings `coeffLiftTuple`, `coeffLiftSelector` (`3n` variables), and
     `coeffLiftSingle` (`2n` variables), Propositions 3.5, 3.7, 5.4, and 5.6, Corollaries 3.8, 3.9,
     5.7, and 5.8 (`raz_cor_3_9_vpNeVNP_bridge`, `raz_cor_5_8_vpNeVNP_bridge`), formal compression
     contrast against linear `selectorPoly` (`coeffLift_contrasted_with_selectorPoly`);
   - Division-free Proposition 3.11 (`raz_prop_3_11`, `raz_prop_3_11_2n`) and **unconditional
     explicit superlinear bounded-depth arithmetic circuit lower bounds** over **arbitrary** fields
     (finite or infinite, via `infinite_algebraicClosure`): Corollary 4.5
     (`raz_cor_4_5_depth_d_tuple_lb`) and Corollary 4.6
     (`raz_cor_4_6_unconditional_depth_d_div_3_lb`, establishing
     `⌊n^{1 + 1/(2d)}⌋ < 5 * C.size` for binary-product depth-`⌊d/3⌋` circuits and
     `⌊n^{1 + 1/(2d)}⌋ < 10 * C.size` for arbitrary-fanin circuits computing the explicit
     degree-`(5d + 2)` polynomial `razExplicitPoly` / `razExplicitPolyDirect`).
6. **Live Algebraic-Complexity and Classical-Barrier Bridges**:
   - Integrates `PNP.RazElusiveToCircuitLowerBounds`, `PNP.ElusiveFunctionsArithmeticAtlas`,
     `PNP.AlgebraicChasmAndVPBarrierAtlas`, all four Peano-free classical complexity barriers
     (`PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`,
     and constructive diagonal separations from `PNP.WhiteBoxTableauDiagonal` /
     `PNP.ConstructiveKarpLipton`), and a single strictly isolated
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Primary Peer-Reviewed Literature

- **Ran Raz**, *"Elusive Functions and Lower Bounds for Arithmetic Circuits"*,
  *Theory of Computing* 6(7):135–177 (2010), `doi:10.4086/toc.2010.v006a007`.
- **Walter Baur & Volker Strassen**, *"The complexity of partial derivatives"*,
  *Theoretical Computer Science* 22(3):317–330 (1983), `doi:10.1016/0304-3975(83)90110-X`.
- **Leslie G. Valiant**, *"Universal circuits (preliminary report)"*,
  *Proceedings of the 8th Annual ACM Symposium on Theory of Computing (STOC 1976)*, pp. 196–203,
  `doi:10.1145/800113.803649`.

## Honest Open-Problem Scope

This development proves unconditional superlinear lower bounds (`⌊n^{1 + 1/(2d)}⌋ / 5`) for
explicit bounded-depth (`≤ ⌊d/3⌋`) arithmetic circuits over arbitrary fields, formally refutes the
unsatisfiable `L ≥ s + 1, r ≥ 1` wire-cut hypothesis `CutHypothesis`, and proves Raz's conditional
reductions from superpolynomially elusive `VNP`-liftable maps to `VP ≠ VNP` (Corollaries 3.9 and
5.8). Constructing explicit superpolynomially elusive maps of polynomial degree, separating `VP`
from `VNP`, proving superpolynomial lower bounds for general arithmetic circuits, and resolving
unrelativized `P` versus `NP` remain explicitly open.
-/

namespace PNP.Raz10CutHypothesisDischargeAtlas

open PNP.RazElusiveToCircuitLowerBounds
open PNP.ElusiveFunctionsArithmeticAtlas
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.Raz10CutObstructionAndNormalForms
open PNP.Raz10UniversalCircuitParametrization
open PNP.Raz10UniversalDepth4Parametrization
open PNP.Raz10BaurStrassenUArith
open PNP.Raz10ElusiveCoeffLiftAndDepthLB

/-! ## Section 1: Formal Refutation of `CutHypothesis` & Raz (2010) Normal Forms (Peano-Free) -/

/-- **CutHypothesis Obstruction & Section-2 Normal-Form Atlas
(`raz10_cut_obstruction_and_normal_forms_atlas`, Peano-Free):**
Packages the complete formal refutation of live `CutHypothesis` for `L ≥ s + 1, r ≥ 1`, the
subsumption of the complementary `L ≤ s` regime by `elusive_map_to_single_poly`, and Raz (2010)
Section 2 homogeneous and `[r/3, 2r/3]`-balanced depth-4 normal forms:
1. General obstruction `not_cutHypothesis_of_elusive_circuit` and explicit refutation witnesses
   `coordEmbed_refutes_cutHypothesis` (every field), `momentCurve_refutes_cutHypothesis` and
   `powerPair_refutes_cutHypothesis` (infinite fields), and `razModMap_refutes_cutHypothesis`;
2. Triviality/subsumption for `L ≤ s`: `cutHypothesis_of_le` and
   `cutHypothesis_le_subsumed_by_elusive_map_to_single_poly`;
3. `UArithCircuit` embedding `UArithCircuit.ofLinArithDAG_spec`, homogeneous normal form
   (`raz_prop_2_3_normalHomogForm`, `raz_prop_2_3_normalHomogForm_nonvar`, Proposition 2.3), and
   balanced depth-4 normal form (`raz_prop_2_7_pair_decomp`, `raz_prop_2_7_normalDepth4`,
   Proposition 2.7). -/
theorem raz10_cut_obstruction_and_normal_forms_atlas :
    (type_of% @not_cutHypothesis_of_elusive_circuit) ∧
    (type_of% @cutHypothesis_of_le) ∧
    (type_of% @cutHypothesis_le_subsumed_by_elusive_map_to_single_poly) ∧
    (type_of% @coordEmbed_refutes_cutHypothesis) ∧
    (type_of% @momentCurve_refutes_cutHypothesis) ∧
    (type_of% @powerPair_refutes_cutHypothesis) ∧
    (type_of% @razModMap_refutes_cutHypothesis) ∧
    (type_of% @mvPoly_exists_eval_ne_zero_of_degreeOf_lt) ∧
    (type_of% @mvPoly_exists_eval_ne_zero_of_infinite) ∧
    (type_of% @UArithCircuit.ofLinArithDAG_spec) ∧
    (type_of% @raz_prop_2_3_normalHomogForm) ∧
    (type_of% @raz_prop_2_3_normalHomogForm_nonvar) ∧
    (type_of% @raz_prop_2_7_pair_decomp) ∧
    (type_of% @raz_prop_2_7_normalDepth4) :=
  ⟨@not_cutHypothesis_of_elusive_circuit,
   @cutHypothesis_of_le,
   @cutHypothesis_le_subsumed_by_elusive_map_to_single_poly,
   @coordEmbed_refutes_cutHypothesis,
   @momentCurve_refutes_cutHypothesis,
   @powerPair_refutes_cutHypothesis,
   @razModMap_refutes_cutHypothesis,
   @mvPoly_exists_eval_ne_zero_of_degreeOf_lt,
   @mvPoly_exists_eval_ne_zero_of_infinite,
   @UArithCircuit.ofLinArithDAG_spec,
   @raz_prop_2_3_normalHomogForm,
   @raz_prop_2_3_normalHomogForm_nonvar,
   @raz_prop_2_7_pair_decomp,
   @raz_prop_2_7_normalDepth4⟩

/-! ## Section 2: Universal Arithmetic Circuit-Graphs `Γ_G` & `Γ_D` (Peano-Free) -/

/-- **Universal Arithmetic Circuit-Graph Parametrization Atlas
(`raz10_universal_parametrization_atlas`, Peano-Free):**
Packages the division-free linearization engine, monomial coefficient isomorphisms, universal
homogeneous graph `univHomogGraph` with `Γ_G` (`deg 2r - 1`), universal depth-4 graph
`univDepth4Graph` with `Γ_D` (`deg 2`, `{0, 1}` coefficients), and the formal contrast with
Valiant (1976) Boolean universal circuits:
1. `linearizeCircuit_spec`, `coeffIsoSingle_polyFromCoeffs`, `polyFromCoeffs_coeffIsoSingle`,
   `coeffIsoVec_vecFromCoeffs`, `vecFromCoeffs_coeffIsoVec`;
2. `gammaGraph_mem_image_iff` (Prop 3.1), `gammaGraph_normalHomog_spec` (Prop 3.2),
   `gammaGraph_inNormalLinearForm_deg_le` (Prop 3.4), and `univHomogGraph_spec` (Props 2.8 & 3.3);
3. `gammaDepth4_mem_image_iff` (Prop 5.1), `gammaDepth4_normalDepth4_spec` (Prop 5.2),
   `univDepth4Graph_spec` (Props 2.9 & 5.3), and `valiant76_contrasted_with_raz10`. -/
theorem raz10_universal_parametrization_atlas :
    (type_of% @linearizeCircuit_spec) ∧
    (type_of% @coeffIsoSingle_polyFromCoeffs) ∧
    (type_of% @polyFromCoeffs_coeffIsoSingle) ∧
    (type_of% @coeffIsoVec_vecFromCoeffs) ∧
    (type_of% @vecFromCoeffs_coeffIsoVec) ∧
    (type_of% @gammaGraph_mem_image_iff) ∧
    (type_of% @gammaGraph_normalHomog_spec) ∧
    (type_of% @gammaGraph_inNormalLinearForm_deg_le) ∧
    (type_of% @univHomogGraph_spec) ∧
    (type_of% @gammaDepth4_mem_image_iff) ∧
    (type_of% @gammaDepth4_normalDepth4_spec) ∧
    (type_of% @univDepth4Graph_spec) ∧
    (type_of% @valiant76_contrasted_with_raz10) :=
  ⟨@linearizeCircuit_spec,
   @coeffIsoSingle_polyFromCoeffs,
   @polyFromCoeffs_coeffIsoSingle,
   @coeffIsoVec_vecFromCoeffs,
   @vecFromCoeffs_coeffIsoVec,
   @gammaGraph_mem_image_iff,
   @gammaGraph_normalHomog_spec,
   @gammaGraph_inNormalLinearForm_deg_le,
   @univHomogGraph_spec,
   @gammaDepth4_mem_image_iff,
   @gammaDepth4_normalDepth4_spec,
   @univDepth4Graph_spec,
   @valiant76_contrasted_with_raz10⟩

/-! ## Section 3: Monomial-Coefficient Liftings, Lemma 4.1, & Unconditional Depth-`⌊d/3⌋` Bounds -/

/-- **Monomial-Coefficient Liftings & Unconditional Depth-`⌊d/3⌋` Lower-Bound Atlas
(`raz10_coeff_lift_and_depth_lb_atlas`, Peano-Free):**
Packages the depth-preserving Baur–Strassen gradient, Raz's `3n`/`2n` monomial-coefficient
liftings, conditional `VP ≠ VNP` reductions, Lemma 4.1, Proposition 3.11, and unconditional
arbitrary-field bounded-depth lower bounds:
1. Depth-preserving Baur–Strassen (`uCircGradBinary_spec`, `uCircBinarizeProd_spec`,
   `uCircGradGeneral_spec`) and `AlgCircuit` bridge (`uCircOfAlgCircuit_spec`);
2. Monomial-coefficient liftings (`substX_coeffLiftTuple`, `substX_coeffLiftSingle`,
   `pderiv_coeffLiftSelector`, `coeffLift_contrasted_with_selectorPoly`), Propositions 3.7 & 5.6,
   and Corollaries 3.8, 3.9, 5.7, & 5.8 (`raz_prop_3_7_tuple`, `raz_prop_3_7`, `raz_cor_3_8`,
   `raz_prop_5_6`, `raz_cor_5_7`, `raz_cor_3_9_vpNeVNP_bridge`, `raz_cor_5_8_vpNeVNP_bridge`);
3. Raz Lemma 4.1 (`raz_lemma_4_1`, `razModMapCircuit_spec`, `raz_claim_4_3`), zero-padding
   (`isElusive_padZeros`), division-free Proposition 3.11 (`raz_prop_3_11`, `raz_prop_3_11_2n`),
   arbitrary-field infinite closure (`infinite_algebraicClosure`), and unconditional explicit
   depth-`d` / depth-`⌊d/3⌋` lower bounds (`raz_cor_4_5_depth_d_tuple_lb`,
   `raz_cor_4_6_unconditional_depth_d_div_3_lb`, `razExplicitPoly_totalDegree_le`,
   `razExplicitPolyDirect_totalDegree_le`). -/
theorem raz10_coeff_lift_and_depth_lb_atlas :
    (type_of% @uCircGradBinary_spec) ∧
    (type_of% @uCircBinarizeProd_spec) ∧
    (type_of% @uCircGradGeneral_spec) ∧
    (type_of% @uCircOfAlgCircuit_spec) ∧
    (type_of% @substX_coeffLiftTuple) ∧
    (type_of% @substX_coeffLiftSingle) ∧
    (type_of% @pderiv_coeffLiftSelector) ∧
    (type_of% @coeffLift_contrasted_with_selectorPoly) ∧
    (type_of% @raz_prop_3_7_tuple) ∧
    (type_of% @raz_prop_3_7) ∧
    (type_of% @raz_cor_3_8) ∧
    (type_of% @raz_prop_5_6) ∧
    (type_of% @raz_cor_5_7) ∧
    (type_of% @raz_cor_3_9_vpNeVNP_bridge) ∧
    (type_of% @raz_cor_5_8_vpNeVNP_bridge) ∧
    (type_of% @raz_claim_4_3) ∧
    (type_of% @razModMap_elusive_of_params) ∧
    (type_of% @raz_lemma_4_1) ∧
    (type_of% @razModMapCircuit_spec) ∧
    (type_of% @isElusive_padZeros) ∧
    (type_of% @raz_prop_3_11) ∧
    (type_of% @raz_prop_3_11_2n) ∧
    (type_of% @infinite_algebraicClosure) ∧
    (type_of% @raz_cor_4_5_depth_d_tuple_lb) ∧
    (type_of% @raz_cor_4_6_unconditional_depth_d_div_3_lb) ∧
    (type_of% @razExplicitPoly_totalDegree_le) ∧
    (type_of% @razExplicitPolyDirect_totalDegree_le) :=
  ⟨@uCircGradBinary_spec,
   @uCircBinarizeProd_spec,
   @uCircGradGeneral_spec,
   @uCircOfAlgCircuit_spec,
   @substX_coeffLiftTuple,
   @substX_coeffLiftSingle,
   @pderiv_coeffLiftSelector,
   @coeffLift_contrasted_with_selectorPoly,
   @raz_prop_3_7_tuple,
   @raz_prop_3_7,
   @raz_cor_3_8,
   @raz_prop_5_6,
   @raz_cor_5_7,
   @raz_cor_3_9_vpNeVNP_bridge,
   @raz_cor_5_8_vpNeVNP_bridge,
   @raz_claim_4_3,
   @razModMap_elusive_of_params,
   @raz_lemma_4_1,
   @razModMapCircuit_spec,
   @isElusive_padZeros,
   @raz_prop_3_11,
   @raz_prop_3_11_2n,
   @infinite_algebraicClosure,
   @raz_cor_4_5_depth_d_tuple_lb,
   @raz_cor_4_6_unconditional_depth_d_div_3_lb,
   @razExplicitPoly_totalDegree_le,
   @razExplicitPolyDirect_totalDegree_le⟩

/-! ## Section 4: Live `RazElusive`, `VP` vs. `VNP`, & Peano-Free Four-Barrier Bridge -/

/-- **Elusive-Function, Algebraic-Chasm, & Peano-Free Four-Barrier Bridge
(`raz10_elusive_vp_and_four_barriers_bridge`):**
Connects the Raz (2010) `CutHypothesis` discharge and unconditional depth-`⌊d/3⌋` lower bounds to:
1. The existing elusive-function and selector-polynomial lower-bound infrastructure
   (`PNP.RazElusiveToCircuitLowerBounds.elusive_map_to_single_poly`,
   `PNP.ElusiveFunctionsArithmeticAtlas.elusive_functions_arithmetic_atlas`);
2. The algebraic depth-reduction chasm and `VP` vs. `VNP` horizon atlas
   (`PNP.AlgebraicChasmAndVPBarrierAtlas.vp_ne_vnp_conditional_chasm_suite`,
   `algebraic_chasm_and_vp_vnp_horizon_atlas`);
3. All four Peano-free classical complexity barriers (`PNP.AlgebrizationBarrier`,
   `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability` for `VTC⁰` and `VNC¹`), paired
   with active-variable SAT equivalence and constructive `diagonalHardLang ∉ P/poly`. -/
theorem raz10_elusive_vp_and_four_barriers_bridge :
    (type_of% @elusive_map_to_single_poly) ∧
    (type_of% @elusive_functions_arithmetic_atlas) ∧
    (type_of% @vp_ne_vnp_conditional_chasm_suite) ∧
    (type_of% @algebraic_chasm_and_vp_vnp_horizon_atlas) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.WhiteBoxTableauDiagonal.satActiveVars_eq_sat) ∧
    (type_of% @PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly) :=
  ⟨@elusive_map_to_single_poly,
   elusive_functions_arithmetic_atlas,
   vp_ne_vnp_conditional_chasm_suite,
   algebraic_chasm_and_vp_vnp_horizon_atlas,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.WhiteBoxTableauDiagonal.satActiveVars_eq_sat,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-! ## Section 5: Master Peano-Free Atlas & Single Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Raz (2010) `CutHypothesis` Discharge & Depth-`⌊d/3⌋` Atlas
(`raz10_cut_hypothesis_discharge_peano_free_atlas`):**
Combines the `CutHypothesis` refutation and normal-form core, universal homogeneous and depth-4
parametrizations (`Γ_G`, `Γ_D`), monomial-coefficient liftings, Lemma 4.1, Proposition 3.11,
unconditional arbitrary-field depth-`⌊d/3⌋` lower bounds (Corollaries 4.5 & 4.6), and the live
`VP` vs. `VNP` / four-barrier bridge without assuming Peano arithmetic consistency. -/
theorem raz10_cut_hypothesis_discharge_peano_free_atlas :
    (type_of% @raz10_cut_obstruction_and_normal_forms_atlas) ∧
    (type_of% @raz10_universal_parametrization_atlas) ∧
    (type_of% @raz10_coeff_lift_and_depth_lb_atlas) ∧
    (type_of% @raz10_elusive_vp_and_four_barriers_bridge) :=
  ⟨raz10_cut_obstruction_and_normal_forms_atlas,
   raz10_universal_parametrization_atlas,
   raz10_coeff_lift_and_depth_lb_atlas,
   raz10_elusive_vp_and_four_barriers_bridge⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone
(`raz10_cut_hypothesis_discharge_grand_capstone`):**
The **sole** declaration across this six-module Raz (2010) development assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing
`raz10_cut_hypothesis_discharge_peano_free_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, while keeping explicit
superpolynomially elusive maps of polynomial degree, `VP` versus `VNP`, and unrelativized `P`
versus `NP` explicitly open. -/
theorem raz10_cut_hypothesis_discharge_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @raz10_cut_hypothesis_discharge_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨raz10_cut_hypothesis_discharge_peano_free_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Raz10CutHypothesisDischargeAtlas
