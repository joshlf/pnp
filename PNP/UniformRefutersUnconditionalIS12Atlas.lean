/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CLO25CoNondetCircuitRefuterCore
import PNP.CLO25UniformRefuterSubexpNPTheorem
import PNP.Atserias06BlackBoxSATRefuterCore
import PNP.AvoidAndIntuitionisticBounds
import PNP.IS12PolyTimeWitnessing
import PNP.UniformSATRefuter
import PNP.Kab01EasyWitnessAndUniformZPPTheorem
import PNP.CTW23DerandomizationVsRefutationCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Unconditional `IS¹₂` Circuit Unprovability, Uniform Refuters & Black-Box `SAT`

This zero-direct-Mathlib synthesis module integrates our three new bounded-arithmetic and
uniform-refuter core modules:

1. `PNP.CLO25CoNondetCircuitRefuterCore` (Chen–Li–Oliveira *LMCS* 21(3:26) '25,
   `doi:10.46298/lmcs-21(3:26)2025`: co-nondeterministic circuits `CoCircuit` / `coNSIZE[s(n)]`,
   prefix-free circuit encoding `CoCircuit.encode` / `decodeCoCircuit_encode`, deterministic
   multi-tape `2^{O(n)}` refuters, `NP`-verifier and `BinaryMachine` circuit compilers, strict
   deduction of `AvoidAndIntuitionisticBounds` `OracleCircuit` refuters, and `IS¹₂` `PV₁`/`BM`
   refuter extraction),
2. `PNP.CLO25UniformRefuterSubexpNPTheorem` (CLO '25 Lemma 3.1
   `uniform_refuters_imply_np_subexponential_time` discharging `atlas-lean @ 31881823`
   `WantedExt/TheoryOfComputation/UniformRefutersWanted.lean`, explicit `0 < δ < 1` side-condition
   and sharp concrete threshold `n₀ = 256` for `δ = 1/2, ε = 1/4`, CLO '25 Theorem 1.1
   unconditional `IS¹₂` unprovability `clo25_thm11_is12_unconditional_unprovability` of
   `L ∉ coNSIZE[2^{n^δ}]`, and CLO '25 Theorem 1.2 polynomial-regime unconditional `IS¹₂`
   unprovability `clo25_thm12_is12_poly_unconditional_unprovability` of `L ∉ coNSIZE[n^k]`, both
   proved with zero cryptographic PRG/PRF assumptions),
3. `PNP.Atserias06BlackBoxSATRefuterCore` (Atserias *CCC* '06, `doi:10.1109/CCC.2006.17`:
   non-adaptive, adaptive `QueryTree`, and randomized black-box refuters; fixed-language
   non-adaptive collapse `adaptive_decision_refuter_collapses_to_nonadaptive`; `n`-query adaptive
   downward self-reduction `atserias06_adaptive_self_reduction_refuter`; `≤ 2 * n + 1`-query
   self-certifying local-defect finder `findLocalDefect_sound_of_false_positive`; sharp exponential
   separations `pointDefect_nonadaptive_lower_bounds` and
   `atserias06_adaptive_vs_nonadaptive_certified_separation`; pure-`Nat` `Maj_k` compression
   `supermajority_exists_k_maj_tuple`; and the version-space learning-to-refuter win-win
   `atserias06_blackbox_learn_or_refute` / `atserias06_sat_not_in_maj_class_implies_blackbox_refuter`),

with live `PNP.AvoidAndIntuitionisticBounds`, `PNP.IS12PolyTimeWitnessing`, `PNP.UniformSATRefuter`,
`PNP.Kab01EasyWitnessAndUniformZPPTheorem`, `PNP.CTW23DerandomizationVsRefutationCore`, and all
four live Peano-free classical complexity barriers, culminating in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope & Prior Art Credit

- **Scope fence:** All unprovability theorems apply to concrete derivations in the formalized
  feasible fragment of intuitionistic bounded arithmetic (`IS12Gen true`) and explicit finite
  circuit / black-box query models. Unrelativized `P` versus `NP`, `NP ⊈ P/poly`, and classical
  `S¹₂` / `PA` provability of circuit lower bounds remain completely open and neutral.
- **Primary literature (verified Crossref DOIs):**
  - L. Chen, J. Li, & I. C. Oliveira, *On the Unprovability of Circuit Size Bounds in Intuitionistic
    `S¹₂`*, *Logical Methods in Computer Science* **21**(3:26) (2025),
    `doi:10.46298/lmcs-21(3:26)2025`.
  - A. Atserias, *Distinguishing `SAT` from Polynomial-Size Circuits, through Black-Box Queries*,
    *Proceedings of the 21st Annual IEEE Conference on Computational Complexity (CCC 2006)*,
    pp. 88–95 (2006), `doi:10.1109/CCC.2006.17`.
- **Lean prior art credit:** Discharges `facebookresearch/atlas-lean @ 31881823`
  `WantedExt/TheoryOfComputation/UniformRefutersWanted.lean`
  (`uniform_refuters_imply_np_subexponential_time`) and credits `complexitylib @ a8aa90b606a2`
  `Refuter4n/*` for prior Lean 4 refuter formalizations.
-/

set_option autoImplicit false

namespace PNP.UniformRefutersUnconditionalIS12Atlas

open PNP.CLO25CoNondetCircuitRefuterCore
open PNP.CLO25UniformRefuterSubexpNPTheorem
open PNP.Atserias06BlackBoxSATRefuterCore

/-! ## Section 1: CLO '25 `coNSIZE`, Lemma 3.1, and Unconditional `IS¹₂` Unprovability (Peano-Free) -/

/-- **CLO '25 Co-Nondeterministic Circuits & Unconditional `IS¹₂` Unprovability Atlas (Peano-Free):**
packages the `CoCircuit` / `coNSIZE[s(n)]` framework, prefix-free encoding round-trip, `NP` and
deterministic circuit compilers, `OracleCircuit` refuter deduction, `IS¹₂` `PV₁`/`BM` witnessing
extraction, CLO '25 Lemma 3.1 (`uniform_refuters_imply_np_subexponential_time`), the `0 < δ < 1`
side-condition and sharp `n₀ = 256` (`δ = 1/2, ε = 1/4`) threshold witnesses, CLO '25 Theorem 1.1
(`clo25_thm11_is12_unconditional_unprovability`), and CLO '25 Theorem 1.2
(`clo25_thm12_is12_poly_unconditional_unprovability`). -/
theorem clo25_unconditional_is12_unprovability_atlas :
    (type_of% @inDetSIZE_implies_inCoNSIZE) ∧
    (type_of% @inNSIZE_implies_inCoNSIZE_not) ∧
    (type_of% @decodeCoCircuit_encode) ∧
    (type_of% @npVerifierToCoCircuit_eval_eq_not_lang) ∧
    (type_of% @detProgramToCoCircuit_eval) ∧
    (type_of% @coCircuit_refuter_deduces_oracleCircuit_refuter) ∧
    (type_of% @is12_coCircuit_lb_extracts_bm_refuter) ∧
    (type_of% @poly_of_subexp_le_exp_of_delta_lt_one) ∧
    (type_of% @delta_gt_one_escapes_exp_budget) ∧
    (type_of% @self_defeat_threshold_256_exact) ∧
    (type_of% @self_defeat_threshold_256_ge) ∧
    (type_of% @self_defeat_threshold_255_fails) ∧
    (type_of% @self_defeat_256_cubic_witness) ∧
    (type_of% @uniform_refuters_imply_np_subexponential_time) ∧
    (type_of% @clo25_halving_recursion_invariant) ∧
    (type_of% @clo25_thm11_is12_unconditional_unprovability) ∧
    (type_of% @clo25_thm12_is12_poly_unconditional_unprovability) :=
  ⟨@inDetSIZE_implies_inCoNSIZE,
   @inNSIZE_implies_inCoNSIZE_not,
   @decodeCoCircuit_encode,
   @npVerifierToCoCircuit_eval_eq_not_lang,
   @detProgramToCoCircuit_eval,
   @coCircuit_refuter_deduces_oracleCircuit_refuter,
   @is12_coCircuit_lb_extracts_bm_refuter,
   @poly_of_subexp_le_exp_of_delta_lt_one,
   @delta_gt_one_escapes_exp_budget,
   self_defeat_threshold_256_exact,
   self_defeat_threshold_256_ge,
   self_defeat_threshold_255_fails,
   self_defeat_256_cubic_witness,
   @uniform_refuters_imply_np_subexponential_time,
   @clo25_halving_recursion_invariant,
   @clo25_thm11_is12_unconditional_unprovability,
   @clo25_thm12_is12_poly_unconditional_unprovability⟩

/-! ## Section 2: Atserias '06 Black-Box `SAT` Query Refuters Atlas (Peano-Free) -/

/-- **Atserias '06 Black-Box `SAT` Query Refuters Atlas (Peano-Free):**
packages the fixed-language non-adaptive collapse theorem, adaptive downward self-reduction
refutation, 3-query Bellman local-defect projection, `≤ 2 * n + 1`-query self-certifying false-positive
local-defect search, sharp exponential point-defect and adaptive-vs-non-adaptive certified
separations, pure-`Nat` `Maj_k` supermajority compression, and the version-space
learning-to-refuter win-win theorems. -/
theorem atserias06_blackbox_sat_refuter_atlas :
    (type_of% @adaptive_decision_refuter_collapses_to_nonadaptive) ∧
    (type_of% @atserias06_adaptive_self_reduction_refuter) ∧
    (type_of% @localDefect_projects_to_three_queries) ∧
    (type_of% @localTestOracle_all_iff_correct) ∧
    (type_of% @findLocalDefect_sound_of_false_positive) ∧
    (type_of% @pointDefect_nonadaptive_lower_bounds) ∧
    (type_of% @atserias06_adaptive_vs_nonadaptive_certified_separation) ∧
    (type_of% @supermajority_exists_k_maj_tuple) ∧
    (type_of% @atserias06_blackbox_learn_or_refute) ∧
    (type_of% @atserias06_sat_not_in_maj_class_implies_blackbox_refuter) ∧
    (type_of% @atserias06_deduces_uniform_sat_refuter) ∧
    (type_of% @atserias06_deduces_kab01_and_ctw23_refutation) :=
  ⟨@adaptive_decision_refuter_collapses_to_nonadaptive,
   @atserias06_adaptive_self_reduction_refuter,
   @localDefect_projects_to_three_queries,
   @localTestOracle_all_iff_correct,
   @findLocalDefect_sound_of_false_positive,
   pointDefect_nonadaptive_lower_bounds,
   atserias06_adaptive_vs_nonadaptive_certified_separation,
   @supermajority_exists_k_maj_tuple,
   @atserias06_blackbox_learn_or_refute,
   @atserias06_sat_not_in_maj_class_implies_blackbox_refuter,
   atserias06_deduces_uniform_sat_refuter,
   atserias06_deduces_kab01_and_ctw23_refutation⟩

/-! ## Section 3: Live Anchors & Four Classical Complexity Barriers Bridge (Peano-Free) -/

/-- **Live Anchors Bridge (`live_uniform_refuters_and_is12_anchors_bridge`):**
connects CLO '25 and Atserias '06 directly to live `PNP.AvoidAndIntuitionisticBounds`,
`PNP.IS12PolyTimeWitnessing`, `PNP.UniformSATRefuter`, `PNP.Kab01EasyWitnessAndUniformZPPTheorem`,
and `PNP.CTW23DerandomizationVsRefutationCore`. -/
theorem live_uniform_refuters_and_is12_anchors_bridge :
    (type_of% @PNP.AvoidAndIntuitionisticBounds.avoid_in_fp_iff_explicit_hard_truth_table) ∧
    (type_of% @PNP.AvoidAndIntuitionisticBounds.intuitionistic_circuit_bound_extracts_refuter) ∧
    (type_of% @PNP.AvoidAndIntuitionisticBounds.constructive_bound_collapses_to_avoid_and_sat_refuter) ∧
    (type_of% @PNP.AvoidAndIntuitionisticBounds.intuitionistic_vs_classical_circuit_bound_separation) ∧
    (type_of% @PNP.IS12PolyTimeWitnessing.is12_feasible_realizability) ∧
    (type_of% @PNP.IS12PolyTimeWitnessing.is12_feasible_existence_property) ∧
    (type_of% @PNP.IS12PolyTimeWitnessing.is12_sigma1b_witnessing_in_fp) ∧
    (type_of% @PNP.IS12PolyTimeWitnessing.is12_lem_on_np_implies_in_p) ∧
    (type_of% @PNP.UniformSATRefuter.gst_self_reduction_refuter) ∧
    (type_of% @PNP.UniformSATRefuter.not_inP_satWord_iff_gst_refuter) ∧
    (type_of% @PNP.Kab01EasyWitnessAndUniformZPPTheorem.kab01_uniform_refuter_sound_rp) ∧
    (type_of% @PNP.Kab01EasyWitnessAndUniformZPPTheorem.kab01_rp_uniform_refuter_free_lunch) ∧
    (type_of% @PNP.CTW23DerandomizationVsRefutationCore.refutedAE_implies_refutedIO) ∧
    (type_of% @PNP.CTW23DerandomizationVsRefutationCore.ctw23_io_strictly_weaker_than_ae) :=
  ⟨@PNP.AvoidAndIntuitionisticBounds.avoid_in_fp_iff_explicit_hard_truth_table,
   @PNP.AvoidAndIntuitionisticBounds.intuitionistic_circuit_bound_extracts_refuter,
   @PNP.AvoidAndIntuitionisticBounds.constructive_bound_collapses_to_avoid_and_sat_refuter,
   PNP.AvoidAndIntuitionisticBounds.intuitionistic_vs_classical_circuit_bound_separation,
   @PNP.IS12PolyTimeWitnessing.is12_feasible_realizability,
   @PNP.IS12PolyTimeWitnessing.is12_feasible_existence_property,
   @PNP.IS12PolyTimeWitnessing.is12_sigma1b_witnessing_in_fp,
   @PNP.IS12PolyTimeWitnessing.is12_lem_on_np_implies_in_p,
   @PNP.UniformSATRefuter.gst_self_reduction_refuter,
   PNP.UniformSATRefuter.not_inP_satWord_iff_gst_refuter,
   @PNP.Kab01EasyWitnessAndUniformZPPTheorem.kab01_uniform_refuter_sound_rp,
   @PNP.Kab01EasyWitnessAndUniformZPPTheorem.kab01_rp_uniform_refuter_free_lunch,
   @PNP.CTW23DerandomizationVsRefutationCore.refutedAE_implies_refutedIO,
   PNP.CTW23DerandomizationVsRefutationCore.ctw23_io_strictly_weaker_than_ae⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`four_barriers_peano_free_fence`):**
fences the unconditional `IS¹₂` circuit unprovability and black-box `SAT` refutation atlas against
all four live classical `P` vs. `NP` barriers without assuming `[FFL.Entailment.Consistent Peano]`:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant`;
paired with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem four_barriers_peano_free_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Uniform Refuters & Unconditional `IS¹₂` Master Atlas
(`uniform_refuters_unconditional_is12_peano_free_atlas`):**
combines the CLO '25 unconditional `IS¹₂` unprovability atlas, the Atserias '06 black-box `SAT`
refuter atlas, the live `AvoidAndIntuitionisticBounds` / `IS12PolyTimeWitnessing` /
`UniformSATRefuter` / `Kab01` / `CTW23` anchors bridge, and the Peano-free four-barrier fence. -/
theorem uniform_refuters_unconditional_is12_peano_free_atlas :
    (type_of% @clo25_unconditional_is12_unprovability_atlas) ∧
    (type_of% @atserias06_blackbox_sat_refuter_atlas) ∧
    (type_of% @live_uniform_refuters_and_is12_anchors_bridge) ∧
    (type_of% @four_barriers_peano_free_fence) :=
  ⟨clo25_unconditional_is12_unprovability_atlas,
   atserias06_blackbox_sat_refuter_atlas,
   live_uniform_refuters_and_is12_anchors_bridge,
   four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`uniform_refuters_unconditional_is12_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and classical `PA`/`S¹₂` circuit-lower-bound provability completely neutral. -/
theorem uniform_refuters_unconditional_is12_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @uniform_refuters_unconditional_is12_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨uniform_refuters_unconditional_is12_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.UniformRefutersUnconditionalIS12Atlas
