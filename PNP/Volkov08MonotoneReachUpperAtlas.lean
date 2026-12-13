/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Volkov08BlockHittingFamilyCore
import PNP.Volkov08MonotoneReachDepthTheorem
import PNP.Volkov08AffinePlaneExplicitCore
import PNP.MonotoneDepthConnectivityAtlas
import PNP.UniformRefutersUnconditionalIS12Atlas

/-!
# Grand Atlas: Volkov08 Monotone Reachability Depth Upper Bounds & Tight `Θ(log² n)` Connectivity

This zero-direct-Mathlib synthesis module integrates the complete Volkov08 monotone circuit depth
formalization (*S. A. Volkov*, *"Improved Monotone Circuit Depth Upper Bound for Directed Graph
Reachability"*, `https://arxiv.org/abs/0809.3614`, `arXiv:0809.3614v1`, Sept. 22, 2008) with the
repository's matching unconditional Karchmer–Wigderson `Ω(log² n)` monotone lower bounds, the
strict monotone hierarchy `mNC¹ ⊊ mNL ⊆ mNC² ⊊ mNC ⊊ mP`, and the Peano-free classical complexity
barrier fence:

1. **Statements 1–3 (`PNP.Volkov08BlockHittingFamilyCore`):**
   - Balanced `OR` builder (`balancedOrWire`) and binary-halving DAG matrix squaring
     (`reachExactCircuit_spec`, `reachLeCircuit_spec`, `Statement 1`) in depth
     `≤ Nat.clog 2 l * (Nat.clog 2 n + 1)` and polynomial gate size `≤ (Nat.clog 2 l + 1) * (4 * n ^ 3)`;
   - Ordered `(n, m, s, l, d)`-block hitting families (`BlockHittingFamily`), path checkpoint
     decomposition (`blockHittingFamily_statement2`, `Statement 2`) plus the explicit small-`l`
     counterexample `statement2_negctrl_d_gt_l` showing necessity of the `d ≤ l` guard;
   - Padding + shared `2 * d`-closure + `m` relocated clones (`volkovStepCircuit`,
     `blockHittingFamily_statement3`, `Statement 3`) in `Fin (s + 2)`.

2. **Non-Constructive `(1/2 + ε)(log₂ n)²` Bound (`PNP.Volkov08MonotoneReachDepthTheorem`):**
   - Finite uniform matrix-counting existence proof (`blockHittingFamily_statement4`, `Statement 4`)
     and `m = n` consequence (`statement4_corollary`) via exact submatrix counting and
     `(1 - d / n) ≤ exp (-d / n)`;
   - Recursive parameter schedule `d = 2 ^ Nat.sqrt (Nat.log 2 n)`, `q = 2 * Nat.log 2 n + 5`
     discharging Volkov's integer-floor ratio slack across every recursive stage;
   - `Theorem 1` (`volkov_theorem1_depth_ub`, `volkov_theorem1_stConn_ub`) achieving
     `(1 / 2 + ε) * (Real.logb 2 n) ^ 2` depth on both `MonotoneCircuit` and unfolded
     `MonoFormula`, plus concrete Savitch-beating witness `volkov_beats_savitch_concrete` for all
     `n ≥ 2 ^ 256`.

3. **Explicit `(7/8 + ε)(log₂ n)²` Affine-Plane Bound (`PNP.Volkov08AffinePlaneExplicitCore`):**
   - Finite affine plane `PL_q` over `ZMod q` and `Statement 5` (`affine_plane_statement5`:
     `(u + q) * |L| ≤ (q + 1) * (q² - u)`) proved purely via point–line incidence, ordered
     off-diagonal counting, Cauchy–Schwarz, and AM–HM over parallel direction classes;
   - Bertrand prime selection (`explicitPrime_spec`), explicit minimal `d` (`explicitD_spec`),
     indexed subset-`A` `BlockHittingFamily` (`explicitAffineFamily`), `O(n³ log n)` polynomial size
     (`explicitReachCircuit_spec`), `(7/8 + ε)(log₂ n)²` depth (`explicitReachCircuit_depth_ub`),
     concrete Savitch-beating witness `explicit_beats_savitch_concrete` for all `n ≥ 2 ^ 128`, and
     `Type 0` clocked `BMPolyTimeFn` / `InBM_P` bridges (`planeLineHitLang_in_BM_P`,
     `explicitAffineThresholdCheckW_in_BM_P`, `emitAffineAndGateW_bmPolyTimeFn`).

4. **Tight `Θ(log² n)` Monotone `STCONN` Synthesis & Isolated Peano Capstone:**
   - Unites Volkov's sub-Savitch upper bounds with `PNP.MonotoneDepthConnectivityAtlas`
     (`STConnTightDepthPackage`, `MonotoneHierarchyWithSTConnPackage`, KW `Ω(log² N)` lower bounds,
     `mNC¹ ⊊ mNL`) and `PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`,
     culminating in a single isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     capstone declaration.

## Scope & Citations

- **Primary source:** S. A. Volkov, *Improved Monotone Circuit Depth Upper Bound for Directed Graph
  Reachability*, `https://arxiv.org/abs/0809.3614` (`arXiv:0809.3614v1`).
- **Scope fence:** All complexity upper and lower bounds in this atlas pertain strictly to the
  formalized explicit monotone circuit (`MonotoneCircuit`), monotone formula (`MonoFormula`), and
  clocked `BinaryMachine` (`InBM_P` / `BMPolyTimeFn`) models. Unrelativized `P` vs. `NP` and
  classical `PA`/`S¹₂` circuit-lower-bound provability remain completely open and neutral.
-/

set_option autoImplicit false

namespace PNP.Volkov08MonotoneReachUpperAtlas

open PNP.Volkov08BlockHittingFamilyCore
  (BlockHittingFamily reachExactCircuit_spec reachLeCircuit_spec
    blockHittingFamily_statement2 statement2_negctrl_d_gt_l blockHittingFamily_statement3)
open PNP.Volkov08MonotoneReachDepthTheorem
  (blockHittingFamily_statement4 statement4_corollary
    volkov_theorem1_depth_ub volkov_theorem1_stConn_ub volkov_beats_savitch_concrete)
open PNP.Volkov08AffinePlaneExplicitCore
  (affine_plane_statement5 explicitPrime explicitPrime_spec explicitD explicitD_spec
    explicitAffineFamily explicitReachCircuit_spec explicitReachCircuit_depth_ub
    explicit_beats_savitch_concrete planeLineHitLang_in_BM_P planeLineHitLang_iff_mem
    explicitAffineThresholdCheckW_in_BM_P explicitAffineThresholdCheckW_iff
    emitAffineAndGateW_bmPolyTimeFn)
open PNP.MonotoneDepthConnectivityAtlas
  (STConnTightDepthPackage stConn_tight_depth_package
    MonotoneHierarchyWithSTConnPackage monotone_hierarchy_with_stConn_package)
open PNP.STConnMonotoneDepthLowerBound
  (stConn_monotone_formula_depth_lb stConn_monotone_circuit_depth_lb
    stConn_separates_mNC1_from_mNL)
open PNP.UniformRefutersUnconditionalIS12Atlas (four_barriers_peano_free_fence)

/-! ## Section 1: Executable `decide` Sanity Witnesses & Threshold Controls -/

/-- Exact kernel `decide` witness verifying `explicitD 2 = 2`, `explicitD 3 = 4`,
`explicitD 5 = 8`, and `explicitD 7 = 14`. -/
theorem explicitD_small_primes_witness :
    explicitD 2 = 2 ∧ explicitD 3 = 4 ∧ explicitD 5 = 8 ∧ explicitD 7 = 14 := by
  decide

/-- Exact kernel `decide` witness verifying the `K = 128` quadratic depth gap showing why the
explicit affine-plane circuit beats Savitch's `K * (K + 1)` bound at `n ≥ 2 ^ 128`. -/
theorem explicit_savitch_beat_128_witness :
    (128 + 5) + (3 * 128 / 4 + 5) * (128 + 2) + (128 / 4 + 3) * (128 / 2 + 4) <
      128 * (128 + 1) := by
  decide

/-- Exact kernel `decide` sanity check for `Statement 5` over `PL_3` (`q = 3`) at missing-point
counts `u = 0` (`|L| = 12`) and `u = 1` (`|L| = 7`). -/
theorem statement5_q3_arithmetic_witness :
    (0 + 3) * (3 * (3 + 1)) ≤ (3 + 1) * (3 ^ 2 - 0) ∧
    (1 + 3) * 7 ≤ (3 + 1) * (3 ^ 2 - 1) := by
  decide

/-- Re-exported explicit `Statement 2` negative control witnessing a valid `(4, 1, 4, 2, 3)`-family
where `d > l` makes any positive checkpoint count `1 ≤ k ≤ l / d` impossible. -/
theorem volkov08_statement2_negctrl : type_of% @statement2_negctrl_d_gt_l :=
  statement2_negctrl_d_gt_l

/-! ## Section 2: Unified Volkov08 & Tight `Θ(log² n)` Monotone Connectivity Package (Peano-Free) -/

/-- **Unified Peano-Free Volkov08 & `Θ(log² n)` Monotone Reachability Package:**
Bundles `Statements 1–5`, non-constructive `(1/2 + ε)(log₂ n)²` upper bounds (`Theorem 1`),
explicit `(7/8 + ε)(log₂ n)²` + `O(n³ log n)` affine-plane upper bounds, concrete Savitch beats,
`Type 0` clocked `InBM_P` / `BMPolyTimeFn` incidence and gate-emission witnesses, matched KW
`Ω(log² n)` monotone lower bounds, `mNC¹ ⊊ mNL`, and the Peano-free four-barrier fence. -/
structure Volkov08MonotoneReachUpperPackage : Prop where
  -- Statement 1: exact `Reach_{n, l}` and promise `Reach^p_{n, l}` matrix-squaring circuits.
  statement1_exact : type_of% @reachExactCircuit_spec
  statement1_promise : type_of% @reachLeCircuit_spec
  -- Statement 2: block hitting path checkpoint partition plus `d ≤ l` necessity negative control.
  statement2_partition : type_of% @blockHittingFamily_statement2
  statement2_negctrl : type_of% @statement2_negctrl_d_gt_l
  -- Statement 3: monotone circuit composition reduction in `Fin (s + 2)`.
  statement3_reduction : type_of% @blockHittingFamily_statement3
  -- Statement 4 & Corollary: probabilistic matrix counting existence of hitting families.
  statement4_matrix_counting : type_of% @blockHittingFamily_statement4
  statement4_corollary_bound : type_of% @statement4_corollary
  -- Theorem 1: `(1/2 + ε)(log₂ n)²` depth on `MonotoneCircuit` and `MonoFormula`, beating Savitch.
  theorem1_promise_depth_ub : type_of% @volkov_theorem1_depth_ub
  theorem1_stConn_depth_ub : type_of% @volkov_theorem1_stConn_ub
  theorem1_beats_savitch : type_of% @volkov_beats_savitch_concrete
  -- Statement 5 & explicit `(7/8 + ε)(log₂ n)²`, `O(n³ log n)` affine-plane construction.
  statement5_affine_plane : type_of% @affine_plane_statement5
  explicit_prime_bertrand : type_of% @explicitPrime_spec
  explicit_d_threshold : type_of% @explicitD_spec
  explicit_affine_family : ∀ (n : Nat) (_hn : 2 ≤ n),
    Nonempty (BlockHittingFamily n (explicitPrime n * (explicitPrime n + 1)) (explicitPrime n) n
      (explicitD (explicitPrime n)))
  explicit_circuit_spec : type_of% @explicitReachCircuit_spec
  explicit_seven_eighths_ub : type_of% @explicitReachCircuit_depth_ub
  explicit_beats_savitch : type_of% @explicit_beats_savitch_concrete
  -- Clocked `Type 0` `InBM_P` / `BMPolyTimeFn` incidence, threshold, and gate-emission witnesses.
  clocked_plane_line_hit_in_bm_p : type_of% @planeLineHitLang_in_BM_P
  clocked_plane_line_hit_iff : type_of% @planeLineHitLang_iff_mem
  clocked_threshold_check_in_bm_p : type_of% @explicitAffineThresholdCheckW_in_BM_P
  clocked_threshold_check_iff : type_of% @explicitAffineThresholdCheckW_iff
  clocked_gate_emit_bm_poly : type_of% @emitAffineAndGateW_bmPolyTimeFn
  -- Matched unconditional `Θ(log² N)` monotone lower bounds, hierarchy, and four-barrier fence.
  stConn_tight_depth : STConnTightDepthPackage
  monotone_hierarchy : MonotoneHierarchyWithSTConnPackage
  classical_four_barriers : type_of% @four_barriers_peano_free_fence

/-- **Master Peano-Free Volkov08 Theorem (`volkov08_peano_free_master_atlas`):**
All components of `Volkov08MonotoneReachUpperPackage` hold unconditionally with zero direct Mathlib
imports and zero `Peano` consistency assumptions. -/
theorem volkov08_peano_free_master_atlas : Volkov08MonotoneReachUpperPackage where
  statement1_exact := @reachExactCircuit_spec
  statement1_promise := @reachLeCircuit_spec
  statement2_partition := @blockHittingFamily_statement2
  statement2_negctrl := statement2_negctrl_d_gt_l
  statement3_reduction := @blockHittingFamily_statement3
  statement4_matrix_counting := @blockHittingFamily_statement4
  statement4_corollary_bound := @statement4_corollary
  theorem1_promise_depth_ub := @volkov_theorem1_depth_ub
  theorem1_stConn_depth_ub := @volkov_theorem1_stConn_ub
  theorem1_beats_savitch := @volkov_beats_savitch_concrete
  statement5_affine_plane := @affine_plane_statement5
  explicit_prime_bertrand := @explicitPrime_spec
  explicit_d_threshold := @explicitD_spec
  explicit_affine_family := fun n hn => ⟨explicitAffineFamily n hn⟩
  explicit_circuit_spec := @explicitReachCircuit_spec
  explicit_seven_eighths_ub := @explicitReachCircuit_depth_ub
  explicit_beats_savitch := @explicit_beats_savitch_concrete
  clocked_plane_line_hit_in_bm_p := planeLineHitLang_in_BM_P
  clocked_plane_line_hit_iff := @planeLineHitLang_iff_mem
  clocked_threshold_check_in_bm_p := explicitAffineThresholdCheckW_in_BM_P
  clocked_threshold_check_iff := @explicitAffineThresholdCheckW_iff
  clocked_gate_emit_bm_poly := emitAffineAndGateW_bmPolyTimeFn
  stConn_tight_depth := stConn_tight_depth_package
  monotone_hierarchy := monotone_hierarchy_with_stConn_package
  classical_four_barriers := four_barriers_peano_free_fence

/-- **Tight `Θ(log² n)` Directed `s-t` Connectivity Envelope (`volkov08_tight_theta_log_sq_envelope`):**
Unites Volkov's `(1/2 + ε)(log₂ n)²` upper bound, the explicit `(7/8 + ε)(log₂ n)²` and `O(n³ log n)`
affine-plane circuit, both concrete Savitch improvements (`n ≥ 2 ^ 256` and `n ≥ 2 ^ 128`), the
unconditional Karchmer–Wigderson `Ω(log² n)` depth lower bound (`n ≥ 2 ^ 47`), and the
unconditional `mNC¹ ⊊ mNL` separation in a single Peano-free theorem. -/
theorem volkov08_tight_theta_log_sq_envelope :
    (type_of% @volkov_theorem1_stConn_ub) ∧
    (type_of% @explicitReachCircuit_depth_ub) ∧
    (type_of% @volkov_beats_savitch_concrete) ∧
    (type_of% @explicit_beats_savitch_concrete) ∧
    (type_of% @stConn_monotone_formula_depth_lb) ∧
    (type_of% @stConn_monotone_circuit_depth_lb) ∧
    (type_of% @stConn_separates_mNC1_from_mNL) :=
  ⟨@volkov_theorem1_stConn_ub,
   @explicitReachCircuit_depth_ub,
   @volkov_beats_savitch_concrete,
   @explicit_beats_savitch_concrete,
   @stConn_monotone_formula_depth_lb,
   @stConn_monotone_circuit_depth_lb,
   stConn_separates_mNC1_from_mNL⟩

/-! ## Section 3: Strictly Isolated Peano-Conditional Grand Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
The **sole** declaration across all four Volkov08 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`volkov08_peano_free_master_atlas`, `volkov08_tight_theta_log_sq_envelope`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and classical `PA`/`S¹₂` circuit-lower-bound provability neutral. -/
theorem volkov08_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @volkov08_peano_free_master_atlas) ∧
    (type_of% @volkov08_tight_theta_log_sq_envelope) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨volkov08_peano_free_master_atlas,
   volkov08_tight_theta_log_sq_envelope,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Volkov08MonotoneReachUpperAtlas
