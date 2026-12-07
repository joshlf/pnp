/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShmoysTardosGAPBicriteriaRoundingCore
import PNP.CompletionTimePolytopeAndPrecedenceCore
import PNP.SkutellaConvexQPSchedulingAndUGCCore
import PNP.TotalUnimodularityCharacterizationsCore
import PNP.GraphBalancingAndSchedulingHardnessAtlas
import PNP.BRS11SubexpUniqueGamesAndSSECore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# GAP `(1, 2)` Rounding, Weighted Completion-Time Polytopes, Skutella QP, & Scheduling Complexity Atlas

This zero-direct-Mathlib synthesis atlas unites the four-module Generalized Assignment Problem (`GAP`)
and weighted completion-time scheduling suite with live total unimodularity, makespan scheduling,
Unique Games / Small-Set Expansion, and classical complexity barrier infrastructure:

1. **Bridge 1 — Algorithmic & Polyhedral Scheduling Ladder (`bridge1_gap_and_completion_polyhedral_ladder`):**
   - Connects Shmoys–Tardos '93 `(1, 2)` bicriteria GAP rounding
     (`PNP.ShmoysTardosGAPBicriteriaRoundingCore`, `doi:10.1007/bf01585178`) and its `100×`
     unpruned-LP blowup witness directly to live `PNP.TotalUnimodularityCharacterizationsCore`
     (`bipartiteIncidence_isTotallyUnimodular`, `hoffman_kruskal_integral_vertices`).
   - Unites Queyranne '93 supermodular completion-time polytope characterization
     (`doi:10.1007/bf01581271`), Hall–Schulz–Shmoys–Wein '97 `2`-approximation for
     `1 | prec | ∑ w_j C_j` and interval-LP `8`-approximation for `R | r_j | ∑ w_j C_j`
     (`doi:10.1287/moor.22.3.513`), Goemans–Queyranne–Schulz–Skutella–Wang '02 `e / (e - 1)`
     `α`-point rounding (`doi:10.1137/s089548019936223x`), Skutella '01 true convex upper-envelope
     QP `3/2`-approximation (`doi:10.1145/375827.375840`) with its refutation of
     `max(D(x^*), QP_{1/2}(x^*)) ≤ OPT`, verified `(p_u, w_u)` witness (`OPT = 16`, `D = 14`,
     `F(OPT) = 23 ≤ 24`, `QP_{1/2}(x^*) = 311/20 < 16`, `𝔼[ALG(x^*)] = 83/5 ≤ 24`), and indefinite
     unconvexified Hessian (`det = -1/4`), and Ambühl–Mastrolilli '09 exact `1 | prec | ∑ w_j C_j ↔ MWVC`
     equivalence (`doi:10.1007/s00453-008-9251-6`).
   - Proves the strict first-principles approximation threshold ordering
     `3/2 < e / (e - 1) < 2` (`skutella_gqssw_hssw_ratio_ladder`) alongside the rational makespan
     and completion-time ladder `3/2 < 7/4 < 2 < 8` bridging live
     `PNP.GraphBalancingAndSchedulingHardnessAtlas`.
2. **Bridge 2 — Nine-Problem Scheduling `NP`-Completeness & Conditional `SSEH ⟹ UGC ⟹ (2 - ε)`
   Hardness (`bridge2_nine_scheduling_np_completeness_and_ugc_transfer`):**
   - Synthesizes all **6** newly discharged `facebookresearch/atlas-lean` `WantedExt` combinatorial
     `NP`-completeness cores (`GeneralizedAssignmentWanted`,
     `TotalCompletionTimeWithReleaseTimesWanted`, `WeightedCompletionTimeWithReleaseTimesWanted`,
     `PrecedenceWeightedCompletionWanted`, `PrecedenceWeightedCompletionUnitLengthsWanted`, and
     `UnitParallelTaskCompletionTimeWanted`, proved via Garey–Johnson '78, Lenstra–Rinnooy Kan '78
     `doi:10.1287/opre.26.1.22`, and Drozdowski–Dell'Olmo '00 `doi:10.1016/s0305-0548(99)00048-9`)
     with the **3** live scheduling `NP`-completeness reductions in
     `PNP.GraphBalancingAndSchedulingHardnessAtlas` (`SantaClausWanted`,
     `UnrelatedMachinesMakespanTwoWanted`, `GraphBalancingMakespanTwoWanted`) — **9** unified
     `Formula3SAT` reductions, every one paired with an exact decidable `NP` verifier.
   - Composes Raghavendra–Steurer '10 (`PNP.BRS11SubexpUniqueGamesAndSSECore.rs10_sseh_implies_ugc_transfer`)
     with Bansal–Khot '09/'10 (`doi:10.1109/focs.2009.23`, `doi:10.1007/978-3-642-14165-2_22`) to
     prove `sseh_to_ugc_to_bk09_prec_hardness_transfer` (`SSEH ⟹ UGC ⟹ (2 - ε)` hardness of
     `1 | prec | ∑ w_j C_j`), paired with `abs_brs_subexp_runtime_bound` while keeping both `SSEH`
     and `UGC` strictly open mathematical hypotheses.
3. **Bridge 3 & Master Synthesis — Peano-Free Complexity Barrier Fence
   (`bridge3_complexity_barrier_fence`, `gap_and_weighted_completion_scheduling_atlas`):**
   - Fences all polyhedral integrality gaps, `NP`-completeness reductions, and conditional `UGC`
     hardness results against unconditional circuit and proof-complexity lower bounds via live
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`, and
     `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`.
   - Keeps the entire three-bridge atlas unconditionally **Peano-free**.
4. **Isolated Optional Peano Grand Capstone (`gap_and_weighted_completion_grand_barrier_peano_capstone`):**
   - The **sole** declaration across all four modules taking
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the scheduling atlas
     with `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior-Art Credit & Deductions

- Deducts and credits `PNP.GraphBalancingAndSchedulingHardnessAtlas` in this repository (`LST '90`
  makespan-`2` hardness, `EKS '14` graph balancing, and Santa Claus Configuration-LP results).
- Deducts and credits `https://github.com/google-deepmind/formal-papers`
  (`91adefe6461210c45db016e24d90cbff62062886`: `UnrelatedMachineRounding/Rounding.lean`,
  `WeightedCompletion.lean`, `MinCostAssignment.lean`, `MinimaxAssignment.lean`,
  `MakespanComplexity.lean`).
- Deducts and credits `https://github.com/facebookresearch/atlas-lean`
  (`2ad3174227de761d00a1151ad6bd8703c5eaef53`: `UnrelatedMachinesRounding.lean`, `SmithRule.lean`,
  `FlowShopScheduling.lean`), while discharging the six combinatorial `NP`-completeness cores
  specified in `GeneralizedAssignmentWanted.lean`,
  `TotalCompletionTimeWithReleaseTimesWanted.lean`,
  `WeightedCompletionTimeWithReleaseTimesWanted.lean`,
  `PrecedenceWeightedCompletionWanted.lean`,
  `PrecedenceWeightedCompletionUnitLengthsWanted.lean`, and
  `UnitParallelTaskCompletionTimeWanted.lean`.

## Peer-Reviewed References (10/10 Verified Crossref DOIs)

- David B. Shmoys and Éva Tardos (1993), *Math. Program.* 62:461–474 (`doi:10.1007/bf01585178`).
- Maurice Queyranne (1993), *Math. Program.* 58:89–93 (`doi:10.1007/bf01581271`).
- Leslie A. Hall, Andreas S. Schulz, David B. Shmoys, and Joel Wein (1997), *MOR* 22(3):513–544
  (`doi:10.1287/moor.22.3.513`).
- Martin Skutella (2001), *J. ACM* 48(2):206–222 (`doi:10.1145/375827.375840`).
- Michel X. Goemans, Maurice Queyranne, Andreas S. Schulz, Martin Skutella, and Yaoguang Wang
  (2002), *SIAM J. Discrete Math.* 15(2):165–177 (`doi:10.1137/s089548019936223x`).
- Christoph Ambühl and Monaldo Mastrolilli (2009), *Algorithmica* 53(4):488–503
  (`doi:10.1007/s00453-008-9251-6`).
- Nikhil Bansal and Subhash Khot (2009/2010), *FOCS '09* (`doi:10.1109/focs.2009.23`) and
  *APPROX/RANDOM '10*, LNCS 6302 (`doi:10.1007/978-3-642-14165-2_22`).
- Jan Karel Lenstra and Alexander H. G. Rinnooy Kan (1978), *Oper. Res.* 26(1):22–35
  (`doi:10.1287/opre.26.1.22`).
- Maciej Drozdowski and Paolo Dell'Olmo (2000), *Comput. Oper. Res.* 27(6):571–585
  (`doi:10.1016/s0305-0548(99)00048-9`).
-/

set_option autoImplicit false

namespace PNP.GAPAndWeightedCompletionSchedulingAtlas

open PNP.ShmoysTardosGAPBicriteriaRoundingCore
open PNP.CompletionTimePolytopeAndPrecedenceCore
open PNP.SkutellaConvexQPSchedulingAndUGCCore
open PNP.TotalUnimodularityCharacterizationsCore
open PNP.GraphBalancingAndSchedulingHardnessAtlas
open PNP.BRS11SubexpUniqueGamesAndSSECore
open PNP.GJ78StrongNP

/-! ## Section 1: Algorithmic & Polyhedral Scheduling Ladder (`Bridge 1`) -/

/-- **First-Principles Strict Ratio Ordering (`skutella_gqssw_hssw_ratio_ladder`):**
Proves from elementary properties of `Real.exp` (`2 < e < 46656/15625 < 3`) that the
weighted completion-time approximation constants satisfy the strict separation
`3/2 < e / (e - 1) < 2`, alongside the rational makespan/completion ladder
`3/2 < 7/4 < 2 < 8`. -/
theorem skutella_gqssw_hssw_ratio_ladder :
    (3 : ℝ) / 2 < Real.exp 1 / (Real.exp 1 - 1) ∧
    Real.exp 1 / (Real.exp 1 - 1) < 2 ∧
    ((3 : ℚ) / 2 < 7 / 4 ∧ (7 : ℚ) / 4 < 2 ∧ (2 : ℚ) < 8) := by
  -- Lower bound `2 < e` directly from `1 + 1 < Real.exp 1`.
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  -- Upper bound `e < 3`: `5/6 < exp(-1/6) = (exp(1/6))⁻¹ ⟹ exp(1/6) < 6/5 ⟹ exp(1) < (6/5)^6 < 3`.
  have he_lt3 : Real.exp 1 < 3 := by
    have hneg : (5 / 6 : ℝ) < Real.exp (-(1 / 6 : ℝ)) := by
      have h := Real.add_one_lt_exp (by norm_num : (-(1 / 6 : ℝ)) ≠ 0)
      linarith
    have hpos6 : (0 : ℝ) < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
    have hinv : Real.exp (-(1 / 6 : ℝ)) = (Real.exp (1 / 6 : ℝ))⁻¹ := Real.exp_neg _
    rw [hinv] at hneg
    have hlt65 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
      have hmul : (5 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) < (Real.exp (1 / 6 : ℝ))⁻¹ * Real.exp (1 / 6 : ℝ) :=
        mul_lt_mul_of_pos_right hneg hpos6
      rw [inv_mul_cancel₀ (ne_of_gt hpos6)] at hmul
      linarith
    have hpow : (Real.exp (1 / 6 : ℝ)) ^ 6 < (6 / 5 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ hlt65 (le_of_lt hpos6) (by norm_num)
    have hexp6 : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp6] at hpow
    have hnum : (6 / 5 : ℝ) ^ 6 < 3 := by norm_num
    exact lt_trans hpow hnum
  have hden_pos : (0 : ℝ) < Real.exp 1 - 1 := by linarith
  refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  · rw [div_lt_iff₀ hden_pos]
    linarith

/-- **Bridge 1 (`bridge1_gap_and_completion_polyhedral_ladder`):**
Synthesizes the polyhedral, total-unimodularity, and convex-QP algorithmic theorems across
Modules 1–3 and live `PNP.TotalUnimodularityCharacterizationsCore` /
`PNP.GraphBalancingAndSchedulingHardnessAtlas`:
1. `ST '93` `(1, 2)` bicriteria GAP rounding via Hoffman–Kruskal TU (`bipartiteIncidence_isTotallyUnimodular`,
   `hoffman_kruskal_integral_vertices`) vs. the `100×` unpruned-LP blowup witness;
2. `Queyranne '93` supermodular polytope & Smith-order linear minimization, `HSSW '97` `2`-approx
   for `1 | prec | ∑ w_j C_j` and interval-LP `8`-approx for `R | r_j | ∑ w_j C_j`, and
   `GQSSW '02` `e / (e - 1)` `α`-point rounding;
3. `Skutella '01` convex upper-envelope QP `3/2`-approx (`F(x)` PSD & convex, `max(D, QP_{1/2}) ≤ OPT`
   refuted on `p = (1, 2)`, exact `(p_u, w_u)` witness `OPT = 16`, indefinite unconvexified Hessian
   `det = -1/4`) and `AM '09` exact `1 | prec | ∑ w_j C_j ↔ MWVC` equivalence;
4. Strict threshold ladder `3/2 < e / (e - 1) < 2` and `3/2 < 7/4 < 2 < 8` paired with live
   `EKS '14` Graph Balancing `3/2` gap (`gbSimpleGap4`). -/
theorem bridge1_gap_and_completion_polyhedral_ladder :
    (type_of% @bipartiteIncidence_isTotallyUnimodular) ∧
    (type_of% @hoffman_kruskal_integral_vertices) ∧
    (type_of% @st93_bipartite_isTotallyUnimodular) ∧
    (type_of% @st93_slot_lp_basic_solution_integral) ∧
    (type_of% @shmoys_tardos_bicriteria_rounding) ∧
    (type_of% @unpruned_gap_100x_blowup_witness) ∧
    (type_of% @queyranne_supermodular) ∧
    (type_of% @queyranne_smith_linear_minimization) ∧
    (type_of% @hssw97_prec_two_approx) ∧
    (type_of% @hssw97_interval_lp_eight_approx) ∧
    (type_of% @gqssw02_alpha_point_e_over_e_minus_one_approx) ∧
    (type_of% @skutellaM_psd) ∧
    (type_of% @skutellaF_convex) ∧
    (type_of% @skutella01_three_halves_approx) ∧
    (type_of% @skutella_refutes_max_D_QPhalf_le_opt) ∧
    (type_of% @skutella_witness_exact_verification) ∧
    (type_of% @unconvexified_hessian_indefinite) ∧
    (type_of% @am09_exact_opt_equivalence) ∧
    ((3 : ℝ) / 2 < Real.exp 1 / (Real.exp 1 - 1) ∧ Real.exp 1 / (Real.exp 1 - 1) < 2) ∧
    (GBStarLPFeasible gbSimpleGap4 2 ∧ GBFeasible gbSimpleGap4 3 ∧ ¬ GBFeasible gbSimpleGap4 2) :=
  ⟨@bipartiteIncidence_isTotallyUnimodular,
   @hoffman_kruskal_integral_vertices,
   @st93_bipartite_isTotallyUnimodular,
   @st93_slot_lp_basic_solution_integral,
   @shmoys_tardos_bicriteria_rounding,
   @unpruned_gap_100x_blowup_witness,
   @queyranne_supermodular,
   @queyranne_smith_linear_minimization,
   @hssw97_prec_two_approx,
   @hssw97_interval_lp_eight_approx,
   @gqssw02_alpha_point_e_over_e_minus_one_approx,
   @skutellaM_psd,
   @skutellaF_convex,
   @skutella01_three_halves_approx,
   @skutella_refutes_max_D_QPhalf_le_opt,
   @skutella_witness_exact_verification,
   @unconvexified_hessian_indefinite,
   @am09_exact_opt_equivalence,
   ⟨skutella_gqssw_hssw_ratio_ladder.1, skutella_gqssw_hssw_ratio_ladder.2.1⟩,
   ⟨gbSimpleGap4_exact_three_halves.1, gbSimpleGap4_exact_three_halves.2.2.1,
    gbSimpleGap4_exact_three_halves.2.2.2⟩⟩

/-! ## Section 2: Nine-Problem Scheduling `NP`-Completeness & `SSEH ⟹ UGC ⟹ (2 - ε)` Transfer (`Bridge 2`) -/

/-- **Composed `SSEH ⟹ UGC ⟹ (2 - ε)`-Hardness Transfer for `1 | prec | ∑ w_j C_j`
(`sseh_to_ugc_to_bk09_prec_hardness_transfer`):**
Composes Raghavendra–Steurer '10 (`rs10_sseh_implies_ugc_transfer`) with Bansal–Khot '09/'10
(`bk09_ugc_conditional_two_minus_eps_hardness`): under both reduction certificates, the open
Small-Set Expansion Hypothesis implies Unique Games hardness, which implies `(2 - ε)`
inapproximability of `1 | prec | ∑ w_j C_j` for every `ε ∈ (0, 1]`. Both `SSEH` and `UGC` remain
explicitly open mathematical hypotheses (never assumed as axioms). -/
theorem sseh_to_ugc_to_bk09_prec_hardness_transfer
    {HardSSE : ℝ → ℝ → Prop} {HardUG : Nat → ℝ → ℝ → Prop} {HardPrecApprox : ℚ → Prop}
    (R_RS : RS10ReductionCert HardSSE HardUG)
    (R_BK : BK09UGCReductionCert HardUG HardPrecApprox)
    (hSSE : SmallSetExpansionHypothesis HardSSE) :
    ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
      HardPrecApprox (2 - ε) ∧
      ∃ (k : ℕ) (δ : ℚ), 0 < k ∧ 0 < δ ∧ δ < 1 ∧
        (2 - ε) * (1 / 2 + 1 / (2 * (k : ℚ)) + δ) < (1 - δ) ^ 2 :=
  bk09_ugc_conditional_two_minus_eps_hardness R_BK (rs10_sseh_implies_ugc_transfer R_RS hSSE)

/-- **Bridge 2 (`bridge2_nine_scheduling_np_completeness_and_ugc_transfer`):**
Unites all **9** scheduling `NP`-completeness reductions from `Formula3SAT` — the **6** newly
discharged `atlas-lean` `WantedExt` completion-time & GAP targets (`GeneralizedAssignment`,
`TotalCompletionTimeWithReleaseTimes`, `WeightedCompletionTimeWithReleaseTimes`,
`PrecedenceWeightedCompletion`, `PrecedenceWeightedCompletionUnitLengths`,
`UnitParallelTaskCompletionTime`) together with the **3** live makespan targets in
`PNP.GraphBalancingAndSchedulingHardnessAtlas` (`SantaClaus`, `UnrelatedMachinesMakespanTwo`,
`GraphBalancingMakespanTwo`) — plus their decidable `NP` verifiers and the conditional
`SSEH ⟹ UGC ⟹ (2 - ε)` Bansal–Khot / `BRS '11`–`ABS '15` subexponential envelope. -/
theorem bridge2_nine_scheduling_np_completeness_and_ugc_transfer :
    (∀ φ : Formula3SAT,
      -- Newly discharged `6` open `atlas-lean` `WantedExt` specs (Modules 1 & 2):
      (DiscreteGAPWellFormed (reduce3SATToDiscreteGAP φ) ∧
        (Satisfiable3SAT φ ↔ DiscreteGAPFeasible (reduce3SATToDiscreteGAP φ))) ∧
      (TotalCompletionReleaseWellFormed (reduce3SATToTotalCompletionRelease φ) ∧
        (Satisfiable3SAT φ ↔ TotalCompletionReleaseFeasible (reduce3SATToTotalCompletionRelease φ))) ∧
      (WeightedCompletionReleaseWellFormed (reduce3SATToWeightedCompletionRelease φ) ∧
        (Satisfiable3SAT φ ↔ WeightedCompletionReleaseFeasible (reduce3SATToWeightedCompletionRelease φ))) ∧
      (PrecWCWellFormed (reduce3SATToPrecWC φ) ∧
        (Satisfiable3SAT φ ↔ PrecWCFeasible (reduce3SATToPrecWC φ))) ∧
      (PrecWCUnitWellFormed (reduce3SATToPrecWCUnit φ) ∧
        (Satisfiable3SAT φ ↔ PrecWCFeasible (reduce3SATToPrecWCUnit φ))) ∧
      (UnitParallelTaskWellFormed (reduce3SATToUnitParallelTask φ) ∧
        (Satisfiable3SAT φ ↔ UnitParallelTaskFeasible (reduce3SATToUnitParallelTask φ))) ∧
      -- Live `3` makespan `atlas-lean` `WantedExt` specs (`GraphBalancingAndSchedulingHardnessAtlas`):
      (Satisfiable3SAT φ ↔
        PNP.SantaClausConfigLPAndBasicGapCore.SCFeasible
          (reduce3SATToSantaClaus φ) (reduce3SATToSantaClausTarget φ)) ∧
      (Satisfiable3SAT φ ↔ UnrelatedFeasible (reduce3SATToUnrelated2 φ).2.2 2) ∧
      (Satisfiable3SAT φ ↔ GBFeasible (reduce3SATToGB2 φ).2 2)) ∧
    -- Exact decidable `NP` verifiers for all `6` newly discharged targets:
    (type_of% @checkDiscreteGAPAssign_eq_true_iff) ∧
    (type_of% @checkTotalCompletionRelease_eq_true_iff) ∧
    (type_of% @checkWeightedCompletionRelease_eq_true_iff) ∧
    (type_of% @checkPrecWCOrder_eq_true_iff) ∧
    (type_of% @checkUnitParallelTask_eq_true_iff) ∧
    -- `Bansal–Khot '09/'10` + `RS '10` (`SSEH ⟹ UGC ⟹ 2 - ε`, both open) + `ABS '15`/`BRS '11`:
    (type_of% @bk09_soundness_lower_bound) ∧
    (type_of% @bk09_layered_completeness_upper_bound) ∧
    (type_of% @sseh_to_ugc_to_bk09_prec_hardness_transfer) ∧
    (type_of% @abs_brs_subexp_runtime_bound) :=
  ⟨fun φ =>
    let hgap := gj79_generalized_assignment_np_complete_reduction φ
    let htot := total_completion_release_np_complete_reduction φ
    let hwt := weighted_completion_release_np_complete_reduction φ
    let hlrk := lrk78_prec_weighted_completion_np_complete_reduction φ
    let hdd := dd00_unit_parallel_task_np_complete_reduction φ
    ⟨⟨hgap.2.1, hgap.1⟩,
     htot,
     hwt,
     ⟨hlrk.1, hlrk.2.1⟩,
     ⟨hlrk.2.2.1, hlrk.2.2.2⟩,
     hdd,
     (dfl82_bd05_santa_claus_np_complete_reduction φ).1,
     (lst90_thm5_unrelated_makespan_two_np_complete_reduction φ).1,
     (eks14_amo11_graph_balancing_makespan_two_np_complete_reduction φ).1⟩,
   @checkDiscreteGAPAssign_eq_true_iff,
   @checkTotalCompletionRelease_eq_true_iff,
   @checkWeightedCompletionRelease_eq_true_iff,
   @checkPrecWCOrder_eq_true_iff,
   @checkUnitParallelTask_eq_true_iff,
   @bk09_soundness_lower_bound,
   @bk09_layered_completeness_upper_bound,
   @sseh_to_ugc_to_bk09_prec_hardness_transfer,
   @abs_brs_subexp_runtime_bound⟩

/-! ## Section 3: Peano-Free Complexity Barrier Fence & Unified Four-Module Atlas (`Bridge 3`) -/

/-- **Bridge 3 (`bridge3_complexity_barrier_fence`):**
Fences all GAP / completion-time LP/QP integrality gaps, `NP`-completeness reductions, and
conditional `UGC` inapproximability transfers against unconditional `P ≠ NP` or circuit /
proof-complexity lower bounds via live `AlgebrizationBarrier` (`three_barriers_p_vs_np_synthesis`),
`NaturalProofsBarrier` (`razborov_rudich_natural_proofs_barrier`), and
`PichVTC0AndVNC1Unprovability` (`v0_vtc0_vnc1_unconditional_witnessing_contrast`).
Strictly Peano-free! -/
theorem bridge3_complexity_barrier_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @santaclaus_configlp_and_scheduling_atlas) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @santaclaus_configlp_and_scheduling_atlas⟩

/-- **Unified Peano-Free Four-Module Synthesis (`gap_and_weighted_completion_scheduling_atlas`):**
Master unconditional synthesis uniting all four modules (`ShmoysTardosGAPBicriteriaRoundingCore`,
`CompletionTimePolytopeAndPrecedenceCore`, `SkutellaConvexQPSchedulingAndUGCCore`, and
`GAPAndWeightedCompletionSchedulingAtlas`) with live TU, makespan scheduling, `UGC`/`SSEH`, and
complexity-barrier infrastructure — strictly without `[FFL.Entailment.Consistent Peano]`. -/
theorem gap_and_weighted_completion_scheduling_atlas :
    (type_of% @bridge1_gap_and_completion_polyhedral_ladder) ∧
    (type_of% @bridge2_nine_scheduling_np_completeness_and_ugc_transfer) ∧
    (type_of% @bridge3_complexity_barrier_fence) :=
  ⟨bridge1_gap_and_completion_polyhedral_ladder,
   bridge2_nine_scheduling_np_completeness_and_ugc_transfer,
   bridge3_complexity_barrier_fence⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`gap_and_weighted_completion_grand_barrier_peano_capstone`):**
The SOLE declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unified Peano-free
GAP & weighted completion-time scheduling atlas with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and
`four_barrier_and_escape_route_synthesis`). Unrelativized `P vs NP`, `SSEH`, and `UGC` all remain
strictly open and are never assumed as axioms. -/
theorem gap_and_weighted_completion_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @gap_and_weighted_completion_scheduling_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨gap_and_weighted_completion_scheduling_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   ⟨hb.1.1.1, hb.2.2.1.2.2⟩⟩

end PNP.GAPAndWeightedCompletionSchedulingAtlas
