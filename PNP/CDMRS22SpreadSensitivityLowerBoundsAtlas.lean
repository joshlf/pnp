/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CDMRS22BlockNumberAndSubcubeCoverCore
import PNP.CDMRS22DecisionTreeSizeSimulationTheorem
import PNP.CDMRS22ANDDecisionTreeSimulationTheorem
import PNP.MonotoneDTLearningOS07Atlas
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Randomized vs. Deterministic Decision Tree Size & Sensitivity Lower Bounds (`CDMRS '22`)

This unified atlas packages the complete zero-black-box formalization of Arkadev Chattopadhyay,
Yogesh Dahiya, Nikhil S. Mande, Jaikumar Radhakrishnan, and Swagato Sanyal,
*"Randomized versus Deterministic Decision Tree Size"*, *ECCC* TR22-185
(`https://eccc.weizmann.ac.il/report/2022/185/`) and *STOC '23*
(`https://doi.org/10.1145/3564246.3585199`), imports zero `Mathlib` modules directly (`PNP.*` only),
bridges the formalization to published complexity-theoretic foundations (`OS07`, `KLMY21`, `HL25`)
and explicit `Type 0` clocked `BinaryMachine` witnesses, preserves Peano-free unconditional barriers,
and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Unified `CDMRS22` Theorem Atlas (`CDMRS22SpreadSensitivityPackage`):**
   - Bundles `Proposition 2.8`, inline Ehrenfeucht–Haussler `Theorem 2.9`, `Lemma 2.10`,
     `Proposition 2.11`, repaired `[CDMRS22-E3]` `Lemmas 3.2–3.3`, `41`-run amplification,
     `Theorem 3.1`, monotone `Theorem 3.4`, repaired `[CDMRS22-E2]`/`[CDMRS22-E4]` `(∧, ∨)`-DT
     simulation (`Lemmas 4.2–4.4`, `Theorem 4.1`), KLMY '21 `Claim 2.12`, `Eq. (4)`, Yao-free
     `Lemma 4.6`, `Lemma 4.7`, `Theorem 4.5` (`D^{∧-dt} ≤ O(R^{∧-dt}³ · log⁴ n)`), `Theorem 1.4`,
     and Appendix A.3 spread-sensitivity lower bounds (`Prop C.1`, unpolarized & directional
     `Theorem A.7`, `Theorem A.9`, `Corollary A.10` for `Maj_n`, and `Theorem A.11` for `Eq_n`).
2. **Section 2 — Literature Bridges (`OS07`, `KLMY21`, `HL25`):**
   - `MonotoneDTLearningOS07Atlas`: links `DecTree ≃ QueryDT` and Fourier total-influence /
     learning bounds with CDMRS '22 `Theorem 3.4` (`IsMonotone ↔ IsMonotoneBool`).
   - `KLMY21ANDLogRankAndLiftingTheorem`: links `[CDMRS22-E1]` anchor
     `klmy21_lemma_4_6_zeroDT_le_fmbs_log`, `Theorem 1.2`, `Theorem 1.3`, and `Claim 2.15` with
     `lem_4_7_dZeroDT_le_fhsc_log`, `thm_4_5_anddt_det_le_cube_rand`, and `thm_1_4_anddt_char`.
   - `HL25DecisionTreeAndSmallBiasBarrier`: links Hoza–Lv decision-tree & subcube-partition PRG
     fooling (`Theorems 1.5` & `5.3`) directly to `queryDTToSubcubePartition` and `Theorem 3.1`.
3. **Section 3 — `Type 0` Clocked `BinaryMachine` Witnesses & Peano-Free Barriers:**
   - Constructs constructive clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders
     for `eq2PairBitWord` (`Eq_1`) and `maj3BitWord` (`Maj_3`), verifies exact kernel-checked
     agreement with `eqBool (n := 1)` and `majBool (n := 3)`, and connects to
     `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis` plus all four Peano-free barriers
     (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`).
4. **Section 4 — Isolated Peano-Consistent Capstone (`cdmrs22_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem in this formalization assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.CDMRS22SpreadSensitivityLowerBoundsAtlas

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves HasDTDepth HasCCCost)
open PNP.CDMRS22BlockNumberAndSubcubeCoverCore
open PNP.CDMRS22DecisionTreeSizeSimulationTheorem
open PNP.CDMRS22ANDDecisionTreeSimulationTheorem

/-! ## Section 1: Unified CDMRS '22 Package & Atlas Capstone -/

/-- Complete formalized package of CDMRS '22 (`§§2–4` & Appendix `A.3`) simulation theorems,
block-number bounds, AND/`(∧, ∨)`-DT characterizations, and spread-sensitivity lower bounds. -/
structure CDMRS22SpreadSensitivityPackage : Prop where
  -- Proposition 2.8: `N(f) ≤ DSize^{dt}(f)`.
  prop_2_8_coverNum_le_dSizeDT :
    type_of% @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.prop_2_8_coverNum_le_dSizeDT
  -- Inline Ehrenfeucht–Haussler (1989) Theorem 2.9.
  thm_2_9_ehrenfeucht_haussler :
    type_of% @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.thm_2_9_ehrenfeucht_haussler
  -- Lemma 2.10: trace hitting probabilities for sensitive blocks under repeated randomized DTs.
  lem_2_10_sens_hit :
    type_of% @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.lem_2_10
  -- Proposition 2.11: certificate characterization via minimal sensitive blocks.
  prop_2_11_cert_char :
    type_of% @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.prop_2_11_cert_iff_hits_minSensBlocks
  -- Repaired Lemma 3.2 (`[CDMRS22-E3]`): `#bs(f) ≤ 2 · S ^ (2 ⌈log₂(max 1 n)⌉ + 2)`.
  lem_3_2_blockNumber_le :
    type_of% @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.lem_3_2_blockNumber_le
  -- Repaired Lemma 3.3 (`[CDMRS22-E3]`): constant guard + `N(f) ≤ n · S ^ (2 ⌈log₂ #bs(f)⌉ + 2)`.
  lem_3_3_coverNum_le :
    type_of% @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.lem_3_3_coverNum_le
  -- `41`-run exponential amplification: `RSize^{dt}_{1/10}(f) ≤ RSize^{dt}_{1/3}(f) ^ 41`.
  rSizeDT_amplification :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.rSizeDT_one_tenth_le_pow
  -- Theorem 3.1: `log₂ N(f) = O(log² RSize · log n)` and `log₂ DSize = O(log⁴ RSize · log³ n)`.
  thm_3_1_dt_size_sim :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_3_1_coverNum_and_dSizeDT
  -- Theorem 3.4: monotone improvement `log₂ DSize = O(log² RSize · log³ n)`.
  thm_3_4_monotone_dt_size :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_3_4_monotone_dt_size
  -- Repaired Lemma 4.3 (`[CDMRS22-E2]`): centroid balancing `D^{(∧,∨)-dt} ≤ 3 ⌈log₂ L⌉`.
  lem_4_3_centroid_andOr :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.lem_4_3_dt_to_andOrDT
  -- Repaired Lemma 4.4 (`[CDMRS22-E4]`): `d_eff = min d n` `(∧, ∨)`-to-ordinary DT compilation.
  lem_4_4_andOr_to_dt :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.lem_4_4_andOrDT_to_dt
  -- Lemma 4.2: equivalence between `log Size^{dt}` and `D^{(∧,∨)-dt}` / `R^{(∧,∨)-dt}`.
  lem_4_2_andOr_bounds :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.lem_4_2_andOrDT_eq_bounds
  -- Theorem 4.1: `D^{(∧,∨)-dt}(f) = O(R^{(∧,∨)-dt}(f)⁴ · log⁷ n)`.
  thm_4_1_andOr_sim :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_4_1_andOrDT_det_le_poly_rand
  -- KLMY '21 Claim 2.12 (deterministic and randomized `0`-DT ↔ AND-DT).
  claim_2_12_anddt_zeroDT :
    type_of% @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.claim_2_12_zeroDT_anddt_equiv
  -- Equation (4): `RSize^{dt}_ε(f) ≤ (n + 1) ^ min (R^{0-dt}_ε(f)) n`.
  eq_4_rSizeDT_zeroDT :
    type_of% @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.eq_4_rSizeDT_le_zeroDT
  -- Lemma 4.6 (`[CDMRS22-E4]`): Yao-free `FHSC⁰(f) ≤ R^{0-dt}_ε(f) / (1 - 2 ε)`.
  lem_4_6_fhsc_bound :
    type_of% @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.lem_4_6_fhsc_le_rZeroDT
  -- Lemma 4.7: `D^{0-dt}(f) ≤ ⌊FHSC⁰(f) · ln(N₀(f) · N₁(f))⌋ + 1`.
  lem_4_7_dZeroDT_bound :
    type_of% @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.lem_4_7_dZeroDT_le_fhsc_log
  -- Theorem 4.5: resolution of KLMY '21 conjecture `D^{∧-dt}(f) ≤ O(R^{∧-dt}(f)³ · log⁴ n)`.
  thm_4_5_anddt_sim :
    type_of% @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.thm_4_5_anddt_det_le_cube_rand
  -- Theorem 1.4: combinatorial characterization of `R^{∧-dt}(f)` and `D^{∧-dt}(f)`.
  thm_1_4_anddt_char :
    type_of% @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.thm_1_4_anddt_char
  -- Proposition C.1: distributional deterministic DT size lower-bounds `RSize^{dt}`.
  prop_c_1_distributional :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.prop_c_1_dSize_mu_le_rSize
  -- Theorem A.7: unpolarized and directional spread-sensitivity lower bound template.
  thm_a_7_spread_sensitivity :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_a_7_spread_sensitive_size_lb
  -- Theorem A.9: general symmetric Boolean function randomized DT size lower bound.
  thm_a_9_symmetric_lb :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_a_9_symmetric_dt_size_lb
  -- Corollary A.10: `Maj_n` randomized DT size lower bound `(2 / 5) · (4 / 3)^{n / 2}`.
  cor_a_10_majority_lb :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.cor_a_10_majority_dt_size_lb
  -- Theorem A.11: `Eq_n` randomized DT size lower bound `(2 / 5) · 2^{⌈n / 2⌉}`.
  thm_a_11_equality_lb :
    type_of% @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_a_11_eq_dt_size_lb

/-- **Unconditional Capstone Theorem (`cdmrs22_spread_sensitivity_atlas`):**
Every field of `CDMRS22SpreadSensitivityPackage` holds unconditionally in standard Lean 4. -/
theorem cdmrs22_spread_sensitivity_atlas : CDMRS22SpreadSensitivityPackage where
  prop_2_8_coverNum_le_dSizeDT :=
    @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.prop_2_8_coverNum_le_dSizeDT
  thm_2_9_ehrenfeucht_haussler :=
    @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.thm_2_9_ehrenfeucht_haussler
  lem_2_10_sens_hit := @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.lem_2_10
  prop_2_11_cert_char :=
    @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.prop_2_11_cert_iff_hits_minSensBlocks
  lem_3_2_blockNumber_le :=
    @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.lem_3_2_blockNumber_le
  lem_3_3_coverNum_le :=
    @PNP.CDMRS22BlockNumberAndSubcubeCoverCore.lem_3_3_coverNum_le
  rSizeDT_amplification :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.rSizeDT_one_tenth_le_pow
  thm_3_1_dt_size_sim :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_3_1_coverNum_and_dSizeDT
  thm_3_4_monotone_dt_size :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_3_4_monotone_dt_size
  lem_4_3_centroid_andOr :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.lem_4_3_dt_to_andOrDT
  lem_4_4_andOr_to_dt :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.lem_4_4_andOrDT_to_dt
  lem_4_2_andOr_bounds :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.lem_4_2_andOrDT_eq_bounds
  thm_4_1_andOr_sim :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_4_1_andOrDT_det_le_poly_rand
  claim_2_12_anddt_zeroDT :=
    @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.claim_2_12_zeroDT_anddt_equiv
  eq_4_rSizeDT_zeroDT :=
    @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.eq_4_rSizeDT_le_zeroDT
  lem_4_6_fhsc_bound :=
    @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.lem_4_6_fhsc_le_rZeroDT
  lem_4_7_dZeroDT_bound :=
    @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.lem_4_7_dZeroDT_le_fhsc_log
  thm_4_5_anddt_sim :=
    @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.thm_4_5_anddt_det_le_cube_rand
  thm_1_4_anddt_char :=
    @PNP.CDMRS22ANDDecisionTreeSimulationTheorem.thm_1_4_anddt_char
  prop_c_1_distributional :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.prop_c_1_dSize_mu_le_rSize
  thm_a_7_spread_sensitivity :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_a_7_spread_sensitive_size_lb
  thm_a_9_symmetric_lb :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_a_9_symmetric_dt_size_lb
  cor_a_10_majority_lb :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.cor_a_10_majority_dt_size_lb
  thm_a_11_equality_lb :=
    @PNP.CDMRS22DecisionTreeSizeSimulationTheorem.thm_a_11_eq_dt_size_lb

/-! ## Section 2: Bridges to `OS07`, `KLMY21`, and `HL25` -/

/-- Exact equivalence between `OS07MonotoneDT.IsMonotone` and `IsMonotoneBool`. -/
theorem isMonotone_iff_isMonotoneBool {n : ℕ} (f : Assignment n → Bool) :
    PNP.OS07MonotoneDT.IsMonotone f ↔ IsMonotoneBool f := by
  constructor
  · intro hm x y hxy hfx
    have hle : ∀ i : Fin n, x i ≤ y i := fun i => by
      cases hx : x i <;> cases hy : y i
      · exact Bool.le_refl false
      · exact Bool.false_le true
      · have := hxy i hx; rw [hy] at this; cases this
      · exact Bool.le_refl true
    have hfy := hm x y hle
    rw [hfx] at hfy
    cases hfyv : f y
    · rw [hfyv] at hfy; exact absurd hfy (by decide)
    · rfl
  · intro hm x y hxy
    cases hfx : f x
    · exact Bool.false_le _
    · have himp : ∀ i : Fin n, x i = true → y i = true := fun i hxi => by
        have := hxy i
        cases hy : y i
        · rw [hxi, hy] at this; exact absurd this (by decide)
        · rfl
      rw [hm x y himp hfx]

/-- **Bridge 1 (`OS07` Monotone DT Learning & CDMRS '22 Theorem 3.4):**
Unites `MonotoneDTLearningOS07Atlas` (`monotone_dt_learning_os07_atlas`) and
`monotone_dt_query_lifting_bridge` (`DecTree ≃ QueryDT`) with CDMRS '22 `Theorem 3.4`:
every monotone `T : DecTree n` simultaneously obeys O'Donnell–Servedio influence/PAC bounds,
indexing-gadget communication lifting, and improved monotone size simulation
`DSize^{dt}(T) ≤ 2 ^ (144 · Ls² · Ln³)`. -/
theorem cdmrs22_os07_monotone_dt_bridge :
    PNP.OS07MonotoneDT.MonotoneDTLearningOS07Atlas ∧
    (∀ {n m : ℕ}, 0 < m → ∀ (T : PNP.OS07MonotoneDT.DecTree n),
      PNP.OS07MonotoneDT.IsMonotone T.eval →
      HasCCCost (PNP.DeterministicQueryLiftingCore.liftedFn T.eval m)
        (T.depth * (Nat.log 2 m + 2)) ∧
      dtLeaves T.toQueryDT ≤ 2 ^ dtDepth T.toQueryDT ∧
      coverNum T.eval ≤ 2 ^ (5 * Nat.clog 2 (rSizeDT T.eval (1 / 3) (by norm_num)) *
        Nat.clog 2 (max 2 n)) ∧
      dSizeDT T.eval ≤ 2 ^ (144 * (Nat.clog 2 (rSizeDT T.eval (1 / 3) (by norm_num))) ^ 2 *
        (Nat.clog 2 (max 2 n)) ^ 3)) := by
  refine ⟨PNP.OS07MonotoneDT.monotone_dt_learning_os07_atlas, fun hm T hmono => ?_⟩
  have hl := PNP.OS07MonotoneDT.monotone_dt_query_lifting_bridge hm T hmono
  have h34 := thm_3_4_monotone_dt_size ((isMonotone_iff_isMonotoneBool T.eval).mp hmono)
  exact ⟨hl.1, hl.2.1, h34.1, h34.2.1⟩

/-- **Bridge 2 (`KLMY21` Log-Rank, Deterministic Lifting, & CDMRS '22 Theorem 4.5 / Theorem 1.4):**
Links `[CDMRS22-E1]` anchor `KLMY21ANDLogRankAndLiftingTheorem.klmy21_lemma_4_6_zeroDT_le_fmbs_log`,
`klmy21_theorem_1_2_log_rank_and_functions`, `klmy21_theorem_1_3_deterministic_and_lifting`, and
`KLMY21MonomialHittingSetLPAndMBS.claim_2_15_chain` with CDMRS '22 `Lemma 4.7`, `Theorem 4.5`,
and `Theorem 1.4`. -/
theorem cdmrs22_klmy21_anddt_lifting_bridge :
    type_of% @cdmrs22_lem_4_7_and_klmy21_lem_4_6_bridge ∧
    type_of% @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_lemma_4_6_zeroDT_le_fmbs_log ∧
    type_of% @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_theorem_1_2_log_rank_and_functions ∧
    type_of% @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_theorem_1_3_deterministic_and_lifting ∧
    type_of% @PNP.KLMY21MonomialHittingSetLPAndMBS.claim_2_15_chain ∧
    type_of% @thm_4_5_anddt_det_le_cube_rand ∧
    type_of% @thm_1_4_anddt_char :=
  ⟨@cdmrs22_lem_4_7_and_klmy21_lem_4_6_bridge,
   @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_lemma_4_6_zeroDT_le_fmbs_log,
   @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_theorem_1_2_log_rank_and_functions,
   @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_theorem_1_3_deterministic_and_lifting,
   @PNP.KLMY21MonomialHittingSetLPAndMBS.claim_2_15_chain,
   @thm_4_5_anddt_det_le_cube_rand,
   @thm_1_4_anddt_char⟩

/-- **Bridge 3 (`HL25` Decision-Tree & Subcube-Partition PRG Fooling + CDMRS '22 `Theorem 3.1`):**
Connects `HL25DecisionTreeAndSmallBiasBarrier.theorem1_5_fool_decisionTree` and
`theorem5_3_fool_subcubePartition` directly to `CDMRS22`'s `queryDTToSubcubePartition` and
`thm_3_1_coverNum_and_dSizeDT`: any function with small randomized decision-tree size
`RSize^{dt}_{1/3}(f)` admits a small deterministic tree and subcube partition fooled by `hl25TreePRG`
at seed length `(1 + α) · O((log RSize)⁴ · log³ n)`. -/
theorem cdmrs22_hl25_prg_fooling_bridge :
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem1_5_fool_decisionTree ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem5_3_fool_subcubePartition ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    (∀ {n m : ℕ} {ε : ℚ}, 0 < ε → ε ≤ 1 →
      ∀ {f : Assignment n → Bool} (t : QueryDT n Bool), (∀ x, t.eval x = f x) →
        dtLeaves t ≤ m →
        |PNP.NisanZuckermanExtractorCore.expect
            (PNP.NisanZuckermanExtractorCore.mapDist
              (PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25TreePRG n m ε)
              (PNP.NisanZuckermanExtractorCore.unifDist
                (Fin (PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25TreeSeedLen n m ε) → Bool)))
            (fun z => PNP.HL25SmallBiasBarrierBase.boolIndQ (f z)) -
          PNP.NisanZuckermanExtractorCore.expect
            (PNP.NisanZuckermanExtractorCore.unifDist (Fin n → Bool))
            (fun z => PNP.HL25SmallBiasBarrierBase.boolIndQ (f z))| ≤ ε) := by
  refine ⟨@PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem1_5_fool_decisionTree,
    @PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem5_3_fool_subcubePartition,
    @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
    fun hε0 hε1 f t ht htm => ?_⟩
  exact (PNP.HL25DecisionTreeAndSmallBiasBarrier.theorem5_3_fool_subcubePartition hε0 hε1).1
    (queryDTToSubcubePartition f t ht)
    ((queryDTToSubcubePartition_size_le f t ht).trans htm)

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` Witnesses & Peano-Free Barriers -/

section Type0AndBarriers

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using core combinators.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]
          cases wordBitBool idx w <;> rfl

private def eq2PairLeafBool (acc : Nat) : Bool :=
  let a0 : Bool := decide ((acc / 2) % 2 = 1)
  let b0 : Bool := decide (acc % 2 = 1)
  a0 == b0

private def maj3LeafBool (acc : Nat) : Bool :=
  let x0 : Nat := (acc / 4) % 2
  let x1 : Nat := (acc / 2) % 2
  let x2 : Nat := acc % 2
  decide (2 ≤ x0 + x1 + x2)

/-- Constructive `Type 0` Boolean decider on `Word` computing `Eq_1` (`a == b`) on 2-bit inputs
`[a, b]`. -/
def eq2PairBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval eq2PairLeafBool 0 2 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing `Maj_3` on 3-bit inputs
`[x₀, x₁, x₂]`. -/
def maj3BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval maj3LeafBool 0 3 0 w

/-- Concrete 2-bit assignment embedding `[a, b]` into `Assignment (1 + 1)`. -/
def pairWordAssign (a b : Bool) : Assignment (1 + 1) :=
  fun i => if i.1 = 0 then a else b

/-- Concrete 3-bit assignment embedding `[x₀, x₁, x₂]` into `Assignment 3`. -/
def tripleWordAssign (x0 x1 x2 : Bool) : Assignment 3 :=
  fun i => if i.1 = 0 then x0 else if i.1 = 1 then x1 else x2

/-- Kernel-checked exact agreement of `eq2PairBitWord` with `eqBool (n := 1)` and `maj3BitWord` with
`majBool (n := 3)` across all `4` and `8` concrete inputs. -/
theorem cdmrs22_type0_words_exact :
    (∀ a b : Bool, eq2PairBitWord [a, b] = eqBool (n := 1) (pairWordAssign a b)) ∧
    (∀ x0 x1 x2 : Bool,
      maj3BitWord [x0, x1, x2] = majBool (n := 3) (tripleWordAssign x0 x1 x2)) := by
  refine ⟨fun a b => ?_, fun x0 x1 x2 => ?_⟩
  · have hEq : eqBool (n := 1) (pairWordAssign a b) = (a == b) := by
      cases a <;> cases b <;> decide
    rw [hEq]
    revert a b
    decide
  · cases x0 <;> cases x1 <;> cases x2 <;> decide

/-- Both `eq2PairBitWord` and `maj3BitWord` belong constructively to `CorePolyTimeFn`,
`BMPolyTimeFn`, and `PolyTimeFn` (zero `OracleRAM`). -/
theorem cdmrs22_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eq2PairBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [eq2PairBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [eq2PairBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [maj3BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [maj3BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [maj3BitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eq2PairBitWord w]) :=
    core_bitTreeEval eq2PairLeafBool 0 2 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [maj3BitWord w]) :=
    core_bitTreeEval maj3LeafBool 0 3 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `CDMRS22` + Bridges + `Type 0` + Peano-Free Four-Barrier Synthesis:**
Combines `CDMRS22SpreadSensitivityPackage`, the `OS07` / `KLMY21` / `HL25` bridges, clocked
`Type 0` witnesses, `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, algebrization
(`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), Pich's
`VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) without
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem cdmrs22_type0_and_peano_free_barriers_bridge :
    CDMRS22SpreadSensitivityPackage ∧
    type_of% @cdmrs22_os07_monotone_dt_bridge ∧
    type_of% @cdmrs22_klmy21_anddt_lifting_bridge ∧
    type_of% @cdmrs22_hl25_prg_fooling_bridge ∧
    type_of% @cdmrs22_type0_words_exact ∧
    type_of% @cdmrs22_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨cdmrs22_spread_sensitivity_atlas,
   cdmrs22_os07_monotone_dt_bridge,
   cdmrs22_klmy21_anddt_lifting_bridge,
   cdmrs22_hl25_prg_fooling_bridge,
   cdmrs22_type0_words_exact,
   cdmrs22_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`cdmrs22_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the `CDMRS22` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`CDMRS22` atlas, `OS07`/`KLMY21`/`HL25` bridges, `Type 0` clocked witnesses, and Peano-free
barriers with `HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem cdmrs22_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    CDMRS22SpreadSensitivityPackage ∧
    type_of% @cdmrs22_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨cdmrs22_spread_sensitivity_atlas,
   cdmrs22_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.CDMRS22SpreadSensitivityLowerBoundsAtlas