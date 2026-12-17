/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.SaitoHirokawa24MPOAndDPSimulationCore
import PNP.SaitoHirokawa24FlatteningCore
import PNP.SaitoHirokawa24RelativeDPAndAlmostDominance

/-!
# Atlas: Simulating Dependency Pairs by Semantic Labeling (Saito–Hirokawa 2024)

Zero-Mathlib synthesis atlas integrating the full formalization of Teppei Saito and Nao Hirokawa,
*"Simulating Dependency Pairs by Semantic Labeling"*, *9th International Conference on Formal
Structures for Computation and Deduction (FSCD 2024)*, LIPIcs Vol. 299, Art. 13, pp. 13:1–13:20
(`doi:10.4230/LIPIcs.FSCD.2024.13`).

1. **Semantic Labeling & Multiset Path Order (`SemLabAndMPOSuite`):**
   - `Proposition 3` (relative termination via monotone reduction pairs), `Theorem 5` (MPO is a
     monotone reduction pair for every well-founded precedence), `Lemmas 50–52` (labeling
     substitution and step simulation), `Theorem 7` (Geser's semantic labeling for relative
     termination), and `Corollary 9` (Zantema's semantic labeling for standard termination).
2. **Dependency Pair Simulation (`DPSimulationSuite`):**
   - `Lemma 18` & `Proposition 19` (`≻_G` / `≿_G` imply MPO and yield relative termination),
     `Lemma 20` & `Theorem 21` (simulating Arts–Giesl dependency pairs by A-induced semantic
     labeling), `Corollary 13` (DP characterization by weakly monotone algebras), and
     `Theorem 11` (DP characterization by reduction pairs).
3. **Flattening TRS & Huet '80 Convergence Bridge (`FlatteningAndFlattenedMPOSuite`):**
   - Bridges `PNP.Huet80AbstractRewritingCore` (`huet80_newman_lemma`, `Convergent`, `Noetherian`,
     `HasNormalForm`) to the flattening TRS `F_G`, proving convergence, unique normal forms,
     computable normalization `flattenNorm`, `Lemmas 53–54`, `Lemmas 32–36/42`, and `Theorem 37`.
4. **Relative Dependency Pairs & Almost-Dominance (`RelativeDPAndAlmostDominanceSuite`):**
   - `Lemmas 38, 55, 39–41`, `Theorem 43` (ground `S`-steps under `≿_mpo`), `Theorem 48`
     (extended flattened MPO), `Theorem 30` (flattened MPO relative termination), `Theorem 31`
     (relative DP simulation), `Theorem 23` (Iborra et al. relative DP characterization), and
     `Theorem 46` (almost-dominant relative DP criterion for algebras and reduction pairs).
5. **Certified Paper Examples & Repair/Necessity Witnesses (`ExamplesAndWitnessesSuite`):**
   - Concrete proofs of `Examples 1/2/14/16`, `6/8`, `24/25/27/29` (ordinal `< ω^2` algebra),
     `28`, `44/49`, and TPDB `Relative_05/rt2-1`, together with formal witnesses for all repaired
     side conditions and sharp necessity counterexamples.
-/

set_option autoImplicit false

namespace PNP.SimulatingDPBySemLabSaitoHirokawa24Atlas

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.SaitoHirokawa24MPOAndDPSimulationCore
open PNP.SaitoHirokawa24FlatteningCore
open PNP.SaitoHirokawa24RelativeDPAndAlmostDominance

/-! ## Section 1: Paper Suites (`Prop` Records) -/

/-- Proposition-level specification of `Theorem 5`: for every well-founded precedence `P`,
`theorem5_mpo_monotoneReductionPair P hWF` packages `mpoGe P` and `mpoGt P` into a well-founded
monotone reduction pair. -/
theorem theorem5_mpo_monotoneReductionPair_spec {F V : Type} (P : OrderPair F)
    (hWF : P.WellFounded) :
    (theorem5_mpo_monotoneReductionPair (V := V) P hWF).ord.ge = mpoGe P ∧
    (theorem5_mpo_monotoneReductionPair (V := V) P hWF).ord.gt = mpoGt P ∧
    (theorem5_mpo_monotoneReductionPair (V := V) P hWF).ord.WellFounded :=
  ⟨rfl, rfl, (theorem5_mpo_monotoneReductionPair (V := V) P hWF).wf⟩

/-- Suite 1: Relative termination, MPO, and Geser/Zantema semantic labeling (§2–§3, App. A). -/
structure SemLabAndMPOSuite : Prop where
  -- Proposition 3: relative termination iff existence of a monotone reduction pair (untyped terms).
  prop3_relTerminating : type_of% @proposition3_relTerminating_iff
  -- Proposition 3 (well-arity): relative termination on well-arity terms.
  prop3_relTerminatingWF : type_of% @proposition3_relTerminatingWF_iff
  -- Theorem 5: MPO forms a monotone reduction pair for every well-founded precedence.
  thm5_mpo_spec : type_of% @theorem5_mpo_monotoneReductionPair_spec
  -- Lemma 50: semantic labeling commutes with substitutions.
  lem50_lab_subst : type_of% @lemma50_lab_subst
  -- Lemma 51: strict R-steps lift to labeled R-steps plus decreasing rules.
  lem51_lab_step_R : type_of% @lemma51_lab_step_R
  -- Lemma 52: weak S-steps lift to labeled S-steps plus decreasing rules.
  lem52_lab_step_S : type_of% @lemma52_lab_step_S
  -- Theorem 7: Geser's semantic labeling equivalence for relative termination.
  thm7_geser_semlab : type_of% @theorem7_geser_semantic_labeling
  -- Corollary 9: Zantema's semantic labeling equivalence for standard termination.
  cor9_zantema_semlab : type_of% @corollary9_zantema_semantic_labeling

/-- Verified witness of `SemLabAndMPOSuite`. -/
theorem semLabAndMPOSuite_verified : SemLabAndMPOSuite where
  prop3_relTerminating := @proposition3_relTerminating_iff
  prop3_relTerminatingWF := @proposition3_relTerminatingWF_iff
  thm5_mpo_spec := @theorem5_mpo_monotoneReductionPair_spec
  lem50_lab_subst := @lemma50_lab_subst
  lem51_lab_step_R := @lemma51_lab_step_R
  lem52_lab_step_S := @lemma52_lab_step_S
  thm7_geser_semlab := @theorem7_geser_semantic_labeling
  cor9_zantema_semlab := @corollary9_zantema_semantic_labeling

/-- Suite 2: Precedence orderings and Arts–Giesl dependency pair simulation (§4). -/
structure DPSimulationSuite : Prop where
  -- Lemma 18: `≻_G` and `≿_G` imply strict and weak MPO.
  lem18_prec_mpo : type_of% @lemma18_prec_implies_mpo
  -- Proposition 19: `R ⊆ ≻_G` and `S ⊆ ≿_G` yield `SN(R/S)` (untyped).
  prop19_prec_relTerm : type_of% @proposition19_prec_relTerminating
  -- Proposition 19 (well-arity): `R ⊆ ≻_G` and `S ⊆ ≿_G` yield `SN_WF(R/S)`.
  prop19_prec_relTermWF : type_of% @proposition19_prec_relTerminatingWF
  -- Lemma 20: labeled `R`-rules are strictly oriented by `≻_{C_R}` under A-induced labeling.
  lem20_dp_lab_precGt : type_of% @lemma20_dp_lab_precGt
  -- Theorem 21: simulating dependency pairs by A-induced semantic labeling.
  thm21_dp_sim : type_of% @theorem21_dp_simulation
  -- Corollary 13: `SN_WF(R)` iff there exists a well-founded weakly monotone algebra for `(R, DP(R))`.
  cor13_dp_alg : type_of% @corollary13_dp_algebra_iff
  -- Theorem 11: `SN_WF(R)` iff there exists a reduction pair orienting `R` weakly and `DP(R)` strictly.
  thm11_dp_rp : type_of% @theorem11_dp_reductionPair_iff

/-- Verified witness of `DPSimulationSuite`. -/
theorem dpSimulationSuite_verified : DPSimulationSuite where
  lem18_prec_mpo := @lemma18_prec_implies_mpo
  prop19_prec_relTerm := @proposition19_prec_relTerminating
  prop19_prec_relTermWF := @proposition19_prec_relTerminatingWF
  lem20_dp_lab_precGt := @lemma20_dp_lab_precGt
  thm21_dp_sim := @theorem21_dp_simulation
  cor13_dp_alg := @corollary13_dp_algebra_iff
  thm11_dp_rp := @theorem11_dp_reductionPair_iff

/-- Suite 3: Flattening TRS convergence (via Huet '80) and flattened-MPO `R`-steps (§5–§6, App. B). -/
structure FlatteningAndFlattenedMPOSuite : Prop where
  -- Extended precedence preserves well-foundedness (`f ≻ c_n` for all original `f`).
  extPrec_wellFounded : type_of% @extPrec_wf
  -- Ground minimality of `c_0` under `≿_mpo`.
  comp0_ground_min : type_of% @mpoGe_comp0_of_ground
  -- Exact equivalence between `FlatStep` and `Step (flattenTRS ar G)`.
  flatStep_iff_trs : type_of% @flatStep_iff_step_flattenTRS
  -- Convergence of `flattenTRS ar G` via Huet '80 Newman's Lemma.
  flattenTRS_conv : type_of% @flattenTRS_convergent
  -- Uniqueness of normal forms for `flattenTRS ar G`.
  flattenTRS_nf_uniq : type_of% @flattenTRS_normalForm_unique
  -- Computable `flattenNorm` produces the unique `FlatStep` normal form.
  flattenNorm_nf : type_of% @flattenNorm_hasNormalForm
  -- Lemma 53: root-rigid subterm preservation across one `FlatStep`.
  lem53_rigid_step : type_of% @lemma53_flatStep_rigid_subterm
  -- Lemma 54: root-rigid subterms persist under full flattening.
  lem54_rigid_flat : type_of% @lemma54_flatten_rigid_subterm
  -- Lemma 32: `≻_G` is closed under substitutions.
  lem32_precGt_subst : type_of% @lemma32_precGt_subst
  -- Lemma 33 (repaired for arbitrary precedence on `G`): `s ≻_G t → s↓ ≻_mpo t↓`.
  lem33_precGt_flat : type_of% @lemma33_precGt_flatten
  -- Lemma 34: flattening weakly decreases terms under `≿_mpo`.
  lem34_mpoGe_flat : type_of% @lemma34_mpoGe_flatten
  -- Lemma 35/42 (repaired singleton collapse): one-layer context monotony of flattened MPO.
  lem35_ctx_step : type_of% @lemma35_42_ctx_step_flatten_mpo
  -- Lemma 36/42: arbitrary-context monotony of flattened MPO.
  lem36_ctx : type_of% @lemma36_42_ctx_flatten_mpo
  -- Theorem 37: `R ⊆ ≻_G` implies `s →_R t → s↓ ≻_mpo t↓`.
  thm37_step_R : type_of% @theorem37_step_R_flatten_mpoGt

/-- Verified witness of `FlatteningAndFlattenedMPOSuite`. -/
theorem flatteningAndFlattenedMPOSuite_verified : FlatteningAndFlattenedMPOSuite where
  extPrec_wellFounded := @extPrec_wf
  comp0_ground_min := @mpoGe_comp0_of_ground
  flatStep_iff_trs := @flatStep_iff_step_flattenTRS
  flattenTRS_conv := @flattenTRS_convergent
  flattenTRS_nf_uniq := @flattenTRS_normalForm_unique
  flattenNorm_nf := @flattenNorm_hasNormalForm
  lem53_rigid_step := @lemma53_flatStep_rigid_subterm
  lem54_rigid_flat := @lemma54_flatten_rigid_subterm
  lem32_precGt_subst := @lemma32_precGt_subst
  lem33_precGt_flat := @lemma33_precGt_flatten
  lem34_mpoGe_flat := @lemma34_mpoGe_flatten
  lem35_ctx_step := @lemma35_42_ctx_step_flatten_mpo
  lem36_ctx := @lemma36_42_ctx_flatten_mpo
  thm37_step_R := @theorem37_step_R_flatten_mpoGt

/-- Suite 4: Ground flattened `S`-steps, relative DP simulation, and almost-dominance (§5–§7). -/
structure RelativeDPAndAlmostDominanceSuite : Prop where
  -- Lemma 38: `s ≿_G t` implies `sσ↓ ≿_mpo tσ↓`.
  lem38_precGe_subst : type_of% @lemma38_precGe_subst_flatten
  -- Lemma 55: one-layer ground context subterm under flattening.
  lem55_ground_ctx : type_of% @lemma55_ctx_step_ground_flatten
  -- Lemma 39: ground subterms satisfy `s↓ ≿_mpo t↓`.
  lem39_ground_subterm : type_of% @lemma39_ground_subterm_flatten
  -- Lemma 40: flattening of a root-normal `F \ G` term with `G`-free proper subterms.
  lem40_rootNF : type_of% @lemma40_rootNF_flatten
  -- Lemma 41 (repaired `c_0` base case): non-duplicating `G`-terms satisfy `sσ↓ ≿_mpo tσ↓`.
  lem41_nondup_G : type_of% @lemma41_nondup_G_ground_flatten
  -- Theorem 43: ground `S`-steps satisfy `s↓ ≿_mpo t↓`.
  thm43_step_S : type_of% @theorem43_step_S_ground_flatten_mpoGe
  -- Theorem 48: extended flattened MPO criterion for relative termination.
  thm48_ext_flat_mpo : type_of% @theorem48_extended_flattened_mpo
  -- Theorem 30: flattened MPO criterion for relative termination (`S ⊆ ≿_G ∪ (non-dup G-rhs)`).
  thm30_flat_mpo : type_of% @theorem30_flattened_mpo_relTerminating
  -- Theorem 31: simulating relative dependency pairs by A-induced semantic labeling.
  thm31_rel_dp_sim : type_of% @theorem31_relative_dp_simulation
  -- Theorem 23: Iborra et al. relative DP characterization (`↔`) for dominant non-duplicating `R/S`.
  thm23_iborra_rel_dp : type_of% @theorem23_iborra_relative_dp
  -- Dominance implies almost-dominance.
  almostDom_of_dom : type_of% @almostDominates_of_dominates
  -- Theorem 46: almost-dominant relative DP criterion via weakly monotone algebras.
  thm46_almostDom_alg : type_of% @theorem46_almost_dominant_relative_dp
  -- Theorem 46 (reduction-pair form): almost-dominant relative DP criterion via reduction pairs.
  thm46_almostDom_rp : type_of% @theorem46_almost_dominant_relative_dp_reductionPair

/-- Verified witness of `RelativeDPAndAlmostDominanceSuite`. -/
theorem relativeDPAndAlmostDominanceSuite_verified : RelativeDPAndAlmostDominanceSuite where
  lem38_precGe_subst := @lemma38_precGe_subst_flatten
  lem55_ground_ctx := @lemma55_ctx_step_ground_flatten
  lem39_ground_subterm := @lemma39_ground_subterm_flatten
  lem40_rootNF := @lemma40_rootNF_flatten
  lem41_nondup_G := @lemma41_nondup_G_ground_flatten
  thm43_step_S := @theorem43_step_S_ground_flatten_mpoGe
  thm48_ext_flat_mpo := @theorem48_extended_flattened_mpo
  thm30_flat_mpo := @theorem30_flattened_mpo_relTerminating
  thm31_rel_dp_sim := @theorem31_relative_dp_simulation
  thm23_iborra_rel_dp := @theorem23_iborra_relative_dp
  almostDom_of_dom := @almostDominates_of_dominates
  thm46_almostDom_alg := @theorem46_almost_dominant_relative_dp
  thm46_almostDom_rp := @theorem46_almost_dominant_relative_dp_reductionPair

/-- Suite 5: Certified paper examples (§1, §3–§8) and repair/necessity witnesses. -/
structure ExamplesAndWitnessesSuite : Prop where
  -- Examples 6 & 8: `R = { f(g(x)) → g(f(x)) }` is terminating via Corollary 9.
  ex6_8_term : type_of% @example6_8_terminating
  -- Examples 1, 2, 14 & 16: Peano division `divR` is terminating via Corollary 13.
  ex1_14_16_div : type_of% @example1_14_16_div_terminating
  -- Examples 24, 25, 27 & 29: `divR / randS` is relatively terminating via `< ω^2` ordinal algebra.
  ex24_29_div_rand : type_of% @example24_div_rand_relTerminating
  -- Example 28: concrete flattening evaluations `f(f(a, x), a)↓ = x`, etc.
  ex28_flatten : type_of% @example28_flattening_eval
  -- Examples 44 & 49: non-dominated yet almost-dominated multiplication/squaring TRS.
  ex44_49_almostDom : type_of% @example44_49_not_dominated_but_relTerminating
  -- Section 8 TPDB benchmark `Relative_05/rt2-1`.
  tpdb_rt2_1 : type_of% @relative05_rt2_1_relTerminating
  -- Witness: literal decreasing-rule set fails `precGe` on constructors, repaired `decRulesRel` holds.
  witness_decRules_repair : type_of% @decRulesLiteral_fails_precGe_but_decRulesRel_holds
  -- Witness: Lemma 33 holds even when `g ∈ G` satisfies `g ≻ f`.
  witness_lem33_repair : type_of% @lemma33_g_gt_f_repair_witness
  -- Witness: Lemma 35 singleton collapse `c_2(c_0, h)↓ = h ≠ c_1(h)`.
  witness_lem35_collapse : type_of% @lemma35_singleton_collapse_witness
  -- Witness: Lemma 41 variable-`s`, ground-`G`-constant-`t` base case.
  witness_lem41_base : type_of% @lemma41_var_ground_const_witness
  -- Counterexample: groundness is necessary in Lemma 39.
  ce_lem39_nonground : type_of% @lemma39_nonground_counterexample
  -- Counterexample: non-duplication is necessary in Lemma 41 / Theorem 43.
  ce_lem41_dup : type_of% @lemma41_duplicating_counterexample
  -- Counterexample: almost-dominance is necessary in Theorem 46.
  ce_thm46_almostDom : type_of% @almostDominance_necessary_counterexample

/-- Verified witness of `ExamplesAndWitnessesSuite`. -/
theorem examplesAndWitnessesSuite_verified : ExamplesAndWitnessesSuite where
  ex6_8_term := @example6_8_terminating
  ex1_14_16_div := @example1_14_16_div_terminating
  ex24_29_div_rand := @example24_div_rand_relTerminating
  ex28_flatten := @example28_flattening_eval
  ex44_49_almostDom := @example44_49_not_dominated_but_relTerminating
  tpdb_rt2_1 := @relative05_rt2_1_relTerminating
  witness_decRules_repair := @decRulesLiteral_fails_precGe_but_decRulesRel_holds
  witness_lem33_repair := @lemma33_g_gt_f_repair_witness
  witness_lem35_collapse := @lemma35_singleton_collapse_witness
  witness_lem41_base := @lemma41_var_ground_const_witness
  ce_lem39_nonground := @lemma39_nonground_counterexample
  ce_lem41_dup := @lemma41_duplicating_counterexample
  ce_thm46_almostDom := @almostDominance_necessary_counterexample

/-! ## Section 2: Huet '80 Bridge & Master Atlas Synthesis -/

/-- Direct bridge to `PNP.Huet80AbstractRewritingCore`: for every signature `(F, ar)` and
flattening subset `G : F → Prop`, `Step (flattenTRS ar G)` is `Convergent` (hence both
`Noetherian` and `CR` via `huet80_newman_lemma`) and assigns every well-arity term a unique
normal form computed by `flattenNorm`. -/
theorem saitoHirokawa24_huet80_flattening_bridge {F : Type} (ar : F → Nat) (G : F → Prop)
    [DecidablePred G] :
    Convergent (Step (flattenTRS ar G)) ∧
    (∀ s t₁ t₂ : Term (FlatSym F) Nat,
      HasNormalForm (Step (flattenTRS ar G)) s t₁ →
      HasNormalForm (Step (flattenTRS ar G)) s t₂ → t₁ = t₂) ∧
    (∀ t : Term (FlatSym F) Nat, t.WellArity (flatArity ar) →
      HasNormalForm (FlatStep ar G) t (flattenNorm G t)) :=
  ⟨flattenTRS_convergent ar G,
   fun s t₁ t₂ h1 h2 =>
     let ⟨_, _, hu⟩ := flattenTRS_normalForm_unique ar G s
     (hu t₁ h1).trans (hu t₂ h2).symm,
   fun _ ht => flattenNorm_hasNormalForm G ht⟩

/-- Unified master record combining all five Saito–Hirokawa (2024) formalization suites and the
Huet '80 abstract rewriting convergence bridge. -/
structure SaitoHirokawa24Master : Prop where
  -- Semantic labeling (Geser & Zantema) and MPO monotone reduction pair.
  semlabAndMPO : SemLabAndMPOSuite
  -- Standard Arts–Giesl dependency pair simulation and characterizations.
  dpSimulation : DPSimulationSuite
  -- Flattening TRS convergence and flattened-MPO `R`-step orientation.
  flatteningAndMPO : FlatteningAndFlattenedMPOSuite
  -- Ground `S`-steps, relative DP simulation, Iborra et al. Theorem 23, and Theorem 46.
  relativeDPAndAlmostDom : RelativeDPAndAlmostDominanceSuite
  -- Certified paper examples and repair/necessity witnesses.
  examplesAndWitnesses : ExamplesAndWitnessesSuite
  -- Direct bridge to `PNP.Huet80AbstractRewritingCore`.
  huet80Bridge : type_of% @saitoHirokawa24_huet80_flattening_bridge

/-- **Master Saito–Hirokawa (2024) Atlas Theorem (`saitoHirokawa24_atlas`):**
complete zero-Mathlib kernel-checked synthesis of Saito & Hirokawa (FSCD 2024, LIPIcs Vol. 299,
Art. 13). -/
theorem saitoHirokawa24_atlas : SaitoHirokawa24Master where
  semlabAndMPO := semLabAndMPOSuite_verified
  dpSimulation := dpSimulationSuite_verified
  flatteningAndMPO := flatteningAndFlattenedMPOSuite_verified
  relativeDPAndAlmostDom := relativeDPAndAlmostDominanceSuite_verified
  examplesAndWitnesses := examplesAndWitnessesSuite_verified
  huet80Bridge := @saitoHirokawa24_huet80_flattening_bridge

end PNP.SimulatingDPBySemLabSaitoHirokawa24Atlas
