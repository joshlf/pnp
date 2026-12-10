/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PM23CutFreeSizeWidthAndSuperpolySep
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Super-Polynomial Separation Between Resolution and Cut-Free Sequent Calculus (Papamakarios MFCS 2023)

Capstone four-pillar mechanization and proof-space / barrier synthesis for Theodoros Papamakarios,
*"A Super-Polynomial Separation Between Resolution and Cut-Free Sequent Calculus"* (*MFCS 2023*,
LIPIcs Vol. 272, pp. 74:1–74:15, `https://doi.org/10.4230/LIPIcs.MFCS.2023.74`):

1. **`PM23CutFreeSequentWidthAndDynSatCore` (`M1`):**
   - Smullyan signed formulas, analytic/synthetic `k`-consistency (`Theorem 4.1`, **`[PM23-E1]`**),
     CNF `LK⁻` calculus (`LKMinusCNFProof`, `LKMinusTree`, `toNonRedundant`), `k`-dynamic
     satisfiability (`Theorem 6.1`, **`[PM23-E2]`**), the lower width sandwich
     `W_R(F ⊢ ⊥) ≤ W_{LK⁻}(F ⊢ ⊥) + W(F) - 1`, and guarded Resolution clause-space simulation
     `W_{LK⁻}(F ⊢ ⊥) ≤ CSpace(F ⊢ ⊥)` (**`Theorem 9.1`**, **`[PM23-E5]`**).
2. **`PM23DisjunctiveProductAndMSpaceGapCore` (`M2`):**
   - Disjunctive products `disjProdCNF F G` and iterated powers `disjPowCNF F m`, **`Lemma 7.1`**
     (**`[PM23-E3]`**), disjoint-variable **`Lemma 7.2`** (**`[PM23-E4]`**), **`Theorem 7.1`**
     quadratic `W_R = O(n)` vs `W_{LK⁻} = Ω(n²)` width gaps on both `graphPHPCNF` and `n²`-variable
     `ABSRW` `Mod_2` linear systems, `k`-extendible product closure (**`Definition 8.1`**,
     **`Lemma 8.1`**, **`Theorem 8.1`**), and **`Theorem 8.2`** explicit `W_R = O(n)` vs all-field
     `PCR` monomial-space `Ω(n²)` separation via `m`-fold `BGTrackedConfig` and live
     `BonacinaGalesiMatchingFamiliesCore.bg_tracked_locality_lemma`.
3. **`PM23CutFreeSizeWidthAndSuperpolySep` (`M3`):**
   - **`[PM23-E6]`** polarity-repaired restriction, non-redundant lifting `liftLKMinusTree` & plugging
     `plugLKMinusTree`, **`Theorem 9.2`** (`W_{LK⁻}(F) ≤ log₂ S_T(F) + 1`), zero-`ln` rational `LK⁻`
     Ben-Sasson–Wigderson trade-off **`Theorem 9.3`** (`2 ^ (w ^ 2 / (8 * n)) ≤ π.size`),
     **`Theorem 9.4`** super-polynomial `DAGRes` (`n ^ O(n)`) vs CNF-`LK⁻` (`2 ^ Ω(n²)`) separation
     (`n ≥ 2 ^ 28` explicit crossover), and the cut-free binary-disjunction `2 ^ O(n)` dichotomy.
4. **`CutFreeSequentVsResolutionSepAtlas` (`M4`, zero direct `Mathlib.*` imports):**
   - Packages `PM '23` results, all four pillars, and all `[PM23-E1..E6]` witnesses; bridges to
     `GalesiKolodziejczykThapenPCRSpace`, `BonacinaGalesiMatchingFamiliesCore`, and
     `ResolutionWidthGameAndSAAtlas`; connects to all classical and bounded-arithmetic barriers without
     `Peano` consistency; and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly to the final capstone.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CutFreeSequentVsResolutionSepAtlas

open PNP.PM23CutFreeSequentWidthAndDynSatCore
open PNP.PM23DisjunctiveProductAndMSpaceGapCore
open PNP.PM23CutFreeSizeWidthAndSuperpolySep
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.BonacinaGalesiMatchingFamiliesCore
open PNP.ResolutionWidthGameAndSAAtlas

/-! ## Section 1: Canonical `PM '23` Main Theorems -/

/-- **`Theorem 4.1` (Synthetic `k`-Consistency ↔ Bounded-Width `LK`, `pm23_theorem_4_1_synthetic`):**
A finite formula set `C` is synthetically `k`-consistent (`[PM23-E1]` split repaired) iff every
`C`-cut `LKDAGProof` of `S₀` has width `> k`. -/
theorem pm23_theorem_4_1_synthetic :
    type_of% @pm23_thm4_1_synthetically_k_consistent_iff :=
  @pm23_thm4_1_synthetically_k_consistent_iff

/-- **`Theorem 4.1` (Analytic `k`-Consistency ↔ Cut-Free `LK`, `pm23_theorem_4_1_analytic`):**
With zero cut formulas, analytic `k`-consistency characterizes `> k` cut-free `LK` width. -/
theorem pm23_theorem_4_1_analytic :
    type_of% @pm23_thm4_1_analytically_k_consistent_iff :=
  @pm23_thm4_1_analytically_k_consistent_iff

/-- **`Theorem 6.1` (`k`-Dynamic Satisfiability ↔ `W_{LK⁻}(F) > k`, `pm23_theorem_6_1_dyn_sat`):**
Guarded by `1 ≤ k ∨ [] ∉ cnf` (`[PM23-E2]`), `Nonempty (DynSatisfiable n k cnf)` holds iff
every `LKMinusCNFProof cnf` has width strictly greater than `k`. -/
theorem pm23_theorem_6_1_dyn_sat :
    type_of% @pm23_thm6_1_dyn_sat_iff :=
  @pm23_thm6_1_dyn_sat_iff

/-- **`Theorem 6.2` (`CSpace ≥ W_{LK⁻}` Dynamic Lower Bound, `pm23_theorem_6_2_cspace`):**
Any guarded `k`-dynamically satisfiable CNF forces `resClauseSpace π ≥ k + 1` on every
`ResSpaceProof`. -/
theorem pm23_theorem_6_2_cspace :
    type_of% @pm23_thm6_2_dyn_sat_cspace_lb :=
  @pm23_thm6_2_dyn_sat_cspace_lb

/-- **`Theorem 7.1` (`W_R = O(n)` vs `W_{LK⁻} = Ω(n²)` on `ABSRW` `Mod_2`, `pm23_theorem_7_1_absrw`):**
For `n ≥ 6644`, `disjPowCNF (f2LinearSystemCNF (explicitExpanderMat n) b) n` (`n²` vars) has
`DAGRes` width `≤ 9 * n` while every `LK⁻` refutation requires width `> n * (n / 604 - 10)`. -/
theorem pm23_theorem_7_1_absrw :
    type_of% @pm23_thm7_1_absrw_sep :=
  @pm23_thm7_1_absrw_sep

/-- **`Theorem 7.1` on `graphPHPCNF` (`pm23_theorem_7_1_graphPHP`):**
For `n ≥ 1920000`, `disjPowCNF (graphPHPCNF (explicitExpanderBipartiteGraph n)) n` has
`DAGRes` width `≤ 20 * (n + 1)` vs `LK⁻` width `> n * (n / 160000 - 11)`. -/
theorem pm23_theorem_7_1_graphPHP :
    type_of% @pm23_thm7_1_graphPHP_sep :=
  @pm23_thm7_1_graphPHP_sep

/-- **`Theorem 8.1` (`k`-Extendible `PCR` Monomial-Space Lower Bound, `pm23_theorem_8_1_kextendible`):**
Any `k`-extendible CNF forces `(k + 3) / 4 < pcrMonomialSpace π` over every `[Field F]`. -/
theorem pm23_theorem_8_1_kextendible :
    type_of% @pm23_thm8_1_kextendible_pcr_mspace_lb :=
  @pm23_thm8_1_kextendible_pcr_mspace_lb

/-- **`Theorem 8.2` (Quadratic `W_R = O(n)` vs All-Field `MSpace_F = Ω(n²)`, `pm23_theorem_8_2_mspace_gap`):**
For `n ≥ 1920000`, `disjPowCNF (graphPHPCNF (explicitExpanderBipartiteGraph n)) n` admits a
`DAGResProof` of width `≤ 20 * (n + 1)` while forcing `pcrMonomialSpace π > Ω(n²)` over every
`[Field F]`. -/
theorem pm23_theorem_8_2_mspace_gap :
    type_of% @pm23_thm8_2_res_width_vs_pcr_mspace_gap :=
  @pm23_thm8_2_res_width_vs_pcr_mspace_gap

/-- **`Theorem 9.1` (Guarded `CSpace → W_{LK⁻}` Extractor, `pm23_theorem_9_1_cspace_lk`):**
Every `ResSpaceProof cnf` compiles to an `LKMinusCNFProof cnf` of width `≤ resClauseSpace π`. -/
theorem pm23_theorem_9_1_cspace_lk :
    type_of% @pm23_thm9_1_cspace_ge_lk_width :=
  @pm23_thm9_1_cspace_ge_lk_width

/-- **`Theorem 9.2` (`W_{LK⁻}(F) ≤ log₂ S_T(F) + 1`, `pm23_theorem_9_2_tree_size_lk_width`):**
Every `TreeResProof cnf` yields an `LKMinusCNFProof cnf` of width `≤ Nat.log2 T.tree.size + 1`. -/
theorem pm23_theorem_9_2_tree_size_lk_width :
    type_of% @pm23_thm9_2_treeRes_size_bounds_lk_width :=
  @pm23_thm9_2_treeRes_size_bounds_lk_width

/-- **`Theorem 9.3` (Zero-`ln` Rational `LK⁻` `BSW`, `pm23_theorem_9_3_lk_bsw`):**
Width lower bound `w` on `LKMinusCNFProof cnf` forces size `≥ 2 ^ (w ^ 2 / (8 * n))` with zero
additive `cnfWidth` penalty. -/
theorem pm23_theorem_9_3_lk_bsw :
    type_of% @pm23_thm9_3_lk_bsw_width_to_size :=
  @pm23_thm9_3_lk_bsw_width_to_size

/-- **`Theorem 9.4` (Super-Polynomial `DAGRes` vs CNF-`LK⁻`, `pm23_theorem_9_4_superpoly_absrw`):**
On `n²`-variable `ABSRW` `disjPowCNF` (`n ≥ 6644`), `DAGResProof` achieves `≤ (1024 * n) ^ n`
size while every `LKMinusCNFProof` requires size `≥ 2 ^ ((n / 604 - 10) ^ 2 / 8)`. -/
theorem pm23_theorem_9_4_superpoly_absrw :
    type_of% @pm23_thm9_4_superpoly_sep_absrw :=
  @pm23_thm9_4_superpoly_sep_absrw

/-- **Explicit Crossover Witness (`pm23_theorem_9_4_superpoly_margin`):**
For every `n ≥ 2 ^ 28`, `(1024 * n) ^ n < 2 ^ ((n / 604 - 10) ^ 2 / 8)`. -/
theorem pm23_theorem_9_4_superpoly_margin :
    type_of% @pm23_thm9_4_explicit_superpoly_margin :=
  @pm23_thm9_4_explicit_superpoly_margin

/-- **`Theorem 9.4` on `graphPHPCNF` (`pm23_theorem_9_4_superpoly_graphPHP`):**
`DAGRes` upper bound vs `2 ^ Ω(n²)` `LK⁻` lower bound on `disjPowCNF (graphPHPCNF G) n`
(`n ≥ 1920000`). -/
theorem pm23_theorem_9_4_superpoly_graphPHP :
    type_of% @pm23_thm9_4_superpoly_sep_graphPHP :=
  @pm23_thm9_4_superpoly_sep_graphPHP

/-- **Binary-Disjunction Dichotomy (`pm23_dichotomy_absrw`):**
Cut-free `LK` refutes `disjPowPMForm` in `2 ^ O(n)` steps while `LKMinusCNFProof` on the
semantically identical CNF `disjPowCNF` requires `2 ^ Ω(n²)` steps. -/
theorem pm23_dichotomy_absrw :
    type_of% @pm23_binary_disj_dichotomy_absrw :=
  @pm23_binary_disj_dichotomy_absrw

/-! ## Section 2: Four Pillars of Papamakarios (`MFCS '23`) & `[PM23-E1..E6]` Witnesses -/

/-- **Pillar I (`pm23_sequent_width_dynsat_and_cspace_pillar`):**
packages `LK⁻` soundness and tree unfolding, synthetic/analytic `Theorem 4.1`, guarded
`Theorem 6.1` dynamic satisfiability, the width sandwich, guarded `Theorem 9.1` clause-space
simulation, and Corollary `Theorem 6.2`. -/
theorem pm23_sequent_width_dynsat_and_cspace_pillar :
    (type_of% @lkMinusCNF_sound) ∧
    (type_of% @lkMinusCNF_exists_tree_width_le) ∧
    (type_of% @pm23_thm4_1_synthetically_k_consistent_iff) ∧
    (type_of% @pm23_thm4_1_analytically_k_consistent_iff) ∧
    (type_of% @pm23_thm6_1_dyn_sat_iff) ∧
    (type_of% @res_width_sub_cnfWidth_add_one_le_lk_width) ∧
    (type_of% @pm23_thm9_1_cspace_ge_lk_width) ∧
    (type_of% @pm23_thm6_2_dyn_sat_cspace_lb) :=
  ⟨@lkMinusCNF_sound,
   @lkMinusCNF_exists_tree_width_le,
   @pm23_thm4_1_synthetically_k_consistent_iff,
   @pm23_thm4_1_analytically_k_consistent_iff,
   @pm23_thm6_1_dyn_sat_iff,
   @res_width_sub_cnfWidth_add_one_le_lk_width,
   @pm23_thm9_1_cspace_ge_lk_width,
   @pm23_thm6_2_dyn_sat_cspace_lb⟩

/-- **Pillar II (`pm23_disjunctive_product_and_mspace_pillar`):**
packages `disjProdCNF` / `disjPowCNF` unsatisfiability, `Lemma 7.1` `LK⁻` additivity,
`Lemma 7.2` disjoint-variable `DAGRes` simulation, `Theorem 7.1` (`graphPHPCNF` & `ABSRW`),
`Definition 8.1` / `Lemma 8.1` / `Theorem 8.1` `k`-extendibility, and all-field `Theorem 8.2`
quadratic `W_R` vs `MSpace_F` gap. -/
theorem pm23_disjunctive_product_and_mspace_pillar :
    (type_of% @disjProdCNF_unsat_iff) ∧
    (type_of% @disjPowCNF_unsat) ∧
    (type_of% @pm23_lem7_1_dyn_sat_disjProd) ∧
    (type_of% @pm23_lem7_1_lk_width_disjProd) ∧
    (type_of% @pm23_lem7_1_lk_width_disjPow) ∧
    (type_of% @pm23_lem7_2_dagRes_disjProd) ∧
    (type_of% @pm23_lem7_2_dagRes_disjPow) ∧
    (type_of% @worst_case_dagRes_of_unsat) ∧
    (type_of% @pm23_thm7_1_graphPHP_sep) ∧
    (type_of% @pm23_thm7_1_absrw_sep) ∧
    (type_of% @pm23_lem8_1_kextendible_disjProd) ∧
    (type_of% @pm23_thm8_1_kextendible_pcr_mspace_lb) ∧
    (type_of% @pm23_thm8_2_res_width_vs_pcr_mspace_gap) :=
  ⟨@disjProdCNF_unsat_iff,
   @disjPowCNF_unsat,
   @pm23_lem7_1_dyn_sat_disjProd,
   @pm23_lem7_1_lk_width_disjProd,
   @pm23_lem7_1_lk_width_disjPow,
   @pm23_lem7_2_dagRes_disjProd,
   @pm23_lem7_2_dagRes_disjPow,
   @worst_case_dagRes_of_unsat,
   @pm23_thm7_1_graphPHP_sep,
   @pm23_thm7_1_absrw_sep,
   @pm23_lem8_1_kextendible_disjProd,
   @pm23_thm8_1_kextendible_pcr_mspace_lb,
   @pm23_thm8_2_res_width_vs_pcr_mspace_gap⟩

/-- **Pillar III (`pm23_size_width_superpoly_and_dichotomy_pillar`):**
packages `liftLKMinusTree`, `plugLKMinusTree`, `Theorem 9.2`, rational `Theorem 9.3`,
`Theorem 9.4` (`ABSRW`, explicit margin, `graphPHPCNF`), and the cut-free binary-disjunction
representation dichotomy. -/
theorem pm23_size_width_superpoly_and_dichotomy_pillar :
    (type_of% @liftLKMinusTree) ∧
    (type_of% @plugLKMinusTree) ∧
    (type_of% @pm23_thm9_2_treeRes_size_bounds_lk_width) ∧
    (type_of% @pm23_thm9_3_lk_bsw_width_to_size) ∧
    (type_of% @pm23_thm9_4_superpoly_sep_absrw) ∧
    (type_of% @pm23_thm9_4_explicit_superpoly_margin) ∧
    (type_of% @pm23_thm9_4_superpoly_sep_graphPHP) ∧
    (type_of% @eval_disjPowPMForm_eq_disjPowCNF) ∧
    (type_of% @cutFree_disj_compose) ∧
    (type_of% @cutFree_cnfPMForm_refutation) ∧
    (type_of% @cutFree_disjPowPMForm_refutation) ∧
    (type_of% @pm23_binary_disj_dichotomy_absrw) :=
  ⟨@liftLKMinusTree,
   @plugLKMinusTree,
   @pm23_thm9_2_treeRes_size_bounds_lk_width,
   @pm23_thm9_3_lk_bsw_width_to_size,
   @pm23_thm9_4_superpoly_sep_absrw,
   @pm23_thm9_4_explicit_superpoly_margin,
   @pm23_thm9_4_superpoly_sep_graphPHP,
   @eval_disjPowPMForm_eq_disjPowCNF,
   @cutFree_disj_compose,
   @cutFree_cnfPMForm_refutation,
   @cutFree_disjPowPMForm_refutation,
   @pm23_binary_disj_dichotomy_absrw⟩

/-- **Pillar IV (`pm23_errata_and_witnesses_pillar`):**
packages formal witnesses for every resolved audit finding (`[PM23-E1..E6]`):
- `[PM23-E1]` (`pm23_e1_alpha_in_S_witness`): `α_i ∈ S` split in `Theorem 4.1` (`|S| = k`);
- `[PM23-E2]` (`pm23_e2_k0_empty_clause_counterexample`): `k = 0, [] ∈ F` vacuous-extend fix;
- `[PM23-E3]` (`pm23_e3_disjProd_subadditivity_witness`): exact `W_{LK⁻}(F × G) = 3` (`- 1` term);
- `[PM23-E4]` (`pm23_e4_dagRes_disjProd_width_witness`): disjoint-variable `W(G)` overhead;
- `[PM23-E5]` (`pm23_e5_redownload_counterexample`): `C ∈ M_{i-1}` guard in `Theorem 9.1`;
- `[PM23-E6]` (`pm23_e6_polarity_domain_and_bsw_witnesses`, `liftLKMinusTree`, `plugLKMinusTree`,
  `pm23_thm9_3_lk_bsw_width_to_size`): restriction polarity, `c < 2n` guard, and rational Bernoulli
  `BSW` without `ln`. -/
theorem pm23_errata_and_witnesses_pillar :
    (type_of% @pm23_e1_alpha_in_S_witness) ∧
    (type_of% @pm23_e2_k0_empty_clause_counterexample) ∧
    (type_of% @pm23_e3_disjProd_subadditivity_witness) ∧
    (type_of% @pm23_e4_dagRes_disjProd_width_witness) ∧
    (type_of% @pm23_e5_redownload_counterexample) ∧
    (type_of% @pm23_e6_polarity_domain_and_bsw_witnesses) ∧
    (type_of% @pm23_thm4_1_synthetically_k_consistent_iff) ∧
    (type_of% @pm23_thm6_1_dyn_sat_iff) ∧
    (type_of% @pm23_lem7_1_lk_width_disjProd) ∧
    (type_of% @pm23_lem7_2_dagRes_disjProd) ∧
    (type_of% @pm23_thm9_1_cspace_ge_lk_width) ∧
    (type_of% @pm23_thm9_3_lk_bsw_width_to_size) :=
  ⟨@pm23_e1_alpha_in_S_witness,
   @pm23_e2_k0_empty_clause_counterexample,
   @pm23_e3_disjProd_subadditivity_witness,
   @pm23_e4_dagRes_disjProd_width_witness,
   @pm23_e5_redownload_counterexample,
   @pm23_e6_polarity_domain_and_bsw_witnesses,
   @pm23_thm4_1_synthetically_k_consistent_iff,
   @pm23_thm6_1_dyn_sat_iff,
   @pm23_lem7_1_lk_width_disjProd,
   @pm23_lem7_2_dagRes_disjProd,
   @pm23_thm9_1_cspace_ge_lk_width,
   @pm23_thm9_3_lk_bsw_width_to_size⟩

/-! ## Section 3: Proof-Space & Pebble-Duality Bridge (`GKT`, `BG`, `SA`) -/

/-- **Cut-Free Sequent, `PCR` Space, & Width-Duality Bridge (`pm23_proof_space_and_width_bridge`):**
unites Papamakarios's four pillars (`PM '23`) with:
1. `GalesiKolodziejczykThapenPCRSpace` (`pcr_term_space_bounds_res_width`,
   `pcr_monomial_space_bounds_res_width`, `res_width_gt_implies_pcr_monomial_space_gt`, and
   `res_total_space_quadratic_in_width`), whose `W_R` upper-vs-lower asymmetry (`Theorem 8.2`
   exhibits `W_R = O(n)` vs `MSpace_F = Ω(n²)` over every field `[Field F]`),
2. `BonacinaGalesiMatchingFamiliesCore` (`bg_tracked_locality_lemma`,
   `bg_rat_expander_has_online_matching`, `bg_rat_expander_pcr_monomial_space_lb`), and
3. `ResolutionWidthGameAndSAAtlas` (`absrw_expander_kConsistency_and_monotone_lb`,
   `sa_kConsistency_width_sandwich`, `resolution_width_pebble_and_sa_atlas`). -/
theorem pm23_proof_space_and_width_bridge :
    (type_of% @pm23_sequent_width_dynsat_and_cspace_pillar) ∧
    (type_of% @pm23_disjunctive_product_and_mspace_pillar) ∧
    (type_of% @pm23_size_width_superpoly_and_dichotomy_pillar) ∧
    (type_of% @pm23_errata_and_witnesses_pillar) ∧
    (type_of% @pcr_term_space_bounds_res_width) ∧
    (type_of% @pcr_monomial_space_bounds_res_width) ∧
    (type_of% @res_width_gt_implies_pcr_monomial_space_gt) ∧
    (type_of% @res_total_space_quadratic_in_width) ∧
    (type_of% @bg_tracked_locality_lemma) ∧
    (type_of% @bg_rat_expander_has_online_matching) ∧
    (type_of% @bg_rat_expander_pcr_monomial_space_lb) ∧
    (type_of% @absrw_expander_kConsistency_and_monotone_lb) ∧
    (type_of% @sa_kConsistency_width_sandwich) ∧
    (type_of% @resolution_width_pebble_and_sa_atlas) :=
  ⟨pm23_sequent_width_dynsat_and_cspace_pillar,
   pm23_disjunctive_product_and_mspace_pillar,
   pm23_size_width_superpoly_and_dichotomy_pillar,
   pm23_errata_and_witnesses_pillar,
   @pcr_term_space_bounds_res_width,
   @pcr_monomial_space_bounds_res_width,
   @res_width_gt_implies_pcr_monomial_space_gt,
   @res_total_space_quadratic_in_width,
   @bg_tracked_locality_lemma,
   @bg_rat_expander_has_online_matching,
   @bg_rat_expander_pcr_monomial_space_lb,
   @absrw_expander_kConsistency_and_monotone_lb,
   @sa_kConsistency_width_sandwich,
   @resolution_width_pebble_and_sa_atlas⟩

/-! ## Section 4: Classical & Bounded-Arithmetic Barriers (`Zero Consistency`) & Capstone -/

/-- **Zero-Consistency Barrier Synthesis (`pm23_sequent_barriers_without_consistency`):**
connects `pm23_proof_space_and_width_bridge` to all classical and bounded-arithmetic barriers:
1. Razborov–Rudich Natural Proofs (`razborov_rudich_natural_proofs_barrier`,
   `razborov_rudich_barrier`),
2. Baker–Gill–Solovay Relativization & Aaronson–Wigderson Algebrization
   (`algebrization_prevents_p_eq_np_and_p_neq_np`, `three_barriers_p_vs_np_synthesis`), and
3. Krajíček–Pich `V⁰` / `VTC⁰` / `VNC¹` Bounded-Arithmetic Unprovability
   (`vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`,
   `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`,
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`),
requiring **no** `Peano` consistency assumption. -/
theorem pm23_sequent_barriers_without_consistency :
    (type_of% @pm23_proof_space_and_width_bridge) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_barrier) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) :=
  ⟨pm23_proof_space_and_width_bridge,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.razborov_rudich_barrier,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-- **Final Grand Capstone (`pm23_four_barrier_and_escape_route_capstone`):**
unites `pm23_sequent_barriers_without_consistency` with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single final capstone. -/
theorem pm23_four_barrier_and_escape_route_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @pm23_sequent_barriers_without_consistency) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨pm23_sequent_barriers_without_consistency,
   fun {_} => PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.CutFreeSequentVsResolutionSepAtlas
