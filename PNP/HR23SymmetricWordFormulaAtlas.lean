/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HR23SymFormulaCore
import PNP.HR23ComplexityGameCore
import PNP.HR23NonAbelianSimpleCore
import PNP.HR23CyclicPrimeCore
import PNP.HR23CyclicPrimePowerTheorem
import PNP.AllenderKouckyTC0Amplification
import PNP.IPSSuperlinearTC0WireLowerBound
import PNP.FMP82SymmetricFormulaLBTheorem
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# He–Rossman (2023) Symmetric Formula Lower Bounds for Iterated Permutation Multiplication Atlas

This zero-Mathlib synthesis atlas completes our six-module formalization of William He and
Benjamin Rossman, *Symmetric Formulas for Products of Permutations* (Proc. 14th Innovations in
Theoretical Computer Science Conference, ITCS 2023, LIPIcs vol. 251, pp. 68:1–68:19,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.68`; full version with Section 7 prime-power proof,
`https://doi.org/10.48550/arXiv.2211.15520`), covering Sections 1–7 with zero black-box
assumptions and no dependence on the Classification of Finite Simple Groups (CFSG):

1. **Tight Symmetric Formula Upper/Lower Bounds & Complexity Landscape Bridges (`Section 1`):**
   - `hr23_tight_upper_and_lower_bounds_bridge`: unites the `S_n^{k-1}`-invariant `AC_d` and
     `TC_d` upper bounds (`Lemma 7`, `Corollary 8`), the subgroup-lattice complexity game `β`
     (`Lemma 10`, integer-`m` `Lemma 11`), Goursat's Lemma and CFSG-free `Corollary 19`,
     non-abelian simple group `Theorem 23`, prime cyclic `C_p` `Theorem 29`, prime-power `C_q`
     `Theorem 36` / `Theorem 4`, unified simple group `Theorem 3`, symmetric group `Theorem 2`,
     and transitive subgroup `Corollary 5`.
   - `hr23_allender_koucky_ips_fmp82_bridge`: links He–Rossman's tight `G^{k-1}`-invariant
     `TC_d`/`AC_d` lower bounds for `Word_{S_n, k}` and `Word_{C_q, k}` to:
     - Allender–Koucký (`CCC 2008` / `J. ACM 2010`) `TC⁰` wire/size amplification for
       `wordProblemS5Word` (`inTC0_s5_iff_bfvp_iff_nc1_sub_tc0`,
       `allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1`),
     - Impagliazzo–Paturi–Saks (`STOC 1993` / `SIAM J. Comput. 1997`) superlinear `TC⁰` wire
       lower bounds for `PARITY_n` (`ips_parity_depth_d_superlinear_wire_lb`,
       `depth2_parity_edge_cut_tradeoff`), and
     - Fischer–Meyer–Paterson (`SIAM J. Comput. 1982`) symmetric `B₂`-formula lower bounds and
       dichotomy (`fmp82_majority_b2_formula_lb`, `fmp82_symmetric_dichotomy`,
       `fmp82_parity_vs_maj_b2_separation`, `fmp82_parity_vs_mod3_b2_separation`).
2. **Concrete Witnesses & Complete Structural Repair Audit (`Section 2`):**
   - `hr23_concrete_witnesses`: kernel-checked arithmetic checkpoints paired with the formalized
     counterexamples and small-group results (`S_1` constant witness, `S_4` simple-subgroup order
     ceiling `≤ 3` + `C_4` `AC_d` lower bound, `Lemma 11` real-`m` refutation, and `Lemma 28`
     `𝔽_2^3` counterexample).
   - `hr23_all_structural_repairs_audit`: bundles every structural repair and falsification
     closure verified across Modules 1–5 (syntactic `Def 9` coordinate-stabilizer base case,
     integer-`m` `Lemma 11`, CFSG-free `Corollary 19` + `A_n`, rightward-induction `Lemmas 21–22`,
     inlined greedy-basis `Lemma 27`, repaired `Lemma 28`, shifted-diagonal → left-only bridge,
     direct `Lemma 34`, torsion-filtration `Lemma 35` & `Theorem 36`, and exact `S_n` `Theorem 2`
     case split `n ∈ {2, 3} ∪ {n ≥ 5}` vs `n = 1` vs `n = 4`).
3. **Peano-Free Four-Barrier Fence & Master `HR '23` Package (`Section 3`):**
   - `hr23_four_barriers_peano_free`, `HR23SymmetricWordFormulaPackage`, and
     `hr23_peano_free_master_atlas` over standard Lean foundations with zero Peano hypotheses.
4. **Strictly Isolated Peano-Consistent Grand Barrier Capstone (`Section 4`):**
   - `hr23_peano_consistent_grand_barrier_capstone` is the **sole** declaration across all six
     `HR '23` modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References

- William He and Benjamin Rossman (2023), *Symmetric Formulas for Products of Permutations*,
  Proc. 14th Innovations in Theoretical Computer Science Conference (ITCS 2023), LIPIcs vol. 251,
  pp. 68:1–68:19, `https://doi.org/10.4230/LIPIcs.ITCS.2023.68`.
- William He and Benjamin Rossman (2022/2023), *Symmetric Formulas for Products of Permutations*
  (full version including Section 7 prime-power proof),
  `https://doi.org/10.48550/arXiv.2211.15520`.
- Eric Allender and Michal Koucký (2008/2010), *Amplifying Lower Bounds by Means of
  Self-Reducibility*, CCC 2008 pp. 25–30 / J. ACM 57(3):Article 14, 2010.
- Russell Impagliazzo, Ramamohan Paturi, and Michael E. Saks (1993/1997), *Size-Depth Tradeoffs
  for Threshold Circuits*, STOC 1993 pp. 196–204 / SIAM J. Comput. 26(3):693–707, 1997.
- Michael J. Fischer, Albert R. Meyer, and Michael S. Paterson (1982), *Ω(n log n) Lower Bounds
  on Length of Boolean Formulas*, SIAM J. Comput. 11(3):416–427,
  `https://doi.org/10.1137/0211033`.
-/

set_option autoImplicit false

namespace PNP.HR23SymmetricWordFormulaAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.HR23SymFormulaCore
open PNP.HR23ComplexityGameCore
open PNP.HR23NonAbelianSimpleCore
open PNP.HR23CyclicPrimeCore
open PNP.HR23CyclicPrimePowerTheorem
open PNP.AllenderKouckyTC0Amplification
open PNP.IPSSuperlinearTC0WireLowerBound
open PNP.FMP82SymmetricFormulaLBTheorem

/-! ## Section 1: Tight Symmetric Formula Bounds & Complexity Landscape Bridges -/

section TightBoundsAndLandscapeBridges

/-- **Tight Symmetric Formula Upper & Lower Bounds Bridge (`HR '23` §§1–7):**
unites the constructive `S_n^{k-1}`-invariant `AC_d` / `TC_d` upper bounds (`hr23_lemma7_upper_bound`,
`hr23_corollary8_upper_bound`, `hr23_corollary8_log_depth`), the subgroup-lattice complexity game
(`hr23_lemma10_beta_le_leafSize`, `hr23_lemma10_betaInf_le_leafSize`,
`hr23_lemma11_depth_bound`, `hr23_lemma11_unbounded_bound`), Goursat's Lemma and CFSG-free
`Corollary 19` (`hr23_lemma14_goursat`, `hr23_corollary15_diag_maximal`,
`hr23_lemma17_normal_quotient_simple`, `hr23_corollary19_cfsg_free`), non-abelian simple group
`Theorem 23` (`hr23_theorem23_nonabelian_simple_tc_lb`, `hr23_an_tc_lb`, `hr23_sn_ge5_tc_lb`),
prime cyclic `C_p` `Theorem 29` (`hr23_theorem29_cp_tc_lb`), prime-power `C_q` `Theorem 36` /
`Theorem 4` (`hr23_theorem36_depth_lb`, `hr23_theorem36_unbounded_lb`, `hr23_theorem4_cq_ac_lb`),
unified simple group `Theorem 3` (`hr23_theorem3_simple_group_tc_lb`), symmetric group `Theorem 2`
(`hr23_theorem2_sn_tc_lb`, `hr23_theorem2_n4_tc_and_ac_lb`), and transitive subgroup `Corollary 5`
(`hr23_corollary5_transitive_subgroup_lb`). -/
theorem hr23_tight_upper_and_lower_bounds_bridge :
    (type_of% @hr23_lemma7_upper_bound) ∧
    (type_of% @hr23_corollary8_upper_bound) ∧
    (type_of% @hr23_corollary8_log_depth) ∧
    (type_of% @hr23_lemma10_beta_le_leafSize) ∧
    (type_of% @hr23_lemma10_betaInf_le_leafSize) ∧
    (type_of% @hr23_lemma11_depth_bound) ∧
    (type_of% @hr23_lemma11_unbounded_bound) ∧
    (type_of% @hr23_lemma14_goursat.{0, 0}) ∧
    (type_of% @hr23_corollary15_diag_maximal.{0}) ∧
    (type_of% @hr23_lemma17_normal_quotient_simple.{0, 0}) ∧
    (type_of% @hr23_corollary19_cfsg_free.{0}) ∧
    (type_of% @hr23_theorem23_nonabelian_simple_tc_lb) ∧
    (type_of% @hr23_theorem23_nonabelian_simple_ac_lb) ∧
    (type_of% @hr23_an_tc_lb) ∧
    (type_of% @hr23_sn_ge5_tc_lb) ∧
    (type_of% @hr23_theorem29_cp_tc_lb) ∧
    (type_of% @hr23_theorem36_depth_lb) ∧
    (type_of% @hr23_theorem36_unbounded_lb) ∧
    (type_of% @hr23_theorem4_cq_ac_lb) ∧
    (type_of% @hr23_theorem3_simple_group_tc_lb) ∧
    (type_of% @hr23_theorem2_sn_tc_lb) ∧
    (type_of% @hr23_theorem2_n4_tc_and_ac_lb) ∧
    (type_of% @hr23_corollary5_transitive_subgroup_lb) :=
  ⟨@hr23_lemma7_upper_bound,
   @hr23_corollary8_upper_bound,
   @hr23_corollary8_log_depth,
   @hr23_lemma10_beta_le_leafSize,
   @hr23_lemma10_betaInf_le_leafSize,
   @hr23_lemma11_depth_bound,
   @hr23_lemma11_unbounded_bound,
   @hr23_lemma14_goursat.{0, 0},
   @hr23_corollary15_diag_maximal.{0},
   @hr23_lemma17_normal_quotient_simple.{0, 0},
   @hr23_corollary19_cfsg_free.{0},
   @hr23_theorem23_nonabelian_simple_tc_lb,
   @hr23_theorem23_nonabelian_simple_ac_lb,
   @hr23_an_tc_lb,
   @hr23_sn_ge5_tc_lb,
   @hr23_theorem29_cp_tc_lb,
   @hr23_theorem36_depth_lb,
   @hr23_theorem36_unbounded_lb,
   @hr23_theorem4_cq_ac_lb,
   @hr23_theorem3_simple_group_tc_lb,
   @hr23_theorem2_sn_tc_lb,
   @hr23_theorem2_n4_tc_and_ac_lb,
   @hr23_corollary5_transitive_subgroup_lb⟩

/-- **Comparative `Allender–Koucký` / `IPS` / `FMP '82` Complexity Landscape Bridge:**
couples He–Rossman's tight `G^{k-1}`-invariant `TC_d`/`AC_d` lower bounds for `Word_{S_n, k}`
and `Word_{C_q, k}` (`hr23_sn_ge5_tc_lb`, `hr23_theorem29_cp_tc_lb`, `hr23_theorem4_cq_ac_lb`,
`hr23_theorem2_sn_tc_lb`) with:
- Allender–Koucký's `S_5`-word-problem `TC⁰` amplification (`inTC0_s5_iff_bfvp_iff_nc1_sub_tc0`,
  `inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires`,
  `allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1`), highlighting why dropping symmetry on
  `Word_{S_5, k}` separates `TC⁰` from `NC¹`;
- Impagliazzo–Paturi–Saks's superlinear `TC⁰` wire lower bounds for `PARITY_n` = `Word_{C_2, n}`
  (`ips_parity_depth_d_superlinear_wire_lb`, `depth2_parity_edge_cut_tradeoff`); and
- Fischer–Meyer–Paterson's unconditional symmetric `B₂`-formula lower bounds and dichotomy
  (`fmp82_majority_b2_formula_lb`, `fmp82_symmetric_dichotomy`,
  `fmp82_parity_vs_maj_b2_separation`, `fmp82_parity_vs_mod3_b2_separation`). -/
theorem hr23_allender_koucky_ips_fmp82_bridge :
    (type_of% @hr23_sn_ge5_tc_lb) ∧
    (type_of% @hr23_theorem29_cp_tc_lb) ∧
    (type_of% @hr23_theorem4_cq_ac_lb) ∧
    (type_of% @hr23_theorem2_sn_tc_lb) ∧
    (type_of% @inTC0_s5_iff_bfvp_iff_nc1_sub_tc0) ∧
    (type_of% @inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires) ∧
    (type_of% @allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1) ∧
    (type_of% @ips_parity_depth_d_superlinear_wire_lb) ∧
    (type_of% @depth2_parity_edge_cut_tradeoff) ∧
    (type_of% @fmp82_majority_b2_formula_lb) ∧
    (type_of% @fmp82_symmetric_dichotomy) ∧
    (type_of% @fmp82_parity_vs_maj_b2_separation) ∧
    (type_of% @fmp82_parity_vs_mod3_b2_separation) :=
  ⟨@hr23_sn_ge5_tc_lb,
   @hr23_theorem29_cp_tc_lb,
   @hr23_theorem4_cq_ac_lb,
   @hr23_theorem2_sn_tc_lb,
   inTC0_s5_iff_bfvp_iff_nc1_sub_tc0,
   inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires,
   allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1,
   @ips_parity_depth_d_superlinear_wire_lb,
   @depth2_parity_edge_cut_tradeoff,
   @fmp82_majority_b2_formula_lb,
   @fmp82_symmetric_dichotomy,
   fmp82_parity_vs_maj_b2_separation,
   fmp82_parity_vs_mod3_b2_separation⟩

end TightBoundsAndLandscapeBridges

/-! ## Section 2: Concrete Witnesses & Complete Structural Repair Audit -/

section ConcreteWitnessesAndAudit

/-- Kernel-checked arithmetic checkpoints and concrete small-group / counterexample witnesses
across Modules 1–5:
1. CFSG-free `A_5` threshold arithmetic (`2 * 5^2 ≤ 120`, `5^2 ≤ 60`) and `Lemma 11` real-`m`
   numeric counterexample check (`8978 < 10000`, `4 = 2^2`);
2. `S_1` constant-function witness refuting any naive `n ≥ 1` reading of `Theorem 2`
   (`hr23_theorem2_n1_counterexample`);
3. `S_4` simple-subgroup cardinality ceiling `|H| ≤ 3` (`hr23_s4_simple_subgroup_card_le_three`)
   and exact `n = 4` `TC_d` (`base 3`) + `AC_d` (`base 4`) lower bounds
   (`hr23_theorem2_n4_tc_and_ac_lb`);
4. `A_5` CFSG-free parameter witness (`hr23_an_cfsg_free_params`);
5. Real-`m` `Lemma 11` counterexample (`hr23_lemma11_real_m_counterexample`);
6. `𝔽_2^3` `Lemma 28` counterexample (`hr23_lemma28_f2_3_counterexample`). -/
theorem hr23_concrete_witnesses :
    (2 * 5 ^ 2 ≤ 120 ∧ 5 ^ 2 ≤ 60 ∧ 8978 < 10000 ∧ 4 = 2 ^ 2 ∧ 3 < 4) ∧
    (type_of% @hr23_theorem2_n1_counterexample) ∧
    (type_of% @hr23_s4_simple_subgroup_card_le_three) ∧
    (type_of% @hr23_theorem2_n4_tc_and_ac_lb) ∧
    (type_of% @hr23_an_cfsg_free_params) ∧
    (type_of% @hr23_lemma11_real_m_counterexample) ∧
    (type_of% @hr23_lemma28_f2_3_counterexample) :=
  ⟨by decide,
   @hr23_theorem2_n1_counterexample,
   @hr23_s4_simple_subgroup_card_le_three,
   @hr23_theorem2_n4_tc_and_ac_lb,
   @hr23_an_cfsg_free_params,
   hr23_lemma11_real_m_counterexample,
   hr23_lemma28_f2_3_counterexample⟩

/-- **Complete Structural Repair & Falsification-Closure Audit (`hr23_all_structural_repairs_audit`):**
bundles every verified structural repair and counterexample closure across Modules 1–5:
1. **Syntactic `Def 9` Coordinate-Stabilizer Base Case (`Lemma 10`):** requires `H = coordStab Q i`
   for `d = 0` to eliminate unverified orbit-compression assumptions on `TCFormula`
   (`hr23_lemma10_beta_le_leafSize`);
2. **Integer-`m` `Lemma 11` Repair & Real-`m` Counterexample:** `hr23_lemma11_real_m_counterexample`
   refutes `m - 1 ≥ log₂ m` for real `m ∈ (1, 2)`, while `hr23_logb2_le_sub_one`,
   `hr23_lemma11_depth_bound`, and `hr23_lemma11_unbounded_bound` close the exact integer-`m`
   inequality;
3. **CFSG-Free `Corollary 19` & `A_n` (`n ≥ 5`):** replaces any CFSG citation with the direct
   `c^2 ≤ |G| ∧ ∀ A < ⊤, c ≤ A.index` theorem (`hr23_corollary19_cfsg_free`,
   `hr23_an_cfsg_free_params`), yielding `hr23_an_tc_lb` and `hr23_sn_ge5_tc_lb`;
4. **Exact Stabilizer & Rightward-Induction `Lemmas 20–22`:** proves exact stabilizer equality
   `Stab_Q(Word_{G,k}) = G^{k-1}` (`hr23_funcStab_wordFn_eq_shiftedDiag`), `hr23_lemma20_coordStab`,
   `hr23_lemma21_item_i`, and `interval_split_pigeonhole` + `hr23_lemma22_item_ii`;
5. **Inlined Greedy-Basis `Lemma 27` & Repaired `Lemma 28`:** proves `hr23_lemma27_greedy_basis`
   directly over `𝔽_p^k`, refutes the raw `Lemma 28` wording via `hr23_lemma28_f2_3_counterexample`,
   and closes the repaired `∀ V' > V` covering form (`hr23_lemma28_inf_repaired`,
   `hr23_lemma28_iInf`);
6. **Shifted-Diagonal → Left-Only Bridge (`collapseOrbit_bridge`):** preserves leaf size, depth,
   evaluation, and equivariance exactly across `C_q` orbits (`hr23_lemma25_cp_coordStab`,
   `hr23_lemma26_cp_normalCore_eq`, `hr23_theorem29_cp_beta_lb`);
7. **Prime-Power `C_q` Section 7 Repairs (`Lemmas 34–35` & `Theorem 36`):** direct `depth = 0`
   `ACFormula` literal evaluation (`hr23_lemma34_depth0_ac`), torsion-filtration cardinality bound
   (`hr23_lemma35_card_le_q_pow_finrank`, `hr23_lemma35_finrank_ge_of_card_ge`), and
   `Nat.card H / q^{dim V_H}`-normalized `Theorem 36` (`hr23_theorem36_depth_lb`,
   `hr23_theorem36_unbounded_lb`, `hr23_theorem4_cq_ac_lb`);
8. **Exact `S_n` `Theorem 2` Case Split & Abelian-Simple Reduction:** `abelian_simple_cyclic_prime`,
   `hr23_theorem3_simple_group_tc_lb`, `hr23_theorem2_sn_tc_lb` (`n ∈ {2, 3} ∪ {n ≥ 5}`),
   `hr23_theorem2_n1_counterexample`, `hr23_theorem2_n4_tc_and_ac_lb`, and
   `hr23_s4_simple_subgroup_card_le_three`. -/
theorem hr23_all_structural_repairs_audit :
    (type_of% @hr23_lemma10_beta_le_leafSize) ∧
    (type_of% @hr23_logb2_le_sub_one) ∧
    (type_of% @hr23_lemma11_real_m_counterexample) ∧
    (type_of% @hr23_lemma11_unbounded_bound) ∧
    (type_of% @hr23_corollary19_cfsg_free.{0}) ∧
    (type_of% @hr23_an_cfsg_free_params) ∧
    (type_of% @hr23_funcStab_wordFn_eq_shiftedDiag) ∧
    (type_of% @hr23_lemma20_coordStab) ∧
    (type_of% @hr23_lemma21_item_i) ∧
    (type_of% @interval_split_pigeonhole) ∧
    (type_of% @hr23_lemma22_item_ii) ∧
    (type_of% @hr23_lemma27_greedy_basis) ∧
    (type_of% @hr23_lemma28_f2_3_counterexample) ∧
    (type_of% @hr23_lemma28_inf_repaired) ∧
    (type_of% @hr23_lemma28_iInf) ∧
    (type_of% @collapseOrbit_bridge) ∧
    (type_of% @hr23_lemma25_cp_coordStab) ∧
    (type_of% @hr23_lemma26_cp_normalCore_eq) ∧
    (type_of% @hr23_lemma34_depth0_ac) ∧
    (type_of% @hr23_lemma35_card_le_q_pow_finrank) ∧
    (type_of% @hr23_lemma35_finrank_ge_of_card_ge) ∧
    (type_of% @hr23_theorem36_depth_lb) ∧
    (type_of% @hr23_theorem36_unbounded_lb) ∧
    (type_of% @abelian_simple_cyclic_prime) ∧
    (type_of% @hr23_theorem2_n1_counterexample) ∧
    (type_of% @hr23_theorem2_n4_tc_and_ac_lb) ∧
    (type_of% @hr23_s4_simple_subgroup_card_le_three) :=
  ⟨@hr23_lemma10_beta_le_leafSize,
   @hr23_logb2_le_sub_one,
   hr23_lemma11_real_m_counterexample,
   @hr23_lemma11_unbounded_bound,
   @hr23_corollary19_cfsg_free.{0},
   @hr23_an_cfsg_free_params,
   @hr23_funcStab_wordFn_eq_shiftedDiag,
   @hr23_lemma20_coordStab,
   @hr23_lemma21_item_i,
   @interval_split_pigeonhole,
   @hr23_lemma22_item_ii,
   @hr23_lemma27_greedy_basis,
   hr23_lemma28_f2_3_counterexample,
   @hr23_lemma28_inf_repaired,
   @hr23_lemma28_iInf,
   @collapseOrbit_bridge,
   @hr23_lemma25_cp_coordStab,
   @hr23_lemma26_cp_normalCore_eq,
   @hr23_lemma34_depth0_ac,
   @hr23_lemma35_card_le_q_pow_finrank,
   @hr23_lemma35_finrank_ge_of_card_ge,
   @hr23_theorem36_depth_lb,
   @hr23_theorem36_unbounded_lb,
   @abelian_simple_cyclic_prime,
   @hr23_theorem2_n1_counterexample,
   @hr23_theorem2_n4_tc_and_ac_lb,
   @hr23_s4_simple_subgroup_card_le_three⟩

end ConcreteWitnessesAndAudit

/-! ## Section 3: Peano-Free Four-Barrier Fence & Master `HR '23` Package -/

section PeanoFreeAtlas

/-- **Peano-Free Four-Barrier Fence (`hr23_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem hr23_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **He–Rossman (2023) Symmetric Formulas for Products of Permutations** package uniting
all core theorems across Modules 1–6: `S_n^{k-1}`-invariant `AC_d`/`TC_d` upper bounds
(`Lemma 7`, `Corollary 8`), the subgroup-lattice complexity game (`Lemmas 10–11`), CFSG-free
Goursat / `Corollary 19` and non-abelian simple `Theorem 23`, prime cyclic `C_p` `Theorem 29`,
prime-power `C_q` Section 7 `Theorem 36` & `Theorem 4`, unified simple group `Theorem 3`,
repaired symmetric group `Theorem 2`, transitive subgroup `Corollary 5`, complexity landscape
bridges (`Allender–Koucký`, `IPS`, `FMP '82`), concrete witnesses, structural repair audit, and
the Peano-free four-barrier fence. -/
structure HR23SymmetricWordFormulaPackage : Prop where
  -- Module 1: Symmetric formula quotient, `Equiv.Perm` action, `Word_{G,k}`, `Lemma 7`, `Cor 8`.
  lemma7UpperBound : type_of% @hr23_lemma7_upper_bound
  corollary8UpperBound : type_of% @hr23_corollary8_upper_bound
  corollary8LogDepth : type_of% @hr23_corollary8_log_depth
  -- Module 2: Subgroup-lattice complexity game `β` (`Lemma 10`, integer-`m` `Lemma 11`).
  lemma10BetaLb : type_of% @hr23_lemma10_beta_le_leafSize
  lemma10BetaInfLb : type_of% @hr23_lemma10_betaInf_le_leafSize
  lemma11DepthBound : type_of% @hr23_lemma11_depth_bound
  lemma11UnboundedBound : type_of% @hr23_lemma11_unbounded_bound
  lemma11RealMCounterexample : type_of% @hr23_lemma11_real_m_counterexample
  -- Module 3: CFSG-free Goursat / `Corollary 19`, `Lemmas 20–22`, `Theorem 23`, `A_n`/`S_n`.
  lemma14Goursat : type_of% @hr23_lemma14_goursat.{0, 0}
  corollary15DiagMaximal : type_of% @hr23_corollary15_diag_maximal.{0}
  lemma17NormalQuotient : type_of% @hr23_lemma17_normal_quotient_simple.{0, 0}
  corollary19CfsgFree : type_of% @hr23_corollary19_cfsg_free.{0}
  theorem23NonAbelianSimpleTC : type_of% @hr23_theorem23_nonabelian_simple_tc_lb
  theorem23NonAbelianSimpleAC : type_of% @hr23_theorem23_nonabelian_simple_ac_lb
  anTcLb : type_of% @hr23_an_tc_lb
  snGe5TcLb : type_of% @hr23_sn_ge5_tc_lb
  -- Module 4: `𝔽_p^k` annihilator duality, `Lemmas 25–28`, left-only bridge, `C_p` `Theorem 29`.
  lemma27GreedyBasis : type_of% @hr23_lemma27_greedy_basis
  lemma28InfRepaired : type_of% @hr23_lemma28_inf_repaired
  lemma28Counterexample : type_of% @hr23_lemma28_f2_3_counterexample
  collapseOrbitBridge : type_of% @collapseOrbit_bridge
  theorem29CpTcLb : type_of% @hr23_theorem29_cp_tc_lb
  -- Module 5: Prime-power `C_q` Section 7 (`Lemmas 34–35`, `Thm 36`, `Thm 4`) & `Thms 2, 3`, `Cor 5`.
  lemma34Depth0AC : type_of% @hr23_lemma34_depth0_ac
  lemma35CardBound : type_of% @hr23_lemma35_card_le_q_pow_finrank
  theorem36DepthLb : type_of% @hr23_theorem36_depth_lb
  theorem36UnboundedLb : type_of% @hr23_theorem36_unbounded_lb
  theorem4CqAcLb : type_of% @hr23_theorem4_cq_ac_lb
  theorem3SimpleGroupTcLb : type_of% @hr23_theorem3_simple_group_tc_lb
  theorem2SnTcLb : type_of% @hr23_theorem2_sn_tc_lb
  theorem2N4TcAndAcLb : type_of% @hr23_theorem2_n4_tc_and_ac_lb
  s4SimpleSubgroupCeiling : type_of% @hr23_s4_simple_subgroup_card_le_three
  corollary5TransitiveLb : type_of% @hr23_corollary5_transitive_subgroup_lb
  -- Module 6: Tight bounds bridge, `Allender–Koucký`/`IPS`/`FMP '82` bridge, witnesses, audit, fence.
  tightBoundsBridge : type_of% @hr23_tight_upper_and_lower_bounds_bridge
  complexityLandscapeBridge : type_of% @hr23_allender_koucky_ips_fmp82_bridge
  concreteWitnesses : type_of% @hr23_concrete_witnesses
  structuralRepairsAudit : type_of% @hr23_all_structural_repairs_audit
  fourBarriersPeanoFree : type_of% @hr23_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`hr23_peano_free_master_atlas`):**
verified inhabitant of `HR23SymmetricWordFormulaPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem hr23_peano_free_master_atlas : HR23SymmetricWordFormulaPackage where
  lemma7UpperBound := @hr23_lemma7_upper_bound
  corollary8UpperBound := @hr23_corollary8_upper_bound
  corollary8LogDepth := @hr23_corollary8_log_depth
  lemma10BetaLb := @hr23_lemma10_beta_le_leafSize
  lemma10BetaInfLb := @hr23_lemma10_betaInf_le_leafSize
  lemma11DepthBound := @hr23_lemma11_depth_bound
  lemma11UnboundedBound := @hr23_lemma11_unbounded_bound
  lemma11RealMCounterexample := hr23_lemma11_real_m_counterexample
  lemma14Goursat := @hr23_lemma14_goursat.{0, 0}
  corollary15DiagMaximal := @hr23_corollary15_diag_maximal.{0}
  lemma17NormalQuotient := @hr23_lemma17_normal_quotient_simple.{0, 0}
  corollary19CfsgFree := @hr23_corollary19_cfsg_free.{0}
  theorem23NonAbelianSimpleTC := @hr23_theorem23_nonabelian_simple_tc_lb
  theorem23NonAbelianSimpleAC := @hr23_theorem23_nonabelian_simple_ac_lb
  anTcLb := @hr23_an_tc_lb
  snGe5TcLb := @hr23_sn_ge5_tc_lb
  lemma27GreedyBasis := @hr23_lemma27_greedy_basis
  lemma28InfRepaired := @hr23_lemma28_inf_repaired
  lemma28Counterexample := hr23_lemma28_f2_3_counterexample
  collapseOrbitBridge := @collapseOrbit_bridge
  theorem29CpTcLb := @hr23_theorem29_cp_tc_lb
  lemma34Depth0AC := @hr23_lemma34_depth0_ac
  lemma35CardBound := @hr23_lemma35_card_le_q_pow_finrank
  theorem36DepthLb := @hr23_theorem36_depth_lb
  theorem36UnboundedLb := @hr23_theorem36_unbounded_lb
  theorem4CqAcLb := @hr23_theorem4_cq_ac_lb
  theorem3SimpleGroupTcLb := @hr23_theorem3_simple_group_tc_lb
  theorem2SnTcLb := @hr23_theorem2_sn_tc_lb
  theorem2N4TcAndAcLb := @hr23_theorem2_n4_tc_and_ac_lb
  s4SimpleSubgroupCeiling := @hr23_s4_simple_subgroup_card_le_three
  corollary5TransitiveLb := @hr23_corollary5_transitive_subgroup_lb
  tightBoundsBridge := hr23_tight_upper_and_lower_bounds_bridge
  complexityLandscapeBridge := hr23_allender_koucky_ips_fmp82_bridge
  concreteWitnesses := hr23_concrete_witnesses
  structuralRepairsAudit := hr23_all_structural_repairs_audit
  fourBarriersPeanoFree := hr23_four_barriers_peano_free

end PeanoFreeAtlas

/-! ## Section 4: Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Peano Capstone (`hr23_peano_consistent_grand_barrier_capstone`):**
the **sole** declaration across all six `HR '23` modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem hr23_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    HR23SymmetricWordFormulaPackage ∧
      (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨hr23_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.HR23SymmetricWordFormulaAtlas
