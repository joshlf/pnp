/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CookKrajicekPHCollapsesFromBA
import PNP.Pi2AdviceVsSigma2Uniform
import PNP.CircuitLowerBoundUnprovabilityAtlas

/-!
# Atlas: Consequences of the Provability of `NP ⊆ P/poly` (Cook & Krajíček 2007)

This capstone atlas unifies our mechanization of Stephen Cook & Jan Krajíček,
*"Consequences of the Provability of `NP ⊆ P/poly`"*, *The Journal of Symbolic Logic*
**72**(4):1353–1371 (2007), `doi:10.2178/jsl/1203350791`, across the four-module chain:

- `PNP.ProofSystemsWithAdviceCore` (`InPWithAdvice`, `InNPWithAdvice`, `InCoNPWithAdvice` for
  `0`, `O(1)`, `O(log n)`, and `poly(n)` advice; generalized Cook–Reckhow propositional proof
  systems with advice `AdviceProofSystem` / `ProperAdviceProofSystem`; Boolean Hierarchy
  `InBM_BH` and `nestedBHChain`; adaptive `NP`-oracle classes `InBM_PNPLog` and `InBM_PNP`;
  and the full inclusion chain `P ⊆ NP, coNP ⊆ BH ⊆ P^{NP[log n]} ⊆ P^{NP} ⊆ Σ^p_2 ∩ Π^p_2`),
- `PNP.CookKrajicekKPTAdviceCollapse` (`SoundWitnessCircuit`, `ConstructiveKarpLipton.InPPoly`
  self-reduction witness-packet bridge, `KPTCircuitProtocol` and `OracleCircuitFinder`, exact
  maximality `exists_maxReachableRound` / `maxReachableRound_sound`, advice proof-system
  collapses for `PV`, `O(log n)`-round, and `poly(n)`-round protocols, and syntactic witnessing
  hooks from `PV1KPTProof`, `S12KPTProof`, and `S22Proof`),
- `PNP.CookKrajicekPHCollapsesFromBA` (uniform-length `Σ^p_2` Cook–Levin normal form,
  general `PH` collapse propagation, `PV` `k`-round `KPT` ⇒ `coNP ⊆ NP / O(1)` ∧ `PH = BH`,
  `S¹_2` `O(log n)`-round / `poly(n)`-round `KPT` & `FP^{NP[log n]}` ⇒ `coNP ⊆ NP / O(log n)` ∧
  `PH = P^{NP[log n]}`, `S²_2` `FP^{NP}` ⇒ `PH = P^{NP}`, and all contrapositive unprovability
  theorems),

together with the published companion libraries:

- `PNP.ConstructiveKarpLipton` (pure Boolean circuits `InPPoly` and constructive Karp–Lipton
  self-reduction),
- `PNP.OptimalProofSystems` (Cook–Reckhow equivalence and Krajíček–Pudlák optimality),
- `PNP.BoundedArithmeticCollapseTheorem` (`PV₁ ⊆ S¹₂ ⊆ T¹₂ ⊆ S²₂` hierarchy and KPT 1991
  collapse theorems),
- `PNP.Pi2AdviceVsSigma2Uniform` (fixed-degree `Π⁰₂` vs. class-level `Σ⁰₂` non-uniform advice
  separation in `Peano` / `Heyting`), and
- `PNP.CircuitLowerBoundUnprovabilityAtlas` (Razborov 1995 unprovability of circuit lower bounds
  `NP ⊈ P/poly`, contrasting the two opposite directions of bounded-arithmetic independence).

## Unconditional vs. Conditional Summary & Honest Scope

1. **Unconditional theorems:**
   - All generalized Cook–Reckhow equivalences with advice (`0`, `O(1)`, `O(log n)`, `poly(n)`),
     the Boolean Hierarchy characterization, and the entire complexity inclusion chain
     `P ⊆ NP, coNP ⊆ BH ⊆ P^{NP[log n]} ⊆ P^{NP} ⊆ Σ^p_2 ∩ Π^p_2` hold unconditionally over the
     explicit clocked `BinaryMachine` model.
   - All `KPT` maximality theorems, advice proof-system constructions, and `PH`-collapse
     implications (`PV ⇒ PH = BH`, `S¹_2 ⇒ PH = P^{NP[log n]}`, `S²_2 ⇒ PH = P^{NP}`) plus their
     contrapositive unprovability statements are unconditional theorems on the `KPTCircuitProtocol`
     and `OracleCircuitFinder` witnessing interfaces.
   - The syntactic witnessing extraction hooks (`pv1_kptProof_extracts_sat_student`,
     `s12_kptProof_extracts_bm_student`, `s22_proof_extracts_fpNP_circuit_witnesser`) are
     unconditional theorems of our explicit sequent calculi `PV1KPTProof`, `S12KPTProof`, and
     `S22Proof`.
2. **Conditional unprovability theorems (explicit complexity-theoretic hypotheses):**
   - Ruling out `PV` witnessing of `NP ⊆ P/poly` assumes `PH ≠ BH` (or `coNP ⊈ NP / O(1)`).
   - Ruling out `S¹_2` witnessing assumes `PH ≠ P^{NP[log n]}`.
   - Ruling out `S²_2` witnessing assumes `PH ≠ P^{NP}`.
   - Ruling out all three tiers simultaneously assumes `PH ⊈ Σ^p_2` (`PH` does not collapse to
     the second level).
3. **Transparent scope boundary:**
   - The three PH-collapse theorems operate on the exact semantic witnessing objects extracted
     from bounded-arithmetic proofs (`KPTCircuitProtocol` and `OracleCircuitFinder`); connecting
     arbitrary unencoded first-order sentences to those witnessing interfaces goes through the
     explicit syntactic bridges (`PV1SatCircuitFormula`, `S12KPTProof`, `S22Proof → FPNPFunc`).
   - Together with `CircuitLowerBoundUnprovabilityAtlas` (which shows conditional unprovability
     of `NP ⊈ P/poly` under strong PRGs/PRFs), this atlas illustrates the two-sided independence
     phenomenon of `NP ⊆ P/poly` in bounded arithmetic: neither `NP ⊆ P/poly` (if `PH` does not
     collapse) nor `NP ⊈ P/poly` (if strong PRFs exist) is expected to be provable in weak
     fragments of bounded arithmetic.
   - Neither `P` vs. `NP`, `NP` vs. `coNP`, `NP ⊆ P/poly`, nor any collapse or separation of the
     Polynomial Hierarchy is claimed unconditionally here.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NPInPPolyProvabilityAtlas

open PNP.ProofSystemsWithAdvice
open PNP.CookKrajicekKPTAdvice
open PNP.CookKrajicekPHCollapses
open PNP.ConstructiveKarpLipton (constructive_karp_lipton_word_packet)
open PNP.BoundedArithmeticCollapseTheorem (bounded_arithmetic_hierarchy_synthesis)
open PNP.Pi2AdviceVsSigma2Uniform (fixedSizeAdvice_conservativity classLevelPolyAdvice_separation)
open PNP.CircuitLowerBoundUnprovabilityAtlas (circuit_lower_bound_unprovability_grand_atlas)

/-! ## Section 1: Proof Systems with Advice, Boolean Hierarchy, & Inclusion Chain Tier -/

/-- **Tier 1 Atlas (Proof Systems with Advice & Clocked `BinaryMachine` Hierarchy):**
bundles the generalized Cook–Reckhow equivalences for `0`, `O(1)`, `O(log n)`, and `poly(n)`
advice (`AdviceProofSystem`, `ProperAdviceProofSystem`, and the zero-advice link to
`OptimalProofSystems`), the `NP`-with-advice normal forms, the Boolean Hierarchy (`InBM_BH`)
Boolean-combination characterization, complement closure of `BH` / `P^{NP[log n]}` / `P^{NP}`,
and the full inclusion chain `P ⊆ NP, coNP ⊆ BH ⊆ P^{NP[log n]} ⊆ P^{NP} ⊆ Σ^p_2 ∩ Π^p_2`. -/
theorem proof_systems_with_advice_and_hierarchy_atlas :
    (type_of% @inNPWithAdvice_zero_iff_inBM_SigmaP1) ∧
    (type_of% @inNPWithPolyAdvice_iff_inNPPoly) ∧
    (type_of% @inBM_SigmaP1_iff_inNP) ∧
    (type_of% coSatWord_inNPWithAdvice_iff_unSatWord) ∧
    (type_of% @inNPWithAdvice_iff_exists_polyBounded_adviceProofSystemFor) ∧
    (type_of% advice_zero_iff_coNP_eq_NP_and_cookReckhow) ∧
    (type_of% coNP_subset_NPWithConstAdvice_iff_exists_constAdviceProofSystem) ∧
    (type_of% coNP_subset_NPWithLogAdvice_iff_exists_logAdviceProofSystem) ∧
    (type_of% coNP_subset_NPWithPolyAdvice_iff_exists_polyAdviceProofSystem) ∧
    (type_of% @inBM_BH_iff_boolComb_sigmaP1) ∧
    (type_of% @inBM_BH_compl) ∧
    (type_of% @inBM_PNPLog_compl) ∧
    (type_of% @inBM_PNP_compl) ∧
    (type_of% @complexity_inclusion_chain) :=
  ⟨@inNPWithAdvice_zero_iff_inBM_SigmaP1,
   @inNPWithPolyAdvice_iff_inNPPoly,
   @inBM_SigmaP1_iff_inNP,
   coSatWord_inNPWithAdvice_iff_unSatWord,
   @inNPWithAdvice_iff_exists_polyBounded_adviceProofSystemFor,
   advice_zero_iff_coNP_eq_NP_and_cookReckhow,
   coNP_subset_NPWithConstAdvice_iff_exists_constAdviceProofSystem,
   coNP_subset_NPWithLogAdvice_iff_exists_logAdviceProofSystem,
   coNP_subset_NPWithPolyAdvice_iff_exists_polyAdviceProofSystem,
   @inBM_BH_iff_boolComb_sigmaP1,
   @inBM_BH_compl,
   @inBM_PNPLog_compl,
   @inBM_PNP_compl,
   @complexity_inclusion_chain⟩

/-! ## Section 2: `KPT` Maximality, Self-Reduction, Advice Collapses, & Syntactic Witnessing Tier -/

/-- **Tier 2 Atlas (`KPT` Witness-Circuit Maximality, Advice Proof Systems, & Syntactic Bridges):**
bundles the `ConstructiveKarpLipton.InPPoly satWord` self-reduction packet bridge, the exact
maximality engine (`exists_maxReachableRound`, `maxReachableRound_unique`,
`maxReachableRound_sound`, `maxReachableRound_decides_coSat`), the advice proof-system collapses
for `PV` (`⌈log₂ k⌉` bits; `k = 1 ⇒ coNP = NP`), `O(log n)`-round, and `poly(n)`-round protocols,
and the syntactic witnessing hooks from `PV1KPTProof`, `S12KPTProof`, `S22Proof`, and
`bounded_arithmetic_hierarchy_synthesis`. -/
theorem kpt_maximality_and_advice_collapse_atlas :
    (type_of% inPPoly_satWord_implies_exists_witness_packet) ∧
    (type_of% @constructive_karp_lipton_word_packet) ∧
    (type_of% @exists_maxReachableRound) ∧
    (type_of% @maxReachableRound_unique) ∧
    (type_of% @maxReachableRound_sound) ∧
    (type_of% @maxReachableRound_decides_coSat) ∧
    (type_of% @kpt_protocol_implies_advice_proof_system) ∧
    (type_of% @pv_kpt_implies_const_advice_collapse) ∧
    (type_of% pv_kpt_one_round_implies_coNP_eq_NP) ∧
    (type_of% @logRound_kpt_implies_log_advice_collapse) ∧
    (type_of% @polyRound_kpt_implies_log_advice_collapse) ∧
    (type_of% @pv1_kptProof_extracts_sat_student) ∧
    (type_of% @s12_kptProof_extracts_bm_student) ∧
    (type_of% @s22_proof_extracts_fpNP_circuit_witnesser) ∧
    (type_of% bounded_arithmetic_hierarchy_synthesis) :=
  ⟨inPPoly_satWord_implies_exists_witness_packet,
   @constructive_karp_lipton_word_packet,
   @exists_maxReachableRound,
   @maxReachableRound_unique,
   @maxReachableRound_sound,
   @maxReachableRound_decides_coSat,
   @kpt_protocol_implies_advice_proof_system,
   @pv_kpt_implies_const_advice_collapse,
   pv_kpt_one_round_implies_coNP_eq_NP,
   @logRound_kpt_implies_log_advice_collapse,
   @polyRound_kpt_implies_log_advice_collapse,
   @pv1_kptProof_extracts_sat_student,
   @s12_kptProof_extracts_bm_student,
   @s22_proof_extracts_fpNP_circuit_witnesser,
   bounded_arithmetic_hierarchy_synthesis⟩

/-! ## Section 3: `PH` Collapses, Conditional Unprovability, & Two-Sided Independence Duality Tier -/

/-- **Tier 3 Atlas (`PH` Collapses, Unprovability Contrapositives, & Two-Sided Independence):**
bundles all three flagship Cook–Krajíček (2007) Polynomial Hierarchy collapse theorems:
- `PV` (`k`-round `KPT`): `coNP ⊆ NP / O(1)` and `PH = Σ^p_2 = Π^p_2 = BH`,
- `S¹_2` (`O(log n)`- / `poly(n)`-round `KPT` & `FP^{NP[log n]}`): `coNP ⊆ NP / O(log n)` and
  `PH = Σ^p_2 = Π^p_2 = P^{NP[log n]}`,
- `S²_2` (`FP^{NP}`): `PH = Σ^p_2 = Π^p_2 = P^{NP}`,

together with all contrapositive unprovability theorems (including the simultaneous three-tier
obstruction from `PH ⊈ Σ^p_2`), the `Π⁰₂` fixed-degree vs. `Σ⁰₂` class-level advice separation
(`Pi2AdviceVsSigma2Uniform`), and Razborov's (1995) dual unprovability atlas for `NP ⊈ P/poly`
(`CircuitLowerBoundUnprovabilityAtlas`). -/
theorem ph_collapses_unprovability_and_duality_atlas :
    (type_of% @pv_kpt_collapses_sigmaP2_to_BHLevel) ∧
    (type_of% @pv_kpt_collapses_PH_to_BH) ∧
    (type_of% constAdvice_monotone_eliminates_to_BH) ∧
    (type_of% @polyRound_kpt_collapses_sigmaP2_to_PNPLog) ∧
    (type_of% @s12_logRound_kpt_collapses_PH_to_PNPLog) ∧
    (type_of% @polyRound_kpt_collapses_PH_to_PNPLog) ∧
    (type_of% @oracleCircuitFinder_implies_advice_and_sigmaP2) ∧
    (type_of% @s12_oracleFinder_collapses_PH_to_PNPLog) ∧
    (type_of% @s22_oracleFinder_collapses_PH_to_PNP) ∧
    (type_of% ph_ne_BH_implies_no_pv_kpt_circuit_protocol) ∧
    (type_of% coNP_not_in_NPConst_implies_no_pv_kpt_circuit_protocol) ∧
    (type_of% ph_ne_PNPLog_implies_no_kpt_circuit_protocol) ∧
    (type_of% ph_ne_PNPLog_implies_no_s12_oracleFinder) ∧
    (type_of% ph_ne_PNP_implies_no_s22_oracleFinder) ∧
    (type_of% ph_not_in_sigmaP2_rules_out_all_three_tiers) ∧
    (type_of% fixedSizeAdvice_conservativity) ∧
    (type_of% @classLevelPolyAdvice_separation) ∧
    (type_of% circuit_lower_bound_unprovability_grand_atlas) :=
  ⟨@pv_kpt_collapses_sigmaP2_to_BHLevel,
   @pv_kpt_collapses_PH_to_BH,
   constAdvice_monotone_eliminates_to_BH,
   @polyRound_kpt_collapses_sigmaP2_to_PNPLog,
   @s12_logRound_kpt_collapses_PH_to_PNPLog,
   @polyRound_kpt_collapses_PH_to_PNPLog,
   @oracleCircuitFinder_implies_advice_and_sigmaP2,
   @s12_oracleFinder_collapses_PH_to_PNPLog,
   @s22_oracleFinder_collapses_PH_to_PNP,
   ph_ne_BH_implies_no_pv_kpt_circuit_protocol,
   coNP_not_in_NPConst_implies_no_pv_kpt_circuit_protocol,
   ph_ne_PNPLog_implies_no_kpt_circuit_protocol,
   ph_ne_PNPLog_implies_no_s12_oracleFinder,
   ph_ne_PNP_implies_no_s22_oracleFinder,
   ph_not_in_sigmaP2_rules_out_all_three_tiers,
   fixedSizeAdvice_conservativity,
   @classLevelPolyAdvice_separation,
   circuit_lower_bound_unprovability_grand_atlas⟩

/-! ## Section 4: Grand Capstone Atlas -/

/-- **Grand Cook–Krajíček (2007) `NP ⊆ P/poly` Provability Atlas:**
unifies Tiers 1–3 (`proof_systems_with_advice_and_hierarchy_atlas`,
`kpt_maximality_and_advice_collapse_atlas`, and
`ph_collapses_unprovability_and_duality_atlas`), assembling the complete formalization of
Cook & Krajíček (*JSL* **72**(4):1353–1371, 2007) alongside the companion bounded-arithmetic,
Karp–Lipton, advice-conservativity, and Razborov (1995) lower-bound unprovability libraries. -/
theorem cook_krajicek_2007_grand_atlas :
    (type_of% proof_systems_with_advice_and_hierarchy_atlas) ∧
    (type_of% kpt_maximality_and_advice_collapse_atlas) ∧
    (type_of% ph_collapses_unprovability_and_duality_atlas) :=
  ⟨proof_systems_with_advice_and_hierarchy_atlas,
   kpt_maximality_and_advice_collapse_atlas,
   ph_collapses_unprovability_and_duality_atlas⟩

end PNP.NPInPPolyProvabilityAtlas
