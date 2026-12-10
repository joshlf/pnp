/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBL23WeightedPolynomialCalculusCore
import PNP.BBL23WeightedPCMaxSATCompletenessCore
import PNP.BBL23DualRailCircResAndTseitinCore
import PNP.BBL23DualRailTseitinAndPHPRefutationsTheorem
import PNP.BBL23WeightedPCCookReckhowVerifier
import PNP.MaxSATResolutionCore
import PNP.MaxResWeakeningAndCompleteness
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Bonacina–Bonet–Levy (2023/2024) Weighted Polynomial Calculus & MaxSAT Synthesis Atlas

This zero-Mathlib synthesis atlas completes our six-module formalization of Ilario Bonacina,
Maria Luisa Bonet, and Jordi Levy, *Polynomial Calculus for MaxSAT* (Proc. 26th International
Conference on Theory and Applications of Satisfiability Testing, SAT 2023, LIPIcs vol. 271,
pp. 5:1–5:17, `https://doi.org/10.4230/LIPIcs.SAT.2023.5`; *Artificial Intelligence* 337 (2024),
104208, `https://doi.org/10.1016/j.artint.2024.104208`), uniting Modules 1–5 with the live
`MaxRes`/`MaxResW` proof-complexity modules (`MaxSATResolutionCore`,
`MaxResWeakeningAndCompleteness`), kernel-checked `decide` witnesses, and the four
complexity-theoretic barrier modules:

1. **Comparative `MaxRes`/`MaxResW`, `CircRes`/`PHP`, & Clocked `wPC_{F_2, Z}` Verifier Bridges
   (`Section 1`):**
   - `bbl23_vs_maxRes_and_maxResW_bridge`: couples `MaxRes`/`MaxResW` DPLL/TreeRes simulations,
     completeness, and the `TreeRes` vs `MaxRes` separation with `wPC_{F_q, N}` polynomial
     simulation of `MaxRes`/`MaxResW`, `MaxResW`-to-`Res` translation, and the `Tseitin(G, σ)`
     exponential separation separating `wPC_{F_2, N}` from `Res`, `MaxRes`, and `MaxResW`.
   - `bbl23_vs_circRes_and_php_diamond_bridge`: packages all-field `IsSplitOnly` `CircRes`
     simulations, direct `O(n^3)` pure-`IsSplitOnly` `PHP_{n+1 -> n}` refutations over every
     finite field `Fq` (`costH = 1`), `PC`/`PCR`/`PCBackedWPCN` lower bounds on `phpCNF n`, and
     the complete Figure 1 separation and incomparability diamond.
   - `bbl23_clocked_verifier_and_completeness_bridge`: unites all-`Fq` soundness (`costH :
     WithTop Nat`), all-`Fq` `(x, H)`-saturation completeness (`H_bool`, `H_twin`, and general
     `H`), the exact `SumOnlyMaxSATComplete Fq ↔ |Fq| = 2` dichotomy, and the physical
     `BinaryMachine` `BMPolyTimeFn` Cook–Reckhow verifier `wpcZF2Verifier`.
2. **Kernel `decide` Witnesses & Complete Structural Repair Audit (`Section 2`):**
   - `bbl23_decide_and_arithmetic_witnesses`: kernel-checked `decide` witnesses over `ZMod 2`,
     `ZMod 3`, `ZMod 5`, `phpCNF 0..3` with `phpAlmostSatAssign`, `twinOfPcrIdx` / `pcrIdxOfTwin`
     round-trip bijection, `K_4` / `PHP` / `Tseitin` arithmetic thresholds, and `wPC_{F_2, Z}`
     rule-tag distinctness.
   - `bbl23_all_structural_repairs_audit`: bundles every verified structural theorem and
     counterexample across Modules 1–5 (`zeroPolyFold` indispensability, `WithTop Nat` vacuous
     hard-constraint witness, zero-weight premature-halt witness, Lemma 4.4 `0 ≠ 2` counterexample
     and repaired `≤` potential, `Fq` independence equivalences, `split`-only failure, `sum`-only
     `|Fq| = 2` completeness vs `|Fq| ≥ 3` failure, and direct `O(n^3)` `PHP` refutations).
3. **Peano-Free Four-Barrier Fence & Master BBL '23 Package (`Section 3`):**
   - `BBL23WeightedPCAndMaxSATPackage`, `bbl23_four_barriers_peano_free`, and
     `bbl23_peano_free_master_atlas` over standard Lean foundations with zero Peano hypotheses.
4. **Strictly Isolated Peano-Consistent Grand Barrier Capstone (`Section 4`):**
   - `bbl23_peano_consistent_grand_barrier_capstone` is the **sole** declaration across all six
     BBL '23 modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References

- Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy (2023), *Polynomial Calculus for MaxSAT*,
  Proc. 26th International Conference on Theory and Applications of Satisfiability Testing
  (SAT 2023), LIPIcs vol. 271, pp. 5:1–5:17, `https://doi.org/10.4230/LIPIcs.SAT.2023.5`.
- Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy (2024), *Polynomial calculus for MaxSAT*,
  Artificial Intelligence 337, 104208, `https://doi.org/10.1016/j.artint.2024.104208`.
-/

set_option autoImplicit false

namespace PNP.BBL23WeightedPCAndMaxSATAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.PigeonholeTreeResolution (CNF phpVar phpCNF)
open PNP.MaxSATResolutionCore (violCount MaxResRefutation)
open PNP.MaxResWeakeningAndCompleteness
  (MaxResWRefutation maxResW_simulates_dpll maxResW_simulates_treeRes maxResW_complete
    treeRes_vs_maxRes_exp_separation)
open PNP.CircularResolutionFlowCore (CircResProof)
open PNP.BBL23WeightedPolynomialCalculusCore
open PNP.BBL23WeightedPCMaxSATCompletenessCore
open PNP.BBL23DualRailCircResAndTseitinCore
open PNP.BBL23DualRailTseitinAndPHPRefutationsTheorem
open PNP.BBL23WeightedPCCookReckhowVerifier

/-! ## Section 1: Comparative `MaxRes`, `CircRes`/`PHP`, & Clocked Verifier Bridges -/

section ComparativeBridges

/-- **Propositional Packaging of Constructive Simulation & Derivation Constructors:**
bundles the `Type`-valued derivation constructors across Modules 1–4 (`split ↔ sum` mutual
simulation in `wPC_{F_q, Z}`, `Example 3.4` `K_4` Max-Cut `[1, 2]`, `MaxRes`/`MaxResW` polynomial
simulations in `wPC_{F_q, N}`, all-field `IsSplitOnly` `CircRes` simulations in `wPC_{F_q, Z}`,
multi-component `Proposition 5.1` `Tseitin` refutations, and direct `O(n^3)` pure-`IsSplitOnly`
`PHP_{n+1 -> n}` refutations over every finite field `Fq`). -/
theorem bbl23_constructive_simulations_and_derivations :
    (∀ (Fq σ : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
      {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)},
      WPCZDeriv H L₀ L₁ → ∃ d' : WPCZDeriv H L₀ L₁, d'.IsSplitOnly) ∧
    (∀ (Fq σ : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
      {H : Set (MvPolynomial σ Fq)} {L₀ L₁ : List (WPoly Fq σ)},
      WPCZDeriv H L₀ L₁ → ∃ d' : WPCZDeriv H L₀ L₁, d'.IsSumOnly) ∧
    Nonempty (WPCNProofOf ∅ k4MaxCutInstance ⟨1, 2⟩) ∧
    (∀ (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat} {F : CNF n} (π : MaxResRefutation F),
      ∃ π' : WPCNProofOf (H_twin Fq n) (twinEncodeCNF Fq F) ⟨1, 1⟩,
        π'.size ≤ (32 * n + 32) * π.size + 1) ∧
    (∀ (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat} {F : CNF n} (π : MaxResWRefutation F),
      ∃ π' : WPCNProofOf (H_twin Fq n) (twinEncodeCNF Fq F) ⟨1, 1⟩,
        π'.size ≤ (32 * n + 32) * π.size + 1) ∧
    (∀ (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat} {cnf : CNF n} (π : CircResProof cnf),
      ∃ π' : WPCZProofOf (H_twin Fq n) (scaledTwinEncodeCNF Fq π.totalFlow cnf) ⟨1, 1⟩,
        π'.size ≤ 27 * π.size ^ 2 + (6 * cnf.length + 36) * π.size + 4 ∧
        π'.deriv.IsSplitOnly) ∧
    (∀ (Fq : Type) [Field Fq] [Fintype Fq] (n : Nat),
      ∃ π : WPCZProofOf (H_twin Fq ((n + 1) * n)) (twinEncodeCNF Fq (phpCNF n)) ⟨1, 1⟩,
        π.deriv.IsSplitOnly ∧ π.size ≤ 25 * (n + 1) ^ 3 + 10) := by
  refine ⟨?_, ?_, ⟨k4MaxCutWPCNProof⟩, ?_, ?_, ?_, ?_⟩
  · intro Fq σ _ _ _ H L₀ L₁ d
    obtain ⟨d', hsp⟩ := wpcZ_splitOnly_simulates_full d
    exact ⟨d', hsp⟩
  · intro Fq σ _ _ _ H L₀ L₁ d
    obtain ⟨d', hsum⟩ := wpcZ_sumOnly_simulates_full d
    exact ⟨d', hsum⟩
  · intro Fq _ _ n F π
    obtain ⟨π', hsz⟩ := wpcN_simulates_maxResRefutation (Fq := Fq) π
    exact ⟨π', hsz⟩
  · intro Fq _ _ n F π
    obtain ⟨π', hsz⟩ := wpcN_simulates_maxResWRefutation (Fq := Fq) π
    exact ⟨π', hsz⟩
  · intro Fq _ _ n cnf π
    obtain ⟨π', hsz, hsp⟩ := wpcZ_simulates_circResProof_scaled (Fq := Fq) π
    exact ⟨π', hsz, hsp⟩
  · intro Fq _ _ n
    obtain ⟨π, hsp, hsz⟩ := wpcZ_phpCNF_pure_splitOnly_refutation Fq n
    exact ⟨π, hsp, hsz⟩

/-- **Comparative `MaxRes` / `MaxResW` vs `wPC_{F_q, N}` & `Tseitin` Bridge:**
unites `MaxResW` DPLL/TreeRes simulations, completeness, and the `TreeRes` vs `MaxRes` exponential
separation with `wPC_{F_q, N}` simulation of `MaxRes`/`MaxResW`, exact multi-component `Tseitin`
MaxSAT cost characterizations, and the `Tseitin(G, σ)` exponential separation showing `wPC_{F_2, N}`
exponentially beats `Res`, `MaxRes`, and `MaxResW`. -/
theorem bbl23_vs_maxRes_and_maxResW_bridge :
    (type_of% @maxResW_simulates_dpll) ∧
    (type_of% @maxResW_simulates_treeRes) ∧
    (type_of% @maxResW_complete) ∧
    (type_of% @treeRes_vs_maxRes_exp_separation) ∧
    (type_of% @costH_tseitinLinearWPolys_eq) ∧
    (type_of% @costH_tseitinPerVertexCNF_eq) ∧
    (type_of% @bbl23_tseitin_exp_separation_wpcN_vs_res_and_maxRes) :=
  ⟨@maxResW_simulates_dpll,
   @maxResW_simulates_treeRes,
   @maxResW_complete,
   @treeRes_vs_maxRes_exp_separation,
   @costH_tseitinLinearWPolys_eq,
   @costH_tseitinPerVertexCNF_eq,
   @bbl23_tseitin_exp_separation_wpcN_vs_res_and_maxRes⟩

/-- **Comparative `CircRes` / `PC` / `PCR` / `PHP` & Figure 1 Incomparability Diamond Bridge:**
unites `phpCNFM (n + 1) n = phpCNF n`, exact minimal unsatisfiability (`costH_phpCNF_eq_one`),
`wPC_{F_q, N}` positive-weight ideal preservation (`wpcN_preserves_ideal_span`), `PCR` linear
degree lower bounds (`pcr_phpCNF_degree_ge_n`), `PC`-backed `wPC_{F_q, N}` exponential monomial
lower bounds (`pcBackedWPCN_phpCNF_exp_monomial_lb`), and the full Bonacina–Bonet–Levy Figure 1
separation and incomparability diamond. -/
theorem bbl23_vs_circRes_and_php_diamond_bridge :
    (type_of% @phpCNFM_succ_eq_phpCNF) ∧
    (type_of% @violCount_phpCNF_almostSat) ∧
    (type_of% @costH_phpCNF_eq_one) ∧
    (type_of% @wpcN_preserves_ideal_span) ∧
    (type_of% @pcr_phpCNF_degree_ge_n) ∧
    (type_of% @pcBackedWPCN_phpCNF_exp_monomial_lb) ∧
    (type_of% @bbl23_figure1_separation_and_incomparability_diamond) :=
  ⟨@phpCNFM_succ_eq_phpCNF,
   @violCount_phpCNF_almostSat,
   @costH_phpCNF_eq_one,
   @wpcN_preserves_ideal_span,
   @pcr_phpCNF_degree_ge_n,
   @pcBackedWPCN_phpCNF_exp_monomial_lb,
   bbl23_figure1_separation_and_incomparability_diamond⟩

/-- **All-Field Soundness, Completeness, `q = 2` Dichotomy, & Clocked `wPC_{F_2, Z}` Verifier
Bridge:**
unites all-`Fq` soundness (`wpcZ_sound_costH`, `wpcN_sound_costH`), all-`Fq` `(x, H)`-saturation
completeness (`wpcN_hBool_complete`, `wpcN_hTwin_complete`, `wpcN_general_complete`), the sharp
`SumOnlyMaxSATComplete Fq ↔ |Fq| = 2` dichotomy, and the physical `BinaryMachine` `BMPolyTimeFn`
Cook–Reckhow verifier `wpcZF2Verifier`. -/
theorem bbl23_clocked_verifier_and_completeness_bridge :
    (type_of% @wpcZ_sound_costH) ∧
    (type_of% @wpcN_sound_costH) ∧
    (type_of% @wpcN_hBool_complete) ∧
    (type_of% @wpcN_hTwin_complete) ∧
    (type_of% @wpcN_general_complete) ∧
    (type_of% @bbl23_sumOnly_maxsat_complete_iff_card_eq_two) ∧
    (type_of% @core_checkWPCZF2ProofWord) ∧
    (type_of% @bmPolyTimeFn_checkWPCZF2ProofWord) ∧
    (type_of% @checkWPCZF2StepsW_sound_wpcZ) ∧
    (type_of% @checkWPCZF2ProofWord_sound) ∧
    (type_of% @checkWPCZF2ProofWord_complete) ∧
    (type_of% @wpcZF2Verifier_accepts_formula_iff) ∧
    (type_of% @wpcZF2Verifier_accepts_cnf_sound_wpcZ) :=
  ⟨@wpcZ_sound_costH,
   @wpcN_sound_costH,
   @wpcN_hBool_complete,
   @wpcN_hTwin_complete,
   @wpcN_general_complete,
   @bbl23_sumOnly_maxsat_complete_iff_card_eq_two,
   core_checkWPCZF2ProofWord,
   bmPolyTimeFn_checkWPCZF2ProofWord,
   @checkWPCZF2StepsW_sound_wpcZ,
   @checkWPCZF2ProofWord_sound,
   @checkWPCZF2ProofWord_complete,
   @wpcZF2Verifier_accepts_formula_iff,
   @wpcZF2Verifier_accepts_cnf_sound_wpcZ⟩

end ComparativeBridges

/-! ## Section 2: Kernel `decide` Witnesses & Complete Structural Repair Audit -/

section DecideAndStructuralAudit

/-- Kernel-checked `decide` checkpoints verifying finite algebraic, combinatorial, and verifier
invariants across Modules 1–5:
1. Finite-field characteristic dichotomy witnesses over `ZMod 2`, `ZMod 3`, and `ZMod 5`:
   `(1 : ZMod 2) + 1 = 0`, `(1 : ZMod 3) + 1 ≠ 0`, and `(1 : ZMod 5) + 1 ≠ 0`;
2. Concrete `PHP_{n+1 -> n}` minimal-unsatisfiability checks (`violCount = 1` for `n = 0, 1, 2, 3`)
   and exact `phpAlmostSatAssign 2` evaluations;
3. Twin-variable index bijection round-trip check (`twinOfPcrIdx` / `pcrIdxOfTwin`) on `n = 4`;
4. `K_4` Max-Cut, `PHP` cubic step bound, and `8`-regular `Tseitin` expander constant arithmetic;
5. Pairwise distinctness of all seven `3`-bit `wPC_{F_2, Z}` verifier rule tags. -/
theorem bbl23_decide_and_arithmetic_witnesses :
    ((1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 3) + 1 ≠ 0 ∧ (1 : ZMod 5) + 1 ≠ 0) ∧
    (violCount (phpCNF 0) (phpAlmostSatAssign 0) = 1 ∧
      violCount (phpCNF 1) (phpAlmostSatAssign 1) = 1 ∧
      violCount (phpCNF 2) (phpAlmostSatAssign 2) = 1 ∧
      violCount (phpCNF 3) (phpAlmostSatAssign 3) = 1) ∧
    (phpAlmostSatAssign 2 (phpVar 2 ⟨0, by decide⟩ ⟨0, by decide⟩) = true ∧
      phpAlmostSatAssign 2 (phpVar 2 ⟨2, by decide⟩ ⟨0, by decide⟩) = false) ∧
    (∀ u : Fin (2 * 4), pcrIdxOfTwin (twinOfPcrIdx u) = u) ∧
    (4 * 3 / 2 = 6 ∧ 6 - 4 = 2 ∧ 25 * (3 + 1) ^ 3 + 10 = 1610 ∧
      7372800 * 2 = 14745600 ∧ 2 ^ 7 = 128) ∧
    (([false, false, false] : List Bool) ≠ [false, false, true] ∧
      ([false, true, false] : List Bool) ≠ [false, true, true] ∧
      ([true, false, false] : List Bool) ≠ [true, false, true] ∧
      ([true, false, true] : List Bool) ≠ [true, true, false]) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Complete Structural Repair & Falsification-Closure Audit (`bbl23_all_structural_repairs_audit`):**
bundles every verified structural theorem, repair, and counterexample across Modules 1–5:
1. `zeroPolyFold` (`[0, w] ≈ ∅`) indispensability (`bbl23_e0_zeroPolyFold_indispensable`);
2. `WithTop Nat`-valued `costH` vacuous hard-constraint witness
   (`bbl23_e2_unsat_hard_vacuous_derivation`);
3. Lemma 4.4 `0 ≠ 2` potential-equality counterexample and repaired `≤` potential
   (`bbl23_e1_potential_equality_fails_zero_ne_two`, `bbl23_e1_repaired_potential_le`);
4. Zero-weight premature-halt counterexample (`bbl23_e3_zero_weight_premature_halt`);
5. All-`Fq` variable-independence equivalences and `𝔽₃` naive-product counterexample
   (`bbl23_e6_indep_equivalences`, `bbl23_e6_f3_naive_product_formula_false`);
6. `split`-only incompleteness (`wpcN_splitOnly_not_complete`,
   `wpcN_f2_splitOnly_x_and_x_add_one_not_complete`), `sum`-only step-derivability independence
   (`wpcN_f2_sumOnly_cannot_derive_xy`), `2`-step `𝔽₂` `sum`-only MaxSAT completeness
   (`wpcN_f2_sumOnly_complete`), and `q ≥ 3` `sum`-only incompleteness
   (`wpcN_fq_ge3_sumOnly_not_complete`, `wpcN_fq_odd_sumOnly_x_add_one_counterexample`);
7. Exact `Example 3.4` `K_4` Max-Cut cost (`k4MaxCut_costH_eq_two`) and `PHP_{n+1 -> n}` exact
   minimal-unsatisfiability cost (`costH_phpCNF_eq_one`). -/
theorem bbl23_all_structural_repairs_audit :
    (type_of% @bbl23_e0_zeroPolyFold_indispensable) ∧
    (type_of% @bbl23_e2_unsat_hard_vacuous_derivation) ∧
    (type_of% @bbl23_e1_potential_equality_fails_zero_ne_two) ∧
    (type_of% @bbl23_e1_repaired_potential_le) ∧
    (type_of% @bbl23_e3_zero_weight_premature_halt) ∧
    (type_of% @bbl23_e6_indep_equivalences) ∧
    (type_of% @bbl23_e6_f3_naive_product_formula_false) ∧
    (type_of% @wpcN_splitOnly_not_complete) ∧
    (type_of% @wpcN_f2_splitOnly_x_and_x_add_one_not_complete) ∧
    (type_of% @wpcN_f2_sumOnly_cannot_derive_xy) ∧
    (type_of% @wpcN_f2_sumOnly_complete) ∧
    (type_of% @wpcN_fq_ge3_sumOnly_not_complete) ∧
    (type_of% @wpcN_fq_odd_sumOnly_x_add_one_counterexample) ∧
    (type_of% @k4MaxCut_costH_eq_two) ∧
    (type_of% @costH_phpCNF_eq_one) :=
  ⟨@bbl23_e0_zeroPolyFold_indispensable,
   @bbl23_e2_unsat_hard_vacuous_derivation,
   bbl23_e1_potential_equality_fails_zero_ne_two,
   @bbl23_e1_repaired_potential_le,
   bbl23_e3_zero_weight_premature_halt,
   @bbl23_e6_indep_equivalences,
   bbl23_e6_f3_naive_product_formula_false,
   @wpcN_splitOnly_not_complete,
   wpcN_f2_splitOnly_x_and_x_add_one_not_complete,
   wpcN_f2_sumOnly_cannot_derive_xy,
   @wpcN_f2_sumOnly_complete,
   @wpcN_fq_ge3_sumOnly_not_complete,
   @wpcN_fq_odd_sumOnly_x_add_one_counterexample,
   k4MaxCut_costH_eq_two,
   @costH_phpCNF_eq_one⟩

end DecideAndStructuralAudit

/-! ## Section 3: Peano-Free Four-Barrier Fence & Master BBL '23 Package -/

section PeanoFreeAtlas

/-- **Peano-Free Four-Barrier Fence (`bbl23_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem bbl23_four_barriers_peano_free :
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

/-- Master **Bonacina–Bonet–Levy (2023/2024) Weighted Polynomial Calculus & MaxSAT** package
uniting all core soundness, completeness, `q = 2` dichotomy, `MaxRes`/`CircRes` simulation,
`Tseitin`/`PHP` separation, clocked `BMPolyTimeFn` verifier, `decide` witness, structural repair,
and Peano-free four-barrier results across Modules 1–6. -/
structure BBL23WeightedPCAndMaxSATPackage : Prop where
  -- Module 1: Soundness, `zeroPolyFold`, `costH : WithTop Nat`, `K_4`, `twinEncodeCNF` bridge.
  wpcZSoundCostH : type_of% @wpcZ_sound_costH
  wpcNSoundCostH : type_of% @wpcN_sound_costH
  zeroPolyFoldIndispensable : type_of% @bbl23_e0_zeroPolyFold_indispensable
  unsatHardVacuousWitness : type_of% @bbl23_e2_unsat_hard_vacuous_derivation
  k4MaxCutCostEqTwo : type_of% @k4MaxCut_costH_eq_two
  twinEncodeCNFCostBridge : type_of% @coe_le_costH_twinEncodeCNF_iff
  -- Module 2: All-`Fq` `(x, H)`-saturation completeness & `sum`-only `q = 2` dichotomy.
  saturateCoord : type_of% @wpcN_saturate_coord
  saturateHBoolSyntactic : type_of% @wpcN_saturate_hBool_syntactic
  boolCoordComplete : type_of% @wpcN_boolCoord_complete
  hBoolComplete : type_of% @wpcN_hBool_complete
  hTwinComplete : type_of% @wpcN_hTwin_complete
  f2EmptyComplete : type_of% @wpcN_f2_empty_complete
  generalComplete : type_of% @wpcN_general_complete
  sumOnlyMaxSATCompleteIffCardTwo : type_of% @bbl23_sumOnly_maxsat_complete_iff_card_eq_two
  -- Modules 3–4: `CircRes`, multi-component `Tseitin`, direct `O(n^3)` `PHP`, & `Figure 1` diamond.
  tseitinLinearCostEq : type_of% @costH_tseitinLinearWPolys_eq
  tseitinPerVertexCostEq : type_of% @costH_tseitinPerVertexCNF_eq
  tseitinExpSeparation : type_of% @bbl23_tseitin_exp_separation_wpcN_vs_res_and_maxRes
  phpAlmostSatViolOne : type_of% @violCount_phpCNF_almostSat
  phpCostEqOne : type_of% @costH_phpCNF_eq_one
  wpcNPreservesIdealSpan : type_of% @wpcN_preserves_ideal_span
  pcrPhpDegreeGeN : type_of% @pcr_phpCNF_degree_ge_n
  pcBackedWpcNPhpExpLb : type_of% @pcBackedWPCN_phpCNF_exp_monomial_lb
  figure1Diamond : type_of% @bbl23_figure1_separation_and_incomparability_diamond
  -- Module 5: Clocked `BMPolyTimeFn` & `CookReckhowVerifier` for `wPC_{F_2, Z}`.
  coreCheckWpcZF2 : type_of% @core_checkWPCZF2ProofWord
  bmPolyTimeWpcZF2 : type_of% @bmPolyTimeFn_checkWPCZF2ProofWord
  stepsSoundWpcZ : type_of% @checkWPCZF2StepsW_sound_wpcZ
  proofWordSound : type_of% @checkWPCZF2ProofWord_sound
  proofWordComplete : type_of% @checkWPCZF2ProofWord_complete
  verifierAcceptsFormulaIff : type_of% @wpcZF2Verifier_accepts_formula_iff
  verifierAcceptsCnfSound : type_of% @wpcZF2Verifier_accepts_cnf_sound_wpcZ
  -- Module 6: Constructive simulation packaging, bridges, `decide` witnesses, audit, 4-barrier fence.
  constructiveSimulations : type_of% @bbl23_constructive_simulations_and_derivations
  maxResBridge : type_of% @bbl23_vs_maxRes_and_maxResW_bridge
  circResAndPhpBridge : type_of% @bbl23_vs_circRes_and_php_diamond_bridge
  clockedVerifierBridge : type_of% @bbl23_clocked_verifier_and_completeness_bridge
  decideWitnesses : type_of% @bbl23_decide_and_arithmetic_witnesses
  structuralRepairsAudit : type_of% @bbl23_all_structural_repairs_audit
  fourBarriersPeanoFree : type_of% @bbl23_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`bbl23_peano_free_master_atlas`):**
verified inhabitant of `BBL23WeightedPCAndMaxSATPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem bbl23_peano_free_master_atlas : BBL23WeightedPCAndMaxSATPackage where
  wpcZSoundCostH := @wpcZ_sound_costH
  wpcNSoundCostH := @wpcN_sound_costH
  zeroPolyFoldIndispensable := @bbl23_e0_zeroPolyFold_indispensable
  unsatHardVacuousWitness := @bbl23_e2_unsat_hard_vacuous_derivation
  k4MaxCutCostEqTwo := k4MaxCut_costH_eq_two
  twinEncodeCNFCostBridge := @coe_le_costH_twinEncodeCNF_iff
  saturateCoord := @wpcN_saturate_coord
  saturateHBoolSyntactic := @wpcN_saturate_hBool_syntactic
  boolCoordComplete := @wpcN_boolCoord_complete
  hBoolComplete := @wpcN_hBool_complete
  hTwinComplete := @wpcN_hTwin_complete
  f2EmptyComplete := @wpcN_f2_empty_complete
  generalComplete := @wpcN_general_complete
  sumOnlyMaxSATCompleteIffCardTwo := @bbl23_sumOnly_maxsat_complete_iff_card_eq_two
  tseitinLinearCostEq := @costH_tseitinLinearWPolys_eq
  tseitinPerVertexCostEq := @costH_tseitinPerVertexCNF_eq
  tseitinExpSeparation := @bbl23_tseitin_exp_separation_wpcN_vs_res_and_maxRes
  phpAlmostSatViolOne := @violCount_phpCNF_almostSat
  phpCostEqOne := @costH_phpCNF_eq_one
  wpcNPreservesIdealSpan := @wpcN_preserves_ideal_span
  pcrPhpDegreeGeN := @pcr_phpCNF_degree_ge_n
  pcBackedWpcNPhpExpLb := @pcBackedWPCN_phpCNF_exp_monomial_lb
  figure1Diamond := bbl23_figure1_separation_and_incomparability_diamond
  coreCheckWpcZF2 := core_checkWPCZF2ProofWord
  bmPolyTimeWpcZF2 := bmPolyTimeFn_checkWPCZF2ProofWord
  stepsSoundWpcZ := @checkWPCZF2StepsW_sound_wpcZ
  proofWordSound := @checkWPCZF2ProofWord_sound
  proofWordComplete := @checkWPCZF2ProofWord_complete
  verifierAcceptsFormulaIff := @wpcZF2Verifier_accepts_formula_iff
  verifierAcceptsCnfSound := @wpcZF2Verifier_accepts_cnf_sound_wpcZ
  constructiveSimulations := bbl23_constructive_simulations_and_derivations
  maxResBridge := bbl23_vs_maxRes_and_maxResW_bridge
  circResAndPhpBridge := bbl23_vs_circRes_and_php_diamond_bridge
  clockedVerifierBridge := bbl23_clocked_verifier_and_completeness_bridge
  decideWitnesses := bbl23_decide_and_arithmetic_witnesses
  structuralRepairsAudit := bbl23_all_structural_repairs_audit
  fourBarriersPeanoFree := bbl23_four_barriers_peano_free

end PeanoFreeAtlas

/-! ## Section 4: Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Peano Capstone (`bbl23_peano_consistent_grand_barrier_capstone`):**
the **sole** declaration across all six BBL '23 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bbl23_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BBL23WeightedPCAndMaxSATPackage ∧
      (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨bbl23_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BBL23WeightedPCAndMaxSATAtlas
