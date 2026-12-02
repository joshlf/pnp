/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekDWPHPCircuitLBAndHardness
import PNP.CircuitLowerBoundUnprovabilityAtlas
import PNP.PichBoundedArithCircuitLBAtlas
import PNP.StructuredPHPAndHardTautologiesAtlas

/-!
# Atlas: Dual Weak Pigeonhole Principle and Pseudo-Surjective Generators

This atlas packages the mechanization of Jan Krajíček, *Dual weak pigeonhole principle,
pseudo-surjective functions, and provability of circuit lower bounds*, *J. Symbolic Logic*
69(1):265–286 (2004), and *Dual weak pigeonhole principle, Boolean complexity, and
derandomization*, *Ann. Pure Appl. Logic* 126(1–3):13–23 (2004), together with the published
bridges it builds on.

## Pillars

1. **Counting and `τ`-tautologies (`pseudo_surjective_counting_pillar`):** stretching bit
   generators miss at least `2^m - 2^n ≥ 2^{m-1}` strings, exactly the indices of the tautologies
   `τ(g)_b`.
2. **The Student–Teacher game (`student_teacher_game_pillar`):** tree Students, the Herbrand/KPT
   form, the non-adaptive characterization of pseudo-surjectivity, and explicit non-output
   candidates from winning Students.
3. **Amplification and composition (`amplification_and_composition_pillar`):** composition,
   products, and truncation of generators with exact round accounting.
4. **Distinguishers (`prg_and_distinguisher_pillar`):** winning Students give point tests of
   advantage `1/|β|`, so security at that level implies pseudo-surjectivity; the range test has
   advantage at least `1/2`.
5. **The Student–Teacher engine (`student_teacher_engine_pillar`):** the bridge from circuit
   Students and game formulas to the tree game, and Student–Teacher witnessing for the `APC₁`
   witnessing calculus.
6. **The truth-table generator (`truth_table_generator_pillar`):** non-outputs are hard truth
   tables, winning Students construct hard truth tables, and hard truth tables win in one round.
7. **Proof complexity and circuit lower bounds (`proof_complexity_hardness_pillar`):** short
   proofs break pseudo-surjectivity, hardness for `P` is pseudo-surjectivity against
   `P`-certified Students, and witnessing plus pseudo-surjectivity yields unprovability of circuit
   lower bounds.
8. **Nisan–Wigderson derandomization (`nw_derandomization_pillar`):** non-outputs of `NW` give
   distinguishers and one-query reconstruction predictors.
9. **Published bridges (`published_bridges_pillar`):** `APC₁` `dWPHP` witnessing, `τ`-formulas of
   the truth-table generator, and the circuit-lower-bound unprovability, Pich bounded-arithmetic,
   and structured-PHP atlases.

## Scope notes

- Pseudo-surjectivity is relative to a Student class. Classes containing all constant Students
  defeat every stretching generator, and no stretching generator is secure at level `1/|β|`
  against all point tests; both facts are proved here, so the security-to-pseudo-surjectivity
  theorem is meaningful only for restricted (for example uniform or proof-certified) classes.
- Student–Teacher witnessing for concrete propositional proof systems is the explicit hypothesis
  `HasSTWitnessing`; the `APC₁` witnessing theorem is proved for the `APC1WitnessProof` calculus.
- The `NW` predictor obtained from a single non-output has advantage only `1/(2^m · m)`; the range
  oracle gives advantage `1/(2m)` but is not claimed to be efficiently computable.
-/

namespace PNP.DualWeakPHPAndPseudoSurjectivityAtlas

open PNP.KrajicekPseudoSurjectiveCore
open PNP.KrajicekDWPHPStudentTeacherEngine
open PNP.KrajicekDWPHPCircuitLBAndHardness

/-- **Pillar 1 — counting and `τ`-tautologies:** the non-output count `|β| - |α|`, its
half-density form for stretching bit generators, the characterization of `τ(g)_b`-tautologies, and
their half-density. -/
theorem pseudo_surjective_counting_pillar :
    (type_of% @card_compl_range_ge) ∧
    (type_of% @card_compl_range_ge_half) ∧
    (type_of% @tauTautology_iff) ∧
    (type_of% @card_tauTautologies_ge_half) ∧
    (type_of% @exists_nonOutput_bits) :=
  ⟨@card_compl_range_ge, @card_compl_range_ge_half, @tauTautology_iff,
    @card_tauTautologies_ge_half, @exists_nonOutput_bits⟩

/-- **Pillar 2 — the Student–Teacher game:** the Herbrand/KPT form of history Students, the
non-adaptive characterizations, explicit non-output candidates of winning Students, and the
nonuniformity obstruction. -/
theorem student_teacher_game_pillar :
    (type_of% @winsIn_ofHistory_iff) ∧
    (type_of% @winsIn_nonAdaptive_iff) ∧
    (type_of% @isPseudoSurjective_nonAdaptive_iff) ∧
    (type_of% @exists_nonOutput_consistentQuery) ∧
    (type_of% @winsIn_play_has_nonOutput) ∧
    (type_of% @winsIn_const_iff_tau) ∧
    (type_of% @not_isPseudoSurjective_of_const) :=
  ⟨@winsIn_ofHistory_iff, @winsIn_nonAdaptive_iff, @isPseudoSurjective_nonAdaptive_iff,
    @exists_nonOutput_consistentQuery, @winsIn_play_has_nonOutput, @winsIn_const_iff_tau,
    @not_isPseudoSurjective_of_const⟩

/-- **Pillar 3 — amplification and composition:** outer and inner composition, truncation, the
`2k`-round composition and product lemmas, and breaking a product through one factor. -/
theorem amplification_and_composition_pillar :
    (type_of% @winsIn_comp_of_outer) ∧
    (type_of% @winsIn_comp_of_inner) ∧
    (type_of% @stGame_truncation_reduction) ∧
    (type_of% @stGame_composition) ∧
    (type_of% @stGame_product_rounds) ∧
    (type_of% @winsIn_prod_of_left) :=
  ⟨@winsIn_comp_of_outer, @winsIn_comp_of_inner, @stGame_truncation_reduction,
    @stGame_composition, @stGame_product_rounds, @winsIn_prod_of_left⟩

/-- **Pillar 4 — distinguishers:** point tests of non-outputs, security implies
pseudo-surjectivity, the vacuity check for all point tests, and the range test. -/
theorem prg_and_distinguisher_pillar :
    (type_of% @avoidTest_advantage) ∧
    (type_of% @winsIn_gives_avoid_distinguisher) ∧
    (type_of% @prg_implies_pseudoSurjective) ∧
    (type_of% @not_secure_of_avoidTests) ∧
    (type_of% @rangeTest_advantage) :=
  ⟨@avoidTest_advantage, @winsIn_gives_avoid_distinguisher, @prg_implies_pseudoSurjective,
    @not_secure_of_avoidTests, @rangeTest_advantage⟩

/-- **Pillar 5 — the Student–Teacher engine:** circuit Students and game formulas in the tree
game, range avoidance as non-output-hood, and Student–Teacher witnessing for `APC₁`. -/
theorem student_teacher_engine_pillar :
    (type_of% @kptWins_iff_winsIn) ∧
    (type_of% @gameCNF_unsat_iff_winsIn) ∧
    (type_of% @isAvoidSolution_iff_nonOutput) ∧
    (type_of% @tauFormula_tautology_iff_nonOutput) ∧
    (type_of% @stWitness_sound) ∧
    (type_of% @stWitness_exists) ∧
    (type_of% @krajicek_dwphp_kpt_witnessing) :=
  ⟨@kptWins_iff_winsIn, @gameCNF_unsat_iff_winsIn, @isAvoidSolution_iff_nonOutput,
    @tauFormula_tautology_iff_nonOutput, @stWitness_sound, @stWitness_exists,
    @krajicek_dwphp_kpt_witnessing⟩

/-- **Pillar 6 — the truth-table generator:** stretching, non-outputs as hard truth tables, hard
truth tables from winning Students, the one-round converse, the constant-Student
characterization, and the reduction to one-bit stretch. -/
theorem truth_table_generator_pillar :
    (type_of% @ttGenBits_card_lt) ∧
    (type_of% @nonOutput_ttGenBits_iff_hard) ∧
    (type_of% @stGame_ttGen_implies_hard_list) ∧
    (type_of% @hard_truth_table_wins_one_round) ∧
    (type_of% @isPseudoSurjective_ttGen_const_iff) ∧
    (type_of% @truthTable_generator_is_dwphp) ∧
    (type_of% @generator_reduces_to_one_bit_stretch) :=
  ⟨@ttGenBits_card_lt, @nonOutput_ttGenBits_iff_hard, @stGame_ttGen_implies_hard_list,
    @hard_truth_table_wins_one_round, @isPseudoSurjective_ttGen_const_iff,
    @truthTable_generator_is_dwphp, @generator_reduces_to_one_bit_stretch⟩

/-- **Pillar 7 — proof complexity and circuit lower bounds:** short proofs break
pseudo-surjectivity, the certified-Student characterizations of hardness, conditional hardness of
`τ(g)`, unprovability of circuit lower bounds, and `APC₁` witnessing for hard truth tables. -/
theorem proof_complexity_hardness_pillar :
    (type_of% @short_proofs_break_pseudoSurjectivity) ∧
    (type_of% @isPseudoSurjective_certified_iff) ∧
    (type_of% @game_refutation_breaks_pseudoSurjectivity) ∧
    (type_of% @pseudoSurjective_implies_tau_hard) ∧
    (type_of% @hardFor_of_pseudoSurjective) ∧
    (type_of% @hardFor_iff_pseudoSurjective_certified) ∧
    (type_of% @circuit_lb_unprovable_of_pseudoSurjective) ∧
    (type_of% @short_lb_proof_breaks_ttGen) ∧
    (type_of% @apc1_hard_truth_table_witnessing) :=
  ⟨@short_proofs_break_pseudoSurjectivity, @isPseudoSurjective_certified_iff,
    @game_refutation_breaks_pseudoSurjectivity, @pseudoSurjective_implies_tau_hard,
    @hardFor_of_pseudoSurjective, @hardFor_iff_pseudoSurjective_certified,
    @circuit_lb_unprovable_of_pseudoSurjective, @short_lb_proof_breaks_ttGen,
    @apc1_hard_truth_table_witnessing⟩

/-- **Pillar 8 — Nisan–Wigderson derandomization:** the range test, point distinguishers from
non-outputs, oracle reconstruction from either test, and the constant-Student obstruction. -/
theorem nw_derandomization_pillar :
    (type_of% @nw_range_test_half) ∧
    (type_of% @nw_nonOutput_point_distinguisher) ∧
    (type_of% @nw_range_oracle_reconstruction) ∧
    (type_of% @nw_student_yields_oracle_predictor) ∧
    (type_of% @nw_not_pseudoSurjective_const) :=
  ⟨@nw_range_test_half, @nw_nonOutput_point_distinguisher, @nw_range_oracle_reconstruction,
    @nw_student_yields_oracle_predictor, @nw_not_pseudoSurjective_const⟩

/-- **Pillar 9 — published bridges:** `APC₁` `dWPHP` query-tree witnessing, `τ`-formulas of the
truth-table generator as circuit lower bounds, and the circuit-lower-bound unprovability, Pich
bounded-arithmetic, and structured-PHP atlases. -/
theorem published_bridges_pillar :
    (type_of% @PNP.APC1WitnessingCore.apc1_sigma1b_witnessed_by_dwphp) ∧
    (type_of% @PNP.ProofComplexityGenerators.tau_ttGen_iff_circuit_lower_bound) ∧
    (type_of% @PNP.ProofComplexityGenerators.ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P) ∧
    (type_of% PNP.CircuitLowerBoundUnprovabilityAtlas.circuit_lower_bound_unprovability_grand_atlas) ∧
    (type_of% PNP.PichBoundedArithCircuitLBAtlas.pich_bounded_arith_circuit_lb_grand_atlas) ∧
    (type_of% PNP.StructuredPHPAndHardTautologiesAtlas.krajicek_structured_php_grand_atlas) :=
  ⟨@PNP.APC1WitnessingCore.apc1_sigma1b_witnessed_by_dwphp,
    @PNP.ProofComplexityGenerators.tau_ttGen_iff_circuit_lower_bound,
    @PNP.ProofComplexityGenerators.ttGen_hard_for_P_iff_circuit_lb_unprovable_in_P,
    PNP.CircuitLowerBoundUnprovabilityAtlas.circuit_lower_bound_unprovability_grand_atlas,
    PNP.PichBoundedArithCircuitLBAtlas.pich_bounded_arith_circuit_lb_grand_atlas,
    PNP.StructuredPHPAndHardTautologiesAtlas.krajicek_structured_php_grand_atlas⟩

/-- **Grand atlas (`dual_weak_php_pseudo_surjectivity_grand_atlas`):** the conjunction of the nine
pillars above. -/
theorem dual_weak_php_pseudo_surjectivity_grand_atlas :
    (type_of% pseudo_surjective_counting_pillar) ∧
    (type_of% student_teacher_game_pillar) ∧
    (type_of% amplification_and_composition_pillar) ∧
    (type_of% prg_and_distinguisher_pillar) ∧
    (type_of% student_teacher_engine_pillar) ∧
    (type_of% truth_table_generator_pillar) ∧
    (type_of% proof_complexity_hardness_pillar) ∧
    (type_of% nw_derandomization_pillar) ∧
    (type_of% published_bridges_pillar) :=
  ⟨pseudo_surjective_counting_pillar, student_teacher_game_pillar,
    amplification_and_composition_pillar, prg_and_distinguisher_pillar,
    student_teacher_engine_pillar, truth_table_generator_pillar, proof_complexity_hardness_pillar,
    nw_derandomization_pillar, published_bridges_pillar⟩

end PNP.DualWeakPHPAndPseudoSurjectivityAtlas
