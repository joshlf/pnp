/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GGS23MarkovCycleDecompositionCore
import PNP.GGS23NegativeBinomialCoverCore
import PNP.GGS23PeriodicFourierCancelCore
import PNP.BCP83MarkovLogSpaceCore
import PNP.OS17PseudodeterministicModelCore
import PNP.GGR13PseudodeterministicQueryAndClassCore
import PNP.StreamingHypothesisRefutationCore
import PNP.StreamingSpaceBarriersRepairedAtlas
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Tight Space Lower Bound for Pseudo-Deterministic Approximate Counting (`GGS23`)

This atlas synthesizes the four-module, zero-black-box, zero-spec formalization of Ofer Grossman,
Meghal Gupta, and Mark Sellke, *"Tight Space Lower Bound for Pseudo-Deterministic Approximate
Counting"* (*FOCS 2023*, `https://doi.org/10.1109/FOCS57990.2023.00091`; `arXiv:2304.01438v3`,
`https://doi.org/10.48550/arXiv.2304.01438`), verified in Lean 4 using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), zero `MeasureTheory`, and zero direct `Mathlib`
imports in this synthesis layer.

## Architecture

1. `PNP.GGS23MarkovCycleDecompositionCore`: formalizes clocked finite Markov chains
   (`StreamingThresholdChain`), unary compilation to `BCP83MarkovLogSpaceCore.InputProbLogSpaceMachine`
   (`compileToInputProbLogSpaceMachine_unary_exact`), exact `K = 162` tensor majority amplification
   (`tensorChain_162_amplifies_upTo`, `(8/9)^81 < 10⁻⁴`, `10¹⁰ ≤ n^162` for all `n ≥ 2`), the
   repaired two-stage nested-Markov cycle decomposition (`ggs23_lemma_3_1` + refutation
   `ggs23_lemma_3_1_paper_threshold_refuted`), and the repaired `n¹⁸`-truncated excursion
   disintegration and Chebyshev bound (`excursionMass_eq_disintegrated`, `pEv_ge_99_div_100`,
   `ggs23_lemma_3_2_chebyshev`).
2. `PNP.GGS23NegativeBinomialCoverCore`: develops pure-rational exact `NegBin(r, q)` moments and
   Chebyshev concentration (`hasSum_negBin_mean`, `hasSum_negBin_var`, `negBin_chebyshev_finset`),
   two-block Weierstrass unimodal cover bounds (`negBin_two_block_cover_bound`, `204/1000 > 6/100`),
   repaired `Lemma 3.3` (`ggs23_lemma_3_3`, documenting conditional geometric bias via
   `conditional_geom_bias_strict`), and repaired `Lemma 3.4` (`ggs23_lemma_3_4`,
   `stepDist_ge_disintegrated_omega`, `u = s - t - d ≥ 0`, exact `1 / N_r` normalization).
3. `PNP.GGS23PeriodicFourierCancelCore`: proves pure-`ℕ` `Lemma 3.5` (`ggs23_lemma_3_5`, zero
   `Real.log`, `β^11 ≤ (10n)^20 ≤ n^22` for `n ≥ 10¹⁰`, plus `ggs23_lemma_3_5_small_n_refuted`),
   repaired `Lemma 3.6` starting at `a₀ = ⌊N / (2 β)⌋` (`ggs23_lemma_3_6`), `Lemmas 3.7–3.8`,
   conjugated Parseval `(4.4)` (`parseval_conj_eq_4_4` + `ggs23_eq_4_4_unconjugated_parseval_refuted`),
   repaired `Prop 4.1` (`ggs23_prop_4_1` + `ggs23_prop_4_1_type_error_refuted`), `Prop 4.2`,
   repaired `(S, S')`-averaged `Lemma 4.3` (`ggs23_lemma_4_3` + `ggs23_lemma_4_3_unaveraged_refuted`),
   `Lemma 3.9`, `Theorem 1.5` (`ggs23_theorem_1_5`, `ggs23_theorem_1_5_upTo`), `Theorem 1.2`
   (`ggs23_theorem_1_2`), finite-horizon `Corollary 1.3` (`ggs23_corollary_1_3`), `Remark 1.4`
   heavy-hitters (`ggs23_remark_1_4_heavy_hitters`), and the `Example 1` Morris-counter separation
   (`ggs23_example_1_morris_counter`).
4. `PNP.GGS23PseudodetApproxCountAtlas` (this module): verifies concrete kernel `decide` witnesses,
   bundles all definitions, all 11 Cold-P2 repairs, all 5 formal bug refutations, and all main
   theorems into `GGS23PseudodetApproxCountAtlasPackage`, builds concrete anchor bridges to
   `BCP83MarkovLogSpaceCore`, `OS17PseudodeterministicModelCore`,
   `GGR13PseudodeterministicQueryAndClassCore`, `StreamingHypothesisRefutationCore`, and
   `StreamingSpaceBarriersRepairedAtlas`, provides a constructive `Type 0` clocked
   `CorePolyTimeFn`/`BMPolyTimeFn` witness (`ggs23UnaryThreshold4_Word_clocked_polytime`), links
   Peano-freely to all four complexity barriers, and isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in the single final capstone
   `ggs23_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.GGS23PseudodetApproxCountAtlas

open PNP.GGS23MarkovCycleDecompositionCore
open PNP.GGS23NegativeBinomialCoverCore
open PNP.GGS23PeriodicFourierCancelCore

/-! ## Section 1: Concrete Kernel Witnesses & Master GGS23 Theorem Package -/

/-- **Concrete Kernel-Checked Witnesses (`concrete_ggs23_witnesses`):**
Verifies exact arithmetic thresholds, residue-class counts, tuple excursion sums, and unary input
encoding by kernel `decide`. -/
theorem concrete_ggs23_witnesses :
    10000 * 8 ^ 81 < 9 ^ 81 ∧
    10 ^ 10 ≤ 2 ^ 162 ∧
    5000 ^ 22 < (10 * 5000) ^ 20 ∧
    (congClass 1 10 3 1).card = 4 ∧
    (congClass 0 11 4 2).card = 3 ∧
    typTupleSum (fun _ : Fin 3 => (⟨1, by decide⟩ : Fin 4)) = 6 ∧
    unaryInput 4 2 ⟨0, by decide⟩ = true ∧
    unaryInput 4 2 ⟨1, by decide⟩ = true ∧
    unaryInput 4 2 ⟨2, by decide⟩ = false ∧
    unaryInput 4 2 ⟨3, by decide⟩ = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Master theorem bundle covering all definitions, all 11 repaired lemmas, all 5 formal bug
refutations, and all main theorems across the `GGS23` formalization
(`https://doi.org/10.1109/FOCS57990.2023.00091`, `https://doi.org/10.48550/arXiv.2304.01438`). -/
structure GGS23PseudodetApproxCountAtlasPackage : Prop where
  -- Exact bridge from `BCP83MarkovLogSpaceCore.ProbLogSpaceMachine` to `StreamingThresholdChain`.
  bcp83_prob_logspace_chain_exact : type_of% @acceptProb_probLogSpaceMachineToChain
  -- Exact unary compilation from `FairCoinStreamingChain` to `InputProbLogSpaceMachine`.
  bcp83_input_prob_logspace_unary_exact : type_of% @compileToInputProbLogSpaceMachine_unary_exact
  -- `K = 162` tensor majority amplification (`(8/9)^81 < 10⁻⁴`, `10¹⁰ ≤ n^162` for `n ≥ 2`).
  tensor_162_amplifies : type_of% @tensorChain_162_amplifies_upTo
  -- Exact algebraic last-visit identity underlying `Lemma 3.1`.
  last_visit_identity : type_of% @sum_stepDist_mul_noHit_eq_hitWithin
  -- Repaired two-stage nested-Markov `Lemma 3.1` (`n ≥ 1000`).
  lemma_3_1 : type_of% @ggs23_lemma_3_1
  -- Formal refutation of paper's `0.85` Markov threshold in `Lemma 3.1`.
  lemma_3_1_refutation : type_of% @ggs23_lemma_3_1_paper_threshold_refuted
  -- Exact three-way algebraic disintegration of `excursionMass`.
  excursion_disintegration : type_of% @excursionMass_eq_disintegrated
  -- Exact `pEv ≥ 99/100` probability lower bound under repaired `n¹⁸` truncation.
  excursion_pEv_lb : type_of% @pEv_ge_99_div_100
  -- Repaired `Lemma 3.2` Chebyshev bound (`Bin(n¹⁵, 1/2)`).
  lemma_3_2_chebyshev : type_of% @ggs23_lemma_3_2_chebyshev
  -- Exact pure-rational `NegBin` Chebyshev concentration on finite subsets.
  negbin_chebyshev : type_of% @negBin_chebyshev_finset
  -- Two-block Weierstrass unimodal cover bound (`204/1000 > 6/100`).
  negbin_two_block_cover : type_of% @negBin_two_block_cover_bound
  -- Repaired pure-rational `Lemma 3.3` (`0.06`-cover, `n⁶ < J - I < n⁸`, `J ≤ n³³`).
  lemma_3_3 : type_of% @ggs23_lemma_3_3
  -- Strict conditional geometric bias documentation for `Lemma 3.3`.
  lemma_3_3_cond_geom_bias : type_of% @conditional_geom_bias_strict
  -- Repaired `Lemma 3.4` (`0.03`-cover with `u = s - t - d ≥ 0` and exact `1 / N_r` norm).
  lemma_3_4 : type_of% @ggs23_lemma_3_4
  -- Disintegrated `stepDist` lower bound via `omegaDist` (`3 / 100` factor).
  stepDist_omega_lb : type_of% @stepDist_ge_disintegrated_omega
  -- Repaired pure-`ℕ` `Lemma 3.5` (`β^11 ≤ (10n)^20 ≤ n^22`, `n ≥ 10¹⁰`, zero `Real.log`).
  lemma_3_5 : type_of% @ggs23_lemma_3_5.{0}
  -- Sharp refutation of `Lemma 3.5` for `n = 5000` and `n = 10⁹`.
  lemma_3_5_refutation : type_of% @ggs23_lemma_3_5_small_n_refuted
  -- Repaired `Lemma 3.6` discrete IVT starting at `a₀ = ⌊N / (2 β)⌋`.
  lemma_3_6 : type_of% @ggs23_lemma_3_6
  -- `Lemma 3.7` pointwise `omegaBar` preservation (`≤ 1/100` or `≥ 99/100`).
  lemma_3_7 : type_of% @ggs23_lemma_3_7
  -- `Lemma 3.8` block-average preservation (`|mean(omegaBar) - 1/2| ≤ 2/100`).
  lemma_3_8 : type_of% @ggs23_lemma_3_8
  -- Repaired conjugated Parseval identity `(4.4)`.
  parseval_conj : type_of% @parseval_conj_eq_4_4
  -- Formal `Z_4` refutation of unconjugated `Eq. (4.4)`.
  eq_4_4_refutation : type_of% @ggs23_eq_4_4_unconjugated_parseval_refuted
  -- Repaired `Proposition 4.1` (`E[S_d]²` and conjugated Parseval).
  prop_4_1 : type_of% @ggs23_prop_4_1.{0}
  -- Formal refutation of paper's `P[S_d = 1]²` type error in `Proposition 4.1`.
  prop_4_1_refutation : type_of% @ggs23_prop_4_1_type_error_refuted
  -- `Proposition 4.2` conjugated cross-frequency Cauchy–Schwarz bound.
  prop_4_2 : type_of% @ggs23_prop_4_2
  -- Repaired `(S, S')`-averaged `Lemma 4.3` (zero `MeasureTheory`).
  lemma_4_3 : type_of% @ggs23_lemma_4_3.{0}
  -- Formal `m' = 6` refutation of unaveraged `Lemma 4.3` quantifier swap.
  lemma_4_3_refutation : type_of% @ggs23_lemma_4_3_unaveraged_refuted
  -- `Lemma 3.9` periodic Fourier cancellation (`∃ d < L, |E[S_d]| ≤ 9/10`).
  lemma_3_9 : type_of% @ggs23_lemma_3_9.{0}
  -- Amplified finite-horizon `Theorem 1.5` (`ε = 10⁻⁴`, `n ≥ 10¹⁰`, `N > n³⁴`).
  theorem_1_5_amplified : type_of% @ggs23_theorem_1_5_amplified
  -- Unamplified finite-horizon `Theorem 1.5` (`ε = 1/3`, all `n : ℕ`).
  theorem_1_5_upTo : type_of% @ggs23_theorem_1_5_upTo
  -- Main `Theorem 1.5` (`2 ≤ n ∧ N ≤ n ^ 5508` for any `f : ℕ → ℕ`).
  theorem_1_5 : type_of% @ggs23_theorem_1_5
  -- Main `Theorem 1.2` (`Ω(log N)` space lower bound for pseudo-deterministic thresholding).
  theorem_1_2 : type_of% @ggs23_theorem_1_2
  -- Main `Corollary 1.3` (finite-horizon `Ω(log N_max)` `(1 ± 1/2)`-approximate counting LB).
  corollary_1_3 : type_of% @ggs23_corollary_1_3
  -- `Remark 1.4` (`Ω(log N)` pseudo-deterministic `10%`-heavy-hitters lower bound).
  remark_1_4_heavy_hitters : type_of% @ggs23_remark_1_4_heavy_hitters
  -- `Example 1` separation: 2-state Morris counter beats thresholding yet fails pseudo-determinism.
  example_1_morris_separation : type_of% @ggs23_example_1_morris_counter

/-- Canonical inhabited witness of `GGS23PseudodetApproxCountAtlasPackage` verified using only the
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem ggs23_pseudodet_approx_count_grand_atlas : GGS23PseudodetApproxCountAtlasPackage where
  bcp83_prob_logspace_chain_exact := @acceptProb_probLogSpaceMachineToChain
  bcp83_input_prob_logspace_unary_exact := @compileToInputProbLogSpaceMachine_unary_exact
  tensor_162_amplifies := @tensorChain_162_amplifies_upTo
  last_visit_identity := @sum_stepDist_mul_noHit_eq_hitWithin
  lemma_3_1 := @ggs23_lemma_3_1
  lemma_3_1_refutation := @ggs23_lemma_3_1_paper_threshold_refuted
  excursion_disintegration := @excursionMass_eq_disintegrated
  excursion_pEv_lb := @pEv_ge_99_div_100
  lemma_3_2_chebyshev := @ggs23_lemma_3_2_chebyshev
  negbin_chebyshev := @negBin_chebyshev_finset
  negbin_two_block_cover := @negBin_two_block_cover_bound
  lemma_3_3 := @ggs23_lemma_3_3
  lemma_3_3_cond_geom_bias := @conditional_geom_bias_strict
  lemma_3_4 := @ggs23_lemma_3_4
  stepDist_omega_lb := @stepDist_ge_disintegrated_omega
  lemma_3_5 := @ggs23_lemma_3_5.{0}
  lemma_3_5_refutation := @ggs23_lemma_3_5_small_n_refuted
  lemma_3_6 := @ggs23_lemma_3_6
  lemma_3_7 := @ggs23_lemma_3_7
  lemma_3_8 := @ggs23_lemma_3_8
  parseval_conj := @parseval_conj_eq_4_4
  eq_4_4_refutation := @ggs23_eq_4_4_unconjugated_parseval_refuted
  prop_4_1 := @ggs23_prop_4_1.{0}
  prop_4_1_refutation := @ggs23_prop_4_1_type_error_refuted
  prop_4_2 := @ggs23_prop_4_2
  lemma_4_3 := @ggs23_lemma_4_3.{0}
  lemma_4_3_refutation := @ggs23_lemma_4_3_unaveraged_refuted
  lemma_3_9 := @ggs23_lemma_3_9.{0}
  theorem_1_5_amplified := @ggs23_theorem_1_5_amplified
  theorem_1_5_upTo := @ggs23_theorem_1_5_upTo
  theorem_1_5 := @ggs23_theorem_1_5
  theorem_1_2 := @ggs23_theorem_1_2
  corollary_1_3 := @ggs23_corollary_1_3
  remark_1_4_heavy_hitters := @ggs23_remark_1_4_heavy_hitters
  example_1_morris_separation := @ggs23_example_1_morris_counter

/-! ## Section 2: Repository Anchor Bridges (`BCP83`, `OS17`, `GGR13`, Streaming) & `Type 0` Witness -/

/-- **Unary-Streaming to `BCP83` Read-Only-Input Probabilistic Log-Space Bridge:**
Any `b`-bit `FairCoinStreamingChain` whose unary compilation `compileToInputProbLogSpaceMachine`
solves `(N, M_thr)`-thresholding up to horizon `L` with error `1/3` (and `M_thr + (2^b)^810 +
(2^b)^324 ≤ L`) must satisfy `1 ≤ b ∧ N ≤ 2 ^ (5508 * b)`. -/
theorem ggs23_bcp83_input_prob_logspace_lb {b N M_thr L : ℕ}
    (C : FairCoinStreamingChain (2 ^ b)) (U : Finset (Fin (2 ^ b)))
    (hL : M_thr + ((2 ^ b) ^ 162) ^ 5 + ((2 ^ b) ^ 162) ^ 2 ≤ L)
    (hlo : ∀ t ≤ N, t ≤ L →
      ((2 / 3 : ℚ) : ℝ) ≤
        (PNP.BCP83MarkovLogSpaceCore.acceptProb
          ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L t)) (t + 1) : ℝ))
    (hhi : ∀ t, M_thr ≤ t → t ≤ L →
      (PNP.BCP83MarkovLogSpaceCore.acceptProb
        ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L t)) (t + 1) : ℝ) ≤
          ((1 / 3 : ℚ) : ℝ))
    (hpd : ∀ t ≤ L,
      (PNP.BCP83MarkovLogSpaceCore.acceptProb
        ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L t)) (t + 1) : ℝ) ≤
          ((1 / 3 : ℚ) : ℝ) ∨
      ((2 / 3 : ℚ) : ℝ) ≤
        (PNP.BCP83MarkovLogSpaceCore.acceptProb
          ((compileToInputProbLogSpaceMachine C U L).instantiate (unaryInput L t)) (t + 1) : ℝ)) :
    1 ≤ b ∧ N ≤ 2 ^ (5508 * b) := by
  have hsol : SolvesApproxThresholdUpTo C.toStreamingChain U N M_thr L (1 / 3) := by
    refine ⟨fun t ht => ?_, fun t h1 h2 => ?_, fun t ht => ?_⟩
    · have hleL : t ≤ L := by
        by_contra hgt
        push Not at hgt
        have hM : M_thr ≤ L := by omega
        have hN_lt : L < t := hgt
        have h1 := hlo L (le_of_lt (lt_of_lt_of_le hN_lt ht)) le_rfl
        have h2 := hhi L hM le_rfl
        norm_num at h1 h2
        linarith
      have h := hlo t ht hleL
      rw [compileToInputProbLogSpaceMachine_unary_exact C U L t hleL] at h
      norm_num at h
      linarith
    · have h := hhi t h1 h2
      rw [compileToInputProbLogSpaceMachine_unary_exact C U L t h2] at h
      norm_num at h
      linarith
    · rcases hpd t ht with h0 | h1
      · left
        rw [compileToInputProbLogSpaceMachine_unary_exact C U L t ht] at h0
        norm_num at h0
        linarith
      · right
        rw [compileToInputProbLogSpaceMachine_unary_exact C U L t ht] at h1
        norm_num at h1
        linarith
  obtain ⟨h2le, hNle⟩ := ggs23_theorem_1_5_upTo C.toStreamingChain U hL hsol
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hbe0 : b = 0 := by omega
    subst hbe0
    simp at h2le
  have hN_pow : N ≤ 2 ^ (5508 * b) := by
    rw [← pow_mul, mul_comm] at hNle
    exact hNle
  exact ⟨hb1, hN_pow⟩

/-- **Canonical-Output Uniqueness Bridge Across `GGS23`, `OS17`, `GGR13`, and Streaming:**
Unites:
1. `GGS23` Markov-chain two-thirds uniqueness (`acceptProb_add_compl` precludes simultaneous
   `acceptProb ≥ 2/3` and `acceptProb ≤ 1/3`),
2. `OS17` canonical-witness uniqueness (`isPseudoDetAt_unique`) and rational Chernoff majority
   amplification (`majorityAmplify_chernoff_bound`),
3. `GGR13` uniform polynomial-time pseudodeterministic search (`PseudodetSearchAlg` canonical
   `≥ 2/3` witness definition) and `PsBPPEqFP`,
4. `StreamingHypothesisRefutationCore` probability conservation and two-thirds exclusivity on
   one-pass and multi-pass streaming algorithms (`randOnePass_successProb_add_bool`,
   `not_both_two_thirds_onePass`, `randMultiPass_successProb_add_bool`,
   `not_both_two_thirds_multiPass`), and
5. `StreamingSpaceBarriersRepairedAtlas` repaired multi-pass `AKSY '20` / `VY '11` bridge and
   unconditional repaired streaming synthesis (`aksy20_vy11_multipass_repaired_bridge`,
   `unconditional_repaired_streaming_synthesis`). -/
theorem ggs23_pseudodet_and_streaming_anchor_bridge :
    (∀ {n : ℕ} (M : StreamingThresholdChain n) (U : Finset (Fin n)) (t : ℕ),
      (2 / 3 : ℝ) ≤ acceptProb M U t → (2 / 3 : ℝ) ≤ acceptProb M Uᶜ t → False) ∧
    type_of% @PNP.OS17PseudodeterministicModelCore.isPseudoDetAt_unique ∧
    type_of% @PNP.OS17PseudodeterministicModelCore.majorityAmplify_chernoff_bound ∧
    (∀ (R : PNP.GGR13PseudodeterministicQueryAndClassCore.SearchRel),
      PNP.GGR13PseudodeterministicQueryAndClassCore.PseudodetSearchAlg R →
      ∀ (x : PNP.HeytingRefutationLattice.Word),
        R.dom x → ∃ y : PNP.HeytingRefutationLattice.Word, R.rel x y) ∧
    type_of% @PNP.StreamingHypothesisRefutationCore.randOnePass_successProb_add_bool ∧
    type_of% @PNP.StreamingHypothesisRefutationCore.not_both_two_thirds_onePass ∧
    type_of% @PNP.StreamingHypothesisRefutationCore.randMultiPass_successProb_add_bool ∧
    type_of% @PNP.StreamingHypothesisRefutationCore.not_both_two_thirds_multiPass ∧
    type_of% @PNP.StreamingSpaceBarriersRepairedAtlas.aksy20_vy11_multipass_repaired_bridge ∧
    type_of% PNP.StreamingSpaceBarriersRepairedAtlas.unconditional_repaired_streaming_synthesis := by
  refine ⟨fun M U t h1 h2 => by have := acceptProb_add_compl M U t; linarith,
    @PNP.OS17PseudodeterministicModelCore.isPseudoDetAt_unique,
    @PNP.OS17PseudodeterministicModelCore.majorityAmplify_chernoff_bound,
    fun R A x hx => by obtain ⟨y, hrel, _⟩ := A.canonical x hx; exact ⟨y, hrel⟩,
    @PNP.StreamingHypothesisRefutationCore.randOnePass_successProb_add_bool,
    @PNP.StreamingHypothesisRefutationCore.not_both_two_thirds_onePass,
    @PNP.StreamingHypothesisRefutationCore.randMultiPass_successProb_add_bool,
    @PNP.StreamingHypothesisRefutationCore.not_both_two_thirds_multiPass,
    @PNP.StreamingSpaceBarriersRepairedAtlas.aksy20_vy11_multipass_repaired_bridge,
    PNP.StreamingSpaceBarriersRepairedAtlas.unconditional_repaired_streaming_synthesis⟩

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using `core_headBit`/`core_tailW`.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word →
    PNP.HeytingRefutationLattice.Word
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

-- Bounded 4-state (`2`-bit) deterministic unary threshold automaton on 4-bit binary words:
-- advances state `s ↦ min (s + 1) 3` on `true` and accepts iff final state `< 3` (`count ≤ 2`).
private def unaryThreshold4Tree (idx rem state : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => decide (state < 3)
  | r + 1 =>
      if wordBitBool idx w then unaryThreshold4Tree (idx + 1) r (min (state + 1) 3) w
      else unaryThreshold4Tree (idx + 1) r state w

private theorem core_unaryThreshold4Tree (idx rem state : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [unaryThreshold4Tree idx rem state w]) := by
  induction rem generalizing idx state with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [decide (state < 3)]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (min (state + 1) 3)) (ih (idx + 1) state)).of_eq fun w => by
          dsimp only [unaryThreshold4Tree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider simulating the 4-state (`2`-bit) deterministic unary
threshold machine on 4-bit binary words `[x₀, x₁, x₂, x₃]` (accepts iff `≤ 2` of the 4 bits are
`true`, solving `(2, 3)`-thresholding on unary inputs of length `≤ 4`). -/
def ggs23UnaryThreshold4_Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  unaryThreshold4Tree 0 4 0 w

/-- Exact semantic agreement between `ggs23UnaryThreshold4_Word` on the `unaryInput 4 t` bit vector
and the exact threshold predicate `decide (t ≤ 2)` for every `t ≤ 4`. -/
theorem ggs23UnaryThreshold4_Word_unary_spec :
    ∀ t : Fin 5,
      ggs23UnaryThreshold4_Word
        [unaryInput 4 t.val ⟨0, by decide⟩, unaryInput 4 t.val ⟨1, by decide⟩,
         unaryInput 4 t.val ⟨2, by decide⟩, unaryInput 4 t.val ⟨3, by decide⟩] =
        decide (t.val ≤ 2) := by
  decide

/-- `ggs23UnaryThreshold4_Word` lies in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` via
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn` without hand-compiled opcodes. -/
theorem ggs23UnaryThreshold4_Word_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ggs23UnaryThreshold4_Word w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ggs23UnaryThreshold4_Word w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ggs23UnaryThreshold4_Word w]) := by
  have hcore : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ggs23UnaryThreshold4_Word w]) :=
    core_unaryThreshold4Tree 0 4 0
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ggs23UnaryThreshold4_Word w]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hcore, hbm, hcore.toPolyTimeFn⟩

/-- **Unconditional `GGS23` + `Type 0` + Anchor Bridges + Peano-Free Four-Barrier Synthesis:**
Combines `GGS23PseudodetApproxCountAtlasPackage`, `concrete_ggs23_witnesses`,
`ggs23_bcp83_input_prob_logspace_lb`, `ggs23_pseudodet_and_streaming_anchor_bridge`, the
constructive `Type 0` clocked `CorePolyTimeFn`/`BMPolyTimeFn` witness
`ggs23UnaryThreshold4_Word_clocked_polytime`, `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`,
`StreamingSpaceBarriersRepairedAtlas.peano_free_complexity_barriers_streaming_bridge`, all four
Peano-free barrier theorems (Natural Proofs, Algebrization, Indirect-Diagonalization Time-Space
Ceiling, Williams/Pich Bounded Arithmetic), and choice-free constructive separations
(`unconditional_constructive_separations_choice_free`) without requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem ggs23_type0_and_peano_free_barriers_bridge :
    GGS23PseudodetApproxCountAtlasPackage ∧
    type_of% concrete_ggs23_witnesses ∧
    type_of% @ggs23_bcp83_input_prob_logspace_lb ∧
    type_of% ggs23_pseudodet_and_streaming_anchor_bridge ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ggs23UnaryThreshold4_Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ggs23UnaryThreshold4_Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ggs23UnaryThreshold4_Word w]) ∧
      type_of% ggs23UnaryThreshold4_Word_unary_spec) ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% PNP.StreamingSpaceBarriersRepairedAtlas.peano_free_complexity_barriers_streaming_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨ggs23_pseudodet_approx_count_grand_atlas,
   concrete_ggs23_witnesses,
   @ggs23_bcp83_input_prob_logspace_lb,
   ggs23_pseudodet_and_streaming_anchor_bridge,
   ⟨ggs23UnaryThreshold4_Word_clocked_polytime.1,
    ggs23UnaryThreshold4_Word_clocked_polytime.2.1,
    ggs23UnaryThreshold4_Word_clocked_polytime.2.2,
    ggs23UnaryThreshold4_Word_unary_spec⟩,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   PNP.StreamingSpaceBarriersRepairedAtlas.peano_free_complexity_barriers_streaming_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`ggs23_grand_barrier_and_escape_capstone`):**
The sole declaration across the four-module `GGS23` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. Combines the unconditional `GGS23`
grand atlas (`Theorem 1.5`, `Theorem 1.2`, `Corollary 1.3`, `Remark 1.4`, `Example 1` Morris
separation, all 11 repairs, and all 5 bug refutations), `ggs23_type0_and_peano_free_barriers_bridge`,
`PNP.StreamingSpaceBarriersRepairedAtlas.streaming_repaired_grand_barrier_capstone`, and the
repository's four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem ggs23_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GGS23PseudodetApproxCountAtlasPackage ∧
    type_of% ggs23_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.StreamingSpaceBarriersRepairedAtlas.streaming_repaired_grand_barrier_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨ggs23_pseudodet_approx_count_grand_atlas,
   ggs23_type0_and_peano_free_barriers_bridge,
   @PNP.StreamingSpaceBarriersRepairedAtlas.streaming_repaired_grand_barrier_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GGS23PseudodetApproxCountAtlas
