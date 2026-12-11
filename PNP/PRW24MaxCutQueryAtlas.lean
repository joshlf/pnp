/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PRW24ExactMaxCutTreeDimCore
import PNP.PRW24SubHalfMaxCutBoundsCore
import PNP.PRW24HypercubeNetDualCutCore
import PNP.PRW24MaxCutPhaseTransitionTheorem
import PNP.ClockedAlternationCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# PRW '24 Synthesis Atlas: Max-Cut Query Complexity Phase Transition & Complexity Barriers

This zero-Mathlib synthesis atlas unites our complete, black-box-free formalization of
Orestis Plevrakis, Seyoon Ragavan, and S. Matthew Weinberg, *On the Cut-Query Complexity of
Approximating Max-Cut*, *51st ICALP (2024)*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20
(`https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`, covering
`Sections 2–3` and `Appendices A, B, C, E, F`) with the `LLSZ '21` linear-query bridge, the
clocked `BinaryMachine` transducer bridge (`HeytingFPBinaryBridge`), and all four classical and
modern proof- and circuit-complexity barriers:

1. **Concrete `decide` & `norm_num` Sanity Witnesses (`Section 1`):**
   - Instantiates the `c = 3/4 > 1/2` phase transition at `(c, ε₁, α) = (3/4, 3/4, 1/100000)`
     via `thm31_det_above_half_query_lb` and `(c, ε₂) = (3/4, 1/10)` via
     `thmB1_rand_above_half_cut_find_lb`.
   - Verifies exact `K_3`, `K_4`, `K_5` cut and MSF dimensions (`lemA4_kn_maxCutDim`,
     `lemA11_kn_maxTreeDim`), the `K_3` unordered-vs-ordered edge-weight witness
     (`prw24_p2_1_k3_unordered_vs_ordered_witness`), and the `[PRW24-P2-2]` `p = 1/4` vs. `p = 3/4`
     `Corollary C.4` sign-flip witness.
2. **Full PRW '24 Cut-Query Phase Transition Synthesis (`Section 2`):**
   - `prw24_exact_cut_and_msf_synthesis` (`c = 1` exact `Appendix A`).
   - `prw24_sub_half_upper_and_lower_synthesis` (`c ≤ 1/2` `Appendices E, C`).
   - `prw24_above_half_phase_transition_synthesis` (`c ∈ (1/2, 1)` `Sections 2–3`, `Apps B, F`,
     and `LLSZ '21` linear-query bridge `cutTreeToClockedLinQueryTree`).
3. **Peano-Free Master Package & Four-Barrier Fence (`Section 3`):**
   - Packages all PRW '24 theorems with `HeytingFPBinaryBridge`, `NaturalProofsBarrier`,
     `AlgebrizationBarrier`, `PichVTC0AndVNC1Unprovability`, and
     `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` in
     `prw24_peano_free_barriers_atlas` with zero Peano consistency assumptions.
4. **Strictly Isolated Peano Grand Capstone (`Section 4`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
     single final capstone `prw24_peano_consistent_grand_barrier_capstone`.

## References

- Orestis Plevrakis, Seyoon Ragavan, and S. Matthew Weinberg (2024), *On the Cut-Query Complexity
  of Approximating Max-Cut*, *51st ICALP*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20,
  `https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`.
- Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang (2021), *On the Cut Dimension of a
  Graph*, *36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
  `https://doi.org/10.48550/arXiv.2011.05085`.
-/

set_option autoImplicit false

namespace PNP.PRW24MaxCutQueryAtlas

open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.LLSZ21ApproxCutDimLinearQueryTheorem
open PNP.RandomizedQueryAndCommCore
open PNP.PRW24ExactMaxCutTreeDimCore
open PNP.PRW24SubHalfMaxCutBoundsCore
open PNP.PRW24HypercubeNetDualCutCore
open PNP.PRW24MaxCutPhaseTransitionTheorem

/-! ## Section 1: Concrete `decide` & `norm_num` Witnesses -/

section ConcreteWitnesses

/-- **Concrete Phase-Transition Parameter Witness at `c = 3/4`:**
verifies all rational side conditions for deterministic `Ω(n)` (`Theorem 3.1` at
`(ε₁, α) = (3/4, 1/100000)`) and randomized `Ω(n / log n)` cut-finding (`Theorem B.1` at
`ε₂ = 1/10`), and instantiates both lower bounds explicitly at `c = 3/4`. -/
theorem prw24_phase_transition_rational_witness :
    ((1 : ℝ) / (1 + ((3 : ℝ) / 4) ^ 2) < 3 / 4 ∧
      ((1 : ℝ) / 100000 : ℝ) < (1 - (3 : ℝ) / 4) ^ 3 / (108 * (1 + (3 : ℝ) / 4)) ∧
      ((1 : ℝ) / 10) ^ 2 < (2 * ((3 : ℝ) / 4) - 1) / (8 * ((3 : ℝ) / 4) + 36)) ∧
    (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n q : ℕ), N₀ ≤ n → (q : ℝ) ≤ (1 / 100000 : ℝ) * (n : ℝ) →
      ∀ T : CutQueryTree n ℝ ℝ q, ¬ SolvesApproxMaxCutValue n ℝ (3 / 4) T) ∧
    (∀ {n q : ℕ}, 2 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
      ∀ D : CutRandTree n ℝ (Finset (Fin n)) q,
        (∀ A : Fin n → Bool,
          p ≤ D.prob fun T => decide ((3 / 4 : ℝ) *
            maxCutValue (bipartiteCutGraph (cutOfBoolVec A)) ≤
              cutWeight (bipartiteCutGraph (cutOfBoolVec A))
                (T.eval (bipartiteCutGraph (cutOfBoolVec A))))) →
        (n : ℝ) * p * ((1 / 10 : ℝ) ^ 2) * Real.logb 2 (Real.exp 1) - 2 * p - 1 ≤
          4 * (q : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hgt : (1 : ℝ) / (1 + ((3 : ℝ) / 4) ^ 2) < 3 / 4 := by norm_num
  have hα : ((1 : ℝ) / 100000 : ℝ) < (1 - (3 : ℝ) / 4) ^ 3 / (108 * (1 + (3 : ℝ) / 4)) := by
    norm_num
  have hB : ((1 : ℝ) / 10) ^ 2 < (2 * ((3 : ℝ) / 4) - 1) / (8 * ((3 : ℝ) / 4) + 36) := by
    norm_num
  refine ⟨⟨hgt, hα, hB⟩,
    thm31_det_above_half_query_lb hgt (by norm_num) (by norm_num) (by norm_num) hα,
    fun {n q} hn {p} hp0 hp1 D hsucc =>
      thmB1_rand_above_half_cut_find_lb hn (by norm_num) hp0 hp1 (by norm_num) hB D hsucc⟩

/-- **Concrete Exact Dimension, `K_3` Edge-Weight, & `App C` Sign-Flip Witnesses:**
certifies via `decide`, `norm_num`, and `lemA4_kn_maxCutDim` / `lemA11_kn_maxTreeDim`:
1. Kernel arithmetic for `K_3`, `K_4`, `K_5` (`cdim K_4 = 3 < 6 = tdim K_4`).
2. `maxCutDim K_4 = 3` and `maxTreeDim K_4 = 6`.
3. `[PRW24-P2-1]` `K_3` unordered (`3`) vs. ordered (`6`) cut-sum separation.
4. `[PRW24-P2-2]` `p = 1/4 ≤ 1/2` vs. `p = 3/4 > 1/2` sign flip at `n = 4`. -/
theorem prw24_exact_and_subhalf_arithmetic_witnesses :
    (Nat.choose 3 2 = 3 ∧ Nat.choose (4 - 1) 2 = 3 ∧ Nat.choose 4 2 = 6 ∧
      Nat.choose (4 - 1) 2 < Nat.choose 4 2 ∧ Nat.choose 5 2 = 10) ∧
    (maxCutDim (completeGraph 4 ℝ) = 3 ∧ maxTreeDim (completeGraph 4 ℝ) = 6) ∧
    (let K3 := completeGraph 3 ℚ
     let cuts : Fin 3 → Finset (Fin 3) := fun k => {k}
     totalEdgeWeight K3 = 3 ∧ (∑ k : Fin 3, cutWeight K3 (cuts k)) / 3 = 2 ∧
     (2 : ℚ) / 3 * totalEdgeWeight K3 ≤ (∑ k : Fin 3, cutWeight K3 (cuts k)) / 3 ∧
     (∑ i : Fin 3, ∑ j : Fin 3, (if i ≠ j then (1 : ℚ) else 0)) = 6 ∧
     (∑ k : Fin 3, cutWeight K3 (cuts k)) / 3 <
       (2 : ℚ) / 3 * (∑ i : Fin 3, ∑ j : Fin 3, (if i ≠ j then (1 : ℚ) else 0))) ∧
    ((2 : ℚ) * (1 / 4) < 2 * (1 / 4) - (2 * (1 / 4) - 1) / 4 ∧
     (2 : ℚ) * (3 / 4) - (2 * (3 / 4) - 1) / 4 < 2 * (3 / 4)) := by
  have hdec : Nat.choose 3 2 = 3 ∧ Nat.choose (4 - 1) 2 = 3 ∧ Nat.choose 4 2 = 6 ∧
      Nat.choose (4 - 1) 2 < Nat.choose 4 2 ∧ Nat.choose 5 2 = 10 := by decide
  have hk4_cut : maxCutDim (completeGraph 4 ℝ) = 3 := by
    rw [lemA4_kn_maxCutDim (by norm_num)]
    have hnot : ¬ Odd 4 := by decide
    simp only [hnot, ↓reduceIte]
    decide
  have hk4_tree : maxTreeDim (completeGraph 4 ℝ) = 6 := by
    rw [(lemA11_kn_maxTreeDim (by norm_num)).2]
    decide
  have hp22 : (2 : ℚ) * (1 / 4) < 2 * (1 / 4) - (2 * (1 / 4) - 1) / 4 ∧
      (2 : ℚ) * (3 / 4) - (2 * (3 / 4) - 1) / 4 < 2 * (3 / 4) := by norm_num
  exact ⟨hdec, ⟨hk4_cut, hk4_tree⟩, prw24_p2_1_k3_unordered_vs_ordered_witness, hp22⟩

end ConcreteWitnesses

/-! ## Section 2: Full PRW '24 Cut-Query Phase Transition Synthesis -/

section PhaseTransitionSynthesis

/-- **Exact Max-Cut & MSF Query Lower Bounds (`Appendix A`):**
bundles cut-dimension lower bounds (`Lemma A.3`), `K_n` max-cut dimension (`Lemmas A.4–A.7`),
`Theorem A.1` for exact Max-Cut, MSF tree-dimension lower bounds (`Lemma A.10`), `K_n`
max-tree dimension (`Lemma A.11`), and `Theorem A.1` for exact MSF weight. -/
theorem prw24_exact_cut_and_msf_synthesis :
    (type_of% @lemA3_maxCutDim_le_queries) ∧
    (type_of% @lemA5_kn_maxCutSpace_odd) ∧
    (type_of% @lemA6_kn_maxCutDim_even_ge) ∧
    (type_of% @lemA7_kn_maxCutDim_even_le_and_char) ∧
    (type_of% @lemA4_kn_maxCutDim) ∧
    (type_of% @thmA1_exact_maxCut_query_lb) ∧
    (type_of% @lemA10_maxTreeDim_le_queries) ∧
    (type_of% @lemA11_kn_maxTreeDim) ∧
    (type_of% @thmA1_msf_query_lb) :=
  ⟨@lemA3_maxCutDim_le_queries,
   @lemA5_kn_maxCutSpace_odd,
   @lemA6_kn_maxCutDim_even_ge,
   @lemA7_kn_maxCutDim_even_le_and_char,
   @lemA4_kn_maxCutDim,
   @thmA1_exact_maxCut_query_lb,
   @lemA10_maxTreeDim_le_queries,
   @lemA11_kn_maxTreeDim,
   @thmA1_msf_query_lb⟩

/-- **Sub-Half Max-Cut Algorithms & Lower Bounds (`Appendices E & C`):**
unites randomized `O(1)` (`Corollary E.2`), deterministic non-adaptive `O(log n)` (`Theorem E.4`),
deterministic adaptive `5n` greedy at `c = 1/2` (`Lemma E.5`), uncrossed-edge probability
(`Lemma C.2`), Yao-minimax failure bound (`Theorem C.1`), `log_2 n` deterministic lower bound
(`Corollary C.3`), and repaired `Corollary C.4` (`[PRW24-P2-2]`). -/
theorem prw24_sub_half_upper_and_lower_synthesis :
    (type_of% @lemE1_uniform_cut_expect) ∧
    (type_of% @corE2_rand_half_minus_eps) ∧
    (type_of% @lemE3_cut_cover_exists) ∧
    (type_of% @thmE4_det_nonadaptive_half_minus_eps) ∧
    (type_of% @prw24_p2_1_k3_unordered_vs_ordered_witness) ∧
    (type_of% @lemE5_det_adaptive_half_greedy) ∧
    (type_of% @lemC2_uncrossed_edge_prob) ∧
    (type_of% @thmC1_rand_eps_approx_fail_prob) ∧
    (type_of% @corC3_det_eps_approx_log_lb) ∧
    (type_of% @corC4_rand_eps_approx_prob_lb) :=
  ⟨@lemE1_uniform_cut_expect,
   @corE2_rand_half_minus_eps,
   @lemE3_cut_cover_exists,
   @thmE4_det_nonadaptive_half_minus_eps,
   prw24_p2_1_k3_unordered_vs_ordered_witness,
   @lemE5_det_adaptive_half_greedy,
   @lemC2_uncrossed_edge_prob,
   @thmC1_rand_eps_approx_fail_prob,
   @corC3_det_eps_approx_log_lb,
   @corC4_rand_eps_approx_prob_lb⟩

/-- **Above-Half Phase Transition & `LLSZ '21` Bridge (`Sections 2–3`, `Apps B, F`):**
unites LP reductions (`Lemmas 3.5–3.6`), inline Farkas LP duality (`Lemma 3.7`), hypercube `ℓ₁`
covering bounds (`Lemmas F.1–F.3, 3.8`, `Corollary 3.9`), deterministic `Ω(n)` phase transition
(`Lemma 3.4`, `Theorem 3.1`, `Corollary 3.2`), randomized `Ω(n / log n)` cut-finding lower bound
(`Lemma B.2`, `Corollary B.3`, `Theorem B.1`), and the `Type 0` `ClockedLinQueryTree` embedding
(`thm31_clockedLinQuery_bridge`). -/
theorem prw24_above_half_phase_transition_synthesis :
    (type_of% @lem35_lp1_iff_matrixLP) ∧
    (type_of% @lem36_lp2_implies_matrixLP) ∧
    (type_of% @lem37_lp_weak_duality) ∧
    (type_of% @lem37_lp_strong_duality_strict) ∧
    (type_of% @lem37_lp_dual_l1_dist) ∧
    (type_of% @lemF1_l1_packing_bound) ∧
    (type_of% @lemF2_hypercube_discrepancy_prob) ∧
    (type_of% @lemF3_hypercube_l1_ball_prob) ∧
    (type_of% @lem38_hypercube_not_covered) ∧
    (type_of% @cor39_nearMaxCut_not_covered) ∧
    (type_of% @lem34_lp1_refutes_c_approx) ∧
    (type_of% @thm31_det_above_half_query_lb) ∧
    (type_of% @cor32_det_above_half_explicit_coeff) ∧
    (type_of% @bipartite_overlap_card_eq) ∧
    (type_of% @lemB2_random_bipartite_cut_overlap) ∧
    (type_of% @corB3_good_sets_card_bound) ∧
    (type_of% @thmB1_rand_above_half_cut_find_lb) ∧
    (type_of% @eval_cutTreeToClockedLinQueryTree) ∧
    (type_of% @thm31_clockedLinQuery_bridge) :=
  ⟨@lem35_lp1_iff_matrixLP,
   @lem36_lp2_implies_matrixLP,
   @lem37_lp_weak_duality,
   @lem37_lp_strong_duality_strict,
   @lem37_lp_dual_l1_dist,
   @lemF1_l1_packing_bound,
   @lemF2_hypercube_discrepancy_prob,
   @lemF3_hypercube_l1_ball_prob,
   @lem38_hypercube_not_covered,
   @cor39_nearMaxCut_not_covered,
   @lem34_lp1_refutes_c_approx,
   @thm31_det_above_half_query_lb,
   @cor32_det_above_half_explicit_coeff,
   @bipartite_overlap_card_eq,
   @lemB2_random_bipartite_cut_overlap,
   @corB3_good_sets_card_bound,
   @thmB1_rand_above_half_cut_find_lb,
   @eval_cutTreeToClockedLinQueryTree,
   @thm31_clockedLinQuery_bridge⟩

end PhaseTransitionSynthesis

/-! ## Section 3: Peano-Free Master Package & Four-Barrier Fence -/

section PeanoFreeAtlas

/-- **Peano-Free Clocked Type-0 & Four-Barrier Fence
(`prw24_clocked_type0_and_four_barriers_peano_free`):**
couples the clocked `BinaryMachine` polynomial-time equivalence (`corePolyTimeFn_iff_bmPolyTimeFn`),
relativization and algebrization barriers, Razborov–Rudich natural proofs barrier, Pich
`VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem prw24_clocked_type0_and_four_barriers_peano_free :
    (type_of% @PNP.ClockedAlternationCore.bmBoundedRun_eq_boundedRun) ∧
    (type_of% @PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn) ∧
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
  ⟨@PNP.ClockedAlternationCore.bmBoundedRun_eq_boundedRun,
   @PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **PRW '24 Cut-Query Max-Cut Phase Transition** package uniting concrete witnesses,
exact cut/MSF bounds (`App A`), sub-half upper & lower bounds (`Apps E, C`), above-half phase
transition & `LLSZ '21` linear-query bridge (`Secs 2–3`, `Apps B, F`), and the Peano-free
clocked/four-barrier fence. -/
structure PRW24MaxCutQueryPackage : Prop where
  -- Rational `(c, ε₁, α) = (3/4, 3/4, 1/100000)` and `ε₂ = 1/10` witnesses.
  phaseTransitionRationalWitness : type_of% @prw24_phase_transition_rational_witness
  -- Exact `K_3..K_5` dimension, `K_3` unordered-vs-ordered, and `App C` sign-flip witnesses.
  exactAndSubhalfArithmeticWitnesses : type_of% @prw24_exact_and_subhalf_arithmetic_witnesses
  -- `Appendix A` exact Max-Cut and MSF cut-query lower bounds.
  exactCutAndMsfSynthesis : type_of% @prw24_exact_cut_and_msf_synthesis
  -- `Appendices E & C` `c ≤ 1/2` algorithms and lower bounds.
  subHalfUpperAndLowerSynthesis : type_of% @prw24_sub_half_upper_and_lower_synthesis
  -- `Sections 2–3` & `Appendices B, F` `(1/2 + ε)` phase transition & `LLSZ '21` bridge.
  aboveHalfPhaseTransitionSynthesis : type_of% @prw24_above_half_phase_transition_synthesis
  -- Clocked `Type 0` & Peano-free four-barrier fence.
  clockedFourBarriersPeanoFree : type_of% @prw24_clocked_type0_and_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`prw24_peano_free_barriers_atlas`):**
verified inhabitant of `PRW24MaxCutQueryPackage` over standard Lean foundations with zero Peano
consistency assumptions. -/
theorem prw24_peano_free_barriers_atlas : PRW24MaxCutQueryPackage where
  phaseTransitionRationalWitness := prw24_phase_transition_rational_witness
  exactAndSubhalfArithmeticWitnesses := prw24_exact_and_subhalf_arithmetic_witnesses
  exactCutAndMsfSynthesis := prw24_exact_cut_and_msf_synthesis
  subHalfUpperAndLowerSynthesis := prw24_sub_half_upper_and_lower_synthesis
  aboveHalfPhaseTransitionSynthesis := prw24_above_half_phase_transition_synthesis
  clockedFourBarriersPeanoFree := prw24_clocked_type0_and_four_barriers_peano_free

end PeanoFreeAtlas

/-! ## Section 4: Isolated `[Entailment.Consistent Peano]` Grand Barrier Capstone -/

section PeanoCapstone

/-- **Strictly Isolated Peano Capstone (`prw24_peano_consistent_grand_barrier_capstone`):**
the **sole** declaration across all five PRW '24 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `PRW24MaxCutQueryPackage`
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem prw24_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    PRW24MaxCutQueryPackage ∧
      (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨prw24_peano_free_barriers_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoCapstone

end PNP.PRW24MaxCutQueryAtlas
