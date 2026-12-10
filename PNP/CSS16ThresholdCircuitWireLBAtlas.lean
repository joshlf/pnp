/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSS16ThresholdNoiseCore
import PNP.CSS16LTFRegularAntiConcCore
import PNP.CSS16Depth2AndABFRCore
import PNP.CSS16DepthDWireCorrelationTheorem
import PNP.IPSLayerCollapseDischarge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# CSS '16 Threshold-Circuit Noise Sensitivity, Regular LTF Anti-Concentration, & Wire LB Atlas

Capstone synthesis of Ruiwen Chen, Rahul Santhanam, and Srikanth Srinivasan, *Average-Case Lower
Bounds and Satisfiability Algorithms for Small Threshold Circuits*, *31st Conference on
Computational Complexity (CCC 2016)*, LIPIcs Vol. 50, Art. 1, pp. 1:1–1:35
(`https://doi.org/10.4230/LIPIcs.CCC.2016.1`; *ECCC TR15-191*,
`https://eccc.weizmann.ac.il/report/2015/191/`), scoped to the `TC⁰` gate and wire `Parity_n`
correlation lower bounds (`Theorem 3.1`, `Corollary 3.3`, `Lemma 4.1`, `Theorem 4.4`,
`Theorem B.1`) with zero external black-boxes and zero direct Mathlib imports in this atlas module:

1. **Pillar 1 — `TC⁰` Gate-Complexity Noise Sensitivity & Tight `Parity_n` Correlation
   (`PNP.CSS16ThresholdNoiseCore`):**
   - Formalizes `Proposition 2.5` (`css16_prop_2_5_part1`, `css16_prop_2_5_part2`) connecting
     `Parity_n` correlation to subcube variance (`Corr(Par_m, g) ≤ Var(g)`) and noise sensitivity
     (`Corr(Par_n, f) ≤ 4 · NS_p(f)` for `1 / n ≤ p ≤ 1 / 2`), paired with finite witnesses
     refuting the halved variance constant at `m = 1` (`css16_prop_2_5_half_var_typo_refuted_at_m1`)
     and the omitted `p ≤ 1 / 2` guard at `p = 1` (`css16_prop_2_5_p_gt_half_counterexample`).
   - Proves `Corollary 2.12` (`css16_cor_2_12_halfspace_parity_corr`), `Proposition 3.2`
     (`css16_prop_3_2`), `Theorem 3.1` (`css16_theorem_3_1`:
     `NS_{p^{d-1} q}(C) ≤ 2 k √p + √(2 q)` atop `peres_halfspace_noise_sensitivity`), and
     `Corollary 3.3` (`css16_corollary_3_3`: `Corr(Par_n, C) ≤ 12 k^{1 - 1/d} / n^{1/(2d)}` for
     depth-`d` threshold circuits with `k` internal gates).
2. **Pillar 2 — Scale-Invariant Fejér Anti-Concentration (`Lemma 4.10`), Regular Restrictions
   (`Lemma 4.11`), Repaired Critical-Index Decay (`Proposition 4.12`), & Structural Imbalance
   (`Lemma 4.1`) (`PNP.CSS16LTFRegularAntiConcCore`):**
   - Proves the two-piece elementary FTC Gaussian integral bound (`two_piece_ftc_gaussian_bound`)
     and scale-invariant Fejér anti-concentration (`fejerBandwidth_scale_invariant`,
     `css16_lemma_4_10_fejer_anticonc`: `Pr[⟨w, x⟩ ∈ J] ≤ 5 (|J| / (2 ‖w‖_2) + ε)` via bandwidth
     `T = min(1 / (ε ‖w‖_2), 2 / |J|)`), together with a finite scaling counterexample refuting the
     unscaled bandwidth formula (`css16_fejer_unscaled_bandwidth_counterexample`).
   - Proves Rademacher Hoeffding (`css16_theorem_2_21_rademacher_hoeffding`), `t`-imbalanced LTF
     constant approximation (`imbalanced_gate_const_approx`), `Lemma 4.11`
     (`css16_lemma_4_11_regular_case`), repaired `Proposition 4.12`
     (`css16_proposition_4_12_repaired` with block step `idx_{j+1} = idx_j + L'_0 + 1` and guard
     `0 < ε ≤ 1 / 9`, paired with sharpness refutations `css16_prop_4_12_eps_half_decay_fails` and
     `css16_prop_4_12_two_thirds_typo_refuted_at_r3`), and `Lemma 4.1` (`css16_lemma_4_1`:
     `Pr_{(I,z) ∼ R_p}[φ|_ρ is p^{-1/16}-balanced] ≤ 22 p^{1/8}`).
3. **Pillar 3 — Inline `[ABFR94]` PTF-Degree Correlation Bound (`Theorem B.2`) & Near-Optimal
   `n^{3/2 - γ}` Depth-2 Wire `Parity_n` Correlation LB (`Claim B.3`, `Theorem B.1`)
   (`PNP.CSS16Depth2AndABFRCore`):**
   - Proves `Theorem B.2` completely inline (`exists_nonzero_kernel_vec`, `central_binom_sq_mul_le`,
     `css16_theorem_b_2_abfr`: `Corr(Par_m, f) ≤ 2 d / √m` for PTF degree `≤ d ≤ ⌊m / 2⌋`), plus
     PTF degree `≤ m_0 · s` for depth-2 threshold circuits with bottom fan-in `≤ s`
     (`depth1_hasPTFDegree_one`, `depth2_bounded_bottom_hasPTFDegree`).
   - Proves multiplicative Binomial Chernoff tail bounds (`setWeight_card_inter_ge_two_mul_le`,
     `setWeight_card_lt_half_le`), audits the surviving-variable exponent repair `α = 2 γ / 3`
     (`css16_claim_b_3_exponent_audit`), and establishes repaired `Claim B.3`
     (`css16_claim_b_3_repaired`) and `Theorem B.1` (`css16_theorem_b_1_closed_form`,
     `css16_theorem_b_1_depth2_wire_parity`).
4. **Pillar 4 — Superlinear `n^{1 + 64^{-(2d-1)}}` Depth-`d` Wire `Parity_n` Correlation LB
   (`Theorem 4.4`) & `ThresholdGateRestrictionCore` Circuit Bridge
   (`PNP.CSS16DepthDWireCorrelationTheorem`):**
   - Proves `Fact 4.2` (`css16_fact_4_2_wire_to_bounded_reads`), Turán co-neighborhood independent
     sets (`css16_proposition_4_3_small_fanin_indep_set`), fan-in-1 input-literal collapse
     (`exists_inputLit_of_fanIn_le_one`), the `B = 64` vs `B = 16` exponent audit
     (`css16_thm_4_4_b16_sqrt_q_too_slow`), and `Theorem 4.4`
     (`css16_theorem_4_4_depth_d_wire_parity`: `Corr(Par_n, C) ≤ 6 n^{-64^{-(2d-1)}}` for all
     depths `d ≥ 1` and wire count `≤ n^{1 + 64^{-(2d-1)}}`).
   - Compiles arbitrary `PNP.ThresholdGateRestrictionCore.Circuit` DAGs into layered
     `ThresholdCircuit`s (`compileTGRCircuit_spec`), transferring `Theorem 4.4` and `Theorem B.1`
     to `ThresholdGateRestrictionCore.Circuit` (`css16_tgr_depth_d_parity_corr`,
     `css16_tgr_depth2_parity_corr`, `css16_unconditional_parity_superlinear_wire_lb`,
     `css16_unconditional_s5_word_superlinear_wire_lb`).
5. **Comparative `KOS04` / `IPS97` `TC⁰` Bridge, Peano-Free Four-Barrier Fence, & Isolated Peano
   Capstone (`Sections 1–3`):**
   - Bridges CSS '16's arbitrary-weight average-case `Parity_n` gate and wire correlation bounds
     alongside `KOS04` halfspace noise/learning/PTF bounds and `IPS97` worst-case `n^{1 + 3^{-d}}`
     wire lower bounds, packages the Peano-free four-barrier fence, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `css16_peano_consistent_grand_barrier_capstone`.

## References

- Ruiwen Chen, Rahul Santhanam, and Srikanth Srinivasan (2016), *Average-Case Lower Bounds and
  Satisfiability Algorithms for Small Threshold Circuits*, *CCC 2016*, LIPIcs Vol. 50, Art. 1,
  pp. 1:1–1:35 (`https://doi.org/10.4230/LIPIcs.CCC.2016.1`; *ECCC TR15-191*).
-Adam R. Klivans, Ryan O'Donnell, and Rocco A. Servedio (2004), *Learning Intersections and
  Thresholds of Halfspaces*, *J. Comput. System Sci.* 68(4):808–840
  (`https://doi.org/10.1016/j.jcss.2003.11.002`).
- Russell Impagliazzo, Ramamohan Paturi, and Michael E. Saks (1997), *Size-Depth Tradeoffs for
  Threshold Circuits*, *SIAM J. Comput.* 26(3):693–707
  (`https://doi.org/10.1137/S0097539792282965`).
- Anna Aspnes, Richard Beigel, Merrick Furst, and Steven Rudich (1994), *The Expressive Power of
  Voting Polynomials*, *Combinatorica* 14(2):135–148 (`https://doi.org/10.1007/BF01215346`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CSS16ThresholdCircuitWireLBAtlas

/-! ## Section 1: Pillars 1–4, Flagship Headline, & `KOS04`/`IPS97` Comparative Bridge -/

/-- **Pillar 1 (`css16_pillar1_gate_noise_and_parity`):**
`Proposition 2.5(1–2)` + sharp `m = 1` and `p = 1` boundary refutations, `Corollary 2.12` single
halfspace `Parity_n` correlation, `Proposition 3.2` layered LTF composition noise bound,
`Theorem 3.1` depth-`d` `TC⁰` gate-complexity noise sensitivity
(`NS_{p^{d-1} q}(C) ≤ 2 k √p + √(2 q)`), and `Corollary 3.3` tight `k^{1 - 1/d} / n^{1/(2d)}`
`Parity_n` correlation bound. -/
theorem css16_pillar1_gate_noise_and_parity :
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_prop_2_5_part1) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_prop_2_5_part2) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_prop_2_5_half_var_typo_refuted_at_m1) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_prop_2_5_p_gt_half_counterexample) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_cor_2_12_halfspace_parity_corr) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_prop_3_2) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_theorem_3_1) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_corollary_3_3) :=
  ⟨@PNP.CSS16ThresholdNoiseCore.css16_prop_2_5_part1,
   @PNP.CSS16ThresholdNoiseCore.css16_prop_2_5_part2,
   @PNP.CSS16ThresholdNoiseCore.css16_prop_2_5_half_var_typo_refuted_at_m1,
   @PNP.CSS16ThresholdNoiseCore.css16_prop_2_5_p_gt_half_counterexample,
   @PNP.CSS16ThresholdNoiseCore.css16_cor_2_12_halfspace_parity_corr,
   @PNP.CSS16ThresholdNoiseCore.css16_prop_3_2,
   @PNP.CSS16ThresholdNoiseCore.css16_theorem_3_1,
   @PNP.CSS16ThresholdNoiseCore.css16_corollary_3_3⟩

/-- **Pillar 2 (`css16_pillar2_fejer_regular_and_lemma_4_1`):**
two-piece elementary FTC Gaussian integral bound, scale-invariant Fejér bandwidth + finite scaling
counterexample, `Lemma 4.10` `ε`-regular linear-form anti-concentration, `Theorem 2.21` Rademacher
Hoeffding concentration, `t`-imbalanced LTF constant approximation, `Lemma 4.11` regular LTF
restriction imbalance, repaired `Proposition 4.12` critical-index block decay + `ε = 1 / 2` and
`r = 3` sharpness witnesses, and `Lemma 4.1` structural random-restriction LTF imbalance. -/
theorem css16_pillar2_fejer_regular_and_lemma_4_1 :
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.two_piece_ftc_gaussian_bound) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.fejerBandwidth_scale_invariant) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_fejer_unscaled_bandwidth_counterexample) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_10_fejer_anticonc) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_theorem_2_21_rademacher_hoeffding) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.imbalanced_gate_const_approx) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_11_regular_case) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_prop_4_12_eps_half_decay_fails) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_prop_4_12_two_thirds_typo_refuted_at_r3) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_proposition_4_12_repaired) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_1) :=
  ⟨@PNP.CSS16LTFRegularAntiConcCore.two_piece_ftc_gaussian_bound,
   @PNP.CSS16LTFRegularAntiConcCore.fejerBandwidth_scale_invariant,
   @PNP.CSS16LTFRegularAntiConcCore.css16_fejer_unscaled_bandwidth_counterexample,
   @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_10_fejer_anticonc,
   @PNP.CSS16LTFRegularAntiConcCore.css16_theorem_2_21_rademacher_hoeffding,
   @PNP.CSS16LTFRegularAntiConcCore.imbalanced_gate_const_approx,
   @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_11_regular_case,
   @PNP.CSS16LTFRegularAntiConcCore.css16_prop_4_12_eps_half_decay_fails,
   @PNP.CSS16LTFRegularAntiConcCore.css16_prop_4_12_two_thirds_typo_refuted_at_r3,
   @PNP.CSS16LTFRegularAntiConcCore.css16_proposition_4_12_repaired,
   @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_1⟩

/-- **Pillar 3 (`css16_pillar3_abfr94_and_depth2_wire_lb`):**
homogeneous linear-system kernel lemma, central binomial `1 / √(m + 1)` bound, inline `[ABFR94]`
PTF-degree `Parity_m` correlation bound (`Theorem B.2`), bounded-bottom-fan-in depth-2 PTF-degree
embedding, Binomial Chernoff upper and lower tail bounds, `Claim B.3` surviving-variable exponent
audit + repaired `Claim B.3`, and `Theorem B.1` near-optimal `n^{3/2 - γ}` depth-2 wire `Parity_n`
correlation lower bound. -/
theorem css16_pillar3_abfr94_and_depth2_wire_lb :
    (type_of% @PNP.CSS16Depth2AndABFRCore.exists_nonzero_kernel_vec) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.central_binom_sq_mul_le) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_2_abfr) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.depth1_hasPTFDegree_one) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.depth2_bounded_bottom_hasPTFDegree) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.setWeight_card_inter_ge_two_mul_le) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.setWeight_card_lt_half_le) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_claim_b_3_exponent_audit) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_claim_b_3_repaired) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_closed_form) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_depth2_wire_parity) :=
  ⟨@PNP.CSS16Depth2AndABFRCore.exists_nonzero_kernel_vec,
   @PNP.CSS16Depth2AndABFRCore.central_binom_sq_mul_le,
   @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_2_abfr,
   @PNP.CSS16Depth2AndABFRCore.depth1_hasPTFDegree_one,
   @PNP.CSS16Depth2AndABFRCore.depth2_bounded_bottom_hasPTFDegree,
   @PNP.CSS16Depth2AndABFRCore.setWeight_card_inter_ge_two_mul_le,
   @PNP.CSS16Depth2AndABFRCore.setWeight_card_lt_half_le,
   @PNP.CSS16Depth2AndABFRCore.css16_claim_b_3_exponent_audit,
   @PNP.CSS16Depth2AndABFRCore.css16_claim_b_3_repaired,
   @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_closed_form,
   @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_depth2_wire_parity⟩

/-- **Pillar 4 (`css16_pillar4_depth_d_wire_lb_and_tgr_bridge`):**
`Fact 4.2` wire-to-degree Markov elimination, `Proposition 4.3` Turán co-neighborhood independent
set, fan-in-1 input-literal collapse, `B = 64` vs `B = 16` inductive exponent audit, `Theorem 4.4`
superlinear `n^{1 + 64^{-(2d-1)}}` wire `Parity_n` correlation lower bound for all depths `d ≥ 1`,
faithful `ThresholdGateRestrictionCore.Circuit → ThresholdCircuit` compiler, and unconditional
superlinear wire lower bounds for `PARITY_n` and `wordProblemS5Word`. -/
theorem css16_pillar4_depth_d_wire_lb_and_tgr_bridge :
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_fact_4_2_wire_to_bounded_reads) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_proposition_4_3_small_fanin_indep_set) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.exists_inputLit_of_fanIn_le_one) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_thm_4_4_b16_sqrt_q_too_slow) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_theorem_4_4_depth_d_wire_parity) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.compileTGRCircuit_spec) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_tgr_depth_d_parity_corr) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_tgr_depth2_parity_corr) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_unconditional_parity_superlinear_wire_lb) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_unconditional_s5_word_superlinear_wire_lb) :=
  ⟨@PNP.CSS16DepthDWireCorrelationTheorem.css16_fact_4_2_wire_to_bounded_reads,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_proposition_4_3_small_fanin_indep_set,
   @PNP.CSS16DepthDWireCorrelationTheorem.exists_inputLit_of_fanIn_le_one,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_thm_4_4_b16_sqrt_q_too_slow,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_theorem_4_4_depth_d_wire_parity,
   @PNP.CSS16DepthDWireCorrelationTheorem.compileTGRCircuit_spec,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_tgr_depth_d_parity_corr,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_tgr_depth2_parity_corr,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_unconditional_parity_superlinear_wire_lb,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_unconditional_s5_word_superlinear_wire_lb⟩

/-- **Flagship CSS '16 Headline Theorem (`css16_flagship_threshold_wire_headline`):**
flat projection uniting `Theorem 3.1` (`TC⁰` gate-complexity noise sensitivity), `Corollary 3.3`
(`TC⁰` gate-complexity `Parity_n` correlation), `Lemma 4.10` (scale-invariant Fejér
anti-concentration), repaired `Proposition 4.12`, `Lemma 4.1` (random-restriction LTF imbalance),
inline `[ABFR94]` `Theorem B.2`, `Theorem B.1` (depth-2 `n^{3/2 - γ}` wire `Parity_n` correlation
LB), `Theorem 4.4` (depth-`d` `n^{1 + 64^{-(2d-1)}}` wire `Parity_n` correlation LB), and the
`S_5` word-problem superlinear wire lower bound. -/
theorem css16_flagship_threshold_wire_headline :
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_theorem_3_1) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_corollary_3_3) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_10_fejer_anticonc) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_proposition_4_12_repaired) ∧
    (type_of% @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_1) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_2_abfr) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_depth2_wire_parity) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_theorem_4_4_depth_d_wire_parity) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_unconditional_s5_word_superlinear_wire_lb) :=
  ⟨@PNP.CSS16ThresholdNoiseCore.css16_theorem_3_1,
   @PNP.CSS16ThresholdNoiseCore.css16_corollary_3_3,
   @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_10_fejer_anticonc,
   @PNP.CSS16LTFRegularAntiConcCore.css16_proposition_4_12_repaired,
   @PNP.CSS16LTFRegularAntiConcCore.css16_lemma_4_1,
   @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_2_abfr,
   @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_depth2_wire_parity,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_theorem_4_4_depth_d_wire_parity,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_unconditional_s5_word_superlinear_wire_lb⟩

/-- **Comparative `KOS04` / `IPS97` `TC⁰` Bridge (`css16_vs_kos04_ips97_tc0_comparative_bridge`):**
pairs CSS '16's average-case `Parity_n` correlation bounds for `k`-gate and `n^{1 + ε_d}`-wire
threshold circuits directly alongside the repository's upstream `TC⁰` milestones:
1. `KOS04PeresHalfspaceNoiseCore` (`peres_halfspace_noise_sensitivity`: `NS_p(h) ≤ √(2p)` for a
   single halfspace, the depth-1 anchor of `Theorem 3.1`),
2. `KOS04HalfspaceLearningAndPTFTheorem` (`kos04_low_degree_learning`,
   `kos04_intersection_ptf_degree`),
3. `IPSLayerCollapseDischarge` (`ips_parity_depth_d_superlinear_wire_lb_unconditional`: worst-case
   `n^{1 + 3^{-d}}` wire lower bound via `IPSLayerCollapse 2 2`, `s5_word_wire_lb_unconditional`,
   `gates_vs_wires_depth2_dichotomy_unconditional`, and
   `ips_vs_allender_koucky_quantifier_chasm_unconditional`). -/
theorem css16_vs_kos04_ips97_tc0_comparative_bridge :
    (type_of% @PNP.KOS04PeresHalfspaceNoiseCore.peres_halfspace_noise_sensitivity) ∧
    (type_of% @PNP.KOS04HalfspaceLearningAndPTFTheorem.kos04_low_degree_learning) ∧
    (type_of% @PNP.KOS04HalfspaceLearningAndPTFTheorem.kos04_intersection_ptf_degree) ∧
    (type_of% @PNP.CSS16ThresholdNoiseCore.css16_corollary_3_3) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_depth2_wire_parity) ∧
    (type_of% @PNP.CSS16DepthDWireCorrelationTheorem.css16_tgr_depth_d_parity_corr) ∧
    (type_of% @PNP.IPSLayerCollapseDischarge.ips_parity_depth_d_superlinear_wire_lb_unconditional) ∧
    (type_of% @PNP.IPSLayerCollapseDischarge.s5_word_wire_lb_unconditional) ∧
    (type_of% @PNP.IPSLayerCollapseDischarge.gates_vs_wires_depth2_dichotomy_unconditional) ∧
    (type_of% @PNP.IPSLayerCollapseDischarge.ips_vs_allender_koucky_quantifier_chasm_unconditional) :=
  ⟨@PNP.KOS04PeresHalfspaceNoiseCore.peres_halfspace_noise_sensitivity,
   @PNP.KOS04HalfspaceLearningAndPTFTheorem.kos04_low_degree_learning,
   @PNP.KOS04HalfspaceLearningAndPTFTheorem.kos04_intersection_ptf_degree,
   @PNP.CSS16ThresholdNoiseCore.css16_corollary_3_3,
   @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_depth2_wire_parity,
   @PNP.CSS16DepthDWireCorrelationTheorem.css16_tgr_depth_d_parity_corr,
   @PNP.IPSLayerCollapseDischarge.ips_parity_depth_d_superlinear_wire_lb_unconditional,
   @PNP.IPSLayerCollapseDischarge.s5_word_wire_lb_unconditional,
   @PNP.IPSLayerCollapseDischarge.gates_vs_wires_depth2_dichotomy_unconditional,
   @PNP.IPSLayerCollapseDischarge.ips_vs_allender_koucky_quantifier_chasm_unconditional⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`css16_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem css16_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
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

/-- Master **CSS '16 Threshold-Circuit Noise Sensitivity & Wire LB Atlas** package uniting
Pillars 1–4, the flagship headline projection, the `KOS04`/`IPS97` `TC⁰` comparative bridge, and
the Peano-free four-barrier fence. -/
structure CSS16ThresholdCircuitWireLBAtlasPackage : Prop where
  -- Pillar 1: `Proposition 2.5`, `Proposition 3.2`, `Theorem 3.1`, and `Corollary 3.3`.
  pillar1GateNoiseAndParity : type_of% @css16_pillar1_gate_noise_and_parity
  -- Pillar 2: scale-invariant Fejér `Lemma 4.10`, `Lemma 4.11`, `Proposition 4.12`, `Lemma 4.1`.
  pillar2FejerRegularAndLemma41 : type_of% @css16_pillar2_fejer_regular_and_lemma_4_1
  -- Pillar 3: inline `[ABFR94]` `Theorem B.2`, repaired `Claim B.3`, and depth-2 `Theorem B.1`.
  pillar3ABFR94AndDepth2WireLB : type_of% @css16_pillar3_abfr94_and_depth2_wire_lb
  -- Pillar 4: `Fact 4.2`, `Proposition 4.3`, depth-`d` `Theorem 4.4`, and `TGR` circuit compiler.
  pillar4DepthDWireLBAndTGRBridge : type_of% @css16_pillar4_depth_d_wire_lb_and_tgr_bridge
  -- Flat flagship projection of the main CSS '16 theorems across the four core modules.
  headline : type_of% @css16_flagship_threshold_wire_headline
  -- Side-by-side `TC⁰` bridge with `KOS04` noise/learning/PTFs and `IPS97` worst-case wire LBs.
  kos04Ips97Bridge : type_of% @css16_vs_kos04_ips97_tc0_comparative_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @css16_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`css16_peano_free_master_atlas`):**
constructive witness of `CSS16ThresholdCircuitWireLBAtlasPackage` over standard Lean foundations
with zero Peano consistency assumptions. -/
theorem css16_peano_free_master_atlas : CSS16ThresholdCircuitWireLBAtlasPackage where
  pillar1GateNoiseAndParity := css16_pillar1_gate_noise_and_parity
  pillar2FejerRegularAndLemma41 := css16_pillar2_fejer_regular_and_lemma_4_1
  pillar3ABFR94AndDepth2WireLB := css16_pillar3_abfr94_and_depth2_wire_lb
  pillar4DepthDWireLBAndTGRBridge := css16_pillar4_depth_d_wire_lb_and_tgr_bridge
  headline := css16_flagship_threshold_wire_headline
  kos04Ips97Bridge := css16_vs_kos04_ips97_tc0_comparative_bridge
  fourBarriersPeanoFree := css16_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Boundary Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying the tight CSS '16 errata and parameter
checkpoints:
1. Fejér kernel lower bound `(23 / 24)^2 = 529 / 576` and FTC Gaussian constant
   `12096 < 5 * 2645` (`(576 / 529) * (1 + 1 / (2e)) * 2 √3 < 5`);
2. Unscaled Fejér bandwidth scaling counterexample at `w = (100, 100, 100, 100)`:
   `27^4 = 531441 > 524288 = 32^4 / 2`;
3. `Proposition 4.12` `ε ≤ 1 / 9` guard witness: at `ε = 1 / 2`,
   `3^12 * 36 = 19131876 > 16777216 = 4^12` (`(1 - ε^2)^12 > ε^2 / 9`);
4. `Theorem 4.4` explicit base `B = 64` vs `B = 16` (`16 < 32 ∧ 32 < 64`) and depth-2 exponent
   denominator `64^3 = 262144`;
5. `[ABFR94]` central binomial witness at `m = 6`: `C(6, 3)^2 * 7 = 20^2 * 7 = 2800 ≤ 4096 = 4^6`.
-/
theorem css16_numerical_and_errata_decide_witnesses :
    (23 ^ 2 = 529 ∧ 24 ^ 2 = 576) ∧
    (12096 < 5 * 2645) ∧
    (27 ^ 4 > 524288) ∧
    (3 ^ 12 * 36 > 4 ^ 12) ∧
    (16 < 32 ∧ 32 < 64) ∧
    (64 ^ 3 = 262144) ∧
    (20 ^ 2 * 7 ≤ 4 ^ 6) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`css16_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the CSS '16 five-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem css16_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @css16_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@css16_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.CSS16ThresholdCircuitWireLBAtlas
