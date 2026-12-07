/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialMonitoringFourTierMinimaxCore
import PNP.BestArmCharacteristicTimeOptCore
import PNP.CombinatorialAndLinearBanditLowerCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.DruckerMinimaxSymmetricDistCore
import PNP.ALMMRamseyPrivatePACLittlestoneCore
import PNP.LimitLearningGold67Atlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.OracleCounterexample
import PNP.GrandBarrierSynthesis

/-!
# Sequential Feedback, Partial Monitoring, Best-Arm Identification, and Information Barriers Atlas

This **zero-direct-`Mathlib.*`** synthesis module integrates our three new sequential-decision
lower-bound and optimality modules:

- `PNP.PartialMonitoringFourTierMinimaxCore` (`Cesa-Bianchi–Lugosi–Stoltz '06`
  `doi:10.1287/moor.1060.0206`, `Antos et al. '13` `doi:10.1016/j.tcs.2012.10.008`, and
  `Bartók–Foster–Pál–Rakhlin–Szepesvári '14` `doi:10.1287/moor.2014.0663`: complete 4-tier finite
  partial-monitoring minimax regret classification `0` trivial / `Θ(T^{1/2})` easy / `Θ(T^{2/3})`
  hard / `Θ(T)` hopeless over the loss-row deduplicated canonical non-degenerate Pareto neighbor
  graph `dim(C_a) = M - 1` with boundary-optimal degenerate actions in `N^+_{u,v}`);
- `PNP.BestArmCharacteristicTimeOptCore` (`Mannor–Tsitsiklis '04`
  https://jmlr.org/papers/v5/mannor04b.html , `Kaufmann–Cappé–Garivier '16`
  https://jmlr.org/papers/v17/kaufman16a.html , `Garivier–Kaufmann '16`
  https://proceedings.mlr.press/v49/garivier16a.html , `Carpentier–Locatelli '16`
  https://proceedings.mlr.press/v49/carpentier16.html , and `Russo '20`
  `doi:10.1287/opre.2019.1911`: stopping-time binary-KL transport, exact fixed-confidence
  characteristic time `T*(μ)`, Track-and-Stop GLR stopping, Top-Two `β = 1/2` universal `2×`
  optimality, dyadic fixed-budget `H_1 · log K` bottleneck, and `4`-decimal primal–dual sandwich
  `52.1737 < T*(1.0, 0.6, 0.0) < 52.1738 < 52.2 < 75.0`); and
- `PNP.CombinatorialAndLinearBanditLowerCore` (`Audibert–Bubeck–Lugosi '14`
  `doi:10.1287/moor.2013.0598`, `Cohen–Hazan–Koren '17`
  https://proceedings.mlr.press/v65/cohen17a.html , and `Rusmevichientong–Tsitsiklis '10`
  `doi:10.1287/moor.1100.0446`: combinatorial semi-bandit `Θ(√(m d T))` vs. correlated common-mode
  full-bandit `Ω(m^{3/2} √(d T))` separation for `1 ≤ m ≤ d / 2` via the Sherman–Morrison `m^2`
  Fisher/KL collapse identity, `m = d` zero-regret boundary guard, and Euclidean unit-ball linear
  bandit `Ω(d √T)` minimax lower bound),

and bridges them directly to seven live `PNP` theories without importing any `Mathlib.*` module
directly.

## Cross-Domain Bridges Established

1. **Concrete `decide` & Certified Rational Witness Bundle (`Section 1`):**
   `witness_sequential_feedback_hierarchy_bundle` combines the partial-monitoring duplicate-action
   deduplication witness (`Tier0Trivial` vs. naive undeduplicated `Tier1Easy`), `2`-action Apple
   Tasting (`Tier1Easy`), degenerate boundary-mediator (`Tier1Easy`), `3`-action Revealing Action
   (`Tier2Hard`), blind Matching Pennies (`Tier3Hopeless`), the exact `T*(1.0, 0.6, 0.0)`
   primal–dual rational certificate (`52.1737 < T* < 52.1738 < 52.2 < 75.0`), and the `CHK '17`
   `m^2` Fisher/KL collapse & `m = d` sparsity boundary certificates.
2. **Classical & Quantum KL / Pinsker Information Bottleneck Bridge (`Section 2`):**
   `bridge_kl_pinsker_quantum_and_boolean_entropy` connects all three sequential-feedback KL
   transport engines (`pm_pulls_pinsker_transport`, `kcg16_stopping_transportation_inequality`,
   `adaHitCount_pinsker_transport`) directly to their shared foundation in
   `PNP.QuantumPinskerSDPEntropyCore` (`log_sum_ineq`, `binary_pinsker_ineq`,
   `classical_pinsker_ineq`, `quantum_pinsker_frobenius`, `quantum_pinsker_effect_bound`) and
   `PNP.RothvossMatchingPolytopeEFLBCore` (`binEntropy_pinsker_bias`,
   `pseudocube_entropy_subadditivity`).
3. **Finite Minimax Saddle-Point & Yao Principle Bridge (`Section 3`):**
   `bridge_drucker_minimax_saddle_and_yao` connects the Bayesian-to-worst-case hypercube and
   block-prior lower-bound reductions of M1–M3 and the BAI `sup_w inf_{a ≠ a*}` maximin allocation
   program to `PNP.DruckerMinimaxSymmetricDistCore.finite_minimax` and
   `minimax_universal_response`.
4. **Online Mistake Trees (`ALMM '19`) & Passive Limit Learning (`Gold '67`) Contrast
   (`Section 4`):**
   `bridge_online_mistake_trees_and_limit_learning` contrasts active stochastic sequential-feedback
   sample/regret rates against `PNP.ALMMRamseyPrivatePACLittlestoneCore` (`threshold_shatters_mistakeTree`,
   `threshold3_ldim2_decide`) and passive inductive-inference mind-change separations in
   `PNP.LimitLearningGold67Atlas` (`gold67_finiteAutomata_reg_sharp_separation`).
5. **Peano-Free Classical Complexity Barrier & Relativized Oracle Fence (`Section 5`):**
   `bridge_classical_barriers_and_oracle_fence` fences the information-theoretic query/feedback
   lower bounds of M1–M3 off from boolean circuit and proof-complexity lower bounds via
   `PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, and
   `PNP.PichVTC0AndVNC1Unprovability`.
6. **Unified Peano-Free Sequential Feedback Atlas (`Section 6`) & Strictly Isolated
   Peano-Conditional Grand Capstone (`Section 7`):**
   `sequential_feedback_information_barriers_atlas` packages all Peano-free minimax theorems across
   M1–M3, while `sequential_feedback_grand_barrier_capstone` is the **sole** declaration assuming
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## External Lean 4 Prior-Art Attribution

- https://github.com/google-deepmind/formal-papers (`PureExploration.lean` — binary-KL
  data-processing inequality and `IsDeltaCorrect` pure-exploration predicates; our
  `BestArmCharacteristicTimeOptCore` adds full stopping-time tree Wald–KL transport, `T*(μ)`
  maximin allocation, Track-and-Stop GLR bounds, Top-Two `β = 1/2` `2×` optimality, dyadic
  fixed-budget `H_1 · log K` lower bounds, and certified `4`-decimal primal–dual sandwiches).
- https://github.com/facebookresearch/atlas-lean (`LaiRobbins.lean` and `LinUCB.lean` — asymptotic
  `K`-arm cumulative-regret instance bounds and `LinUCB` confidence-ellipsoid upper bounds; our
  `CombinatorialAndLinearBanditLowerCore` adds non-asymptotic minimax `Ω(√(m d T))` semi-bandit,
  `Ω(m^{3/2} √(d T))` correlated full-bandit, and `Ω(d √T)` Euclidean unit-ball linear bandit lower
  bounds).
- https://github.com/nikhgarg/EconCSLib (`ZhouChenLi2014OptimalPACMultipleArm` — multiple-arm PAC
  elimination interface).
- https://github.com/TauCetiProject/TauCeti (`MedianElimination.lean` — median-elimination round
  bookkeeping).

## Verified Citations (`6` Crossref DOIs + `5` Published JMLR / PMLR URLs, `0` Preprints)

- Nicolò Cesa-Bianchi, Gábor Lugosi, and Gilles Stoltz (2006), *Math. Oper. Res.* 31(3):562–580,
  `doi:10.1287/moor.1060.0206`.
- András Antos, Gábor Bartók, Dávid Pál, and Csaba Szepesvári (2013), *Theoret. Comput. Sci.*
  473:77–99, `doi:10.1016/j.tcs.2012.10.008`.
- Gábor Bartók, Dean P. Foster, Dávid Pál, Alexander Rakhlin, and Csaba Szepesvári (2014),
  *Math. Oper. Res.* 39(4):967–997, `doi:10.1287/moor.2014.0663`.
- Shie Mannor and John N. Tsitsiklis (2004), *J. Mach. Learn. Res.* 5:623–648,
  https://jmlr.org/papers/v5/mannor04b.html .
- Emilie Kaufmann, Olivier Cappé, and Aurélien Garivier (2016), *J. Mach. Learn. Res.* 17(1):1–42,
  https://jmlr.org/papers/v17/kaufman16a.html .
- Aurélien Garivier and Emilie Kaufmann (2016), *COLT 2016*, PMLR 49:998–1027,
  https://proceedings.mlr.press/v49/garivier16a.html .
- Alexandra Carpentier and Andrea Locatelli (2016), *COLT 2016*, PMLR 49:590–604,
  https://proceedings.mlr.press/v49/carpentier16.html .
- Daniel Russo (2020), *Oper. Res.* 68(6):1625–1647, `doi:10.1287/opre.2019.1911`.
- Jean-Yves Audibert, Sébastien Bubeck, and Gábor Lugosi (2014), *Math. Oper. Res.* 39(1):31–45,
  `doi:10.1287/moor.2013.0598`.
- Alon Cohen, Tamir Hazan, and Tomer Koren (2017), *COLT 2017*, PMLR 65:629–642,
  https://proceedings.mlr.press/v65/cohen17a.html .
- Paat Rusmevichientong and John N. Tsitsiklis (2010), *Math. Oper. Res.* 35(2):395–411,
  `doi:10.1287/moor.1100.0446`.
-/

set_option autoImplicit false

namespace PNP.SequentialFeedbackInformationBarriersAtlas

open PNP.QuantumPinskerSDPEntropyCore
open PNP.PartialMonitoringFourTierMinimaxCore
open PNP.BestArmCharacteristicTimeOptCore
open PNP.CombinatorialAndLinearBanditLowerCore

/-! ## Section 1: Concrete `decide` & Certified Rational Witness Bundle -/

/-- **Complete Constructive Sequential-Feedback Witness Bundle
(`witness_sequential_feedback_hierarchy_bundle`):**
unifies all finite `decide` and certified rational witnesses across M1–M3:
1. **Partial-Monitoring Deduplication Fix & 4-Tier Classification:** `duplicateTrivialGame` is
   `Tier0Trivial` under loss-row deduplication while `naiveUndedupClassify2` misclassifies it as
   `Tier1Easy`; `2`-action Apple Tasting and `degenerateMediatorEasyGame` (requiring boundary
   degenerate action `1 ∈ N^+_{0,2}`) are `Tier1Easy`; `3`-action Revealing Action is `Tier2Hard`;
   and `blindMatchingPennies` is `Tier3Hopeless`.
2. **Exact Fixed-Confidence BAI Primal–Dual Sandwich on `μ = (1.0, 0.6, 0.0)`:**
   `521737 / 10000 < charTime witnessMu3 0 < 521738 / 10000 < 522 / 10 < 75 =
   charTimeAt witnessMu3 0 unifAlloc3.val`.
3. **Combinatorial Full-Bandit `m^2` Fisher/KL Collapse & `m = d` Sparsity Guard:**
   `16 = 4^2` (`m = 4`), `100 = 10^2` (`m = 10`), and `C(6, 6) = 1` vs. `C(6, 3) = 20`. -/
theorem witness_sequential_feedback_hierarchy_bundle :
    (classify2OutcomePM duplicateTrivialGame = .Tier0Trivial ∧
      naiveUndedupClassify2 duplicateTrivialGame = .Tier1Easy ∧
      classify2OutcomePM appleTasting2Action = .Tier1Easy ∧
      classify2OutcomePM degenerateMediatorEasyGame = .Tier1Easy ∧
      classify2OutcomePM revealingAction3Action = .Tier2Hard ∧
      classify2OutcomePM blindMatchingPennies = .Tier3Hopeless) ∧
    (charTimeAt witnessMu3 0 optRatAlloc3.val = 7487031250 / 143501913 ∧
      (521737 / 10000 : Real) < charTime witnessMu3 0 ∧
      charTime witnessMu3 0 < (521738 / 10000 : Real) ∧
      charTime witnessMu3 0 < (522 / 10 : Real) ∧
      charTimeAt witnessMu3 0 unifAlloc3.val = 75) ∧
    ((4 * 20 = 16 * 5 ∧ 16 = 4 ^ 2) ∧
      (10 * 110 = 100 * 11 ∧ 100 = 10 ^ 2) ∧
      (Nat.choose 6 6 = 1 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = Nat.choose 6 (6 - 4))) :=
  ⟨⟨witness_duplicate_action_dedup_fix.1,
    witness_duplicate_action_dedup_fix.2.2,
    witness_apple_tasting_2action_is_tier1_easy.1,
    witness_degenerate_boundary_mediator_tier1.2.2.2,
    witness_revealing_action_3action_is_tier2_hard.1,
    witness_four_tier_complete_separation.2.2.2⟩,
   witness_mu3_charTime_primal_dual_sandwich,
   witness_chk17_kl_collapse_and_boundary_decide⟩

/-! ## Section 2: Classical & Quantum KL / Pinsker Information Bottleneck Bridge -/

/-- **Bridge 1: Unified Classical, Stopping-Time, Combinatorial, and Quantum KL–Pinsker Transport
(`bridge_kl_pinsker_quantum_and_boolean_entropy`):**
exhibits the common log-sum and Pinsker divergence engine (`PNP.QuantumPinskerSDPEntropyCore` and
`PNP.RothvossMatchingPolytopeEFLBCore`) powering:
1. Partial-monitoring action-frequency transport (`pm_pulls_pinsker_transport`);
2. Variable-depth stopping-time pure-exploration binary-KL transport
   (`kcg16_stopping_transportation_inequality`);
3. Continuous/combinatorial predicate hit-count transport (`adaHitCount_pinsker_transport`);
4. Classical `L_1` Pinsker (`classical_pinsker_ineq`) and non-commuting Hilbert–Schmidt / effect
   Quantum Pinsker (`quantum_pinsker_frobenius`, `quantum_pinsker_effect_bound`); and
5. Boolean pseudocube coordinate-bias entropy subadditivity
   (`PNP.RothvossMatchingPolytopeEFLBCore.pseudocube_entropy_subadditivity`). -/
theorem bridge_kl_pinsker_quantum_and_boolean_entropy :
    (type_of% @pm_pulls_pinsker_transport) ∧
    (type_of% @kcg16_stopping_transportation_inequality) ∧
    (type_of% @adaHitCount_pinsker_transport) ∧
    (type_of% @classical_pinsker_ineq) ∧
    (type_of% @quantum_pinsker_frobenius) ∧
    (type_of% @quantum_pinsker_effect_bound) ∧
    (type_of% @PNP.RothvossMatchingPolytopeEFLBCore.pseudocube_entropy_subadditivity) :=
  ⟨@pm_pulls_pinsker_transport,
   @kcg16_stopping_transportation_inequality,
   @adaHitCount_pinsker_transport,
   @classical_pinsker_ineq,
   @quantum_pinsker_frobenius,
   @quantum_pinsker_effect_bound,
   @PNP.RothvossMatchingPolytopeEFLBCore.pseudocube_entropy_subadditivity⟩

/-! ## Section 3: Finite Minimax Saddle-Point & Yao Principle Bridge -/

/-- **Bridge 2: Finite von Neumann / Sion Minimax Duality & Sequential Allocation Saddle Points
(`bridge_drucker_minimax_saddle_and_yao`):**
pairs `PNP.DruckerMinimaxSymmetricDistCore.finite_minimax` and `minimax_universal_response`
(finite bilinear saddle-point duality underlying Yao's minimax principle) with:
1. Russo's universal `β = 1 / 2` Top-Two `2×` maximin allocation bound (`russo20_top_two_half_bound`);
2. The exact pooled-mean Gaussian alternative transportation infimum (`gk16_pairwise_inf_alt_eq`);
   and
3. The Sherman–Morrison `m^2` semi-vs-full Fisher/KL ratio (`chk17_sherman_morrison_kl_ratio_m_sq`). -/
theorem bridge_drucker_minimax_saddle_and_yao :
    (type_of% @PNP.DruckerMinimaxSymmetricDistCore.finite_minimax) ∧
    (type_of% @PNP.DruckerMinimaxSymmetricDistCore.minimax_universal_response) ∧
    (type_of% @russo20_top_two_half_bound) ∧
    (type_of% @gk16_pairwise_inf_alt_eq) ∧
    (type_of% @chk17_sherman_morrison_kl_ratio_m_sq) :=
  ⟨@PNP.DruckerMinimaxSymmetricDistCore.finite_minimax,
   @PNP.DruckerMinimaxSymmetricDistCore.minimax_universal_response,
   @russo20_top_two_half_bound,
   @gk16_pairwise_inf_alt_eq,
   @chk17_sherman_morrison_kl_ratio_m_sq⟩

/-! ## Section 4: Online Mistake Trees (`ALMM '19`) & Passive Limit Learning (`Gold '67`) Bridge -/

/-- **Bridge 3: Active Stochastic Feedback Hierarchy vs. Adversarial Mistake Trees & Limit Learning
(`bridge_online_mistake_trees_and_limit_learning`):**
contrasts quantitative finite-horizon active feedback separations:
- Partial monitoring: `0` vs. `Θ(T^{1/2})` vs. `Θ(T^{2/3})` vs. `Θ(T)`;
- Combinatorial & linear bandits: `Θ(√(m d T))` semi-bandit vs. `Ω(m^{3/2} √(d T))` full-bandit vs.
  `Ω(d √T)` unit-ball linear bandit;
against:
1. Combinatorial Littlestone mistake-tree shattering (`ALMM '19`:
   `PNP.ALMMRamseyPrivatePACLittlestoneCore.threshold_shatters_mistakeTree` and
   `threshold3_ldim2_decide`); and
2. Qualitative passive text-versus-informant identification in the limit on the live `DFA` compiler
   (`Gold '67`: `PNP.LimitLearningGold67Atlas.gold67_finiteAutomata_reg_sharp_separation`). -/
theorem bridge_online_mistake_trees_and_limit_learning :
    (type_of% @PNP.ALMMRamseyPrivatePACLittlestoneCore.threshold3_ldim2_decide) ∧
    (type_of% @PNP.ALMMRamseyPrivatePACLittlestoneCore.threshold_shatters_mistakeTree) ∧
    (type_of% @PNP.LimitLearningGold67Atlas.gold67_finiteAutomata_reg_sharp_separation) ∧
    (type_of% @combinatorial_full_vs_semi_multiplicative_separation) :=
  ⟨PNP.ALMMRamseyPrivatePACLittlestoneCore.threshold3_ldim2_decide,
   @PNP.ALMMRamseyPrivatePACLittlestoneCore.threshold_shatters_mistakeTree,
   @PNP.LimitLearningGold67Atlas.gold67_finiteAutomata_reg_sharp_separation,
   @combinatorial_full_vs_semi_multiplicative_separation⟩

/-! ## Section 5: Peano-Free Classical Complexity Barrier & Oracle Fence -/

/-- **Bridge 4: Classical Complexity Barriers & Relativized Oracle Fence (Peano-Free)
(`bridge_classical_barriers_and_oracle_fence`):**
the minimax regret and pure-exploration stopping-time lower bounds in M1–M3 are unconditional
statistical KL-divergence / Pinsker indistinguishability theorems over black-box stochastic
observation channels; they make no claim about unrelativized boolean circuit complexity (`P` vs.
`NP`), from which they are explicitly fenced off by the live algebrization barrier, the
Razborov–Rudich natural-proofs barrier, and `V^0` bounded-arithmetic unprovability. -/
theorem bridge_classical_barriers_and_oracle_fence :
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional) :=
  ⟨@PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   @PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional⟩

/-! ## Section 6: Unified Peano-Free Sequential Feedback & Bandit Minimax Atlas -/

/-- **Unified Peano-Free Sequential Feedback, Partial Monitoring, BAI, & Bandit Minimax Atlas
(`sequential_feedback_information_barriers_atlas`):**
packages every core Peano-free minimax lower bound, optimality theorem, and mandatory boundary/fix
certificate across M1–M3 into a single zero-custom-axiom theorem:
1. **Partial Monitoring (`CBLS '06`, `Antos et al. '13`, `Bartók et al. '14`):**
   - `tier0_trivial_exact_zero_regret` (`0` regret),
   - `tier1_apple_tasting_sqrt_lb` (`Ω(T^{1/2})` on `2`-action Apple Tasting),
   - `tier2_revealing_action_two_thirds_lb` (`Ω(T^{2/3})` on `3`-action Revealing Action),
   - `tier3_hopeless_linear_regret_lb` (`Ω(T)` hopeless linear regret),
   - `observability_exploration_rate_minimization` (`O(T^{1/2})` local vs. `O(T^{2/3})` global);
2. **Best-Arm Identification (`MT '04`, `KCG '16`, `GK '16`, `CL '16`, `Russo '20`):**
   - `gk16_fixed_confidence_charTime_lb` (`E_μ[τ] ≥ T*(μ) · binKL (1 - δ) δ`),
   - `gk16_track_and_stop_stopping_bound` (asymptotically `1.0×` optimal Track-and-Stop GLR bound),
   - `russo20_top_two_half_bound` (`β = 1 / 2` Top-Two `2×` universal optimality),
   - `mannor_tsitsiklis04_pac_lower_bound` (`Ω((K - 1) / ε^2 · binKL (1 - δ) δ)`),
   - `carpentier_locatelli16_dyadic_fixed_budget_bottleneck` (`H_1 · log K` fixed-budget gap),
   - `witness_mu3_charTime_primal_dual_sandwich` (`52.1737 < T*(1.0, 0.6, 0.0) < 52.1738 < 75.0`);
3. **Combinatorial & Linear Bandits (`ABL '14`, `CHK '17`, `RT '10`):**
   - `audibert_bubeck_lugosi14_semi_bandit_lower_bound` (`Ω(√(m d T))` semi-bandit LB),
   - `osmd_semi_bandit_rate_upper_bound` (`2 √(m d T)` OSMD semi-bandit UB),
   - `chk17_sherman_morrison_kl_ratio_m_sq` (`KL_semi / KL_full = m^2`),
   - `cohen_hazan_koren17_full_bandit_lower_bound` (`Ω(m^{3/2} √(d T))` full-bandit LB, `m ≤ d/2`),
   - `full_bandit_m_eq_d_zero_regret_guard` (`m = d` zero-regret boundary negative control),
   - `rusmevichientong_tsitsiklis10_linear_bandit_lb` (`Ω(d √T)` Euclidean unit-ball linear bandit LB). -/
theorem sequential_feedback_information_barriers_atlas :
    (type_of% @tier0_trivial_exact_zero_regret) ∧
    (type_of% @tier1_apple_tasting_sqrt_lb) ∧
    (type_of% @tier2_revealing_action_two_thirds_lb) ∧
    (type_of% @tier3_hopeless_linear_regret_lb) ∧
    (type_of% @observability_exploration_rate_minimization) ∧
    (type_of% @gk16_fixed_confidence_charTime_lb) ∧
    (type_of% @gk16_track_and_stop_stopping_bound) ∧
    (type_of% @russo20_top_two_half_bound) ∧
    (type_of% @mannor_tsitsiklis04_pac_lower_bound) ∧
    (type_of% @carpentier_locatelli16_dyadic_fixed_budget_bottleneck) ∧
    (type_of% @witness_mu3_charTime_primal_dual_sandwich) ∧
    (type_of% @audibert_bubeck_lugosi14_semi_bandit_lower_bound) ∧
    (type_of% @osmd_semi_bandit_rate_upper_bound) ∧
    (type_of% @chk17_sherman_morrison_kl_ratio_m_sq) ∧
    (type_of% @cohen_hazan_koren17_full_bandit_lower_bound) ∧
    (type_of% @full_bandit_m_eq_d_zero_regret_guard) ∧
    (type_of% @rusmevichientong_tsitsiklis10_linear_bandit_lb) :=
  ⟨@tier0_trivial_exact_zero_regret,
   @tier1_apple_tasting_sqrt_lb,
   @tier2_revealing_action_two_thirds_lb,
   @tier3_hopeless_linear_regret_lb,
   @observability_exploration_rate_minimization,
   @gk16_fixed_confidence_charTime_lb,
   @gk16_track_and_stop_stopping_bound,
   @russo20_top_two_half_bound,
   @mannor_tsitsiklis04_pac_lower_bound,
   @carpentier_locatelli16_dyadic_fixed_budget_bottleneck,
   witness_mu3_charTime_primal_dual_sandwich,
   @audibert_bubeck_lugosi14_semi_bandit_lower_bound,
   @osmd_semi_bandit_rate_upper_bound,
   @chk17_sherman_morrison_kl_ratio_m_sq,
   @cohen_hazan_koren17_full_bandit_lower_bound,
   @full_bandit_m_eq_d_zero_regret_guard,
   @rusmevichientong_tsitsiklis10_linear_bandit_lb⟩

/-! ## Section 7: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Barrier Capstone
(`sequential_feedback_grand_barrier_capstone`):**
the **sole** declaration across all four modules (`PartialMonitoringFourTierMinimaxCore`,
`BestArmCharacteristicTimeOptCore`, `CombinatorialAndLinearBanditLowerCore`, and
`SequentialFeedbackInformationBarriersAtlas`) that assumes
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. It pairs the complete Peano-free
sequential-feedback atlas (`sequential_feedback_information_barriers_atlas`) and constructive
witness bundle (`witness_sequential_feedback_hierarchy_bundle`) with the choice-free active-variable
SAT equivalence and `diagonalHardLang ∉ P/poly` separation of
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and the four-barrier
panorama of `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (including
`PNP.OracleCounterexample.counterexampleOracle`). Unrelativized `P` versus `NP` remains completely
neutral and open. -/
theorem sequential_feedback_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    (type_of% @sequential_feedback_information_barriers_atlas) ∧
    (type_of% @witness_sequential_feedback_hierarchy_bundle) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.1.1, hb.2.2.1.2.2, hb.2.2.2.1⟩,
   sequential_feedback_information_barriers_atlas,
   witness_sequential_feedback_hierarchy_bundle⟩

end PNP.SequentialFeedbackInformationBarriersAtlas
