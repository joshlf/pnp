/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CK16StrongFoolingDiscreetCore
import PNP.CK16BinomialPowerSumTailCore
import PNP.CK16DetStreamingAndGraphBoundsTheorem
import PNP.CCK10DyckAndPriorityQueueStreamingTheorem
import PNP.GraphStreamingSpaceBarriersAtlas
import PNP.LNW14LinearSketchCollapseCore
import PNP.DeterministicQueryLiftingCore
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Strong Fooling Sets for Multi-Player Communication & Deterministic Streaming (`CK16`)

This synthesis atlas unifies the four-module zero-black-box formalization of Amit Chakrabarti and
Sagar Kale, *"Strong Fooling Sets for Multi-Player Communication with Applications to Deterministic
Estimation of Stream Statistics"*, *FOCS 2016* (`https://doi.org/10.1109/FOCS.2016.14`) and
*ECCC TR16-111* (`https://eccc.weizmann.ac.il/report/2016/111/`), using zero direct `Mathlib`
imports (`PNP.*` only) and standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.CK16StrongFoolingDiscreetCore`: proves Kraft's inequality, `BlackboardProto` and
   `DiscreetProto` rectangle/smooth-neighborhood theory (`Lemmas 2.1–2.8`, `Observation 2.6`,
   `Observation 3.1`), `EQ-DIST` (`Theorem 3.2`), the `O(1)`-vs-`Ω(n)` blackboard-vs-discreet
   separation (`eqDistBlackboardProto_correct_and_cost`), `EQ-SPRD` (`Theorem 3.3`), greedy
   constant-weight packing (`Lemma 3.5`, `Theorem 3.4`), `EQ-DR` (`Theorem 5.1`), and two-party
   XOR-connectivity (`XCONN`) with an inline Gilbert–Varshamov code (`Theorem 5.2` / `§5.2`).
2. `PNP.CK16BinomialPowerSumTailCore`: proves indicator and binomial Chernoff bounds (`Lemma 6.2`),
   the `[CK16-E1]`-repaired binomial `k`-th power-sum upper tail (`Theorem 6.1`), the lower tail
   (`Lemma 6.3`), the `[CK16-E3]`-repaired empirical-entropy lower tail (`Lemma 6.4` with explicit
   `T / q ≤ t` threshold and `32 / 16 < ln(4e)` refutation), inline Karamata's inequality, the
   `g(0) = 0` necessity counterexample, `Lemma 6.5` convex-shift bounds, bucket `rpow` inequalities,
   probabilistic separating-matrix existence, and empirical-entropy chain rule.
3. `PNP.CK16DetStreamingAndGraphBoundsTheorem`: defines pure finite-state deterministic multi-pass
   streaming `DetMultiPassStreamAlgo` with bidirectional `CCK10.StreamAlg` bridges and `[CK16-E4]`
   `2 * p * s` `DiscreetProto` compilation, proves `Theorems 4.1–4.2` (with `[CK16-E5]` `t = 10`
   refutation and `t ≥ 11` repair), `Theorems 4.6–4.8` (`F_k` for `k > 1`, `F_k` for `0 ≤ k < 1`,
   and `ENT`), matching deterministic upper bounds (`Theorems 4.9–4.10` with inline Boyer–Moore
   majority invariant), and vertex-arrival `MMSE` lower and upper bounds (`Theorem 5.2`).
4. `PNP.CK16StrongFoolingStreamingAtlas` (this module): verifies concrete kernel `decide` witnesses,
   bundles all core theorems in `CK16StrongFoolingStreamingAtlasPackage`, constructs clocked
   `Type 0` `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` evaluators for 3-player 2-bit
   `EQ-DIST` and 3-element Boyer–Moore stream majority, anchors live streaming and rectangle-lifting
   modules (`CCK10`, `GraphStreamingSpaceBarriersAtlas`, `LNW14`, `DeterministicQueryLiftingCore`),
   connects Peano-freely to all four complexity barriers, and isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone.
-/

set_option autoImplicit false

namespace PNP.CK16StrongFoolingStreamingAtlas

open PNP.CK16StrongFoolingDiscreetCore
open PNP.CK16BinomialPowerSumTailCore
open PNP.CK16DetStreamingAndGraphBoundsTheorem

/-! ## Section 1: Concrete Kernel Witnesses & Master `CK16` Theorem Package -/

-- Concrete 2-bit and 3-bit vector constructors for kernel `decide` witnesses.
private def mkBool2 (b0 b1 : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => b0
  | _ => b1

private def mkBool3 (b0 b1 b2 : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | _ => b2

/-- **Concrete Kernel-Checked `CK16` Witnesses (`concrete_ck16_witnesses`):**
Verifies exact evaluations of Boyer–Moore `bmRun` on strict-majority vs. balanced streams,
`hammingDist` and `hamming` on concrete bitvectors, `Observation 3.1` and `Lemma 3.5` binomial
identities, concrete 3-player 2-bit `eqDistTrivialDiscreetProto` acceptance/rejection, and
`bipVertexStream` length. -/
theorem concrete_ck16_witnesses :
    bmRun ([0, 1, 0, 0, 1] : List (Fin 2)) = (some 0, 1) ∧
    bmRun ([0, 1, 1, 0] : List (Fin 2)) = (none, 0) ∧
    hammingDist (mkBool3 true false true) (mkBool3 false false false) = 2 ∧
    hamming (mkBool3 true false true) = 2 ∧
    6 ^ 2 * Nat.choose 4 2 ≤ 4 ^ 2 * Nat.choose 6 2 ∧
    Nat.choose 6 4 * Nat.choose 4 2 = Nat.choose 6 2 * Nat.choose 4 2 ∧
    (eqDistTrivialDiscreetProto 2 3 (by decide)).eval (fun _ => mkBool2 true false) = true ∧
    (eqDistTrivialDiscreetProto 2 3 (by decide)).eval
      (fun i => mkBool2 (i.1 == 0) (i.1 == 1)) = false ∧
    (bipVertexStream (fun i : Fin 2 => ({i} : Finset (Fin 2)))).length = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Master theorem bundle covering every core lemma, main communication/streaming/graph theorem,
repair (`[CK16-E1]`, `[CK16-E3]`, `[CK16-E4]`, `[CK16-E5]`), counterexample, and matching upper
bound across `CK16` (`https://doi.org/10.1109/FOCS.2016.14`). -/
structure CK16StrongFoolingStreamingAtlasPackage : Prop where
  -- Kraft's inequality `∑ 2^{-|u|} ≤ 1` for finite prefix-free binary codes.
  kraft_ineq : type_of% @kraft_inequality
  -- Prefix-free code cardinality bound `|S| ≤ 2^B`.
  prefixFree_card_ub : type_of% @prefixFree_card_le_two_pow
  -- Lemma 2.1: blackboard protocol transcript monochromatic rectangle property.
  lem2_1_blackboard_rect : type_of% @lem_2_1_rectangle_property.{0, 0}
  -- Two-player `BlackboardProto` bridge to `DeterministicQueryLiftingCore.MonoRect`.
  blackboard_two_player_rect : type_of% @blackboard_two_player_monoRect_spec
  -- Lemma 2.2 (blackboard): weak fooling set lower bound `|P| ≤ K · 2^C`.
  lem2_2_weak_fooling_blackboard : type_of% @lem_2_2_weak_fooling_set_bound.{0, 0}
  -- Lemma 2.3: generalized rectangle property for smooth neighborhoods in discreet protocols.
  lem2_3_gen_rect : type_of% @lem_2_3_generalized_rectangle_property.{0, 0}
  -- Lemma 2.4: `i`-equivalence single-coordinate substitution invariance.
  lem2_4_iEquiv_update : type_of% @lem_2_4_iEquiv_update_equiv.{0, 0}
  -- Lemma 2.5: iterative block-pruning existence of wide smooth neighborhoods.
  lem2_5_smooth_neighborhood : type_of% @lem_2_5_exists_smooth_neighborhood.{0, 0}
  -- Observation 2.6: union of small color classes has cardinality `< L · A`.
  obs2_6_small_blocks : type_of% @obs_2_6_small_blocks_card_lt.{0, 0}
  -- Lemma 2.2 (discreet): weak fooling set lower bound for discreet protocols.
  lem2_2_weak_fooling_discreet : type_of% @lem_2_2_discreet_weak_fooling_bound.{0, 0}
  -- Lemma 2.8: Strong Fooling Set Theorem `|F| / (2 t · 2^B) < K`.
  lem2_8_strong_fooling : type_of% @lem_2_8_strong_fooling_set_bound.{0, 0}
  -- Observation 3.1 (integer form): `n^k C(ℓ, k) ≤ ℓ^k C(n, k)`.
  obs3_1_choose_nat : type_of% @obs_3_1_choose_nat
  -- Observation 3.1 (ratio form): `(n / ℓ)^k ≤ C(n, k) / C(ℓ, k)`.
  obs3_1_choose_ratio : type_of% @obs_3_1_choose_ratio_ge_pow
  -- Theorem 3.2: `EQ-DIST` discreet communication lower bound `B ≥ n - log₂ t - 2`.
  thm3_2_eqDist_lb : type_of% @thm_3_2_eqDist_lb
  -- Matching `(n + 1)`-bit discreet upper bound for `EQ-DIST`.
  eqDist_discreet_upper : type_of% @eqDist_discreet_ub
  -- `O(1)`-per-player blackboard protocol correctness and cost for `EQ-DIST`.
  eqDist_blackboard_ub : type_of% @eqDistBlackboardProto_correct_and_cost
  -- Explicit `O(1)` blackboard vs. `Ω(n)` discreet separation at `t = n + 1`.
  blackboard_vs_discreet_sep : type_of% @blackboard_vs_discreet_O1_vs_Omega_n_separation
  -- Theorem 3.3 (combinatorial form): `EQ-SPRD` lower bound via `Observation 3.1`.
  thm3_3_eqSprd_nat : type_of% @thm_3_3_eqSprd_nat_lb
  -- Theorem 3.3 (real-parameterized form): `EQ-SPRD_{n,t,β,γ}` lower bound.
  thm3_3_eqSprd_real : type_of% @thm_3_3_eqSprd_lb
  -- Lemma 3.5: inline greedy constant-weight `(n, r, s)` set packing.
  lem3_5_packing : type_of% @lem_3_5_greedy_packing
  -- Theorem 3.4: small-`t` `EQ-SPRD` lower bound `2 e β^2 n - 2 log₂ t - 9 ≤ B`.
  thm3_4_eqSprd_small_t : type_of% @thm_3_4_eqSprd_small_t_lb
  -- Theorem 5.1 (combinatorial form): `EQ-DR` discreet lower bound via Hall-type DR witness.
  thm5_1_eqDR_nat : type_of% @thm_5_1_eqDR_nat_lb
  -- Theorem 5.1 (real-parameterized form): `EQ-DR` `Ω(β n log(1 / β))` lower bound.
  thm5_1_eqDR_real : type_of% @thm_5_1_eqDR_lb
  -- Two-clique union `k`-edge-connectivity criterion for `XCONN`.
  clique_union_k_conn : type_of% @clique_union_k_edge_connected
  -- Plain 2-party `XCONN` `Ω(h)` blackboard lower bound.
  xconn_plain : type_of% @xconn_plain_lb
  -- Inline Gilbert–Varshamov binary code existence theorem.
  gilbert_varshamov : type_of% @gilbert_varshamov_code
  -- Section 5.2 / Theorem 5.2 (`XCONN`): strong-promise `(h / 4)`-edge-connected `Ω(h^2)` bound.
  thm5_2_xconn_strong : type_of% @thm_5_2_xconn_strong_promise_lb
  -- Lemma 6.2 (indicator form): relative-entropy Chernoff tail for i.i.d. indicators.
  lem6_2_indicator : type_of% @lem_6_2_indicator_chernoff.{0}
  -- Lemma 6.2 (binomial form): exact KL-divergence binomial upper tail.
  lem6_2_binomial : type_of% @lem_6_2_binomial_chernoff
  -- Multiplicative Chernoff lower tail `exp(-δ^2 q t / 2)`.
  chernoff_lower : type_of% @chernoff_lower_tail
  -- Multiplicative Chernoff upper tail `exp(-δ^2 q t / 3)`.
  chernoff_upper : type_of% @chernoff_upper_tail
  -- `[CK16-E1]` boundary witness showing `M = ⌊log₂(1 / θ) / (k - 1)⌋ = 0` for valid `q < 1/(2e^2)`.
  ck16_e1_witness : type_of% @ck16_e1_M_zero_witness
  -- Theorem 6.1 (`[CK16-E1]`-repaired): binomial `k`-th power-sum upper tail (`M = max 1 ...`).
  thm6_1_power_upper_tail : type_of% @thm_6_1_power_sum_upper_tail
  -- Lemma 6.3: binomial `k`-th power-sum lower tail for `k ≥ 0`.
  lem6_3_power_lower_tail : type_of% @lem_6_3_power_sum_lower_tail
  -- `[CK16-E3]` refutation of printed `32 / (16 q) ≤ t` (`32 / 16 = 2 < ln(4e)`).
  ck16_e3_refutation : type_of% @ck16_e3_bug_a_refutation
  -- `[CK16-E3]` repaired threshold `40 ≤ q t → ln(4e) < q t / 16`.
  ck16_e3_repair : type_of% @ck16_e3_bug_a_repair_threshold
  -- Lemma 6.4 weak warm-up tail (`40 / q ≤ t`, `n ≥ 8`).
  lem6_4_weak : type_of% @lem_6_4_weak_repaired
  -- Lemma 6.4 (`[CK16-E3]`-repaired): `(1 ± δ)` empirical-entropy tail with explicit `T / q ≤ t`.
  lem6_4_entropy : type_of% @lem_6_4_entropy_tail
  -- Inline Karamata majorization inequality on `Set.Ici 0`.
  karamata_majorization : type_of% @karamata_inequality
  -- Necessity counterexample for the `g(0) = 0` guard in `Lemma 4.3` / `Lemma 6.5`.
  lem4_3_g0_counterexample : type_of% @ck16_lem_4_3_g0_guard_counterexample
  -- Lemma 6.5: convex-shift upper and lower bounds for bounded-entry frequency vectors.
  lem6_5_convex : type_of% @lem_6_5_convex_shift
  -- Bucket `rpow` convexity bounds for `k > 1`, `0 < k < 1`, and `k = 0`.
  bucket_gt1 : type_of% @bucket_rpow_gt1_bounds.{0}
  -- Bucket `rpow` concavity bounds for `0 < k < 1`.
  bucket_lt1 : type_of% @bucket_rpow_lt1_bounds.{0}
  -- Bucket presence bounds for `F_0`.
  bucket_f0 : type_of% @bucket_f0_bounds.{0}
  -- Probabilistic existence of `(2^N × n)` separating matrices from row/submatrix tail bounds.
  separating_matrix : type_of% @exists_separating_matrix_of_tails
  -- Empirical entropy nonnegativity and `log₂ n` upper bound.
  empEntropy_bounds : type_of% @empEntropy_le_logb
  -- Empirical entropy heavy-element chain rule for `Theorem 4.10`.
  empEntropy_chain : type_of% @empEntropy_chain_rule
  -- Finite-state `DetMultiPassStreamAlgo.ofFiniteState` evaluation theorem.
  ofFiniteState_correct : type_of% @DetMultiPassStreamAlgo.ofFiniteState_eval
  -- Deterministic-to-`CCK10.StreamAlg` evaluation bridge.
  toCCK10_eval : type_of% @DetMultiPassStreamAlgo.toCCK10StreamAlg_evalOut
  -- Deterministic-to-`CCK10.StreamAlg` `0`-error language solver bridge.
  toCCK10_zero_err : type_of% @DetMultiPassStreamAlgo.toCCK10StreamAlg_zero_error
  -- Coin-fixing `CCK10.StreamAlg`-to-deterministic evaluation bridge.
  ofCCK10_eval : type_of% @DetMultiPassStreamAlgo.ofCCK10StreamAlg_eval
  -- `[CK16-E4]` `p`-pass `s`-bit streaming to `DiscreetProto` semantic evaluation theorem.
  stream_to_discreet_eval : type_of% @streamToDiscreetProto_eval.{0}
  -- `[CK16-E4]` exact `2 * p * s` per-player local-transcript bound.
  stream_to_discreet_cost : type_of% @streamToDiscreetProto_isBounded.{0}
  -- `NoSelfMessages` invariant for compiled streaming protocols.
  stream_to_discreet_noSelf : type_of% @streamToDiscreetProto_noSelfMessages.{0}
  -- High-Yes `α`-estimator gap-separation compilation lemma.
  alpha_gap_hi : type_of% @alphaEstimator_separates_gap_hi.{0}
  -- Low-Yes `α`-estimator gap-separation compilation lemma.
  alpha_gap_lo : type_of% @alphaEstimator_separates_gap_lo.{0}
  -- Theorem 4.1: warm-up `F_k` (`0 ≤ k < 1`) lower bounds `Ω(n^{1-k}/α)` and `Ω(n/α^{2/(1-k)})`.
  thm4_1_fk_warmup : type_of% @thm_4_1_fk_warmup_lb
  -- `[CK16-E5]` refutation of `e · t / (t - 1) ≤ 3` at `t = 10`.
  ck16_e5_t10_refutation : type_of% @ck16_e5_thm_4_2_t10_refutation
  -- `[CK16-E5]` repair at `t ≥ 11` with explicit ceiling slack `102 / (β^2 t) ≤ n`.
  ck16_e5_t11_repair : type_of% @ck16_e5_thm_4_2_t11_repair
  -- Theorem 4.2 (`[CK16-E5]`-repaired): warm-up higher-moment `F_k` (`k > 1`) lower bound.
  thm4_2_fk_higher_warmup : type_of% @thm_4_2_fk_higher_warmup_lb
  -- Theorem 4.6: improved `F_k` (`k > 1`) lower bound `Ω(n / (α^{k/(k-1)} (log₂ log₂ α)^2))`.
  thm4_6_fk_gt1 : type_of% @thm_4_6_fk_gt1_lb
  -- Theorem 4.7: optimal `F_k` (`0 ≤ k < 1`) lower bound `Ω(n / α^{1/(1-k)})`.
  thm4_7_fk_lt1 : type_of% @thm_4_7_fk_lt1_lb
  -- Theorem 4.8: deterministic multi-pass `ENT` lower bound `Ω(n^{1 / ((1 + ε) α)})`.
  thm4_8_entropy : type_of% @thm_4_8_entropy_lb
  -- Theorem 4.9: matching deterministic `F_k` upper bounds across `k = 0`, `(0,1)`, `1`, `> 1`.
  thm4_9_fk_ub : type_of% @thm_4_9_fk_upper_bounds
  -- Boyer–Moore / Misra–Gries single-counter majority invariant.
  boyer_moore_inv : type_of% @bmRun_majority_invariant
  -- Theorem 4.10: matching 2-pass `O(log(n m))`-bit `(1 + log₂ n)`-estimator for `ENT`.
  thm4_10_entropy_ub : type_of% @thm_4_10_entropy_upper_bound
  -- Theorem 5.2 (`MMSE`): deterministic multi-pass vertex-arrival `Ω(n / α)` lower bound.
  thm5_2_mmse : type_of% @thm_5_2_mmse_lb
  -- Maximal bipartite matching `2`-approximation theorem.
  maximal_matching_two_approx : type_of% @maximal_bipMatching_two_approx
  -- Matching 1-pass `n`-bit deterministic `2`-estimator upper bound for `MMSE`.
  mmse_one_pass_ub : type_of% @mmse_one_pass_two_approx_ub

/-- Canonical inhabited witness of `CK16StrongFoolingStreamingAtlasPackage` verified using only
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem ck16_strong_fooling_streaming_grand_atlas : CK16StrongFoolingStreamingAtlasPackage where
  kraft_ineq := @kraft_inequality
  prefixFree_card_ub := @prefixFree_card_le_two_pow
  lem2_1_blackboard_rect := @lem_2_1_rectangle_property.{0, 0}
  blackboard_two_player_rect := @blackboard_two_player_monoRect_spec
  lem2_2_weak_fooling_blackboard := @lem_2_2_weak_fooling_set_bound.{0, 0}
  lem2_3_gen_rect := @lem_2_3_generalized_rectangle_property.{0, 0}
  lem2_4_iEquiv_update := @lem_2_4_iEquiv_update_equiv.{0, 0}
  lem2_5_smooth_neighborhood := @lem_2_5_exists_smooth_neighborhood.{0, 0}
  obs2_6_small_blocks := @obs_2_6_small_blocks_card_lt.{0, 0}
  lem2_2_weak_fooling_discreet := @lem_2_2_discreet_weak_fooling_bound.{0, 0}
  lem2_8_strong_fooling := @lem_2_8_strong_fooling_set_bound.{0, 0}
  obs3_1_choose_nat := @obs_3_1_choose_nat
  obs3_1_choose_ratio := @obs_3_1_choose_ratio_ge_pow
  thm3_2_eqDist_lb := @thm_3_2_eqDist_lb
  eqDist_discreet_upper := @eqDist_discreet_ub
  eqDist_blackboard_ub := @eqDistBlackboardProto_correct_and_cost
  blackboard_vs_discreet_sep := @blackboard_vs_discreet_O1_vs_Omega_n_separation
  thm3_3_eqSprd_nat := @thm_3_3_eqSprd_nat_lb
  thm3_3_eqSprd_real := @thm_3_3_eqSprd_lb
  lem3_5_packing := @lem_3_5_greedy_packing
  thm3_4_eqSprd_small_t := @thm_3_4_eqSprd_small_t_lb
  thm5_1_eqDR_nat := @thm_5_1_eqDR_nat_lb
  thm5_1_eqDR_real := @thm_5_1_eqDR_lb
  clique_union_k_conn := @clique_union_k_edge_connected
  xconn_plain := @xconn_plain_lb
  gilbert_varshamov := @gilbert_varshamov_code
  thm5_2_xconn_strong := @thm_5_2_xconn_strong_promise_lb
  lem6_2_indicator := @lem_6_2_indicator_chernoff.{0}
  lem6_2_binomial := @lem_6_2_binomial_chernoff
  chernoff_lower := @chernoff_lower_tail
  chernoff_upper := @chernoff_upper_tail
  ck16_e1_witness := @ck16_e1_M_zero_witness
  thm6_1_power_upper_tail := @thm_6_1_power_sum_upper_tail
  lem6_3_power_lower_tail := @lem_6_3_power_sum_lower_tail
  ck16_e3_refutation := @ck16_e3_bug_a_refutation
  ck16_e3_repair := @ck16_e3_bug_a_repair_threshold
  lem6_4_weak := @lem_6_4_weak_repaired
  lem6_4_entropy := @lem_6_4_entropy_tail
  karamata_majorization := @karamata_inequality
  lem4_3_g0_counterexample := @ck16_lem_4_3_g0_guard_counterexample
  lem6_5_convex := @lem_6_5_convex_shift
  bucket_gt1 := @bucket_rpow_gt1_bounds.{0}
  bucket_lt1 := @bucket_rpow_lt1_bounds.{0}
  bucket_f0 := @bucket_f0_bounds.{0}
  separating_matrix := @exists_separating_matrix_of_tails
  empEntropy_bounds := @empEntropy_le_logb
  empEntropy_chain := @empEntropy_chain_rule
  ofFiniteState_correct := @DetMultiPassStreamAlgo.ofFiniteState_eval
  toCCK10_eval := @DetMultiPassStreamAlgo.toCCK10StreamAlg_evalOut
  toCCK10_zero_err := @DetMultiPassStreamAlgo.toCCK10StreamAlg_zero_error
  ofCCK10_eval := @DetMultiPassStreamAlgo.ofCCK10StreamAlg_eval
  stream_to_discreet_eval := @streamToDiscreetProto_eval.{0}
  stream_to_discreet_cost := @streamToDiscreetProto_isBounded.{0}
  stream_to_discreet_noSelf := @streamToDiscreetProto_noSelfMessages.{0}
  alpha_gap_hi := @alphaEstimator_separates_gap_hi.{0}
  alpha_gap_lo := @alphaEstimator_separates_gap_lo.{0}
  thm4_1_fk_warmup := @thm_4_1_fk_warmup_lb
  ck16_e5_t10_refutation := @ck16_e5_thm_4_2_t10_refutation
  ck16_e5_t11_repair := @ck16_e5_thm_4_2_t11_repair
  thm4_2_fk_higher_warmup := @thm_4_2_fk_higher_warmup_lb
  thm4_6_fk_gt1 := @thm_4_6_fk_gt1_lb
  thm4_7_fk_lt1 := @thm_4_7_fk_lt1_lb
  thm4_8_entropy := @thm_4_8_entropy_lb
  thm4_9_fk_ub := @thm_4_9_fk_upper_bounds
  boyer_moore_inv := @bmRun_majority_invariant
  thm4_10_entropy_ub := @thm_4_10_entropy_upper_bound
  thm5_2_mmse := @thm_5_2_mmse_lb
  maximal_matching_two_approx := @maximal_bipMatching_two_approx
  mmse_one_pass_ub := @mmse_one_pass_two_approx_ub

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Witnesses, Live Anchors & Peano-Free Barriers -/

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) via `core_headBit`/`core_tailW`.
private def wordBitWindow :
    Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private theorem core_boolNot {p : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [!p w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp
    (PNP.HeytingFPBinaryBridge.core_const [false])
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun w => by cases p w <;> rfl

private theorem core_boolAnd {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w && q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp hq
    (PNP.HeytingFPBinaryBridge.core_const [false])).of_eq fun w => by cases p w <;> rfl

private theorem core_boolOr {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w || q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp
    (PNP.HeytingFPBinaryBridge.core_const [true]) hq).of_eq fun w => by cases p w <;> rfl

private theorem core_boolBeq {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w == q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp hq (core_boolNot hq)).of_eq fun w => by
    cases p w <;> cases q w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating 3-player 2-bit `EQ-DIST` (`CK16 §3.1`) on
6-bit words `[x 0 0, x 0 1, x 1 0, x 1 1, x 2 0, x 2 1]`. -/
def eqDist32Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  ((wordBitBool 0 w == wordBitBool 2 w) && (wordBitBool 1 w == wordBitBool 3 w)) &&
  ((wordBitBool 2 w == wordBitBool 4 w) && (wordBitBool 3 w == wordBitBool 5 w))

/-- Constructive `Type 0` Boolean decider evaluating the 3-element Boyer–Moore majority candidate
(`CK16 §4.4`) on 3-bit words `[b0, b1, b2]`. -/
def bmMaj3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  ((wordBitBool 0 w && wordBitBool 1 w) || (wordBitBool 0 w && wordBitBool 2 w)) ||
  (wordBitBool 1 w && wordBitBool 2 w)

private theorem eqDist32Word_true_iff (a0 a1 b0 b1 c0 c1 : Bool) :
    eqDist32Word [a0, a1, b0, b1, c0, c1] = true ↔
      (a0 = b0 ∧ a1 = b1 ∧ b0 = c0 ∧ b1 = c1) := by
  revert a0 a1 b0 b1 c0 c1
  decide

/-- Exact partial-function correctness of `eqDist32Word` against `eqDistFn 2 3` across all promise
inputs (all-equal vs. pairwise-distinct 2-bit vectors). -/
theorem eqDist32Word_computes_eqDistFn :
    ComputesPartial
      (fun x : Fin 3 → (Fin 2 → Bool) =>
        eqDist32Word [x 0 0, x 0 1, x 1 0, x 1 1, x 2 0, x 2 1])
      (eqDistFn 2 3) := by
  classical
  intro x z hx
  unfold eqDistFn at hx
  split_ifs at hx with hall hdist
  · cases hx
    have h01 := hall 0 1
    have h12 := hall 1 2
    exact (eqDist32Word_true_iff _ _ _ _ _ _).mpr
      ⟨congrFun h01 0, congrFun h01 1, congrFun h12 0, congrFun h12 1⟩
  · cases hx
    dsimp only
    cases heq : eqDist32Word [x 0 0, x 0 1, x 1 0, x 1 1, x 2 0, x 2 1]
    · rfl
    · obtain ⟨hc0, hc1, _, _⟩ := (eqDist32Word_true_iff _ _ _ _ _ _).mp heq
      have h01 : x 0 = x 1 := by
        funext ⟨k, _hk⟩
        match k with
        | 0 => exact hc0
        | 1 => exact hc1
      exact False.elim (hdist 0 1 (by decide) h01)

/-- Exact agreement between `bmMaj3Word` and Boyer–Moore `bmRun` across all `8` length-3 binary
streams `[a0, a1, a2]`. -/
theorem bmMaj3Word_eq_bmRun (a0 a1 a2 : Fin 2) :
    (bmRun [a0, a1, a2]).1 =
      some (if bmMaj3Word [a0.1 == 1, a1.1 == 1, a2.1 == 1] then 1 else 0) := by
  revert a0 a1 a2
  decide

/-- Both `eqDist32Word` and `bmMaj3Word` are clocked `Type 0` polynomial-time computable in
`CorePolyTimeFn`, `BMPolyTimeFn` (via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`),
and `PolyTimeFn`. -/
theorem ck16_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eqDist32Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [eqDist32Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [eqDist32Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bmMaj3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bmMaj3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bmMaj3Word w])) := by
  have hcore_eq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eqDist32Word w]) :=
    core_boolAnd
      (core_boolAnd
        (core_boolBeq (core_wordBitBool 0) (core_wordBitBool 2))
        (core_boolBeq (core_wordBitBool 1) (core_wordBitBool 3)))
      (core_boolAnd
        (core_boolBeq (core_wordBitBool 2) (core_wordBitBool 4))
        (core_boolBeq (core_wordBitBool 3) (core_wordBitBool 5)))
  have hcore_maj : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bmMaj3Word w]) :=
    core_boolOr
      (core_boolOr
        (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 1))
        (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 2)))
      (core_boolAnd (core_wordBitBool 1) (core_wordBitBool 2))
  exact ⟨⟨hcore_eq,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_eq,
      hcore_eq.toPolyTimeFn⟩,
    ⟨hcore_maj,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_maj,
      hcore_maj.toPolyTimeFn⟩⟩

/-- **Unconditional `CK16` + `Type 0` Clocked `BMPolyTimeFn` + Live Streaming/Lifting Anchors +
Peano-Free Four-Barrier Synthesis:**
Unites `CK16StrongFoolingStreamingAtlasPackage`, concrete `decide` witnesses, clocked `Type 0`
evaluators for `EQ-DIST_{2,3}` and Boyer–Moore majority, live streaming/lifting anchors
(`CCK10` Dyck/PQ/Stack multi-pass bounds, `GraphStreamingSpaceBarriersAtlas`, `LNW14`
insertion-only vs. turnstile gap, `DeterministicQueryLiftingCore` monochromatic rectangle
partitions), all four Peano-free complexity barriers (Natural Proofs, Algebrization,
Indirect-Diagonalization Time-Space Ceiling, Williams/Pich Bounded Arithmetic), and choice-free
constructive separations, with zero Peano-consistency assumption. -/
theorem ck16_type0_and_peano_free_barriers_bridge :
    CK16StrongFoolingStreamingAtlasPackage ∧
    type_of% @concrete_ck16_witnesses ∧
    ((PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [eqDist32Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [eqDist32Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [eqDist32Word w]) ∧
        type_of% @eqDist32Word_computes_eqDistFn) ∧
      (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bmMaj3Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bmMaj3Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bmMaj3Word w]) ∧
        type_of% @bmMaj3Word_eq_bmRun)) ∧
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_4_dyck2_lb ∧
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_4_pq_lb ∧
    type_of% @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_11_stack_lb ∧
    type_of% @PNP.GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas ∧
    type_of% @PNP.LNW14LinearSketchCollapseCore.insertionOnly_vs_turnstile_gap ∧
    type_of% @PNP.LNW14LinearSketchCollapseCore.lnw14_excludes_non_turnstile_edge_arrival ∧
    type_of% @PNP.DeterministicQueryLiftingCore.rectPartition_le_two_pow_ccCost ∧
    type_of% @PNP.DeterministicQueryLiftingCore.hasCCCost_implies_hasRectPartition ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨ck16_strong_fooling_streaming_grand_atlas,
   @concrete_ck16_witnesses,
   ⟨⟨ck16_words_clocked_polytime.1.1, ck16_words_clocked_polytime.1.2.1,
     ck16_words_clocked_polytime.1.2.2, @eqDist32Word_computes_eqDistFn⟩,
    ⟨ck16_words_clocked_polytime.2.1, ck16_words_clocked_polytime.2.2.1,
     ck16_words_clocked_polytime.2.2.2, @bmMaj3Word_eq_bmRun⟩⟩,
   @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_4_dyck2_lb,
   @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_4_pq_lb,
   @PNP.CCK10DyckAndPriorityQueueStreamingTheorem.thm_4_11_stack_lb,
   @PNP.GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas,
   @PNP.LNW14LinearSketchCollapseCore.insertionOnly_vs_turnstile_gap,
   @PNP.LNW14LinearSketchCollapseCore.lnw14_excludes_non_turnstile_edge_arrival,
   @PNP.DeterministicQueryLiftingCore.rectPartition_le_two_pow_ccCost,
   @PNP.DeterministicQueryLiftingCore.hasCCCost_implies_hasRectPartition,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`ck16_grand_barrier_and_escape_capstone`):**
The sole declaration across the `CK16` four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`CK16StrongFoolingStreamingAtlasPackage`, the Peano-free four-barrier and streaming/lifting
bridge, `GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone`,
and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem ck16_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    CK16StrongFoolingStreamingAtlasPackage ∧
    type_of% @ck16_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨ck16_strong_fooling_streaming_grand_atlas,
   @ck16_type0_and_peano_free_barriers_bridge,
   @PNP.GraphStreamingSpaceBarriersAtlas.grand_streaming_and_complexity_barriers_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.CK16StrongFoolingStreamingAtlas
