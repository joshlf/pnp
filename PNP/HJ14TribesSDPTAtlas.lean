/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.JY12SmoothRectRejectionCore
import PNP.JY12SmoothRectSDPTTheorem
import PNP.HJ14TribesSmoothRectDualCore
import PNP.Klauck10SmoothRectDualSDPTCore
import PNP.KLLRX12ZeroCommRelaxedPartCore
import PNP.RandomizedQueryAndCommCore
import PNP.FractionalRectangleCoverCore
import PNP.CommunicationComplexityClassesCore
import PNP.BFS86CommClassSeparationsTheorem
import PNP.LogRankSignRankAndPartitionBarriersAtlas
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Smooth-Rectangle Strong Direct Product Theorem & `Tribes` Separation (`HJ14 + JY12`)

This synthesis atlas unifies the four-module zero-black-box formalization of:
- Prahladh Harsha and Rahul Jain, *"A Strong Direct Product Theorem for the Tribes Function via the
  Smooth-Rectangle Bound"*, *FSTTCS 2013*, LIPIcs vol. 24, pp. 141–152, 2013
  (`https://doi.org/10.4230/LIPIcs.FSTTCS.2013.141`, full version
  `https://doi.org/10.48550/arXiv.1302.0275`), and
- Rahul Jain and Penghui Yao, *"A strong direct product theorem in terms of the smooth rectangle
  bound"* (`https://doi.org/10.48550/arXiv.1209.0263`),

using zero direct `Mathlib` imports (`PNP.*` only) and standard Lean 4 axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.JY12SmoothRectRejectionCore`: proves finite-distribution information & Pinsker bounds,
   `Lemma 1` ratio tail, zero-communication protocol conditioning (`ZeroCommProto`), exact
   zero-`MeasureTheory` finite sorted-threshold sampling (`SortedThresholds`) and pairwise-independent
   `ZMod (2 ^ k)` hashing (`[JY12-E2]`), the `[JY12-E4]` `j < i` conditioning-tilt repair with its
   explicit `11 / 84 > 1 / 8` counterexample witness, the `[JY12-E1]` Bob marginal fix in `G₁`,
   dominated sub-distribution `ℓ₁`-coupling (`Claim 4`), and the sub-normalized rejection-sampling
   protocol `Π'` (`Main Lemma 5`).
2. `PNP.JY12SmoothRectSDPTTheorem`: proves private-coin rectangle factorization (`Lemma 2` via
   `Dinur23`), distributional communication vs. smooth-rectangle bounds (`Lemmas 3–4`, sharp
   `Main Lemma 5`), relative-entropy chain rules and i.i.d. superadditivity, `Claims 6–8` via
   `ω`-pointwise cancellation, the general relational and functional two-way public-coin
   Smooth-Rectangle Strong Direct Product Theorems (`JY12` Theorems 1–2), zero-Farkas general LP
   weak duality defining `srecDualOpt`, the `[JY12-E5]` `Lemma 6` refutation (`7 / 6 < 5 / 4`) and
   `δ = 0`-safe repair (`[JY12-E3]`, `jy12Eta`), and `HJ14` Theorems 2.3–2.4.
3. `PNP.HJ14TribesSmoothRectDualCore`: formalizes `Tribes_n` on `n = (2 r + 1)²` bits, explicit
   `MonoRectCover` upper bounds (`N⁰ ≤ 4 r + 2`, `N¹ ≤ (2 r + 1)(⌊log₂(2 r + 1)⌋ + 1)`), the
   Harsha–Jain mixture distribution `μ` with Alice-Bob (`swapAB`) and `l_j ↔ k_j` (`swapLK`)
   involutions, exact `(U₀, U₁, U₂)` weights, Stirling-free `Claim 3.3` (`[HJ14-E1]`), cut-and-paste
   `Claim 3.4` (`[HJ14-E2]`), `d_j`-averaged `Claim 3.5`, `Lemma 3.1` (`D = 16000000 / 2910897 < 6`),
   exponential `srec^1_ε(Tribes_n) ≥ 2^{γ n}` (`Theorem 3.2`), exponential `srec` vs. `rec`
   separation, `Theorem 1.1` (`HasRandCCCost` and `HasBPPCost` via `majority_amp_two_pow`), and
   `Corollary 1.2` (`R^{pub}_{1 - 2^{-Ω(t)}}(Tribes_n^{(t)}) = Ω(t · n)`).
4. `PNP.HJ14TribesSDPTAtlas` (this module): verifies concrete kernel `decide` witnesses including
   the `[JY12-E4, E5]` and `D < 6` numerical witnesses, bundles all core results in
   `HJ14TribesSDPTAtlasPackage`, builds clocked `Type 0` `CorePolyTimeFn` / `BMPolyTimeFn` /
   `PolyTimeFn` evaluators for `Tribes` direct products, anchors `Klauck10` / `KLLRX12` /
   communication-class modules, connects Peano-freely to all four complexity barriers, and isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone.
-/

set_option autoImplicit false

namespace PNP.HJ14TribesSDPTAtlas

open PNP.JY12SmoothRectRejectionCore
open PNP.JY12SmoothRectSDPTTheorem
open PNP.HJ14TribesSmoothRectDualCore

/-! ## Section 1: Concrete Kernel Witnesses & Master `HJ14 + JY12` Theorem Package -/

private def mkTribes1 (b0 b1 b2 : Bool) : TribesInput 1 :=
  fun j i =>
    match j.1, i.1 with
    | 0, 0 => b0
    | 1, 1 => b1
    | 2, 2 => b2
    | _, _ => false

private def mkTribes2 (hit : Bool) : TribesInput 2 :=
  fun j i => if j.1 = 0 then (if i.1 = 0 then hit else false) else (i.1 == j.1)

/-- **Concrete Kernel-Checked `HJ14 + JY12` Witnesses (`concrete_hj14_jy12_witnesses`):**
Verifies concrete `tribesFn` and `tribesDirectProd` evaluations on `r ∈ {0, 1, 2}`, the exact
`[JY12-E4]` conditioning-tilt counterexample (`11 / 84 > 1 / 8` as `11 * 8 > 84`), the exact
`[JY12-E5]` `Lemma 6` refutation (`7 / 6 < 5 / 4` as `7 * 4 < 5 * 6`), the `[HJ14-E2]` cross-term
witness (`1196 > 891` and `1196 < 2 * 891`), and the dual dominance ratio `D < 6`
(`16000000 < 6 * 2910897`). -/
theorem concrete_hj14_jy12_witnesses :
    tribesFn 0 (fun _ _ => true) (fun _ _ => true) = true ∧
    tribesFn 0 (fun _ _ => true) (fun _ _ => false) = false ∧
    tribesFn 1 (mkTribes1 true true true) (mkTribes1 true true true) = true ∧
    tribesFn 1 (mkTribes1 true false true) (mkTribes1 true true true) = false ∧
    tribesFn 2 (mkTribes2 true) (mkTribes2 true) = true ∧
    tribesFn 2 (mkTribes2 false) (mkTribes2 true) = false ∧
    tribesDirectProd 1 2 (fun k => if k.1 == 0 then mkTribes1 true true true else mkTribes1 true false true)
      (fun _ => mkTribes1 true true true) 0 = true ∧
    tribesDirectProd 1 2 (fun k => if k.1 == 0 then mkTribes1 true true true else mkTribes1 true false true)
      (fun _ => mkTribes1 true true true) 1 = false ∧
    84 < 11 * 8 ∧
    7 * 4 < 5 * 6 ∧
    891 < 1196 ∧
    1196 < 2 * 891 ∧
    16000000 < 6 * 2910897 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Master theorem bundle covering every core lemma and theorem across `JY12`
(`https://doi.org/10.48550/arXiv.1209.0263`) and `HJ14`
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2013.141`, `https://doi.org/10.48550/arXiv.1302.0275`). -/
structure HJ14TribesSDPTAtlasPackage : Prop where
  -- Pinsker total-variation bound (`2 · TV² ≤ KL`).
  pinsker_tv : type_of% @pinsker_tvDist_sq_le.{0}
  -- `JY12` Fact 6 sub-state relative-entropy bound.
  jy12_fact6 : type_of% @jy12_fact6_substate.{0}
  -- `JY12` Lemma 1 `ℓ₁` ratio tail bound.
  jy12_lem1_tail : type_of% @jy12_lemma1_ratio_tail.{0}
  -- Zero-`MeasureTheory` finite sorted-threshold minimum-probability identity (`[JY12-E2]`).
  sorted_thresh_min : type_of% @SortedThresholds.prob_le_min
  -- Pairwise-independent `ZMod (2 ^ k)` hash uniformity & collision identities (`[JY12-E2]`).
  zmod_hash_pair : type_of% @zmodHashDist_prob_pair
  -- Explicit `[JY12-E4]` `11 / 84 > 1 / 8` conditioning-tilt counterexample witness.
  jy12_e4_counterexample : type_of% @jy12_e4_conditioning_tilt_counterexample
  -- `JY12` Claim 4 dominated sub-distribution `ℓ₁`-coupling lemma.
  jy12_claim4_coupling : type_of% @jy12_claim4_dominated_l1_coupling.{0, 0}
  -- `JY12` Claim 1 (`G₁ ∩ G₂ ⊆ G`, with `[JY12-E1]` Bob marginal fix).
  jy12_claim1_good : type_of% @SubnormData.claim1_G1_inter_G2_sub_G
  -- `JY12` Claims 2–3 agreement sandwich for protocol `Π'`.
  jy12_piPrime_sandwich : type_of% @SubnormData.piPrime_agree_sandwich
  -- `JY12` Main Lemma 5 zero-communication sub-normalized rejection-sampling protocol.
  jy12_main_lem5_zc : type_of% @SubnormData.jy12_main_lemma5_zeroComm
  -- `JY12` Lemma 2 private-coin transcript rectangle factorization (via `Dinur23`).
  jy12_lem2_privCoin : type_of% @jy12_lemma2_privCoin_factorization.{0}
  -- `JY12` Lemma 3 distributional communication lower bound from smooth-rectangle bound.
  jy12_lem3_distCC : type_of% @jy12_lemma3_distCC_ge_srec
  -- `JY12` Lemma 4 sharp zero-communication protocol to distributional `srec`.
  jy12_lem4_zeroComm : type_of% @jy12_lemma4_zeroComm_to_srec
  -- `JY12` Main Lemma 5 sharp and paper forms.
  jy12_main_lem5 : type_of% @jy12_main_lemma5
  -- `JY12` Fact 2 relative-entropy chain rule.
  kl2_chain : type_of% @kl2_cond_chain.{0, 0}
  -- `JY12` Fact 4 expected conditional KL dominates mutual information.
  kl2_expect_mi : type_of% @kl2_cond_expect_ge_mutualInfo2.{0, 0}
  -- Relative entropy superadditivity to i.i.d. product distributions.
  kl2_superadd : type_of% @kl2_iid_superadd.{0}
  -- `JY12` Claim 7 sub-normalized embedding on deterministic protocol leaves.
  jy12_claim7_embed : type_of% @jy12_claim7_subnorm_embed
  -- `JY12` Claim 8 good unconditioned coordinate extraction.
  jy12_claim8_coord : type_of% @jy12_claim8_good_coord
  -- `JY12` Claim 6 inductive `r`-coordinate direct-product success decay.
  jy12_claim6_induct : type_of% @jy12_claim6_inductive_coords
  -- `JY12` Theorem 2 distributional smooth-rectangle SDPT.
  jy12_thm2_dist_sdpt : type_of% @jy12_thm2_dist_rel_sdpt
  -- `JY12` Theorem 1 public-coin randomized smooth-rectangle SDPT for arbitrary relations.
  jy12_thm1_rel_sdpt : type_of% @jy12_thm1_rand_rel_sdpt
  -- `JY12` Theorem 1 public-coin randomized smooth-rectangle SDPT for arbitrary total functions.
  jy12_thm1_fn_sdpt : type_of% @jy12_thm1_rand_fn_sdpt
  -- General zero-Farkas smooth-rectangle LP weak duality.
  srec_weak_duality : type_of% @srec_lp_weak_duality_general
  -- Dual supremum `srecDualOpt` weak duality against `KLLRX12.smoothRectBound`.
  srecDualOpt_le_primal : type_of% @srecDualOpt_le_smoothRectBound
  -- `HJ14` Theorem 2.3 (`srecDualOpt f ε z₀ ≤ 2 ^ B` for `HasRandCCCost f ε B`).
  hj14_thm2_3_opt : type_of% @hj14_thm2_3_srecDualOpt_le_two_pow_randCC
  -- Explicit `[JY12-E5]` refutation of `(1 - ε³)/(1 - ε²) ≥ 1 + ε²` (`7/6 < 5/4` at `1/2`).
  jy12_e5_refutation : type_of% @jy12_e5_lemma6_ineq_refutation
  -- Explicit `[JY12-E5]` repair `1 + ε² / 2 < (1 - ε³) / (1 - ε²)`.
  jy12_e5_repair : type_of% @jy12_e5_repaired_ratio_bound
  -- Repaired `[JY12-E3, E5]` `Lemma 6` zero-Farkas dual-to-distributional bridge (valid at `δ = 0`).
  jy12_lem6_repaired : type_of% @jy12_lemma6_dual_to_dist
  -- `HJ14` Theorem 2.4 general smooth-rectangle dual SDPT with explicit `jy12Eta`.
  hj14_thm2_4_sdpt : type_of% @hj14_thm2_4_srecDual_sdpt
  -- Explicit `N⁰(Tribes_n) ≤ 4 r + 2` co-nondeterministic rectangle cover upper bound.
  tribes_n0_ub : type_of% @tribes_hasN0Cost
  -- Explicit `N¹(Tribes_n) ≤ (2 r + 1)(⌊log₂(2 r + 1)⌋ + 1)` nondeterministic cover upper bound.
  tribes_n1_ub : type_of% @tribes_hasN1Cost
  -- Monochromatic cover to heavy monochromatic rectangle (`rec^b_0 ≤ C.size`).
  cover_heavy_rect : type_of% @monoRectCover_heavy_rect
  -- `HasBPPCost` (`ε = 1 / 3`) to `HasRandCCCost` (`ε = 1 / 1024`) `120`-fold amplification.
  bpp_to_randCC : type_of% @hasBPPCost_to_hasRandCCCost_1024
  -- Exact `(U₀, U₁, U₂)` layer weights under Harsha–Jain distribution `μ`.
  tribes_layer_weights : type_of% @tribesDist_layer_weights
  -- `[HJ14-E1]` Stirling-free central binomial lower bound `2 ^ r ≤ (r + 1) * C(r, r / 2)`.
  stirling_free_binom : type_of% @central_choose_mul_succ_ge_two_pow
  -- `HJ14` Claim 3.3 Stirling-free entropy concentration (`< 1 / 6400` bad fiber fraction).
  hj14_claim3_3 : type_of% @hj14_claim3_3_badA_fiber
  -- `HJ14` Claim 3.4 three-case cut-and-paste dominance (`[HJ14-E2]`).
  hj14_claim3_4 : type_of% @hj14_claim3_4_good_t
  -- `HJ14` Claim 3.5 `d_j`-averaged bad-partition expectation bound.
  hj14_claim3_5 : type_of% @hj14_claim3_5_bad_expect
  -- `HJ14` Lemma 3.1 three-way rectangle dominance (`0.99 μ(U₁ ∩ W) ≤ ... + 2^{-δ n / 2 + 4}`).
  hj14_lem3_1 : type_of% @hj14_lemma3_1_tribes_rect_dominance
  -- Dual dominance ratio `D = 16 / (3 · 0.99³) = 16000000 / 2910897 < 6`.
  hj14_ratio_lt_6 : type_of% @hj14_dual_ratio_lt_six
  -- `HJ14` Theorem 3.2 exponential smooth-rectangle bound `srec^1_ε(Tribes_n) ≥ 2^{γ n}`.
  hj14_thm3_2_srec : type_of% @hj14_thm3_2_tribes_srec_exp
  -- Exponential `srec` vs. two-sided `rec` separation on `Tribes_n`.
  hj14_srec_vs_rec_sep : type_of% @hj14_srec_vs_rec_exponential_separation
  -- `HJ14` Theorem 1.1 linear `Ω(n)` randomized & `BPP` communication lower bound for `Tribes_n`.
  hj14_thm1_1_lb : type_of% @hj14_thm1_1_tribes_randCC_and_bpp_lb
  -- `HJ14` Corollary 1.2 unconditional Strong Direct Product Theorem for `Tribes_n^{(t)}`.
  hj14_cor1_2_sdpt : type_of% @hj14_cor1_2_tribes_sdpt

/-- Canonical inhabited witness of `HJ14TribesSDPTAtlasPackage` verified using only standard Lean 4
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem hj14_tribes_sdpt_grand_atlas : HJ14TribesSDPTAtlasPackage where
  pinsker_tv := @pinsker_tvDist_sq_le.{0}
  jy12_fact6 := @jy12_fact6_substate.{0}
  jy12_lem1_tail := @jy12_lemma1_ratio_tail.{0}
  sorted_thresh_min := @SortedThresholds.prob_le_min
  zmod_hash_pair := @zmodHashDist_prob_pair
  jy12_e4_counterexample := @jy12_e4_conditioning_tilt_counterexample
  jy12_claim4_coupling := @jy12_claim4_dominated_l1_coupling.{0, 0}
  jy12_claim1_good := @SubnormData.claim1_G1_inter_G2_sub_G
  jy12_piPrime_sandwich := @SubnormData.piPrime_agree_sandwich
  jy12_main_lem5_zc := @SubnormData.jy12_main_lemma5_zeroComm
  jy12_lem2_privCoin := @jy12_lemma2_privCoin_factorization.{0}
  jy12_lem3_distCC := @jy12_lemma3_distCC_ge_srec
  jy12_lem4_zeroComm := @jy12_lemma4_zeroComm_to_srec
  jy12_main_lem5 := @jy12_main_lemma5
  kl2_chain := @kl2_cond_chain.{0, 0}
  kl2_expect_mi := @kl2_cond_expect_ge_mutualInfo2.{0, 0}
  kl2_superadd := @kl2_iid_superadd.{0}
  jy12_claim7_embed := @jy12_claim7_subnorm_embed
  jy12_claim8_coord := @jy12_claim8_good_coord
  jy12_claim6_induct := @jy12_claim6_inductive_coords
  jy12_thm2_dist_sdpt := @jy12_thm2_dist_rel_sdpt
  jy12_thm1_rel_sdpt := @jy12_thm1_rand_rel_sdpt
  jy12_thm1_fn_sdpt := @jy12_thm1_rand_fn_sdpt
  srec_weak_duality := @srec_lp_weak_duality_general
  srecDualOpt_le_primal := @srecDualOpt_le_smoothRectBound
  hj14_thm2_3_opt := @hj14_thm2_3_srecDualOpt_le_two_pow_randCC
  jy12_e5_refutation := @jy12_e5_lemma6_ineq_refutation
  jy12_e5_repair := @jy12_e5_repaired_ratio_bound
  jy12_lem6_repaired := @jy12_lemma6_dual_to_dist
  hj14_thm2_4_sdpt := @hj14_thm2_4_srecDual_sdpt
  tribes_n0_ub := @tribes_hasN0Cost
  tribes_n1_ub := @tribes_hasN1Cost
  cover_heavy_rect := @monoRectCover_heavy_rect
  bpp_to_randCC := @hasBPPCost_to_hasRandCCCost_1024
  tribes_layer_weights := @tribesDist_layer_weights
  stirling_free_binom := @central_choose_mul_succ_ge_two_pow
  hj14_claim3_3 := @hj14_claim3_3_badA_fiber
  hj14_claim3_4 := @hj14_claim3_4_good_t
  hj14_claim3_5 := @hj14_claim3_5_bad_expect
  hj14_lem3_1 := @hj14_lemma3_1_tribes_rect_dominance
  hj14_ratio_lt_6 := @hj14_dual_ratio_lt_six
  hj14_thm3_2_srec := @hj14_thm3_2_tribes_srec_exp
  hj14_srec_vs_rec_sep := @hj14_srec_vs_rec_exponential_separation
  hj14_thm1_1_lb := @hj14_thm1_1_tribes_randCC_and_bpp_lb
  hj14_cor1_2_sdpt := @hj14_cor1_2_tribes_sdpt

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Evaluators, Live Anchors & Peano-Free Barriers -/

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

private theorem core_boolAnd {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w && q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp hq
    (PNP.HeytingFPBinaryBridge.core_const [false])).of_eq fun w => by cases p w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating simultaneous `2`-fold `Tribes_1^{(2)}`
(`tribesDirectProd 0 2`) on `4`-bit words `[x 0 0 0, x 1 0 0, y 0 0 0, y 1 0 0]`. -/
def tribes0DirectProd2Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  (wordBitBool 0 w && wordBitBool 2 w) && (wordBitBool 1 w && wordBitBool 3 w)

/-- Constructive `Type 0` Boolean decider evaluating simultaneous `3`-fold `Tribes_1^{(3)}`
(`tribesDirectProd 0 3`) on `6`-bit words `[x 0 0 0, x 1 0 0, x 2 0 0, y 0 0 0, y 1 0 0, y 2 0 0]`. -/
def tribes0DirectProd3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  (wordBitBool 0 w && wordBitBool 3 w) &&
  (wordBitBool 1 w && wordBitBool 4 w) &&
  (wordBitBool 2 w && wordBitBool 5 w)

/-- Exact semantic agreement between `tribes0DirectProd2Word` and `tribesDirectProd 0 2` across all
`16` input pairs. -/
theorem tribes0DirectProd2Word_eq_tribesDirectProd (x y : Fin 2 → TribesInput 0) :
    tribes0DirectProd2Word [x 0 0 0, x 1 0 0, y 0 0 0, y 1 0 0] =
      (tribesDirectProd 0 2 x y 0 && tribesDirectProd 0 2 x y 1) := by
  revert x y
  decide

/-- Exact semantic agreement between `tribes0DirectProd3Word` and `tribesDirectProd 0 3` across all
`64` input pairs. -/
theorem tribes0DirectProd3Word_eq_tribesDirectProd (x y : Fin 3 → TribesInput 0) :
    tribes0DirectProd3Word [x 0 0 0, x 1 0 0, x 2 0 0, y 0 0 0, y 1 0 0, y 2 0 0] =
      (tribesDirectProd 0 3 x y 0 && tribesDirectProd 0 3 x y 1 && tribesDirectProd 0 3 x y 2) := by
  revert x y
  decide

/-- Both `tribes0DirectProd2Word` and `tribes0DirectProd3Word` are clocked `Type 0` polynomial-time
computable in `CorePolyTimeFn`, `BMPolyTimeFn` (via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`),
and `PolyTimeFn`. -/
theorem hj14_tribes_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [tribes0DirectProd2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [tribes0DirectProd2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [tribes0DirectProd2Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [tribes0DirectProd3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [tribes0DirectProd3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [tribes0DirectProd3Word w])) := by
  have hcore2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [tribes0DirectProd2Word w]) :=
    core_boolAnd
      (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 2))
      (core_boolAnd (core_wordBitBool 1) (core_wordBitBool 3))
  have hcore3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [tribes0DirectProd3Word w]) :=
    core_boolAnd
      (core_boolAnd
        (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 3))
        (core_boolAnd (core_wordBitBool 1) (core_wordBitBool 4)))
      (core_boolAnd (core_wordBitBool 2) (core_wordBitBool 5))
  exact ⟨⟨hcore2,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore2,
      hcore2.toPolyTimeFn⟩,
    ⟨hcore3,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore3,
      hcore3.toPolyTimeFn⟩⟩

/-- **Unconditional `HJ14 + JY12` + `Type 0` Clocked `BMPolyTimeFn` + Live Communication Anchors +
Peano-Free Four-Barrier Synthesis:**
Unites `HJ14TribesSDPTAtlasPackage`, concrete `decide` witnesses, clocked `Type 0` evaluators for
`Tribes_1^{(2)}` and `Tribes_1^{(3)}`, live cross-paper smooth-rectangle and communication anchors
(`Klauck10SmoothRectDualSDPTCore`, `KLLRX12ZeroCommRelaxedPartCore`, `RandomizedQueryAndCommCore`,
`FractionalRectangleCoverCore`, `CommunicationComplexityClassesCore`, `BFS86CommClassSeparationsTheorem`,
`LogRankSignRankAndPartitionBarriersAtlas`), all four Peano-free complexity barriers (Natural Proofs,
Algebrization, Indirect-Diagonalization Time-Space Ceiling, Williams/Pich Bounded Arithmetic), and
choice-free constructive separations, with zero Peano-consistency assumption. -/
theorem hj14_type0_and_peano_free_barriers_bridge :
    HJ14TribesSDPTAtlasPackage ∧
    type_of% @concrete_hj14_jy12_witnesses ∧
    ((PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [tribes0DirectProd2Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [tribes0DirectProd2Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [tribes0DirectProd2Word w]) ∧
        type_of% @tribes0DirectProd2Word_eq_tribesDirectProd) ∧
      (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [tribes0DirectProd3Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [tribes0DirectProd3Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [tribes0DirectProd3Word w]) ∧
        type_of% @tribes0DirectProd3Word_eq_tribesDirectProd)) ∧
    type_of% @PNP.Klauck10SmoothRectDualSDPTCore.smooth_rect_lp_weak_duality ∧
    type_of% @PNP.Klauck10SmoothRectDualSDPTCore.lovasz_cover_lp_special_case ∧
    type_of% @PNP.Klauck10SmoothRectDualSDPTCore.thm_3_ndisj_rand_sdpt ∧
    type_of% @PNP.RandomizedQueryAndCommCore.minimax_randCC_iff_distCC ∧
    type_of% @PNP.RandomizedQueryAndCommCore.minimax_randRelCC_iff_distRelCC ∧
    type_of% @PNP.FractionalRectangleCoverCore.fracCover_le_coverNum_le_leafSize ∧
    type_of% @PNP.CommunicationComplexityClassesCore.bfs_inclusion_chain ∧
    type_of% @PNP.CommunicationComplexityClassesCore.pcc_eq_upcc_inter_coupcc ∧
    type_of% @PNP.BFS86CommClassSeparationsTheorem.stdIntersectFamily_not_in_bppcc ∧
    type_of% @PNP.BFS86CommClassSeparationsTheorem.bfs86_complete_separation_landscape ∧
    PNP.LogRankSignRankAndPartitionBarriersAtlas.LogRankSignRankAndPartitionAtlas ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨hj14_tribes_sdpt_grand_atlas,
   @concrete_hj14_jy12_witnesses,
   ⟨⟨hj14_tribes_words_clocked_polytime.1.1, hj14_tribes_words_clocked_polytime.1.2.1,
     hj14_tribes_words_clocked_polytime.1.2.2, @tribes0DirectProd2Word_eq_tribesDirectProd⟩,
    ⟨hj14_tribes_words_clocked_polytime.2.1, hj14_tribes_words_clocked_polytime.2.2.1,
     hj14_tribes_words_clocked_polytime.2.2.2, @tribes0DirectProd3Word_eq_tribesDirectProd⟩⟩,
   @PNP.Klauck10SmoothRectDualSDPTCore.smooth_rect_lp_weak_duality,
   @PNP.Klauck10SmoothRectDualSDPTCore.lovasz_cover_lp_special_case,
   @PNP.Klauck10SmoothRectDualSDPTCore.thm_3_ndisj_rand_sdpt,
   @PNP.RandomizedQueryAndCommCore.minimax_randCC_iff_distCC,
   @PNP.RandomizedQueryAndCommCore.minimax_randRelCC_iff_distRelCC,
   @PNP.FractionalRectangleCoverCore.fracCover_le_coverNum_le_leafSize,
   @PNP.CommunicationComplexityClassesCore.bfs_inclusion_chain,
   @PNP.CommunicationComplexityClassesCore.pcc_eq_upcc_inter_coupcc,
   @PNP.BFS86CommClassSeparationsTheorem.stdIntersectFamily_not_in_bppcc,
   @PNP.BFS86CommClassSeparationsTheorem.bfs86_complete_separation_landscape,
   PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_and_partition_barriers_atlas,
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

/-- **Isolated Peano-Consistent Capstone (`hj14_jy12_grand_barrier_and_escape_capstone`):**
The sole declaration across the `HJ14 + JY12` four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`HJ14TribesSDPTAtlasPackage`, the Peano-free four-barrier and communication/duality bridge,
`LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_partition_and_barriers_grand_capstone`,
and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem hj14_jy12_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    HJ14TribesSDPTAtlasPackage ∧
    type_of% @hj14_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_partition_and_barriers_grand_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨hj14_tribes_sdpt_grand_atlas,
   @hj14_type0_and_peano_free_barriers_bridge,
   @PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_partition_and_barriers_grand_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.HJ14TribesSDPTAtlas
