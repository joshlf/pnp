/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLSW14AMGMKLDivergenceCore
import PNP.LLSW14HellingerVolumeCore
import PNP.LLSW14NOFAndInfoBoundTheorem
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HHL20SignRankVsDiscrepancyAtlas

/-!
# Atlas: Hellinger Volume and Multiparty NOF Information Complexity (`LLSW14`)

This synthesis atlas unifies the zero-black-box four-module formalization of Troy Lee, Nikos
Leonardos, Michael Saks, and Fengming Wang, *"Hellinger volume and number-on-the-forehead
communication complexity"* (*Journal of Computer and System Sciences* 82(6):1064–1074, 2016,
`https://doi.org/10.1016/j.jcss.2016.03.005`; `arXiv:1407.5425`), using zero direct `Mathlib`
imports (`PNP.*` only) and standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.LLSW14AMGMKLDivergenceCore`: proves `Theorem 1` (`A(p) - G(p) ≤ ln 2 · D(p ‖ u)`) and
   `Corollary 2` (`A(α) - G(α) ≤ ∑ α_j ln(α_j / A(α))`, plus its normalized relative-entropy
   remark) inline over the compact simplex `Δ^{m-1}` via `m ln(m / (m - 1)) > 1` and 1D pairwise
   `HasDerivAt` stationarity, anchored to `IK10MomentMethodChernoffCore.ProbDist` and
   `DruckerStatisticalConcealingCore.kl`.
2. `PNP.LLSW14HellingerVolumeCore`: defines `m`-dimensional Hellinger volume `hellingerVol` and
   subset Hellinger volume `hellingerVolSet`, proves `Fact 1` (`0 ≤ ψ ≤ 1`), bridges `m = 2`
   identically to `Dinur23HellingerAndMissingElementCore.hellingerSq` and
   `DruckerStatisticalConcealingCore.{hellinger_le_kl, tv_sq_le_hellinger, tv_sq_le_kl}`, and
   establishes `Lemma 3` (mutual-information lower bound), `Lemma 4` (symmetric-difference lemma),
   `Lemmas 5–6` (odd-zero parity induction), and `Lemma 9` (distinguishing-event lower bound with
   explicit necessity witnesses for both `|A| ≥ 2` and `δ ≤ 1 / 2`).
3. `PNP.LLSW14NOFAndInfoBoundTheorem`: defines `PrivCoinNOFProtocol` over
   `MultipartyNOFAndLSProtocolCore.{NOFDomain, NOFView, nofViewOf}`, proves `Proposition 3`
   (`IC ≤ C`), embeds deterministic `DegreeKThresholdAndCCProofCore.NOFProtocol` trees with `0`
   error, proves `Lemma 7` (product factorization with `IsCylinder`/`IsCylinderIntersection`
   anchors), `Lemma 8` (`ψ(I_OZ) = ψ(I_EZ)` cut-and-paste), **`Theorem 10`** with repaired
   `[LLSW14-E1]` (`2 ≤ k`) and `[LLSW14-E2]` (`2 / 2^{⌈log_2 k⌉} > 1 / k`), the `k = 1` failure
   counterexample, Section 5's matching `2`-bit `0`-error upper bound `H_2(1 / 2^{k-1}) / k`
   anchored to `BNS92SharpnessAndWitnessTheorem.{and3PrivateProtocol, and3PublicProtocol}`, and
   Section 6's `512`-state `0`-information `AND_3` randomness-on-the-forehead (ROF) protocol.
4. `PNP.LLSW14NOFHellingerAtlas` (this module): verifies concrete kernel `decide` witnesses,
   bundles all theorems in `LLSW14NOFHellingerAtlasPackage`, constructs clocked `Type 0`
   `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` evaluators for `AND_3` and the `AND_3` ROF
   parity predicate via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`, connects
   Peano-freely to all four complexity barriers, and isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final capstone
   `llsw14_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.LLSW14NOFHellingerAtlas

open PNP.MultipartyNOFAndLSProtocolCore
open PNP.LLSW14AMGMKLDivergenceCore
open PNP.LLSW14HellingerVolumeCore
open PNP.LLSW14NOFAndInfoBoundTheorem

/-! ## Section 1: Concrete Kernel Witnesses & Master `LLSW14` Theorem Package -/

/-- **Concrete Kernel-Checked `LLSW14` Witnesses (`concrete_llsw14_witnesses`):**
Verifies exact evaluations of `andK`, `allOnes`, `[LLSW14-E2]` ceiling-log inequality
`2 ^ Nat.clog 2 k < 2 * k` across `k ∈ [2, 16]`, `BNS92` `AND_3` protocol costs and evaluation,
and Section 6 `AND_3` ROF acceptance on `111` vs. `011`. -/
theorem concrete_llsw14_witnesses :
    andK 2 (fun _ => true) = true ∧
    andK 2 (fun j => decide (j.val = 0)) = false ∧
    andK 3 (allOnes 3) = true ∧
    andK 3 (mkBool3 false true true) = false ∧
    (∀ k : Fin 15, 2 ^ Nat.clog 2 (k.val + 2) < 2 * (k.val + 2)) ∧
    PNP.BNS92SharpnessAndWitnessTheorem.and3PrivateProtocol.cost = 1 ∧
    PNP.BNS92SharpnessAndWitnessTheorem.and3PublicProtocol.cost = 2 ∧
    and3ROFOut (and3ROFTranscript (mkBool3 true true true)
      (mkBool3 true false true) (mkBool3 false true false)) = true ∧
    and3ROFOut (and3ROFTranscript (mkBool3 false true true)
      (mkBool3 false false false) (mkBool3 true false false)) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Master theorem bundle covering every core lemma, main theorem, repair (`[LLSW14-E1..E2]`),
counterexample, upper bound, and Section 6 ROF witness across `LLSW14`
(`https://doi.org/10.1016/j.jcss.2016.03.005`). -/
structure LLSW14NOFHellingerAtlasPackage : Prop where
  -- Theorem 1 (base-2 relative entropy form): `A(p) - G(p) ≤ ln 2 · D(p ‖ u)`.
  theorem1_klDiv2 : type_of% @theorem1_am_gm_le_klDiv2
  -- Theorem 1 (`DruckerStatisticalConcealingCore.kl` form).
  theorem1_drucker_kl : type_of% @theorem1_am_gm_le_drucker_kl
  -- Inline simplex global lower bound `1 ≤ llswObj m x` (`0` `[Lue03]` black-boxes).
  simplex_global_lb : type_of% @llswObj_ge_one
  -- Corollary 2 (`Fin m` nonnegative sequence form).
  corollary2_seq : type_of% @corollary2_am_gm_nonneg_seq
  -- Corollary 2 (`Finset Z` nonnegative sequence form).
  corollary2_finset : type_of% @corollary2_finset_nonneg_seq.{0}
  -- Section 3 normalized remark `(A - G) / A ≤ m ln 2 · D(α̂ ‖ u)`.
  corollary2_remark : type_of% @corollary2_normalized_remark
  -- Fact 1: `0 ≤ hellingerVol P`.
  fact1_hellingerVol_nonneg : type_of% @hellingerVol_nonneg.{0}
  -- Exact `m = 2` identity `hellingerVol ![P₀, P₁] = Dinur23.hellingerSq P₀ P₁`.
  hellingerVol_m2_bridge : type_of% @hellingerVol_two_eq_hellingerSq.{0}
  -- `m = 2` total-variation and KL bridge to `DruckerStatisticalConcealingCore`.
  hellingerVol_m2_tv_kl : type_of% @hellingerVol_two_tv_and_kl_bridge.{0}
  -- Lemma 3 (`Fin m` form): `h_m(P) / (m ln 2) ≤ I(Z; Φ(Z))`.
  lemma3_info_lb : type_of% @lemma3_hellingerVol_le_mutualInfo2.{0}
  -- Lemma 3 (subset-uniform form): `ψ(A) / (|A| ln 2) ≤ I(Z; Φ(Z))`.
  lemma3_subset_info_lb : type_of% @lemma3_hellingerVolSet_le_mutualInfo2.{0, 0}
  -- Lemma 4 (symmetric-difference lemma): `(1 / 2) ψ(A ∆ B) ≤ ψ(A) + ψ(B)`.
  lemma4_symmDiff : type_of% @lemma4_symmDiff_hellingerVolSet.{0, 0}
  -- Lemma 5 (arbitrary nonempty subset `s ⊆ [k]` parity induction).
  lemma5_oddZero_ind : type_of% @lemma5_oddZeroSet_sum_ge.{0}
  -- Lemma 6 (`ψ(I_OZ) / 2^{⌈log_2 k⌉} ≤ ∑_j ψ(I_j)`).
  lemma6_oddZeros : type_of% @lemma6_oddZeros_sum_ge.{0}
  -- Lemma 9 (distinguishing-event lower bound `(2 - 4 √(δ (1 - δ))) / |A| ≤ ψ(A)`).
  lemma9_distinguish : type_of% @lemma9_distinguishing_event_lb.{0, 0}
  -- Lemma 9 necessity witness for `|A| ≥ 2` (`|A| = 1` failure).
  lemma9_guard_card1 : type_of% @lemma9_fails_at_card_one
  -- Lemma 9 necessity witness for `δ ≤ 1 / 2` (`δ = 3 / 4` failure).
  lemma9_guard_above_half : type_of% @lemma9_fails_above_half
  -- Proposition 3 (single distribution): `0 ≤ I(Z; Π(Z)) ≤ C`.
  prop3_info_le_comm : type_of% @prop3_infoCost_le_commCost
  -- Proposition 3 (average collection): `0 ≤ avgInfoCost ≤ C`.
  prop3_avg_le_comm : type_of% @prop3_avgInfoCost_le_commCost
  -- Deterministic `DegreeKThresholdAndCCProofCore.NOFProtocol` `0`-error embedding.
  det_nof_embed : type_of% @detNOFToPrivCoinNOF_zero_error
  -- Lemma 7: NOF transcript product factorization `Pr[Π(z) = τ] = ∏ q_j(τ; z^{-j})`.
  lemma7_product_factor : type_of% @lemma7_nof_transcript_product
  -- Lemma 7 `IsCylinder` anchor in `MultipartyNOFAndLSProtocolCore`.
  lemma7_cylinder_anchor : type_of% @lemma7_partyProb_isCylinder
  -- Lemma 7 `IsCylinderIntersection` anchor in `MultipartyNOFAndLSProtocolCore`.
  lemma7_cylInter_anchor : type_of% @lemma7_agrees_isCylinderIntersection
  -- Lemma 8: cut-and-paste identity `ψ(I_OZ) = ψ(I_EZ)`.
  lemma8_cut_and_paste : type_of% @lemma8_odd_eq_even_hellingerVol
  -- Section 5 Remark: `ζ_j` is supported strictly on zeroes of `AND_k`.
  zeta_zero_support : type_of% @zetaDist_supported_on_zeros
  -- Section 5 Remark: `ζ_j` is a product distribution over coordinates.
  zeta_product_indep : type_of% @zetaDist_is_product
  -- `[LLSW14-E2]` restored factor: `2 ^ Nat.clog 2 k < 2 * k` and `1 / k < 2 / 2^{⌈log_2 k⌉}`.
  e2_clog_factor : type_of% @two_pow_clog_lt_two_mul
  -- Theorem 10 sharp `Nat.clog 2 k` form with `[LLSW14-E1]` guard `2 ≤ k`.
  theorem10_sharp : type_of% @theorem10_andK_infoCost_lb_sharp
  -- Theorem 10 printed bound `log_2(e) (1 - 2 √(δ (1 - δ))) / (k^2 4^{k-1}) ≤ IC ≤ C`.
  theorem10_printed : type_of% @theorem10_andK_infoCost_lb
  -- `[LLSW14-E1]` necessity witness: `k = 1` forces `IC = 0 < log_2(e)` and `ψ(I_EZ) = 0`.
  e1_k1_counterexample : type_of% @theorem10_k1_counterexample.{0}
  -- Section 5 matching `2`-bit `0`-error upper bound `avgInfoCost = H_2(1 / 2^{k-1}) / k`.
  section5_upper_bound : type_of% @section5_andK_infoCost_ub
  -- `BNS92SharpnessAndWitnessTheorem.{and3PrivateProtocol, and3PublicProtocol}` anchor.
  bns92_and3_anchor : type_of% @and3_bns92_anchor
  -- Section 6 `512`-state exhaustive `decide` witness for `AND_3` ROF protocol.
  section6_rof_512_decide : type_of% @and3ROF_512_state_exact_decide
  -- Section 6 single-message uniformity `decide` witness.
  section6_rof_single_msg_decide : type_of% @and3ROF_single_msg_uniform_decide
  -- Section 6 exact one-sided error `1 / 2` and `0` information cost on all zero distributions.
  section6_rof_zero_info : type_of% @section6_and3_rof_zero_info

/-- Canonical inhabited witness of `LLSW14NOFHellingerAtlasPackage` verified using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem llsw14_nof_hellinger_grand_atlas : LLSW14NOFHellingerAtlasPackage where
  theorem1_klDiv2 := @theorem1_am_gm_le_klDiv2
  theorem1_drucker_kl := @theorem1_am_gm_le_drucker_kl
  simplex_global_lb := @llswObj_ge_one
  corollary2_seq := @corollary2_am_gm_nonneg_seq
  corollary2_finset := @corollary2_finset_nonneg_seq
  corollary2_remark := @corollary2_normalized_remark
  fact1_hellingerVol_nonneg := @hellingerVol_nonneg
  hellingerVol_m2_bridge := @hellingerVol_two_eq_hellingerSq
  hellingerVol_m2_tv_kl := @hellingerVol_two_tv_and_kl_bridge
  lemma3_info_lb := @lemma3_hellingerVol_le_mutualInfo2
  lemma3_subset_info_lb := @lemma3_hellingerVolSet_le_mutualInfo2
  lemma4_symmDiff := @lemma4_symmDiff_hellingerVolSet
  lemma5_oddZero_ind := @lemma5_oddZeroSet_sum_ge
  lemma6_oddZeros := @lemma6_oddZeros_sum_ge
  lemma9_distinguish := @lemma9_distinguishing_event_lb
  lemma9_guard_card1 := @lemma9_fails_at_card_one
  lemma9_guard_above_half := @lemma9_fails_above_half
  prop3_info_le_comm := @prop3_infoCost_le_commCost
  prop3_avg_le_comm := @prop3_avgInfoCost_le_commCost
  det_nof_embed := @detNOFToPrivCoinNOF_zero_error
  lemma7_product_factor := @lemma7_nof_transcript_product
  lemma7_cylinder_anchor := @lemma7_partyProb_isCylinder
  lemma7_cylInter_anchor := @lemma7_agrees_isCylinderIntersection
  lemma8_cut_and_paste := @lemma8_odd_eq_even_hellingerVol
  zeta_zero_support := @zetaDist_supported_on_zeros
  zeta_product_indep := @zetaDist_is_product
  e2_clog_factor := @two_pow_clog_lt_two_mul
  theorem10_sharp := @theorem10_andK_infoCost_lb_sharp
  theorem10_printed := @theorem10_andK_infoCost_lb
  e1_k1_counterexample := @theorem10_k1_counterexample
  section5_upper_bound := @section5_andK_infoCost_ub
  bns92_and3_anchor := @and3_bns92_anchor
  section6_rof_512_decide := @and3ROF_512_state_exact_decide
  section6_rof_single_msg_decide := @and3ROF_single_msg_uniform_decide
  section6_rof_zero_info := @section6_and3_rof_zero_info

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Four-Barrier Bridge -/

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) via `core_headBit`/`core_tailW`.
private def wordBitWindow :
    Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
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

private theorem core_boolXor {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [xor (p w) (q w)]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp (core_boolNot hq) hq).of_eq fun w => by
    cases p w <;> cases q w <;> rfl

private theorem core_boolCond {c t f : PNP.HeytingRefutationLattice.Word → Bool}
    (hc : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [c w]))
    (ht : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [t w]))
    (hf : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [f w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [if c w then t w else f w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hc ht hf).of_eq fun w => by cases c w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating `AND_3` on 3-bit words `[z 0, z 1, z 2]`. -/
def and3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  (wordBitBool 0 w && wordBitBool 1 w) && wordBitBool 2 w

/-- Constructive `Type 0` Boolean decider evaluating `LLSW14` Section 6's `AND_3` ROF protocol
output `and3ROFOut (and3ROFTranscript x a b)` on 9-bit words
`[x 0, x 1, x 2, a 0, a 1, a 2, b 0, b 1, b 2]`. -/
def and3ROFOutWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  let m0 := if wordBitBool 1 w && wordBitBool 2 w then
      xor (wordBitBool 4 w) (wordBitBool 5 w)
    else xor (wordBitBool 4 w) (wordBitBool 8 w)
  let m1 := if wordBitBool 2 w && wordBitBool 0 w then
      xor (wordBitBool 5 w) (wordBitBool 3 w)
    else xor (wordBitBool 5 w) (wordBitBool 6 w)
  let m2 := if wordBitBool 0 w && wordBitBool 1 w then
      xor (wordBitBool 3 w) (wordBitBool 4 w)
    else xor (wordBitBool 3 w) (wordBitBool 7 w)
  !(xor (xor m0 m1) m2)

private theorem and3Word_eq_bits (x0 x1 x2 : Bool) :
    and3Word [x0, x1, x2] = andK 3 (mkBool3 x0 x1 x2) := by
  revert x0 x1 x2
  decide

private theorem and3ROFOutWord_eq_bits (x0 x1 x2 a0 a1 a2 b0 b1 b2 : Bool) :
    and3ROFOutWord [x0, x1, x2, a0, a1, a2, b0, b1, b2] =
      and3ROFOut (and3ROFTranscript (mkBool3 x0 x1 x2) (mkBool3 a0 a1 a2) (mkBool3 b0 b1 b2)) := by
  revert x0 x1 x2 a0 a1 a2 b0 b1 b2
  decide

/-- Exact semantic agreement between `and3Word` on 3-bit words, `andK 3`, and
`BNS92SharpnessAndWitnessTheorem.and3PublicProtocol.eval` across all `8` inputs. -/
theorem and3Word_eq_andK3 (z : Fin 3 → Bool) :
    and3Word [z 0, z 1, z 2] = andK 3 z ∧
    and3Word [z 0, z 1, z 2] =
      PNP.BNS92SharpnessAndWitnessTheorem.and3PublicProtocol.eval (fun j _ => z j) := by
  have hz : z = mkBool3 (z 0) (z 1) (z 2) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have h1 : and3Word [z 0, z 1, z 2] = andK 3 z := by
    rw [and3Word_eq_bits, ← hz]
  exact ⟨h1, h1.trans (and3_bns92_anchor.2.2.2 z).2.symm⟩

/-- Exact semantic agreement between `and3ROFOutWord` on 9-bit words and
`and3ROFOut (and3ROFTranscript x a b)` across all `512` input-coin configurations. -/
theorem and3ROFOutWord_eq_rof (x a b : Fin 3 → Bool) :
    and3ROFOutWord [x 0, x 1, x 2, a 0, a 1, a 2, b 0, b 1, b 2] =
      and3ROFOut (and3ROFTranscript x a b) := by
  have hx : x = mkBool3 (x 0) (x 1) (x 2) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have ha : a = mkBool3 (a 0) (a 1) (a 2) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have hb : b = mkBool3 (b 0) (b 1) (b 2) := by
    funext ⟨i, hi⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [and3ROFOutWord_eq_bits, ← hx, ← ha, ← hb]

/-- Both `and3Word` and `and3ROFOutWord` are clocked `Type 0` polynomial-time computable in
`CorePolyTimeFn`, `BMPolyTimeFn` (via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`),
and `PolyTimeFn`. -/
theorem llsw14_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [and3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [and3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [and3Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [and3ROFOutWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [and3ROFOutWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [and3ROFOutWord w])) := by
  have hcore_and3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [and3Word w]) :=
    core_boolAnd (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 1)) (core_wordBitBool 2)
  have hm0 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w =>
      [if wordBitBool 1 w && wordBitBool 2 w then xor (wordBitBool 4 w) (wordBitBool 5 w)
        else xor (wordBitBool 4 w) (wordBitBool 8 w)]) :=
    core_boolCond (core_boolAnd (core_wordBitBool 1) (core_wordBitBool 2))
      (core_boolXor (core_wordBitBool 4) (core_wordBitBool 5))
      (core_boolXor (core_wordBitBool 4) (core_wordBitBool 8))
  have hm1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w =>
      [if wordBitBool 2 w && wordBitBool 0 w then xor (wordBitBool 5 w) (wordBitBool 3 w)
        else xor (wordBitBool 5 w) (wordBitBool 6 w)]) :=
    core_boolCond (core_boolAnd (core_wordBitBool 2) (core_wordBitBool 0))
      (core_boolXor (core_wordBitBool 5) (core_wordBitBool 3))
      (core_boolXor (core_wordBitBool 5) (core_wordBitBool 6))
  have hm2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w =>
      [if wordBitBool 0 w && wordBitBool 1 w then xor (wordBitBool 3 w) (wordBitBool 4 w)
        else xor (wordBitBool 3 w) (wordBitBool 7 w)]) :=
    core_boolCond (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 1))
      (core_boolXor (core_wordBitBool 3) (core_wordBitBool 4))
      (core_boolXor (core_wordBitBool 3) (core_wordBitBool 7))
  have hcore_rof : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [and3ROFOutWord w]) :=
    core_boolNot (core_boolXor (core_boolXor hm0 hm1) hm2)
  exact ⟨⟨hcore_and3,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_and3,
      hcore_and3.toPolyTimeFn⟩,
    ⟨hcore_rof,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_rof,
      hcore_rof.toPolyTimeFn⟩⟩

/-- **Unconditional `LLSW14` + `Type 0` Clocked `BMPolyTimeFn` + Peano-Free Four-Barrier Synthesis:**
Unites `LLSW14NOFHellingerAtlasPackage`, concrete `decide` witnesses, clocked `Type 0` evaluators
for `AND_3` and `AND_3`-ROF, `HeytingFPBinaryBridge` search-ideal synthesis,
`HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge`, all
four Peano-free complexity barriers (Natural Proofs, Algebrization, Indirect-Diagonalization
Time-Space Ceiling, Williams/Pich Bounded Arithmetic), and choice-free constructive separations
(`unconditional_constructive_separations_choice_free`), with zero Peano-consistency assumption. -/
theorem llsw14_type0_and_peano_free_barriers_bridge :
    LLSW14NOFHellingerAtlasPackage ∧
    type_of% @concrete_llsw14_witnesses ∧
    ((PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [and3Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [and3Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [and3Word w]) ∧
        (∀ z : Fin 3 → Bool, and3Word [z 0, z 1, z 2] = andK 3 z)) ∧
      (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [and3ROFOutWord w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [and3ROFOutWord w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [and3ROFOutWord w]) ∧
        (∀ x a b : Fin 3 → Bool,
          and3ROFOutWord [x 0, x 1, x 2, a 0, a 1, a 2, b 0, b 1, b 2] =
            and3ROFOut (and3ROFTranscript x a b)))) ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨llsw14_nof_hellinger_grand_atlas,
   @concrete_llsw14_witnesses,
   ⟨⟨llsw14_words_clocked_polytime.1.1, llsw14_words_clocked_polytime.1.2.1,
     llsw14_words_clocked_polytime.1.2.2, fun z => (and3Word_eq_andK3 z).1⟩,
    ⟨llsw14_words_clocked_polytime.2.1, llsw14_words_clocked_polytime.2.2.1,
     llsw14_words_clocked_polytime.2.2.2, and3ROFOutWord_eq_rof⟩⟩,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`llsw14_grand_barrier_and_escape_capstone`):**
The sole declaration in the `LLSW14` four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`LLSW14NOFHellingerAtlasPackage`, the Peano-free four-barrier bridge,
`HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem llsw14_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    LLSW14NOFHellingerAtlasPackage ∧
    type_of% @llsw14_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨llsw14_nof_hellinger_grand_atlas,
   @llsw14_type0_and_peano_free_barriers_bridge,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.LLSW14NOFHellingerAtlas
