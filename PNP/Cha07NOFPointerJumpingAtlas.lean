/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cha07InfoCompressionCore
import PNP.Cha07NOFRoundEliminationCore
import PNP.Cha07PointerJumpingBoundsTheorem
import PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
import PNP.WilliamsACC0Bridge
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
# Atlas: Multi-Player NOF Pointer Jumping Lower Bounds (`Cha07`)

This atlas synthesizes the four-module formalization of Amit Chakrabarti,
*"Lower Bounds for Multi-Player Pointer Jumping"* (*CCC '07*,
`https://doi.org/10.1109/CCC.2007.14`; *ECCC TR07-014*,
`https://eccc.weizmann.ac.il/report/2007/014/`), verified in Lean 4 using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero direct `Mathlib` imports in this synthesis
layer.

## Architecture

1. `PNP.Cha07InfoCompressionCore`: bridges finite Shannon entropy and Pinsker's inequality
   (`cha07_fact7_pinsker`, `eq_of_klDiv2_eq_zero`), proves conditional and unconditional message
   elimination (`cha07_lemma8_message_elim`, `cha07_lemma8_uncond`), establishes the finite-threshold
   interactive compression theorem (`cha07_theorem18_compression`, `cha07_lemma9_compression_three`,
   with `[Cha07-E1]` guards for `I(A : B) = 0`, `D_KL = 0`, timeout fallback `b₁`, finite sorted
   cutpoints, and sharper `2 · δ_a` `L₁` coupling), and proves Fano's inequality (`fano_ineq`) and
   the `Σ-INDEX` lower bound (`cha07_fact14_sigma_index`, `[Cha07-E4]`).
2. `PNP.Cha07NOFRoundEliminationCore`: defines one-way `k`-party NOF protocols (`OneWayNOFDet`,
   `RandNOF`) for `MPJ_k` and `\widehat{MPJ}_k`, myopic, conservative, and `(k_m, k_c)`-split
   subclasses embedding into `BNS92.NOFProtocol` (`OneWayNOFDet.toBNS92`,
   `OneWayNOFDet.eval_toBNS92`, `OneWayNOFDet.cost_toBNS92_le`), Yao's minimax principle
   (`yao_minimax_easy`, `yao_minimax_hard`), quasi-private coin protocols (`QuasiPrivNOF`),
   `Lemma 5` (`cha07_lemma5_condIcost`, `cha07_lemma5_myopicIcost`), the `[Cha07-E5]` refutation
   of printed conditional `icost` on correlated distributions (`cha07_e5_cond_icost_refutation`),
   generalized `Lemma 10` (`cha07_lemma10_quasi_privatise`), `Lemma 11` (`cha07_lemma11_part1`,
   `cha07_lemma11_part2`, `cha07_lemma11_part3`), Boolean round elimination (`cha07_lemma12_conservative`,
   `cha07_lemma12_split_step`, `cha07_lemma12_myopic`), and non-Boolean round elimination
   (`cha07_lemma13_nonbool_round_elim`).
3. `PNP.Cha07PointerJumpingBoundsTheorem`: establishes `MPJ_2` base bounds (`cha07_mpj2_lower_bound`),
   `[Cha07-E2]` `7`-fold majority failure (`cha07_e2_majority7_fails`: `379 / 2187 > 1 / 6`) and
   `9`-fold majority amplification (`cha07_e2_majority9_at_third`: `2851 / 19683 < 1 / 6`,
   `cha07_e2_amplify_third_to_sixth`), conservative `MPJ_k` `Ω(n / k²)` (`Theorem 2` / `Theorem 15`),
   myopic `MPJ_k` `Ω(n / k)` (`Theorem 1` / `Theorem 16`), non-Boolean myopic `\widehat{MPJ}_k`
   `Ω(n · log^{(k-1)} n)` under the repaired `[Cha07-E3]` `log^{(k-1)} n ≥ 6400` tower floor
   (`cha07_e3_unguarded_tower_failures`, `Theorem 3` / `Theorem 17`), and the `(k_m, k_c)`-split
   hybrid lower bound `Ω(min(n / k_m, n / k_c²))` (`Theorem 4`).
4. `PNP.Cha07NOFPointerJumpingAtlas` (this module): verifies concrete kernel `decide` witnesses for
   `MPJ` evaluation, `[Cha07-E2]` `7`-vs-`9`-fold majority, `[Cha07-E5]` non-product refutation,
   `[Cha07-E3]` `6400`-tower thresholds, and `Fact 14` entropy constants; bundles all core, theorem,
   `BNS92`, and `WilliamsACC0Bridge` (`SYM⁺` / `ACC^0`) results into
   `Cha07NOFPointerJumpingAtlasPackage`; constructs a `Type 0` clocked `CorePolyTimeFn` /
   `BMPolyTimeFn` decider for Boolean `MPJ_3` (`n = 2`); links Peano-freely to all four complexity
   barriers; and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in the single
   final capstone `cha07_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.Cha07NOFPointerJumpingAtlas

open PNP.Cha07InfoCompressionCore
open PNP.Cha07NOFRoundEliminationCore
open PNP.Cha07PointerJumpingBoundsTheorem
open PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
open PNP.WilliamsACC0Bridge

/-! ## Section 1: Concrete Kernel Witnesses & Master Cha07 Theorem Package -/

/-- **Concrete Kernel-Checked Witnesses (`concrete_cha07_witnesses`):**
Verifies exact evaluations of `mpjEval` on Boolean `MPJ_2`, Boolean `MPJ_3`, non-Boolean
`\widehat{MPJ}_3`, and `mpjEmbedLayer`; `[Cha07-E2]` `7`-vs-`9`-fold majority rational numerators
and `maj9` voting; `[Cha07-E5]` diagonal non-product mismatch counts (`0` given `X_3 = X_2` vs. `1`
of `2` for every constant predictor); `[Cha07-E3]` `L = 6000` tower failure vs. `L ≥ 6400`
certification; and `Fact 14` (`Σ-INDEX`) binary-entropy numerical thresholds. -/
theorem concrete_cha07_witnesses :
    mpjEval (m := 0) (n := 2) (Alph := Bool)
      (⟨1, by decide⟩, Fin.elim0, fun i => decide (i.val = 1)) = true ∧
    mpjEval (m := 0) (n := 2) (Alph := Bool)
      (⟨0, by decide⟩, Fin.elim0, fun i => decide (i.val = 1)) = false ∧
    mpjEval (m := 1) (n := 2) (Alph := Bool)
      (⟨0, by decide⟩, fun _ j => if j.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩,
       fun j => decide (j.val = 1)) = true ∧
    mpjEval (m := 1) (n := 3) (Alph := Fin 3)
      (⟨0, by decide⟩,
       fun _ j => ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩,
       fun j => ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) = ⟨2, by decide⟩ ∧
    mpjEval (mpjEmbedLayer (m := 0) (n := 2) (Alph := Bool)
      ⟨0, by decide⟩ (fun _ => ⟨1, by decide⟩)
      (⟨1, by decide⟩, Fin.elim0, fun j => decide (j.val = 1))) = true ∧
    6 * 379 > 2187 ∧
    6 * 2851 < 19683 ∧
    maj9 false (fun r : Fin 9 => decide (r.val < 5)) = true ∧
    maj9 true (fun r : Fin 9 => decide (r.val < 4)) = false ∧
    ([false, true].filter (fun b : Bool => b != b)).length = 0 ∧
    ([false, true].filter (fun b : Bool => b != false)).length = 1 ∧
    ([false, true].filter (fun b : Bool => b != true)).length = 1 ∧
    2 ^ 15 < 9 * 6000 ∧
    3600 * 17 ≤ 2 ^ 16 ∧
    9 * 6384 ^ 2 < 399 * 1061 ^ 2 ∧
    3 ^ 39 < 2 ^ 62 ∧
    6 ^ 12 < 5 ^ 10 * 2 ^ 9 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Master theorem bundle covering all definitions, lemmas, repairs (`[Cha07-E1..E5]`), main pointer
jumping bounds (`Theorems 1–4` / `Theorems 15–18`), and repository `BNS92` / `SYM⁺` (`ACC^0`)
context across the four `Cha07` modules (`https://doi.org/10.1109/CCC.2007.14`). -/
structure Cha07NOFPointerJumpingAtlasPackage : Prop where
  -- Pinsker's inequality `Fact 7` on finite distributions.
  fact7_pinsker : type_of% @cha07_fact7_pinsker
  -- Equality of distributions from zero KL divergence (`[Cha07-E1]` branch).
  kl_zero_eq : type_of% @eq_of_klDiv2_eq_zero
  -- Conditional Pinsker message elimination (`Lemma 8`).
  lemma8_cond : type_of% @cha07_lemma8_message_elim
  -- Unconditional Pinsker message elimination (`Lemma 8`, myopic form).
  lemma8_uncond : type_of% @cha07_lemma8_uncond
  -- Truncated geometric loop inequality for finite compression.
  geom_loop_bound : type_of% @pow_one_sub_floor_le_neg_log2_div
  -- Finite-threshold interactive compression (`Theorem 18`, `[Cha07-E1]`).
  theorem18_compression : type_of% @cha07_theorem18_compression
  -- Specialized three-parameter compression corollary (`Lemma 9`, `[Cha07-E1]`).
  lemma9_compression_three : type_of% @cha07_lemma9_compression_three
  -- Fano's inequality for finite alphabets (`[Cha07-E4]`).
  fano_ineq_thm : type_of% @fano_ineq.{0, 0, 0}
  -- `Σ-INDEX` one-way distributional lower bound (`Fact 14`, `[Cha07-E4]`).
  fact14_sigma_index : type_of% @cha07_fact14_sigma_index.{0, 0}
  -- Layer-embedding invariance of `MPJ` evaluation.
  mpj_embed_eval : type_of% @mpjEval_embedLayer
  -- Uniform distribution invariance under `mpjLiftDist`.
  mpj_lift_unif : type_of% @mpjLiftDist_unif
  -- Semantic preservation of embedding `OneWayNOFDet` into `BNS92.NOFProtocol`.
  embed_bns92_eval : type_of% @OneWayNOFDet.eval_toBNS92
  -- Cost upper bound of embedding `OneWayNOFDet` into `BNS92.NOFProtocol`.
  embed_bns92_cost : type_of% @OneWayNOFDet.cost_toBNS92_le
  -- Characterization of myopic protocols as `(m + 2, 0)`-split protocols.
  myopic_iff_split : type_of% @isMyopic_iff_isSplit
  -- Characterization of conservative protocols as `(1, m + 1)`-split protocols.
  conservative_iff_split : type_of% @isConservative_iff_isSplit
  -- Yao's minimax principle (easy direction).
  yao_easy : type_of% @yao_minimax_easy
  -- Yao's minimax principle (hard direction via finite zero-sum duality).
  yao_hard : type_of% @yao_minimax_hard
  -- Information-cost bound `Lemma 5` (conditional form).
  lemma5_cond_icost : type_of% @cha07_lemma5_condIcost
  -- Information-cost bound `Lemma 5` (unconditional myopic form, `[Cha07-E5]`).
  lemma5_myopic_icost : type_of% @cha07_lemma5_myopicIcost
  -- Explicit non-product counterexample refuting printed conditional `icost` (`[Cha07-E5]`).
  e5_cond_icost_refutation : type_of% @cha07_e5_cond_icost_refutation
  -- Generalized quasi-privatisation (`Lemma 10`).
  lemma10_quasi_privatise : type_of% @cha07_lemma10_quasi_privatise
  -- Quasi-private information-cost decomposition (`Lemma 11`, Part 1).
  lemma11_part1 : type_of% @cha07_lemma11_part1
  -- Quasi-private myopic information-cost decomposition (`Lemma 11`, Part 2, `[Cha07-E5]`).
  lemma11_part2 : type_of% @cha07_lemma11_part2
  -- Quasi-private uniform information-cost upper bound (`Lemma 11`, Part 3).
  lemma11_part3 : type_of% @cha07_lemma11_part3
  -- Boolean conservative round elimination (`Lemma 12`, conservative branch).
  lemma12_conservative : type_of% @cha07_lemma12_conservative
  -- Boolean split-protocol round elimination (`Lemma 12`, split step).
  lemma12_split_step : type_of% @cha07_lemma12_split_step
  -- Boolean myopic round elimination (`Lemma 12`, myopic branch).
  lemma12_myopic : type_of% @cha07_lemma12_myopic
  -- Non-Boolean myopic round elimination (`Lemma 13`, `[Cha07-E1, E5]`).
  lemma13_nonbool_round_elim : type_of% @cha07_lemma13_nonbool_round_elim
  -- Binary-entropy margin `1 - H₂(1 / 3) ≥ 1 / 13`.
  entropy_third_margin : type_of% @one_sub_binEntropy_third_ge
  -- Binary-entropy margin `1 - H₂(1 / 6) ≥ 1 / 4`.
  entropy_sixth_margin : type_of% @one_sub_binEntropy_sixth_ge
  -- Two-player `MPJ_2` base lower bound.
  mpj2_lower_bound : type_of% @cha07_mpj2_lower_bound
  -- `[Cha07-E2]` `7`-fold majority failure (`379 / 2187 > 1 / 6`).
  e2_majority7_fails : type_of% @cha07_e2_majority7_fails
  -- `[Cha07-E2]` `9`-fold majority success at `p = 1 / 3` (`2851 / 19683 < 1 / 6`).
  e2_majority9_at_third : type_of% @cha07_e2_majority9_at_third
  -- Algebraic monotonicity of `binomTail9` on `[0, 1 / 3]`.
  e2_binomTail9_mono : type_of% @binomTail9_le_of_le_third
  -- `9`-fold majority amplification theorem (`1 / 3 → 2851 / 19683 < 1 / 6`, `[Cha07-E2]`).
  e2_amplify_third_to_sixth : type_of% @cha07_e2_amplify_third_to_sixth
  -- Conservative `MPJ_k` `Ω(n / k²)` lower bound at error `1 / 6` (`Theorem 2` / `Theorem 15`).
  theorem15_conservative_sixth : type_of% @cha07_theorem15_conservative_mpj_sixth
  -- Conservative `MPJ_k` `Ω(n / k²)` lower bound at error `1 / 3` (`Theorem 2` / `Theorem 15`).
  theorem15_conservative_third : type_of% @cha07_theorem15_conservative_mpj_third
  -- Myopic `MPJ_k` `Ω(n / k)` lower bound at error `1 / 6` (`Theorem 1` / `Theorem 16`).
  theorem16_myopic_sixth : type_of% @cha07_theorem16_myopic_mpj_sixth
  -- Myopic `MPJ_k` `Ω(n / k)` lower bound at error `1 / 3` (`Theorem 1` / `Theorem 16`).
  theorem16_myopic_third : type_of% @cha07_theorem16_myopic_mpj_third
  -- `[Cha07-E3]` unguarded tower failure witnesses (`L = 2`, `L = 6000`) and `L ≥ 6400` proof.
  e3_tower_witnesses : type_of% @cha07_e3_unguarded_tower_failures
  -- Non-Boolean myopic `\widehat{MPJ}_k` `Ω(n · log^{(k-1)} n)` at error `1 / 6` (`Thm 3` / `17`).
  theorem17_nonbool_sixth : type_of% @cha07_theorem17_myopic_nonbool_mpj_sixth
  -- Non-Boolean myopic `\widehat{MPJ}_k` `Ω(n · log^{(k-1)} n)` at error `1 / 3` (`Thm 3` / `17`).
  theorem17_nonbool_third : type_of% @cha07_theorem17_myopic_nonbool_mpj_third
  -- Split hybrid `MPJ_k` `Ω(min(n / k_m, n / k_c²))` at error `1 / 6` (`Theorem 4`).
  theorem4_split_sixth : type_of% @cha07_theorem4_split_mpj_sixth
  -- Split hybrid `MPJ_k` `Ω(min(n / k_m, n / k_c²))` at error `1 / 3` (`Theorem 4`).
  theorem4_split_third : type_of% @cha07_theorem4_split_mpj_third
  -- `BNS92` leaf-count bound for general NOF protocols.
  bns92_leaf_count : type_of% @NOFProtocol.leafCount_le_two_pow_cost
  -- `BNS92` cylinder-intersection partition of NOF protocol leaves.
  bns92_cyl_intersections : type_of% @NOFProtocol.nofLeaves_isCylinderIntersection
  -- `WilliamsACC0Bridge` `OR ∘ MOD_2` compilation into `SYM⁺`.
  williams_or_mod2_symPlus : type_of% @orOfMod2_in_symPlus
  -- `WilliamsACC0Bridge` `SYM ∘ MOD_p ∘ AND_d` compilation into `SYM⁺`.
  williams_sym_modp_symPlus : type_of% @symOfModP_in_symPlus
  -- `WilliamsACC0Bridge` `SYM⁺` SAT-to-`NEXP` circuit lower-bound bridge.
  williams_symPlus_nexp : type_of% @williams_symPlus_implies_nexp_lower_bound
  -- `WilliamsACC0Bridge` `SYM⁺` monomial-count barrier (`TC^0` / `P/poly` frontier).
  williams_symPlus_barrier : type_of% @symPlus_degree_monomial_barrier

/-- Canonical inhabited witness of `Cha07NOFPointerJumpingAtlasPackage` verified using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem cha07_nof_pointer_jumping_grand_atlas : Cha07NOFPointerJumpingAtlasPackage where
  fact7_pinsker := @cha07_fact7_pinsker
  kl_zero_eq := @eq_of_klDiv2_eq_zero
  lemma8_cond := @cha07_lemma8_message_elim
  lemma8_uncond := @cha07_lemma8_uncond
  geom_loop_bound := @pow_one_sub_floor_le_neg_log2_div
  theorem18_compression := @cha07_theorem18_compression
  lemma9_compression_three := @cha07_lemma9_compression_three
  fano_ineq_thm := @fano_ineq.{0, 0, 0}
  fact14_sigma_index := @cha07_fact14_sigma_index.{0, 0}
  mpj_embed_eval := @mpjEval_embedLayer
  mpj_lift_unif := @mpjLiftDist_unif
  embed_bns92_eval := @OneWayNOFDet.eval_toBNS92
  embed_bns92_cost := @OneWayNOFDet.cost_toBNS92_le
  myopic_iff_split := @isMyopic_iff_isSplit
  conservative_iff_split := @isConservative_iff_isSplit
  yao_easy := @yao_minimax_easy
  yao_hard := @yao_minimax_hard
  lemma5_cond_icost := @cha07_lemma5_condIcost
  lemma5_myopic_icost := @cha07_lemma5_myopicIcost
  e5_cond_icost_refutation := @cha07_e5_cond_icost_refutation
  lemma10_quasi_privatise := @cha07_lemma10_quasi_privatise
  lemma11_part1 := @cha07_lemma11_part1
  lemma11_part2 := @cha07_lemma11_part2
  lemma11_part3 := @cha07_lemma11_part3
  lemma12_conservative := @cha07_lemma12_conservative
  lemma12_split_step := @cha07_lemma12_split_step
  lemma12_myopic := @cha07_lemma12_myopic
  lemma13_nonbool_round_elim := @cha07_lemma13_nonbool_round_elim
  entropy_third_margin := @one_sub_binEntropy_third_ge
  entropy_sixth_margin := @one_sub_binEntropy_sixth_ge
  mpj2_lower_bound := @cha07_mpj2_lower_bound
  e2_majority7_fails := @cha07_e2_majority7_fails
  e2_majority9_at_third := @cha07_e2_majority9_at_third
  e2_binomTail9_mono := @binomTail9_le_of_le_third
  e2_amplify_third_to_sixth := @cha07_e2_amplify_third_to_sixth
  theorem15_conservative_sixth := @cha07_theorem15_conservative_mpj_sixth
  theorem15_conservative_third := @cha07_theorem15_conservative_mpj_third
  theorem16_myopic_sixth := @cha07_theorem16_myopic_mpj_sixth
  theorem16_myopic_third := @cha07_theorem16_myopic_mpj_third
  e3_tower_witnesses := @cha07_e3_unguarded_tower_failures
  theorem17_nonbool_sixth := @cha07_theorem17_myopic_nonbool_mpj_sixth
  theorem17_nonbool_third := @cha07_theorem17_myopic_nonbool_mpj_third
  theorem4_split_sixth := @cha07_theorem4_split_mpj_sixth
  theorem4_split_third := @cha07_theorem4_split_mpj_third
  bns92_leaf_count := @NOFProtocol.leafCount_le_two_pow_cost
  bns92_cyl_intersections := @NOFProtocol.nofLeaves_isCylinderIntersection
  williams_or_mod2_symPlus := @orOfMod2_in_symPlus
  williams_sym_modp_symPlus := @symOfModP_in_symPlus
  williams_symPlus_nexp := @williams_symPlus_implies_nexp_lower_bound
  williams_symPlus_barrier := @symPlus_degree_monomial_barrier

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Barriers -/

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using `core_headBit`/`core_tailW`.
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

private def fin2OfBool (b : Bool) : Fin 2 :=
  if b then ⟨1, by decide⟩ else ⟨0, by decide⟩

private def mpj3_2Input (bI bF0 bF1 bG0 bG1 : Bool) : MPJInput 1 2 Bool :=
  (fin2OfBool bI,
   fun _ j => if j.val = 0 then fin2OfBool bF0 else fin2OfBool bF1,
   fun j => if j.val = 0 then bG0 else bG1)

-- Decode a 5-bit index `acc ∈ [0, 31]` into `x : MPJInput 1 2 Bool` and evaluate `mpjEval x`.
private def mpj3_2Code (acc : Nat) : Bool :=
  let bI : Bool := decide ((acc / 16) % 2 = 1)
  let bF0 : Bool := decide ((acc / 8) % 2 = 1)
  let bF1 : Bool := decide ((acc / 4) % 2 = 1)
  let bG0 : Bool := decide ((acc / 2) % 2 = 1)
  let bG1 : Bool := decide (acc % 2 = 1)
  mpjEval (mpj3_2Input bI bF0 bF1 bG0 bG1)

-- Bounded 5-bit decision tree compiled via pure `CorePolyTimeFn` combinators (`core_iteBool`).
private def mpj3_2Tree (idx rem acc : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => mpj3_2Code acc
  | r + 1 =>
      if wordBitBool idx w then mpj3_2Tree (idx + 1) r (2 * acc + 1) w
      else mpj3_2Tree (idx + 1) r (2 * acc) w

private theorem core_mpj3_2Tree (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mpj3_2Tree idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [mpj3_2Code acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [mpj3_2Tree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating 3-player Boolean pointer jumping `MPJ_3`
(`n = 2`) on 5-bit binary words `[i, f(0), f(1), g(0), g(1)]`. -/
def mpj3_2_Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  mpj3_2Tree 0 5 0 w

private theorem mpj3_2_Word_eq_bits (bI bF0 bF1 bG0 bG1 : Bool) :
    mpj3_2_Word [bI, bF0, bF1, bG0, bG1] = mpjEval (mpj3_2Input bI bF0 bF1 bG0 bG1) := by
  revert bI bF0 bF1 bG0 bG1
  decide

private theorem fin2OfBool_decide (k : Fin 2) : k = fin2OfBool (decide (k.val = 1)) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Exact semantic agreement between `mpj3_2_Word` on 5-bit words and `mpjEval x` across all `32`
three-party inputs `x : MPJInput 1 2 Bool`. -/
theorem mpj3_2_Word_eq_mpj (x : MPJInput 1 2 Bool) :
    mpj3_2_Word
      [decide (x.1.val = 1),
       decide ((x.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩).val = 1),
       decide ((x.2.1 ⟨0, by decide⟩ ⟨1, by decide⟩).val = 1),
       x.2.2 ⟨0, by decide⟩,
       x.2.2 ⟨1, by decide⟩] =
      mpjEval x := by
  have hx : x = mpj3_2Input
      (decide (x.1.val = 1))
      (decide ((x.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩).val = 1))
      (decide ((x.2.1 ⟨0, by decide⟩ ⟨1, by decide⟩).val = 1))
      (x.2.2 ⟨0, by decide⟩)
      (x.2.2 ⟨1, by decide⟩) := by
    rcases x with ⟨i, fs, g⟩
    refine Prod.ext (fin2OfBool_decide i) (Prod.ext ?_ ?_)
    · funext s j
      match s, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact fin2OfBool_decide (fs ⟨0, by decide⟩ ⟨0, by decide⟩)
      | ⟨0, _⟩, ⟨1, _⟩ => exact fin2OfBool_decide (fs ⟨0, by decide⟩ ⟨1, by decide⟩)
    · funext j
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  rw [mpj3_2_Word_eq_bits, ← hx]

/-- `mpj3_2_Word` lies in `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` without hand-compiled
opcodes. -/
theorem mpj3_2_Word_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mpj3_2_Word w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [mpj3_2_Word w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [mpj3_2_Word w]) := by
  have hcore : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mpj3_2_Word w]) :=
    core_mpj3_2Tree 0 5 0
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [mpj3_2_Word w]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hcore, hbm, hcore.toPolyTimeFn⟩

/-- **Unconditional `Cha07` + `Type 0` + Peano-Free Four-Barrier Synthesis:**
Combines `Cha07NOFPointerJumpingAtlasPackage`, concrete `MPJ_3` (`n = 2`) clocked `Type 0`
witnesses, `HeytingFPBinaryBridge` search-ideal synthesis,
`hhl20_peano_free_four_barriers_and_bounded_arith_bridge`, all four Peano-free barrier theorems
(Natural Proofs, Algebrization, Indirect-Diagonalization Time-Space Ceiling, Williams/Pich
Bounded Arithmetic), and choice-free constructive separations
(`unconditional_constructive_separations_choice_free`) without requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem cha07_type0_and_peano_free_barriers_bridge :
    Cha07NOFPointerJumpingAtlasPackage ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [mpj3_2_Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [mpj3_2_Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [mpj3_2_Word w]) ∧
      (∀ x : MPJInput 1 2 Bool,
        mpj3_2_Word
          [decide (x.1.val = 1),
           decide ((x.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩).val = 1),
           decide ((x.2.1 ⟨0, by decide⟩ ⟨1, by decide⟩).val = 1),
           x.2.2 ⟨0, by decide⟩,
           x.2.2 ⟨1, by decide⟩] =
          mpjEval x)) ∧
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
  ⟨cha07_nof_pointer_jumping_grand_atlas,
   ⟨mpj3_2_Word_clocked_polytime.1, mpj3_2_Word_clocked_polytime.2.1,
    mpj3_2_Word_clocked_polytime.2.2, mpj3_2_Word_eq_mpj⟩,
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

/-- **Isolated Peano-Consistent Capstone (`cha07_grand_barrier_and_escape_capstone`):**
Combines the unconditional `Cha07` multi-player pointer-jumping NOF grand atlas (conservative
`Ω(n / k²)`, myopic `Ω(n / k)`, non-Boolean myopic `Ω(n · log^{(k-1)} n)`, `(k_m, k_c)`-split
hybrid `Ω(min(n / k_m, n / k_c²))`, `BNS92` cylinder intersections, and `WilliamsACC0Bridge` `SYM⁺`
context) with `HHL20` (`hhl20_grand_barrier_and_escape_capstone`) and the repository's four-barrier
and escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem cha07_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Cha07NOFPointerJumpingAtlasPackage ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨cha07_nof_pointer_jumping_grand_atlas,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Cha07NOFPointerJumpingAtlas
