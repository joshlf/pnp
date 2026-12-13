/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KK16GapHammingPaleyZygmundCore
import PNP.KK16FiniteMartonDiameterCore
import PNP.KK16OneSidedSMPLowerBoundTheorem
import PNP.MNSW98RoundEliminationCore
import PNP.CuttingPlanesWordArith
import PNP.ClockedPratt75PrimalityRepair
import PNP.UniformRefutersUnconditionalIS12Atlas

/-!
# Grand Atlas: KK16 One-Sided SMP Communication Complexity of Gap-Hamming Distance

This zero-direct-`Mathlib` synthesis atlas integrates the formalization of Egor Klenin and
Alexander Kozachinskiy, *"One-Sided Error Communication Complexity of Gap Hamming Distance"*,
*MFCS 2018* (LIPIcs Vol. 117, Art. 7, `https://doi.org/10.4230/LIPIcs.MFCS.2018.7`;
*ECCC TR16-173*, Rev. 2, `https://eccc.weizmann.ac.il/report/2016/173/`) across:

1. **`PNP.KK16GapHammingPaleyZygmundCore`:**
   - Discrete Rademacher Paley–Zygmund inequality (`rademacherWalk_paley_zygmund`,
     `hammingDiffSub_paley_zygmund`), `B(m, 1/b)` Chebyshev bound (`binomial_chebyshev_tenth`),
     refutation of the printed constant `51,840` (`printedC_refutation_witness`), doubled
     Triangle Inequality Protocol (`tipC = 103,680`, `tipProtocol`), and elementary cosine Fourier
     modular uniformity (`bernoulliSum_mod_unif_ge`, `N_0 = 1, c = 1/2`, zero Stirling) with
     `N < m^2` counterexamples (`mfcs_lem17_lt_m_sq_refutation_5_4_4`).
2. **`PNP.KK16FiniteMartonDiameterCore`:**
   - Purely finite coordinate-by-coordinate Marton transportation inequality
     (`marton_w1_le_sqrt_kl`, zero measure theory), exponential small-diameter cube cardinality bound
     (`kk16_finite_marton_diameter_card_lt`), and `U = 0` / `U > n` boundary guards
     (`kk16_marton_guard_U_zero`, `kk16_marton_guard_U_gt_n`).
3. **`PNP.KK16OneSidedSMPLowerBoundTheorem`:**
   - Gavinsky–Kempe–de Wolf `𝔽₂` hashing (`gkdProtocol`, `0`-error on `d ≤ L` and error `≤ 1/4`
     for all `L ≥ 0` including `L = 0`), `§3.3` Simplified Triangle Inequality Protocol
     (`simplifiedTipProtocol`), `§3.4` parallel-OR `Theorem 2` upper bound
     `O((L^2 / U + 1) * Nat.clog 2 (L + 2))` (`kk16_theorem2_smp_upper_bound`), interactive `Theorem 3`
     lower bound `((n - U)^2 / n + 1) / 6` (`kk16_theorem3_ghd0U_lower_bound`), zero-padding and
     bit-flip `Corollary 4` (`kk16_corollary4_ghdLU_lower_bound`), and `O(1)` vs `Ω(n)` two-sided
     vs one-sided SMP separation on `GHD^n_{n/3, 2n/3}`.
4. **MNSW98, Randomized Comm, Clocked `BinaryMachine` (`InBM_P`), & Barrier Fence:**
   - Connects Pinsker, round elimination, and Yao minimax, certifies `Type 0` clocked `InBM_P`
     verifiers `kk16PromiseCheckW` and `kk16TipCheckW`, builds the Peano-free four-barrier fence
     (`four_barriers_peano_free_fence`), and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
     `kk16_peano_consistent_grand_capstone`.
-/

set_option autoImplicit false

namespace PNP.KK16OneSidedSMPAtlas

open PNP.ClockedAlternationCore (bmTuple2 bmTuple3 InBM_P)
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (core_fst core_snd core_pair core_const)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_notW encodeNatB decodeNatB decodeNatB_encodeNatB
   isCanonNatB isCanonNatB_encodeNatB core_isCanonNatB_of
   addNatB addNatB_spec core_addNatB_of ltNatB ltNatB_iff core_ltNatB_of
   mulNatB mulNatB_spec core_mulNatB_of)
open PNP.ClockedDerandCRTYAndLiuPassRepair
  (bmTuple2_eq_pairWord bmTuple3_eq_pairWord)
open PNP.ClockedPratt75PrimalityRepair
  (inBM_P_of_corePolyTimeFn core_andW)
open PNP.KK16GapHammingPaleyZygmundCore
  (GapHammingPromise HasZeroSidedSMPCost HasZeroSidedCCCost
   hasZeroSidedCCCost_of_smp tipC tipCPrinted tipBlocksPrinted
   printedC_refutation_witness mfcs_lem17_lt_m_sq_refutation_5_4_4
   mfcs_lem17_zero_of_lt_pred)
open PNP.KK16FiniteMartonDiameterCore
  (kk16_finite_marton_empty_or_card_lt kk16_marton_guard_U_zero kk16_marton_guard_U_gt_n)
open PNP.KK16OneSidedSMPLowerBoundTheorem
  (HasTwoSidedSMPCost gkdNumHashes simpTipU0 step2Width kk16UpperConst
   kk16_theorem2_smp_upper_bound kk16_theorem3_ghd0U_lower_bound
   kk16_corollary4_ghdLU_lower_bound kk16_tight_onesided_smp_theta_tilde
   kk16_twosided_third_gap_smp_upper_bound kk16_third_gap_onesided_linear_lower_bound
   kk16_third_gap_onesided_not_le)

/-! ## Section 1: Finite `decide` Sanity & Refutation Controls -/

/-- Exact finite `decide` sanity control for `m = 3` Rademacher Paley–Zygmund: among all `8` bit
vectors `b < 8`, at least `2` satisfy `2 * S(b)^2 ≥ 3` (`2 * 12 ≥ 8`), matching the `1/12` floor
while witnessing the strict `m = 3` margin. -/
theorem kk16_pz_m3_decide_control :
    let hits := (List.range 8).countP fun b =>
      let s : Int :=
        (if b % 2 = 1 then 1 else -1) +
        (if (b / 2) % 2 = 1 then 1 else -1) +
        (if (b / 4) % 2 = 1 then 1 else -1)
      decide (3 ≤ 2 * s * s)
    hits = 2 ∧ 8 ≤ hits * 12 := by
  decide

/-- Exact finite `decide` checks for KK16 parameters: doubled constant `103,680 = 2 * 51,840`,
printed block count `tipBlocksPrinted 10 518400 = 11`, non-vacuous `L = 0` GKD hash count
`gkdNumHashes 16 0 = 2`, and `§3.3`/`§3.4` block widths at `L = 0`. -/
theorem kk16_constants_and_l0_decide_controls :
    tipC = 103680 ∧ tipCPrinted = 51840 ∧ tipC = 2 * tipCPrinted ∧
      tipBlocksPrinted 10 518400 = 11 ∧ gkdNumHashes 16 0 = 2 ∧
      simpTipU0 0 = 32 ∧ step2Width 0 = 2048 ∧
      kk16UpperConst = 144 * (6 + 57 * (2 * tipC + 4)) := by
  decide

/-- Unified bundle of all KK16 negative-control refutations (`[KK16-E2]`, `[KK16-E3]`, `[KK16-E4]`,
`[KK16-E5]`): printed constant `51,840` failure, `MFCS Lemma 17` failure below `m^2` at
`(m, N, k) = (5, 4, 4)` and `N < m - 1`, and Marton diameter boundary guards `U = 0` and `U > n`. -/
theorem kk16_refutation_controls_bundle :
    (type_of% @printedC_refutation_witness) ∧
    (type_of% @mfcs_lem17_lt_m_sq_refutation_5_4_4) ∧
    (type_of% @mfcs_lem17_zero_of_lt_pred) ∧
    (type_of% @kk16_marton_guard_U_zero) ∧
    (type_of% @kk16_marton_guard_U_gt_n) :=
  ⟨printedC_refutation_witness,
   mfcs_lem17_lt_m_sq_refutation_5_4_4,
   @mfcs_lem17_zero_of_lt_pred,
   kk16_marton_guard_U_zero,
   @kk16_marton_guard_U_gt_n⟩

/-! ## Section 2: `O(1)` vs `Ω(n)` Separation & MNSW98 / Yao Minimax Bridges -/

/-- **Two-Sided vs. One-Sided SMP Separation (`R^{||}_{1/4} = O(1)` vs. `R^{0, ∥}_{1/2} = Ω(n)`):**
for every `n ≥ 3` on `GHD^n_{n/3, (2n+2)/3}`, two-sided public-coin SMP succeeds with error `≤ 1/4`
in `≤ 72` bits, whereas every one-sided interactive (or SMP) protocol of error `≤ 1/2` requires
`(n : ℝ) / 36 ≤ c` (hence exceeds any constant `k` once `n ≥ 36 * k + 1`). -/
theorem kk16_twosided_vs_onesided_smp_separation (n : Nat) (hn : 3 ≤ n) :
    HasTwoSidedSMPCost n (n / 3) ((2 * n + 2) / 3) (1 / 4 : ℝ) 72 ∧
      (∀ c : Nat, HasZeroSidedCCCost n (n / 3) ((2 * n + 2) / 3) (1 / 2 : ℝ) c →
        (n : ℝ) / 36 ≤ (c : ℝ)) ∧
      (∀ k : Nat, 36 * k + 1 ≤ n →
        ¬ HasZeroSidedCCCost n (n / 3) ((2 * n + 2) / 3) (1 / 2 : ℝ) k ∧
        ¬ HasZeroSidedSMPCost n (n / 3) ((2 * n + 2) / 3) (1 / 2 : ℝ) k) := by
  have hn1 : 1 ≤ n := by omega
  have hL : 3 * (n / 3) ≤ n := by omega
  have hU : 2 * n ≤ 3 * ((2 * n + 2) / 3) := by omega
  exact ⟨kk16_twosided_third_gap_smp_upper_bound n (n / 3) ((2 * n + 2) / 3) hn1 hL hU,
    fun c hc => kk16_third_gap_onesided_linear_lower_bound n c hn hc,
    fun k hk => kk16_third_gap_onesided_not_le n k hn hk⟩

/-- Cross-repo algebraic, information-theoretic, and communication-complexity bridges linking KK16
to `PNP.MNSW98RoundEliminationCore`, `PNP.MNSW98AsymmetricCommCore`,
`PNP.RandomizedQueryAndCommCore`, and `PNP.KK16FiniteMartonDiameterCore`. -/
theorem kk16_mnsw98_and_randomized_comm_bridges :
    (type_of% @PNP.MNSW98RoundEliminationCore.pinsker_ineq) ∧
    (type_of% @PNP.MNSW98RoundEliminationCore.tvDist_le_sqrt_half_klDiv) ∧
    (type_of% @PNP.MNSW98RoundEliminationCore.weighted_sq_le) ∧
    (type_of% @PNP.MNSW98RoundEliminationCore.mnsw_round_elimination_joint_prefix_alice) ∧
    (type_of% @PNP.MNSW98AsymmetricCommCore.mnsw_richness_lemma_one_sided) ∧
    (type_of% @PNP.RandomizedQueryAndCommCore.minimax_randCC_iff_distCC) ∧
    (type_of% @hasZeroSidedCCCost_of_smp) ∧
    (type_of% @kk16_finite_marton_empty_or_card_lt) :=
  ⟨@PNP.MNSW98RoundEliminationCore.pinsker_ineq,
   @PNP.MNSW98RoundEliminationCore.tvDist_le_sqrt_half_klDiv,
   @PNP.MNSW98RoundEliminationCore.weighted_sq_le,
   @PNP.MNSW98RoundEliminationCore.mnsw_round_elimination_joint_prefix_alice,
   @PNP.MNSW98AsymmetricCommCore.mnsw_richness_lemma_one_sided,
   @PNP.RandomizedQueryAndCommCore.minimax_randCC_iff_distCC,
   @hasZeroSidedCCCost_of_smp,
   @kk16_finite_marton_empty_or_card_lt⟩

/-! ## Section 3: Clocked Binary-Machine (`Type 0`, `InBM_P`) Parameter Verifiers -/

/-- Clocked `Type 0` binary-word verifier for the `GapHammingPromise n L U` side condition
(`L < U ≤ n`) encoded as `bmTuple3 (encodeNatB L) (encodeNatB U) (encodeNatB n)`. -/
def kk16PromiseCheckW (pkt : Word) : Bool :=
  let wL := fstWord pkt
  let wU := fstWord (sndWord pkt)
  let wn := sndWord (sndWord pkt)
  isCanonNatB wL && isCanonNatB wU && isCanonNatB wn && ltNatB wL wU && !(ltNatB wn wU)

/-- Exact faithfulness of `kk16PromiseCheckW` to `GapHammingPromise n L U`. -/
theorem kk16PromiseCheckW_spec (L U n : Nat) :
    kk16PromiseCheckW (bmTuple3 (encodeNatB L) (encodeNatB U) (encodeNatB n)) = true ↔
      GapHammingPromise n L U := by
  dsimp only [kk16PromiseCheckW, GapHammingPromise]
  rw [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord,
    fstWord_pairWord, sndWord_pairWord]
  rw [isCanonNatB_encodeNatB, isCanonNatB_encodeNatB, isCanonNatB_encodeNatB]
  simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  rw [ltNatB_iff, ltNatB_iff, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
  omega

/-- `kk16PromiseCheckW` is computable in clocked polynomial time on `BinaryMachine` (`InBM_P`). -/
theorem kk16PromiseCheckW_inBM_P : InBM_P kk16PromiseCheckW := by
  refine inBM_P_of_corePolyTimeFn ?_
  have hwL := core_fst
  have hwU := core_fst_of core_snd
  have hwn := core_snd_of core_snd
  have hc1 := core_isCanonNatB_of hwL
  have hc2 := core_isCanonNatB_of hwU
  have hc3 := core_isCanonNatB_of hwn
  have hlt1 := core_ltNatB_of hwL hwU
  have hle := core_notW (core_ltNatB_of hwn hwU)
  exact core_andW (core_andW (core_andW (core_andW hc1 hc2) hc3) hlt1) hle

/-- Clocked `Type 0` binary-word verifier for the Step-2 Triangle Inequality Protocol regime
threshold `2 * tipC * L + 4 ≤ U` encoded as `bmTuple2 (encodeNatB L) (encodeNatB U)`. -/
def kk16TipCheckW (pkt : Word) : Bool :=
  let wL := fstWord pkt
  let wU := sndWord pkt
  let rhs := addNatB (mulNatB (encodeNatB (2 * tipC)) wL) (encodeNatB 4)
  isCanonNatB wL && isCanonNatB wU && !(ltNatB wU rhs)

/-- Exact faithfulness of `kk16TipCheckW` to the doubled threshold `2 * tipC * L + 4 ≤ U`. -/
theorem kk16TipCheckW_spec (L U : Nat) :
    kk16TipCheckW (bmTuple2 (encodeNatB L) (encodeNatB U)) = true ↔ 2 * tipC * L + 4 ≤ U := by
  dsimp only [kk16TipCheckW]
  rw [bmTuple2_eq_pairWord, fstWord_pairWord, sndWord_pairWord]
  rw [isCanonNatB_encodeNatB, isCanonNatB_encodeNatB]
  simp only [Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  rw [ltNatB_iff, (addNatB_spec _ _).2.1, (mulNatB_spec _ _).2.1,
    decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
  omega

/-- `kk16TipCheckW` is computable in clocked polynomial time on `BinaryMachine` (`InBM_P`). -/
theorem kk16TipCheckW_inBM_P : InBM_P kk16TipCheckW := by
  refine inBM_P_of_corePolyTimeFn ?_
  have hwL := core_fst
  have hwU := core_snd
  have hrhs := core_addNatB_of
    (core_mulNatB_of (core_const (encodeNatB (2 * tipC))) hwL)
    (core_const (encodeNatB 4))
  have hge := core_notW (core_ltNatB_of hwU hrhs)
  exact core_andW (core_andW (core_isCanonNatB_of hwL) (core_isCanonNatB_of hwU)) hge

/-- Concrete verification controls testing both `kk16PromiseCheckW` and `kk16TipCheckW` on
positive and negative binary-encoded Gap-Hamming instances via their exact `spec` theorems and
kernel `decide`. -/
theorem kk16_clocked_verifiers_decide_controls :
    kk16PromiseCheckW (bmTuple3 (encodeNatB 1) (encodeNatB 2) (encodeNatB 3)) = true ∧
      kk16PromiseCheckW (bmTuple3 (encodeNatB 3) (encodeNatB 2) (encodeNatB 3)) = false ∧
      kk16TipCheckW (bmTuple2 (encodeNatB 1) (encodeNatB (2 * tipC + 4))) = true ∧
      kk16TipCheckW (bmTuple2 (encodeNatB 1) (encodeNatB (2 * tipC + 3))) = false := by
  rw [kk16PromiseCheckW_spec, Bool.eq_false_iff, ne_eq, kk16PromiseCheckW_spec,
    kk16TipCheckW_spec, Bool.eq_false_iff, ne_eq, kk16TipCheckW_spec]
  dsimp only [GapHammingPromise]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## Section 4: Master Peano-Free Atlas & Isolated Peano-Conditional Grand Capstone -/

/-- Core KK16 synthesis bundling the tight `Θ̃(L^2 / U + 1)` one-sided SMP theorem, `Theorem 3`
diagonal-vs-far lower bound, `O(1)` vs `Ω(n)` separation, MNSW98 / Yao bridges, refutation
controls, and clocked `InBM_P` verifiers. -/
theorem kk16_tight_smp_atlas_core :
    (type_of% @kk16_tight_onesided_smp_theta_tilde) ∧
    (type_of% @kk16_theorem2_smp_upper_bound) ∧
    (type_of% @kk16_theorem3_ghd0U_lower_bound) ∧
    (type_of% @kk16_corollary4_ghdLU_lower_bound) ∧
    (type_of% @kk16_twosided_vs_onesided_smp_separation) ∧
    (type_of% @kk16_mnsw98_and_randomized_comm_bridges) ∧
    (type_of% @kk16_pz_m3_decide_control) ∧
    (type_of% @kk16_constants_and_l0_decide_controls) ∧
    (type_of% @kk16_refutation_controls_bundle) ∧
    InBM_P kk16PromiseCheckW ∧ (type_of% @kk16PromiseCheckW_spec) ∧
    InBM_P kk16TipCheckW ∧ (type_of% @kk16TipCheckW_spec) ∧
    (type_of% @kk16_clocked_verifiers_decide_controls) :=
  ⟨@kk16_tight_onesided_smp_theta_tilde,
   @kk16_theorem2_smp_upper_bound,
   @kk16_theorem3_ghd0U_lower_bound,
   @kk16_corollary4_ghdLU_lower_bound,
   kk16_twosided_vs_onesided_smp_separation,
   kk16_mnsw98_and_randomized_comm_bridges,
   kk16_pz_m3_decide_control,
   kk16_constants_and_l0_decide_controls,
   kk16_refutation_controls_bundle,
   kk16PromiseCheckW_inBM_P,
   kk16PromiseCheckW_spec,
   kk16TipCheckW_inBM_P,
   kk16TipCheckW_spec,
   kk16_clocked_verifiers_decide_controls⟩

/-- **Master Peano-Free KK16 One-Sided SMP Atlas (`kk16_peano_free_atlas`):**
combines `kk16_tight_smp_atlas_core` with
`PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence` with zero
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumptions. -/
theorem kk16_peano_free_atlas :
    (type_of% @kk16_tight_smp_atlas_core) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨kk16_tight_smp_atlas_core,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs `kk16_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and classical `PA`/`S¹₂` circuit-lower-bound provability completely neutral. -/
theorem kk16_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @kk16_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨kk16_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.KK16OneSidedSMPAtlas
