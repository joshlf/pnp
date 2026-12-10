/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LZ23SmoothCoverAndBlockMarkovCore
import PNP.LZ23FractionalCertificateIntegralityCore
import PNP.LZ23TalagrandAndSmallSensitiveBlockTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# LZ '23 Module 4: Bounded-Polynomial Fractional Certificates & Quantum Query Synthesis Atlas

This zero-Mathlib synthesis atlas completes our mechanization of Shachar Lovett and Jiapeng Zhang,
*"Fractional Certificates for Bounded Functions"*, *14th Innovations in Theoretical Computer
Science Conference (ITCS 2023)*, LIPIcs Vol. 251, Art. 84, pp. 84:1–84:13,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.84`, bridging all unconditional results across Modules
1–3 with the live `BBCMWQuantumQueryPolyCore` / `BBCMWBlockSensitivityDegreeCore` quantum query
polynomial method (`https://doi.org/10.1145/502090.502097`), the live
`DruckerMinimaxSymmetricDistCore` finite von Neumann minimax engine
(`https://doi.org/10.1137/130927115`), kernel-checked `decide` and errata witnesses, and the
repository's four complexity-theoretic barrier modules:

1. **Quantum Query Acceptance-Probability & Boolean-vs-Bounded Bridges (`Section 1`):**
   - Connects any `T`-query black-box quantum query algorithm `A : QueryAlgorithm n ι` and
     acceptance outcome set `S : Finset ι` (`deg(A.prob · S) ≤ 2T`, `A.prob x S ∈ [0, 1]`) directly
     to **`Lemma 14`** (`BS ≤ 8 T²`), **`Theorem 13`**
     (`FBS_ε = FC_ε ≤ 429981696 · T^8 · max(log_2 n, 1)^{16} / ε^4`), and **`Corollary 4`**
     (at least an `ε`-fraction of inputs admit an `ε`-sensitive block of size
     `O(T^{16} · max(log_2 n, 1)^{32} · ln(1 / ε) / ε^8)` whenever `Var ≥ 9ε`), alongside the
     Boolean-vs-bounded certificate complexity contrast (`bs(g) ≤ deg(g)²` vs `Example 9`
     `C_{1/2}(avgFn) = Ω(n)`, `FC_{1/2}(avgFn) ≤ 2`).
2. **Finite Minimax LP-Duality Bridge, Complete Errata Audit, & `decide` Witnesses (`Section 2`):**
   - Kernel-checked `decide` checkpoints (`lz23_numerical_and_errata_decide_witnesses`) and unified
     audit (`lz23_all_four_errata_and_minimax_audit`) covering `[LZ23-E1]` (`t = 3^{m+1}` vs `3^m`),
     `[LZ23-P2-E2]` (`n = 64, m = 6 ⇒ 3^7 = 2187 > 1296 = (log_2 64)^4` vs `t ≤ 3 max(log_2 n, 1)^4`),
     `[LZ23-E3]` (`|f(w) - f(w ⊕ z_i)| > ε` vs `≥ 2ε` & sharp ratio constant `6`), and `[LZ23-P2-E4]`
     (`FC_ε = 1 / pCover` & `S_ε = ∅ ⇒ FBS_ε = FC_ε = 0`).
3. **Peano-Free Master Package & Four-Barrier Fence (`Section 3`):**
   - `LZ23BoundedPolyFractionalCertPackage`, `lz23_four_barriers_peano_free`, and
     `lz23_peano_free_master_atlas` (100% free of Peano consistency hypotheses).
4. **Strictly Isolated Peano Capstone (`Section 4`):**
   - `lz23_peano_consistent_grand_barrier_capstone` is the **sole** declaration across all four
     LZ '23 modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.LZ23BoundedPolyFractionalCertAtlas

open Finset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal DegLe exactDeg approxDeg QueryAlgorithm)
open PNP.CriticalBlockSensitivityCore (flipBlock)
open PNP.BBCMWBlockSensitivityDegreeCore (bs bs_le_exactDeg_sq bs_le_five_approxDeg_sq
  abs_sum_block_diff_le)
open PNP.DruckerMinimaxSymmetricDistCore (finite_minimax)
open PNP.LZ23SmoothCoverAndBlockMarkovCore
open PNP.LZ23FractionalCertificateIntegralityCore
open PNP.LZ23TalagrandAndSmallSensitiveBlockTheorem

/-! ## Section 1: Quantum Query Acceptance-Probability & Boolean-vs-Bounded Bridges -/

section QuantumAndBooleanBridges

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every measurement acceptance probability `x ↦ A.prob x S` of a `T`-query black-box quantum
query algorithm is `[0, 1]`-bounded and computed by a real multilinear polynomial of degree at
most `2T` (bridging `BBCMWQuantumQueryPolyCore.QueryAlgorithm` into `LZ '23`). -/
theorem quantum_acceptProb_unitBounded_and_degLe (A : QueryAlgorithm n ι) (S : Finset ι) :
    IsUnitBounded (fun x => A.prob x S) ∧ DegLe ℝ (fun x => A.prob x S) (2 * A.T) :=
  ⟨fun x => ⟨A.prob_nonneg x S, A.prob_le_one x S⟩, A.prob_degLe S⟩

/-- **Quantum Acceptance-Probability Block Sensitivity (`BS(A.prob · S) ≤ 8 T²`):**
direct application of zero-black-box `Lemma 14` (`BS(f) ≤ 2 d²`) at `d = 2T`. -/
theorem quantum_acceptProb_totalBS_ub (A : QueryAlgorithm n ι) (S : Finset ι) :
    totalBS (fun x => A.prob x S) ≤ 8 * (A.T : ℝ) ^ 2 := by
  obtain ⟨hbnd, hdeg⟩ := quantum_acceptProb_unitBounded_and_degLe A S
  calc totalBS (fun x => A.prob x S)
      ≤ 2 * ((2 * A.T : ℕ) : ℝ) ^ 2 := lemma14_totalBS_le_two_deg_sq hbnd hdeg
    _ = 8 * (A.T : ℝ) ^ 2 := by push_cast; ring

/-- **Quantum Acceptance-Probability Fractional Certificate Bound (`Theorem 13` at `d = 2T`):**
for every `T`-query quantum query algorithm `A`, acceptance set `S`, and tolerance `ε > 0`,
`FBS_ε(A.prob · S) = FC_ε(A.prob · S) ≤ 429981696 · T^8 · max(log_2 n, 1)^{16} / ε^4`
(`429981696 = 1679616 · 2^8 = 144^4 = O(T^8 log^{16} n / ε^4)`). -/
theorem quantum_acceptProb_fcEps_ub (A : QueryAlgorithm n ι) (S : Finset ι) {ε : ℝ}
    (hε : 0 < ε) :
    fbsEps (fun x => A.prob x S) ε = fcEps (fun x => A.prob x S) ε ∧
      fcEps (fun x => A.prob x S) ε ≤
        429981696 * (A.T : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4 := by
  obtain ⟨hbnd, hdeg⟩ := quantum_acceptProb_unitBounded_and_degLe A S
  obtain ⟨hduality, hub⟩ := theorem13_bounded_poly_fcEps_ub hbnd hdeg hε
  refine ⟨hduality, ?_⟩
  calc fcEps (fun x => A.prob x S) ε
      ≤ 1679616 * ((2 * A.T : ℕ) : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4 := hub
    _ = 429981696 * (A.T : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4 := by
        push_cast; ring

/-- **Quantum Acceptance-Probability Small Sensitive Blocks (`Corollary 4` at `d = 2T`):**
for every `T`-query quantum query algorithm `A`, acceptance set `S`, and `ε > 0` with
`Var[A.prob · S] ≥ 9ε`, at least an `ε`-fraction of inputs `x ∈ {0, 1}^n` admit an `ε`-sensitive
block `B ⊆ [n]` of size at most
`⌈8 · (429981696 · T^8 · max(log_2 n, 1)^{16} / ε^4)² · ln(1 / ε)⌉₊`. -/
theorem quantum_acceptProb_small_sensitive_blocks (A : QueryAlgorithm n ι) (S : Finset ι)
    {ε : ℝ} (hε : 0 < ε) (hvar : 9 * ε ≤ cubeVar (fun x => A.prob x S)) :
    let r : ℕ := Nat.ceil
      (8 * (429981696 * (A.T : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4) ^ 2 *
        Real.log (1 / ε))
    ε * (2 : ℝ) ^ n ≤ ((smallSensPoints (fun x => A.prob x S) r ε).card : ℝ) := by
  obtain ⟨hbnd, hdeg⟩ := quantum_acceptProb_unitBounded_and_degLe A S
  dsimp only
  refine corollary4_low_deg_bounded_poly_small_sensitive_block hbnd hdeg hε hvar ?_
  have heq : 1679616 * ((2 * A.T : ℕ) : ℝ) ^ 8 = 429981696 * (A.T : ℝ) ^ 8 := by
    push_cast; ring
  rw [heq]
  exact Nat.le_ceil _

/-- **Boolean-vs-Bounded Polynomial Certificate Complexity Contrast:**
unifies on-disk Boolean block-sensitivity degree bounds (`bs(g) ≤ deg(g)²` and
`bs(g) ≤ 5 deg_{1/3}(g)²` from `BBCMWBlockSensitivityDegreeCore`) with `[0, 1]`-bounded
`Lemma 14` (`BS(f) ≤ 2 d²`), `Theorem 13` (`FC_ε(f) = O(d^8 log^{16} n / ε^4)`), and `Example 9`'s
separation (`C_{1/2}(avgFn (2m)) ≥ m + 1` vs `FC_{1/2}(avgFn (2m)) ≤ 2` at `d = 1`). -/
theorem boolean_vs_bounded_poly_certificate_contrast (g : Assignment n → Bool)
    {f : Assignment n → ℝ} {d m : ℕ} (hbnd : IsUnitBounded f) (hdeg : DegLe ℝ f d)
    (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (bs g ≤ exactDeg g ^ 2 ∧ bs g ≤ 5 * approxDeg g ^ 2) ∧
      (totalBS f ≤ 2 * (d : ℝ) ^ 2 ∧
        fcEps f ε ≤ 1679616 * (d : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4) ∧
      (m + 1 ≤ certEps (avgFn (2 * m)) (1 / 2) ∧ fcEps (avgFn (2 * m)) (1 / 2) ≤ 2) :=
  ⟨⟨bs_le_exactDeg_sq g, bs_le_five_approxDeg_sq g⟩,
   ⟨lemma14_totalBS_le_two_deg_sq hbnd hdeg, (theorem13_bounded_poly_fcEps_ub hbnd hdeg hε).2⟩,
   example9_avgFn_certEps_vs_fcEps_separation hm⟩

end QuantumAndBooleanBridges

/-! ## Section 2: Finite Minimax Duality Bridge, Complete Errata Audit, & `decide` Witnesses -/

section ErrataAndDecideWitnesses

/-- Kernel-checked `decide` witnesses verifying all arithmetic and combinatorial checkpoints across
`[LZ23-E1]`, `[LZ23-P2-E2]`, `[LZ23-E3]`, Theorem 15, Theorem 13, and finite block-flip algebra:
1. `[LZ23-E1]` & `[LZ23-P2-E2]` base-`4/3` vs base-`3` exponent inequality
   `3 * 3 ^ 4 = 243 < 256 = 4 ^ 4` (`3 < (4 / 3)^4`) and `n = 64, m = 6` counterexample arithmetic:
   `4 ^ 6 = 4096 ≤ 4374 = 6 * 3 ^ 6` (`(4 / 3)^6 ≤ 6 = log_2 64`),
   `(Nat.log 2 64) ^ 4 = 1296 < 2187 = 3 ^ (6 + 1)` (refuting `t = 3^{m+1} ≤ (log_2 n)^4`), and
   `3 ^ (6 + 1) = 2187 ≤ 3888 = 3 * (Nat.log 2 64) ^ 4` (confirming `t ≤ 3 max(log_2 n, 1)^4`);
2. `[LZ23-E3]`, Theorem 15, Theorem 13, and quantum `d = 2T` constant chain:
   `6 ^ 4 = 1296`, `1296 * 3 ^ 4 = 104976 = 18 ^ 4`, `104976 * 2 ^ 4 = 1679616 = 36 ^ 4`, and
   `1679616 * 2 ^ 8 = 429981696 = 144 ^ 4`;
3. Exhaustive involutive `flipBlock` and `diffSet` round-trip verification on `Assignment 3`. -/
theorem lz23_numerical_and_errata_decide_witnesses :
    (3 * 3 ^ 4 = 243 ∧ 4 ^ 4 = 256 ∧ 3 * 3 ^ 4 < 4 ^ 4) ∧
    (4 ^ 6 = 4096 ∧ 6 * 3 ^ 6 = 4374 ∧ 4 ^ 6 ≤ 6 * 3 ^ 6) ∧
    (Nat.log 2 64 = 6 ∧ (Nat.log 2 64) ^ 4 = 1296 ∧ 3 ^ (6 + 1) = 2187 ∧
      (Nat.log 2 64) ^ 4 < 3 ^ (6 + 1) ∧ 3 ^ (6 + 1) ≤ 3 * (Nat.log 2 64) ^ 4) ∧
    (6 ^ 4 = 1296 ∧ 1296 * 3 ^ 4 = 104976 ∧ 104976 = 18 ^ 4 ∧
      104976 * 2 ^ 4 = 1679616 ∧ 1679616 = 36 ^ 4 ∧
      1679616 * 2 ^ 8 = 429981696 ∧ 429981696 = 144 ^ 4) ∧
    (∀ (x y : Assignment 3), flipBlock x (diffSet x y) = y) ∧
    (∀ (x : Assignment 3) (B : Finset (Fin 3)), flipBlock (flipBlock x B) B = x) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Unified audit theorem bundling the zero-black-box anchor bridges
(`BBCMWBlockSensitivityDegreeCore.abs_sum_block_diff_le`,
`DruckerMinimaxSymmetricDistCore.finite_minimax`, `claim19_pSmooth_eq_pCover`, and
`lemma14_totalBS_le_two_deg_sq`) together with all four verified errata counterexample and guard
witnesses (`[LZ23-E1]`, `[LZ23-P2-E2]`, `[LZ23-E3]`, `[LZ23-P2-E4]`). -/
theorem lz23_all_four_errata_and_minimax_audit :
    (type_of% @abs_sum_block_diff_le) ∧
    (type_of% @finite_minimax.{0, 0}) ∧
    (type_of% @claim19_pSmooth_eq_pCover) ∧
    (type_of% @lemma14_totalBS_le_two_deg_sq) ∧
    (type_of% @lz23_e1_claim25_three_pow_m_counterexample) ∧
    (type_of% @lz23_p2_e2_n64_m6_log4_counterexample) ∧
    (type_of% @lz23_e3_two_eps_threshold_counterexample) ∧
    (type_of% @lz23_p2_e4_reciprocal_and_empty_guard_witness) :=
  ⟨@abs_sum_block_diff_le,
   @finite_minimax.{0, 0},
   @claim19_pSmooth_eq_pCover,
   @lemma14_totalBS_le_two_deg_sq,
   lz23_e1_claim25_three_pow_m_counterexample,
   lz23_p2_e2_n64_m6_log4_counterexample,
   lz23_e3_two_eps_threshold_counterexample,
   lz23_p2_e4_reciprocal_and_empty_guard_witness⟩

end ErrataAndDecideWitnesses

/-! ## Section 3: Peano-Free Four-Barrier Fence & Master LZ '23 Package -/

section PeanoFreeAtlas

/-- **Peano-Free Four-Barrier Fence (`lz23_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem lz23_four_barriers_peano_free :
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
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **LZ '23 Fractional Certificates for Bounded Functions** package uniting all core
unconditional theorems across Modules 1–4, the quantum query and Boolean-vs-bounded comparative
bridges, all four verified errata repairs and `decide` witnesses, and the Peano-free four-barrier
fence. -/
structure LZ23BoundedPolyFractionalCertPackage : Prop where
  -- Module 1: Claim 19 (`pSmooth = pCover`), Lemma 10 (`BS_ε ≤ FBS_ε = FC_ε ≤ C_ε`), Claim 12,
  -- Claims 20–22, Example 9 (`C_{1/2} = Ω(n)` vs `FC_ε ≤ 1/ε`), & Lemma 14 (`BS(f) ≤ 2 d²`).
  claim19Duality : type_of% @claim19_pSmooth_eq_pCover
  lemma10Chain : type_of% @lemma10_chain
  claim12TotalBs : type_of% @claim12_totalBS_ge_eps_mul_bsEps
  claim20LowerBound : type_of% @claim20_pSmooth_ge_inv_n
  claim21Conditioned : type_of% @claim21_prob_mem_le_div
  claim22PairwiseSmooth : type_of% @claim22_pairwiseInter_smooth
  lemma14BoundedBlockMarkov : type_of% @lemma14_totalBS_le_two_deg_sq
  example9Separation : type_of% @example9_avgFn_certEps_vs_fcEps_separation
  -- Module 2: Repaired Lemma 24, Repaired Claim 25, Repaired Lemma 23, Theorem 15, & Theorem 13.
  lemma24SharpRatio : type_of% @lemma24_fbs_three_eps_ratio_le_six
  claim25ScaleThreePow : type_of% @claim25_exists_scale_three_pow
  lemma23IntegralityAtScale : type_of% @lemma23_fbsEps_integrality_at_scale
  theorem15IntegralityGap : type_of% @theorem15_fbsEps_integrality_gap
  theorem13BoundedPolyFcUb : type_of% @theorem13_bounded_poly_fcEps_ub
  -- Module 3: Lemmas 28–29, self-contained Theorem 31 (Talagrand), Claim 30, Theorem 27, & Cor. 4.
  lemma28LinfVsFc : type_of% @lemma28_distInfConv_ge_inv_fcEps
  lemma29L2VsLinf : type_of% @lemma29_dist2Conv_ge_distInfConv_mul_sqrt
  theorem31Talagrand : type_of% @theorem31_talagrand_convex_distance
  claim30VarianceTail : type_of% @claim30_cubeVar_le_two_add
  theorem27SmallSensitiveBlocks : type_of% @theorem27_small_sensitive_blocks_of_fcEps
  corollary4LowDegSmallBlocks : type_of% @corollary4_low_deg_bounded_poly_small_sensitive_block
  corollary4CeilRadius : type_of% @corollary4_explicit_ceil_radius
  -- Module 4: Quantum query acceptance bridges, errata/minimax audit, `decide` witnesses, barriers.
  quantumFcBridge : type_of% @quantum_acceptProb_fcEps_ub.{0}
  quantumSmallBlockBridge : type_of% @quantum_acceptProb_small_sensitive_blocks.{0}
  booleanVsBoundedContrast : type_of% @boolean_vs_bounded_poly_certificate_contrast
  errataAndMinimaxAudit : type_of% @lz23_all_four_errata_and_minimax_audit
  numericalDecideWitnesses : type_of% @lz23_numerical_and_errata_decide_witnesses
  fourBarriersPeanoFree : type_of% @lz23_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`lz23_peano_free_master_atlas`):**
verified inhabitant of `LZ23BoundedPolyFractionalCertPackage` over standard Lean foundations with
zero Peano consistency assumptions. -/
theorem lz23_peano_free_master_atlas : LZ23BoundedPolyFractionalCertPackage where
  claim19Duality := @claim19_pSmooth_eq_pCover
  lemma10Chain := @lemma10_chain
  claim12TotalBs := @claim12_totalBS_ge_eps_mul_bsEps
  claim20LowerBound := @claim20_pSmooth_ge_inv_n
  claim21Conditioned := @claim21_prob_mem_le_div
  claim22PairwiseSmooth := @claim22_pairwiseInter_smooth
  lemma14BoundedBlockMarkov := @lemma14_totalBS_le_two_deg_sq
  example9Separation := @example9_avgFn_certEps_vs_fcEps_separation
  lemma24SharpRatio := @lemma24_fbs_three_eps_ratio_le_six
  claim25ScaleThreePow := @claim25_exists_scale_three_pow
  lemma23IntegralityAtScale := @lemma23_fbsEps_integrality_at_scale
  theorem15IntegralityGap := @theorem15_fbsEps_integrality_gap
  theorem13BoundedPolyFcUb := @theorem13_bounded_poly_fcEps_ub
  lemma28LinfVsFc := @lemma28_distInfConv_ge_inv_fcEps
  lemma29L2VsLinf := @lemma29_dist2Conv_ge_distInfConv_mul_sqrt
  theorem31Talagrand := @theorem31_talagrand_convex_distance
  claim30VarianceTail := @claim30_cubeVar_le_two_add
  theorem27SmallSensitiveBlocks := @theorem27_small_sensitive_blocks_of_fcEps
  corollary4LowDegSmallBlocks := @corollary4_low_deg_bounded_poly_small_sensitive_block
  corollary4CeilRadius := @corollary4_explicit_ceil_radius
  quantumFcBridge := @quantum_acceptProb_fcEps_ub.{0}
  quantumSmallBlockBridge := @quantum_acceptProb_small_sensitive_blocks.{0}
  booleanVsBoundedContrast := @boolean_vs_bounded_poly_certificate_contrast
  errataAndMinimaxAudit := lz23_all_four_errata_and_minimax_audit
  numericalDecideWitnesses := lz23_numerical_and_errata_decide_witnesses
  fourBarriersPeanoFree := lz23_four_barriers_peano_free

end PeanoFreeAtlas

/-! ## Section 4: Strictly Isolated Peano-Consistent Grand Barrier Capstone -/

/-- **Strictly Isolated Peano Capstone (`lz23_peano_consistent_grand_barrier_capstone`):**
the **sole** declaration across all four LZ '23 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem lz23_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    LZ23BoundedPolyFractionalCertPackage ∧
      (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨lz23_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.LZ23BoundedPolyFractionalCertAtlas
