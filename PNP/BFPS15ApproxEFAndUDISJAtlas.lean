/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFPS15NestedPolyhedraFactorCore
import PNP.BFPS15HighErrorRazborovUDISJCore
import PNP.BFPS15CliqueAndSDPInapproxTheorem
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.LRSSDPExtendedFormulationLB
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.RW92DisjointnessToMatchingRedCore
import PNP.CCK10AugmentedIndexInfoCostCore
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Approximation Limits of Linear Programs Beyond Hierarchies (`BFPS15`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, pure `BinaryMachine`) for
Gábor Braun, Samuel Fiorini, Sebastian Pokutta, and David Steurer,
*"Approximation Limits of Linear Programs (Beyond Hierarchies)"* (*FOCS '12*, pp. 480–489,
`doi:10.1109/focs.2012.10`; *Math. Oper. Res.* 40(3):756–772, 2015,
`doi:10.1287/moor.2014.0694`; `arXiv:1204.0957v3`, `doi:10.48550/arXiv.1204.0957`):

1. **`BFPS15ApproxEFAndUDISJAtlasPackage` & `bfps15_approx_ef_and_udisj_grand_atlas` (Section 1):**
   unites the nested-polyhedra factorization theorem (`Theorem 1` via Farkas cone dichotomy plus
   explicit 2D counterexample `[BFPS15-E1]` and repaired bounded-`Q` sharp equality), approximate
   extended formulation factorization (`Theorem 2`), `CUT(n)` homogenization & covariance reduction
   (`Proposition 3`), Stirling-free high-error Razborov rectangle corruption (`Lemma 4` with
   repaired `+ O(log ℓ)` sign fix `[BFPS15-E3]` and `[BFPS15-P2-E3b]` `δ ≤ 0` guard), explicit
   nonnegative-rank lower bounds on shifted `UDISJ` (`Theorem 5`, parts `(i)` & `(ii)` plus
   concrete non-vacuity at `ρ = 1, ℓ = 900` and `ρ = 2, ℓ = 3600`), the hard pair `(COR(n), Q(n))`
   (`Theorem 6`), the repaired faithful `CLIQUE` encoding (`[BFPS15-E2, E2b]`, `Lemma 7`, and
   `Theorem 8`: `2 n²`-size `n`-approx EF vs. `2 ^ Ω(n ^ (2ε))` for `n^{1/2 - ε}`-approx EF),
   and the `(n + 1)`-dimensional spectrahedron separation (`Lemma 9`, `Theorem 10`).
2. **Live Repository Bridges (Section 2):**
   directly connects `BFPS15` to `PNP.ConicalJuntaAndNonnegRankCore` (Farkas cone dichotomy &
   nonnegative rank), `PNP.LRSSDPExtendedFormulationLB` (upgrading the `4 × 4` PSD-vs.-NN rank
   separation to an exponential asymptotic SDP-vs.-LP separation),
   `PNP.RothvossMatchingPolytopeEFLBCore` (exact & `(1 + ε)`-approximate matching EF lower bounds),
   `PNP.RW92DisjointnessToMatchingRedCore` (generalizing constant-error Razborov `DISJ` to
   high-error nonnegative product functions), and `PNP.CCK10AugmentedIndexInfoCostCore` (Pinsker
   and chain-rule foundations).
3. **Constructive `Type 0` Clocked `BinaryMachine`, `decide` Witnesses, & Peano-Free Barriers
   (Section 3):**
   clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` evaluators (`HeytingFPBinaryBridge`)
   for concrete `3`-bit `UDISJ` and `3`-vertex `CLIQUE` prototypes, kernel-checked `decide`
   witnesses covering `[BFPS15-E1..E3, E2b]`, and all four Peano-free classical barriers.
4. **Isolated Peano-Consistent Grand Capstone (Section 4):**
   the sole declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Scope & Neutrality

- **Scope fence:** All exponential lower bounds established here target linear-programming
  extended formulations (`xc(P, ρ Q)`) and nonnegative matrix factorizations (`rank₊`), together
  with the explicit LP-vs.-SDP spectrahedron separation (`Theorem 10`). Unconditional LP
  inapproximability holds independently of `P` vs. `NP`; no unrelativized separation of `P` from
  `NP` or general circuit lower bound is asserted or implied.
-/

set_option autoImplicit false

namespace PNP.BFPS15ApproxEFAndUDISJAtlas

open PNP.BFPS15NestedPolyhedraFactorCore
open PNP.BFPS15HighErrorRazborovUDISJCore
open PNP.BFPS15CliqueAndSDPInapproxTheorem

/-! ## Section 1: Unified `BFPS15` Package & Grand Atlas -/

/-- Complete formalized package of Braun–Fiorini–Pokutta–Steurer (*FOCS '12* / *MOR* '15 /
`arXiv:1204.0957v3`), uniting `Theorems 1–2`, `Proposition 3`, `Lemma 4`, `Theorem 5`,
`Theorem 6`, `Lemma 7`, `Theorem 8`, `Lemma 9`, `Theorem 10`, and all manuscript-errata
refutations and repairs `[BFPS15-E1, E2, E2b, E3, P2-E3b]`. -/
structure BFPS15ApproxEFAndUDISJAtlasPackage : Prop where
  hasNestedEF_mono_field : type_of% @hasNestedEF_mono
  rothvoss_polyhedralEF_bridge : type_of% @rothvoss_polyhedralEF_to_hasNonnegRank
  nonnegFactorization_iff_field : type_of% @nonnegFactorization_iff_hasNonnegRank
  theorem1_sandwich_field : type_of% @bfps15_theorem1_sandwich
  theorem1_zero_iff_field : type_of% @bfps15_theorem1_zero_iff_aff_subset
  theorem1_bounded_eq_field : type_of% @bfps15_theorem1_bounded_eq
  e1_unbounded_counterexample_field : type_of% @bfps15_e1_unbounded_counterexample
  slackMat_dilateOuter_field : type_of% @slackMat_dilateOuter
  isBoundedOuter_dilateOuter_field : type_of% @isBoundedOuter_dilateOuter
  theorem2_approx_ef_max_field : type_of% @bfps15_theorem2_approx_ef_max
  theorem2_approx_ef_min_field : type_of% @bfps15_theorem2_approx_ef_min
  prop3_homogenize_cut_field : type_of% @bfps15_prop3_homogenize_cut
  covInv_covFwd_field : type_of% @covInv_covFwd
  covFwd_corrVec_field : type_of% @covFwd_corrVec
  covInv_cutVec_field : type_of% @covInv_cutVec
  prop3_cutCone_to_corrCone_field : type_of% @bfps15_prop3_cutCone_to_corrCone
  prop3_cut_to_udisjSq_field : type_of% @bfps15_prop3_cut_approx_ef_yields_udisjSq_nonnegRank
  four_pow_central_binom_field : type_of% @four_pow_le_mul_central_binom
  logb2_central_binom_field : type_of% @logb2_central_binom_ge
  e3_integer_ln2_witness_field : type_of% @bfps15_e3_integer_ln2_witness
  e3_sixtyfour_ln2_lt_45_field : type_of% @bfps15_e3_sixtyfour_ln2_lt_45
  binary_pinsker_field : type_of% @one_sub_binaryEntropy_ge_sq_div_two_ln2
  entropy_subadditivity_field : type_of% @entropy2_bits_le_sum_binaryEntropy
  entropy_flatness_lb_field : type_of% @entropy2_ge_of_pointwise_le.{0}
  eq6_row_sum_field : type_of% @bfps15_eq6_row_sum
  eq8_9_row_avg_field : type_of% @bfps15_eq8_9_row_avg
  swapPart_involution_field : type_of% @swapPart_involution
  eq7_expect_B_field : type_of% @bfps15_eq7_expect_B
  eq10_expect_A_field : type_of% @bfps15_eq10_expect_A
  eq11_rect_diff_field : type_of% @bfps15_eq11_rect_diff
  lemma4_high_error_razborov_field : type_of% @bfps15_lemma4_high_error_razborov
  lemma4_rectangle_corruption_field : type_of% @bfps15_lemma4_rectangle_corruption
  udisjSqMat_one_ext_field : type_of% @udisjSqMat_is_one_extension
  boolDot_padSubset_field : type_of% @boolDot_padSubset
  theorem5_explicit_field : type_of% @bfps15_theorem5_explicit
  theorem5_part_i_field : type_of% @bfps15_theorem5_part_i
  theorem5_part_ii_field : type_of% @bfps15_theorem5_part_ii
  theorem5_nonvacuous_rho1_field : type_of% @bfps15_theorem5_nonvacuous_rho1_l900
  theorem5_nonvacuous_rho2_field : type_of% @bfps15_theorem5_nonvacuous_rho2_l3600
  prop3_explicit_field : type_of% @bfps15_prop3_max_cut_approx_ef_explicit
  prop3_exp_lb_field : type_of% @bfps15_prop3_max_cut_approx_ef_exp_lb
  hardConstraint_abs_le_one_field : type_of% @hardConstraintVec_abs_le_one
  vecDot_hardConstraint_corrVec_field : type_of% @vecDot_hardConstraint_corrVec
  cor_nested_hardOuterQ_field : type_of% @cor_nested_hardOuterQ
  slackMat_cor_dilateQ_field : type_of% @slackMat_cor_dilateHardOuterQ
  corHardSlackMat_isRhoExt_field : type_of% @corHardSlackMat_isRhoExtension
  theorem6_explicit_field : type_of% @bfps15_theorem6_hard_pair_explicit
  theorem6_part_i_field : type_of% @bfps15_theorem6_part_i
  theorem6_part_ii_field : type_of% @bfps15_theorem6_part_ii
  vecDot_cliqueWeight_corrVec_field : type_of% @vecDot_cliqueWeight_corrVec
  vecDot_cliqueWeight_le_field : type_of% @vecDot_cliqueWeight_le_cliqueNumber
  e2b_clique_maximizer_iff_field : type_of% @bfps15_e2b_clique_maximizer_iff
  e2_qall_allows_neg_offdiag_field : type_of% @bfps15_e2_qall_allows_neg_offdiag
  e2b_nonclique_maximizer_field : type_of% @bfps15_e2b_nonclique_maximizer_witness
  lemma7_qall_subset_hardQ_field : type_of% @bfps15_lemma7_qall_subset_hardOuterQ
  theorem8_clique_ub_field : type_of% @bfps15_theorem8_clique_n_approx_ub
  theorem8_clique_inapprox_field : type_of% @bfps15_theorem8_clique_inapprox
  matInner_Ta_Ub_field : type_of% @matInner_Ta_Ub
  lemma9_spectrahedron_field : type_of% @bfps15_lemma9_spectrahedron
  l1Neighborhood_subset_dilateQ_field : type_of% @l1Neighborhood_hardSpectrahedron_subset_dilateQ
  theorem10_explicit_field : type_of% @bfps15_theorem10_sdp_lp_inapprox_explicit
  theorem10_sdp_lp_inapprox_field : type_of% @bfps15_theorem10_sdp_lp_inapprox
  upgrades_lrssdp_4x4_to_exp_field : type_of% @bfps15_upgrades_lrssdp_4x4_to_exp

/-- Master witness of `BFPS15ApproxEFAndUDISJAtlasPackage` using standard Lean axioms only. -/
theorem bfps15_approx_ef_and_udisj_grand_atlas : BFPS15ApproxEFAndUDISJAtlasPackage :=
  ⟨@hasNestedEF_mono, @rothvoss_polyhedralEF_to_hasNonnegRank,
   @nonnegFactorization_iff_hasNonnegRank, @bfps15_theorem1_sandwich,
   @bfps15_theorem1_zero_iff_aff_subset, @bfps15_theorem1_bounded_eq,
   @bfps15_e1_unbounded_counterexample, @slackMat_dilateOuter, @isBoundedOuter_dilateOuter,
   @bfps15_theorem2_approx_ef_max, @bfps15_theorem2_approx_ef_min,
   @bfps15_prop3_homogenize_cut, @covInv_covFwd, @covFwd_corrVec, @covInv_cutVec,
   @bfps15_prop3_cutCone_to_corrCone, @bfps15_prop3_cut_approx_ef_yields_udisjSq_nonnegRank,
   @four_pow_le_mul_central_binom, @logb2_central_binom_ge, @bfps15_e3_integer_ln2_witness,
   @bfps15_e3_sixtyfour_ln2_lt_45, @one_sub_binaryEntropy_ge_sq_div_two_ln2,
   @entropy2_bits_le_sum_binaryEntropy, @entropy2_ge_of_pointwise_le.{0}, @bfps15_eq6_row_sum,
   @bfps15_eq8_9_row_avg, @swapPart_involution, @bfps15_eq7_expect_B, @bfps15_eq10_expect_A,
   @bfps15_eq11_rect_diff, @bfps15_lemma4_high_error_razborov,
   @bfps15_lemma4_rectangle_corruption, @udisjSqMat_is_one_extension, @boolDot_padSubset,
   @bfps15_theorem5_explicit, @bfps15_theorem5_part_i, @bfps15_theorem5_part_ii,
   @bfps15_theorem5_nonvacuous_rho1_l900, @bfps15_theorem5_nonvacuous_rho2_l3600,
   @bfps15_prop3_max_cut_approx_ef_explicit, @bfps15_prop3_max_cut_approx_ef_exp_lb,
   @hardConstraintVec_abs_le_one, @vecDot_hardConstraint_corrVec, @cor_nested_hardOuterQ,
   @slackMat_cor_dilateHardOuterQ, @corHardSlackMat_isRhoExtension,
   @bfps15_theorem6_hard_pair_explicit, @bfps15_theorem6_part_i, @bfps15_theorem6_part_ii,
   @vecDot_cliqueWeight_corrVec, @vecDot_cliqueWeight_le_cliqueNumber,
   @bfps15_e2b_clique_maximizer_iff, @bfps15_e2_qall_allows_neg_offdiag,
   @bfps15_e2b_nonclique_maximizer_witness, @bfps15_lemma7_qall_subset_hardOuterQ,
   @bfps15_theorem8_clique_n_approx_ub, @bfps15_theorem8_clique_inapprox, @matInner_Ta_Ub,
   @bfps15_lemma9_spectrahedron, @l1Neighborhood_hardSpectrahedron_subset_dilateQ,
   @bfps15_theorem10_sdp_lp_inapprox_explicit, @bfps15_theorem10_sdp_lp_inapprox,
   @bfps15_upgrades_lrssdp_4x4_to_exp⟩

/-! ## Section 2: Live Bridges to Nonnegative Rank, `LRSSDP`, `Rothvoss`, `RW92`, & `CCK10` -/

/-- **Live Repository Bridges (`bfps15_live_repository_bridges`):**
Directly links `BFPS15` to five live `PNP.*` foundations:
1. `PNP.ConicalJuntaAndNonnegRankCore` (`farkas_cone_dichotomy`, `hasNonnegRank_submatrix`,
   `nonnegRank_spec`, `matrix_rank_le_nonnegRank`);
2. `PNP.LRSSDPExtendedFormulationLB` (`outerProd_isPSD`, `sepMat4_psd_rank_two_vs_nn_rank_ge_four`,
   `cut_eq_corr_covariance`, `corr_eq_cut_anchored`);
3. `PNP.RothvossMatchingPolytopeEFLBCore` (`polyhedralEF_yields_nonnegMatFactor`,
   `braun_pokutta_sinha_approx_matching_ef_lb`, `matching_lp_ef_embeds_in_psd_ef`);
4. `PNP.RW92DisjointnessToMatchingRedCore` (`razborov_disj_linear`, `rw92_disj_le_two_kw`); and
5. `PNP.CCK10AugmentedIndexInfoCostCore` (`l1Dist_sq_le_two_ln2_mul_kl2`,
   `entropy2_chain_rule_bits`, `thm_2_3_ai_icost_tradeoff_pub`). -/
theorem bfps15_live_repository_bridges :
    type_of% @PNP.ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy ∧
    type_of% @PNP.ConicalJuntaAndNonnegRankCore.hasNonnegRank_submatrix ∧
    type_of% @PNP.ConicalJuntaAndNonnegRankCore.nonnegRank_spec ∧
    type_of% @PNP.ConicalJuntaAndNonnegRankCore.matrix_rank_le_nonnegRank ∧
    type_of% @PNP.LRSSDPExtendedFormulationLB.outerProd_isPSD ∧
    type_of% @PNP.LRSSDPExtendedFormulationLB.sepMat4_psd_rank_two_vs_nn_rank_ge_four ∧
    type_of% @PNP.LRSSDPExtendedFormulationLB.cut_eq_corr_covariance ∧
    type_of% @PNP.LRSSDPExtendedFormulationLB.corr_eq_cut_anchored ∧
    Nonempty (type_of% @PNP.RothvossMatchingPolytopeEFLBCore.polyhedralEF_yields_nonnegMatFactor) ∧
    type_of% @PNP.RothvossMatchingPolytopeEFLBCore.braun_pokutta_sinha_approx_matching_ef_lb ∧
    type_of% @PNP.RothvossMatchingPolytopeEFLBCore.matching_lp_ef_embeds_in_psd_ef ∧
    type_of% @PNP.RW92DisjointnessToMatchingRedCore.razborov_disj_linear ∧
    type_of% @PNP.RW92DisjointnessToMatchingRedCore.rw92_disj_le_two_kw ∧
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.l1Dist_sq_le_two_ln2_mul_kl2 ∧
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.entropy2_chain_rule_bits ∧
    type_of% @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_pub ∧
    type_of% @bfps15_theorem1_bounded_eq ∧
    type_of% @bfps15_lemma4_rectangle_corruption ∧
    type_of% @bfps15_theorem8_clique_inapprox ∧
    type_of% @bfps15_upgrades_lrssdp_4x4_to_exp :=
  ⟨@PNP.ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy,
   @PNP.ConicalJuntaAndNonnegRankCore.hasNonnegRank_submatrix,
   @PNP.ConicalJuntaAndNonnegRankCore.nonnegRank_spec,
   @PNP.ConicalJuntaAndNonnegRankCore.matrix_rank_le_nonnegRank,
   @PNP.LRSSDPExtendedFormulationLB.outerProd_isPSD,
   @PNP.LRSSDPExtendedFormulationLB.sepMat4_psd_rank_two_vs_nn_rank_ge_four,
   @PNP.LRSSDPExtendedFormulationLB.cut_eq_corr_covariance,
   @PNP.LRSSDPExtendedFormulationLB.corr_eq_cut_anchored,
   ⟨@PNP.RothvossMatchingPolytopeEFLBCore.polyhedralEF_yields_nonnegMatFactor⟩,
   @PNP.RothvossMatchingPolytopeEFLBCore.braun_pokutta_sinha_approx_matching_ef_lb,
   @PNP.RothvossMatchingPolytopeEFLBCore.matching_lp_ef_embeds_in_psd_ef,
   @PNP.RW92DisjointnessToMatchingRedCore.razborov_disj_linear,
   @PNP.RW92DisjointnessToMatchingRedCore.rw92_disj_le_two_kw,
   @PNP.CCK10AugmentedIndexInfoCostCore.l1Dist_sq_le_two_ln2_mul_kl2,
   @PNP.CCK10AugmentedIndexInfoCostCore.entropy2_chain_rule_bits,
   @PNP.CCK10AugmentedIndexInfoCostCore.thm_2_3_ai_icost_tradeoff_pub,
   @bfps15_theorem1_bounded_eq, @bfps15_lemma4_rectangle_corruption,
   @bfps15_theorem8_clique_inapprox, @bfps15_upgrades_lrssdp_4x4_to_exp⟩

/-! ## Section 3: `Type 0` Clocked `BinaryMachine`, `decide` Witnesses, & Peano-Free Barriers -/

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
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

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]; cases wordBitBool idx w <;> rfl

private def udisj3Leaf (acc : Nat) : Bool :=
  let a0 := (acc / 32) % 2
  let a1 := (acc / 16) % 2
  let a2 := (acc / 8) % 2
  let b0 := (acc / 4) % 2
  let b1 := (acc / 2) % 2
  let b2 := acc % 2
  decide (a0 * b0 + a1 * b1 + a2 * b2 == 0)

private def clique3Leaf (acc : Nat) : Bool :=
  let e01 := (acc / 32) % 2
  let e02 := (acc / 16) % 2
  let e12 := (acc / 8) % 2
  let b0 := (acc / 4) % 2
  let b1 := (acc / 2) % 2
  let b2 := acc % 2
  decide ((b0 * b1 == 0 || e01 == 1) && (b0 * b2 == 0 || e02 == 1) && (b1 * b2 == 0 || e12 == 1))

/-- Constructive `Type 0` Boolean decider on `6`-bit words `[a₀, a₁, a₂, b₀, b₁, b₂]` evaluating
`3`-bit disjointness `aᵀ b = 0` (the `n = 3, ℓ = 1` prototype of `UDISJ` / `Theorem 5`). -/
def bfps15Udisj3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval udisj3Leaf 0 6 0 w

/-- Constructive `Type 0` Boolean decider on `6`-bit words `[e₀₁, e₀₂, e₁₂, b₀, b₁, b₂]` deciding
whether `{i | b_i = 1}` is a clique of the `3`-vertex graph `(e₀₁, e₀₂, e₁₂)` (the `n = 3`
prototype of `CLIQUE` / `Theorem 8`). -/
def bfps15Clique3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval clique3Leaf 0 6 0 w

/-- Kernel-checked `decide` witnesses for `BFPS15`: concrete `Type 0` evaluations on
`bfps15Udisj3Word` and `bfps15Clique3Word`, exact integer checks certifying `[BFPS15-E3]`
(`1024 * 720 ^ 7 < 1957 ^ 7`, Stirling-free binomial bounds, and `Theorem 5` concrete non-vacuity
thresholds at `ρ = 1, ℓ = 900` and `ρ = 2, ℓ = 3600`), and all manuscript-errata refutations
`[BFPS15-E1, E2, E2b, E3]`. -/
theorem concrete_bfps15_witnesses :
    (bfps15Udisj3Word [true, false, false, false, true, false] = true ∧
      bfps15Udisj3Word [true, false, false, true, false, false] = false ∧
      bfps15Udisj3Word [true, true, false, true, true, false] = false ∧
      bfps15Udisj3Word [false, false, false, true, true, true] = true) ∧
    (bfps15Clique3Word [true, false, false, true, true, false] = true ∧
      bfps15Clique3Word [true, false, false, true, true, true] = false ∧
      bfps15Clique3Word [true, true, true, true, true, true] = true ∧
      bfps15Clique3Word [false, false, false, false, true, false] = true) ∧
    (1024 * 720 ^ 7 < 1957 ^ 7 ∧
      4 ^ 5 ≤ (2 * 5 + 1) * Nat.choose (2 * 5) 5 ∧
      145 * (4 * 1 * (2 * 900 + 1)) < 2 ^ 20 ∧
      18 * (4 * 2 * (2 * 3600 + 1)) < 2 ^ 20) ∧
    type_of% @bfps15_e1_unbounded_counterexample ∧
    type_of% @bfps15_e2_qall_allows_neg_offdiag ∧
    type_of% @bfps15_e2b_nonclique_maximizer_witness ∧
    type_of% @bfps15_e3_sixtyfour_ln2_lt_45 ∧
    type_of% @bfps15_theorem5_nonvacuous_rho1_l900 ∧
    type_of% @bfps15_theorem5_nonvacuous_rho2_l3600 :=
  ⟨by decide, by decide, by decide,
   @bfps15_e1_unbounded_counterexample, @bfps15_e2_qall_allows_neg_offdiag,
   @bfps15_e2b_nonclique_maximizer_witness, @bfps15_e3_sixtyfour_ln2_lt_45,
   @bfps15_theorem5_nonvacuous_rho1_l900, @bfps15_theorem5_nonvacuous_rho2_l3600⟩

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`bfps15Udisj3Word` and `bfps15Clique3Word` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem bfps15_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bfps15Udisj3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bfps15Udisj3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bfps15Udisj3Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bfps15Clique3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [bfps15Clique3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [bfps15Clique3Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bfps15Udisj3Word w]) :=
    core_bitTreeEval udisj3Leaf 0 6 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bfps15Clique3Word w]) :=
    core_bitTreeEval clique3Leaf 0 6 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `BFPS15` + Live Bridges + `Type 0` + Peano-Free 4-Barriers:**
Combines `BFPS15ApproxEFAndUDISJAtlasPackage`, `bfps15_live_repository_bridges`,
`concrete_bfps15_witnesses`, `bfps15_type0_words_clocked_polytime`, `HeytingFPBinaryBridge`,
`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
`HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bfps15_type0_and_peano_free_barriers_bridge :
    BFPS15ApproxEFAndUDISJAtlasPackage ∧
    type_of% @bfps15_live_repository_bridges ∧
    type_of% @concrete_bfps15_witnesses ∧
    type_of% @bfps15_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨bfps15_approx_ef_and_udisj_grand_atlas, bfps15_live_repository_bridges,
   concrete_bfps15_witnesses, bfps15_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`bfps15_grand_barrier_and_escape_capstone`):**
the **sole** theorem across the four `BFPS15` approximate extended-formulation modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`BFPS15ApproxEFAndUDISJAtlasPackage`, `bfps15_type0_and_peano_free_barriers_bridge`,
`hl25_grand_barrier_synthesis`, and `four_barrier_and_escape_route_synthesis`. -/
theorem bfps15_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BFPS15ApproxEFAndUDISJAtlasPackage ∧
    type_of% @bfps15_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bfps15_approx_ef_and_udisj_grand_atlas, bfps15_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BFPS15ApproxEFAndUDISJAtlas
