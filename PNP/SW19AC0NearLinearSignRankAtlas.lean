/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SW19SmoothORDualCore
import PNP.SW19MassShiftingAndBoundedMPDualCore
import PNP.SW19CompressorAndEncodingCore
import PNP.SW19AC0ThresholdDegAmplificationTheorem
import PNP.SW19LocalSmoothnessWeightTransferCore
import PNP.SW19LocalSmoothnessAndSignRankCore
import PNP.SW19AC0SignRankAmplificationCore
import PNP.PatternMatrixMethodSherstovAtlas
import PNP.RS10AC0SignRankLowerBoundTheorem
import PNP.SherstovThresholdDegAndBHPDischarge
import PNP.BunThalerAC0ApproxDegreeLB
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Near-Optimal `AC⁰` Threshold Degree and Near-Linear Sign-Rank (Sherstov–Wu)

This atlas unifies the eight-module formalization of Alexander A. Sherstov and Pei Wu,
*"Near-Optimal Lower Bounds on the Threshold Degree and Sign-Rank of `AC⁰`"*, *Proceedings of the
51st Annual ACM SIGACT Symposium on Theory of Computing (STOC 2019)*, pp. 753–764,
`doi:10.1145/3313276.3316408` (journal version in *SIAM Journal on Computing* 52(2):367–436, 2023,
`doi:10.1137/20M1312459`), verified in Lean 4 using only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero direct `Mathlib` imports in this synthesis layer.

## Architecture

1. `PNP.SW19SmoothORDualCore`: multilinear polynomial orthogonality on finite integer grids
   (`HasOrthGe`, `HasOrthGeOn`), tensor-power difference telescoping (`hasOrthGe_tensorPow_sub`),
   dual block composition (`hasOrthGe_dualComposition`), Boolean-to-grid lifting
   (`hasOrthGeOn_liftBoolFun_iff`), and smooth bounded-weight `OR` dual witnesses (`sw19ORDual`).
2. `PNP.SW19MassShiftingAndBoundedMPDualCore`: discrete Razborov–Sherstov correctors
   (`rsCorrectorBool_spec`, `rsCorrectorNat_spec`), dominant-coordinate extraction
   (`dominantComponents_ext`), multi-neighborhood discrete mass-shifting
   (`multiNeighborhoodMassShift`, `multiNeighborhoodMassShift_conv`, Theorem 4.1), bounded `OR*`
   duals (`lemma43_dual`, Lemma 4.3), and the bounded integer Minsky–Papert dual polynomial
   (`boundedMPDual`, Theorem 4.4).
3. `PNP.SW19CompressorAndEncodingCore`: high-dual-distance `GF(2)` parity-check matrices
   (`exists_gf2_high_dual_dist_matrix`), `6ℓ`-bit block encoding (`sherstov_encoding_lemma`,
   `sherstov_encoding_tensor`), Sherstov–Wu's surjective `AND-OR-AND` weight-`< 2θ` input
   compressor (`sherstov_compressor`, Theorem 3.9), and layered monotone/negated `AC0Circuit`
   lowering (`LayeredCircuit.toAC0Circuit_spec`, `composeMonotoneAndOrAnd_spec`).
4. `PNP.SW19AC0ThresholdDegAmplificationTheorem`: convex Boolean approximate-degree composition
   (`theorem46_mpStar_composition`, `theorem47_boolean_composition_strong`,
   `theorem48_hardness_amplification`), arbitrary constant-depth monotone `AC⁰` threshold-degree
   lower bounds `Ω(n^{(k-1)/(k+1)} / polylog n)` (`sw19_theorem_4_9_ac0_threshold_deg`, Theorem 4.9),
   near-linear `Ω(n^{1 - ε})` `AC⁰` threshold degree (`sw19_theorem_1_1_ac0_near_linear_threshold_deg`,
   Theorem 1.1), `MP*_m` bounded-weight threshold degree (`sw19_theorem_4_11_mpStar_lb`,
   Theorem 4.11), and the `Ω(n^{2/3} / log^{1/3} n)` `SURJ` threshold-degree corollary
   (`sw19_corollary_4_12_surj_lb`, Corollary 4.12).
5. `PNP.SW19LocalSmoothnessWeightTransferCore`: product tail decay (`lemma36_product_tail_bound`,
   Lemma 3.6), `K`-local smoothness on `{0, …, θ}^n` (`IsLocallySmooth`, `InSmoothDistDelta`),
   local-smoothness weight-step and ball-complement bounds (`prop55_smooth_weight_step`,
   `prop56_smooth_ball_complement`), zero-tail spike/shift convolutions (`lemma58_smooth_spike`,
   `lemma59_zero_tail`, `cor511_zero_tail_conv`), global minimum smoothness transfer
   (`lemma512_global_min_smooth`, Lemma 5.12), and the locally smooth `MP*_m` dual theorem
   (`sw19_theorem_5_13_locally_smooth_mp_dual`, Theorem 5.13).
6. `PNP.SW19LocalSmoothnessAndSignRankCore`: explicit `12^{-(m+1)}`-smooth threshold duals for the
   Boolean Minsky–Papert `AND_m ∘ OR_{4m^2}` function (`sw19_theorem_5_1_mp_smooth_threshold_deg`,
   Theorem 5.1), smooth Boolean hardness amplification (`sw19_theorem_5_18_smooth_amplification`,
   `sw19_theorem_5_19_boolean_smooth_amplification`, Theorems 5.18–5.19), two-party `AC⁰`
   discrepancy and weakly unbounded-error `PP` communication lower bounds
   (`sw19_theorem_1_4_two_party_disc_pp`, Theorem 1.4), and `k'`-party number-on-forehead `AC⁰`
   discrepancy lower bounds (`sw19_nof_discrepancy_of_thresholdDeg`,
   `sw19_theorem_4_10_nof_ac0_discrepancy`, Theorem 4.10).
7. `PNP.SW19AC0SignRankAmplificationCore`: mixed-polarity layered `AC⁰` circuits
   (`MixedLayeredCircuit`), depth-`+3` and depth-`+2` compressor compositions
   (`composeMixedAndOrAnd_spec`, `composeMixedBottomAnd_spec`), depth-`+0` bottom-alternating
   `OR_{2t} ∘ AND_2` substitution (`composeOrAnd2_spec`), recursive smooth threshold-degree
   amplification (`sw19_corollary_5_21_mixed_step`, `sw19_corollary_5_21_monotone_step`,
   `sw19_theorem_5_22_depth_3k_smooth_threshold_deg`,
   `sw19_theorem_5_23_depth_3k_plus_1_smooth_threshold_deg`, Corollary 5.21 and Theorems 5.22–5.23),
   and pattern-matrix lifting via `sherstov_patternMatrix_smooth_signRank_and_pp_lb` yielding
   near-linear `exp(Ω(N^{1 - 1/(k+1)} / polylog N))` and `exp(Ω(N^{1 - 2/(2k+3)} / polylog N))`
   `AC⁰` sign-rank and `UPP` (`PrivComputesPP`) lower bounds
   (`sw19_theorem_5_24_depth_3k_signRank_upp`, `sw19_theorem_5_25_depth_3k_plus_1_signRank_upp`,
   `sw19_theorem_1_2_ac0_signRank`, `sw19_theorem_1_3_ac0_signRank`, `sw19_theorem_1_5_ac0_upp`).
8. `PNP.SW19AC0NearLinearSignRankAtlas` (this module): packages the complete theorem suite into
   `SW19AC0NearLinearSignRankAtlasPackage`, derives the polylog-free arbitrary-`ε` near-linear
   `exp(Ω(N^{1 - ε}))` sign-rank and `Ω(N^{1 - ε})` `UPP` corollary plus concrete depth-`4` and
   depth-`6` barrier-breaking instantiations, and bridges Peano-freely to the polynomial-method
   lineage (`doi:10.1137/080744037`, `doi:10.1137/080733644`, `doi:10.1137/15M1015704`) and the
   four complexity barriers (with one strictly isolated Peano-consistent final capstone).

## Honest Scope Notes

- **Unconditional standard-axioms core:** All theorems in Sections 1–3 of this atlas and all seven
  underlying `SW19*` modules depend solely on `{propext, Classical.choice, Quot.sound}`; only the
  single final capstone `sw19_grand_barrier_and_escape_capstone` in Section 4 carries
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to incorporate the proof-theoretic
  relativization clauses of `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
- **Circuit model:** Lower bounds target explicit polynomial-size `mod3`-free `AC0Circuit` families
  (unbounded fan-in `AND`/`OR` with input literals and negations), matching the standard Boolean
  `AC⁰` model of Sherstov–Wu (`doi:10.1145/3313276.3316408`, `doi:10.1137/20M1312459`).
- **Private-coin `UPP` (`PP^{cc}`):** Unbounded-error communication lower bounds are proved against
  `PrivRandProtocol` / `PrivComputesPP` (arbitrary finite private randomness spaces `SeedA`,
  `SeedB` with strict `> 1 / 2` point-wise agreement), matching Forster's sign-rank characterization
  via Paturi–Simon (`paturi_simon_signRank_le_two_pow_pp`).
-/

set_option autoImplicit false

namespace PNP.SW19AC0NearLinearSignRankAtlas

open PNP.AC0ParityLowerBound
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovDiscrepancyAndCommLB
open PNP.SW19SmoothORDualCore
open PNP.SW19MassShiftingAndBoundedMPDualCore
open PNP.SW19CompressorAndEncodingCore
open PNP.SW19AC0ThresholdDegAmplificationTheorem
open PNP.SW19LocalSmoothnessWeightTransferCore
open PNP.SW19LocalSmoothnessAndSignRankCore
open PNP.SW19AC0SignRankAmplificationCore

/-! ## Section 1: Master Sherstov–Wu Theorem Package & Unconditional Grand Atlas -/

/-- Master theorem bundle covering all seven core and amplification modules of Sherstov–Wu's
near-optimal `AC⁰` threshold-degree, discrepancy, NOF discrepancy, smooth threshold-degree,
near-linear sign-rank, and `UPP` formalization (`doi:10.1145/3313276.3316408`,
`doi:10.1137/20M1312459`). -/
structure SW19AC0NearLinearSignRankAtlasPackage : Prop where
  -- Coordinate-renaming invariance of grid polynomial orthogonality.
  orth_rename : type_of% @hasOrthGe_rename.{0, 0}
  -- Heterogeneous coordinatewise product orthogonality on integer grids.
  orth_vec_tensor : type_of% @hasOrthGe_vecTensor
  -- Tensor-power difference orthogonality (`d · D` degree amplification).
  orth_tensor_pow_sub : type_of% @hasOrthGe_tensorPow_sub.{0}
  -- Exact equivalence between Boolean Walsh orthogonality and `{0, 1}^n` grid orthogonality.
  orth_lift_bool_iff : type_of% @hasOrthGeOn_liftBoolFun_iff
  -- Dual block composition on integer grids.
  orth_dual_composition : type_of% @hasOrthGe_dualComposition.{0}
  -- Bounded-support smooth `OR` dual witness (`sw19ORDual`).
  smooth_or_dual : type_of% @sw19ORDual
  -- Boolean Razborov–Sherstov tail corrector (`Lemma 3.2`).
  rs_corrector_bool : type_of% @rsCorrectorBool_spec
  -- Integer-grid Razborov–Sherstov tail corrector.
  rs_corrector_nat : type_of% @rsCorrectorNat_spec
  -- Dominant-component subset extraction for real vectors.
  dominant_components : type_of% @dominantComponents_ext
  -- Multi-neighborhood discrete mass-shifting (`Theorem 4.1`).
  mass_shifting_thm_4_1 : type_of% @multiNeighborhoodMassShift
  -- Convolved multi-neighborhood discrete mass-shifting.
  mass_shifting_conv : type_of% @multiNeighborhoodMassShift_conv
  -- Bounded `OR*` dual family (`Lemma 4.3`).
  or_star_dual_lemma_4_3 : type_of% @lemma43_dual
  -- Bounded integer Minsky–Papert `MP*` dual polynomial (`Theorem 4.4`).
  bounded_mp_dual_thm_4_4 : type_of% @boundedMPDual
  -- High-dual-distance `GF(2)` parity-check matrix existence.
  gf2_high_dual_dist : type_of% @exists_gf2_high_dual_dist_matrix
  -- `6ℓ`-bit block encoding lemma with high dual distance.
  encoding_lemma : type_of% @sherstov_encoding_lemma
  -- Tensorized `θ`-block encoding degree preservation.
  encoding_tensor : type_of% @sherstov_encoding_tensor
  -- Surjective `AND-OR-AND` weight-`< 2θ` input compressor (`Theorem 3.9`).
  compressor_thm_3_9 : type_of% @sherstov_compressor
  -- Monotone/negated layered `AC⁰` circuit lowering specification.
  layered_to_ac0_spec : type_of% @LayeredCircuit.toAC0Circuit_spec
  -- Monotone bottom-`AND` compressor composition (`+2` depth).
  compose_monotone_and_or_and : type_of% @composeMonotoneAndOrAnd_spec
  -- Convex approximate-degree amplification under `MP*` composition (`Theorem 4.6`).
  mp_star_comp_thm_4_6 : type_of% @theorem46_mpStar_composition
  -- Boolean convex approximate-degree composition (`Theorem 4.7`).
  bool_comp_thm_4_7 : type_of% @theorem47_boolean_composition_strong
  -- Single-step Boolean threshold-degree amplification (`Theorem 4.8`).
  threshold_amp_thm_4_8 : type_of% @theorem48_hardness_amplification
  -- Depth-`k` monotone `AC⁰` threshold-degree lower bound (`Theorem 4.9`).
  ac0_threshold_deg_thm_4_9 : type_of% @sw19_theorem_4_9_ac0_threshold_deg
  -- Arbitrary near-linear `Ω(n^{1 - ε})` `AC⁰` threshold degree (`Theorem 1.1`).
  ac0_near_linear_threshold_thm_1_1 : type_of% @sw19_theorem_1_1_ac0_near_linear_threshold_deg
  -- Linear `Ω(m)` threshold degree of weight-bounded `MP*_m` (`Theorem 4.11`).
  mp_star_lb_thm_4_11 : type_of% @sw19_theorem_4_11_mpStar_lb
  -- `Ω(n^{2/3} / log^{1/3} n)` threshold degree of Surjectivity (`Corollary 4.12`).
  surj_lb_cor_4_12 : type_of% @sw19_corollary_4_12_surj_lb
  -- Product exponential tail bound (`Lemma 3.6`).
  product_tail_lemma_3_6 : type_of% @lemma36_product_tail_bound
  -- `K`-local smoothness single-step weight decay (`Proposition 5.5`).
  local_smooth_step_prop_5_5 : type_of% @prop55_smooth_weight_step
  -- `K`-local smoothness `ℓ₁`-ball complement bound (`Proposition 5.6`).
  local_smooth_ball_prop_5_6 : type_of% @prop56_smooth_ball_complement
  -- Zero-tail convolved corrector transfer (`Corollary 5.11`).
  zero_tail_conv_cor_5_11 : type_of% @cor511_zero_tail_conv.{0}
  -- Global minimum weight transfer from local smoothness (`Lemma 5.12`).
  global_min_smooth_lemma_5_12 : type_of% @lemma512_global_min_smooth
  -- Locally smooth bounded `MP*_m` dual witness (`Theorem 5.13`).
  locally_smooth_mp_thm_5_13 : type_of% @sw19_theorem_5_13_locally_smooth_mp_dual
  -- Explicit `12^{-(m+1)}`-smooth threshold dual for Boolean `MP` (`Theorem 5.1`).
  mp_smooth_threshold_thm_5_1 : type_of% @sw19_theorem_5_1_mp_smooth_threshold_deg
  -- Integer-domain smooth threshold-degree amplification (`Theorem 5.18`).
  smooth_amp_thm_5_18 : type_of% @sw19_theorem_5_18_smooth_amplification
  -- Boolean smooth threshold-degree amplification (`Theorem 5.19`).
  bool_smooth_amp_thm_5_19 : type_of% @sw19_theorem_5_19_boolean_smooth_amplification
  -- Two-party `AC⁰` discrepancy and weakly unbounded-error `PP` lower bound (`Theorem 1.4`).
  two_party_disc_pp_thm_1_4 : type_of% @sw19_theorem_1_4_two_party_disc_pp
  -- Number-on-forehead multiparty discrepancy from threshold degree.
  nof_disc_from_threshold : type_of% @sw19_nof_discrepancy_of_thresholdDeg
  -- `k'`-party NOF `AC⁰` discrepancy lower bound (`Theorem 4.10`).
  nof_ac0_disc_thm_4_10 : type_of% @sw19_theorem_4_10_nof_ac0_discrepancy
  -- Mixed-polarity layered `AC⁰` circuit lowering specification.
  mixed_to_ac0_spec : type_of% @MixedLayeredCircuit.toAC0Circuit_spec
  -- Mixed depth-`+3` compressor composition (`composeMixedAndOrAnd_spec`).
  compose_mixed_and_or_and : type_of% @composeMixedAndOrAnd_spec
  -- Monotone-to-mixed depth-`+2` bottom-`AND` composition (`composeMixedBottomAnd_spec`).
  compose_mixed_bottom_and : type_of% @composeMixedBottomAnd_spec
  -- Depth-preserving (`+0` depth) `OR_m ∘ AND_2` flattening (`composeOrAnd2_spec`).
  compose_or_and2_zero_depth : type_of% @composeOrAnd2_spec
  -- Recursive smooth threshold-degree step (`Corollary 5.21`, `+3` mixed depth).
  smooth_step_mixed_cor_5_21 : type_of% @sw19_corollary_5_21_mixed_step
  -- Recursive smooth threshold-degree step (`Corollary 5.21`, `+2` monotone bottom-`AND` depth).
  smooth_step_mono_cor_5_21 : type_of% @sw19_corollary_5_21_monotone_step
  -- Depth-`3k` `AC⁰` smooth threshold-degree hierarchy (`Theorem 5.22`).
  depth_3k_smooth_thm_5_22 : type_of% @sw19_theorem_5_22_depth_3k_smooth_threshold_deg
  -- Depth-`(3k + 1)` `AC⁰` smooth threshold-degree hierarchy (`Theorem 5.23`).
  depth_3k1_smooth_thm_5_23 : type_of% @sw19_theorem_5_23_depth_3k_plus_1_smooth_threshold_deg
  -- Depth-`3k` `AC⁰` near-linear sign-rank and `UPP` (`Theorem 5.24`).
  depth_3k_sign_rank_upp_thm_5_24 : type_of% @sw19_theorem_5_24_depth_3k_signRank_upp
  -- Depth-`(3k + 1)` `AC⁰` near-linear sign-rank and `UPP` (`Theorem 5.25`).
  depth_3k1_sign_rank_upp_thm_5_25 : type_of% @sw19_theorem_5_25_depth_3k_plus_1_signRank_upp
  -- Headline depth-`3k` `AC⁰` sign-rank theorem (`Theorem 1.2`).
  headline_sign_rank_thm_1_2 : type_of% @sw19_theorem_1_2_ac0_signRank
  -- Headline depth-`(3k + 1)` `AC⁰` sign-rank theorem (`Theorem 1.3`).
  headline_sign_rank_thm_1_3 : type_of% @sw19_theorem_1_3_ac0_signRank
  -- Headline `AC⁰` unbounded-error `UPP` communication theorem (`Theorem 1.5`).
  headline_upp_thm_1_5 : type_of% @sw19_theorem_1_5_ac0_upp

/-- **Grand Atlas (`sw19_ac0_near_linear_signRank_grand_atlas`):** Every theorem in
`SW19AC0NearLinearSignRankAtlasPackage` holds unconditionally from `{propext, Classical.choice,
Quot.sound}`. -/
theorem sw19_ac0_near_linear_signRank_grand_atlas : SW19AC0NearLinearSignRankAtlasPackage where
  orth_rename := @hasOrthGe_rename.{0, 0}
  orth_vec_tensor := @hasOrthGe_vecTensor
  orth_tensor_pow_sub := @hasOrthGe_tensorPow_sub.{0}
  orth_lift_bool_iff := @hasOrthGeOn_liftBoolFun_iff
  orth_dual_composition := @hasOrthGe_dualComposition.{0}
  smooth_or_dual := @sw19ORDual
  rs_corrector_bool := @rsCorrectorBool_spec
  rs_corrector_nat := @rsCorrectorNat_spec
  dominant_components := @dominantComponents_ext
  mass_shifting_thm_4_1 := @multiNeighborhoodMassShift
  mass_shifting_conv := @multiNeighborhoodMassShift_conv
  or_star_dual_lemma_4_3 := @lemma43_dual
  bounded_mp_dual_thm_4_4 := @boundedMPDual
  gf2_high_dual_dist := @exists_gf2_high_dual_dist_matrix
  encoding_lemma := @sherstov_encoding_lemma
  encoding_tensor := @sherstov_encoding_tensor
  compressor_thm_3_9 := @sherstov_compressor
  layered_to_ac0_spec := @LayeredCircuit.toAC0Circuit_spec
  compose_monotone_and_or_and := @composeMonotoneAndOrAnd_spec
  mp_star_comp_thm_4_6 := @theorem46_mpStar_composition
  bool_comp_thm_4_7 := @theorem47_boolean_composition_strong
  threshold_amp_thm_4_8 := @theorem48_hardness_amplification
  ac0_threshold_deg_thm_4_9 := @sw19_theorem_4_9_ac0_threshold_deg
  ac0_near_linear_threshold_thm_1_1 := @sw19_theorem_1_1_ac0_near_linear_threshold_deg
  mp_star_lb_thm_4_11 := @sw19_theorem_4_11_mpStar_lb
  surj_lb_cor_4_12 := @sw19_corollary_4_12_surj_lb
  product_tail_lemma_3_6 := @lemma36_product_tail_bound
  local_smooth_step_prop_5_5 := @prop55_smooth_weight_step
  local_smooth_ball_prop_5_6 := @prop56_smooth_ball_complement
  zero_tail_conv_cor_5_11 := @cor511_zero_tail_conv.{0}
  global_min_smooth_lemma_5_12 := @lemma512_global_min_smooth
  locally_smooth_mp_thm_5_13 := @sw19_theorem_5_13_locally_smooth_mp_dual
  mp_smooth_threshold_thm_5_1 := @sw19_theorem_5_1_mp_smooth_threshold_deg
  smooth_amp_thm_5_18 := @sw19_theorem_5_18_smooth_amplification
  bool_smooth_amp_thm_5_19 := @sw19_theorem_5_19_boolean_smooth_amplification
  two_party_disc_pp_thm_1_4 := @sw19_theorem_1_4_two_party_disc_pp
  nof_disc_from_threshold := @sw19_nof_discrepancy_of_thresholdDeg
  nof_ac0_disc_thm_4_10 := @sw19_theorem_4_10_nof_ac0_discrepancy
  mixed_to_ac0_spec := @MixedLayeredCircuit.toAC0Circuit_spec
  compose_mixed_and_or_and := @composeMixedAndOrAnd_spec
  compose_mixed_bottom_and := @composeMixedBottomAnd_spec
  compose_or_and2_zero_depth := @composeOrAnd2_spec
  smooth_step_mixed_cor_5_21 := @sw19_corollary_5_21_mixed_step
  smooth_step_mono_cor_5_21 := @sw19_corollary_5_21_monotone_step
  depth_3k_smooth_thm_5_22 := @sw19_theorem_5_22_depth_3k_smooth_threshold_deg
  depth_3k1_smooth_thm_5_23 := @sw19_theorem_5_23_depth_3k_plus_1_smooth_threshold_deg
  depth_3k_sign_rank_upp_thm_5_24 := @sw19_theorem_5_24_depth_3k_signRank_upp
  depth_3k1_sign_rank_upp_thm_5_25 := @sw19_theorem_5_25_depth_3k_plus_1_signRank_upp
  headline_sign_rank_thm_1_2 := @sw19_theorem_1_2_ac0_signRank
  headline_sign_rank_thm_1_3 := @sw19_theorem_1_3_ac0_signRank
  headline_upp_thm_1_5 := @sw19_theorem_1_5_ac0_upp


/-! ## Section 2: Barrier-Breaking Concrete Instantiations & Polylog-Free `N^{1 - ε}` Corollaries -/

/-- **Strict Monotonicity of the Sherstov–Wu Sign-Rank Exponents:**
Both the depth-`3k` sign-rank exponent `1 - 1 / (k + 1)` and the depth-`(3k + 1)` sign-rank
exponent `1 - 2 / (2k + 3)` strictly increase with `k`, and interleave strictly via
`1 - sw19SmoothAlpha3k k < 1 - sw19SmoothAlpha3k1 k < 1 - sw19SmoothAlpha3k (k + 1)`. -/
theorem sw19_signRank_exponent_strict_hierarchy (k : ℕ) :
    1 - sw19SmoothAlpha3k k < 1 - sw19SmoothAlpha3k1 k ∧
    1 - sw19SmoothAlpha3k1 k < 1 - sw19SmoothAlpha3k (k + 1) := by
  dsimp only [sw19SmoothAlpha3k, sw19SmoothAlpha3k1]
  have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((2 * k + 3 : ℕ) : ℝ) := by positivity
  have h3 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have hlt : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) < ((2 * k + 3 : ℕ) : ℝ) := by push_cast; linarith
    have hdiv : 2 / ((2 * k + 3 : ℕ) : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ h2 h1]; linarith
    linarith
  · have hlt : ((2 * k + 3 : ℕ) : ℝ) < (2 : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hdiv : 1 / ((k + 1 + 1 : ℕ) : ℝ) < 2 / ((2 * k + 3 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ h3 h2]; linarith
    linarith

/-- **Depth-`4` Sign-Rank & `UPP` Breaking the `exp(Ω(√N))` Barrier (`k = 1` of Theorem 1.3):**
Already at depth `4` (`= 3 · 1 + 1`), explicit polynomial-size `mod3`-free `AC0Circuit`s on `2 * N`
variables (`N ≥ 2`) achieve sign-rank `≥ exp(c · N^{3/5} / (1 + log N)^{1/5})` and `UPP`
communication complexity `≥ c · N^{3/5} / (1 + log N)^{1/5}`, strictly surpassing `1 / 2 < 3 / 5`. -/
theorem sw19_depth4_signRank_and_upp_breaks_sqrt_barrier :
    (1 : ℝ) / 2 < 3 / 5 ∧
    ∃ (c : ℝ) (E : ℕ), 0 < c ∧ 1 ≤ E ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 4 ∧ C.gates.length ≤ (2 * N + 2) ^ E ∧
          let F_N : (Fin N → Bool) → (Fin N → Bool) → Bool :=
            fun a b => C.eval (List.ofFn a ++ List.ofFn b)
          let T_N := (N : ℝ) ^ ((3 : ℝ) / 5) / (1 + Real.log (N : ℝ)) ^ ((1 : ℝ) / 5)
          (∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r → Real.exp (c * T_N) ≤ (r : ℝ)) ∧
          (∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
            PrivComputesPP P F_N → c * T_N ≤ (P.cost : ℝ)) := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨c, E, hc, hE, h525⟩ := sw19_theorem_5_25_depth_3k_plus_1_signRank_upp 1 le_rfl
  have ha : 1 - sw19SmoothAlpha3k1 1 = (3 : ℝ) / 5 := by dsimp only [sw19SmoothAlpha3k1]; norm_num
  have hb : sw19SmoothBeta3k1 1 = (1 : ℝ) / 5 := by dsimp only [sw19SmoothBeta3k1]; norm_num
  refine ⟨c, E, hc, hE, fun N hN => ?_⟩
  obtain ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr, hupp⟩ := h525 N hN
  rw [ha, hb] at hsr hupp
  exact ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr, hupp⟩

/-- **Depth-`6` Sign-Rank & `UPP` with `N^{2/3}` Exponent (`k = 2` of Theorem 1.2):**
At depth `6` (`= 3 · 2`), explicit polynomial-size `mod3`-free `AC0Circuit`s on `2 * N` variables
(`N ≥ 2`) achieve sign-rank `≥ exp(c · N^{2/3} / (1 + log N)^{1/3})` and `UPP` communication
complexity `≥ c · N^{2/3} / (1 + log N)^{1/3}`. -/
theorem sw19_depth6_signRank_and_upp_two_thirds :
    ∃ (c : ℝ) (E : ℕ), 0 < c ∧ 1 ≤ E ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ 6 ∧ C.gates.length ≤ (2 * N + 2) ^ E ∧
          let F_N : (Fin N → Bool) → (Fin N → Bool) → Bool :=
            fun a b => C.eval (List.ofFn a ++ List.ofFn b)
          let T_N := (N : ℝ) ^ ((2 : ℝ) / 3) / (1 + Real.log (N : ℝ)) ^ ((1 : ℝ) / 3)
          (∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r → Real.exp (c * T_N) ≤ (r : ℝ)) ∧
          (∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
            PrivComputesPP P F_N → c * T_N ≤ (P.cost : ℝ)) := by
  obtain ⟨c, E, hc, hE, h524⟩ := sw19_theorem_5_24_depth_3k_signRank_upp 2 (by decide)
  have ha : 1 - sw19SmoothAlpha3k 2 = (2 : ℝ) / 3 := by dsimp only [sw19SmoothAlpha3k]; norm_num
  have hb : sw19SmoothBeta3k 2 = (1 : ℝ) / 3 := by dsimp only [sw19SmoothBeta3k]; norm_num
  refine ⟨c, E, hc, hE, fun N hN => ?_⟩
  obtain ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr, hupp⟩ := h524 N hN
  rw [ha, hb] at hsr hupp
  exact ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr, hupp⟩

/-- **Depth-`4` Monotone `AC⁰` Threshold Degree Breaking the `Ω(√n)` Barrier (`k = 4` of Theorem 4.9):**
Explicit polynomial-size monotone depth-`≤ 4` `AC0Circuit`s on `n ≥ 2` variables achieve threshold
degree `Ω(n^{3/5} / (1 + log n)^{1/5})`, strictly exceeding `1 / 2 < 3 / 5`. -/
theorem sw19_depth4_monotone_threshold_deg_breaks_sqrt_barrier :
    (1 : ℝ) / 2 < 3 / 5 ∧
    ∃ (c : ℝ) (E : ℕ), 0 < c ∧ 1 ≤ E ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ C : AC0Circuit,
          C.varCount = n ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          (∀ g ∈ C.gates, ∀ i : ℕ, g ≠ AC0GateOp.neg i) ∧
          C.depth ≤ 4 ∧ C.gates.length ≤ (n + 2) ^ E ∧
          ∀ d : ℕ, ((d + 1 : ℕ) : ℝ) ≤
              c * (n : ℝ) ^ ((3 : ℝ) / 5) / (1 + Real.log (n : ℝ)) ^ ((1 : ℝ) / 5) →
            ¬ HasThresholdDegLe (sgnFn fun x : Fin n → Bool => C.eval (List.ofFn x)) d := by
  refine ⟨by norm_num, ?_⟩
  obtain ⟨c, E, _, hc, hE, _, h49⟩ := sw19_theorem_4_9_ac0_threshold_deg 4 (by decide)
  have hexp1 : (((4 - 1 : ℕ) : ℝ) / ((4 + 1 : ℕ) : ℝ)) = (3 : ℝ) / 5 := by norm_num
  have hexp2 : sw19PolylogExp 4 = (1 : ℝ) / 5 := by
    dsimp only [sw19PolylogExp, sw19PolylogNum]; norm_num
  refine ⟨c, E, hc, hE, fun n hn => ?_⟩
  obtain ⟨C, _, _, hvar, hwf, hnomod, hmon, hdep, hsz, _, hdeg⟩ := h49 n hn
  rw [hexp1, hexp2] at hdeg
  exact ⟨C, hvar, hwf, hnomod, hmon, hdep, hsz, hdeg⟩

/-- **Arbitrary Near-Linear `exp(Ω(N^{1 - ε}))` Sign-Rank and `Ω(N^{1 - ε})` `UPP` in `AC⁰`:**
For every `ε ∈ (0, 1)`, choosing `k = ⌈1 / ε⌉` yields explicit polynomial-size `mod3`-free
`AC0Circuit`s of constant depth `≤ 3 * k` on `2 * N` variables (`N ≥ 2`) whose sign-rank is at
least `exp(c_ε · N^{1 - ε})` and whose `UPP` (`PrivComputesPP`) communication complexity is at
least `c_ε · N^{1 - ε}`, absorbing the polylogarithmic denominator uniformly for all `N ≥ 2`. -/
theorem sw19_ac0_arbitrary_near_linear_signRank_and_upp {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    ∃ (d_ε E_ε : ℕ) (c_ε : ℝ), 1 ≤ d_ε ∧ 1 ≤ E_ε ∧ 0 < c_ε ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ C : AC0Circuit,
          C.varCount = 2 * N ∧ C.WellFormed ∧
          (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
          C.depth ≤ d_ε ∧ C.gates.length ≤ (2 * N + 2) ^ E_ε ∧
          let F_N : (Fin N → Bool) → (Fin N → Bool) → Bool :=
            fun a b => C.eval (List.ofFn a ++ List.ofFn b)
          (∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r →
            Real.exp (c_ε * (N : ℝ) ^ (1 - ε)) ≤ (r : ℝ)) ∧
          (∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
            PrivComputesPP P F_N → c_ε * (N : ℝ) ^ (1 - ε) ≤ (P.cost : ℝ)) := by
  let k : ℕ := max 1 (Nat.ceil (1 / ε))
  have hk1 : 1 ≤ k := le_max_left _ _
  obtain ⟨c_k, E_k, hck0, hEk1, h524⟩ := sw19_theorem_5_24_depth_3k_signRank_upp k hk1
  have hk_ge : 1 / ε ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hk1_gt : 1 / ε < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hα_lt : sw19SmoothAlpha3k k < ε := by
    dsimp only [sw19SmoothAlpha3k]
    have h1 : (1 : ℝ) < ε * ((k + 1 : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hε0).mp hk1_gt; linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  let δ : ℝ := (1 - sw19SmoothAlpha3k k) - (1 - ε)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let B : ℕ := Nat.ceil (sw19SmoothBeta3k k) + 1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by dsimp only [B]; positivity
  let δ₀ : ℝ := δ / (B : ℝ)
  have hδ0_pos : 0 < δ₀ := div_pos hδ_pos hB_pos
  let K : ℝ := (1 + 1 / δ₀) ^ B
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let c_ε : ℝ := c_k / K
  refine ⟨3 * k, E_k, c_ε, by omega, hEk1, div_pos hck0 hK_pos, fun N hN2 => ?_⟩
  obtain ⟨C, hvar, hwf, hnomod, hdep, hsz, hsr, hupp⟩ := h524 N hN2
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hLN_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN_ge1]
  have hlog_bd : 1 + Real.log (N : ℝ) ≤ (1 + 1 / δ₀) * (N : ℝ) ^ δ₀ := by
    have h1 : δ₀ * Real.log (N : ℝ) ≤ (N : ℝ) ^ δ₀ := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos δ₀)
      rw [Real.log_rpow hN_pos] at this; linarith
    have h2 : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ₀ / δ₀ := (le_div_iff₀' hδ0_pos).mpr h1
    have h3 : 1 ≤ (N : ℝ) ^ δ₀ := Real.one_le_rpow hN_ge1 hδ0_pos.le
    calc 1 + Real.log (N : ℝ) ≤ (N : ℝ) ^ δ₀ + (N : ℝ) ^ δ₀ / δ₀ := by linarith
      _ = (1 + 1 / δ₀) * (N : ℝ) ^ δ₀ := by ring
  have hden_le : (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k k) ≤ K * (N : ℝ) ^ δ := by
    have hB_exp : sw19SmoothBeta3k k ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [B]; exact_mod_cast Nat.le_succ _)
    calc (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k k)
        ≤ (1 + Real.log (N : ℝ)) ^ (B : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hLN_ge1 hB_exp
      _ = (1 + Real.log (N : ℝ)) ^ B := Real.rpow_natCast _ B
      _ ≤ ((1 + 1 / δ₀) * (N : ℝ) ^ δ₀) ^ B := pow_le_pow_left₀ (by linarith) hlog_bd B
      _ = K * ((N : ℝ) ^ δ₀) ^ B := mul_pow _ _ B
      _ = K * (N : ℝ) ^ δ := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ δ₀) B, ← Real.rpow_mul hN_pos.le]
          dsimp only [δ₀]; rw [div_mul_cancel₀ _ hB_pos.ne']
  have hT_ge : c_ε * (N : ℝ) ^ (1 - ε) ≤
      c_k * ((N : ℝ) ^ (1 - sw19SmoothAlpha3k k) /
        (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k k)) := by
    have hsplit : (N : ℝ) ^ (1 - sw19SmoothAlpha3k k) = (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ δ := by
      rw [← Real.rpow_add hN_pos]; congr 1; dsimp only [δ]; ring
    rw [hsplit, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    calc c_ε * (N : ℝ) ^ (1 - ε) * (1 + Real.log (N : ℝ)) ^ (sw19SmoothBeta3k k)
        ≤ (c_k / K) * (N : ℝ) ^ (1 - ε) * (K * (N : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left hden_le (by dsimp only [c_ε]; positivity)
      _ = c_k * ((N : ℝ) ^ (1 - ε) * (N : ℝ) ^ δ) := by
          field_simp [hK_pos.ne']
  refine ⟨C, hvar, hwf, hnomod, hdep, hsz,
    fun r hr => (Real.exp_le_exp.mpr hT_ge).trans (hsr r hr),
    fun P hP => hT_ge.trans (hupp P hP)⟩


/-! ## Section 3: Peano-Free Polynomial-Method Lineage & Four-Barrier Bridges -/

/-- **Four-Generation `AC⁰` Polynomial-Method Lineage Bridge (Peano-Free):**
Connects Sherstov–Wu's arbitrary-depth near-linear threshold-degree, discrepancy, NOF discrepancy,
sign-rank, and `UPP` suite (`doi:10.1145/3313276.3316408`, `doi:10.1137/20M1312459`) with:
1. Razborov–Sherstov's depth-`3` `exp(Ω(n^{1/3}))` `AC⁰` sign-rank and `AC⁰ ⊈ UPP^{polylog}`
   separation (`doi:10.1137/080744037`);
2. Sherstov's Pattern Matrix Method grand atlas (`doi:10.1137/080733644`);
3. Bun–Thaler's `AND_m ∘ OR_n` approximate-degree dual block composition and Sherstov's
   threshold-degree break past Minsky–Papert (`doi:10.1137/15M1015704`). -/
theorem sw19_polynomial_method_lineage_bridge :
    SW19AC0NearLinearSignRankAtlasPackage ∧
    type_of% @sw19_ac0_arbitrary_near_linear_signRank_and_upp ∧
    type_of% @PNP.PatternMatrixMethodSherstovAtlas.pattern_matrix_method_sherstov_grand_atlas ∧
    type_of% @PNP.RS10AC0SignRankLowerBoundTheorem.rs10_theorem_1_1_ac0_signRank_lb ∧
    type_of% @PNP.RS10AC0SignRankLowerBoundTheorem.rs10_ac0_not_in_polylog_upp ∧
    type_of% @PNP.SherstovThresholdDegAndBHPDischarge.sherstov18_breaks_minsky_papert ∧
    type_of% @PNP.BunThalerAC0ApproxDegreeLB.bun_thaler_and_or_approxDeg_lb ∧
    type_of% @PNP.BunThalerAC0ApproxDegreeLB.bun_thaler_and_or_parity_lb :=
  ⟨sw19_ac0_near_linear_signRank_grand_atlas,
    @sw19_ac0_arbitrary_near_linear_signRank_and_upp,
    @PNP.PatternMatrixMethodSherstovAtlas.pattern_matrix_method_sherstov_grand_atlas,
    @PNP.RS10AC0SignRankLowerBoundTheorem.rs10_theorem_1_1_ac0_signRank_lb,
    @PNP.RS10AC0SignRankLowerBoundTheorem.rs10_ac0_not_in_polylog_upp,
    @PNP.SherstovThresholdDegAndBHPDischarge.sherstov18_breaks_minsky_papert,
    @PNP.BunThalerAC0ApproxDegreeLB.bun_thaler_and_or_approxDeg_lb,
    @PNP.BunThalerAC0ApproxDegreeLB.bun_thaler_and_or_parity_lb⟩

/-- **Peano-Free Complexity-Barriers & Bounded-Arithmetic Bridge:**
Situates Sherstov–Wu's constructive `AC⁰` sign-rank and threshold-degree lower bounds alongside
the four Peano-free complexity barriers and bounded-arithmetic unprovability theorems:
1. Razborov–Rudich Natural Proofs (`razborov_rudich_natural_proofs_barrier`,
   `firstHardTable_useful_yet_anti_large`): `AC⁰` has no `AC⁰`-computable PRF ensemble,
   explaining why large/constructive dual-polynomial sign-rank witnesses succeed on `AC⁰` while
   hitting the PRF wall at `TC⁰`;
2. Aaronson–Wigderson Algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`);
3. Indirect-Diagonalization Time-Space Ceiling (`compileTableauWord_quartic_lower_bound`,
   `indirect_diag_ceiling_barrier`);
4. Williams' Algorithmic SAT-to-Circuit Bridge (`williams_faster_sat_implies_circuit_lower_bound`),
   Pich's `V⁰` / `VTC⁰` / `VNC¹` witnessing & refutation-resistance unprovability
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`), and choice-free constructive separations
   (`unconditional_constructive_separations_choice_free`). -/
theorem sw19_peano_free_four_barriers_and_bounded_arith_bridge :
    SW19AC0NearLinearSignRankAtlasPackage ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨sw19_ac0_near_linear_signRank_grand_atlas,
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
    @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
    @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
    @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
    @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
    @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
    @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩


/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`sw19_grand_barrier_and_escape_capstone`):**
Combines the unconditional Sherstov–Wu near-linear `AC⁰` threshold-degree, sign-rank, and `UPP`
grand atlas (`sw19_ac0_near_linear_signRank_grand_atlas` and
`sw19_ac0_arbitrary_near_linear_signRank_and_upp`) with the repository's four-barrier and
escape-route synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem sw19_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    SW19AC0NearLinearSignRankAtlasPackage ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ (d_ε E_ε : ℕ) (c_ε : ℝ), 1 ≤ d_ε ∧ 1 ≤ E_ε ∧ 0 < c_ε ∧
        ∀ N : ℕ, 2 ≤ N →
          ∃ C : AC0Circuit,
            C.varCount = 2 * N ∧ C.WellFormed ∧
            (∀ g ∈ C.gates, ∀ srcs : List ℕ, g ≠ AC0GateOp.mod3 srcs) ∧
            C.depth ≤ d_ε ∧ C.gates.length ≤ (2 * N + 2) ^ E_ε ∧
            let F_N : (Fin N → Bool) → (Fin N → Bool) → Bool :=
              fun a b => C.eval (List.ofFn a ++ List.ofFn b)
            (∀ r : ℕ, HasSignRankLe (fun a b => sgn (F_N a b)) r →
              Real.exp (c_ε * (N : ℝ) ^ (1 - ε)) ≤ (r : ℝ)) ∧
            (∀ P : PrivRandProtocol (Fin N → Bool) (Fin N → Bool) Bool,
              PrivComputesPP P F_N → c_ε * (N : ℝ) ^ (1 - ε) ≤ (P.cost : ℝ))) ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨sw19_ac0_near_linear_signRank_grand_atlas,
    fun hε0 hε1 => sw19_ac0_arbitrary_near_linear_signRank_and_upp hε0 hε1,
    @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SW19AC0NearLinearSignRankAtlas
