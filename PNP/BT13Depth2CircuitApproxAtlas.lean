/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BT13SpecialSubcubeDNFApproxCore
import PNP.BT13HammingCoverUnatePTFCore
import PNP.BT13EntropyRandomAndParityDNFBounds
import PNP.Boppana97AverageSensitivityCore
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.BFT97SixHypothesesAndSauerCore
import PNP.BFT97SharpnessAndWitnessTheorem
import PNP.KOS04PeresHalfspaceNoiseCore
import PNP.KOS04IntersectionSpectralTailCore
import PNP.KOS04HalfspaceLearningAndPTFTheorem
import PNP.Marton79BroadcastInnerOuterCore
import PNP.IndexCodingConfusionAndMinrankGapCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.HalfspaceIntersectionsKOS04Atlas
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Approximating Boolean Functions with Depth-2 Circuits (`TR13-051`)

This unified atlas packages the complete zero-black-box formalization of Eric Blais and
Li-Yang Tan, *"Approximating Boolean functions with depth-2 circuits"*, *ECCC* TR13-051
(`https://eccc.weizmann.ac.il/report/2013/051/`), *CCC '13*
(`https://doi.org/10.1109/ccc.2013.17`), and *SIAM J. Comput.* 44(5), 2015
(`https://doi.org/10.1137/14097402x`), imports zero `Mathlib` modules directly (`PNP.*` only),
bridges the formalization to upstream foundations (`Boppana97`, `BFT97`, `Marton79`, `KOS04`,
`ThresholdAndNaturalProofsFrontier`, `HalfspaceIntersectionsKOS04Atlas`) and constructive `Type 0`
clocked `BinaryMachine` deciders with kernel-checked `decide` witnesses, preserves Peano-free
barriers, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
the single final capstone theorem.

## Four-Section Architecture

1. **Section 1 — Unified `TR13-051` Theorem Atlas (`BT13Depth2ApproxPackage`):**
   - **Universal upper bounds & subcube/Hamming covers (`§§3–4`):**
     `lem_specialBlock_disjoint`, `lem_specialBlock_card`, `lem_card_specialSubcube`,
     `lem_specialSubcube_inter_unique`, `lem_chernoff_bernoulli_double_mean_le`,
     `thm_1_universal_dnf_size_of_params`, repaired `[BT13-E1]`
     `thm_1_universal_dnf_size_repaired` (`q = min(ε/2, (2 d ln(4/ε)/n)^(1/2^d))`, Chernoff `/6`,
     large-`n` guard `d ≥ 1`), `thm_1_universal_dnf_size_exists_N0`,
     `thm_1_n1000_eps_quarter_repair`, `lem_4_5_surface_to_volume*`,
     `lem_4_1_hamming_ball_cover`, `prop_4_2_ball_dnf`, `cor_4_3_ball_unate`, repaired `[BT13-E2]`
     `prop_4_4_ball_ptf_repaired` (`θ = n - d + 1/(4 C(n,d))`), `thm_2_universal_dnf_width*`,
     `thm_3_universal_unate_*`, `thm_4_universal_ptf_*`, and inline `[Cho61]` counting
     `cho61_ptf_count_le`.
   - **Random-function entropy lower bounds (`§5`):**
     `thm_15_random_fn_inapprox`, `thm_5_random_dnf_size_lb`, and
     `thm_16_random_ptf_intersection_lb`.
   - **Parity DNF upper/lower bounds & repaired `[BT13-E3]` (`§6`):**
     `lem_6_1_even_dnf`, repaired `[BT13-E3]` `thm_6_parity_dnf_approx_repaired` (`2ε = 2^(-k)`
     and `2^k ∣ n`), `thm_6_non_dyadic_n12_witness`, `thm_6_gf2_sparse_poly_approx_clause_basis`,
     `thm_6_ip2_remark_counterexample`, `lem_6_2_influence_close_parity`,
     `thm_17_amano_dnf_width_influence`, `thm_7_parity_dnf_width_lb`,
     `thm_18_entropy_dnf_influence`, `thm_8_parity_dnf_size_lb_first`, and
     `thm_8_parity_dnf_size_lb_second`.
   - **Halfspace & unate intersection parity lower bounds & repaired `[BT13-E4]` (`§7`):**
     `thm_9_parity_halfspaces_conditional`, `lem_7_1_unate_intersection_lb`,
     `thm_10_parity_unate_intersection_exact`, repaired `[BT13-E4]`
     `thm_10_parity_unate_intersection_lb_repaired` (`ε = 1/16 - γ`), `ltfGate_isUnate`, and
     `thm_10_ltfGate_intersection_parity_lb`.
2. **Section 2 — Literature Bridges (`Boppana97`, `BFT97`, `Marton79`, `KOS04`):**
   - `bt13_boppana97_dnf_influence_bridge`, `bt13_bft97_sauer_shelah_cho61_bridge`,
     `bt13_marton79_entropy_and_binaryEntropy_bridge`, and
     `bt13_kos04_threshold_and_unate_contrast_bridge`.
3. **Section 3 — Constructive `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Barriers:**
   - Clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders (`parity4BitWord`,
     `parity4ApproxDNFWord`, `ltf4MajBitWord`) verified via `decide` against `parityBool 4`,
     the width-`2` size-`4` dyadic (`k = 1, m = 2`) DNF `parity4ApproxDNF` (one-sided error,
     exact `4/16 = 1/4` disagreements), `sauerBound 4 3 = 11`, and `LTFGate 4`.
   - Packages Peano-free four-barrier bounds without `Peano` consistency.
4. **Section 4 — Isolated Peano-Consistent Capstone (`bt13_grand_barrier_and_escape_capstone`):**
   - The **sole** theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.BT13Depth2CircuitApproxAtlas

/-! ## Section 1: Unified `TR13-051` Package & Atlas Capstone -/

/-- Complete formalized package of Blais–Tan `TR13-051` (`§§3–7`, `[BT13-E1..E4]`, inline
`[Cho61]`) depth-2 circuit approximation upper bounds, random-function entropy lower bounds, and
parity DNF / unate / `LTFGate` lower bounds. -/
structure BT13Depth2ApproxPackage : Prop where
  -- Parity flip sensitivity and basic identities (`§2`):
  parityBool_flipBit :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.parityBool_flipBit
  avgSens_parityBool :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.avgSens_parityBool
  acceptProb_parityBool :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.acceptProb_parityBool
  isUnate_not :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.isUnate_not
  isUnate_of_uniform_polarity_dnf :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.isUnate_of_uniform_polarity_dnf
  -- Special subcube partitions and finite Chernoff tail (`§3`):
  specialBlock_disjoint :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.specialBlock_disjoint
  specialBlock_card :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.specialBlock_card
  card_specialSubcube :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.card_specialSubcube
  specialSubcube_inter_unique :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.specialSubcube_inter_unique
  chernoff_bernoulli_double_mean_le :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.chernoff_bernoulli_double_mean_le.{0}
  -- Theorem 1 (`§3`, parameterized + `[BT13-E1]` repaired + concrete witnesses):
  thm_1_universal_dnf_size_of_params :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.thm_1_universal_dnf_size_of_params
  thm_1_universal_dnf_size_repaired :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.thm_1_universal_dnf_size_repaired
  thm_1_universal_dnf_size_exists_N0 :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.thm_1_universal_dnf_size_exists_N0
  thm_1_n1000_eps_quarter_repair :
    type_of% @PNP.BT13SpecialSubcubeDNFApproxCore.thm_1_n1000_eps_quarter_repair
  -- Hamming surface-to-volume, entropy volume bounds, and covering lemmas (`§4`):
  lem_4_5_surface_to_volume_nat :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.lem_4_5_surface_to_volume_nat
  lem_4_5_surface_to_volume :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.lem_4_5_surface_to_volume
  lem_4_5_surface_to_volume_rho :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.lem_4_5_surface_to_volume_rho
  hammingBallVol_le_two_pow_binaryEntropy :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.hammingBallVol_le_two_pow_binaryEntropy
  two_pow_binaryEntropy_le_mul_choose :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.two_pow_binaryEntropy_le_mul_choose
  lem_4_1_hamming_ball_cover :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.lem_4_1_hamming_ball_cover
  prop_4_2_ball_dnf :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.prop_4_2_ball_dnf
  cor_4_3_ball_unate :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.cor_4_3_ball_unate
  -- Repaired Proposition 4.4 (`[BT13-E2]`) and PTF/unate implications (`§4`):
  prop_4_4_ball_ptf_repaired :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.prop_4_4_ball_ptf_repaired
  isHalfspace_of_hasPTFDegree_one :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.isHalfspace_of_hasPTFDegree_one
  isUnate_of_isHalfspace :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.isUnate_of_isHalfspace
  isUnate_of_hasPTFDegree_one :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.isUnate_of_hasPTFDegree_one
  binaryEntropy_concave :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.binaryEntropy_concave
  -- Theorems 2, 3, 4 and inline `[Cho61]` PTF count (`§4`):
  thm_2_universal_dnf_width_of_params :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_2_universal_dnf_width_of_params
  thm_2_universal_dnf_width :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_2_universal_dnf_width
  thm_2_constant_eps_001 :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_2_constant_eps_001
  thm_3_universal_unate_approx_of_params :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_3_universal_unate_approx_of_params
  thm_3_universal_unate_inter_of_params :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_3_universal_unate_inter_of_params
  thm_3_constant_eps_001 :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_3_constant_eps_001
  thm_4_universal_ptf_approx_of_params :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_4_universal_ptf_approx_of_params
  thm_4_constant_d_corollaries :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_4_constant_d_corollaries
  cho61_ptf_count_le :
    type_of% @PNP.BT13HammingCoverUnatePTFCore.cho61_ptf_count_le
  -- Entropy random-function lower bounds (`§5`, `Thm 15`, `Thm 5`, `Thm 16`):
  thm_15_random_fn_inapprox :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_15_random_fn_inapprox
  thm_5_random_dnf_size_lb :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_5_random_dnf_size_lb
  thm_16_random_ptf_intersection_lb :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_16_random_ptf_intersection_lb
  -- Parity DNF approximation (`§6`, `Lem 6.1`, `[BT13-E3]` `Thm 6`, witnesses, and `IP₂`):
  lem_6_1_even_dnf :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.lem_6_1_even_dnf
  thm_6_parity_dnf_approx_repaired :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_6_parity_dnf_approx_repaired
  thm_6_non_dyadic_n12_witness :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_6_non_dyadic_n12_witness
  thm_6_gf2_sparse_poly_approx_clause_basis :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_6_gf2_sparse_poly_approx_clause_basis
  thm_6_ip2_remark_counterexample :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_6_ip2_remark_counterexample
  -- Parity DNF width and size lower bounds (`§6`, `Lem 6.2`, `Thm 17`, `Thm 7`, `Thm 18`, `Thm 8`):
  lem_6_2_influence_close_parity :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.lem_6_2_influence_close_parity
  thm_17_amano_dnf_width_influence :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_17_amano_dnf_width_influence
  thm_7_parity_dnf_width_lb :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_7_parity_dnf_width_lb
  thm_18_entropy_dnf_influence :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_18_entropy_dnf_influence
  thm_8_parity_dnf_size_lb_first :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_8_parity_dnf_size_lb_first
  thm_8_parity_dnf_size_lb_second :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_8_parity_dnf_size_lb_second
  -- Conditional halfspace & unconditional unate / `LTFGate` lower bounds (`§7`, `Thm 9`, `Lem 7.1`, `[BT13-E4]`):
  thm_9_parity_halfspaces_conditional :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_9_parity_halfspaces_conditional
  lem_7_1_unate_intersection_lb :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.lem_7_1_unate_intersection_lb
  thm_10_parity_unate_intersection_exact :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_parity_unate_intersection_exact
  thm_10_parity_unate_intersection_lb_repaired :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_parity_unate_intersection_lb_repaired
  ltfGate_isUnate :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.ltfGate_isUnate
  thm_10_ltfGate_intersection_parity_lb :
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_ltfGate_intersection_parity_lb

/-- Master witness of `BT13Depth2ApproxPackage`: complete zero-placeholder, zero-black-box
formalization of Blais–Tan `TR13-051` (standard axioms only). -/
theorem bt13_depth2_circuit_approx_atlas : BT13Depth2ApproxPackage where
  parityBool_flipBit := @PNP.BT13SpecialSubcubeDNFApproxCore.parityBool_flipBit
  avgSens_parityBool := @PNP.BT13SpecialSubcubeDNFApproxCore.avgSens_parityBool
  acceptProb_parityBool := @PNP.BT13SpecialSubcubeDNFApproxCore.acceptProb_parityBool
  isUnate_not := @PNP.BT13SpecialSubcubeDNFApproxCore.isUnate_not
  isUnate_of_uniform_polarity_dnf :=
    @PNP.BT13SpecialSubcubeDNFApproxCore.isUnate_of_uniform_polarity_dnf
  specialBlock_disjoint := @PNP.BT13SpecialSubcubeDNFApproxCore.specialBlock_disjoint
  specialBlock_card := @PNP.BT13SpecialSubcubeDNFApproxCore.specialBlock_card
  card_specialSubcube := @PNP.BT13SpecialSubcubeDNFApproxCore.card_specialSubcube
  specialSubcube_inter_unique := @PNP.BT13SpecialSubcubeDNFApproxCore.specialSubcube_inter_unique
  chernoff_bernoulli_double_mean_le :=
    @PNP.BT13SpecialSubcubeDNFApproxCore.chernoff_bernoulli_double_mean_le.{0}
  thm_1_universal_dnf_size_of_params :=
    @PNP.BT13SpecialSubcubeDNFApproxCore.thm_1_universal_dnf_size_of_params
  thm_1_universal_dnf_size_repaired :=
    @PNP.BT13SpecialSubcubeDNFApproxCore.thm_1_universal_dnf_size_repaired
  thm_1_universal_dnf_size_exists_N0 :=
    @PNP.BT13SpecialSubcubeDNFApproxCore.thm_1_universal_dnf_size_exists_N0
  thm_1_n1000_eps_quarter_repair :=
    @PNP.BT13SpecialSubcubeDNFApproxCore.thm_1_n1000_eps_quarter_repair
  lem_4_5_surface_to_volume_nat :=
    @PNP.BT13HammingCoverUnatePTFCore.lem_4_5_surface_to_volume_nat
  lem_4_5_surface_to_volume := @PNP.BT13HammingCoverUnatePTFCore.lem_4_5_surface_to_volume
  lem_4_5_surface_to_volume_rho := @PNP.BT13HammingCoverUnatePTFCore.lem_4_5_surface_to_volume_rho
  hammingBallVol_le_two_pow_binaryEntropy :=
    @PNP.BT13HammingCoverUnatePTFCore.hammingBallVol_le_two_pow_binaryEntropy
  two_pow_binaryEntropy_le_mul_choose :=
    @PNP.BT13HammingCoverUnatePTFCore.two_pow_binaryEntropy_le_mul_choose
  lem_4_1_hamming_ball_cover := @PNP.BT13HammingCoverUnatePTFCore.lem_4_1_hamming_ball_cover
  prop_4_2_ball_dnf := @PNP.BT13HammingCoverUnatePTFCore.prop_4_2_ball_dnf
  cor_4_3_ball_unate := @PNP.BT13HammingCoverUnatePTFCore.cor_4_3_ball_unate
  prop_4_4_ball_ptf_repaired := @PNP.BT13HammingCoverUnatePTFCore.prop_4_4_ball_ptf_repaired
  isHalfspace_of_hasPTFDegree_one :=
    @PNP.BT13HammingCoverUnatePTFCore.isHalfspace_of_hasPTFDegree_one
  isUnate_of_isHalfspace := @PNP.BT13HammingCoverUnatePTFCore.isUnate_of_isHalfspace
  isUnate_of_hasPTFDegree_one := @PNP.BT13HammingCoverUnatePTFCore.isUnate_of_hasPTFDegree_one
  binaryEntropy_concave := @PNP.BT13HammingCoverUnatePTFCore.binaryEntropy_concave
  thm_2_universal_dnf_width_of_params :=
    @PNP.BT13HammingCoverUnatePTFCore.thm_2_universal_dnf_width_of_params
  thm_2_universal_dnf_width := @PNP.BT13HammingCoverUnatePTFCore.thm_2_universal_dnf_width
  thm_2_constant_eps_001 := @PNP.BT13HammingCoverUnatePTFCore.thm_2_constant_eps_001
  thm_3_universal_unate_approx_of_params :=
    @PNP.BT13HammingCoverUnatePTFCore.thm_3_universal_unate_approx_of_params
  thm_3_universal_unate_inter_of_params :=
    @PNP.BT13HammingCoverUnatePTFCore.thm_3_universal_unate_inter_of_params
  thm_3_constant_eps_001 := @PNP.BT13HammingCoverUnatePTFCore.thm_3_constant_eps_001
  thm_4_universal_ptf_approx_of_params :=
    @PNP.BT13HammingCoverUnatePTFCore.thm_4_universal_ptf_approx_of_params
  thm_4_constant_d_corollaries := @PNP.BT13HammingCoverUnatePTFCore.thm_4_constant_d_corollaries
  cho61_ptf_count_le := @PNP.BT13HammingCoverUnatePTFCore.cho61_ptf_count_le
  thm_15_random_fn_inapprox := @PNP.BT13EntropyRandomAndParityDNFBounds.thm_15_random_fn_inapprox
  thm_5_random_dnf_size_lb := @PNP.BT13EntropyRandomAndParityDNFBounds.thm_5_random_dnf_size_lb
  thm_16_random_ptf_intersection_lb :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_16_random_ptf_intersection_lb
  lem_6_1_even_dnf := @PNP.BT13EntropyRandomAndParityDNFBounds.lem_6_1_even_dnf
  thm_6_parity_dnf_approx_repaired :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_6_parity_dnf_approx_repaired
  thm_6_non_dyadic_n12_witness :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_6_non_dyadic_n12_witness
  thm_6_gf2_sparse_poly_approx_clause_basis :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_6_gf2_sparse_poly_approx_clause_basis
  thm_6_ip2_remark_counterexample :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_6_ip2_remark_counterexample
  lem_6_2_influence_close_parity :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.lem_6_2_influence_close_parity
  thm_17_amano_dnf_width_influence :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_17_amano_dnf_width_influence
  thm_7_parity_dnf_width_lb := @PNP.BT13EntropyRandomAndParityDNFBounds.thm_7_parity_dnf_width_lb
  thm_18_entropy_dnf_influence :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_18_entropy_dnf_influence
  thm_8_parity_dnf_size_lb_first :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_8_parity_dnf_size_lb_first
  thm_8_parity_dnf_size_lb_second :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_8_parity_dnf_size_lb_second
  thm_9_parity_halfspaces_conditional :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_9_parity_halfspaces_conditional
  lem_7_1_unate_intersection_lb :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.lem_7_1_unate_intersection_lb
  thm_10_parity_unate_intersection_exact :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_parity_unate_intersection_exact
  thm_10_parity_unate_intersection_lb_repaired :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_parity_unate_intersection_lb_repaired
  ltfGate_isUnate := @PNP.BT13EntropyRandomAndParityDNFBounds.ltfGate_isUnate
  thm_10_ltfGate_intersection_parity_lb :=
    @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_ltfGate_intersection_parity_lb

/-! ## Section 2: Literature Bridges (`Boppana97`, `BFT97`, `Marton79`, `KOS04`) -/

section LiteratureBridges

/-- **Boppana (`1997`) Influence & Width-Influence Bridge (`Boppana97AverageSensitivityCore` &
`Boppana97DNFInfluenceBoundCore`):**
Links `Boppana97AverageSensitivityCore.abs_avgSens_sub_le` (`#L713`),
`avgSens_eq_two_mul_true_sens`, `avgSens_eq_two_mul_false_sens`, and
`Boppana97DNFInfluenceBoundCore.boppana97_width_w_dnf_avgSens_le_w_of_length` (`#L806`/`#L814`)
directly to `BT13` `lem_6_2_influence_close_parity`, `thm_17_amano_dnf_width_influence`, and
`thm_7_parity_dnf_width_lb`. -/
theorem bt13_boppana97_dnf_influence_bridge :
    type_of% @PNP.Boppana97AverageSensitivityCore.abs_avgSens_sub_le ∧
    type_of% @PNP.Boppana97AverageSensitivityCore.avgSens_eq_two_mul_true_sens ∧
    type_of% @PNP.Boppana97AverageSensitivityCore.avgSens_eq_two_mul_false_sens ∧
    type_of% @PNP.Boppana97DNFInfluenceBoundCore.boppana97_width_w_dnf_avgSens_le_w ∧
    type_of% @PNP.Boppana97DNFInfluenceBoundCore.boppana97_width_w_dnf_avgSens_le_w_of_length ∧
    (∀ {n w : ℕ} {ε : ℝ} (F : PNP.Boppana97DNFInfluenceBoundCore.DNF n),
      F.hasWidth w →
      PNP.BT13SpecialSubcubeDNFApproxCore.EpsApprox ε
        (PNP.BT13SpecialSubcubeDNFApproxCore.parityBool n) F.eval →
      (1 - 2 * ε) * (n : ℝ) ≤ PNP.Boppana97AverageSensitivityCore.avgSens F.eval ∧
        PNP.Boppana97AverageSensitivityCore.avgSens F.eval ≤ (w : ℝ) ∧
        (1 - 2 * ε) * (n : ℝ) ≤ (w : ℝ)) := by
  refine ⟨@PNP.Boppana97AverageSensitivityCore.abs_avgSens_sub_le,
    @PNP.Boppana97AverageSensitivityCore.avgSens_eq_two_mul_true_sens,
    @PNP.Boppana97AverageSensitivityCore.avgSens_eq_two_mul_false_sens,
    @PNP.Boppana97DNFInfluenceBoundCore.boppana97_width_w_dnf_avgSens_le_w,
    @PNP.Boppana97DNFInfluenceBoundCore.boppana97_width_w_dnf_avgSens_le_w_of_length,
    fun {n w ε} F hw happrox => ?_⟩
  have h1 :=
    (PNP.BT13EntropyRandomAndParityDNFBounds.lem_6_2_influence_close_parity
      F.eval (PNP.BT13SpecialSubcubeDNFApproxCore.parityBool n)).2 happrox
  have h2 :=
    PNP.Boppana97DNFInfluenceBoundCore.boppana97_width_w_dnf_avgSens_le_w_of_length F hw
  exact ⟨h1, h2, h1.trans h2⟩

/-- **Sauer–Shelah Tight Hamming Ball & Inline `[Cho61]` PTF Counting Bridge (`BFT97`):**
Connects `BFT97SharpnessAndWitnessTheorem.sauer_shelah_tight_hamming_ball` (`#L2013`) and
`BFT97SixHypothesesAndSauerCore.sauerBound` to `cho61_ptf_count_le`, `prop_4_4_ball_ptf_repaired`,
`thm_4_universal_ptf_approx_of_params`, and `thm_16_random_ptf_intersection_lb`. -/
theorem bt13_bft97_sauer_shelah_cho61_bridge :
    type_of% @PNP.BFT97SharpnessAndWitnessTheorem.sauer_shelah_tight_hamming_ball ∧
    type_of% @PNP.BT13HammingCoverUnatePTFCore.cho61_ptf_count_le ∧
    type_of% @PNP.BT13HammingCoverUnatePTFCore.prop_4_4_ball_ptf_repaired ∧
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_4_universal_ptf_approx_of_params ∧
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_16_random_ptf_intersection_lb :=
  ⟨@PNP.BFT97SharpnessAndWitnessTheorem.sauer_shelah_tight_hamming_ball,
   @PNP.BT13HammingCoverUnatePTFCore.cho61_ptf_count_le,
   @PNP.BT13HammingCoverUnatePTFCore.prop_4_4_ball_ptf_repaired,
   @PNP.BT13HammingCoverUnatePTFCore.thm_4_universal_ptf_approx_of_params,
   @PNP.BT13EntropyRandomAndParityDNFBounds.thm_16_random_ptf_intersection_lb⟩

/-- **Information-Theoretic Chain Rule & Strict Binary Entropy Bridge (`Marton79` &
`IndexCodingConfusionAndMinrankGapCore`):**
Connects `Marton79BroadcastInnerOuterCore.shannonEntropy_prod` (`#L611`),
`shannonEntropy_finDistBind` (`#L2178`), and
`IndexCodingConfusionAndMinrankGapCore.binaryEntropy_lt_one_of_lt_half` (`#L1551`) directly to
`thm_15_random_fn_inapprox`, `thm_18_entropy_dnf_influence`, `thm_8_parity_dnf_size_lb_second`, and
repaired `thm_10_parity_unate_intersection_lb_repaired`. -/
theorem bt13_marton79_entropy_and_binaryEntropy_bridge :
    type_of% @PNP.Marton79BroadcastInnerOuterCore.shannonEntropy_prod ∧
    type_of% @PNP.Marton79BroadcastInnerOuterCore.shannonEntropy_finDistBind ∧
    type_of% @PNP.IndexCodingConfusionAndMinrankGapCore.binaryEntropy_lt_one_of_lt_half ∧
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_15_random_fn_inapprox ∧
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_18_entropy_dnf_influence ∧
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_8_parity_dnf_size_lb_second ∧
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_parity_unate_intersection_lb_repaired :=
  ⟨@PNP.Marton79BroadcastInnerOuterCore.shannonEntropy_prod,
   @PNP.Marton79BroadcastInnerOuterCore.shannonEntropy_finDistBind,
   @PNP.IndexCodingConfusionAndMinrankGapCore.binaryEntropy_lt_one_of_lt_half,
   @PNP.BT13EntropyRandomAndParityDNFBounds.thm_15_random_fn_inapprox,
   @PNP.BT13EntropyRandomAndParityDNFBounds.thm_18_entropy_dnf_influence,
   @PNP.BT13EntropyRandomAndParityDNFBounds.thm_8_parity_dnf_size_lb_second,
   @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_parity_unate_intersection_lb_repaired⟩

/-- **Threshold vs. Unate Intersection Contrast Bridge (`ThresholdAndNaturalProofsFrontier` &
`HalfspaceIntersectionsKOS04Atlas`):**
Connects `ThresholdAndNaturalProofsFrontier.LTFGate` (`#L231`),
`HalfspaceIntersectionsKOS04Atlas.depth3_parity_lower_bound` (`#L355`),
`ltfGate_isHalfspace` (`#L400`), `majLTF_parity_lower_bound` (`#L453`), and
`KOS04IntersectionSpectralTailCore.parity_halfspaces_lower_bound` (`#L485`) with
`BT13` `thm_4_constant_d_corollaries`, `thm_9_parity_halfspaces_conditional`, `ltfGate_isUnate`, and
`thm_10_ltfGate_intersection_parity_lb` (`AND ∘ LTF` needs exponential gates to `ε`-approximate
`PARITY_n` for `ε < 1/16`, whereas `MAJ ∘ LTF` requires `Θ(√n)`..`O(n)`). -/
theorem bt13_kos04_threshold_and_unate_contrast_bridge :
    type_of% @PNP.HalfspaceIntersectionsKOS04Atlas.depth3_parity_lower_bound ∧
    type_of% @PNP.HalfspaceIntersectionsKOS04Atlas.ltfGate_isHalfspace ∧
    type_of% @PNP.HalfspaceIntersectionsKOS04Atlas.majLTF_parity_lower_bound ∧
    type_of% @PNP.KOS04IntersectionSpectralTailCore.parity_halfspaces_lower_bound ∧
    type_of% @PNP.BT13HammingCoverUnatePTFCore.thm_4_constant_d_corollaries ∧
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_9_parity_halfspaces_conditional ∧
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.ltfGate_isUnate ∧
    type_of% @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_ltfGate_intersection_parity_lb :=
  ⟨@PNP.HalfspaceIntersectionsKOS04Atlas.depth3_parity_lower_bound,
   @PNP.HalfspaceIntersectionsKOS04Atlas.ltfGate_isHalfspace,
   @PNP.HalfspaceIntersectionsKOS04Atlas.majLTF_parity_lower_bound,
   @PNP.KOS04IntersectionSpectralTailCore.parity_halfspaces_lower_bound,
   @PNP.BT13HammingCoverUnatePTFCore.thm_4_constant_d_corollaries,
   @PNP.BT13EntropyRandomAndParityDNFBounds.thm_9_parity_halfspaces_conditional,
   @PNP.BT13EntropyRandomAndParityDNFBounds.ltfGate_isUnate,
   @PNP.BT13EntropyRandomAndParityDNFBounds.thm_10_ltfGate_intersection_parity_lb⟩

end LiteratureBridges

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers -/

section Type0AndBarriers

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using core combinators.
private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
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
          dsimp only [bitTreeEval]
          cases wordBitBool idx w <;> rfl

private def parity4LeafBool (acc : Nat) : Bool :=
  let x0 : Nat := (acc / 8) % 2
  let x1 : Nat := (acc / 4) % 2
  let x2 : Nat := (acc / 2) % 2
  let x3 : Nat := acc % 2
  decide ((x0 + x1 + x2 + x3) % 2 = 1)

private def parity4ApproxLeafBool (acc : Nat) : Bool :=
  let x0 : Bool := decide ((acc / 8) % 2 = 1)
  let x1 : Bool := decide ((acc / 4) % 2 = 1)
  let x2 : Bool := decide ((acc / 2) % 2 = 1)
  let x3 : Bool := decide (acc % 2 = 1)
  (x0 == x2) || (x1 == x3)

private def ltf4MajLeafBool (acc : Nat) : Bool :=
  let x0 : Nat := (acc / 8) % 2
  let x1 : Nat := (acc / 4) % 2
  let x2 : Nat := (acc / 2) % 2
  let x3 : Nat := acc % 2
  decide (2 ≤ x0 + x1 + x2 + x3)

/-- Constructive `Type 0` Boolean decider on `Word` computing `PARITY_4` on `[x₀, x₁, x₂, x₃]`. -/
def parity4BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval parity4LeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing the width-`2`, size-`4` dyadic
(`k = 1, m = 2`, `ε = 1/4`) Theorem-6 parity approximator on `[x₀, x₁, x₂, x₃]`. -/
def parity4ApproxDNFWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval parity4ApproxLeafBool 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `Word` computing the threshold-`2` symmetric
`LTFGate` majority on 4-bit inputs `[x₀, x₁, x₂, x₃]`. -/
def ltf4MajBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval ltf4MajLeafBool 0 4 0 w

/-- Concrete 4-bit assignment embedding `[x₀, x₁, x₂, x₃]` into `Fin 4 → Bool`. -/
def word4Assign (x0 x1 x2 x3 : Bool) : Fin 4 → Bool :=
  fun i => if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then x2 else x3

/-- Concrete width-`2`, size-`4` Theorem-6 dyadic (`k = 1, m = 2`) DNF approximator for `PARITY_4`:
`even({0, 2}) ∨ even({1, 3})`, with one-sided error `4/16 = 1/4`. -/
def parity4ApproxDNF : PNP.Boppana97DNFInfluenceBoundCore.DNF 4 :=
  [ [⟨0, true⟩, ⟨2, true⟩],
    [⟨0, false⟩, ⟨2, false⟩],
    [⟨1, true⟩, ⟨3, true⟩],
    [⟨1, false⟩, ⟨3, false⟩] ]

/-- Concrete 4-variable unit-weight `LTFGate` with threshold `2` (`x₀ + x₁ + x₂ + x₃ ≥ 2`). -/
def ltf4MajGate : PNP.ThresholdAndNaturalProofsFrontier.LTFGate 4 where
  weights := fun _ => 1
  threshold := 2

private def bool4All : List (Bool × Bool × Bool × Bool) :=
  ([false, true] : List Bool).flatMap fun x0 =>
    ([false, true] : List Bool).flatMap fun x1 =>
      ([false, true] : List Bool).flatMap fun x2 =>
        ([false, true] : List Bool).map fun x3 => (x0, x1, x2, x3)

/-- Kernel-checked `decide` witnesses for `TR13-051`:
1. Exact agreement of `parity4BitWord`, `parity4ApproxDNFWord`, and `ltf4MajBitWord` with
   `parityBool 4`, `parity4ApproxDNF.eval`, and `ltf4MajGate.eval` on all `16` 4-bit inputs;
2. Concrete Theorem-6 (`k = 1, m = 2`) properties on `parity4ApproxDNF`: length `4`, width `2`,
   one-sided soundness on `PARITY_4⁻¹(1)`, and exactly `4` disagreements out of `16` (`ε = 1/4`);
3. Tight Sauer–Shelah witness counts `sauerBound 4 2 = 5` and `sauerBound 4 3 = 11` matching
   `sauerEnum`. -/
theorem bt13_type0_and_decide_witnesses_exact :
    (∀ x0 x1 x2 x3 : Bool,
      parity4BitWord [x0, x1, x2, x3] =
        PNP.BT13SpecialSubcubeDNFApproxCore.parityBool 4 (word4Assign x0 x1 x2 x3)) ∧
    (∀ x0 x1 x2 x3 : Bool,
      parity4ApproxDNFWord [x0, x1, x2, x3] =
        parity4ApproxDNF.eval (word4Assign x0 x1 x2 x3)) ∧
    (∀ x0 x1 x2 x3 : Bool,
      ltf4MajBitWord [x0, x1, x2, x3] = ltf4MajGate.eval (word4Assign x0 x1 x2 x3)) ∧
    (parity4ApproxDNF.length = 4 ∧ parity4ApproxDNF.hasWidth 2) ∧
    (∀ x0 x1 x2 x3 : Bool,
      PNP.BT13SpecialSubcubeDNFApproxCore.parityBool 4 (word4Assign x0 x1 x2 x3) = true →
      parity4ApproxDNF.eval (word4Assign x0 x1 x2 x3) = true) ∧
    (bool4All.length = 16 ∧
      (bool4All.filter (fun p =>
        parity4BitWord [p.1, p.2.1, p.2.2.1, p.2.2.2] !=
          parity4ApproxDNFWord [p.1, p.2.1, p.2.2.1, p.2.2.2])).length = 4) ∧
    (PNP.BFT97SixHypothesesAndSauerCore.sauerBound 4 2 = 5 ∧
      PNP.BFT97SixHypothesesAndSauerCore.sauerBound 4 3 = 11 ∧
      (PNP.BFT97SixHypothesesAndSauerCore.sauerEnum 4 3
        PNP.BFT97SharpnessAndWitnessTheorem.allTrueExcl).length = 11) := by
  refine ⟨fun x0 x1 x2 x3 => ?_, fun x0 x1 x2 x3 => ?_, fun x0 x1 x2 x3 => ?_,
    ⟨rfl, ?_⟩, fun x0 x1 x2 x3 => ?_, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, ?_⟩⟩
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · intro T hT
    exact List.all_eq_true.mp (by decide : parity4ApproxDNF.all (fun T => decide (T.length ≤ 2)) = true)
      T hT |> of_decide_eq_true
  · cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  · rw [PNP.BFT97SharpnessAndWitnessTheorem.sauer_shelah_tight_hamming_ball 4 3]
    decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`parity4BitWord`, `parity4ApproxDNFWord`, and `ltf4MajBitWord` (zero `OracleRAM`). -/
theorem bt13_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [parity4BitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [parity4BitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [parity4BitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [parity4ApproxDNFWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [parity4ApproxDNFWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [parity4ApproxDNFWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ltf4MajBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ltf4MajBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ltf4MajBitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [parity4BitWord w]) :=
    core_bitTreeEval parity4LeafBool 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [parity4ApproxDNFWord w]) :=
    core_bitTreeEval parity4ApproxLeafBool 0 4 0
  have h3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ltf4MajBitWord w]) :=
    core_bitTreeEval ltf4MajLeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩,
    ⟨h3, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h3, h3.toPolyTimeFn⟩⟩

/-- **Unconditional `TR13-051` + Literature Bridges + `Type 0` + Peano-Free Barriers:**
Combines `BT13Depth2ApproxPackage`, all four literature bridges, constructive `Type 0` clocked
deciders and `decide` witnesses, `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`,
algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`),
Pich's `VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) without
assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bt13_type0_and_peano_free_barriers_bridge :
    BT13Depth2ApproxPackage ∧
    type_of% @bt13_boppana97_dnf_influence_bridge ∧
    type_of% @bt13_bft97_sauer_shelah_cho61_bridge ∧
    type_of% @bt13_marton79_entropy_and_binaryEntropy_bridge ∧
    type_of% @bt13_kos04_threshold_and_unate_contrast_bridge ∧
    type_of% @bt13_type0_and_decide_witnesses_exact ∧
    type_of% @bt13_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨bt13_depth2_circuit_approx_atlas,
   bt13_boppana97_dnf_influence_bridge,
   bt13_bft97_sauer_shelah_cho61_bridge,
   bt13_marton79_entropy_and_binaryEntropy_bridge,
   bt13_kos04_threshold_and_unate_contrast_bridge,
   bt13_type0_and_decide_witnesses_exact,
   bt13_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`bt13_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the `TR13-051` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`BT13Depth2ApproxPackage`, literature bridges, `Type 0` clocked deciders, `decide` concrete
witnesses, and Peano-free barriers with
`HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bt13_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BT13Depth2ApproxPackage ∧
    type_of% @bt13_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bt13_depth2_circuit_approx_atlas,
   bt13_type0_and_peano_free_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BT13Depth2CircuitApproxAtlas
