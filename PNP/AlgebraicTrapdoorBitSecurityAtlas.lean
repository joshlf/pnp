/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ACGS88NoisyRSABitInversionCore
import PNP.FS00ElementaryRSARabinHardCore
import PNP.BV96HiddenNumberProblemLatticeCore
import PNP.YaoXORAndImpagliazzoHardcore
import PNP.KearnsValiantRSABlumDFACore
import PNP.FactoringAndModularRootsAtlas
import PNP.GPV08DiscreteGaussianTrapdoorCore
import PNP.Peikert09ClassicalGapSVPToLWECore
import PNP.LatticeNPInterCoNPAndBarriersAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Noisy RSA/Rabin Hard-Core Bit Inversion & Hidden Number Problem Lattices

This zero-direct-Mathlib synthesis module integrates three formalizations of algebraic trapdoor
bit security and lattice-based secret recovery:

1. `PNP.ACGS88NoisyRSABitInversionCore` (Ben-Or–Chor–Shamir *STOC* '83, pp. 421–430,
   `doi:10.1145/800061.808773`; Alexi–Chor–Goldreich–Schnorr *SIAM J. Comput.* **17**(2):194–209,
   1988, `doi:10.1137/0217013`): RSA multiplicative homomorphism and `lsb`/`half` binary-search
   reduction (`bcs83_lsb_double_iff_half`, `bcs83_half_invTwo_iff_lsb`,
   `bcs83_exact_recovery_of_half_bits`), pairwise-uniform affine probes `(a + i · b) mod N` over
   primes and RSA moduli (`affineProbe_isPairwiseUniform_prime`,
   `affineProbe_isPairwiseUniform_rsa`), exact pairwise-independent second-moment majority error
   bounds (`pairwise_variance_exact`, `acgs88_pairwise_majority_error_bound`,
   `acgs88_noisy_multistep_union_bound`), masked quotient-rounding recovery
   (`acgs88_approx_quotient_exact`, `acgs88_masked_vote_correct_iff`), and concrete verified
   witnesses (`rsa143_bcs83_witness` and `acgs88_p71_noisy_witness`, where a genuinely noisy
   `48/71` oracle renders the naive union bound vacuous (`> 1`) while pairwise-independent
   majority succeeds with exact error `58/4970 = 29/2485 < 1/10`).

2. `PNP.FS00ElementaryRSARabinHardCore` (Fischlin–Schnorr *J. Cryptology* **13**(2):221–244, 2000,
   `doi:10.1007/s001459910008`): symmetric signed modular reduction and zero-wraparound small
   multiples (`fs00_small_multiple_no_wraparound`, `fs00_small_multiple_lsb_xor`,
   `fs00_bezout_recovery_mod`, `fs00_signed_small_multiple_exact`), exact finite Walsh–Fourier
   Parseval identity and simultaneous `k`-bit XOR/distinguishability lemma
   (`fs00_walsh_parseval`, `fs00_simultaneous_k_bits_xor_lemma`, `fs00_k_bit_parity_identity`,
   `fs00_vs_acgs88_query_complexity_gap`), Blum-modulus Rabin quadratic-residue blinding and
   factoring via square-root inversion (`fs00_rabin_qr_blinding`,
   `fs00_rabin_neg_root_lsb_and_half_flip`, `fs00_rabin_qr_lsb_double_iff_half`,
   `fs00_rabin_qr_inverter_factors_blum`), and concrete witnesses (`fs00_blum77_rabin_witness`,
   `fs00_small_multiple_and_bezout_witness`, `fs00_two_bit_xor_lemma_tight_witness`).

3. `PNP.BV96HiddenNumberProblemLatticeCore` (Boneh–Venkatesan *CRYPTO* '96, LNCS 1109,
   pp. 129–142, `doi:10.1007/3-540-68697-5_11`): exact-rational Gram–Schmidt orthogonalization
   (`gsVec_orthogonal`, `qDot_basis_gsVec`), LLL geometric lower bounds
   (`bv96_lll_gs_step_bound`, `bv96_lll_gs_geometric_bound`), Babai's nearest-plane exact recovery
   in the Gram–Schmidt parallelepiped and Euclidean ball (`bv96_babai_exact_recovery_in_box`,
   `bv96_babai_exact_recovery_of_ball`, `bv96_babai_residual_in_box`), the Boneh–Venkatesan HNP
   lattice embedding, centered target bound, collision-counting uniqueness, and Diffie–Hellman MSB
   reduction (`bv96_hnp_hidden_vector_in_lattice`, `bv96_hnp_centered_target_distance`,
   `bv96_hnp_secret_from_hidden_vec`, `bv96_spurious_collision_card_le`,
   `bv96_dh_msb_reduces_to_hnp`), unimodular lattice invariance (`unimodular_same_lattice`), and
   the end-to-end exact-rational HNP recovery witness `bv96_p257_hnp_end_to_end_witness`
   recovering `α = 173 mod 257` from 4 leaked 3-bit MSBs via an LLL-reduced basis and Babai's
   nearest-plane algorithm.

These modules are bridged directly to live `PNP.YaoXORAndImpagliazzoHardcore` (generic
Goldreich–Levin hard-core bit list decoding and Yao XOR amplification),
`PNP.KearnsValiantRSABlumDFACore` (Blum integers and PAC-learning reductions to RSA/Rabin bit
prediction), `PNP.FactoringAndModularRootsAtlas` (Rabin–Jeřábek factoring/square-root
equivalence), `PNP.GPV08DiscreteGaussianTrapdoorCore` (discrete Gaussian trapdoor sampling),
`PNP.Peikert09ClassicalGapSVPToLWECore` (LLL/GapSVP-to-LWE lattice reductions),
`PNP.LatticeNPInterCoNPAndBarriersAtlas`, all four live Peano-free classical complexity barriers,
and a single strictly isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
grand capstone.

## Scope & Prior Art Credit

- **Prior art credit & deduction:** Error-free RSA `half`/`lsb` binary search is credited to
  prior Lean 4 formalizations in `facebookresearch/atlas-lean` (`HalfPredicate.lean`,
  `BitwiseSubroutine.lean`, `SecureKDF.lean`) and `cslib-community/complexitylib`
  (`RSAHalfPredicate.lean`, `RSALeastSignificantBit/Concrete.lean`, `DiffieHellman/*`); generic
  Goldreich–Levin hard-core bit extraction is credited to `PNP.YaoXORAndImpagliazzoHardcore` and
  standard Lean formalizations. The core results in this four-module chain go strictly beyond
  error-free RSA search and generic Goldreich–Levin predicates by formalizing noisy
  `(1/2 + ε)` pairwise-independent oracle recovery (ACGS '88), Fischlin–Schnorr small-multiple
  Bézout recovery, simultaneous `k`-bit Walsh–Fourier security, and Blum/Rabin hard-core
  reductions (FS '00), and the Boneh–Venkatesan HNP lattice/LLL/Babai secret recovery framework
  (BV '96) with end-to-end verified concrete witnesses.
- **Scope fence:** All cryptographic reductions here are algebraic, information-theoretic, and
  combinatorial reductions between bit prediction, trapdoor inversion, factoring, and lattice
  closest-vector recovery. Unconditional one-wayness of RSA/Rabin/Diffie–Hellman and unrelativized
  `P` versus `NP` remain completely open and neutral.
- **Primary peer-reviewed literature:**
  - M. Ben-Or, B. Chor, and A. Shamir, *On the Cryptographic Security of Single RSA Bits*,
    *STOC 1983*, pp. 421–430 (1983), `doi:10.1145/800061.808773`.
  - W. Alexi, B. Chor, O. Goldreich, and C. P. Schnorr, *RSA and Rabin Functions: Certain Parts
    Are as Hard as the Whole*, *SIAM J. Comput.* **17**(2):194–209 (1988),
    `doi:10.1137/0217013`.
  - R. Fischlin and C. P. Schnorr, *Stronger Security Proofs for RSA and Rabin Bits*,
    *Journal of Cryptology* **13**(2):221–244 (2000), `doi:10.1007/s001459910008`.
  - D. Boneh and R. Venkatesan, *Hardness of Computing the Most Significant Bits of Secret Keys
    in Diffie–Hellman and Related Schemes*, *CRYPTO 1996*, LNCS 1109, pp. 129–142 (1996),
    `doi:10.1007/3-540-68697-5_11`.
-/

set_option autoImplicit false

namespace PNP.AlgebraicTrapdoorBitSecurityAtlas

open PNP.ACGS88NoisyRSABitInversionCore
open PNP.FS00ElementaryRSARabinHardCore
open PNP.BV96HiddenNumberProblemLatticeCore

/-! ## Section 1: BCS '83 & ACGS '88 Noisy RSA Bit-Inversion Atlas (Peano-Free) -/

/-- **BCS '83 & ACGS '88 Noisy RSA Bit-Inversion Atlas (Peano-Free):**
packages RSA multiplicative homomorphism and `lsb`/`half` binary-search recovery, pairwise-uniform
affine probe families over prime and RSA moduli, exact pairwise-independent second-moment variance
and Chebyshev majority error bounds, multi-step noisy union bounds, masked quotient-rounding
recovery, and the concrete `N = 143` and `p = 71` noisy-oracle witnesses (where the naive union
bound is vacuous while pairwise-independent majority succeeds). -/
theorem acgs88_bcs83_noisy_rsa_atlas :
    (type_of% @rsaDec_rsaEnc) ∧
    (type_of% @rsaEnc_mul_hom) ∧
    (type_of% @odd_mod_parity_quotient_identity) ∧
    (type_of% @odd_add_mod_parity_identity) ∧
    (type_of% @bcs83_lsb_double_iff_half) ∧
    (type_of% @bcs83_half_invTwo_iff_lsb) ∧
    (type_of% @bcsIntervalLow_bounds) ∧
    (type_of% @bcs83_exact_recovery_of_half_bits) ∧
    (type_of% @affineProbe_isPairwiseUniform) ∧
    (type_of% @affineProbe_isPairwiseUniform_prime) ∧
    (type_of% @affineProbe_isPairwiseUniform_rsa) ∧
    (type_of% @pairwise_first_moment) ∧
    (type_of% @pairwise_cross_moment) ∧
    (type_of% @pairwise_variance_exact) ∧
    (type_of% @acgs88_pairwise_majority_error_bound) ∧
    (type_of% @acgs88_noisy_multistep_union_bound) ∧
    (type_of% @acgs88_approx_quotient_exact) ∧
    (type_of% @acgs88_masked_vote_correct_iff) ∧
    (type_of% @rsa143_bcs83_witness) ∧
    (type_of% @acgs88_p71_noisy_witness) :=
  ⟨@rsaDec_rsaEnc,
   @rsaEnc_mul_hom,
   @odd_mod_parity_quotient_identity,
   @odd_add_mod_parity_identity,
   @bcs83_lsb_double_iff_half,
   @bcs83_half_invTwo_iff_lsb,
   @bcsIntervalLow_bounds,
   @bcs83_exact_recovery_of_half_bits,
   @affineProbe_isPairwiseUniform,
   @affineProbe_isPairwiseUniform_prime,
   @affineProbe_isPairwiseUniform_rsa,
   @pairwise_first_moment,
   @pairwise_cross_moment,
   @pairwise_variance_exact,
   @acgs88_pairwise_majority_error_bound,
   @acgs88_noisy_multistep_union_bound,
   @acgs88_approx_quotient_exact,
   @acgs88_masked_vote_correct_iff,
   rsa143_bcs83_witness,
   acgs88_p71_noisy_witness⟩

/-! ## Section 2: Fischlin–Schnorr (2000) Elementary RSA/Rabin Hard-Core Atlas (Peano-Free) -/

/-- **Fischlin–Schnorr (2000) Elementary RSA & Rabin Hard-Core Atlas (Peano-Free):**
packages symmetric signed modular reduction, zero-wraparound small-multiple linearity and Bézout
secret recovery, exact Walsh–Fourier Parseval and simultaneous `k`-bit XOR/distinguishability
bounds, query-complexity improvement over ACGS '88, Blum-modulus Rabin QR blinding and factoring
from QR inversion, and the concrete `N = 77`, Bézout, and 2-bit XOR tightness witnesses. -/
theorem fs00_elementary_rsa_rabin_atlas :
    (type_of% @signedMod_modEq) ∧
    (type_of% @two_mul_abs_signedMod_lt) ∧
    (type_of% @signedMod_unique) ∧
    (type_of% @fs00_small_multiple_no_wraparound) ∧
    (type_of% @fs00_small_multiple_lsb_xor) ∧
    (type_of% @fs00_bezout_recovery_mod) ∧
    (type_of% @fs00_signed_small_multiple_exact) ∧
    (type_of% @fs00_walsh_parseval) ∧
    (type_of% @fs00_simultaneous_k_bits_xor_lemma) ∧
    (type_of% @fs00_k_bit_parity_identity) ∧
    (type_of% @fs00_vs_acgs88_query_complexity_gap) ∧
    (type_of% @fs00_rabin_qr_blinding) ∧
    (type_of% @fs00_rabin_neg_root_lsb_and_half_flip) ∧
    (type_of% @fs00_rabin_qr_lsb_double_iff_half) ∧
    (type_of% @fs00_rabin_qr_inverter_factors_blum) ∧
    (type_of% @fs00_blum77_rabin_witness) ∧
    (type_of% @fs00_small_multiple_and_bezout_witness) ∧
    (type_of% @fs00_two_bit_xor_lemma_tight_witness) :=
  ⟨@signedMod_modEq,
   @two_mul_abs_signedMod_lt,
   @signedMod_unique,
   @fs00_small_multiple_no_wraparound,
   @fs00_small_multiple_lsb_xor,
   @fs00_bezout_recovery_mod,
   @fs00_signed_small_multiple_exact,
   @fs00_walsh_parseval,
   @fs00_simultaneous_k_bits_xor_lemma,
   @fs00_k_bit_parity_identity,
   @fs00_vs_acgs88_query_complexity_gap,
   @fs00_rabin_qr_blinding,
   @fs00_rabin_neg_root_lsb_and_half_flip,
   @fs00_rabin_qr_lsb_double_iff_half,
   @fs00_rabin_qr_inverter_factors_blum,
   fs00_blum77_rabin_witness,
   fs00_small_multiple_and_bezout_witness,
   fs00_two_bit_xor_lemma_tight_witness⟩

/-! ## Section 3: Boneh–Venkatesan (1996) HNP Lattice Recovery Atlas (Peano-Free) -/

/-- **Boneh–Venkatesan (1996) Hidden Number Problem Lattice Recovery Atlas (Peano-Free):**
packages exact-rational Gram–Schmidt orthogonalization, LLL geometric lower bounds, Babai's
nearest-plane exact recovery in the Gram–Schmidt parallelepiped and Euclidean ball, the HNP
lattice embedding, centered target distance bound, spurious-collision uniqueness, Diffie–Hellman
MSB-to-HNP reduction, unimodular lattice invariance, and the end-to-end exact-rational
`p = 257, α = 173` recovery witness. -/
theorem bv96_hnp_lattice_recovery_atlas :
    (type_of% @PNP.BV96HiddenNumberProblemLatticeCore.gsVec_orthogonal) ∧
    (type_of% @qDot_basis_gsVec) ∧
    (type_of% @bv96_lll_gs_step_bound) ∧
    (type_of% @bv96_lll_gs_geometric_bound) ∧
    (type_of% @bv96_babai_exact_recovery_in_box) ∧
    (type_of% @bv96_babai_exact_recovery_of_ball) ∧
    (type_of% @bv96_babai_residual_in_box) ∧
    (type_of% @bv96_hnp_hidden_vector_in_lattice) ∧
    (type_of% @bv96_hnp_centered_target_distance) ∧
    (type_of% @bv96_hnp_secret_from_hidden_vec) ∧
    (type_of% @bv96_spurious_collision_card_le) ∧
    (type_of% @bv96_dh_msb_reduces_to_hnp) ∧
    (type_of% @unimodular_same_lattice) ∧
    (type_of% @hnp257_unimodular_basis_eq) ∧
    (type_of% @hnp257_redBasis_isLLLReduced) ∧
    (type_of% @bv96_p257_hnp_end_to_end_witness) :=
  ⟨@PNP.BV96HiddenNumberProblemLatticeCore.gsVec_orthogonal,
   @qDot_basis_gsVec,
   @bv96_lll_gs_step_bound,
   @bv96_lll_gs_geometric_bound,
   @bv96_babai_exact_recovery_in_box,
   @bv96_babai_exact_recovery_of_ball,
   @bv96_babai_residual_in_box,
   @bv96_hnp_hidden_vector_in_lattice,
   @bv96_hnp_centered_target_distance,
   @bv96_hnp_secret_from_hidden_vec,
   @bv96_spurious_collision_card_le,
   @bv96_dh_msb_reduces_to_hnp,
   @unimodular_same_lattice,
   hnp257_unimodular_basis_eq,
   hnp257_redBasis_isLLLReduced,
   bv96_p257_hnp_end_to_end_witness⟩

/-! ## Section 4: Live Crypto, Factoring, Lattice & Classical Barrier Bridges (Peano-Free) -/

/-- **Live Cryptographic Trapdoor & Lattice Anchors Bridge (`live_crypto_lattice_anchors_bridge`):**
connects the algebraic trapdoor hard-core bit and HNP lattice recovery chain directly to live
`PNP.YaoXORAndImpagliazzoHardcore` (generic Goldreich–Levin list decoding and Yao XOR
amplification), `PNP.KearnsValiantRSABlumDFACore` (Blum QR permutation and PAC-to-RSA/Blum bit
prediction reductions), `PNP.FactoringAndModularRootsAtlas` (Rabin–Jeřábek factoring/root
equivalence), `PNP.GPV08DiscreteGaussianTrapdoorCore` (discrete Gaussian trapdoor sampling),
`PNP.Peikert09ClassicalGapSVPToLWECore` (classical GapSVP-to-LWE and LLL gap witness), and
`PNP.LatticeNPInterCoNPAndBarriersAtlas` (lattice smoothing and `NP ∩ coNP` containment). -/
theorem live_crypto_lattice_anchors_bridge :
    (type_of% @PNP.YaoXORAndImpagliazzoHardcore.glReconstruct_list_recovery) ∧
    (type_of% @PNP.YaoXORAndImpagliazzoHardcore.hardness_amplification_synthesis) ∧
    (type_of% @PNP.KearnsValiantRSABlumDFACore.blum_sq_bijective_on_qr) ∧
    (type_of% @PNP.KearnsValiantRSABlumDFACore.blum_distinct_sqrt_splits_modulus) ∧
    (type_of% @PNP.KearnsValiantRSABlumDFACore.kv94_weak_pac_breaks_rsa_bit_prediction) ∧
    (type_of% @PNP.KearnsValiantRSABlumDFACore.kv94_weak_pac_breaks_blum_qr_bit_prediction) ∧
    (type_of% @PNP.FactoringAndModularRootsAtlas.rabin_jerabek_zpp_equivalence_pillar) ∧
    (type_of% @PNP.GPV08DiscreteGaussianTrapdoorCore.gsVec_orthogonal) ∧
    (type_of% @PNP.GPV08DiscreteGaussianTrapdoorCore.gpv08_sampleD_tv_le) ∧
    (type_of% @PNP.GPV08DiscreteGaussianTrapdoorCore.gpv08_trapdoor_regularity) ∧
    (type_of% @PNP.Peikert09ClassicalGapSVPToLWECore.peikert09_lll_gap_concrete_witness) ∧
    (type_of% @PNP.Peikert09ClassicalGapSVPToLWECore.peikert09_classical_gapSVP_to_LWE) ∧
    (type_of% @PNP.LatticeNPInterCoNPAndBarriersAtlas.lattice_smoothing_and_containment_bridge) :=
  ⟨@PNP.YaoXORAndImpagliazzoHardcore.glReconstruct_list_recovery,
   @PNP.YaoXORAndImpagliazzoHardcore.hardness_amplification_synthesis,
   @PNP.KearnsValiantRSABlumDFACore.blum_sq_bijective_on_qr,
   @PNP.KearnsValiantRSABlumDFACore.blum_distinct_sqrt_splits_modulus,
   @PNP.KearnsValiantRSABlumDFACore.kv94_weak_pac_breaks_rsa_bit_prediction,
   @PNP.KearnsValiantRSABlumDFACore.kv94_weak_pac_breaks_blum_qr_bit_prediction,
   PNP.FactoringAndModularRootsAtlas.rabin_jerabek_zpp_equivalence_pillar,
   @PNP.GPV08DiscreteGaussianTrapdoorCore.gsVec_orthogonal,
   @PNP.GPV08DiscreteGaussianTrapdoorCore.gpv08_sampleD_tv_le,
   @PNP.GPV08DiscreteGaussianTrapdoorCore.gpv08_trapdoor_regularity,
   PNP.Peikert09ClassicalGapSVPToLWECore.peikert09_lll_gap_concrete_witness,
   @PNP.Peikert09ClassicalGapSVPToLWECore.peikert09_classical_gapSVP_to_LWE,
   PNP.LatticeNPInterCoNPAndBarriersAtlas.lattice_smoothing_and_containment_bridge⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`four_barriers_peano_free_fence`):**
fences the algebraic trapdoor bit-security and HNP lattice recovery atlas against all four live
classical `P` vs. `NP` barriers without assuming `[FFL.Entailment.Consistent Peano]`:
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`;
4. `PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant` and
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`;
paired with `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem four_barriers_peano_free_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 5: Master Peano-Free Atlas & Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Algebraic Trapdoor Bit-Security & HNP Lattice Master Atlas
(`algebraic_trapdoor_bit_security_peano_free_atlas`):**
combines the BCS '83 / ACGS '88 noisy RSA bit-inversion atlas, the Fischlin–Schnorr (2000)
elementary RSA/Rabin hard-core atlas, the Boneh–Venkatesan (1996) HNP lattice/LLL/Babai recovery
atlas, the live cryptographic and lattice anchors bridge, and the Peano-free four-barrier fence. -/
theorem algebraic_trapdoor_bit_security_peano_free_atlas :
    (type_of% @acgs88_bcs83_noisy_rsa_atlas) ∧
    (type_of% @fs00_elementary_rsa_rabin_atlas) ∧
    (type_of% @bv96_hnp_lattice_recovery_atlas) ∧
    (type_of% @live_crypto_lattice_anchors_bridge) ∧
    (type_of% @four_barriers_peano_free_fence) :=
  ⟨acgs88_bcs83_noisy_rsa_atlas,
   fs00_elementary_rsa_rabin_atlas,
   bv96_hnp_lattice_recovery_atlas,
   live_crypto_lattice_anchors_bridge,
   four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone
(`algebraic_trapdoor_bit_security_grand_capstone`):**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`algebraic_trapdoor_bit_security_peano_free_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, keeping unrelativized
`P` vs. `NP` and unconditional trapdoor one-wayness completely neutral. -/
theorem algebraic_trapdoor_bit_security_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @algebraic_trapdoor_bit_security_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨algebraic_trapdoor_bit_security_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.AlgebraicTrapdoorBitSecurityAtlas
