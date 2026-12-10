/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHL20SignRankThreeHardDistCore
import PNP.HHL20ZpExponentialSumCore
import PNP.HHL20SignRankVsDiscrepancyTheorem
import PNP.BFS86CommClassTaxonomyCore
import PNP.BFS86ProjectionReductionsAndCompleteCore
import PNP.BFS86CommClassSeparationsTheorem
import PNP.RS10ForsterSignRankCore
import PNP.RS10AC0SignRankLowerBoundTheorem
import PNP.PatternMatrixMethodSherstovAtlas
import PNP.SudakovTomonMatrixDiscrepancyCore
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Sign-Rank `3` vs. Discrepancy and Unconditional `PP^{cc} ⊊ UPP^{cc}` (Hatami–Hosseini–Lovett)

This atlas unifies the four-module formalization of Hamed Hatami, Kaave Hosseini, and Shachar
Lovett, *"Sign Rank vs Discrepancy"*, *35th Computational Complexity Conference (CCC 2020)*,
LIPIcs Vol. 169, Art. 18, pp. 18:1–18:14 (`doi:10.4230/LIPIcs.CCC.2020.18`; ECCC TR19-067),
verified in Lean 4 using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero direct `Mathlib` imports in this synthesis layer.

## Architecture

1. `PNP.HHL20SignRankThreeHardDistCore`: defines the integer inner-product threshold family
   `hhlBool N` on `HHLAlice N × HHLBob N` with explicit `3`-dimensional sign-rank realization
   (`hhlBool_hasSignRankLe_three`, `hhlBool_signRank_le_three`), constant `4`-bit `UPP` protocol
   (`hhlBool_hasUPPCost_four`, `hhlFamily_in_uppcc`), balanced hard distribution `hhlHardDist`,
   wrap-around-free `ℤ → ZMod p` shift reduction (`hhl_wrap_around_free`,
   `hhlHardDist_rectDisc_le_shift_tv`), and the Section 3 combinatorial simplicity theorems for
   sign-rank `1` (`signRank_one_rectDisc_ge_quarter`) and sign-rank `2` (`exists_nonvanishing_pythRot`,
   `signRank_two_hasBPPCost`, `signRank_two_rectDisc_lb`) via rational Pythagorean rotations and
   Greater-Than quadrants.
2. `PNP.HHL20ZpExponentialSumCore`: develops discrete Fourier analysis over `ZMod p`
   (`fourier_inversion`, `fourier_parseval`), factors `nuXB` Fourier coefficients (`Lemma 9`),
   proves Abel summation by parts (`Claim 12`), records the machine-checked counterexample to the
   published `Lemma 11` `i < ‖a‖_p` slip (`published_lemma11_slip_counterexample`) alongside its
   repaired proof using `r'(y) = max ‖ay‖_p M` (`sum_inv_zpDist_outside_le`,
   `hhl20_lemma11_geom_bound_tight`, `hhl20_lemma11_zp_ratio_sum`), proves product-set uniformity
   (`Lemma 13`), bounds `E_a^B` (`Lemma 10`), and proves the explicit Parseval shift-TV inequality
   (`Lemma 8`) with sharp constant `C₀ = 635` and explicit corollary `C₀ = 2257`.
3. `PNP.HHL20SignRankVsDiscrepancyTheorem`: establishes Theorem 7 (`3810 · (1 + log(12 N²)) / √N`
   and `13542 · (1 + log(12 N²)) / √N`), Theorem 4 (`7620 · m · 2^(-m / 8)` discrepancy on
   `m = 4n + 7`-bit inputs), exact sign-rank `3` (`hhlBool_signRank_eq_three` for `N ≥ 2 ^ 200`,
   `hhlFamily_signRank_eq_three` for `n ≥ 199`), linear `Ω(n)` `PP` and `BPP` communication lower
   bounds (`hhl20_pp_cost_omega_n`, `hhl20_bpp_cost_omega_n`), the unconditional strict separation
   `PP^{cc} ⊊ UPP^{cc}` (`hhl20_corollary5_ppcc_strict_subset_uppcc`), and the zero-black-box
   Cramer max-determinant SDP + Rademacher–Grothendieck (`576`) exponential `α`-approximate rank
   lower bound (`cramer_max_det_sdp_factorization`, `alphaApproxRank_rectDisc_lb`,
   `hhl20_alphaApproxRank_exponential_lb`).
4. `PNP.HHL20SignRankVsDiscrepancyAtlas` (this module): packages the complete theorem suite into
   `HHL20SignRankVsDiscrepancyAtlasPackage`, upgrades the repository's Babai–Frankl–Simon
   communication landscape (`doi:10.1109/SFCS.1986.15`) from `PP^{cc} ⊆ UPP^{cc}` to strict
   `PP^{cc} ⊊ UPP^{cc}`, connects to Razborov–Sherstov (`doi:10.1137/080744037`), Sherstov's
   Pattern Matrix Method (`doi:10.1137/080733644`), Sudakov–Tomon (`doi:10.1007/s10107-024-02117-9`),
   and bridges Peano-freely to all four complexity barriers (with one strictly isolated
   Peano-consistent final capstone).

## Honest Scope Notes

- **Unconditional standard-axioms core:** All theorems in Sections 1–3 of this atlas and all three
  underlying `HHL20*` modules depend solely on `{propext, Classical.choice, Quot.sound}`; only the
  single final capstone `hhl20_grand_barrier_and_escape_capstone` in Section 4 carries
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to incorporate the proof-theoretic
  relativization clauses of `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
- **Published `Lemma 11` slip & repair:** The published proof of Lemma 11 in CCC 2020 restricts
  the summation index to `i < ‖a‖_p`, which fails on valid inputs (`N = 5, p = 179, a = 60, k = 1`,
  proved in `published_lemma11_slip_counterexample`). Our formalization proves the exact target
  asymptotic of Lemma 11 via the repaired surrogate `r'(y) = max ‖ay‖_p M` with zero weakened
  downstream consequences.
-/

set_option autoImplicit false

namespace PNP.HHL20SignRankVsDiscrepancyAtlas

open PNP.HHL20SignRankThreeHardDistCore
open PNP.HHL20ZpExponentialSumCore
open PNP.HHL20SignRankVsDiscrepancyTheorem

/-! ## Section 1: Master HHL '20 Theorem Package & Unconditional Grand Atlas -/

/-- Master theorem bundle covering all three core, Fourier, and main-theorem modules of the
Hatami–Hosseini–Lovett sign-rank vs. discrepancy formalization (`doi:10.4230/LIPIcs.CCC.2020.18`). -/
structure HHL20SignRankVsDiscrepancyAtlasPackage : Prop where
  -- Explicit sign-rank upper bound `signRank (sgnMatrix (hhlBool N)) ≤ 3`.
  sign_rank_le_three : type_of% @hhlBool_signRank_le_three
  -- Constant `4`-bit private-coin `UPP` protocol via Paturi–Simon.
  upp_cost_four : type_of% @hhlBool_hasUPPCost_four
  -- Dyadic HHL '20 family membership `hhlFamily ∈ UPP^{cc}`.
  family_in_uppcc : type_of% @hhlFamily_in_uppcc
  -- Generalized discrepancy lower bound for public-coin randomized protocols.
  rand_rect_disc_lb : type_of% @randProtocol_rectDisc_lb
  -- Discrepancy lower bound for bounded-error `HasBPPCost`.
  bpp_rect_disc_lb : type_of% @hasBPPCost_rectDisc_lb
  -- Discrepancy lower bound for weakly unbounded-error `HasPPCost`.
  pp_rect_disc_lb : type_of% @hasPPCost_rectDisc_lb
  -- Bertrand prime `p ∈ [6N² + 1, 12N²]` for wrap-around-free modular embedding.
  bertrand_hhl_prime : type_of% @exists_hhl_prime
  -- Exact wrap-around-free `ℤ → ZMod p` shift identity for `hhlPlusZ`/`hhlMinusZ`.
  wrap_around_free : type_of% @hhl_wrap_around_free
  -- Exact rectangle correlation formula as a modular `2N`-shift sum.
  rect_corr_shift_sum : type_of% @hhlHardDist_rectCorr_eq_shift_sum
  -- Reduction from hard-distribution rectangle discrepancy to average modular shift TV.
  rect_disc_shift_tv : type_of% @hhlHardDist_rectDisc_le_shift_tv
  -- Section 3 sign-rank-`1` discrepancy floor (`≥ 1 / 4` under every distribution).
  sign_rank_one_floor : type_of% @signRank_one_rectDisc_ge_quarter
  -- Finite rational Pythagorean planar rotation avoiding all coordinate axes.
  pyth_rot_nonvanishing : type_of% @exists_nonvanishing_pythRot
  -- Section 3 `O(log n · log log n)` public-coin `BPP` protocol for every sign-rank-`≤ 2` matrix.
  sign_rank_two_bpp : type_of% @signRank_two_hasBPPCost
  -- Section 3 `n^{-O(log log n)}` universal discrepancy floor for sign-rank-`≤ 2` matrices.
  sign_rank_two_disc_floor : type_of% @signRank_two_rectDisc_lb
  -- Discrete Fourier inversion on `ZMod p`.
  fourier_inversion_zp : type_of% @fourier_inversion
  -- Discrete Parseval identity on `ZMod p`.
  fourier_parseval_zp : type_of% @fourier_parseval
  -- HHL '20 Lemma 9: factored Fourier coefficient formula for `nuXB`.
  lemma9_fourier_coeff : type_of% @hhl20_lemma9_nuXB_fourierCoeff
  -- HHL '20 Claim 12: discrete Abel summation by parts on finite sets.
  claim12_summation_by_parts : type_of% @hhl20_claim12_summation_by_parts.{0}
  -- Machine-checked counterexample to the published Lemma 11 `i < ‖a‖_p` slip (`N=5, p=179, a=60`).
  published_lemma11_slip : type_of% @published_lemma11_slip_counterexample
  -- Repaired small-residue cardinality bound `|S_k| ≤ 3Nk / p + 4k / a`.
  small_residue_card_bound : type_of% @card_smallResidueSet_le
  -- Repaired Lemma 11 tail sum using `r'(y) = max ‖ay‖_p M`.
  lemma11_repaired_tail : type_of% @sum_inv_zpDist_outside_le
  -- Tight Lemma 11 geometric-sum bound (`61 · a · H_p` and `7 · (p / a) · H_p`).
  lemma11_geom_tight : type_of% @hhl20_lemma11_geom_bound_tight
  -- Lemma 11 full `ZMod p` Dirichlet-kernel ratio sum bound.
  lemma11_zp_ratio_sum : type_of% @hhl20_lemma11_zp_ratio_sum
  -- Lemma 13: product-set uniformity in `ZMod p`.
  lemma13_product_set : type_of% @hhl20_lemma13_product_set_uniformity
  -- Lemma 10: tight `E_a^B` frequency-energy upper bound.
  lemma10_EaB_tight : type_of% @hhl20_lemma10_EaB_tight
  -- Lemma 8 (sharp constant `C₀ = 635`): Parseval shift total-variation bound.
  lemma8_shift_tv_635 : type_of% @hhl20_lemma8_shift_tv_bound
  -- Lemma 8 (`C₀ = 2257` explicit constant corollary).
  lemma8_shift_tv_2257 : type_of% @hhl20_lemma8_shift_tv_bound_2257
  -- Theorem 7 (sharp constant `3810`): `Disc_ν(hhlBool N) ≤ 3810 · (1 + log(12 N²)) / √N`.
  theorem7_hard_dist_disc : type_of% @hhl20_theorem7_hardDist_rectDisc
  -- Theorem 7 (`C₀ = 2257` constant `13542` corollary).
  theorem7_hard_dist_disc_2257 : type_of% @hhl20_theorem7_hardDist_rectDisc_2257
  -- Theorem 4: dyadic sign-rank `≤ 3` vs. `7620 · m · 2^(-m / 8)` discrepancy.
  theorem4_dyadic_disc : type_of% @hhl20_theorem4_dyadic_discrepancy
  -- Exact sign-rank `3` floor `signRank (sgnMatrix (hhlBool N)) = 3` for all `N ≥ 2 ^ 200`.
  exact_sign_rank_three : type_of% @hhlBool_signRank_eq_three
  -- Exact sign-rank `3` on the dyadic family for all `n ≥ 199`.
  family_exact_sign_rank_three : type_of% @hhlFamily_signRank_eq_three
  -- Exponential `PP` communication lower bound on `hhlFamily.fn n`.
  pp_cost_exp_lb : type_of% @hhl20_pp_cost_exp_lb
  -- Linear `Ω(n)` `PP` communication lower bound (`n ≤ 8 * c` for `n ≥ 78`).
  pp_cost_omega_n : type_of% @hhl20_pp_cost_omega_n
  -- Linear `Ω(n)` `BPP` communication lower bound (`n ≤ 4 * c` for `n ≥ 85`).
  bpp_cost_omega_n : type_of% @hhl20_bpp_cost_omega_n
  -- Non-membership `hhlFamily ∉ PP^{cc}`.
  family_not_in_ppcc : type_of% @hhlFamily_not_in_ppcc
  -- Non-membership `hhlFamily ∉ BPP^{cc}`.
  family_not_in_bppcc : type_of% @hhlFamily_not_in_bppcc
  -- Corollary 5: unconditional strict separation `PP^{cc} ⊊ UPP^{cc}`.
  corollary5_ppcc_lt_uppcc : type_of% @hhl20_corollary5_ppcc_strict_subset_uppcc
  -- Additive `ε`-approximate rank to multiplicative `α`-approximate rank bridge.
  approx_to_alpha_approx : type_of% @hasApproxRankLe_to_hasAlphaApproxRankLe
  -- Existence of a nonzero `rank × rank` determinant minor for every real matrix.
  nonzero_rank_minor : type_of% @exists_nonzero_minor_of_rank
  -- Elementary Cramer max-determinant unit-ball SDP factorization.
  cramer_max_det_sdp : type_of% @cramer_max_det_sdp_factorization
  -- Zero-black-box `rk_α ≥ 1 / (576 · α · Disc_μ(f))` lower bound via Grothendieck `576`.
  alpha_approx_disc_lb : type_of% @alphaApproxRank_rectDisc_lb
  -- Additive `ε`-approximate rank lower bound `(1 - ε) / (576 · (1 + ε) · Disc_μ(f))`.
  approx_rank_disc_lb : type_of% @approxRank_rectDisc_lb
  -- Exponential `α`-approximate rank lower bound `Ω(2^{m / 8} / (α · m))` despite sign-rank `3`.
  alpha_approx_exponential_lb : type_of% @hhl20_alphaApproxRank_exponential_lb

/-- **Grand Atlas (`hhl20_signRank_vs_discrepancy_grand_atlas`):** Every theorem in
`HHL20SignRankVsDiscrepancyAtlasPackage` holds unconditionally from `{propext, Classical.choice,
Quot.sound}`. -/
theorem hhl20_signRank_vs_discrepancy_grand_atlas : HHL20SignRankVsDiscrepancyAtlasPackage where
  sign_rank_le_three := @hhlBool_signRank_le_three
  upp_cost_four := @hhlBool_hasUPPCost_four
  family_in_uppcc := @hhlFamily_in_uppcc
  rand_rect_disc_lb := @randProtocol_rectDisc_lb
  bpp_rect_disc_lb := @hasBPPCost_rectDisc_lb
  pp_rect_disc_lb := @hasPPCost_rectDisc_lb
  bertrand_hhl_prime := @exists_hhl_prime
  wrap_around_free := @hhl_wrap_around_free
  rect_corr_shift_sum := @hhlHardDist_rectCorr_eq_shift_sum
  rect_disc_shift_tv := @hhlHardDist_rectDisc_le_shift_tv
  sign_rank_one_floor := @signRank_one_rectDisc_ge_quarter
  pyth_rot_nonvanishing := @exists_nonvanishing_pythRot
  sign_rank_two_bpp := @signRank_two_hasBPPCost
  sign_rank_two_disc_floor := @signRank_two_rectDisc_lb
  fourier_inversion_zp := @fourier_inversion
  fourier_parseval_zp := @fourier_parseval
  lemma9_fourier_coeff := @hhl20_lemma9_nuXB_fourierCoeff
  claim12_summation_by_parts := @hhl20_claim12_summation_by_parts.{0}
  published_lemma11_slip := @published_lemma11_slip_counterexample
  small_residue_card_bound := @card_smallResidueSet_le
  lemma11_repaired_tail := @sum_inv_zpDist_outside_le
  lemma11_geom_tight := @hhl20_lemma11_geom_bound_tight
  lemma11_zp_ratio_sum := @hhl20_lemma11_zp_ratio_sum
  lemma13_product_set := @hhl20_lemma13_product_set_uniformity
  lemma10_EaB_tight := @hhl20_lemma10_EaB_tight
  lemma8_shift_tv_635 := @hhl20_lemma8_shift_tv_bound
  lemma8_shift_tv_2257 := @hhl20_lemma8_shift_tv_bound_2257
  theorem7_hard_dist_disc := @hhl20_theorem7_hardDist_rectDisc
  theorem7_hard_dist_disc_2257 := @hhl20_theorem7_hardDist_rectDisc_2257
  theorem4_dyadic_disc := @hhl20_theorem4_dyadic_discrepancy
  exact_sign_rank_three := @hhlBool_signRank_eq_three
  family_exact_sign_rank_three := @hhlFamily_signRank_eq_three
  pp_cost_exp_lb := @hhl20_pp_cost_exp_lb
  pp_cost_omega_n := @hhl20_pp_cost_omega_n
  bpp_cost_omega_n := @hhl20_bpp_cost_omega_n
  family_not_in_ppcc := @hhlFamily_not_in_ppcc
  family_not_in_bppcc := @hhlFamily_not_in_bppcc
  corollary5_ppcc_lt_uppcc := @hhl20_corollary5_ppcc_strict_subset_uppcc
  approx_to_alpha_approx := @hasApproxRankLe_to_hasAlphaApproxRankLe
  nonzero_rank_minor := @exists_nonzero_minor_of_rank
  cramer_max_det_sdp := @cramer_max_det_sdp_factorization
  alpha_approx_disc_lb := @alphaApproxRank_rectDisc_lb
  approx_rank_disc_lb := @approxRank_rectDisc_lb
  alpha_approx_exponential_lb := @hhl20_alphaApproxRank_exponential_lb


/-! ## Section 2: Communication-Complexity & Sign-Rank Lineage Bridge (Peano-Free) -/

/-- **Unconditional Communication-Complexity & Sign-Rank Lineage Bridge (Peano-Free):**
Connects Hatami–Hosseini–Lovett's sharp sign-rank `3` vs. discrepancy phase transition and
unconditional `PP^{cc} ⊊ UPP^{cc}` separation (`doi:10.4230/LIPIcs.CCC.2020.18`) with:
1. Babai–Frankl–Simon's complete unconditional communication complexity hierarchy
   (`bfs86_complete_separation_landscape`, `doi:10.1109/SFCS.1986.15`), upgrading `PP^{cc} ⊆ UPP^{cc}`
   to the strict separation `PP^{cc} ⊊ UPP^{cc}` at optimal sign-rank `3`;
2. Razborov–Sherstov's depth-`3` `AC⁰` exponential sign-rank and `AC⁰ ⊈ UPP^{polylog}` separation
   (`doi:10.1137/080744037`);
3. Sherstov's Pattern Matrix Method grand atlas (`doi:10.1137/080733644`);
4. Sudakov–Tomon's elementary Rademacher–Grothendieck matrix discrepancy inequality
   (`grothendieck_rect_discrepancy`, `doi:10.1007/s10107-024-02117-9`), which directly powers our
   zero-black-box `rk_α ≥ 1 / (576 · α · Disc_μ(f))` separation. -/
theorem hhl20_complete_communication_and_signRank_landscape :
    HHL20SignRankVsDiscrepancyAtlasPackage ∧
    type_of% @PNP.BFS86CommClassSeparationsTheorem.bfs86_complete_separation_landscape ∧
    type_of% @PNP.RS10AC0SignRankLowerBoundTheorem.rs10_theorem_1_1_ac0_signRank_lb ∧
    type_of% @PNP.RS10AC0SignRankLowerBoundTheorem.rs10_ac0_not_in_polylog_upp ∧
    type_of% @PNP.PatternMatrixMethodSherstovAtlas.pattern_matrix_method_sherstov_grand_atlas ∧
    type_of% @PNP.SudakovTomonMatrixDiscrepancyCore.grothendieck_rect_discrepancy.{0, 0} :=
  ⟨hhl20_signRank_vs_discrepancy_grand_atlas,
    @PNP.BFS86CommClassSeparationsTheorem.bfs86_complete_separation_landscape,
    @PNP.RS10AC0SignRankLowerBoundTheorem.rs10_theorem_1_1_ac0_signRank_lb,
    @PNP.RS10AC0SignRankLowerBoundTheorem.rs10_ac0_not_in_polylog_upp,
    @PNP.PatternMatrixMethodSherstovAtlas.pattern_matrix_method_sherstov_grand_atlas,
    @PNP.SudakovTomonMatrixDiscrepancyCore.grothendieck_rect_discrepancy.{0, 0}⟩


/-! ## Section 3: Peano-Free Complexity-Barriers & Bounded-Arithmetic Bridge -/

/-- **Peano-Free Complexity-Barriers & Bounded-Arithmetic Bridge:**
Situates the Hatami–Hosseini–Lovett sign-rank-`3` vs. discrepancy separation and `PP^{cc} ⊊ UPP^{cc}`
alongside the repository's four Peano-free complexity barriers and bounded-arithmetic unprovability
theorems:
1. Razborov–Rudich Natural Proofs (`razborov_rudich_natural_proofs_barrier`,
   `firstHardTable_useful_yet_anti_large`);
2. Aaronson–Wigderson Algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`);
3. Indirect-Diagonalization Time-Space Ceiling (`compileTableauWord_quartic_lower_bound`,
   `indirect_diag_ceiling_barrier`);
4. Williams' Algorithmic SAT-to-Circuit Bridge (`williams_faster_sat_implies_circuit_lower_bound`),
   Pich's `V⁰` / `VTC⁰` / `VNC¹` witnessing & refutation-resistance unprovability
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`), and choice-free constructive separations
   (`unconditional_constructive_separations_choice_free`). -/
theorem hhl20_peano_free_four_barriers_and_bounded_arith_bridge :
    HHL20SignRankVsDiscrepancyAtlasPackage ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨hhl20_signRank_vs_discrepancy_grand_atlas,
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
    @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
    @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
    @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
    @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
    @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
    @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩


/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`hhl20_grand_barrier_and_escape_capstone`):**
Combines the unconditional Hatami–Hosseini–Lovett sign-rank `3` vs. discrepancy grand atlas,
unconditional `PP^{cc} ⊊ UPP^{cc}`, and exponential `α`-approximate rank lower bound with the
repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem hhl20_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    HHL20SignRankVsDiscrepancyAtlasPackage ∧
    type_of% @PNP.BFS86CommClassSeparationsTheorem.bfs86_complete_separation_landscape ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨hhl20_signRank_vs_discrepancy_grand_atlas,
    @PNP.BFS86CommClassSeparationsTheorem.bfs86_complete_separation_landscape,
    @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.HHL20SignRankVsDiscrepancyAtlas
