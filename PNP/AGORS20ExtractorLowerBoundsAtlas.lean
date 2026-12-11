/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AGORS20TiltedProductSomewhereExtCore
import PNP.AGORS20HammingBallStrongExtCore
import PNP.AGORS20CyclicShiftAndRandomFuncTheorem
import PNP.Vadhan04AveragingSamplerCore
import PNP.BIW06FewSourceExtractorTheorem
import PNP.Zuck07DisperserAndFGLSSCore
import PNP.GUV09CondenserAndExtractorTheorem
import PNP.Trev01NWExtractorTheorem
import PNP.NisanZuckermanExtractorCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: AGORS '20 Extractor Lower Bounds, Disproofs & Barriers

This module is the **zero-Mathlib (`0` `import Mathlib.*`) `Type 0` grand atlas** unifying the
four-module formalization of Divesh Aggarwal, Siyao Guo, Maciej Obremski, João Ribeiro, and Noah
Stephens-Davidowitz, *"Extractor Lower Bounds, Revisited"*, **APPROX/RANDOM 2020**
(`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.1`, and full ECCC report
`https://eccc.weizmann.ac.il/report/2019/173/` containing Section 5), verified against only the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture Across the Four Modules

1. `PNP.AGORS20TiltedProductSomewhereExtCore`: General conditioning (`Lemma 1` with explicit
   support guard `[AGORS20-E1]` `A(F(x)) ≥ 2 ^ (-n) > 0`), tilted product distribution `P^{z, γ}`,
   repaired signed `Lemma 4` and LIPIcs Appendix A (`[AGORS20-E2]`: exact signed bias
   `(-1)^{z*_i} 𝔼[(-1)^{a_i}] ≥ γ` plus explicit counterexample `counterexLem4Ext` refuting the
   unsigned ECCC eq. (15) formulation), somewhere-extractor lower bound `Theorem 1`
   (`D ≥ (ln 2 / 2) * (n - k) / ε`), repaired probable-extractor lower bound `Theorem 5`
   (`⌈δ * D⌉ ≥ (ln 2 / 2) * (n - k) / ε`), and **Nuclear Disproof No. 1 (`[AGORS20-E3]`)**
   refuting published unrounded `Theorem 5` at `(n = 2, k = 1, D = 2, ε = 1/4, δ = 51/100)`.
2. `PNP.AGORS20HammingBallStrongExtCore`: Exact Hamming-ball geometry and volume, inlined
   zero-Stirling Inverse Chernoff `Lemma 2` via `4 * D * choose D (D / 2) ^ 2 ≥ 4 ^ D` and
   `(1 - x) / (1 + x) ≥ exp(-7 * x / 2)` on `[0, 3/4]` (`[AGORS20-E5]`, zero external `[KY15]`),
   Hamming-ball averaging `Lemma 5` and `L₁` bias `Lemma 6`, and the tight Radhakrishnan–Ta-Shma
   strong-extractor lower bound `Theorem 4` (`D ≥ (ln 2 / 18) * (n - k) / ε ^ 2` for
   `n - k ≥ 39`, `[AGORS20-E6]`), upgrading `GUV09CondenserAndExtractorTheorem` and
   `Trev01NWExtractorTheorem`.
3. `PNP.AGORS20CyclicShiftAndRandomFuncTheorem`: Explicit cyclic-shift somewhere extractor
   `Theorem 2` and `Corollary 1` (`ε ≥ 2 ^ (-(k + 1))`, `E = ⌈2 ^ n / (2 * 2 ^ k * ε)⌉`,
   `D = E + 1`, `bmod (2 * E)`), **Nuclear Disproof No. 2 (`[AGORS20-E4]`)** universally refuting
   the published threshold `ε = 1 / (2 * (1 + 2 ^ k))` for every `n > k ≥ 1`, random-function lower
   bounds `Theorems 3` and `6` (`Lemmas 8` and `9` plus repaired `⌈δ * D⌉`, `[AGORS20-E6]`), inlined
   `[DO03]` upper bound `Theorem 7` with explicit constants `(c₁ = 3, c₂ = 8)` via Hoeffding plus
   Krein–Milman fixed-`S` convexity (`[AGORS20-E7]`), and concrete plus unbounded explicit-beats-random
   separations (`Θ(1 / ε)` vs. `Ω(1 / ε²)`).
4. `PNP.AGORS20ExtractorLowerBoundsAtlas` (this module): `Type 0` master atlas bundling Pillars
   1–4, live bridges across `GUV09`, `Trev01`, `Vadhan04`, `BIW06`, `Zuck07`, and
   `NisanZuckerman`, Peano-free complexity-barrier exports (`AlgebrizationBarrier`,
   `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis`), and isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly on
   `agors20_peano_consistent_grand_barrier_capstone`.

## Honest Scope Notes

- Published errata `[AGORS20-E1]` through `[AGORS20-E7]` are explicitly proved and documented in
  the Lean statements rather than silently elided; in particular `agors20_theorem7_random_func_probable_ub`
  carries `hk : k < n` (matching `Corollary 1` and ruling out vacuous `n = k = 0`).
- Every extractor bound, counterexample, and bridge inside `AGORS20ExtractorLowerBoundsMasterAtlas`
  is completely unconditional and Peano-free.
-/

set_option autoImplicit false

namespace PNP.AGORS20ExtractorLowerBoundsAtlas

open PNP.AGORS20TiltedProductSomewhereExtCore
open PNP.AGORS20HammingBallStrongExtCore
open PNP.AGORS20CyclicShiftAndRandomFuncTheorem

/-! ## Section 1: Live Zero-Mathlib Bridges Across Repository Extractor Modules -/

/-- **Live `Vadhan04` + `GUV09` + `AGORS20` `Theorem 4` Bridge:**
every `Vadhan04AveragingSamplerCore.IsStrongExtractor` acting on `Fin d → Bool` seeds, `Fin n → Bool`
sources, and `Fin r → Bool` outputs (`1 ≤ r`, `k ≤ n`, `39 ≤ n - k`, `ε < 1 / 2`) inherits the
tight `AGORS20` Radhakrishnan–Ta-Shma `1 / ε²` seed-length bound
`0 < ε ∧ (Real.log 2 / 18) * (n - k) / ε ^ 2 ≤ 2 ^ d`. -/
theorem vadhan04_strongExtractor_rt00_seed_upgrade {n d r k : Nat} {ε : ℚ}
    (hk : k ≤ n) (hg39 : 39 ≤ n - k) (hr : 1 ≤ r) (hε : ε < 1 / 2)
    (Ext : (Fin d → Bool) → (Fin n → Bool) → (Fin r → Bool))
    (hExt : PNP.Vadhan04AveragingSamplerCore.IsStrongExtractor Ext k ε) :
    0 < ε ∧ (Real.log 2 / 18) * ((n - k : ℕ) : ℝ) / ((ε : ℝ) ^ 2) ≤ (2 : ℝ) ^ d :=
  guv09_strong_extractor_rt00_seed_upgrade hk hg39 hr hε (fun x s => Ext s x) fun X hX => by
    rw [PNP.GUV09CondenserAndExtractorTheorem.strongExtOutput_eq_lhlJointDist]
    exact hExt X hX

/-- **Live `Vadhan04` Two-Sided Sampler Bridge:**
every strong `(k, ε)`-extractor `Ext : Fin t → α → β` directly yields a two-sided averaging sampler
whose empirical average deviates from `avgVal f` by more than `ε` with probability at most
`2 * 2 ^ k / |α|`. -/
theorem vadhan04_strongExtractor_to_twoSidedAvgSampler {t k : Nat} [NeZero t]
    {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] [DecidableEq α] [DecidableEq β]
    (Ext : Fin t → α → β) {ε : ℚ}
    (hExt : PNP.Vadhan04AveragingSamplerCore.IsStrongExtractor Ext k ε) :
    ∀ f : β → ℚ, (∀ y : β, 0 ≤ f y ∧ f y ≤ 1) →
      PNP.NisanZuckermanExtractorCore.probEvent (PNP.NisanZuckermanExtractorCore.unifDist α)
        (fun x => decide (ε < |PNP.Vadhan04AveragingSamplerCore.sampleAvg
          (fun x j => Ext j x) f x - PNP.Vadhan04AveragingSamplerCore.avgVal f|)) ≤
        2 * ((2 : ℚ) ^ k / (Fintype.card α : ℚ)) :=
  PNP.Vadhan04AveragingSamplerCore.extractor_to_twoSidedAvgSampler Ext hExt.toIsExtractor

/-- **Live `NisanZuckerman` `2`-Universal LHL -> `Vadhan04.IsStrongExtractor` Bridge:**
any exact `2`-universal hash family `H : σ → α → γ` with `|γ| ≤ 2 ^ m` and `m + 2 * t ≤ k` is a
`Vadhan04AveragingSamplerCore.IsStrongExtractor` with error `1 / 2 ^ (t + 1)`. -/
theorem twoUniversal_lhl_to_vadhan04_strongExtractor {σ α γ : Type}
    [Fintype σ] [Fintype α] [Fintype γ] [Nonempty σ] [Nonempty γ]
    [DecidableEq σ] [DecidableEq α] [DecidableEq γ]
    (H : σ → α → γ) (hU : PNP.NisanZuckermanExtractorCore.IsAlmostTwoUniversal H 0)
    {m k t : Nat} (hG : Fintype.card γ ≤ 2 ^ m) (hmk : m + 2 * t ≤ k) :
    PNP.Vadhan04AveragingSamplerCore.IsStrongExtractor H k ((1 : ℚ) / (2 : ℚ) ^ (t + 1)) :=
  fun D hmin => PNP.NisanZuckermanExtractorCore.twoUniversal_lhl_minEntropy H hU D hmin hG hmk

/-! ## Section 2: Monomorphic `Type 0` Grand Atlas Record -/

/-- Monomorphic `Type 0` master atlas bundling all four pillars of AGORS '20 (conditioning and
tilted-product bounds for somewhere and probable extractors, zero-Stirling Inverse Chernoff `RT00`
`1 / ε²` strong-extractor bound, cyclic-shift somewhere extractor, random-function upper and lower
bounds with inlined `[DO03]` proof, explicit-beats-random separations, `[AGORS20-E1]`–`[AGORS20-E7]`
errata proofs and Nuclear Disproofs No. 1–2, plus live bridges across `GUV09`, `Trev01`, `Vadhan04`,
`BIW06`, `Zuck07`, and `NisanZuckerman`, and the Peano-free four-barrier exports). -/
structure AGORS20ExtractorLowerBoundsMasterAtlas : Type where
  -- Pillar I: `AGORS20TiltedProductSomewhereExtCore`.
  strong_to_probable : type_of% @IsStrongExtractor.toIsProbableExtractor
  probable_to_strong : type_of% @IsProbableExtractor.toIsStrongExtractor
  probable_restrict_somewhere : type_of% @IsProbableExtractor.restrict_isSomewhereExtractor
  unifPushforward_support_guard : type_of% @unifPushforward_self_ge_inv_two_pow
  conditioning_lemma : type_of% @agors20_conditioning_lemma
  tiltedProd_ratio : type_of% @tiltedProd_ratio_le
  tiltedProd_signed_bias : type_of% @tiltedProd_signed_bias_ge
  refute_unsigned_lemma4 : type_of% @refute_unsigned_lemma4_eccc_eq15
  theorem1_somewhere_lb : type_of% @agors20_theorem1_somewhere_extractor_lb
  theorem5_probable_lb_repaired : type_of% @agors20_theorem5_repaired_probable_extractor_lb
  theorem5_half_unrounded : type_of% @agors20_theorem5_half_unrounded_of_ge_one
  refute_published_theorem5 : type_of% @refute_published_theorem5_unrounded
  -- Pillar II: `AGORS20HammingBallStrongExtCore`.
  hammingBall_volume_exact : type_of% @hammingBall_card_eq_vol
  inverse_chernoff_lemma2 : type_of% @agors20_inverse_chernoff_lemma2
  hammingBall_avg_bias : type_of% @hammingBallCondDist_avg_tvDist_ge
  strong_to_somewhere : type_of% @IsStrongExtractor.toIsSomewhereExtractor
  theorem4_rt00_strong_lb : type_of% @agors20_theorem4_rt00_strong_extractor_lb
  guv09_strong_to_agors20 : type_of% @guv09_isStrongExtractor_to_agors20
  guv09_rt00_seed_upgrade : type_of% @guv09_strong_extractor_rt00_seed_upgrade
  trev01_rt00_seed_upgrade : type_of% @trev01_strong_extractor_rt00_seed_upgrade
  -- Pillar III: `AGORS20CyclicShiftAndRandomFuncTheorem`.
  theorem2_cyclic_shift : type_of% @agors20_theorem2_cyclic_shift_somewhere_ext
  corollary1_cyclic_shift_gap : type_of% @agors20_corollary1_cyclic_shift_sharp_gap
  refute_published_theorem2 : type_of% @refute_published_theorem2_threshold
  randomFunc_lemma8_badSet : type_of% @randomFunc_badSet_size_prob
  randomFunc_lemma9_badCoord : type_of% @randomFunc_bad_coord_prob_given_set
  theorem3_random_func_somewhere_lb : type_of% @agors20_theorem3_random_func_somewhere_lb
  theorem6_random_func_probable_lb : type_of% @agors20_theorem6_random_func_probable_lb
  theorem7_random_func_probable_ub : type_of% @agors20_theorem7_random_func_probable_ub
  explicit_beats_random_concrete : type_of% @agors20_explicit_beats_random_separation
  explicit_beats_random_unbounded : type_of% @agors20_explicit_beats_random_unbounded_gap
  -- Pillar IV: Live repository extractor & sampler bridges.
  vadhan04_rt00_seed_upgrade_bridge : type_of% @vadhan04_strongExtractor_rt00_seed_upgrade
  vadhan04_strong_to_twoSided_sampler : type_of% @vadhan04_strongExtractor_to_twoSidedAvgSampler
  vadhan04_extractor_to_twoSided_sampler :
    type_of% @PNP.Vadhan04AveragingSamplerCore.extractor_to_twoSidedAvgSampler
  vadhan04_avgSampler_to_extractor :
    type_of% @PNP.Vadhan04AveragingSamplerCore.avgSampler_to_extractor
  biw06_one_source_bit_impossible :
    type_of% @PNP.BIW06FewSourceExtractorTheorem.biw06_one_source_extractor_impossible
  biw06_one_source_multibit_impossible :
    type_of% @PNP.BIW06FewSourceExtractorTheorem.biw06_one_source_multibit_impossible
  zuck07_extractor_disperser :
    type_of% @PNP.Zuck07DisperserAndFGLSSCore.extractor_isDisperser
  zuck07_disperser_clique_gap :
    type_of% @PNP.Zuck07DisperserAndFGLSSCore.zuck07_disperser_fglss_clique_gap
  zuck07_disperser_chromatic_gap :
    type_of% @PNP.Zuck07DisperserAndFGLSSCore.zuck07_disperser_chromatic_graph_gap
  guv09_rtz_seed_lower_bound :
    type_of% @PNP.GUV09CondenserAndExtractorTheorem.rtz_strong_extractor_seed_lower_bound
  guv09_minEntropy_conservation :
    type_of% @PNP.GUV09CondenserAndExtractorTheorem.extractor_minEntropy_conservation
  trev01_rts_seed_lower_bound :
    type_of% @PNP.Trev01NWExtractorTheorem.rts_seed_length_lower_bound
  trev01_rts_log_lower_bound :
    type_of% @PNP.Trev01NWExtractorTheorem.rts_seed_length_log_lower_bound
  nz_twoUniversal_lhl_bridge : type_of% @twoUniversal_lhl_to_vadhan04_strongExtractor
  nz_toeplitzHash_lhl : type_of% @PNP.NisanZuckermanExtractorCore.toeplitzHash_lhl
  nz_almostTwoUniversal_colProb :
    type_of% @PNP.NisanZuckermanExtractorCore.almostTwoUniversal_colProb_le
  nz_minEntropy_conditioning_bounded :
    type_of% @PNP.NisanZuckermanExtractorCore.minEntropy_conditioning_bounded_side
  -- Pillar V: Peano-free complexity-barrier exports.
  algebrization_two_way_barrier :
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  three_barriers_p_vs_np :
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  natural_proofs_barrier :
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier
  firstHardTable_anti_large :
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large
  compileTableau_non_extensional :
    type_of% @PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  switchedHardTable_collapses :
    type_of% @PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff
  vtc0_unprovability :
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
  vnc1_unprovability :
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
  bounded_arith_witnessing_contrast :
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  unconditional_choice_free_seps :
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  seven_way_not_inP_sat :
    type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence

/-- Canonical Peano-free `Type 0` master witness instantiating `AGORS20ExtractorLowerBoundsMasterAtlas`. -/
def agors20_extractor_lower_bounds_master_atlas : AGORS20ExtractorLowerBoundsMasterAtlas where
  strong_to_probable := @IsStrongExtractor.toIsProbableExtractor
  probable_to_strong := @IsProbableExtractor.toIsStrongExtractor
  probable_restrict_somewhere := @IsProbableExtractor.restrict_isSomewhereExtractor
  unifPushforward_support_guard := @unifPushforward_self_ge_inv_two_pow
  conditioning_lemma := @agors20_conditioning_lemma
  tiltedProd_ratio := @tiltedProd_ratio_le
  tiltedProd_signed_bias := @tiltedProd_signed_bias_ge
  refute_unsigned_lemma4 := @refute_unsigned_lemma4_eccc_eq15
  theorem1_somewhere_lb := @agors20_theorem1_somewhere_extractor_lb
  theorem5_probable_lb_repaired := @agors20_theorem5_repaired_probable_extractor_lb
  theorem5_half_unrounded := @agors20_theorem5_half_unrounded_of_ge_one
  refute_published_theorem5 := @refute_published_theorem5_unrounded
  hammingBall_volume_exact := @hammingBall_card_eq_vol
  inverse_chernoff_lemma2 := @agors20_inverse_chernoff_lemma2
  hammingBall_avg_bias := @hammingBallCondDist_avg_tvDist_ge
  strong_to_somewhere := @IsStrongExtractor.toIsSomewhereExtractor
  theorem4_rt00_strong_lb := @agors20_theorem4_rt00_strong_extractor_lb
  guv09_strong_to_agors20 := @guv09_isStrongExtractor_to_agors20
  guv09_rt00_seed_upgrade := @guv09_strong_extractor_rt00_seed_upgrade
  trev01_rt00_seed_upgrade := @trev01_strong_extractor_rt00_seed_upgrade
  theorem2_cyclic_shift := @agors20_theorem2_cyclic_shift_somewhere_ext
  corollary1_cyclic_shift_gap := @agors20_corollary1_cyclic_shift_sharp_gap
  refute_published_theorem2 := @refute_published_theorem2_threshold
  randomFunc_lemma8_badSet := @randomFunc_badSet_size_prob
  randomFunc_lemma9_badCoord := @randomFunc_bad_coord_prob_given_set
  theorem3_random_func_somewhere_lb := @agors20_theorem3_random_func_somewhere_lb
  theorem6_random_func_probable_lb := @agors20_theorem6_random_func_probable_lb
  theorem7_random_func_probable_ub := @agors20_theorem7_random_func_probable_ub
  explicit_beats_random_concrete := @agors20_explicit_beats_random_separation
  explicit_beats_random_unbounded := @agors20_explicit_beats_random_unbounded_gap
  vadhan04_rt00_seed_upgrade_bridge := @vadhan04_strongExtractor_rt00_seed_upgrade
  vadhan04_strong_to_twoSided_sampler := @vadhan04_strongExtractor_to_twoSidedAvgSampler
  vadhan04_extractor_to_twoSided_sampler :=
    @PNP.Vadhan04AveragingSamplerCore.extractor_to_twoSidedAvgSampler
  vadhan04_avgSampler_to_extractor :=
    @PNP.Vadhan04AveragingSamplerCore.avgSampler_to_extractor
  biw06_one_source_bit_impossible :=
    @PNP.BIW06FewSourceExtractorTheorem.biw06_one_source_extractor_impossible
  biw06_one_source_multibit_impossible :=
    @PNP.BIW06FewSourceExtractorTheorem.biw06_one_source_multibit_impossible
  zuck07_extractor_disperser :=
    @PNP.Zuck07DisperserAndFGLSSCore.extractor_isDisperser
  zuck07_disperser_clique_gap :=
    @PNP.Zuck07DisperserAndFGLSSCore.zuck07_disperser_fglss_clique_gap
  zuck07_disperser_chromatic_gap :=
    @PNP.Zuck07DisperserAndFGLSSCore.zuck07_disperser_chromatic_graph_gap
  guv09_rtz_seed_lower_bound :=
    @PNP.GUV09CondenserAndExtractorTheorem.rtz_strong_extractor_seed_lower_bound
  guv09_minEntropy_conservation :=
    @PNP.GUV09CondenserAndExtractorTheorem.extractor_minEntropy_conservation
  trev01_rts_seed_lower_bound :=
    @PNP.Trev01NWExtractorTheorem.rts_seed_length_lower_bound
  trev01_rts_log_lower_bound :=
    @PNP.Trev01NWExtractorTheorem.rts_seed_length_log_lower_bound
  nz_twoUniversal_lhl_bridge := @twoUniversal_lhl_to_vadhan04_strongExtractor
  nz_toeplitzHash_lhl := @PNP.NisanZuckermanExtractorCore.toeplitzHash_lhl
  nz_almostTwoUniversal_colProb :=
    @PNP.NisanZuckermanExtractorCore.almostTwoUniversal_colProb_le
  nz_minEntropy_conditioning_bounded :=
    @PNP.NisanZuckermanExtractorCore.minEntropy_conditioning_bounded_side
  algebrization_two_way_barrier :=
    @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  three_barriers_p_vs_np :=
    @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  natural_proofs_barrier :=
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier
  firstHardTable_anti_large :=
    @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large
  compileTableau_non_extensional :=
    @PNP.NaturalProofsBarrier.compileTableauWord_non_extensional
  switchedHardTable_collapses :=
    @PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff
  vtc0_unprovability :=
    @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
  vnc1_unprovability :=
    @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
  bounded_arith_witnessing_contrast :=
    @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  unconditional_choice_free_seps :=
    @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  seven_way_not_inP_sat :=
    @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence

/-! ## Section 3: Isolated Peano-Consistent Four-Barrier Capstone -/

/-- **Standalone Peano-Consistent Grand Barrier Capstone:**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly outside
`AGORS20ExtractorLowerBoundsMasterAtlas`, pairing the unconditional `Type 0` AGORS '20 extractor
lower-bounds master package with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
and `AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem agors20_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Nonempty AGORS20ExtractorLowerBoundsMasterAtlas ∧
      type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis ∧
      type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample :=
  ⟨⟨agors20_extractor_lower_bounds_master_atlas⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample⟩

end PNP.AGORS20ExtractorLowerBoundsAtlas
