/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HLY19AbelianChangAndFourierCore
import PNP.HLY19ModularTurnstileSketchCore
import PNP.HLY19ThreePlayerAndApproxSketchTheorem
import PNP.LNW14LinearSketchCollapseCore
import PNP.TurnstileFourierSubgroupCore
import PNP.HHLAffineSubspaceFourierCore
import PNP.CrootSisaskAlmostPeriodCore
import PNP.SandersBogolyubovRuzsaTheorem
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: HLY '19 Optimality of Linear Sketching Under Modular Updates

This **zero-Mathlib (`0` `import Mathlib.*`) `Type 0` master atlas** unifies the formalization of
Kaave Hosseini, Shachar Lovett, and Grigory Yaroslavtsev,
*"Optimality of Linear Sketching Under Modular Updates"*, **CCC 2019**
(`https://doi.org/10.4230/LIPIcs.CCC.2019.13`, `https://doi.org/10.48550/arXiv.1809.09063`),
verified strictly against the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture Across the Four Modules

1. `PNP.HLY19AbelianChangAndFourierCore`: Exact complex-character Fourier analysis over arbitrary
   finite abelian groups `G` (`AddChar G Circle`), annihilator subgroups `annihilatorSubgroup` with
   index bound `[G : H] ≤ m ^ |Γ|` when `G` has exponent `m`, complex-Riesz-product abelian Chang's
   lemma (`abelian_chang_lemma`) plus explicit `ZMod 4` / `ZMod 3` non-binary counterexamples
   (`zmod4_chang_sign_witness`, `zmod3_non_dissociated_riesz_expect`), AM–GM multi-convolution decay
   (`claim20_abelian_multiconv_fourier_decay` with `[HLY19-E1]` Markov disproof
   `claim11_markov_counterexample`), and Farkas/Sion minimax extraction (`yao_minimax_farkas`,
   `yao_minimax_exact_bool`, `yao_minimax_l2_grid`).
2. `PNP.HLY19ModularTurnstileSketchCore`: Deterministic and randomized modular streaming models
   (`ModularAlgo`, `CoordStreamAlgo`, `RandCoordStreamAlgo`) and one-way broadcast reduction
   (`OneWayDetBroadcast`) with `[HLY19-E3]` `x - ∑ y_i` sign fix (`zmod3_sign_fix_counterexample`),
   exact abelian subgroup sketch compression (`hly19_theorem17_abelian_exact_sketch`, `O(c^2 log m)`),
   tight `𝔽₂` subspace collapse (`hly19_theorem8_f2_exact_sketch`, `131072 * (c + 1)^2`), prime-modulus
   `ℤ/pℤ` collapse (`hly19_mod_p_exact_sketch`), quadratic-length modular streaming collapse
   (`hly19_theorem2_xor_streaming` and `hly19_theorem5_mod_p_streaming`, `N = Ω(n^2)` vs. the
   `LNW '14` `2^{2^{\Omega(n)}}` turnstile barrier), and explicit stream-length contrast
   (`hly19_vs_lnw14_stream_length_contrast`).
3. `PNP.HLY19ThreePlayerAndApproxSketchTheorem`: Zero-black-box Schoen–Sisask `L^∞` almost-periodicity
   (`hly19_lemma13_schoen_sisask_linf`, zero `Real.rpow`), distributional and randomized 3-player
   (`N = 2` players + referee) `𝔽₂` `O((c + 1)^4)` collapse (`hly19_theorem12_three_player_f2_sketch`,
   `hly19_theorem3_linear_len_xor_streaming` at length `3 * n`), `L²` approximate modular linear
   sketching (`hly19_theorem18_abelian_l2_approx_sketch`, `hly19_theorem14_f2_l2_approx_sketch`,
   `hly19_theorem7_mod_p_l2_streaming` with error `ε + 6 * 2^{-(N/8)}`) repairing the missing real-part
   bug (`thm14_published_complex_bug_witness`, `[HLY19-E5]`), and Appendix A permutation invariance
   vs. order-sensitive `CoordStreamAlgo` separation plus `INW '94` PRG contrast
   (`hly19_appendixA_prg_and_inw94_contrast`, `[HLY19-E6]`).
4. `PNP.HLY19ModularLinearSketchAtlas` (this module): Concrete `Classical.choice`-free `decide`
   witnesses (including 24-permutation `S_4` invariance over `ZMod 6`), formal `[HLY19-E1]`–`[HLY19-E6]`
   errata and disproof ledger, Peano-free cross-module bridges (`LNW '14`, `TurnstileFourierSubgroup`,
   `Sanders '12`, `Croot–Sisask '10`, `Chang '02`, `ConicalJunta`, `INW '94`), the `Type 0`
   master bundle `HLY19ModularLinearSketchMasterAtlas`, and an isolated Peano-conditional four-barrier
   capstone (`hly19_peano_consistent_grand_barrier_capstone`).

## Verified Crossref DOIs

- `HLY '19` (LIPIcs): `https://doi.org/10.4230/LIPIcs.CCC.2019.13`
- `HLY '19` (arXiv): `https://doi.org/10.48550/arXiv.1809.09063`
- `Chang '02`: `https://doi.org/10.1215/S0012-7094-02-11331-3`
- `Croot–Sisask '10`: `https://doi.org/10.1007/s00039-010-0101-8`
- `Sanders '12`: `https://doi.org/10.2140/apde.2012.5.627`
- `LNW '14`: `https://doi.org/10.1145/2591796.2591812`
- `INW '94`: `https://doi.org/10.1145/195058.195190`
-/

set_option autoImplicit false

namespace PNP.HLY19ModularLinearSketchAtlas

open PNP.HLY19AbelianChangAndFourierCore
open PNP.HLY19ModularTurnstileSketchCore
open PNP.HLY19ThreePlayerAndApproxSketchTheorem

/-! ## Section 1: Concrete `Classical.choice`-Free `decide` Witnesses & `HLY19` Errata Ledger -/

/-- Exact evaluation of a 2-coordinate linear form `2 * x + 3 * y` over non-prime `ZMod 6` along
a stream of `(ZMod 6 × ZMod 6)` updates. -/
def zmod6PairSketchEval (σ : List (ZMod 6 × ZMod 6)) : ZMod 6 :=
  σ.foldl (fun acc xy => acc + 2 * xy.1 + 3 * xy.2) 0

/-- Concrete `decide` witness `1`: verifies exact numerical relationships among `HLY '19`
Theorem 12 constants (`68000000 * 100 ^ 2 * (5 + 1) ^ 4 = threePlayerConst = 881280000000000`)
and exact 3-player vs. `LNW '14` stream-length parameters (`N = 2` broadcast players,
`2 ^ (2 * 3) = 64`). -/
theorem witness_hly19_constant_and_exponent_sanity :
    threePlayerGeneralConst = 68000000 ∧
    threePlayerConst = 881280000000000 ∧
    threePlayerGeneralConst * 100 ^ 2 * (5 + 1) ^ 4 = threePlayerConst ∧
    2 ^ (2 * 3) = 64 := by
  decide

/-- Concrete `decide` witness `2` (`[HLY19-E3]` sign repair): over `ZMod 3`, subtracting the sum of
messages `(1 : ZMod 3) + (0 - 1) = 0` recovers the held-out target `0`, whereas adding `(1 + (0 + 1)) ≠ 0`
fails exact cancellation. -/
theorem witness_zmod3_sign_fix :
    (1 : ZMod 3) + (0 - 1) = 0 ∧ (1 : ZMod 3) + (0 + 1) ≠ 0 := by
  decide

/-- Concrete `decide` witness `3` (`[HLY19-E6]` arrival-order sensitivity): `coordOrderWitness`
evaluates to `true` on `[⟨0, 1⟩, ⟨1, 1⟩]` and `false` on the swapped permutation `[⟨1, 1⟩, ⟨0, 1⟩]`
while `coordFreqSum` agrees on both streams. -/
theorem witness_coordOrderWitness_perm_separation :
    coordOrderWitness.eval [⟨0, 1⟩, ⟨1, 1⟩] = true ∧
    coordOrderWitness.eval [⟨1, 1⟩, ⟨0, 1⟩] = false ∧
    coordFreqSum ([⟨0, 1⟩, ⟨1, 1⟩] : List (CoordUpdate 2 2)) 0 =
      coordFreqSum ([⟨1, 1⟩, ⟨0, 1⟩] : List (CoordUpdate 2 2)) 0 ∧
    coordFreqSum ([⟨0, 1⟩, ⟨1, 1⟩] : List (CoordUpdate 2 2)) 1 =
      coordFreqSum ([⟨1, 1⟩, ⟨0, 1⟩] : List (CoordUpdate 2 2)) 1 := by
  decide

/-- Concrete `decide` witness `4`: all `4! = 24` permutations (`S_4`) of the 4-update `ZMod 6`
modular stream `[(1, 1), (2, 3), (4, 5), (5, 2)]` evaluate identically to `(3 : ZMod 6)` under
`zmod6PairSketchEval`. -/
theorem witness_zmod6_24_permutations_invariant :
    let u0 : ZMod 6 × ZMod 6 := (1, 1)
    let u1 : ZMod 6 × ZMod 6 := (2, 3)
    let u2 : ZMod 6 × ZMod 6 := (4, 5)
    let u3 : ZMod 6 × ZMod 6 := (5, 2)
    [ [u0, u1, u2, u3], [u0, u1, u3, u2], [u0, u2, u1, u3], [u0, u2, u3, u1],
      [u0, u3, u1, u2], [u0, u3, u2, u1], [u1, u0, u2, u3], [u1, u0, u3, u2],
      [u1, u2, u0, u3], [u1, u2, u3, u0], [u1, u3, u0, u2], [u1, u3, u2, u0],
      [u2, u0, u1, u3], [u2, u0, u3, u1], [u2, u1, u0, u3], [u2, u1, u3, u0],
      [u2, u3, u0, u1], [u2, u3, u1, u0], [u3, u0, u1, u2], [u3, u0, u2, u1],
      [u3, u1, u0, u2], [u3, u1, u2, u0], [u3, u2, u0, u1], [u3, u2, u1, u0] ].all
      (fun σ => zmod6PairSketchEval σ == (3 : ZMod 6)) = true := by
  decide

/-- **Formal Audit of Published Errata & Counterexamples (`[HLY19-E1]`–`[HLY19-E6]`):**
Aggregates all six self-contained formal disproofs and repairs verified across Modules 1–3:
1. `[HLY19-E1]` `claim11_markov_counterexample`: disproves HLY '19 Claim 11's one-sided Markov tail
   on `(51/100, 51/100, 51/100, 46/100)` (repaired by AM–GM `claim20_abelian_multiconv_fourier_decay`);
2. `[HLY19-E2]` `zmod4_chang_sign_witness` & `zmod3_non_dissociated_riesz_expect`: refutes real
   `(-1)^x` characters and non-dissociated Riesz expectations over non-binary abelian groups;
3. `[HLY19-E3]` `zmod3_sign_fix_counterexample`: refutes additive `x + ∑ y_i` over `ZMod 3` (repaired
   via `x - ∑ y_i` in `OneWayDetBroadcast.evalSum`);
4. `[HLY19-E5]` `thm14_published_complex_bug_witness`: refutes un-projected complex `L^∞` averaging
   via `Complex.I` (repaired via real-valued grid quantization `gridQuantize_approx`);
5. `[HLY19-E6]` `coordOrderWitness_separates_perm`: separates arrival-order `CoordStreamAlgo`
   from permutation-invariant modular linear sketches (`modular_sketch_permutation_invariant`). -/
theorem hly19_errata_and_disproof_audit :
    type_of% @claim11_markov_counterexample ∧
    type_of% @zmod4_chang_sign_witness ∧
    type_of% @zmod3_non_dissociated_riesz_expect ∧
    type_of% @zmod3_sign_fix_counterexample ∧
    type_of% @thm14_published_complex_bug_witness ∧
    type_of% @coordOrderWitness_separates_perm :=
  ⟨@claim11_markov_counterexample,
   @zmod4_chang_sign_witness,
   @zmod3_non_dissociated_riesz_expect,
   @zmod3_sign_fix_counterexample,
   @thm14_published_complex_bug_witness,
   @coordOrderWitness_separates_perm⟩

/-! ## Section 2: Peano-Free Cross-Module Bridges to Repository Modules -/

/-- **Bridge 1 (`LNW '14` Arbitrary-Length Collapse vs. `HLY '19` Modular-Length Collapse):**
Unites `PNP.LNW14LinearSketchCollapseCore` (`lnw14_turnstile_to_modular_sketch`,
`lnw14_zmodule_to_modular_matrix`, `insertionOnly_vs_turnstile_gap`,
`lnw14_excludes_non_turnstile_edge_arrival`) and `PNP.TurnstileFourierSubgroupCore`
(`length_mod_two_eq_parity`) with `HLY '19`'s quadratic (`N = Ω(n^2)`) and linear (`N = 3`) modular
streaming collapse theorems (`hly19_theorem2_xor_streaming`, `hly19_theorem5_mod_p_streaming`,
`hly19_theorem3_linear_len_xor_streaming`, `hly19_vs_lnw14_stream_length_contrast`). -/
theorem bridge1_lnw14_vs_hly19_streaming_collapse :
    type_of% @PNP.LNW14LinearSketchCollapseCore.lnw14_turnstile_to_modular_sketch ∧
    type_of% @PNP.LNW14LinearSketchCollapseCore.lnw14_zmodule_to_modular_matrix ∧
    type_of% @PNP.LNW14LinearSketchCollapseCore.insertionOnly_vs_turnstile_gap ∧
    type_of% @PNP.LNW14LinearSketchCollapseCore.lnw14_excludes_non_turnstile_edge_arrival ∧
    type_of% @PNP.TurnstileFourierSubgroupCore.length_mod_two_eq_parity ∧
    type_of% @hly19_theorem2_xor_streaming.{0} ∧
    type_of% @hly19_theorem5_mod_p_streaming.{0} ∧
    type_of% @hly19_theorem3_linear_len_xor_streaming.{0} ∧
    type_of% @hly19_vs_lnw14_stream_length_contrast :=
  ⟨@PNP.LNW14LinearSketchCollapseCore.lnw14_turnstile_to_modular_sketch,
   @PNP.LNW14LinearSketchCollapseCore.lnw14_zmodule_to_modular_matrix,
   @PNP.LNW14LinearSketchCollapseCore.insertionOnly_vs_turnstile_gap,
   @PNP.LNW14LinearSketchCollapseCore.lnw14_excludes_non_turnstile_edge_arrival,
   @PNP.TurnstileFourierSubgroupCore.length_mod_two_eq_parity,
   @hly19_theorem2_xor_streaming.{0},
   @hly19_theorem5_mod_p_streaming.{0},
   @hly19_theorem3_linear_len_xor_streaming.{0},
   @hly19_vs_lnw14_stream_length_contrast⟩

/-- **Bridge 2 (Abelian Chang + Schoen–Sisask `L^∞` vs. `Croot–Sisask '10` & `Sanders '12`):**
Connects `HLY '19`'s finite-abelian Chang's lemma (`abelian_chang_lemma`) and inlined `L^∞`
Schoen–Sisask almost-periodicity theorem (`hly19_lemma13_schoen_sisask_linf`, `O(ε⁻² log⁴(1/(ε α)))`)
with the repository's `𝔽₂` Chang (`HHLAffineSubspaceFourierCore.changs_lemma`), `L^{2m}`
Croot–Sisask almost-periods (`croot_sisask_almost_periods`), and Sanders–Bogolyubov–Ruzsa subspace
extraction (`sanders_bogolyubov_spec_holds`, `sanders_dense_coset_of_sumset_subset`). -/
theorem bridge2_chang_schoenSisask_and_sanders_spectrum :
    type_of% @abelian_chang_lemma.{0} ∧
    type_of% @hly19_lemma13_schoen_sisask_linf ∧
    type_of% @PNP.HHLAffineSubspaceFourierCore.changs_lemma ∧
    type_of% @PNP.CrootSisaskAlmostPeriodCore.croot_sisask_almost_periods ∧
    type_of% @PNP.SandersBogolyubovRuzsaTheorem.sanders_bogolyubov_spec_holds ∧
    type_of% @PNP.SandersBogolyubovRuzsaTheorem.sanders_dense_coset_of_sumset_subset :=
  ⟨@abelian_chang_lemma.{0},
   @hly19_lemma13_schoen_sisask_linf,
   @PNP.HHLAffineSubspaceFourierCore.changs_lemma,
   @PNP.CrootSisaskAlmostPeriodCore.croot_sisask_almost_periods,
   @PNP.SandersBogolyubovRuzsaTheorem.sanders_bogolyubov_spec_holds,
   @PNP.SandersBogolyubovRuzsaTheorem.sanders_dense_coset_of_sumset_subset⟩

/-- **Bridge 3 (Farkas Cone Duality & Yao Minimax Linear-Sketch Extraction):**
Pairs `PNP.ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy` and
`hasConicalDeg_iff_no_dual_witness` with HLY '19's finite-domain Farkas/Yao minimax theorems
(`yao_minimax_farkas`, `yao_minimax_exact_bool`, `yao_minimax_l2_grid`) powering worst-case to
distributional sketch extraction. -/
theorem bridge3_farkas_and_yao_minimax_duality :
    type_of% @PNP.ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy ∧
    type_of% @PNP.ConicalJuntaAndNonnegRankCore.hasConicalDeg_iff_no_dual_witness ∧
    type_of% @yao_minimax_farkas.{0, 0} ∧
    type_of% @yao_minimax_exact_bool.{0, 0} ∧
    type_of% @yao_minimax_l2_grid.{0, 0} :=
  ⟨@PNP.ConicalJuntaAndNonnegRankCore.farkas_cone_dichotomy,
   @PNP.ConicalJuntaAndNonnegRankCore.hasConicalDeg_iff_no_dual_witness,
   @yao_minimax_farkas.{0, 0},
   @yao_minimax_exact_bool.{0, 0},
   @yao_minimax_l2_grid.{0, 0}⟩

/-- **Bridge 4 (Appendix A Permutation Invariance vs. `INW '94` Bounded-Width `ROBP` Fooling):**
Connects `PNP.INW94ROBPAndNetworkFoolingTheorem` (`inw94_fools_bounded_comm_network`,
`inw94_rl_deterministic_space_sim`, `inwEnumerationRegisterBits_le_sq`) with HLY '19 Appendix A's
permutation invariance (`modular_sketch_permutation_invariant`), sorted-order equivalence
(`appendixA_sorted_order_equivalence`), and PRG-derandomized `CoordStreamAlgo` comparison
(`hly19_appendixA_prg_and_inw94_contrast`). -/
theorem bridge4_inw94_and_appendixA_derandomization :
    type_of% @PNP.INW94ROBPAndNetworkFoolingTheorem.inw94_fools_bounded_comm_network ∧
    type_of% @PNP.INW94ROBPAndNetworkFoolingTheorem.inw94_rl_deterministic_space_sim ∧
    type_of% @PNP.INW94ROBPAndNetworkFoolingTheorem.inwEnumerationRegisterBits_le_sq ∧
    type_of% @modular_sketch_permutation_invariant.{0, 0, 0} ∧
    type_of% @appendixA_sorted_order_equivalence.{0, 0} ∧
    type_of% @hly19_appendixA_prg_and_inw94_contrast.{0, 0, 0} :=
  ⟨@PNP.INW94ROBPAndNetworkFoolingTheorem.inw94_fools_bounded_comm_network,
   @PNP.INW94ROBPAndNetworkFoolingTheorem.inw94_rl_deterministic_space_sim,
   @PNP.INW94ROBPAndNetworkFoolingTheorem.inwEnumerationRegisterBits_le_sq,
   @modular_sketch_permutation_invariant.{0, 0, 0},
   @appendixA_sorted_order_equivalence.{0, 0},
   @hly19_appendixA_prg_and_inw94_contrast.{0, 0, 0}⟩

/-! ## Section 3: Monomorphic `Type 0` Master Atlas Record -/

/-- Monomorphic `Type 0` master atlas bundling all four HLY '19 pillars (abelian Chang/Fourier
analysis and Yao minimax, exact multi-player and quadratic modular streaming collapse, 3-player
`O((c + 1)^4)` linear-length XOR collapse + `L^2` approximate modular linear sketching +
Appendix A sorted-order/PRG bridge), `[HLY19-E1]`–`[HLY19-E6]` formal errata & disproofs,
cross-module bridges to `LNW '14`, `Sanders '12`, `Croot–Sisask '10`, `Chang '02`, `ConicalJunta`,
and `INW '94`, and the Peano-free complexity-barrier exports (`AlgebrizationBarrier`,
`NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `GrandBarrierSynthesis`). -/
structure HLY19ModularLinearSketchMasterAtlas : Type where
  -- Pillar I: `HLY19AbelianChangAndFourierCore`.
  abelian_fourier_inversion : type_of% @abelianFourier_inversion.{0}
  abelian_fourier_conv : type_of% @abelianFourierCoeff_conv.{0}
  abelian_annihilator_quotient : type_of% @annihilatorSubgroup_card_quotient.{0}
  abelian_annihilator_exponent_bound : type_of% @card_quotient_annihilator_le_exponent_pow.{0}
  abelian_chang_lemma_thm : type_of% @abelian_chang_lemma.{0}
  zmod4_chang_sign_counterex : type_of% @zmod4_chang_sign_witness
  zmod3_non_dissociated_riesz : type_of% @zmod3_non_dissociated_riesz_expect
  claim11_markov_disproof : type_of% @claim11_markov_counterexample
  am_gm_prod_bound : type_of% @am_gm_prod_le.{0}
  claim20_multiconv_decay_complex : type_of% @claim20_abelian_multiconv_fourier_decay.{0}
  claim20_multiconv_decay_real : type_of% @claim20_abelian_multiconv_fourier_decay_real.{0}
  yao_minimax_farkas_thm : type_of% @yao_minimax_farkas.{0, 0}
  yao_minimax_exact_bool_thm : type_of% @yao_minimax_exact_bool.{0, 0}
  yao_minimax_l2_grid_thm : type_of% @yao_minimax_l2_grid.{0, 0}
  -- Pillar II: `HLY19ModularTurnstileSketchCore`.
  zmod3_sign_fix_disproof : type_of% @zmod3_sign_fix_counterexample
  modular_algo_to_det_broadcast : type_of% @modularAlgo_to_detBroadcast_eval.{0, 0}
  rand_modular_to_broadcast : type_of% @randModularAlgo_to_oneWayBroadcast_eval.{0, 0, 0}
  abelian_sketch_ker_inv : type_of% @abelianLinearSketch_ker_invariant.{0, 0, 0}
  abelian_sketch_quotient_bound : type_of% @abelianLinearSketch_card_quotient_le.{0, 0, 0}
  abelian_sketch_subgroup_eval : type_of% @abelianLinearSketchOfSubgroup_eval.{0, 0}
  to_turnstile_linear_sketch : type_of% @toTurnstileLinearSketch_eval
  f2_subgroup_codim_iff : type_of% @f2_subgroup_complexity_iff_linearSubspace_codim.{0}
  f2_linear_subspace_forms : type_of% @f2_linearSubspace_factors_through_linear_forms.{0}
  heavy_chang_dissociated : type_of% @heavy_chang_dissociated_bound.{0}
  abelian_error_decay_lemma : type_of% @abelian_error_decay_combine.{0}
  theorem17_abelian_exact_sketch : type_of% @hly19_theorem17_abelian_exact_sketch.{0, 0}
  theorem8_f2_exact_sketch : type_of% @hly19_theorem8_f2_exact_sketch.{0}
  mod_p_exact_sketch : type_of% @hly19_mod_p_exact_sketch.{0}
  theorem2_xor_streaming : type_of% @hly19_theorem2_xor_streaming.{0}
  theorem5_mod_p_streaming : type_of% @hly19_theorem5_mod_p_streaming.{0}
  vs_lnw14_stream_length_contrast : type_of% @hly19_vs_lnw14_stream_length_contrast
  -- Pillar III: `HLY19ThreePlayerAndApproxSketchTheorem`.
  lemma13_schoen_sisask_linf : type_of% @hly19_lemma13_schoen_sisask_linf
  transcript_averaging_delta_thm : type_of% @transcript_averaging_delta.{0}
  three_player_distributional_f2 : type_of% @distributional_three_player_f2_extraction
  theorem12_three_player_f2_general : type_of% @hly19_theorem12_three_player_f2_sketch_general.{0}
  theorem12_three_player_f2 : type_of% @hly19_theorem12_three_player_f2_sketch.{0}
  theorem3_linear_len_xor_streaming : type_of% @hly19_theorem3_linear_len_xor_streaming.{0}
  thm14_complex_bug_disproof : type_of% @thm14_published_complex_bug_witness
  grid_eval_bounds_thm : type_of% @gridEval_bounds.{0}
  grid_quantize_approx_thm : type_of% @gridQuantize_approx
  l2_distributional_abelian : type_of% @l2_distributional_abelian_approx_extraction.{0}
  theorem18_abelian_l2_approx : type_of% @hly19_theorem18_abelian_l2_approx_sketch.{0, 0}
  theorem14_f2_l2_approx : type_of% @hly19_theorem14_f2_l2_approx_sketch.{0}
  theorem7_mod_p_l2_streaming : type_of% @hly19_theorem7_mod_p_l2_streaming.{0}
  sketch_permutation_invariant : type_of% @modular_sketch_permutation_invariant.{0, 0, 0}
  appendixA_sorted_order_equiv : type_of% @appendixA_sorted_order_equivalence.{0, 0}
  coord_order_separates_perm : type_of% @coordOrderWitness_separates_perm
  appendixA_prg_inw94_contrast : type_of% @hly19_appendixA_prg_and_inw94_contrast.{0, 0, 0}
  -- Pillar IV: Concrete witnesses, errata audit & cross-module bridges.
  constant_sanity_witness : type_of% @witness_hly19_constant_and_exponent_sanity
  zmod6_24_perm_witness : type_of% @witness_zmod6_24_permutations_invariant
  errata_and_disproofs_ledger : type_of% @hly19_errata_and_disproof_audit
  bridge1_lnw14_streaming : type_of% @bridge1_lnw14_vs_hly19_streaming_collapse
  bridge2_chang_sanders : type_of% @bridge2_chang_schoenSisask_and_sanders_spectrum
  bridge3_farkas_yao : type_of% @bridge3_farkas_and_yao_minimax_duality
  bridge4_inw94_appendixA : type_of% @bridge4_inw94_and_appendixA_derandomization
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

/-- Canonical Peano-free `Type 0` master witness instantiating `HLY19ModularLinearSketchMasterAtlas`. -/
def hly19_modular_linear_sketch_master_atlas : HLY19ModularLinearSketchMasterAtlas where
  abelian_fourier_inversion := @abelianFourier_inversion.{0}
  abelian_fourier_conv := @abelianFourierCoeff_conv.{0}
  abelian_annihilator_quotient := @annihilatorSubgroup_card_quotient.{0}
  abelian_annihilator_exponent_bound := @card_quotient_annihilator_le_exponent_pow.{0}
  abelian_chang_lemma_thm := @abelian_chang_lemma.{0}
  zmod4_chang_sign_counterex := @zmod4_chang_sign_witness
  zmod3_non_dissociated_riesz := @zmod3_non_dissociated_riesz_expect
  claim11_markov_disproof := @claim11_markov_counterexample
  am_gm_prod_bound := @am_gm_prod_le.{0}
  claim20_multiconv_decay_complex := @claim20_abelian_multiconv_fourier_decay.{0}
  claim20_multiconv_decay_real := @claim20_abelian_multiconv_fourier_decay_real.{0}
  yao_minimax_farkas_thm := @yao_minimax_farkas.{0, 0}
  yao_minimax_exact_bool_thm := @yao_minimax_exact_bool.{0, 0}
  yao_minimax_l2_grid_thm := @yao_minimax_l2_grid.{0, 0}
  zmod3_sign_fix_disproof := @zmod3_sign_fix_counterexample
  modular_algo_to_det_broadcast := @modularAlgo_to_detBroadcast_eval.{0, 0}
  rand_modular_to_broadcast := @randModularAlgo_to_oneWayBroadcast_eval.{0, 0, 0}
  abelian_sketch_ker_inv := @abelianLinearSketch_ker_invariant.{0, 0, 0}
  abelian_sketch_quotient_bound := @abelianLinearSketch_card_quotient_le.{0, 0, 0}
  abelian_sketch_subgroup_eval := @abelianLinearSketchOfSubgroup_eval.{0, 0}
  to_turnstile_linear_sketch := @toTurnstileLinearSketch_eval
  f2_subgroup_codim_iff := @f2_subgroup_complexity_iff_linearSubspace_codim.{0}
  f2_linear_subspace_forms := @f2_linearSubspace_factors_through_linear_forms.{0}
  heavy_chang_dissociated := @heavy_chang_dissociated_bound.{0}
  abelian_error_decay_lemma := @abelian_error_decay_combine.{0}
  theorem17_abelian_exact_sketch := @hly19_theorem17_abelian_exact_sketch.{0, 0}
  theorem8_f2_exact_sketch := @hly19_theorem8_f2_exact_sketch.{0}
  mod_p_exact_sketch := @hly19_mod_p_exact_sketch.{0}
  theorem2_xor_streaming := @hly19_theorem2_xor_streaming.{0}
  theorem5_mod_p_streaming := @hly19_theorem5_mod_p_streaming.{0}
  vs_lnw14_stream_length_contrast := @hly19_vs_lnw14_stream_length_contrast
  lemma13_schoen_sisask_linf := @hly19_lemma13_schoen_sisask_linf
  transcript_averaging_delta_thm := @transcript_averaging_delta.{0}
  three_player_distributional_f2 := @distributional_three_player_f2_extraction
  theorem12_three_player_f2_general := @hly19_theorem12_three_player_f2_sketch_general.{0}
  theorem12_three_player_f2 := @hly19_theorem12_three_player_f2_sketch.{0}
  theorem3_linear_len_xor_streaming := @hly19_theorem3_linear_len_xor_streaming.{0}
  thm14_complex_bug_disproof := @thm14_published_complex_bug_witness
  grid_eval_bounds_thm := @gridEval_bounds.{0}
  grid_quantize_approx_thm := @gridQuantize_approx
  l2_distributional_abelian := @l2_distributional_abelian_approx_extraction.{0}
  theorem18_abelian_l2_approx := @hly19_theorem18_abelian_l2_approx_sketch.{0, 0}
  theorem14_f2_l2_approx := @hly19_theorem14_f2_l2_approx_sketch.{0}
  theorem7_mod_p_l2_streaming := @hly19_theorem7_mod_p_l2_streaming.{0}
  sketch_permutation_invariant := @modular_sketch_permutation_invariant.{0, 0, 0}
  appendixA_sorted_order_equiv := @appendixA_sorted_order_equivalence.{0, 0}
  coord_order_separates_perm := @coordOrderWitness_separates_perm
  appendixA_prg_inw94_contrast := @hly19_appendixA_prg_and_inw94_contrast.{0, 0, 0}
  constant_sanity_witness := @witness_hly19_constant_and_exponent_sanity
  zmod6_24_perm_witness := @witness_zmod6_24_permutations_invariant
  errata_and_disproofs_ledger := @hly19_errata_and_disproof_audit
  bridge1_lnw14_streaming := @bridge1_lnw14_vs_hly19_streaming_collapse
  bridge2_chang_sanders := @bridge2_chang_schoenSisask_and_sanders_spectrum
  bridge3_farkas_yao := @bridge3_farkas_and_yao_minimax_duality
  bridge4_inw94_appendixA := @bridge4_inw94_and_appendixA_derandomization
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

/-! ## Section 4: Isolated Peano-Consistent Four-Barrier Capstone -/

/-- **Standalone Peano-Consistent Grand Barrier Capstone:**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly outside
`HLY19ModularLinearSketchMasterAtlas`, pairing the unconditional `Type 0` HLY '19 modular linear-sketch
master package with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem hly19_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Nonempty HLY19ModularLinearSketchMasterAtlas ∧
      type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis ∧
      type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample :=
  ⟨⟨hly19_modular_linear_sketch_master_atlas⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample⟩

end PNP.HLY19ModularLinearSketchAtlas
