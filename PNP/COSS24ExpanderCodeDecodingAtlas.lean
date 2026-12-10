/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.COSS24ExpanderCodeEasyDeepFlipCore
import PNP.COSS24DeterministicDecodeCore
import PNP.COSS24RandDecodeAndVerifierCore
import PNP.COSS24ThresholdSharpnessTheorem
import PNP.BMRS02BipartiteExpanderStorageCore
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# COSS '24 Degree-Independent `δ d0 > 3` Expander-Code Linear-Time Decoding vs. `δ d0 ≤ 1` Dichotomy Atlas

Capstone synthesis of Kuan Cheng, Minghui Ouyang, Chong Shangguan, and Yuanting Shen, *When Can an
Expander Code Correct `Ω(n)` Errors in `O(n)` Time?*, *APPROX/RANDOM 2024*, LIPIcs Vol. 317,
pp. 61:1–61:23 (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.61`; full version
`arXiv:2312.16087v2`, `https://doi.org/10.48550/arXiv.2312.16087`; *IEEE Trans. Inf. Theory*, Oct
2025, `https://doi.org/10.1109/tit.2025.3586842`), across five strictly additive modules with zero
external black-boxes and zero direct Mathlib imports in this atlas module:

1. **Pillar 1 — Vertex-Expander Tanner Codes, `Proposition 7`, & Active-`U` Differential `EasyFlip`
   (`PNP.COSS24ExpanderCodeEasyDeepFlipCore`):**
   - Bridges `RegBipartiteExpander` into both `BMRS02BipartiteExpanderStorageCore.IsVertexExpander`
     and `GUV09UnbalancedExpanderCore.IsVertexExpander`.
   - Proves `Proposition 7` (`card_nbrs_le_t_ge`), the inline Tanner distance theorem
     `tannerCode_minDist_gt_alpha_n` (`d(T(G, C₀)) > α n` whenever `δ d0 > 1`), cleared-denominator
     `0/0`-free `Claims 15 & 16`, expansion-free `Claim 17` bounding bad branches, and active-`U`
     differential `EasyFlip` (`Algorithm 2`: `Lemmas 13 & 14`).
2. **Pillar 2 — Deterministic `O(n)`-Operation Decoding at `δ d0 > 3`
   (`PNP.COSS24DeterministicDecodeCore`):**
   - Implements computable `minDecaySteps` (repairing negative round counts when `γ n ≤ ⌊(d0-1)/2⌋`),
     active-`U` differential `deepFlipActive` (`Algorithm 3`), `hardSearchActive` (`Algorithm 4`),
     `finalCleanupActive`, and `mainDecodeActive` (`Algorithm 1`).
   - Proves `Lemmas 18, 19, 20`, `Claim 22`, `Lemmas 11 & 12`, and `Theorem 3` / `Theorem 9`
     (`coSS24_theorem3_deterministic_decode`: exact recovery of up to `γ n` errors in
     `≤ mainDecodeOpsConst * n = O_{c,d,d0,α,δ}(n)` operations).
3. **Pillar 3 — Full-Radius `α n` Randomized `O(n)` Decoding & Clocked `BMPolyTimeFn` Verifier
   (`PNP.COSS24RandDecodeAndVerifierCore`):**
   - Proves inline finite `[0, 1]` Hoeffding concentration (`hoeffding_bernoulli_mgf`,
     `finite_bernoulli_prod_mgf_le`, `finite_hoeffding_upper`, `finite_hoeffding_lower`) with zero
     external measure theory.
   - Implements top-guarded `randDecodeActive` (`Algorithm 5`, `|U| ≤ (δ - 1/d0) c γ n` guard with
     `ε = ε₀ δ² / 4`), proves `Claims 26–28`, `Lemmas 24–25`, and `Theorem 6` / `Theorem 23`
     (`coSS24_theorem6_randomized_decode`: full-radius `α n` decoding in `O(n)` operations with
     failure probability `≤ 3 R_rand exp(-κ_rand n)`), bridged alongside `AKS87ExpanderChernoffCore`,
     and compiles exact `m`-bit syndrome & codeword verifiers into physical `BMPolyTimeFn`.
4. **Pillar 4 — Inline `Proposition 8`, Repaired Sharp `δ d0 ≤ 1` Impossibility (`Proposition 4 / 29`),
   & `∃ G ∀ C₀` Refutation (`PNP.COSS24ThresholdSharpnessTheorem`):**
   - Proves `Proposition 8` `100%` inline (`exists_simple_3_4_expander`, `exists_simple_3_4_expander_c12`)
     via `c₁`-layer simple uniform `d`-block partitions, pure-`ℕ` Cauchy AM–GM, exact permutation
     subset-image counting, and `BMRS02BipartiteExpanderStorageCore.choose_mul_pow_le_three_pow`.
   - Proves repaired `Proposition 4` / `Proposition 29` (`coSS24_prop4_prop29_repaired`, universal
     `∀ C₀ ∃ G` for all `d ≥ d0 ≥ 2`; `coSS24_prop4_prop29_c13` exact `c = 13` specialization when
     `d ∣ 13 * d0`; `coSS24_prop4_c13_divisibility_obstruction` at `d = 4, d0 = 2`), AND proves the
     standalone refutation `exists_G_forall_C0_refutation` (+ `exists_G_forall_C0_refutation_witness`)
     at `d = 4, d0 = 2`.
5. **Comparative `BMRS02` Vertex-Expander Bridge, Peano-Free Four-Barrier Fence, & Isolated Peano
   Capstone (`Sections 1–3`):**
   - Couples COSS '24 directly alongside `BMRS02BipartiteExpanderStorageCore`'s vertex-expander
     storage/peeling/combinatorial-counting milestones and the repository's four complexity barriers,
     strictly isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to
     `coSS24_peano_consistent_grand_barrier_capstone`.

## References

- Kuan Cheng, Minghui Ouyang, Chong Shangguan, and Yuanting Shen (2024), *When Can an Expander Code
  Correct `Ω(n)` Errors in `O(n)` Time?*, *APPROX/RANDOM 2024*, LIPIcs Vol. 317, pp. 61:1–61:23
  (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.61`; `arXiv:2312.16087v2`,
  `https://doi.org/10.48550/arXiv.2312.16087`; *IEEE Trans. Inf. Theory*, Oct 2025,
  `https://doi.org/10.1109/tit.2025.3586842`).
- Harry Buhrman, Peter Bro Miltersen, Jaikumar Radhakrishnan, and Venkatesh Srinivasan (2002),
  *Are Bitvectors Optimal?*, *SIAM J. Comput.* 31(6), pp. 1723–1744.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.COSS24ExpanderCodeDecodingAtlas

/-! ## Section 1: Pillars 1–4, Flagship Dichotomy Headline, & `BMRS02` Vertex-Expander Bridge -/

/-- **Pillar 1 (`coSS24_pillar1_tanner_expander_and_easyFlip`):**
`BMRS02` & `GUV09` vertex-expander bridges, `Proposition 7`, inline Tanner distance (`δ d0 > 1`),
active-`U` differential `EasyFlip` equivalence and validity, cleared-denominator `Claims 15 & 16`,
expansion-free bad-branch `Claim 17`, and `EasyFlip` contraction + operation `Lemmas 13 & 14`. -/
theorem coSS24_pillar1_tanner_expander_and_easyFlip :
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.RegBipartiteExpander.toBMRS02_isVertexExpander) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.RegBipartiteExpander.toGUV09_isVertexExpander) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.RegBipartiteExpander.card_nbrs_le_t_ge) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.tannerCode_minDist_gt_alpha_n) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.tannerCode_eq_of_dist_le_alpha) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.easyFlipActive_fst_eq_full) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.easyFlipActive_valid) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.claim15_cleared_denom) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.claim16_cleared_denom) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.claim17_bad_branch_bound) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.lemma13_easyFlip_contraction) ∧
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.lemma14_easyFlip_ops) :=
  ⟨@PNP.COSS24ExpanderCodeEasyDeepFlipCore.RegBipartiteExpander.toBMRS02_isVertexExpander,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.RegBipartiteExpander.toGUV09_isVertexExpander,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.RegBipartiteExpander.card_nbrs_le_t_ge,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.tannerCode_minDist_gt_alpha_n,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.tannerCode_eq_of_dist_le_alpha,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.easyFlipActive_fst_eq_full,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.easyFlipActive_valid,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.claim15_cleared_denom,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.claim16_cleared_denom,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.claim17_bad_branch_bound,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.lemma13_easyFlip_contraction,
   @PNP.COSS24ExpanderCodeEasyDeepFlipCore.lemma14_easyFlip_ops⟩

/-- **Pillar 2 (`coSS24_pillar2_deterministic_linear_time_decode`):**
non-negative decay rounds `minDecaySteps` / `cossEll`, active-`U` differential `DeepFlip`
(`Lemmas 18, 19, 20` & `Claim 22`), `HardSearch` (`Lemmas 11 & 12`), `finalCleanupActive`, and
deterministic `O(n)`-operation decoding at `δ d0 > 3` (`Theorem 3` / `Theorem 9`). -/
theorem coSS24_pillar2_deterministic_linear_time_decode :
    (type_of% @PNP.COSS24DeterministicDecodeCore.minDecaySteps_eq_zero_of_one_le) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.cossEll_eq_zero_of_le_half_d0) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.lemma19_deepFlip_ops) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.lemma20_ideal_deepFlip) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.claim22_acceptable_nonempty) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.lemma18_deepFlip_contraction) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.lemma11_hardSearch_contraction) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.lemma12_hardSearch_ops) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.finalCleanupActive_eq) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.coSS24_theorem3_deterministic_decode) :=
  ⟨@PNP.COSS24DeterministicDecodeCore.minDecaySteps_eq_zero_of_one_le,
   @PNP.COSS24DeterministicDecodeCore.cossEll_eq_zero_of_le_half_d0,
   @PNP.COSS24DeterministicDecodeCore.lemma19_deepFlip_ops,
   @PNP.COSS24DeterministicDecodeCore.lemma20_ideal_deepFlip,
   @PNP.COSS24DeterministicDecodeCore.claim22_acceptable_nonempty,
   @PNP.COSS24DeterministicDecodeCore.lemma18_deepFlip_contraction,
   @PNP.COSS24DeterministicDecodeCore.lemma11_hardSearch_contraction,
   @PNP.COSS24DeterministicDecodeCore.lemma12_hardSearch_ops,
   @PNP.COSS24DeterministicDecodeCore.finalCleanupActive_eq,
   @PNP.COSS24DeterministicDecodeCore.coSS24_theorem3_deterministic_decode⟩

/-- **Pillar 3 (`coSS24_pillar3_randomized_full_radius_and_verifier`):**
inline finite `[0, 1]` Hoeffding concentration (`hoeffding_bernoulli_mgf`,
`finite_hoeffding_upper`, `finite_hoeffding_lower`), pre-guarded `randDecodeActive` (`Claims 26–28`,
`Lemmas 24–25`, and `Theorem 6` / `Theorem 23`), `AKS87` comparative concentration bridge, and
clocked `Type 0` `BMPolyTimeFn` Tanner syndrome and codeword verifiers. -/
theorem coSS24_pillar3_randomized_full_radius_and_verifier :
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.hoeffding_bernoulli_mgf) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.finite_hoeffding_upper) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.finite_hoeffding_lower) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.claim26_sampled_size_conc) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.claim27_sampled_corrupt_conc) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.claim28_unsat_guard_implies_gamma) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.lemma24_randDecode_correct_prob) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.randDecodeLoop_good_ops_le) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.coSS24_theorem6_randomized_decode) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.coSS24_vs_aks87_concentration_bridge) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.tannerSyndromeWord_bmPolyTimeFn) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.tannerCheckWord_bmPolyTimeFn) :=
  ⟨@PNP.COSS24RandDecodeAndVerifierCore.hoeffding_bernoulli_mgf,
   @PNP.COSS24RandDecodeAndVerifierCore.finite_hoeffding_upper,
   @PNP.COSS24RandDecodeAndVerifierCore.finite_hoeffding_lower,
   @PNP.COSS24RandDecodeAndVerifierCore.claim26_sampled_size_conc,
   @PNP.COSS24RandDecodeAndVerifierCore.claim27_sampled_corrupt_conc,
   @PNP.COSS24RandDecodeAndVerifierCore.claim28_unsat_guard_implies_gamma,
   @PNP.COSS24RandDecodeAndVerifierCore.lemma24_randDecode_correct_prob,
   @PNP.COSS24RandDecodeAndVerifierCore.randDecodeLoop_good_ops_le,
   @PNP.COSS24RandDecodeAndVerifierCore.coSS24_theorem6_randomized_decode,
   @PNP.COSS24RandDecodeAndVerifierCore.coSS24_vs_aks87_concentration_bridge,
   @PNP.COSS24RandDecodeAndVerifierCore.tannerSyndromeWord_bmPolyTimeFn,
   @PNP.COSS24RandDecodeAndVerifierCore.tannerCheckWord_bmPolyTimeFn⟩

/-- **Pillar 4 (`coSS24_pillar4_sharp_threshold_and_refutation`):**
pure-`ℕ` finite AM–GM, exact permutation subset-image counting, `100%` inline `Proposition 8`
(`exists_simple_3_4_expander`, `exists_simple_3_4_expander_c12`), repaired `Proposition 4` /
`Proposition 29` (`∀ C₀ ∃ G`, universal `c = 12 d` and exact `c = 13` specialization), the
`c = 13` divisibility obstruction at `(d, d0) = (4, 2)`, and the standalone `∃ G ∀ C₀` refutation
(`exists_G_forall_C0_refutation` + unconditional witness). -/
theorem coSS24_pillar4_sharp_threshold_and_refutation :
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.pow_mul_prod_le_sum_pow) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.card_perm_maps_subset_into) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.exists_simple_3_4_expander) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.exists_simple_3_4_expander_c12) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_prop29_repaired) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_prop29_c13) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_c13_divisibility_obstruction) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.exists_G_forall_C0_refutation) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.exists_G_forall_C0_refutation_witness) :=
  ⟨@PNP.COSS24ThresholdSharpnessTheorem.pow_mul_prod_le_sum_pow,
   @PNP.COSS24ThresholdSharpnessTheorem.card_perm_maps_subset_into,
   @PNP.COSS24ThresholdSharpnessTheorem.exists_simple_3_4_expander,
   @PNP.COSS24ThresholdSharpnessTheorem.exists_simple_3_4_expander_c12,
   @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_prop29_repaired,
   @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_prop29_c13,
   @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_c13_divisibility_obstruction,
   @PNP.COSS24ThresholdSharpnessTheorem.exists_G_forall_C0_refutation,
   @PNP.COSS24ThresholdSharpnessTheorem.exists_G_forall_C0_refutation_witness⟩

/-- **Flagship COSS '24 Dichotomy Headline (`coSS24_flagship_expander_decoding_dichotomy`):**
flat projection uniting the sharp threshold dichotomy across all four technical modules:
1. Distance threshold (`δ d0 > 1` implies `d(T(G, C₀)) > α n`);
2. Deterministic `O(n)`-operation `γ n`-error decoding at `δ d0 > 3` (`Theorem 3` / `Theorem 9`);
3. Full-radius `α n` randomized `O(n)`-operation decoding at `δ d0 > 3` (`Theorem 6` / `Theorem 23`);
4. Clocked `BMPolyTimeFn` Tanner codeword verifier;
5. Inline `Proposition 8` (`(c₁, d, α₁, 3/4)` simple bipartite expanders);
6. Repaired `Proposition 4` / `Proposition 29` (`δ d0 = 1` impossibility `d(T(G, C₀)) ≤ d0`);
7. Standalone `exists_G_forall_C0_refutation` at `d = 4, d0 = 2`. -/
theorem coSS24_flagship_expander_decoding_dichotomy :
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.tannerCode_minDist_gt_alpha_n) ∧
    (type_of% @PNP.COSS24DeterministicDecodeCore.coSS24_theorem3_deterministic_decode) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.coSS24_theorem6_randomized_decode) ∧
    (type_of% @PNP.COSS24RandDecodeAndVerifierCore.tannerCheckWord_bmPolyTimeFn) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.exists_simple_3_4_expander) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_prop29_repaired) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_prop29_c13) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.exists_G_forall_C0_refutation_witness) :=
  ⟨@PNP.COSS24ExpanderCodeEasyDeepFlipCore.tannerCode_minDist_gt_alpha_n,
   @PNP.COSS24DeterministicDecodeCore.coSS24_theorem3_deterministic_decode,
   @PNP.COSS24RandDecodeAndVerifierCore.coSS24_theorem6_randomized_decode,
   @PNP.COSS24RandDecodeAndVerifierCore.tannerCheckWord_bmPolyTimeFn,
   @PNP.COSS24ThresholdSharpnessTheorem.exists_simple_3_4_expander,
   @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_prop29_repaired,
   @PNP.COSS24ThresholdSharpnessTheorem.coSS24_prop4_prop29_c13,
   @PNP.COSS24ThresholdSharpnessTheorem.exists_G_forall_C0_refutation_witness⟩

/-- **Comparative `BMRS02` Vertex-Expander Bridge (`coSS24_vs_bmrs02_vertex_expander_bridge`):**
pairs COSS '24's Tanner vertex-expander decoding and inline `Proposition 8` expander existence
directly alongside `BMRS02BipartiteExpanderStorageCore`'s unique-neighbor peeling, probabilistic
vertex-expander existence, combinatorial factorial/binomial bounds, and 1-probe storage upper
bounds. -/
theorem coSS24_vs_bmrs02_vertex_expander_bridge :
    (type_of% @PNP.COSS24ExpanderCodeEasyDeepFlipCore.RegBipartiteExpander.toBMRS02_isVertexExpander) ∧
    (type_of% @PNP.COSS24ThresholdSharpnessTheorem.exists_simple_3_4_expander) ∧
    (type_of% @PNP.BMRS02BipartiteExpanderStorageCore.exists_unique_neighbor_vertex) ∧
    (type_of% @PNP.BMRS02BipartiteExpanderStorageCore.pow_le_three_pow_mul_factorial) ∧
    (type_of% @PNP.BMRS02BipartiteExpanderStorageCore.choose_mul_pow_le_three_pow) ∧
    (type_of% @PNP.BMRS02BipartiteExpanderStorageCore.exists_bmrs_vertex_expander) ∧
    (type_of% @PNP.BMRS02BipartiteExpanderStorageCore.bmrs02_existential_rand_1probe_ub) :=
  ⟨@PNP.COSS24ExpanderCodeEasyDeepFlipCore.RegBipartiteExpander.toBMRS02_isVertexExpander,
   @PNP.COSS24ThresholdSharpnessTheorem.exists_simple_3_4_expander,
   @PNP.BMRS02BipartiteExpanderStorageCore.exists_unique_neighbor_vertex,
   @PNP.BMRS02BipartiteExpanderStorageCore.pow_le_three_pow_mul_factorial,
   @PNP.BMRS02BipartiteExpanderStorageCore.choose_mul_pow_le_three_pow,
   @PNP.BMRS02BipartiteExpanderStorageCore.exists_bmrs_vertex_expander,
   @PNP.BMRS02BipartiteExpanderStorageCore.bmrs02_existential_rand_1probe_ub⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`coSS24_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem coSS24_four_barriers_peano_free :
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

/-- Master **COSS '24 Expander-Code Linear-Time Decoding Dichotomy Atlas** package uniting
Pillars 1–4, the flagship dichotomy headline, the `BMRS02` vertex-expander bridge, and the
Peano-free four-barrier fence. -/
structure COSS24ExpanderCodeDecodingAtlasPackage : Prop where
  -- Pillar 1: Tanner expander bridges, `Proposition 7`, distance, and active-`U` `EasyFlip`.
  pillar1TannerExpanderAndEasyFlip : type_of% @coSS24_pillar1_tanner_expander_and_easyFlip
  -- Pillar 2: Deterministic `O(n)`-operation decoding at `δ d0 > 3` (`Theorem 3` / `Theorem 9`).
  pillar2DeterministicLinearTimeDecode : type_of% @coSS24_pillar2_deterministic_linear_time_decode
  -- Pillar 3: Full-radius `α n` randomized `O(n)` decoding (`Theorem 6` / `Theorem 23`) & verifier.
  pillar3RandomizedFullRadiusAndVerifier : type_of% @coSS24_pillar3_randomized_full_radius_and_verifier
  -- Pillar 4: Inline `Proposition 8`, repaired `Proposition 4 / 29`, & `∃ G ∀ C₀` refutation.
  pillar4SharpThresholdAndRefutation : type_of% @coSS24_pillar4_sharp_threshold_and_refutation
  -- Flat flagship projection of the `δ d0 > 3` vs. `δ d0 ≤ 1` decoding dichotomy.
  headline : type_of% @coSS24_flagship_expander_decoding_dichotomy
  -- Side-by-side bridge with `BMRS02BipartiteExpanderStorageCore`.
  bmrs02Bridge : type_of% @coSS24_vs_bmrs02_vertex_expander_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, `VTC⁰`/`VNC¹`).
  fourBarriersPeanoFree : type_of% @coSS24_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`coSS24_peano_free_master_atlas`):**
constructive witness of `COSS24ExpanderCodeDecodingAtlasPackage` over standard Lean foundations
with zero Peano consistency assumptions. -/
theorem coSS24_peano_free_master_atlas : COSS24ExpanderCodeDecodingAtlasPackage where
  pillar1TannerExpanderAndEasyFlip := coSS24_pillar1_tanner_expander_and_easyFlip
  pillar2DeterministicLinearTimeDecode := coSS24_pillar2_deterministic_linear_time_decode
  pillar3RandomizedFullRadiusAndVerifier := coSS24_pillar3_randomized_full_radius_and_verifier
  pillar4SharpThresholdAndRefutation := coSS24_pillar4_sharp_threshold_and_refutation
  headline := coSS24_flagship_expander_decoding_dichotomy
  bmrs02Bridge := coSS24_vs_bmrs02_vertex_expander_bridge
  fourBarriersPeanoFree := coSS24_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Errata & Parameter Witnesses + Isolated Peano Capstone -/

/-- Concrete `decide` arithmetic witnesses auditing COSS '24 parameter thresholds and errata catches:
1. Cleared-denominator threshold witness at `δ = 4 / 5, d0 = 4, t = 1`: `δ d0 > 3` (`4 * 4 > 3 * 5`),
   `δ t ≤ 1 < δ (t + 1)` (`4 * 1 ≤ 5 < 4 * 2`), `3 t < d0` (`3 * 1 < 4`), and
   `cossEps0 (4 / 5)` gap `5 - 4 = 1 > 0`;
2. `Proposition 8` `c₁ = 12` singleton-vs-subset margins: `12 > 9` (`4 * 12 > 3 * 12`) and at `s ≥ 2`,
   `12 * 2 - 17 = 7 ≥ 3 * 2`;
3. `c = 13` arithmetic obstruction at `(d, d0) = (4, 2)`: `4 ∤ 13 * 2`, while at `c = 12 * 4 = 48`,
   `4 ∣ 48 * 2` and `13 ∣ 13 * 13`;
4. `refutationInnerCode` (`C₀_bad = {0000, 1100}`) has exact weight `2` on `refutationCodeword`,
   zero on ports `{2, 3}`, and `lastTwoPortPerm.symm` maps `{2, 3}` to `{0, 1}`. -/
theorem coSS24_errata_and_parameter_decide_witnesses :
    (4 * 4 > 3 * 5 ∧ 4 * 1 ≤ 5 ∧ 5 < 4 * 2 ∧ 3 * 1 < 4) ∧
    (4 * 12 > 3 * 12 ∧ 12 * 2 - (3 * 12 * 2 - 1) / 4 ≥ 3 * 2) ∧
    (¬ (4 ∣ 13 * 2) ∧ (4 ∣ 48 * 2) ∧ (13 ∣ 13 * 13)) ∧
    (PNP.COSS24ExpanderCodeEasyDeepFlipCore.hammingWeight
        PNP.COSS24ThresholdSharpnessTheorem.refutationCodeword = 2 ∧
      PNP.COSS24ThresholdSharpnessTheorem.refutationCodeword 2 = 0 ∧
      PNP.COSS24ThresholdSharpnessTheorem.refutationCodeword 3 = 0 ∧
      PNP.COSS24ThresholdSharpnessTheorem.lastTwoPortPerm.symm 2 = 0 ∧
      PNP.COSS24ThresholdSharpnessTheorem.lastTwoPortPerm.symm 3 = 1) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`coSS24_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the COSS '24 five-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem coSS24_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @coSS24_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@coSS24_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.COSS24ExpanderCodeDecodingAtlas
