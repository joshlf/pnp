/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Klauck10IntersectionSamplingCore
import PNP.Klauck10SmoothRectDualSDPTCore
import PNP.Klauck10CommSpaceMatMulTheorem
import PNP.RandomizedQueryAndCommCore
import PNP.FractionalRectangleCoverCore
import PNP.KLMY21ANDLogRankAndLiftingTheorem
import PNP.CommunicationComplexityClassesCore
import PNP.BFS86CommClassSeparationsTheorem
import PNP.LogRankSignRankAndPartitionBarriersAtlas
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Strong Direct Product Theorem for Disjointness & Matrix-Product Tradeoffs (`Klauck10`)

This synthesis atlas unifies the four-module zero-black-box formalization of Hartmut Klauck,
*"A Strong Direct Product Theorem for Disjointness"*, *STOC 2010*
(`https://doi.org/10.1145/1806689.1806702`) and *arXiv:0908.2940v3*
(`https://doi.org/10.48550/arXiv.0908.2940`), using zero direct `Mathlib` imports (`PNP.*` only)
and standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.Klauck10IntersectionSamplingCore`: formalizes the `T_{k, m}(U)` intersection-sliced hard
   distributions (`Lemma 4`), Razborov's one-step corruption bound at `c_0 = 2 / 3`
   (`2904 / 4225 > 2 / 3`, `288 / 13 < 32`), input-independent sub-universe averaging over
   `C([n'], 4 m' - 1)` for all `n' ≥ 4 m' - 1`, `Lemma 7` additive intersection sampling
   (`n - j ≥ 4 (m - j) - 1`), `Lemma 5` multiplicative intersection sampling at `m ≥ 2 ^ 24`
   (`960 · 2 ^ (-93) < 2 ^ (-83)`), and the Stirling-free dual growth sequence
   `r_k = C(2 k, k) (2 / 3) ^ k` (`(9 / 10) r_k ≥ (6 / 5) ^ k` for all `k ≥ 1`) alongside the
   small-`k` (`k ≤ 6`) failure witness for `(C(2 k, k) / 2 ^ (k + 1)) · 2 ^ (-k / 2) ≥ 1`.
2. `PNP.Klauck10SmoothRectDualSDPTCore`: proves Smooth Rectangle Bound LP weak duality (recovering
   Lovász's fractional cover bound at `t = 0`), pruned verified `k`-intersection rectangle covers,
   `Lemma 1` for low-ambiguity `AM` and public-coin `BPP` on `SEARCH_k^{(N)}`, small-`n` leaf
   counting, `Theorem 2` (`AM_{2^{ε k}}` and `BPP` SDPTs for `SEARCH_n^{(k)}` via unified block
   threshold `K = max 1 (k / 64)` and uniform coordinate permutations), and `Theorem 3` (`BPP`
   SDPT for `NDISJ_n^{(k)}` via `36`-round simultaneous binary search).
3. `PNP.Klauck10CommSpaceMatMulTheorem`: defines clocked `Type 0` two-party communicating circuits
   (`RandCommCircuit`), proves uniform-state-guess circuit-slicing compilation (`2 ^ (-S)`),
   `⌊N / 2⌋` slice-truncation rounding (`two_mul_trunc_div_gt`), optimal communication-space lower
   bounds `C · S = Ω(N ^ 2)` for Boolean Matrix-Vector Product (`Theorem 8`) and `C · S = Ω(N ^ 3)`
   for Boolean Matrix Multiplication (`Theorem 9`) with matching `S = 1` streaming upper bounds,
   and the rescoped `§5` `UAM(SEARCH_1^{(n)}) = Ω(n)` (`∀ ε < 1 / 4`) vs. `AM^{cc} = O(log n)`
   separation plus the `T_{2, 2 h}` ambiguity `1 → 2` Merlin binary-search refutation.
4. `PNP.Klauck10DisjointnessSDPTAtlas` (this module): verifies concrete kernel `decide` witnesses,
   bundles all core results in `Klauck10DisjointnessSDPTAtlasPackage`, constructs clocked `Type 0`
   `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders for `2`-fold `2`-bit `NDISJ_2^{(2)}`
   and `2 × 2` Boolean matrix product entry `(0, 0)`, anchors live randomized/fractional-cover/
   lifting/class-separation modules, connects Peano-freely to all four complexity barriers, and
   isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final
   capstone theorem.
-/

set_option autoImplicit false

namespace PNP.Klauck10DisjointnessSDPTAtlas

open PNP.FiniteSearch (Assignment)
open PNP.Klauck10IntersectionSamplingCore
open PNP.Klauck10SmoothRectDualSDPTCore
open PNP.Klauck10CommSpaceMatMulTheorem

/-! ## Section 1: Concrete Kernel Witnesses & Master `Klauck10` Theorem Package -/

private def mkBool2 (b0 b1 : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => b0
  | _ => b1

private def mkMat2 (a00 a01 a10 a11 : Bool) : Fin 2 → Fin 2 → Bool
  | ⟨0, _⟩ => mkBool2 a00 a01
  | _ => mkBool2 a10 a11

/-- **Concrete Kernel-Checked `Klauck10` Witnesses (`concrete_klauck10_witnesses`):**
Verifies exact evaluations of `ndisjFn`, `ndisjKFn`, `searchSingleBool`, `boolMatVecFn`, and
`boolMatMulFn` on concrete inputs alongside the `k = 6` vs. `k = 7` central-binomial boundary
`C(12, 6)^2 < 2^20 ∧ 2^23 < C(14, 7)^2` and `(50 / 51)^36 < 1 / 2 < (50 / 51)^35`. -/
theorem concrete_klauck10_witnesses :
    ndisjFn 2 (mkBool2 true false) (mkBool2 true true) = true ∧
    ndisjFn 2 (mkBool2 true false) (mkBool2 false true) = false ∧
    ndisjKFn 2 2 (fun i => mkBool2 (i.1 == 0) false) (fun _ => mkBool2 true false) 0 = true ∧
    ndisjKFn 2 2 (fun i => mkBool2 (i.1 == 0) false) (fun _ => mkBool2 true false) 1 = false ∧
    searchSingleBool 2 (mkBool2 false true) (mkBool2 true true) (some 1) = true ∧
    searchSingleBool 2 (mkBool2 true false) (mkBool2 false true) none = true ∧
    boolMatVecFn 2 (mkMat2 true false false true) (mkBool2 true false) 0 = true ∧
    boolMatVecFn 2 (mkMat2 true false false true) (mkBool2 true false) 1 = false ∧
    boolMatMulFn 2 (mkMat2 true true false true) (mkMat2 false true true false) (0, 0) = true ∧
    Nat.choose 12 6 ^ 2 < 2 ^ 20 ∧
    2 ^ 23 < Nat.choose 14 7 ^ 2 ∧
    2 * 50 ^ 36 < 51 ^ 36 ∧
    51 ^ 35 < 2 * 50 ^ 35 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Master theorem bundle covering every core intersection-sampling lemma, Smooth Rectangle Bound
LP duality theorem, `SEARCH` and `NDISJ` Strong Direct Product Theorem, `CS = Ω(N^2)` and
`CS = Ω(N^3)` communicating-circuit lower and upper bounds, rescoped `§5` `UAM` vs. `AM`
separation, and `T_{2, 2 h}` Merlin binary-search refutation across `Klauck10`
(`https://doi.org/10.1145/1806689.1806702`). -/
structure Klauck10DisjointnessSDPTAtlasPackage : Prop where
  -- Lemma 4 unified intersection-shift identity on `T_{k, m}(U)`.
  lem4_unified_shift : type_of% @lemma4_unified_muRectOn_shift
  -- Lemma 4 Part 1 (`T_{2 k, m}` to `T_{k, m - k}` double-averaging identity).
  lem4_part1 : type_of% @lemma4_part1_two_k
  -- Lemma 4 Part 2 (`T_{k, m}` to `T_{0, m - k}` removal identity).
  lem4_part2 : type_of% @lemma4_part2_k_to_zero
  -- Lemma 4 Part 3 (`I`-verified `T_{k, m}` to `T_{0, m - k}(U \ I)` projection).
  lem4_part3 : type_of% @lemma4_part3_k_remove
  -- Lemma 4 Part 4 (`I`-verified `T_{k + 1, m}` lower bound via `T_{1, m - k}(U \ I)`).
  lem4_part4 : type_of% @lemma4_part4_succ_k_remove
  -- Refutation showing `c_0 = 1 / 128` (`KLMY21`) fails `(2 c_0)^k · C(2 k, k) → ∞`.
  c0_one_over_128_insufficient : type_of% @klmy21_c0_one_over_128_insufficient
  -- Razborov one-step corruption bound at `c_0 = 2 / 3` on exact `|U| = 4 m - 1` universes.
  razborov_c0_exact : type_of% @razborov_c0_exact_4m_sub_1
  -- Sub-universe `C([n'], 4 m' - 1)` expectation identity for `muRectOn`.
  subUniverse_avg : type_of% @subUniverse_muRectOn_avg
  -- Lifted Razborov `c_0 = 2 / 3` corruption bound across all universes `|V| ≥ 4 m - 1`.
  razborov_c0_all_universes : type_of% @razborov_lifted_all_universes
  -- Lemma 7 additive `k`-intersection sampling (`(2 / 3)^k μ_0(R) - k · 2^{-m / 32}`).
  lem7_additive_sampling : type_of% @lem_7_additive_intersection_sampling
  -- `m ≥ 2 ^ 24` error Slack `960 · 2 ^ (-93) < 2 ^ (-83) < 2 ^ (-24)`.
  m_2pow24_slack : type_of% @m_two_pow_24_error_bound
  -- Lemma 5 multiplicative `k`-intersection sampling (`(9 / 10) (2 / 3)^k μ_0(R)`).
  lem5_multiplicative_sampling : type_of% @lem_5_intersection_sampling
  -- Exact `2 / 3` (`k = 1`) specialization of `Lemma 5` for `§5` `UAM(SEARCH_1^{(n)})`.
  lem5_exact_two_thirds : type_of% @lem_5_exact_two_thirds_k1
  -- Stirling-free dual growth `(9 / 10) r_k ≥ (6 / 5) 2^{k - 1} ≥ (6 / 5)^k` for all `k ≥ 1`.
  stirling_free_dual_growth : type_of% @nine_tenths_dualRatioSeq_ge
  -- Small-`k` (`k ≤ 6`) failure witness for unsharpened `(C(2 k, k) / 2^{k + 1}) 2^{-k / 2} ≥ 1`.
  unsharpened_half_exp_fails_small_k : type_of% @klauck_original_half_exponent_fails_small_k
  -- Smooth Rectangle Bound LP weak duality theorem.
  smooth_rect_weak_duality : type_of% @smooth_rect_lp_weak_duality
  -- Lovász fractional rectangle cover LP weak duality as the `t = 0` specialization.
  lovasz_lp_special_case : type_of% @lovasz_cover_lp_special_case
  -- Exact disjoint leaf-rectangle partition of deterministic protocols.
  det_leaf_partition : type_of% @detCommLeafRects_partition_exact
  -- Compilation of public-coin `RandCommProtocol` into unambiguous (`t = 1`) `AMAmbigProtocol`.
  rand_to_uam : type_of% @randCommToUAM_spec
  -- Dual witness rectangle feasibility `rectPairSum R (φ + ψ) ≤ 1` for `I`-verified rectangles.
  dual_rect_feasibility : type_of% @dual_witness_rect_feasible
  -- Lemma 1 low-ambiguity `AM` lower bound on `SEARCH_k^{(N)}`.
  lem1_am_search : type_of% @lem_1_am_search_k_N
  -- Lemma 1 public-coin randomized lower bound on `SEARCH_k^{(N)}`.
  lem1_rand_search : type_of% @lem_1_rand_search_k_N
  -- Small-`n` leaf-counting lower bound for `AM` protocols on `SEARCH_n^{(k)}`.
  small_n_search_am : type_of% @small_n_search_am_bound
  -- Collision-free permutation fiber step `(k - r) n` for coordinate-permuted block embedding.
  perm_collision_free_step : type_of% @perm_collision_free_card_step
  -- Theorem 2 (`AM_{2^{ε k}}` Strong Direct Product Theorem for `SEARCH_n^{(k)}`).
  thm2_am_search_sdpt : type_of% @thm_2_am_low_ambiguity_search_sdpt
  -- Theorem 2 (`BPP` Strong Direct Product Theorem for `SEARCH_n^{(k)}`).
  thm2_rand_search_sdpt : type_of% @thm_2_rand_search_sdpt
  -- Theorem 3 (`BPP` Strong Direct Product Theorem for `NDISJ_n^{(k)}`).
  thm3_ndisj_sdpt : type_of% @thm_3_ndisj_rand_sdpt
  -- Deterministic slice-to-protocol compilation specification (`compileSliceDet_spec`).
  slice_det_compile : type_of% @compileSliceDet_spec
  -- Uniform-state-guess communicating-circuit slice compilation (`2^{-S} (1 - ε)`).
  circuit_slice_compile : type_of% @compileCircuitSlice_spec
  -- `k' = min k (N / 2)` truncation rounding guard `N < 2 (k' · (N / k'))`.
  trunc_div_guard : type_of% @two_mul_trunc_div_gt
  -- Theorem 8: `N^2 ≤ 2^58 · C · S` Boolean Matrix-Vector Product tradeoff lower bound.
  thm8_matvec_lb : type_of% @thm_8_bool_matvec_comm_space_lb
  -- Theorem 9: `N^3 ≤ 2^58 · C · S` Boolean Matrix Multiplication tradeoff lower bound.
  thm9_matmul_lb : type_of% @thm_9_bool_matmul_comm_space_lb
  -- Matching `S = 1`, `C = N (N + 1)` zero-error communicating-circuit upper bound for MatVec.
  thm8_matvec_space1_ub : type_of% @bool_matvec_space1_ub
  -- Matching `S = 1`, `C = N^2 (N + 1)` zero-error communicating-circuit upper bound for MatMul.
  thm9_matmul_space1_ub : type_of% @bool_matmul_space1_ub
  -- Rescoped `§5`: linear `UAM(SEARCH_1^{(n)}) = Ω(n)` lower bound for every `ε < 1 / 4`.
  sec5_uam_search1_lb : type_of% @uam_search1_linear_lb
  -- `T_{2, 2 h}` ambiguity `1 → 2` counterexample refuting Merlin binary search on `UAM(NDISJ_n)`.
  sec5_t2_merlin_refutation : type_of% @t2_merlin_binary_search_ambiguity_blowup
  -- Zero-error `⌈log₂ n⌉`-bit unrestricted-ambiguity `AM` upper bound on `SEARCH_1^{(n)}`.
  sec5_am_search1_log_ub : type_of% @am_unrestricted_search1_log_ub
  -- Explicit `HasAMCost (ndisjFn n) ⌈log₂ n⌉ 2` witness and `AM^{cc}` vs. `BPP^{cc}` / `UAM` gap.
  sec5_amcc_vs_bppcc_uam : type_of% @ndisj_amcc_vs_bppcc_and_uam_separation

/-- Canonical inhabited witness of `Klauck10DisjointnessSDPTAtlasPackage` verified using only
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem klauck10_disjointness_sdpt_grand_atlas : Klauck10DisjointnessSDPTAtlasPackage where
  lem4_unified_shift := @lemma4_unified_muRectOn_shift
  lem4_part1 := @lemma4_part1_two_k
  lem4_part2 := @lemma4_part2_k_to_zero
  lem4_part3 := @lemma4_part3_k_remove
  lem4_part4 := @lemma4_part4_succ_k_remove
  c0_one_over_128_insufficient := @klmy21_c0_one_over_128_insufficient
  razborov_c0_exact := @razborov_c0_exact_4m_sub_1
  subUniverse_avg := @subUniverse_muRectOn_avg
  razborov_c0_all_universes := @razborov_lifted_all_universes
  lem7_additive_sampling := @lem_7_additive_intersection_sampling
  m_2pow24_slack := @m_two_pow_24_error_bound
  lem5_multiplicative_sampling := @lem_5_intersection_sampling
  lem5_exact_two_thirds := @lem_5_exact_two_thirds_k1
  stirling_free_dual_growth := @nine_tenths_dualRatioSeq_ge
  unsharpened_half_exp_fails_small_k := @klauck_original_half_exponent_fails_small_k
  smooth_rect_weak_duality := @smooth_rect_lp_weak_duality
  lovasz_lp_special_case := @lovasz_cover_lp_special_case
  det_leaf_partition := @detCommLeafRects_partition_exact
  rand_to_uam := @randCommToUAM_spec
  dual_rect_feasibility := @dual_witness_rect_feasible
  lem1_am_search := @lem_1_am_search_k_N
  lem1_rand_search := @lem_1_rand_search_k_N
  small_n_search_am := @small_n_search_am_bound
  perm_collision_free_step := @perm_collision_free_card_step
  thm2_am_search_sdpt := @thm_2_am_low_ambiguity_search_sdpt
  thm2_rand_search_sdpt := @thm_2_rand_search_sdpt
  thm3_ndisj_sdpt := @thm_3_ndisj_rand_sdpt
  slice_det_compile := @compileSliceDet_spec
  circuit_slice_compile := @compileCircuitSlice_spec
  trunc_div_guard := @two_mul_trunc_div_gt
  thm8_matvec_lb := @thm_8_bool_matvec_comm_space_lb
  thm9_matmul_lb := @thm_9_bool_matmul_comm_space_lb
  thm8_matvec_space1_ub := @bool_matvec_space1_ub
  thm9_matmul_space1_ub := @bool_matmul_space1_ub
  sec5_uam_search1_lb := @uam_search1_linear_lb
  sec5_t2_merlin_refutation := @t2_merlin_binary_search_ambiguity_blowup
  sec5_am_search1_log_ub := @am_unrestricted_search1_log_ub
  sec5_amcc_vs_bppcc_uam := @ndisj_amcc_vs_bppcc_and_uam_separation

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Witnesses, Live Anchors & Peano-Free Barriers -/

private def wordBitWindow :
    Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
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

private theorem core_boolAnd {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w && q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp hq
    (PNP.HeytingFPBinaryBridge.core_const [false])).of_eq fun w => by cases p w <;> rfl

private theorem core_boolOr {p q : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w]))
    (hq : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [q w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w || q w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp
    (PNP.HeytingFPBinaryBridge.core_const [true]) hq).of_eq fun w => by cases p w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating simultaneous 2-fold 2-bit non-disjointness
`NDISJ_2^{(2)}` (`Klauck10` `Theorem 3`) on 8-bit words
`[x 0 0, x 0 1, x 1 0, x 1 1, y 0 0, y 0 1, y 1 0, y 1 1]`. -/
def ndisj22Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  ((wordBitBool 0 w && wordBitBool 4 w) || (wordBitBool 1 w && wordBitBool 5 w)) &&
  ((wordBitBool 2 w && wordBitBool 6 w) || (wordBitBool 3 w && wordBitBool 7 w))

/-- Constructive `Type 0` Boolean decider evaluating entry `(0, 0)` of `2 × 2` Boolean matrix
multiplication (`Klauck10` `Theorem 9`) on 8-bit words
`[A 0 0, A 0 1, A 1 0, A 1 1, B 0 0, B 0 1, B 1 0, B 1 1]`. -/
def boolMatMul2Entry00Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  (wordBitBool 0 w && wordBitBool 4 w) || (wordBitBool 1 w && wordBitBool 6 w)

/-- Exact semantic agreement between `ndisj22Word` and `ndisjKFn 2 2` across all `256` pairs of
2-fold 2-bit inputs. -/
theorem ndisj22Word_eq_ndisjKFn (x y : Fin 2 → Assignment 2) :
    ndisj22Word [x 0 0, x 0 1, x 1 0, x 1 1, y 0 0, y 0 1, y 1 0, y 1 1] =
      (ndisjKFn 2 2 x y 0 && ndisjKFn 2 2 x y 1) := by
  revert x y
  decide

/-- Exact semantic agreement between `boolMatMul2Entry00Word` and `boolMatMulFn 2 A B (0, 0)`
across all `256` pairs of `2 × 2` Boolean matrices. -/
theorem boolMatMul2Entry00Word_eq_boolMatMulFn (A B : Fin 2 → Fin 2 → Bool) :
    boolMatMul2Entry00Word [A 0 0, A 0 1, A 1 0, A 1 1, B 0 0, B 0 1, B 1 0, B 1 1] =
      boolMatMulFn 2 A B (0, 0) := by
  revert A B
  decide

/-- Both `ndisj22Word` and `boolMatMul2Entry00Word` are clocked `Type 0` polynomial-time computable
in `CorePolyTimeFn`, `BMPolyTimeFn` (via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`),
and `PolyTimeFn`. -/
theorem klauck10_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ndisj22Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ndisj22Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ndisj22Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [boolMatMul2Entry00Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [boolMatMul2Entry00Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [boolMatMul2Entry00Word w])) := by
  have hcore_nd : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ndisj22Word w]) :=
    core_boolAnd
      (core_boolOr
        (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 4))
        (core_boolAnd (core_wordBitBool 1) (core_wordBitBool 5)))
      (core_boolOr
        (core_boolAnd (core_wordBitBool 2) (core_wordBitBool 6))
        (core_boolAnd (core_wordBitBool 3) (core_wordBitBool 7)))
  have hcore_mm : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [boolMatMul2Entry00Word w]) :=
    core_boolOr
      (core_boolAnd (core_wordBitBool 0) (core_wordBitBool 4))
      (core_boolAnd (core_wordBitBool 1) (core_wordBitBool 6))
  exact ⟨⟨hcore_nd,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_nd,
      hcore_nd.toPolyTimeFn⟩,
    ⟨hcore_mm,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_mm,
      hcore_mm.toPolyTimeFn⟩⟩

/-- **Unconditional `Klauck10` + `Type 0` Clocked `BMPolyTimeFn` + Live Communication Anchors +
Peano-Free Four-Barrier Synthesis:**
Unites `Klauck10DisjointnessSDPTAtlasPackage`, concrete `decide` witnesses, clocked `Type 0`
evaluators for `NDISJ_2^{(2)}` and `2 × 2` Boolean matrix multiplication, live communication and
rectangle-duality anchors (`RandomizedQueryAndCommCore`, `FractionalRectangleCoverCore`,
`KLMY21ANDLogRankAndLiftingTheorem`, `CommunicationComplexityClassesCore`,
`BFS86CommClassSeparationsTheorem`, `LogRankSignRankAndPartitionBarriersAtlas`), all four
Peano-free complexity barriers (Natural Proofs, Algebrization, Indirect-Diagonalization Time-Space
Ceiling, Williams/Pich Bounded Arithmetic), and choice-free constructive separations, with zero
Peano-consistency assumption. -/
theorem klauck10_type0_and_peano_free_barriers_bridge :
    Klauck10DisjointnessSDPTAtlasPackage ∧
    type_of% @concrete_klauck10_witnesses ∧
    ((PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ndisj22Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ndisj22Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ndisj22Word w]) ∧
        type_of% @ndisj22Word_eq_ndisjKFn) ∧
      (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [boolMatMul2Entry00Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [boolMatMul2Entry00Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [boolMatMul2Entry00Word w]) ∧
        type_of% @boolMatMul2Entry00Word_eq_boolMatMulFn)) ∧
    type_of% @PNP.RandomizedQueryAndCommCore.minimax_randCC_iff_distCC ∧
    type_of% @PNP.RandomizedQueryAndCommCore.detComm_dist_rectPartition_err ∧
    type_of% @PNP.FractionalRectangleCoverCore.fracCover_le_coverNum_le_leafSize ∧
    type_of% @PNP.KLMY21ANDLogRankAndLiftingTheorem.udisj_bpp_lb ∧
    type_of% @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_cor_4_9_mbs_le_bppcc ∧
    type_of% @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_cor_4_9_np_counterexample ∧
    type_of% @PNP.CommunicationComplexityClassesCore.bfs_inclusion_chain ∧
    type_of% @PNP.CommunicationComplexityClassesCore.pcc_eq_upcc_inter_coupcc ∧
    type_of% @PNP.BFS86CommClassSeparationsTheorem.stdIntersectFamily_not_in_bppcc ∧
    type_of% @PNP.BFS86CommClassSeparationsTheorem.bfs86_complete_separation_landscape ∧
    PNP.LogRankSignRankAndPartitionBarriersAtlas.LogRankSignRankAndPartitionAtlas ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨klauck10_disjointness_sdpt_grand_atlas,
   @concrete_klauck10_witnesses,
   ⟨⟨klauck10_words_clocked_polytime.1.1, klauck10_words_clocked_polytime.1.2.1,
     klauck10_words_clocked_polytime.1.2.2, @ndisj22Word_eq_ndisjKFn⟩,
    ⟨klauck10_words_clocked_polytime.2.1, klauck10_words_clocked_polytime.2.2.1,
     klauck10_words_clocked_polytime.2.2.2, @boolMatMul2Entry00Word_eq_boolMatMulFn⟩⟩,
   @PNP.RandomizedQueryAndCommCore.minimax_randCC_iff_distCC,
   @PNP.RandomizedQueryAndCommCore.detComm_dist_rectPartition_err,
   @PNP.FractionalRectangleCoverCore.fracCover_le_coverNum_le_leafSize,
   @PNP.KLMY21ANDLogRankAndLiftingTheorem.udisj_bpp_lb,
   @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_cor_4_9_mbs_le_bppcc,
   @PNP.KLMY21ANDLogRankAndLiftingTheorem.klmy21_cor_4_9_np_counterexample,
   @PNP.CommunicationComplexityClassesCore.bfs_inclusion_chain,
   @PNP.CommunicationComplexityClassesCore.pcc_eq_upcc_inter_coupcc,
   @PNP.BFS86CommClassSeparationsTheorem.stdIntersectFamily_not_in_bppcc,
   @PNP.BFS86CommClassSeparationsTheorem.bfs86_complete_separation_landscape,
   PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_and_partition_barriers_atlas,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`klauck10_grand_barrier_and_escape_capstone`):**
The sole declaration across the `Klauck10` four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`Klauck10DisjointnessSDPTAtlasPackage`, the Peano-free four-barrier and communication/duality
bridge, `LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_partition_and_barriers_grand_capstone`,
and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem klauck10_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Klauck10DisjointnessSDPTAtlasPackage ∧
    type_of% @klauck10_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_partition_and_barriers_grand_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨klauck10_disjointness_sdpt_grand_atlas,
   @klauck10_type0_and_peano_free_barriers_bridge,
   @PNP.LogRankSignRankAndPartitionBarriersAtlas.logRank_signRank_partition_and_barriers_grand_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Klauck10DisjointnessSDPTAtlas
