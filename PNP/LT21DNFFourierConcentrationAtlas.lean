/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LT21DNFCoverEncodingCore
import PNP.LT21HypergraphHolderReadKCore
import PNP.LT21ReadKDNFFourierConcTheorem
import PNP.AC0AverageSensitivityBoppana97Atlas
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HHL20SignRankVsDiscrepancyAtlas

/-!
# Atlas: Read-`k` DNF Fourier Concentration & Mansour's Conjecture (`LT21`)

This synthesis atlas unifies the strictly additive, zero-black-box four-module formalization of
Victor Lecomte and Li-Yang Tan, *"Sharper bounds on the Fourier concentration of DNFs"*
(*62nd IEEE FOCS* 2021, `https://doi.org/10.1109/FOCS52979.2021.00094`;
`https://doi.org/10.48550/arXiv.2109.04525`), using zero direct `Mathlib` imports (`PNP.*` only)
and only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture

1. `PNP.LT21DNFCoverEncodingCore`: formalizes variable-read bounds (`dnfHasRead`), uniform
   variable-width (`dnfHasExactVarWidth`), contradictory-term dropping (`dnfClean`) and literal
   deduplication (`dnfNormalize`), exact `{±1}` / `{0, 1}` Fourier conversion, `Lemma 7`,
   `Lemma 10`, repaired `Algorithm 1` (`coverEncode`) and `Algorithm 2` (`coverDecode`) with
   canonical increasing variable order, repaired `Claim 13` (`|cover| ≤ d`, plus the `OR_3`
   `decide` witness `or3_claim13_eq_witness` refuting printed `l < d`), `Claim 14` exact
   inversion (plus non-monotone `decide` witness `nonMono_dnf_encode_decode_witness`),
   `Lemma 11` (Mansour's `L₁` bound), `Fact 16`, modal cover sizes `S_{d, u}`, `Lemma 18`,
   `Lemma 19`, `Lemma 20`, `Definition 21` (`numCovers`), `Lemma 22`, and `Lemma 23`.
2. `PNP.LT21HypergraphHolderReadKCore`: proves Friedgut's hypergraph Hölder inequality by
   induction on `n` with zero external black boxes (`friedgut_hypergraph_holder`), derives
   `Fact 28` (Servedio–Tan 2019 `Lemma 1.1` for non-contradictory read-`k` DNFs), proves
   `Lemma 29` (`lt21_lemma29_combinatorial`), proves `Fact 3` (`L₁ → L₂` Fourier concentration),
   proves `Fact 4` in `{0, 1}` form alongside the explicit factor-4 `{±1}` bridge and `AND_2`
   counterexample (`fact4_pm1_naive_factor_refutation`), proves `Fact 5` (width truncation
   preserving read-`k`), and discharges `Fact 6` (`C = 32`) directly from
   `Boppana97DNFInfluenceBoundCore.hastad_switching_lemma_rp` and
   `Rossman19CriticalityCore.rossman19_theorem14_fourier_tail_lmn` via
   `dnf_isCritical_max_one_16w`.
3. `PNP.LT21ReadKDNFFourierConcTheorem`: proves the repaired binomial-tail cover bound
   (`sum_choose_le_e_mul_div_pow`, `card_subsets_le_e_mul_div_pow`) replacing the false
   single-binomial step `numCovers ≤ C(k d, m)` in printed `Theorems 27` and `30`, gives
   kernel-checked `decide` refutations (`thm27_single_choose_refutation`,
   `thm27_and_thm30_param_refutations`), proves `Corollary 24` unconditionally for all
   `1 ≤ w ≤ D` (`w_0 = 1`), `Lemma 25`, `Theorem 26`, **`Theorem 1`**
   (`(4 s / ε)^{1856 log₂(log₂(k + 2) + 1) log₂(12 / ε)}`), **`Theorem 27`**
   (`2^{800 w log₂(3 / ε)}` for uniform-width DNFs with `k ≤ w / (4 log₂(e w))`),
   **`Theorem 30`** (`4 ≤ w`, explicit biased-DNF fallback `Pr[f = 1] ≥ 1 - ε/4` → constant `1`,
   and guarded `4 ≤ w < 8` monotonicity), and **`Theorem 2`** (Mansour's Conjecture
   `(4 s / ε)^{1600 log₂(12 / ε)}` for read-`k` DNFs with `k ≤ log₂ log₂ / (16 log₂ log₂ log₂)`),
   each with explicit `{±1}` bridges.
4. `PNP.LT21DNFFourierConcentrationAtlas` (this module): packages all kernel `decide` witnesses,
   bridges `LT21` to live Boppana/Rossman/Raz–Tal anchors, bundles all flagship theorems in
   `LT21DNFFourierConcentrationAtlasPackage`, constructs clocked `Type 0` `CorePolyTimeFn` /
   `BMPolyTimeFn` / `PolyTimeFn` evaluators for `or3DNF` and `nonMonoMixedDNF` via
   `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`, connects Peano-freely to all four
   complexity barriers, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
   strictly to the final capstone `lt21_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.LT21DNFFourierConcentrationAtlas

open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Rossman19CriticalityCore
open PNP.LT21DNFCoverEncodingCore
open PNP.LT21HypergraphHolderReadKCore
open PNP.LT21ReadKDNFFourierConcTheorem

/-! ## Section 1: Concrete Kernel Witnesses, Live Fourier/Switching Anchor Bridge, & Atlas Bundle -/

/-- **Concrete Kernel-Checked `LT21` Witnesses (`concrete_lt21_witnesses`):**
Verifies the `OR_3` `Claim 13(v)` `l = d` refutation (`or3_claim13_eq_witness`), the non-monotone
mixed-width read-2 encode/decode bijection (`nonMono_dnf_encode_decode_witness`), the `{±1}`
`Fact 4` `AND_2` factor-2 refutation (`fact4_pm1_naive_factor_refutation`), the concrete uniform
width-4 read-2 `numCovers = 4 > C(4, 4) = 1` refutation (`thm27_single_choose_refutation`),
and the `w = 200` / `m = 64` single-binomial refutations (`thm27_and_thm30_param_refutations`). -/
theorem concrete_lt21_witnesses :
    type_of% @or3_claim13_eq_witness ∧
    type_of% @nonMono_dnf_encode_decode_witness ∧
    type_of% @fact4_pm1_naive_factor_refutation ∧
    type_of% @thm27_single_choose_refutation ∧
    type_of% @thm27_and_thm30_param_refutations :=
  ⟨or3_claim13_eq_witness,
   nonMono_dnf_encode_decode_witness,
   fact4_pm1_naive_factor_refutation,
   thm27_single_choose_refutation,
   thm27_and_thm30_param_refutations⟩

/-- **Live Boppana (1997) / Rossman (2019) / Raz–Tal (2019) Fourier & Switching Bridge:**
Unifies our zero-black-box `LT21` switching-criticality discharge (`dnf_isCritical_max_one_16w`,
`lt21_fact6_fourier_tail_lmn`, `lt21_fact6_zeroOne_degree_concentration`) with the live
`Boppana97DNFInfluenceBoundCore` switching/truncation/influence theorems,
`Rossman19CriticalityCore.rossman19_theorem14_fourier_tail_lmn`,
`AC0AverageSensitivityBoppana97Atlas` (`boppana_fourierCoeff_eq_razTal`, `boppana97_grand_atlas`),
and `RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound`. -/
theorem lt21_boppana_rossman_raztal_bridge :
    type_of% @dnf_isCritical_max_one_16w ∧
    type_of% @lt21_fact6_fourier_tail_lmn ∧
    type_of% @lt21_fact6_zeroOne_degree_concentration ∧
    type_of% @lt21_fact6_pm1_degree_concentration ∧
    type_of% @PNP.Boppana97DNFInfluenceBoundCore.boppana97_dnf_truncate_bound ∧
    type_of% @PNP.Boppana97DNFInfluenceBoundCore.hastad_switching_lemma_rp ∧
    type_of% @PNP.Boppana97DNFInfluenceBoundCore.boppana97_width_w_dnf_avgSens_le_w ∧
    type_of% @PNP.Boppana97DNFInfluenceBoundCore.boppana97_size_s_dnf_avgSens_le_log ∧
    type_of% @PNP.Rossman19CriticalityCore.rossman19_theorem14_fourier_tail_lmn ∧
    type_of% @PNP.AC0AverageSensitivityBoppana97Atlas.boppana_fourierCoeff_eq_razTal ∧
    type_of% @PNP.AC0AverageSensitivityBoppana97Atlas.fourierCoeff_pm1_eq_neg_two_mul_boolToReal ∧
    type_of% @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_grand_atlas ∧
    type_of% @PNP.RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound :=
  ⟨@dnf_isCritical_max_one_16w,
   @lt21_fact6_fourier_tail_lmn,
   @lt21_fact6_zeroOne_degree_concentration,
   @lt21_fact6_pm1_degree_concentration,
   @PNP.Boppana97DNFInfluenceBoundCore.boppana97_dnf_truncate_bound,
   @PNP.Boppana97DNFInfluenceBoundCore.hastad_switching_lemma_rp,
   @PNP.Boppana97DNFInfluenceBoundCore.boppana97_width_w_dnf_avgSens_le_w,
   @PNP.Boppana97DNFInfluenceBoundCore.boppana97_size_s_dnf_avgSens_le_log,
   @PNP.Rossman19CriticalityCore.rossman19_theorem14_fourier_tail_lmn,
   @PNP.AC0AverageSensitivityBoppana97Atlas.boppana_fourierCoeff_eq_razTal,
   @PNP.AC0AverageSensitivityBoppana97Atlas.fourierCoeff_pm1_eq_neg_two_mul_boolToReal,
   @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_grand_atlas,
   @PNP.RazTalAC0FourierTailCore.ac0_fourier_l1_level2_bound⟩

/-- Master theorem bundle covering every core lemma, main theorem (`Theorem 1`, `Theorem 2`,
`Theorem 26`, `Theorem 27`, `Theorem 30`), inline zero-black-box discharge (Friedgut hypergraph
Hölder, Servedio–Tan `Fact 28`, Rossman/Håstad `Fact 6`), repaired binomial-tail cover bounds,
and formal boundary refutations across `LT21`
(`https://doi.org/10.1109/FOCS52979.2021.00094`,
`https://doi.org/10.48550/arXiv.2109.04525`). -/
structure LT21DNFFourierConcentrationAtlasPackage : Prop where
  -- Module 1: Cover-size-refined switching encoding, `Lemma 7`–`Lemma 23`, & concrete witnesses.
  fourier_pm1_bool01_bridge : type_of% @fourierCoeff_pm1_eq_neg_two_mul_bool01
  lemma7_pm1 : type_of% @lt21_lemma7_pm1
  lemma7_bool01 : type_of% @lt21_lemma7_bool01
  lemma10_level_l1 : type_of% @lt21_lemma10_level_l1_le_card
  claim13_invariants : type_of% @coverEncode_invariants
  claim14_inversion : type_of% @coverDecode_coverEncode
  lemma11_mansour_l1 : type_of% @lt21_lemma11_mansour_l1_bound
  fact16_cover_props : type_of% @lt21_fact16_cover_properties
  lemma18_abs_sdu : type_of% @lt21_lemma18_abs_fourier_Sdu
  lemma19_sum_sdu : type_of% @lt21_lemma19_sum_Sdu_card
  lemma20_onenorm_sdu : type_of% @lt21_lemma20_onenorm_Sdu
  lemma22_prob_numCovers : type_of% @lt21_lemma22_prob_le_numCovers
  lemma23_twonorm_sdu : type_of% @lt21_lemma23_twonorm_Sdu
  or3_claim13_witness : type_of% @or3_claim13_eq_witness
  nonMono_bijection_witness : type_of% @nonMono_dnf_encode_decode_witness
  -- Module 2: Friedgut hypergraph Hölder, `Fact 28`, `Lemma 29`, `Facts 3–6`.
  friedgut_holder : type_of% @friedgut_hypergraph_holder
  fact28_st19_readk : type_of% @lt21_fact28_st19_readk_dnf
  lemma29_combinatorial : type_of% @lt21_lemma29_combinatorial.{0}
  fact3_subset_conc : type_of% @fact3_subset_one_norm_concentration
  fact3_global_conc : type_of% @lt21_fact3_one_norm_concentration
  fact4_zeroOne : type_of% @lt21_fact4_zeroOne
  fact4_pm1 : type_of% @lt21_fact4_pm1
  zeroOne_to_pm1_bridge : type_of% @zeroOne_to_pm1_concentratedOn
  fact4_naive_refutation : type_of% @fact4_pm1_naive_factor_refutation
  fact5_width_trunc : type_of% @lt21_fact5_width_truncation
  fact5_eps_approx : type_of% @lt21_fact5_eps_approx
  dnf_criticality : type_of% @dnf_isCritical_max_one_16w
  fact6_zeroOne : type_of% @lt21_fact6_zeroOne_degree_concentration
  fact6_pm1 : type_of% @lt21_fact6_pm1_degree_concentration
  -- Module 3: Repaired binomial tail, `Corollary 24`, `Lemma 25`, `Theorems 26, 1, 27, 30, 2`.
  repaired_binom_tail : type_of% @sum_choose_le_e_mul_div_pow
  repaired_subset_tail : type_of% @card_subsets_le_e_mul_div_pow.{0}
  thm27_choose_refutation : type_of% @thm27_single_choose_refutation
  thm27_thm30_param_refutation : type_of% @thm27_and_thm30_param_refutations
  cor24_twonorm_sum : type_of% @cor24_twonorm_sum_le
  geom_tail_quarter : type_of% @geom_tail_quarter_le
  master_zeroOne_engine : type_of% @lt21_master_zeroOne_concentration
  lemma25_numCovers : type_of% @lt21_lemma25_numCovers_le
  theorem26_zeroOne : type_of% @lt21_theorem26_width_readk_dnf
  theorem26_pm1 : type_of% @lt21_theorem26_width_readk_dnf_pm1
  theorem1_zeroOne : type_of% @lt21_theorem1_size_readk_dnf
  theorem1_pm1 : type_of% @lt21_theorem1_size_readk_dnf_pm1
  theorem27_zeroOne : type_of% @lt21_theorem27_uniform_width_dnf
  theorem27_pm1 : type_of% @lt21_theorem27_uniform_width_dnf_pm1
  theorem30_zeroOne : type_of% @lt21_theorem30_small_read_width_dnf
  theorem30_pm1 : type_of% @lt21_theorem30_small_read_width_dnf_pm1
  theorem2_zeroOne : type_of% @lt21_theorem2_small_read_size_dnf
  theorem2_mansour_zeroOne : type_of% @lt21_theorem2_mansour_read_bound
  theorem2_mansour_pm1 : type_of% @lt21_theorem2_mansour_read_bound_pm1

/-- Canonical inhabited witness of `LT21DNFFourierConcentrationAtlasPackage` verified using only
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem lt21_dnf_fourier_concentration_grand_atlas :
    LT21DNFFourierConcentrationAtlasPackage where
  fourier_pm1_bool01_bridge := @fourierCoeff_pm1_eq_neg_two_mul_bool01
  lemma7_pm1 := @lt21_lemma7_pm1
  lemma7_bool01 := @lt21_lemma7_bool01
  lemma10_level_l1 := @lt21_lemma10_level_l1_le_card
  claim13_invariants := @coverEncode_invariants
  claim14_inversion := @coverDecode_coverEncode
  lemma11_mansour_l1 := @lt21_lemma11_mansour_l1_bound
  fact16_cover_props := @lt21_fact16_cover_properties
  lemma18_abs_sdu := @lt21_lemma18_abs_fourier_Sdu
  lemma19_sum_sdu := @lt21_lemma19_sum_Sdu_card
  lemma20_onenorm_sdu := @lt21_lemma20_onenorm_Sdu
  lemma22_prob_numCovers := @lt21_lemma22_prob_le_numCovers
  lemma23_twonorm_sdu := @lt21_lemma23_twonorm_Sdu
  or3_claim13_witness := @or3_claim13_eq_witness
  nonMono_bijection_witness := @nonMono_dnf_encode_decode_witness
  friedgut_holder := @friedgut_hypergraph_holder
  fact28_st19_readk := @lt21_fact28_st19_readk_dnf
  lemma29_combinatorial := @lt21_lemma29_combinatorial.{0}
  fact3_subset_conc := @fact3_subset_one_norm_concentration
  fact3_global_conc := @lt21_fact3_one_norm_concentration
  fact4_zeroOne := @lt21_fact4_zeroOne
  fact4_pm1 := @lt21_fact4_pm1
  zeroOne_to_pm1_bridge := @zeroOne_to_pm1_concentratedOn
  fact4_naive_refutation := @fact4_pm1_naive_factor_refutation
  fact5_width_trunc := @lt21_fact5_width_truncation
  fact5_eps_approx := @lt21_fact5_eps_approx
  dnf_criticality := @dnf_isCritical_max_one_16w
  fact6_zeroOne := @lt21_fact6_zeroOne_degree_concentration
  fact6_pm1 := @lt21_fact6_pm1_degree_concentration
  repaired_binom_tail := @sum_choose_le_e_mul_div_pow
  repaired_subset_tail := @card_subsets_le_e_mul_div_pow.{0}
  thm27_choose_refutation := @thm27_single_choose_refutation
  thm27_thm30_param_refutation := @thm27_and_thm30_param_refutations
  cor24_twonorm_sum := @cor24_twonorm_sum_le
  geom_tail_quarter := @geom_tail_quarter_le
  master_zeroOne_engine := @lt21_master_zeroOne_concentration
  lemma25_numCovers := @lt21_lemma25_numCovers_le
  theorem26_zeroOne := @lt21_theorem26_width_readk_dnf
  theorem26_pm1 := @lt21_theorem26_width_readk_dnf_pm1
  theorem1_zeroOne := @lt21_theorem1_size_readk_dnf
  theorem1_pm1 := @lt21_theorem1_size_readk_dnf_pm1
  theorem27_zeroOne := @lt21_theorem27_uniform_width_dnf
  theorem27_pm1 := @lt21_theorem27_uniform_width_dnf_pm1
  theorem30_zeroOne := @lt21_theorem30_small_read_width_dnf
  theorem30_pm1 := @lt21_theorem30_small_read_width_dnf_pm1
  theorem2_zeroOne := @lt21_theorem2_small_read_size_dnf
  theorem2_mansour_zeroOne := @lt21_theorem2_mansour_read_bound
  theorem2_mansour_pm1 := @lt21_theorem2_mansour_read_bound_pm1

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Evaluators & Peano-Free Four-Barrier Bridge -/

private def wordBitWindow :
    Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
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

private theorem core_boolNot {p : PNP.HeytingRefutationLattice.Word → Bool}
    (hp : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [p w])) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [!p w]) :=
  (PNP.HeytingFPBinaryBridge.core_iteBool hp
    (PNP.HeytingFPBinaryBridge.core_const [false])
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun w => by cases p w <;> rfl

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

/-- Constructive `Type 0` Boolean decider evaluating `or3DNF` (`x_0 ∨ x_1 ∨ x_2`) on 3-bit words. -/
def or3Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  (wordBitBool 0 w || wordBitBool 1 w) || wordBitBool 2 w

/-- Constructive `Type 0` Boolean decider evaluating `nonMonoMixedDNF`
(`(¬x_0 ∧ x_1) ∨ (x_0 ∧ ¬x_2 ∧ x_3) ∨ (¬x_1 ∧ x_2)`) on 4-bit words. -/
def nonMonoDNFWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  ((!wordBitBool 0 w && wordBitBool 1 w) ||
    ((wordBitBool 0 w && !wordBitBool 2 w) && wordBitBool 3 w)) ||
  (!wordBitBool 1 w && wordBitBool 2 w)

/-- Exact semantic agreement between `or3Word` / `nonMonoDNFWord` and `or3DNF.eval` /
`nonMonoMixedDNF.eval` across all Boolean inputs, verified by kernel `decide`. -/
theorem lt21_words_eq_dnf_eval :
    (∀ x : Fin 3 → Bool, or3Word [x 0, x 1, x 2] = or3DNF.eval x) ∧
    (∀ x : Fin 4 → Bool, nonMonoDNFWord [x 0, x 1, x 2, x 3] = nonMonoMixedDNF.eval x) := by
  decide

/-- Both `or3Word` and `nonMonoDNFWord` are clocked `Type 0` polynomial-time computable in
`CorePolyTimeFn`, `BMPolyTimeFn` (via `HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`),
and `PolyTimeFn`. -/
theorem lt21_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [or3Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [or3Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [or3Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nonMonoDNFWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [nonMonoDNFWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [nonMonoDNFWord w])) := by
  have hcore_or3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [or3Word w]) :=
    core_boolOr (core_boolOr (core_wordBitBool 0) (core_wordBitBool 1)) (core_wordBitBool 2)
  have ht1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun w => [!wordBitBool 0 w && wordBitBool 1 w]) :=
    core_boolAnd (core_boolNot (core_wordBitBool 0)) (core_wordBitBool 1)
  have ht2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun w => [(wordBitBool 0 w && !wordBitBool 2 w) && wordBitBool 3 w]) :=
    core_boolAnd (core_boolAnd (core_wordBitBool 0) (core_boolNot (core_wordBitBool 2)))
      (core_wordBitBool 3)
  have ht3 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun w => [!wordBitBool 1 w && wordBitBool 2 w]) :=
    core_boolAnd (core_boolNot (core_wordBitBool 1)) (core_wordBitBool 2)
  have hcore_nm : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nonMonoDNFWord w]) :=
    core_boolOr (core_boolOr ht1 ht2) ht3
  exact ⟨⟨hcore_or3,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_or3,
      hcore_or3.toPolyTimeFn⟩,
    ⟨hcore_nm,
      (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_nm,
      hcore_nm.toPolyTimeFn⟩⟩

/-- **Unconditional `LT21` + `Type 0` Clocked `BMPolyTimeFn` + Peano-Free Four-Barrier Synthesis:**
Unites `LT21DNFFourierConcentrationAtlasPackage`, `concrete_lt21_witnesses`,
`lt21_boppana_rossman_raztal_bridge`, clocked `Type 0` evaluators for `or3DNF` and
`nonMonoMixedDNF`, `HeytingFPBinaryBridge` search-ideal synthesis,
`HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge`, all
four Peano-free complexity barriers (Natural Proofs, Algebrization, Indirect-Diagonalization
Time-Space Ceiling, Williams/Pich Bounded Arithmetic), and choice-free constructive separations
(`unconditional_constructive_separations_choice_free`), with zero Peano-consistency assumption. -/
theorem lt21_type0_and_peano_free_barriers_bridge :
    LT21DNFFourierConcentrationAtlasPackage ∧
    type_of% @concrete_lt21_witnesses ∧
    type_of% @lt21_boppana_rossman_raztal_bridge ∧
    ((PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [or3Word w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [or3Word w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [or3Word w]) ∧
        (∀ x : Fin 3 → Bool, or3Word [x 0, x 1, x 2] = or3DNF.eval x)) ∧
      (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nonMonoDNFWord w]) ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [nonMonoDNFWord w]) ∧
        PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [nonMonoDNFWord w]) ∧
        (∀ x : Fin 4 → Bool, nonMonoDNFWord [x 0, x 1, x 2, x 3] = nonMonoMixedDNF.eval x))) ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨lt21_dnf_fourier_concentration_grand_atlas,
   @concrete_lt21_witnesses,
   @lt21_boppana_rossman_raztal_bridge,
   ⟨⟨lt21_words_clocked_polytime.1.1, lt21_words_clocked_polytime.1.2.1,
     lt21_words_clocked_polytime.1.2.2, lt21_words_eq_dnf_eval.1⟩,
    ⟨lt21_words_clocked_polytime.2.1, lt21_words_clocked_polytime.2.2.1,
     lt21_words_clocked_polytime.2.2.2, lt21_words_eq_dnf_eval.2⟩⟩,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_peano_free_four_barriers_and_bounded_arith_bridge,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`lt21_grand_barrier_and_escape_capstone`):**
The sole declaration in the `LT21` four-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`LT21DNFFourierConcentrationAtlasPackage`, the Peano-free four-barrier bridge,
`HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem lt21_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    LT21DNFFourierConcentrationAtlasPackage ∧
    type_of% @lt21_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨lt21_dnf_fourier_concentration_grand_atlas,
   @lt21_type0_and_peano_free_barriers_bridge,
   @PNP.HHL20SignRankVsDiscrepancyAtlas.hhl20_grand_barrier_and_escape_capstone,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.LT21DNFFourierConcentrationAtlas
