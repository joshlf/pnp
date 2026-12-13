/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HY13NoncommMonotoneCircuitCore
import PNP.HY13CentralDecompDisjLBCore
import PNP.HY13FormulaVsMonoCircuitSepTheorem
import PNP.NonnegRankVsMonotoneABPSepCore
import PNP.HWYSumOfSquaresToNCCircuitLB
import PNP.Nisan91ExactRankCharCore
import PNP.ACDM18UniformBMWordArithCore
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# HY13 Exponential Separation of Non-Commutative Formulas vs. Monotone Circuits & ABPs Atlas

Master synthesis of our strictly additive, zero-black-box formalization of Pavel Hrubeš and
Amir Yehudayoff, *Formulas are Exponentially Stronger than Monotone Circuits in Non-commutative
Setting* (ECCC `TR12-061`, `https://eccc.weizmann.ac.il/report/2012/061/`; *CCC '13*, pp. 10–14,
`https://doi.org/10.1109/CCC.2013.11`), built with `0` Mathlib imports in the Atlas and uniting:

1. **Module 1 (`PNP.HY13NoncommMonotoneCircuitCore`):** `disjSqPoly` (`D_n`), `[HY13-E1]` refutation
   of the printed `g_{ij}` `j > i` typo alongside both the repaired `Theorem 1` formula and sharper
   half-size identity `D_n = (x_0 + x_1)^{2n} - ∑ g_i^2 + 2 ∑_{i < j} g_{ij}^2` (plus char-`2`
   collapse), `[HY13-E3]` zero-gate pruning (`pruneHomogCircuit`), and `Lemma 4` wired into
   `HWYNCStructureAndTensorDecompCore.hwy11_balanced_structure_decomp`.
2. **Module 2 (`PNP.HY13CentralDecompDisjLBCore`):** `[HY13-E2]` all-`N` padded-block alignment
   (`blockChoice`, `N = 3M + s`, zero `12 | N` restriction), `[HY13-E4]` `NCPattern` factor-order
   reversal, `wrapTerm_fiber_rect`, zero-black-box bridges to `KLMY21.udisj_rect_corruption` and
   `Klauck10.razborov_lifted_all_universes`, and `Lemma 5` (`hy13_lemma5_central_term_bound`,
   `hy13_lemma5_klauck10_bound`).
3. **Module 3 (`PNP.HY13FormulaVsMonoCircuitSepTheorem`):** `HY13 Theorem 2`
   (`2 ^ ((N / 3 + 1) / 192 - 4) ≤ (2 * N + 1) * C.size` over `NNRat`, `ℚ`, `ℝ`, `Nat` plus
   `Klauck10` exponential real bound), simultaneous `O(N^3)` formula / `O(N^4)` general ABP vs.
   `2^{Ω(N)}` monotone circuit / formula / ABP / weakly-monotone ABP separations, and `[HY13-E5]`
   `§4` exact `ℚ`-rank `1 + n + binom(n, 2)` (`1 + n` over `ZMod 2`) vs. `2^{Ω(n)}` `covRank` /
   `weakNonnegRank` / `nonnegRank` wired into `ConicalJuntaAndNonnegRankCore`.
4. **Atlas Synthesis, Kernel `decide` Witnesses, Clocked `Type 0` Builders, & Four-Barrier Fence:**
   Cross-module synthesis (`TR19-100`, `Nisan '91`, `HWY '11`), clocked `CorePolyTimeFn` /
   `BMPolyTimeFn` / `BMDecidableInP` / `PolyTimeFn` builders (`disjSqFormulaBuildW`,
   `disjSqInterCountW`, `disjSqEntryUnaryW`, `disjSqSupportBitW`), Peano-free 4-barrier fence, and
   isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` capstone.
-/

set_option autoImplicit false

namespace PNP.HY13NoncommMonotoneSepAtlas

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.NonnegRankWeakRankMeasuresCore
open PNP.HY13NoncommMonotoneCircuitCore
open PNP.HY13CentralDecompDisjLBCore
open PNP.HY13FormulaVsMonoCircuitSepTheorem

/-! ## Section 1: Unified `HY13` Core Modules 1–3 & Kernel `decide` Witnesses -/

/-- **Module 1 Bundle (`hy13_module1_circuit_and_formula_core`):**
Unites `disjSqPoly`, `[HY13-E1]` typo counterexample, `Theorem 1` repaired and half-size formulas,
`ZMod 2` collapse, `[HY13-E3]` dead-gate non-homogeneity witness, `pruneHomogCircuit_spec`,
and `Lemma 4` (`monotone_hwy_balanced_decomp`, `nnrat_hwy_balanced_decomp`). -/
theorem hy13_module1_circuit_and_formula_core :
    (type_of% @disjSqPoly_isHomog.{0}) ∧
    (type_of% @ncCoeff_disjSqPoly.{0}) ∧
    (type_of% @hy13_e1_typo_counterexample.{0}) ∧
    (type_of% @hy13_theorem1_repaired_and_halfsize.{0}) ∧
    (type_of% @hy13_theorem1_char2_collapse) ∧
    (type_of% @ncFormulaToNCCircuit_size.{0}) ∧
    (type_of% @ncFormulaToNCCircuit_evalOut.{0}) ∧
    (type_of% @ncFormulaToNCCircuit_isMonotone.{0}) ∧
    (type_of% @hy13_e3_dead_gate_non_homog_witness) ∧
    (type_of% @pruneHomogCircuit_spec.{0}) ∧
    (type_of% @monotone_hwy_balanced_decomp.{0}) ∧
    (type_of% @nnrat_hwy_balanced_decomp) :=
  ⟨@disjSqPoly_isHomog.{0},
   @ncCoeff_disjSqPoly.{0},
   @hy13_e1_typo_counterexample.{0},
   @hy13_theorem1_repaired_and_halfsize.{0},
   @hy13_theorem1_char2_collapse,
   @ncFormulaToNCCircuit_size.{0},
   @ncFormulaToNCCircuit_evalOut.{0},
   @ncFormulaToNCCircuit_isMonotone.{0},
   @hy13_e3_dead_gate_non_homog_witness,
   @pruneHomogCircuit_spec.{0},
   @monotone_hwy_balanced_decomp.{0},
   @nnrat_hwy_balanced_decomp⟩

/-- **Module 2 Bundle (`hy13_module2_decomp_and_corruption_core`):**
Unites all-`N` padded-block alignment (`[HY13-E2]`), `[HY13-E4]` `NCPattern` factor-order reversal,
`wrapTerm_fiber_rect`, `KLMY21`/`Klauck10` double-counting and disjoint corruption bridges, and
both forms of `HY13 Lemma 5` (`hy13_lemma5_central_term_bound`, `hy13_lemma5_klauck10_bound`). -/
theorem hy13_module2_decomp_and_corruption_core :
    (type_of% @blockChoice_spec) ∧
    (type_of% @balancedWrapTerm_blockChoice_spec.{0}) ∧
    (type_of% @hy13_e4_wrapTerm_pattern_factor_order.{0}) ∧
    (type_of% @wrapTerm_fiber_rect.{0}) ∧
    (type_of% @udisjD0_card_mul_eq_tset) ∧
    (type_of% @udisj_rect_corruption_disjoint) ∧
    (type_of% @klauck10_rect_corruption_disjoint) ∧
    (type_of% @lambda3Set_card) ∧
    (type_of% @lambda3Set_interCount_eq_zero) ∧
    (type_of% @hy13_lemma5_central_term_bound.{0}) ∧
    (type_of% @hy13_lemma5_klauck10_bound.{0}) :=
  ⟨@blockChoice_spec,
   @balancedWrapTerm_blockChoice_spec.{0},
   @hy13_e4_wrapTerm_pattern_factor_order.{0},
   @wrapTerm_fiber_rect.{0},
   @udisjD0_card_mul_eq_tset,
   @udisj_rect_corruption_disjoint,
   @klauck10_rect_corruption_disjoint,
   @lambda3Set_card,
   @lambda3Set_interCount_eq_zero,
   @hy13_lemma5_central_term_bound.{0},
   @hy13_lemma5_klauck10_bound.{0}⟩

/-- **Module 3 Bundle (`hy13_module3_sep_and_rank_core`):**
Unites `HY13 Theorem 2` (`posZeroCancel`, `NNRat`, `ℚ`, `ℝ`, `Klauck10`), exponential `covRank` /
`weakNonnegRank` / `nonnegRank` lower bounds, exact `§4` rank `1 + n + binom(n, 2)` vs.
characteristic-`2` `1 + n` (`[HY13-E5]`), and the full formula vs. monotone circuit/ABP separation. -/
theorem hy13_module3_sep_and_rank_core :
    (type_of% @hy13_theorem2_posZeroCancel.{0}) ∧
    (type_of% @hy13_theorem2_nnrat) ∧
    (type_of% @hy13_theorem2_rat) ∧
    (type_of% @hy13_theorem2_real) ∧
    (type_of% @hy13_theorem2_klauck10_real.{0}) ∧
    (type_of% @disjSqMat_covRank_ge) ∧
    (type_of% @disjSqMat_weakNonnegRank_ge) ∧
    (type_of% @disjSqMat_nonnegRank_ge) ∧
    (type_of% @disjSqMat_rank_le) ∧
    (type_of% @disjSqMat_rank_ge) ∧
    (type_of% @hy13_section4_rank_vs_nonnegRank) ∧
    (type_of% @hy13_formula_vs_monotone_circuit_and_abp_sep) :=
  ⟨@hy13_theorem2_posZeroCancel.{0},
   @hy13_theorem2_nnrat,
   @hy13_theorem2_rat,
   @hy13_theorem2_real,
   @hy13_theorem2_klauck10_real.{0},
   @disjSqMat_covRank_ge,
   @disjSqMat_weakNonnegRank_ge,
   @disjSqMat_nonnegRank_ge,
   @disjSqMat_rank_le,
   @disjSqMat_rank_ge,
   @hy13_section4_rank_vs_nonnegRank,
   @hy13_formula_vs_monotone_circuit_and_abp_sep⟩

/-- Kernel-checked `decide` witnesses verifying concrete `disjSqNat` values, padded-block splits
(`N ∈ {3, 4, 5, 11, 12, 13}`), small `blockChoice` cases, and `1 + n + binom(n, 2)` vs. `1 + n`
matrix dimensions at `n ∈ {0, 1, 2, 3, 4, 5}`. -/
theorem hy13_kernel_decide_witnesses :
    (disjSqNat 0 = 1 ∧ disjSqNat 1 = 0 ∧ disjSqNat 2 = 1 ∧ disjSqNat 3 = 4 ∧ disjSqNat 4 = 9) ∧
    (1 + 0 + Nat.choose 0 2 = 1 ∧ 1 + 1 + Nat.choose 1 2 = 2 ∧
     1 + 2 + Nat.choose 2 2 = 4 ∧ 1 + 3 + Nat.choose 3 2 = 7 ∧
     1 + 4 + Nat.choose 4 2 = 11 ∧ 1 + 5 + Nat.choose 5 2 = 16) ∧
    ((smallSubsets 0).card = 1 ∧ (smallSubsets 1).card = 2 ∧ (smallSubsets 2).card = 4) ∧
    ((unitSubsets 0).card = 1 ∧ (unitSubsets 1).card = 2 ∧ (unitSubsets 2).card = 3) ∧
    (type_of% @blockChoice_small_examples) := by
  refine ⟨by decide, by decide, ?_, ?_, @blockChoice_small_examples⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [smallSubsets_card]
  · refine ⟨?_, ?_, ?_⟩ <;> simp [unitSubsets_card]

/-! ## Section 2: Cross-Module Complexity Anchors (`TR19-100`, `Nisan '91`, `HWY '11`) -/

/-- **Cross-Module Algebraic & Nonnegative-Rank Anchor Synthesis
(`hy13_cross_module_anchors_bridge`):**
Connects `HY13` directly with:
1. `NonnegRankVsMonotoneABPSepCore.tr19100_core_results_bundle` (`TR19-100`: `rk = 8 < 9 = rk+`
   constant gap vs. `HY13`'s polynomial `1 + n + binom(n, 2)` vs. exponential `2^{Ω(n)}` gap);
2. `Nisan91ExactRankCharCore.nisan91_exact_rank_characterization` (`Nisan '91`: general `NCABP` size
   `minNCABPSize ℚ (2 * n) (disjSqPoly ℚ n) = ∑ k, (nisanMat ...).rank` and formula bound);
3. `HWYSumOfSquaresToNCCircuitLB.hwy11_sos_superlinear_implies_exp_ncPerm_lb` (`HWY '11`:
   conditional `2^{Ω(k)}` general non-commutative circuit lower bound for `ncPerm`, contrasting
   with `HY13`'s unconditional `O(N^3)` formula vs. `2^{Ω(N)}` monotone circuit separation). -/
theorem hy13_cross_module_anchors_bridge :
    (type_of% @PNP.NonnegRankVsMonotoneABPSepCore.tr19100_core_results_bundle) ∧
    (type_of% @PNP.Nisan91ExactRankCharCore.nisan91_exact_rank_characterization.{0}) ∧
    (type_of% @PNP.HWYSumOfSquaresToNCCircuitLB.hwy11_sos_superlinear_implies_exp_ncPerm_lb.{0}) ∧
    (∀ n : Nat,
      (nisanMat (disjSqPoly ℚ n) (2 * n) n).rank = 1 + n + Nat.choose n 2 ∧
      minNCABPSize ℚ (2 * n) (disjSqPoly ℚ n) =
        ∑ k : Fin (2 * n + 1), (nisanMat (disjSqPoly ℚ n) (2 * n) k.val).rank ∧
      (∀ B : NCABP ℚ 2 (2 * n), B.evalPoly = disjSqPoly ℚ n →
        1 + n + Nat.choose n 2 ≤ B.width ⟨n, by omega⟩) ∧
      (∀ B : NCABP ℚ 2 (2 * n), IsMonotoneNCABP B → B.evalPoly = disjSqPoly ℚ n →
        2 ^ ((n + 1) / 192 - 4) ≤ B.width ⟨n, by omega⟩)) := by
  refine ⟨@PNP.NonnegRankVsMonotoneABPSepCore.tr19100_core_results_bundle,
    @PNP.Nisan91ExactRankCharCore.nisan91_exact_rank_characterization.{0},
    @PNP.HWYSumOfSquaresToNCCircuitLB.hwy11_sos_superlinear_implies_exp_ncPerm_lb.{0}, fun n => ?_⟩
  have hhom := disjSqPoly_isHomog ℚ n
  have hrk := ((hy13_section4_rank_vs_nonnegRank n).1 ℚ (by decide)).2
  have hnisan := nisan91_exact_rank_characterization ℚ hhom
  refine ⟨hrk, hnisan.2.2.1, fun B hB => ?_, fun B hBm hB => ?_⟩
  · simpa only [hrk] using (hnisan.1 B hB).1 ⟨n, by omega⟩
  · have hmeas := (disjSqMat_rank_measures_eq_nisanMat ℚ n).2.2
    have hnn := (disjSqMat_nonnegRank_ge ℚ n).1
    have hp1 := (prop1_monotone_width_ge_nonnegRank B hBm hB).1 ⟨n, by omega⟩
    exact le_trans hnn (hmeas ▸ hp1)

/-! ## Section 3: Constructive Clocked `Type 0` Builders & Verified Decoders -/

section Type0ClockedBuilders

open PNP.HeytingRefutationLattice
  (Word PolyTimeFn pairWord unpairWord fstWord sndWord isPairWord
    pairWord_length fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge
  (BMDecidableInP BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_comp core_pair core_append core_eq core_ite core_iteBool
    core_fst core_snd core_tailW core_headBit core_isNil core_consBit core_polyBudget
    core_unaryLenMul)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
    core_notW encodeIntB decodeIntB isCanonIntB encodeIntB_spec)
open PNP.ImpagliazzoFiveWorldsCore
  (dropUnary dropUnary_eq unaryLe unaryLe_eq core_dropUnary core_unaryLe)
open PNP.ACDM18UniformBMWordArithCore
  (core_boundedIndexFold_len bmDecidableInP_of_corePolyTimeFn core_unaryLT_word unaryLT unaryLT_eq)

private theorem headD_drop_eq {α : Type} (l : List α) (d : α) (k : Nat) :
    (l.drop k).headD d = l[k]?.getD d := by
  induction l generalizing k with
  | nil => simp
  | cons a tl ih =>
      cases k with
      | zero => simp
      | succ k' => exact ih k'

private theorem tail_drop_eq {α : Type} (l : List α) (k : Nat) :
    (l.drop k).tail = l.drop (k + 1) := by
  induction l generalizing k with
  | nil => simp
  | cons a tl ih =>
      cases k with
      | zero => simp
      | succ k' => exact ih k'

/-! ### Part 3A: `Type 0` Disjointness-Squared Kernel Evaluator & Support Decider -/

private def wordInterCountPrefix (u v : Word) : Nat → Nat
  | 0 => 0
  | k + 1 => wordInterCountPrefix u v k +
      if (u.drop k).headD false && (v.drop k).headD false then 1 else 0

private def interCountStepW (_z _idxW st : Word) : Word :=
  let remUV := fstWord st
  let remU := fstWord remUV
  let remV := sndWord remUV
  let cnt := sndWord st
  let cnt' := if remU.headD false && remV.headD false then true :: cnt else cnt
  pairWord (pairWord remU.tail remV.tail) cnt'

/-- Constructive `Type 0` clocked `Word → Word` transducer computing `interCount` in unary on
`z = pairWord u v`. -/
def disjSqInterCountW (z : Word) : Word :=
  sndWord ((List.range (fstWord z).length).foldl
    (fun st k => interCountStepW z (List.replicate k true) st)
    (pairWord (pairWord (fstWord z) (sndWord z)) []))

/-- Constructive `Type 0` clocked `Word → Word` transducer evaluating `(disjSqNat (interCount u v))`
in unary on `z = pairWord u v`. -/
def disjSqEntryUnaryW (z : Word) : Word :=
  let cw := disjSqInterCountW z
  if cw.isEmpty then [true]
  else List.replicate (cw.tail.length * cw.tail.length) true

/-- Constructive `Type 0` clocked `Word → Bool` decider testing `disjSqMat ℚ n u v ≠ 0`
(`interCount u v ≠ 1`) on `z = pairWord u v`. -/
def disjSqSupportBitW (z : Word) : Bool :=
  !(disjSqInterCountW z == [true])

/-- `CorePolyTimeFn`, `BMPolyTimeFn`, `BMDecidableInP`, and `PolyTimeFn` certificates for
`disjSqInterCountW`, `disjSqEntryUnaryW`, and `disjSqSupportBitW`. -/
theorem disjSqEval_clocked_polytime :
    (CorePolyTimeFn disjSqInterCountW ∧ BMPolyTimeFn disjSqInterCountW ∧
      PolyTimeFn disjSqInterCountW) ∧
    (CorePolyTimeFn disjSqEntryUnaryW ∧ BMPolyTimeFn disjSqEntryUnaryW ∧
      PolyTimeFn disjSqEntryUnaryW) ∧
    (CorePolyTimeFn (fun z => [disjSqSupportBitW z]) ∧
      BMPolyTimeFn (fun z => [disjSqSupportBitW z]) ∧
      BMDecidableInP disjSqSupportBitW ∧
      PolyTimeFn (fun z => [disjSqSupportBitW z])) := by
  have hstep : CorePolyTimeFn (fun p =>
      interCountStepW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_snd_of core_snd
    have hremUV := core_fst_of hst
    have hremU := core_fst_of hremUV
    have hremV := core_snd_of hremUV
    have hcnt := core_snd_of hst
    have hcond : CorePolyTimeFn (fun p =>
        [(fstWord (fstWord (sndWord (sndWord p)))).headD false &&
         (sndWord (fstWord (sndWord (sndWord p)))).headD false]) :=
      (core_iteBool (core_headBool_of hremU) (core_headBool_of hremV) (core_const [false])).of_eq
        fun p => by
          cases (fstWord (fstWord (sndWord (sndWord p)))).headD false <;> rfl
    exact (core_pair (core_pair (core_tailW_of hremU) (core_tailW_of hremV))
      (core_iteBool hcond (core_consBit_of hcnt true) hcnt)).of_eq fun p => rfl
  let Inv (z : Word) (k : Nat) (st : Word) : Prop :=
    k ≤ (fstWord z).length ∧
    st = pairWord (pairWord ((fstWord z).drop k) ((sndWord z).drop k))
      (List.replicate (wordInterCountPrefix (fstWord z) (sndWord z) k) true)
  have hwc_le : ∀ z k, wordInterCountPrefix (fstWord z) (sndWord z) k ≤ k := by
    intro z k
    induction k with
    | zero => simp [wordInterCountPrefix]
    | succ k ih =>
        dsimp only [wordInterCountPrefix]
        split_ifs <;> omega
  have hfold : CorePolyTimeFn (fun z =>
      (List.range (fstWord z).length).foldl
        (fun st k => interCountStepW z (List.replicate k true) st)
        (pairWord (pairWord (fstWord z) (sndWord z)) [])) := by
    refine core_boundedIndexFold_len core_fst
      (core_pair (core_pair core_fst core_snd) (core_const []))
      (core_polyBudget 7 1) hstep Inv
      (fun z => ⟨Nat.zero_le _, rfl⟩)
      (fun z k st hk ⟨_, hst⟩ => by
        refine ⟨hk, ?_⟩
        rw [hst]
        dsimp only [interCountStepW]
        simp only [fstWord_pairWord, sndWord_pairWord, tail_drop_eq]
        dsimp only [wordInterCountPrefix]
        cases (((fstWord z).drop k).headD false && ((sndWord z).drop k).headD false)
        · rfl
        · simp [List.replicate_succ])
      (fun z k st ⟨hk, hst⟩ => by
        rw [hst, pairWord_length, pairWord_length, List.length_drop, List.length_drop,
          List.length_replicate, List.length_replicate]
        have h1 : (fstWord z).length ≤ z.length := fstWord_length_le z
        have h2 : (sndWord z).length ≤ z.length := sndWord_length_le z
        have h3 := hwc_le z k
        simp only [Nat.pow_one]
        omega)
  have hic : CorePolyTimeFn disjSqInterCountW := (core_snd_of hfold).of_eq fun _ => rfl
  have hent : CorePolyTimeFn disjSqEntryUnaryW :=
    (core_iteBool (core_isNil_of hic) (core_const [true])
      (core_unaryLenMul (core_tailW_of hic) (core_tailW_of hic))).of_eq fun _ => rfl
  have hsup : CorePolyTimeFn (fun z => [disjSqSupportBitW z]) :=
    (core_notW (core_eq hic (core_const [true]))).of_eq fun _ => rfl
  refine ⟨⟨hic, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hic, hic.toPolyTimeFn⟩,
    ⟨hent, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hent, hent.toPolyTimeFn⟩,
    ⟨hsup, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hsup,
      bmDecidableInP_of_corePolyTimeFn hsup, hsup.toPolyTimeFn⟩⟩

private theorem wordInterCountPrefix_eq_interCount {n : Nat} (u v : Fin n → Fin 2) :
    ∀ k ≤ n,
      wordInterCountPrefix (List.ofFn fun i => decide (u i = 1))
        (List.ofFn fun i => decide (v i = 1)) k =
      (Finset.univ.filter fun i : Fin n => i.val < k ∧ u i = 1 ∧ v i = 1).card
  | 0, _ => by simp [wordInterCountPrefix]
  | k + 1, hk => by
      have ih := wordInterCountPrefix_eq_interCount u v k (by omega)
      dsimp only [wordInterCountPrefix]
      rw [ih, headD_drop_eq, headD_drop_eq]
      let uW := List.ofFn fun i : Fin n => decide (u i = 1)
      let vW := List.ofFn fun i : Fin n => decide (v i = 1)
      have hkn : k < n := by omega
      have hget : (uW[k]?.getD false && vW[k]?.getD false) =
          decide (u ⟨k, hk⟩ = 1 ∧ v ⟨k, hk⟩ = 1) := by
        simp [uW, vW, hkn]
      rw [hget]
      by_cases hcond : u ⟨k, hk⟩ = 1 ∧ v ⟨k, hk⟩ = 1
      · have hfilt : (Finset.univ.filter fun i : Fin n => i.val < k + 1 ∧ u i = 1 ∧ v i = 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k ∧ u i = 1 ∧ v i = 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨hlt, hu, hv⟩
            by_cases heq : i.val = k
            · left; exact Fin.ext heq
            · right; exact ⟨by omega, hu, hv⟩
          · rintro (rfl | ⟨hlt, hu, hv⟩)
            · exact ⟨Nat.lt_succ_self _, hcond.1, hcond.2⟩
            · exact ⟨by omega, hu, hv⟩
        have hnotin : ⟨k, hk⟩ ∉
            (Finset.univ.filter fun i : Fin n => i.val < k ∧ u i = 1 ∧ v i = 1) := by
          simp
        simp only [hfilt, Finset.card_insert_of_notMem hnotin, decide_eq_true hcond, ↓reduceIte]
      · have hfilt : (Finset.univ.filter fun i : Fin n => i.val < k + 1 ∧ u i = 1 ∧ v i = 1) =
            (Finset.univ.filter fun i : Fin n => i.val < k ∧ u i = 1 ∧ v i = 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hlt, hu, hv⟩
            refine ⟨?_, hu, hv⟩
            by_contra hnot
            have heq : i = ⟨k, hk⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.not_lt.mp hnot))
            rw [heq] at hu hv
            exact hcond ⟨hu, hv⟩
          · intro ⟨hlt, hu, hv⟩; exact ⟨by omega, hu, hv⟩
        simp only [hfilt, decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Exact mathematical agreement between `disjSqInterCountW`, `disjSqEntryUnaryW`, and
`disjSqSupportBitW` on encoded word pairs `(u, v) ∈ {0, 1}^n × {0, 1}^n` and
`interCount u v`, `disjSqNat (interCount u v)`, and `disjSqMat ℚ n u v ≠ 0`. -/
theorem disjSqEval_agree {n : Nat} (u v : Fin n → Fin 2) :
    let uW := List.ofFn fun i => decide (u i = 1)
    let vW := List.ofFn fun i => decide (v i = 1)
    let z := pairWord uW vW
    disjSqInterCountW z = List.replicate (interCount u v) true ∧
    (disjSqEntryUnaryW z).length = disjSqNat (interCount u v) ∧
    disjSqSupportBitW z = decide (disjSqMat ℚ n u v ≠ 0) := by
  intro uW vW z
  let Inv (k : Nat) (st : Word) : Prop :=
    st = pairWord (pairWord (uW.drop k) (vW.drop k))
      (List.replicate (wordInterCountPrefix uW vW k) true)
  have hfold_eq : ∀ k : Nat,
      (List.range k).foldl (fun st j => interCountStepW z (List.replicate j true) st)
        (pairWord (pairWord uW vW) []) =
      pairWord (pairWord (uW.drop k) (vW.drop k))
        (List.replicate (wordInterCountPrefix uW vW k) true) := by
    intro k
    induction k with
    | zero => simp [wordInterCountPrefix]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [interCountStepW]
        simp only [fstWord_pairWord, sndWord_pairWord, tail_drop_eq]
        dsimp only [wordInterCountPrefix]
        cases (uW.drop k).headD false && (vW.drop k).headD false
        · rfl
        · simp [List.replicate_succ]
  have hic_val : disjSqInterCountW z = List.replicate (interCount u v) true := by
    dsimp only [disjSqInterCountW, z]
    rw [fstWord_pairWord, sndWord_pairWord, hfold_eq, sndWord_pairWord]
    have huW : uW.length = n := by simp [uW]
    have hwc := wordInterCountPrefix_eq_interCount u v n (le_refl n)
    have hinter_eq : (Finset.univ.filter fun i : Fin n => i.val < n ∧ u i = 1 ∧ v i = 1).card =
        interCount u v := by
      unfold interCount
      congr 1; ext i; simp
    rw [huW, hwc, hinter_eq]
  refine ⟨hic_val, ?_, ?_⟩
  · dsimp only [disjSqEntryUnaryW]
    rw [hic_val]
    cases hc : interCount u v with
    | zero => simp [disjSqNat]
    | succ m =>
        simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, List.length_replicate, disjSqNat, Nat.succ_ne_zero,
          Nat.add_sub_cancel]
        exact (Nat.pow_two m).symm
  · dsimp only [disjSqSupportBitW]
    rw [hic_val, Bool.eq_iff_iff]
    have hm : disjSqMat ℚ n u v = ((disjSqNat (interCount u v) : Nat) : ℚ) := by
      simp [disjSqMat, ncCoeff_disjSqPoly]
    simp only [Bool.not_eq_true', decide_eq_true_eq, hm, ne_eq, Nat.cast_eq_zero]
    cases hc : interCount u v with
    | zero => simp [disjSqNat]
    | succ m =>
        cases m with
        | zero => simp [disjSqNat]
        | succ k => simp [disjSqNat, List.replicate_succ]

/-! ### Part 3B: `Type 0` Uniform `O(n^3)` Builder for `disjSqFormulaHalfSize` & Verified Decoder -/

private def astAddW (a b : Word) : Word := pairWord [true, false] (pairWord a b)
private def astMulW (a b : Word) : Word := pairWord [true, true] (pairWord a b)
private def astConstW (k : Int) : Word := pairWord [false, false] (encodeIntB k)
private def astVarW (b : Bool) : Word := pairWord [false, true] [b]

private def encIntNCFormula : NCFormula Int 2 → Word
  | .const k => astConstW k
  | .var i => astVarW (decide (i = 1))
  | .add φ ψ => astAddW (encIntNCFormula φ) (encIntNCFormula ψ)
  | .mul φ ψ => astMulW (encIntNCFormula φ) (encIntNCFormula ψ)

/-- Canonical total bounded decoder from self-delimiting binary `Word`s to `NCFormula Int 2`. -/
def decIntNCFormulaAux : Nat → Word → Option (NCFormula Int 2)
  | 0, _ => none
  | fuel + 1, w =>
      if isPairWord w then
        let tag := fstWord w
        let pay := sndWord w
        if tag == [false, false] then
          if isCanonIntB pay then some (.const (decodeIntB pay)) else none
        else if tag == [false, true] then
          if pay == [false] then some (.var 0)
          else if pay == [true] then some (.var 1)
          else none
        else if tag == [true, false] then
          if isPairWord pay then
            match decIntNCFormulaAux fuel (fstWord pay), decIntNCFormulaAux fuel (sndWord pay) with
            | some φ, some ψ => some (.add φ ψ)
            | _, _ => none
          else none
        else if tag == [true, true] then
          if isPairWord pay then
            match decIntNCFormulaAux fuel (fstWord pay), decIntNCFormulaAux fuel (sndWord pay) with
            | some φ, some ψ => some (.mul φ ψ)
            | _, _ => none
          else none
        else none
      else none

/-- Total decoder `decIntNCFormula w` unpacking self-delimiting `NCFormula Int 2` words. -/
def decIntNCFormula (w : Word) : Option (NCFormula Int 2) :=
  decIntNCFormulaAux (w.length + 1) w

/-- Map an `NCFormula Int 2` to an `NCFormula ℚ 2` by casting integer leaf constants into `ℚ`. -/
def intFormulaToRat : NCFormula Int 2 → NCFormula ℚ 2
  | .const c => .const (c : ℚ)
  | .var i => .var i
  | .add φ ψ => .add (intFormulaToRat φ) (intFormulaToRat ψ)
  | .mul φ ψ => .mul (intFormulaToRat φ) (intFormulaToRat ψ)

private theorem decIntNCFormulaAux_enc :
    ∀ (φ : NCFormula Int 2) (fuel : Nat), (encIntNCFormula φ).length ≤ fuel →
      decIntNCFormulaAux fuel (encIntNCFormula φ) = some φ
  | .const c, 0, h => by
      have hp : 0 < (encIntNCFormula (.const c)).length := by
        dsimp only [encIntNCFormula, astConstW]; rw [pairWord_length]; omega
      omega
  | .const c, fuel + 1, _ => by
      dsimp only [encIntNCFormula, astConstW, decIntNCFormulaAux]
      have hspec := encodeIntB_spec c
      simp only [PNP.HeytingRefutationLattice.isPairWord_pairWord, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord, beq_self_eq_true, hspec.1, hspec.2]
  | .var i, 0, h => by
      have hp : 0 < (encIntNCFormula (.var i)).length := by
        dsimp only [encIntNCFormula, astVarW]; rw [pairWord_length]; omega
      omega
  | .var i, fuel + 1, _ => by
      dsimp only [encIntNCFormula, astVarW, decIntNCFormulaAux]
      have hf : ([false, true] == [false, false]) = false := by decide
      simp only [PNP.HeytingRefutationLattice.isPairWord_pairWord, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord, hf, Bool.false_eq_true, beq_self_eq_true]
      fin_cases i <;> rfl
  | .add φ ψ, 0, h => by
      have hp : 0 < (encIntNCFormula (.add φ ψ)).length := by
        dsimp only [encIntNCFormula, astAddW]; rw [pairWord_length]; omega
      omega
  | .add φ ψ, fuel + 1, h => by
      have hlen : (encIntNCFormula (.add φ ψ)).length =
          2 * (encIntNCFormula φ).length + (encIntNCFormula ψ).length + 6 := by
        dsimp only [encIntNCFormula, astAddW]
        rw [pairWord_length, pairWord_length]; simp; omega
      have hφ := decIntNCFormulaAux_enc φ fuel (by omega)
      have hψ := decIntNCFormulaAux_enc ψ fuel (by omega)
      have h1 : ([true, false] == [false, false]) = false := by decide
      have h2 : ([true, false] == [false, true]) = false := by decide
      dsimp only [encIntNCFormula, astAddW, decIntNCFormulaAux]
      simp only [PNP.HeytingRefutationLattice.isPairWord_pairWord, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord, h1, h2, Bool.false_eq_true, beq_self_eq_true, hφ, hψ]
  | .mul φ ψ, 0, h => by
      have hp : 0 < (encIntNCFormula (.mul φ ψ)).length := by
        dsimp only [encIntNCFormula, astMulW]; rw [pairWord_length]; omega
      omega
  | .mul φ ψ, fuel + 1, h => by
      have hlen : (encIntNCFormula (.mul φ ψ)).length =
          2 * (encIntNCFormula φ).length + (encIntNCFormula ψ).length + 6 := by
        dsimp only [encIntNCFormula, astMulW]
        rw [pairWord_length, pairWord_length]; simp; omega
      have hφ := decIntNCFormulaAux_enc φ fuel (by omega)
      have hψ := decIntNCFormulaAux_enc ψ fuel (by omega)
      have h1 : ([true, true] == [false, false]) = false := by decide
      have h2 : ([true, true] == [false, true]) = false := by decide
      have h3 : ([true, true] == [true, false]) = false := by decide
      dsimp only [encIntNCFormula, astMulW, decIntNCFormulaAux]
      simp only [PNP.HeytingRefutationLattice.isPairWord_pairWord, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord, h1, h2, h3, Bool.false_eq_true, beq_self_eq_true, hφ, hψ]

/-- Exact round-trip decoding for `encIntNCFormula`: `decIntNCFormula (encIntNCFormula φ) = some φ`. -/
theorem decIntNCFormula_enc (φ : NCFormula Int 2) :
    decIntNCFormula (encIntNCFormula φ) = some φ :=
  decIntNCFormulaAux_enc φ ((encIntNCFormula φ).length + 1) (Nat.le_succ _)

private def powSumBitFW (mW : Word) : Word :=
  (List.range mW.length).foldl
    (fun acc _ => astMulW (encIntNCFormula (sumBitF Int)) acc)
    (encIntNCFormula (.const 1))

private def singleBitFW (nW iW : Word) : Word :=
  astMulW (powSumBitFW iW) (astMulW (encIntNCFormula (.var 1))
    (powSumBitFW (dropUnary (true :: iW) nW)))

private def pairBitLtFW (nW iW jW : Word) : Word :=
  astMulW (powSumBitFW iW)
    (astMulW (encIntNCFormula (.var 1))
      (astMulW (powSumBitFW (dropUnary (true :: iW) jW))
        (astMulW (encIntNCFormula (.var 1))
          (powSumBitFW (dropUnary (true :: jW) nW)))))

private def sumSingleStepW (nW kW acc : Word) : Word :=
  let iW := dropUnary (true :: kW) nW
  let g := singleBitFW nW iW
  astAddW (astMulW g g) acc

private def sumSingleFW (nW : Word) : Word :=
  (List.range nW.length).foldl
    (fun acc k => sumSingleStepW nW (List.replicate k true) acc)
    (encIntNCFormula (.const 0))

private def sumPairInnerStepW (nWiW lW acc : Word) : Word :=
  let nW := fstWord nWiW
  let iW := sndWord nWiW
  let jW := dropUnary (true :: lW) nW
  if unaryLT iW jW then
    let g := pairBitLtFW nW iW jW
    astAddW (astMulW g g) acc
  else acc

private def sumPairInnerFW (nW iW acc0 : Word) : Word :=
  (List.range nW.length).foldl
    (fun acc l => sumPairInnerStepW (pairWord nW iW) (List.replicate l true) acc)
    acc0

private def sumPairLtFW (nW : Word) : Word :=
  (List.range nW.length).foldl
    (fun acc k => sumPairInnerFW nW (dropUnary (true :: List.replicate k true) nW) acc)
    (encIntNCFormula (.const 0))

/-- Constructive `Type 0` clocked `Word → Word` formula builder constructing the serialized
self-delimiting `O(n^3)` AST word of `disjSqFormulaHalfSize Int u.length`. -/
def disjSqFormulaBuildW (u : Word) : Word :=
  astAddW (powSumBitFW (u ++ u))
    (astAddW (astMulW (encIntNCFormula (.const (-1))) (sumSingleFW u))
      (astMulW (encIntNCFormula (.const 2)) (sumPairLtFW u)))

private theorem core_astAddW {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => astAddW (fa u) (fb u)) :=
  (core_pair (core_const [true, false]) (core_pair ha hb)).of_eq fun _ => rfl

private theorem core_astMulW {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => astMulW (fa u) (fb u)) :=
  (core_pair (core_const [true, true]) (core_pair ha hb)).of_eq fun _ => rfl

private theorem astAddW_length (a b : Word) :
    (astAddW a b).length = 2 * a.length + b.length + 6 := by
  dsimp only [astAddW]; rw [pairWord_length, pairWord_length]; simp; omega

private theorem astMulW_length (a b : Word) :
    (astMulW a b).length = 2 * a.length + b.length + 6 := by
  dsimp only [astMulW]; rw [pairWord_length, pairWord_length]; simp; omega

private theorem astConstW_length_le (k : Int) :
    (encIntNCFormula (.const k)).length ≤ 8 + k.natAbs := by
  have hnat := PNP.CuttingPlanesWordArith.encodeNatB_length_le k.natAbs
  dsimp only [encIntNCFormula, astConstW, encodeIntB]
  rw [pairWord_length, pairWord_length]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem enc_const_neg1_le : (encIntNCFormula (.const (-1))).length ≤ 10 :=
  Nat.le_trans (astConstW_length_le (-1)) (by decide)
private theorem enc_const_0_le : (encIntNCFormula (.const 0)).length ≤ 10 :=
  Nat.le_trans (astConstW_length_le 0) (by decide)
private theorem enc_const_1_le : (encIntNCFormula (.const 1)).length ≤ 10 :=
  Nat.le_trans (astConstW_length_le 1) (by decide)
private theorem enc_const_2_le : (encIntNCFormula (.const 2)).length ≤ 10 :=
  Nat.le_trans (astConstW_length_le 2) (by decide)
private theorem enc_var1_le : (encIntNCFormula (.var 1)).length ≤ 10 := by decide
private theorem enc_sumBitF_le : (encIntNCFormula (sumBitF Int)).length ≤ 30 := by decide

private theorem powSumBitFW_length_le (mW : Word) :
    (powSumBitFW mW).length ≤ 66 * mW.length + 10 := by
  dsimp only [powSumBitFW]
  have hgen : ∀ k : Nat,
      ((List.range k).foldl (fun acc _ => astMulW (encIntNCFormula (sumBitF Int)) acc)
        (encIntNCFormula (.const 1))).length ≤ 66 * k + 10 := by
    intro k
    induction k with
    | zero => exact enc_const_1_le
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, astMulW_length]
        have hs := enc_sumBitF_le
        omega
  exact hgen mW.length

private theorem singleBitFW_length_le (nW iW : Word) (hi : iW.length ≤ nW.length) :
    (singleBitFW nW iW).length ≤ 198 * nW.length + 66 := by
  dsimp only [singleBitFW]
  rw [astMulW_length, astMulW_length]
  have hp1 := powSumBitFW_length_le iW
  have hp2 := powSumBitFW_length_le (dropUnary (true :: iW) nW)
  have hdl : (dropUnary (true :: iW) nW).length ≤ nW.length := by
    rw [dropUnary_eq, List.length_drop]; omega
  have hv := enc_var1_le
  omega

private theorem pairBitLtFW_length_le (nW iW jW : Word)
    (hi : iW.length ≤ nW.length) (hj : jW.length ≤ nW.length) :
    (pairBitLtFW nW iW jW).length ≤ 330 * nW.length + 124 := by
  dsimp only [pairBitLtFW]
  rw [astMulW_length, astMulW_length, astMulW_length, astMulW_length]
  have hp1 := powSumBitFW_length_le iW
  have hp2 := powSumBitFW_length_le (dropUnary (true :: iW) jW)
  have hp3 := powSumBitFW_length_le (dropUnary (true :: jW) nW)
  have hd1 : (dropUnary (true :: iW) jW).length ≤ nW.length := by
    rw [dropUnary_eq, List.length_drop]; omega
  have hd2 : (dropUnary (true :: jW) nW).length ≤ nW.length := by
    rw [dropUnary_eq, List.length_drop]; omega
  have hv := enc_var1_le
  omega

private theorem sumPairInnerStepW_length_le (nW iW lW acc : Word) :
    (sumPairInnerStepW (pairWord nW iW) lW acc).length ≤
      acc.length + 2000 * (nW.length + 1) := by
  dsimp only [sumPairInnerStepW]
  rw [fstWord_pairWord, sndWord_pairWord]
  split_ifs with hcond
  · rw [astAddW_length, astMulW_length]
    have hj_le : (dropUnary (true :: lW) nW).length ≤ nW.length := by
      rw [dropUnary_eq, List.length_drop]; omega
    have hlt_len : iW.length < (dropUnary (true :: lW) nW).length := by
      rw [unaryLT_eq, decide_eq_true_eq] at hcond
      exact hcond
    have hi_bd : iW.length ≤ nW.length := Nat.le_trans (Nat.le_of_lt hlt_len) hj_le
    have hg := pairBitLtFW_length_le nW iW _ hi_bd hj_le
    omega
  · omega

private theorem sumPairInnerFW_fold_length_le (nW iW acc0 : Word) : ∀ (m : Nat),
    ((List.range m).foldl
      (fun acc l => sumPairInnerStepW (pairWord nW iW) (List.replicate l true) acc)
      acc0).length ≤
    acc0.length + m * (2000 * (nW.length + 1))
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let st := (List.range m).foldl
        (fun acc l => sumPairInnerStepW (pairWord nW iW) (List.replicate l true) acc) acc0
      have ihv : st.length ≤ acc0.length + m * (2000 * (nW.length + 1)) :=
        sumPairInnerFW_fold_length_le nW iW acc0 m
      have hstep : (sumPairInnerStepW (pairWord nW iW) (List.replicate m true) st).length ≤
          st.length + 2000 * (nW.length + 1) :=
        sumPairInnerStepW_length_le nW iW (List.replicate m true) st
      change (sumPairInnerStepW (pairWord nW iW) (List.replicate m true) st).length ≤
        acc0.length + (m + 1) * (2000 * (nW.length + 1))
      rw [Nat.add_one_mul]
      exact Nat.le_trans hstep (by omega)

private theorem core_powSumBitFW_of {fm : Word → Word} (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun u => powSumBitFW (fm u)) := by
  have hpow0 : CorePolyTimeFn powSumBitFW := by
    have hstep : CorePolyTimeFn (fun p =>
        astMulW (encIntNCFormula (sumBitF Int)) (sndWord (sndWord p))) :=
      core_astMulW (core_const _) (core_snd_of core_snd)
    exact (core_boundedIndexFold_len core_id (core_const (encIntNCFormula (.const 1)))
      (core_polyBudget 66 1)
      (stepFn := fun _ _ acc => astMulW (encIntNCFormula (sumBitF Int)) acc) hstep
      (fun mW k st => k ≤ mW.length ∧ st.length ≤ 66 * k + 10)
      (fun _ => ⟨Nat.zero_le _, enc_const_1_le⟩)
      (fun _ k st hk ⟨_, hst⟩ => ⟨hk, by
        rw [astMulW_length]; have hs := enc_sumBitF_le; omega⟩)
      (fun mW k st ⟨hk, hst⟩ => by
        simp only [List.length_replicate, Nat.pow_one]
        omega)).of_eq fun _ => rfl
  exact core_comp hpow0 hm

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` certificates for
`disjSqFormulaBuildW`. -/
theorem disjSqFormulaBuildW_clocked_polytime :
    CorePolyTimeFn disjSqFormulaBuildW ∧
    BMPolyTimeFn disjSqFormulaBuildW ∧
    PolyTimeFn disjSqFormulaBuildW := by
  have hsingle_pair : CorePolyTimeFn (fun p => singleBitFW (fstWord p) (sndWord p)) := by
    have hn := core_fst
    have hi := core_snd
    exact (core_astMulW (core_powSumBitFW_of hi)
      (core_astMulW (core_const _)
        (core_powSumBitFW_of (core_dropUnary (core_consBit_of hi true) hn)))).of_eq
      fun _ => rfl
  have hpair_triple : CorePolyTimeFn (fun p =>
      pairBitLtFW (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)) := by
    have hn := core_fst_of core_fst
    have hi := core_snd_of core_fst
    have hj := core_snd
    exact (core_astMulW (core_powSumBitFW_of hi)
      (core_astMulW (core_const _)
        (core_astMulW (core_powSumBitFW_of (core_dropUnary (core_consBit_of hi true) hj))
          (core_astMulW (core_const _)
            (core_powSumBitFW_of (core_dropUnary (core_consBit_of hj true) hn)))))).of_eq
      fun _ => rfl
  have hsingleSum : CorePolyTimeFn sumSingleFW := by
    have hstep : CorePolyTimeFn (fun p =>
        sumSingleStepW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      have hn := core_fst
      have hk := core_fst_of core_snd
      have hacc := core_snd_of core_snd
      have hi := core_dropUnary (core_consBit_of hk true) hn
      have hg := core_comp hsingle_pair (core_pair hn hi)
      exact (core_astAddW (core_astMulW hg hg) hacc).of_eq fun p => by
        dsimp only [sumSingleStepW]; simp only [fstWord_pairWord, sndWord_pairWord]
    exact (core_boundedIndexFold_len core_id (core_const (encIntNCFormula (.const 0)))
      (core_polyBudget 1210 2)
      (stepFn := fun nW kW acc => sumSingleStepW nW kW acc) hstep
      (fun nW k st => k ≤ nW.length ∧ st.length ≤ 10 + k * (1200 * (nW.length + 1)))
      (fun _ => ⟨Nat.zero_le _, by simp [enc_const_0_le]⟩)
      (fun nW k st hk ⟨_, hst⟩ => by
        refine ⟨hk, ?_⟩
        dsimp only [sumSingleStepW]
        rw [astAddW_length, astMulW_length]
        have hi_le : (dropUnary (true :: List.replicate k true) nW).length ≤ nW.length := by
          rw [dropUnary_eq, List.length_drop]; omega
        have hg := singleBitFW_length_le nW (dropUnary (true :: List.replicate k true) nW) hi_le
        have hstep_bd :
            2 * (2 * (singleBitFW nW (dropUnary (true :: List.replicate k true) nW)).length +
                (singleBitFW nW (dropUnary (true :: List.replicate k true) nW)).length + 6) + 6 ≤
              1200 * (nW.length + 1) := by
          omega
        have h1 : 2 * (2 * (singleBitFW nW (dropUnary (true :: List.replicate k true) nW)).length +
            (singleBitFW nW (dropUnary (true :: List.replicate k true) nW)).length + 6) +
            st.length + 6 =
          (2 * (2 * (singleBitFW nW (dropUnary (true :: List.replicate k true) nW)).length +
            (singleBitFW nW (dropUnary (true :: List.replicate k true) nW)).length + 6) + 6) +
            st.length := by
          omega
        have h2 : 1200 * (nW.length + 1) + (10 + k * (1200 * (nW.length + 1))) =
            10 + (k + 1) * (1200 * (nW.length + 1)) := by
          rw [Nat.add_one_mul k _, Nat.add_left_comm, Nat.add_comm (1200 * _)]
        exact h1.symm ▸ h2 ▸ Nat.add_le_add hstep_bd hst)
      (fun nW k st ⟨hk, hst⟩ => by
        simp only [List.length_replicate]
        have h1 : k * (1200 * (nW.length + 1)) ≤ nW.length * (1200 * (nW.length + 1)) :=
          Nat.mul_le_mul_right _ hk
        have h2 : nW.length * (nW.length + 1) ≤ (nW.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
        have h3 : nW.length * (1200 * (nW.length + 1)) ≤ 1200 * (nW.length + 1) ^ 2 := by
          rw [Nat.mul_left_comm]
          exact Nat.mul_le_mul_left 1200 h2
        have h4 : 1 ≤ (nW.length + 1) ^ 2 := Nat.one_le_pow 2 (nW.length + 1) (Nat.succ_pos _)
        omega)).of_eq fun _ => rfl
  have hinnerFold : CorePolyTimeFn (fun p =>
      sumPairInnerFW (fstWord (fstWord p)) (sndWord (fstWord p)) (sndWord p)) := by
    have hstep : CorePolyTimeFn (fun p =>
        sumPairInnerStepW (pairWord (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p))))
          (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      have hnWiW := core_fst_of core_fst
      have hnW := core_fst_of hnWiW
      have hiW := core_snd_of hnWiW
      have hlW := core_fst_of core_snd
      have hacc := core_snd_of core_snd
      have hjW := core_dropUnary (core_consBit_of hlW true) hnW
      have hlt := core_unaryLT_word hiW hjW
      have hg := core_comp hpair_triple (core_pair (core_pair hnW hiW) hjW)
      exact (core_iteBool hlt (core_astAddW (core_astMulW hg hg) hacc) hacc).of_eq fun p => by
        dsimp only [sumPairInnerStepW]
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hfold := core_boundedIndexFold_len (core_fst_of core_fst) core_snd
      (core_polyBudget 2005 2)
      (stepFn := fun p lW acc =>
        sumPairInnerStepW (pairWord (fstWord (fstWord p)) (sndWord (fstWord p))) lW acc) hstep
      (fun p k st => k ≤ (fstWord (fstWord p)).length ∧
        st.length ≤ (sndWord p).length + k * (2000 * ((fstWord (fstWord p)).length + 1)))
      (fun _ => ⟨Nat.zero_le _, by simp⟩)
      (fun p k st hk ⟨_, hst⟩ => by
        refine ⟨hk, ?_⟩
        dsimp only [sumPairInnerStepW]
        rw [fstWord_pairWord, sndWord_pairWord]
        split_ifs
        · rw [astAddW_length, astMulW_length]
          have hj_le : (dropUnary (true :: List.replicate k true) (fstWord (fstWord p))).length ≤
              (fstWord (fstWord p)).length := by
            rw [dropUnary_eq, List.length_drop]; omega
          have hlt_len : (sndWord (fstWord p)).length <
              (dropUnary (true :: List.replicate k true) (fstWord (fstWord p))).length := by
            rename_i hcond
            rw [unaryLT_eq, decide_eq_true_eq] at hcond
            exact hcond
          have hi_bd : (sndWord (fstWord p)).length ≤ (fstWord (fstWord p)).length :=
            Nat.le_trans (Nat.le_of_lt hlt_len) hj_le
          have hg := pairBitLtFW_length_le _ _ _ hi_bd hj_le
          have hadd_bd :
              2 * (2 * (pairBitLtFW (fstWord (fstWord p)) (sndWord (fstWord p))
                (dropUnary (true :: List.replicate k true) (fstWord (fstWord p)))).length +
                (pairBitLtFW (fstWord (fstWord p)) (sndWord (fstWord p))
                (dropUnary (true :: List.replicate k true) (fstWord (fstWord p)))).length + 6) + 6 ≤
              2000 * ((fstWord (fstWord p)).length + 1) := by
            omega
          have h1 :
              2 * (2 * (pairBitLtFW (fstWord (fstWord p)) (sndWord (fstWord p))
                (dropUnary (true :: List.replicate k true) (fstWord (fstWord p)))).length +
                (pairBitLtFW (fstWord (fstWord p)) (sndWord (fstWord p))
                (dropUnary (true :: List.replicate k true) (fstWord (fstWord p)))).length + 6) +
                st.length + 6 =
              (2 * (2 * (pairBitLtFW (fstWord (fstWord p)) (sndWord (fstWord p))
                (dropUnary (true :: List.replicate k true) (fstWord (fstWord p)))).length +
                (pairBitLtFW (fstWord (fstWord p)) (sndWord (fstWord p))
                (dropUnary (true :: List.replicate k true) (fstWord (fstWord p)))).length + 6) + 6) +
                st.length := by
            omega
          have h2 :
              2000 * ((fstWord (fstWord p)).length + 1) +
                ((sndWord p).length + k * (2000 * ((fstWord (fstWord p)).length + 1))) =
              (sndWord p).length + (k + 1) * (2000 * ((fstWord (fstWord p)).length + 1)) := by
            rw [Nat.add_one_mul k _, Nat.add_left_comm, Nat.add_comm (2000 * _)]
          exact h1.symm ▸ h2 ▸ Nat.add_le_add hadd_bd hst
        · rw [Nat.add_one_mul]
          exact Nat.le_trans hst (Nat.add_le_add_left (Nat.le_add_right _ _) _))
      (fun p k st ⟨hk, hst⟩ => by
        simp only [List.length_replicate]
        have hn_le : (fstWord (fstWord p)).length ≤ p.length :=
          Nat.le_trans (fstWord_length_le _) (fstWord_length_le p)
        have hs_le : (sndWord p).length ≤ p.length := sndWord_length_le p
        have h1 : k * (2000 * ((fstWord (fstWord p)).length + 1)) ≤
            p.length * (2000 * (p.length + 1)) :=
          Nat.mul_le_mul (Nat.le_trans hk hn_le) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hn_le))
        have h2 : p.length * (2000 * (p.length + 1)) = 2000 * (p.length * (p.length + 1)) := by
          rw [Nat.mul_left_comm]
        have h3 : p.length * (p.length + 1) ≤ (p.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
        have h4 : p.length ≤ (p.length + 1) ^ 2 := by
          have hge : p.length + 1 ≤ (p.length + 1) ^ 2 := by
            rw [Nat.pow_two]
            exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
        omega)
    exact hfold.of_eq fun _ => rfl
  have hpairSum : CorePolyTimeFn sumPairLtFW := by
    have hstep : CorePolyTimeFn (fun p =>
        sumPairInnerFW (fstWord p) (dropUnary (true :: fstWord (sndWord p)) (fstWord p))
          (sndWord (sndWord p))) :=
      (core_comp hinnerFold (core_pair
        (core_pair core_fst (core_dropUnary (core_consBit_of (core_fst_of core_snd) true) core_fst))
        (core_snd_of core_snd))).of_eq fun p => by
          simp only [fstWord_pairWord, sndWord_pairWord]
    have hfold := core_boundedIndexFold_len core_id (core_const (encIntNCFormula (.const 0)))
      (core_polyBudget 2010 3)
      (stepFn := fun nW kW acc =>
        sumPairInnerFW nW (dropUnary (true :: kW) nW) acc) hstep
      (fun nW k st => k ≤ nW.length ∧
        st.length ≤ 10 + k * (nW.length * (2000 * (nW.length + 1))))
      (fun _ => ⟨Nat.zero_le _, by simp [enc_const_0_le]⟩)
      (fun nW k st hk ⟨_, hst⟩ => by
        refine ⟨hk, ?_⟩
        have hcur := sumPairInnerFW_fold_length_le nW
          (dropUnary (true :: List.replicate k true) nW) st nW.length
        change (sumPairInnerFW nW (dropUnary (true :: List.replicate k true) nW) st).length ≤ _
        dsimp only [sumPairInnerFW]
        rw [Nat.add_one_mul]
        omega)
      (fun nW k st ⟨hk, hst⟩ => by
        simp only [List.length_replicate]
        have h1 : k * (nW.length * (2000 * (nW.length + 1))) ≤
            nW.length * (nW.length * (2000 * (nW.length + 1))) :=
          Nat.mul_le_mul_right _ hk
        have h2 : nW.length * (nW.length * (2000 * (nW.length + 1))) =
            2000 * (nW.length * nW.length * (nW.length + 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        have hsq : nW.length * nW.length ≤ (nW.length + 1) * (nW.length + 1) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
        have hcube : nW.length * nW.length * (nW.length + 1) ≤ (nW.length + 1) ^ 3 := by
          rw [Nat.pow_succ, Nat.pow_two]
          exact Nat.mul_le_mul_right _ hsq
        have hbd : 2000 * (nW.length * nW.length * (nW.length + 1)) ≤
            2000 * (nW.length + 1) ^ 3 :=
          Nat.mul_le_mul_left 2000 hcube
        have hpos : 1 ≤ (nW.length + 1) ^ 3 := Nat.one_le_pow 3 (nW.length + 1) (Nat.succ_pos _)
        omega)
    exact hfold.of_eq fun _ => rfl
  have hbuild : CorePolyTimeFn disjSqFormulaBuildW :=
    (core_astAddW (core_powSumBitFW_of (core_append core_id core_id))
      (core_astAddW (core_astMulW (core_const _) hsingleSum)
        (core_astMulW (core_const _) hpairSum))).of_eq fun _ => rfl
  exact ⟨hbuild, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hbuild, hbuild.toPolyTimeFn⟩

private theorem powSumBitFW_eq_enc (mW : Word) :
    powSumBitFW mW = encIntNCFormula (powSumBitF Int mW.length) := by
  dsimp only [powSumBitFW]
  have hgen : ∀ k : Nat,
      (List.range k).foldl (fun acc _ => astMulW (encIntNCFormula (sumBitF Int)) acc)
        (encIntNCFormula (.const 1)) = encIntNCFormula (powSumBitF Int k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        rfl
  exact hgen mW.length

private theorem singleBitFW_eq_enc (nW iW : Word) {hi : iW.length < nW.length} :
    singleBitFW nW iW = encIntNCFormula (singleBitF Int nW.length ⟨iW.length, hi⟩) := by
  dsimp only [singleBitFW, singleBitF]
  rw [powSumBitFW_eq_enc, powSumBitFW_eq_enc, dropUnary_eq, List.length_drop, List.length_cons]
  rw [show nW.length - (iW.length + 1) = nW.length - 1 - iW.length by omega]
  rfl

private theorem pairBitLtFW_eq_enc (nW iW jW : Word)
    {hi : iW.length < nW.length} {hj : jW.length < nW.length} :
    pairBitLtFW nW iW jW =
      encIntNCFormula (pairBitLtF Int nW.length ⟨iW.length, hi⟩ ⟨jW.length, hj⟩) := by
  dsimp only [pairBitLtFW, pairBitLtF]
  simp only [powSumBitFW_eq_enc, dropUnary_eq, List.length_drop, List.length_cons]
  rw [show jW.length - (iW.length + 1) = jW.length - iW.length - 1 by omega,
    show nW.length - (jW.length + 1) = nW.length - 1 - jW.length by omega]
  rfl

private theorem pairBitLtFW_congr_len (u iW1 iW2 jW : Word) (h : iW1.length = iW2.length) :
    pairBitLtFW u iW1 jW = pairBitLtFW u iW2 jW := by
  dsimp only [pairBitLtFW]
  rw [powSumBitFW_eq_enc iW1, powSumBitFW_eq_enc iW2, h,
    dropUnary_eq (true :: iW1) jW, dropUnary_eq (true :: iW2) jW,
    List.length_cons, List.length_cons, h]

private theorem list_range_map_sub (n : Nat) :
    (List.range n).map (fun k => n - 1 - k) = (List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
      conv_lhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hfn : ((fun k => n + 1 - 1 - k) ∘ Nat.succ) = (fun k => n - 1 - k) := by
        funext k; simp only [Function.comp_def]; omega
      rw [hfn, ih]
      simp only [Nat.add_sub_cancel, Nat.sub_zero]
      conv_rhs => rw [List.range_succ, List.reverse_append]
      rfl

private theorem list_flatMap_congr_mem {α β : Type*} (L : List α) (f g : α → List β)
    (h : ∀ x ∈ L, f x = g x) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      simp only [List.flatMap_cons]
      rw [h a (by simp), ih fun x hx => h x (by simp [hx])]

private theorem list_map_finRange_val (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp

private theorem list_foldl_congr_mem {α β : Type*} (L : List α) (f g : β → α → β)
    (init : β) (h : ∀ acc, ∀ x ∈ L, f acc x = g acc x) :
    L.foldl f init = L.foldl g init := by
  induction L generalizing init with
  | nil => rfl
  | cons a t ih =>
      simp only [List.foldl_cons]
      rw [h init a (by simp)]
      exact ih _ fun acc x hx => h acc x (by simp [hx])

private theorem list_foldr_congr_mem {α β : Type*} (L : List α) (f g : α → β → β)
    (init : β) (h : ∀ x ∈ L, ∀ acc, f x acc = g x acc) :
    L.foldr f init = L.foldr g init := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      simp only [List.foldr_cons]
      rw [h a (by simp), ih fun x hx acc => h x (by simp [hx]) acc]

private theorem sumFormulas_eq_foldr {R : Type*} [Zero R] {n : Nat} (L : List (NCFormula R n)) :
    sumFormulas R L = L.foldr NCFormula.add (.const 0) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [sumFormulas, ih]

private theorem foldr_flatMap_add {α : Type*} {R : Type*} {n : Nat}
    (L : List α) (M : α → List (NCFormula R n)) (init : NCFormula R n) :
    (L.flatMap M).foldr NCFormula.add init =
      L.foldr (fun x acc => (M x).foldr NCFormula.add acc) init := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      simp only [List.flatMap_cons, List.foldr_append, List.foldr_cons, ih]

private theorem foldr_filterMap_ite_add {α : Type*} {R : Type*} {n : Nat}
    (L : List α) (p : α → Prop) [DecidablePred p] (f : α → NCFormula R n)
    (init : NCFormula R n) :
    (L.filterMap fun x => if p x then some (f x) else none).foldr NCFormula.add init =
      L.foldr (fun x acc => if p x then NCFormula.add (f x) acc else acc) init := by
  induction L with
  | nil => rfl
  | cons a t ih => by_cases ha : p a <;> simp [ha, ih]

private theorem intFormulaToRat_powSumBitF (m : Nat) :
    intFormulaToRat (powSumBitF Int m) = powSumBitF ℚ m := by
  induction m with
  | zero => simp [powSumBitF, intFormulaToRat]
  | succ m ih =>
      simp only [powSumBitF, intFormulaToRat, sumBitF, ih]

private theorem intFormulaToRat_sumFormulas {L : List (NCFormula Int 2)} :
    intFormulaToRat (sumFormulas Int L) = sumFormulas ℚ (L.map intFormulaToRat) := by
  induction L with
  | nil => simp [sumFormulas, intFormulaToRat]
  | cons a t ih => simp [sumFormulas, intFormulaToRat, ih]

private theorem intFormulaToRat_disjSqFormulaHalfSize (n : Nat) :
    intFormulaToRat (disjSqFormulaHalfSize Int n) = disjSqFormulaHalfSize ℚ n := by
  have hs : ∀ i : Fin n, intFormulaToRat (singleBitF Int n i) = singleBitF ℚ n i := fun i => by
    simp [singleBitF, intFormulaToRat, intFormulaToRat_powSumBitF]
  have hp : ∀ i j : Fin n, intFormulaToRat (pairBitLtF Int n i j) = pairBitLtF ℚ n i j :=
    fun i j => by simp [pairBitLtF, intFormulaToRat, intFormulaToRat_powSumBitF]
  have hL1 : (sqSingleListF Int n).map intFormulaToRat = sqSingleListF ℚ n := by
    simp [sqSingleListF, List.map_map, Function.comp_def, intFormulaToRat, hs]
  have hL2 : (sqPairLtListF Int n).map intFormulaToRat = sqPairLtListF ℚ n := by
    dsimp only [sqPairLtListF]
    rw [List.map_flatMap]
    refine list_flatMap_congr_mem (List.finRange n) _ _ fun i _ => ?_
    induction List.finRange n with
    | nil => rfl
    | cons j jl ihj =>
        by_cases hij : i < j <;> simp [hij, intFormulaToRat, hp, ihj]
  simp only [disjSqFormulaHalfSize, negFormula, intFormulaToRat, intFormulaToRat_powSumBitF,
    intFormulaToRat_sumFormulas, hL1, hL2]
  simp

/-- Exact verified AST agreement & `ℚ` evaluation semantics for `disjSqFormulaBuildW`:
for every unary word `u : Word`, decoding `disjSqFormulaBuildW u` yields
`some (disjSqFormulaHalfSize Int u.length)`, whose rational lift `intFormulaToRat` evaluates
identically to `disjSqPoly ℚ u.length` with formula size
`≤ 4 * u.length ^ 3 + 12 * u.length ^ 2 + 12 * u.length + 10`. -/
theorem disjSqFormulaBuildW_agree (u : Word) :
    decIntNCFormula (disjSqFormulaBuildW u) = some (disjSqFormulaHalfSize Int u.length) ∧
    (intFormulaToRat (disjSqFormulaHalfSize Int u.length)).eval = disjSqPoly ℚ u.length ∧
    (intFormulaToRat (disjSqFormulaHalfSize Int u.length)).size ≤
      4 * u.length ^ 3 + 12 * u.length ^ 2 + 12 * u.length + 10 := by
  let n := u.length
  have hpow2 : powSumBitFW (u ++ u) = encIntNCFormula (powSumBitF Int (2 * n)) := by
    rw [powSumBitFW_eq_enc]; congr 2; simp [n]; omega
  have hfin_range_val : (List.finRange n).map Fin.val = List.range n :=
    list_map_finRange_val n
  have hrev_fin : (List.range n).reverse = (List.finRange n).reverse.map Fin.val := by
    rw [← hfin_range_val]
    simp [List.map_reverse]
  have hsing : sumSingleFW u = encIntNCFormula (sumFormulas Int (sqSingleListF Int n)) := by
    dsimp only [sumSingleFW]
    have hfold : ∀ (L : List Nat) (acc : NCFormula Int 2),
        (∀ k ∈ L, k < n) →
        L.foldl (fun a k => if hk : k < n then
            astAddW (astMulW (encIntNCFormula (singleBitF Int n ⟨k, hk⟩))
              (encIntNCFormula (singleBitF Int n ⟨k, hk⟩))) a else a)
          (encIntNCFormula acc) =
        encIntNCFormula (L.foldl (fun a k => if hk : k < n then
            .add (.mul (singleBitF Int n ⟨k, hk⟩) (singleBitF Int n ⟨k, hk⟩)) a else a) acc) := by
      intro L
      induction L with
      | nil => intro acc _; rfl
      | cons k ks ih =>
          intro acc hmem
          have hk := hmem k (by simp)
          simp only [List.foldl_cons, hk, ↓reduceDIte]
          exact ih (((singleBitF Int n ⟨k, hk⟩).mul (singleBitF Int n ⟨k, hk⟩)).add acc)
            fun x hx => hmem x (by simp [hx])
    have h1 : (List.range n).foldl (fun acc k => sumSingleStepW u (List.replicate k true) acc)
          (encIntNCFormula (.const 0)) =
        ((List.range n).map fun k => n - 1 - k).foldl (fun a k =>
          if hk : k < n then
            astAddW (astMulW (encIntNCFormula (singleBitF Int n ⟨k, hk⟩))
              (encIntNCFormula (singleBitF Int n ⟨k, hk⟩))) a else a)
          (encIntNCFormula (.const 0)) := by
      rw [List.foldl_map]
      refine list_foldl_congr_mem (List.range n) _ _ _ fun acc k hk_mem => ?_
      have hk : k < n := List.mem_range.mp hk_mem
      have hidx : (dropUnary (true :: List.replicate k true) u).length < n := by
        rw [dropUnary_eq, List.length_drop, List.length_cons, List.length_replicate]; exact (by omega)
      have hsub : n - 1 - k < n := by omega
      simp only [hsub, ↓reduceDIte, sumSingleStepW]
      have hl : (dropUnary (true :: List.replicate k true) u).length = n - 1 - k := by
        rw [dropUnary_eq, List.length_drop, List.length_cons, List.length_replicate]
        dsimp [n]; omega
      have hs_eq : (⟨(dropUnary (true :: List.replicate k true) u).length, hidx⟩ : Fin n) =
          ⟨n - 1 - k, hsub⟩ := Fin.ext hl
      dsimp only [n] at hidx hs_eq ⊢
      rw [singleBitFW_eq_enc u _ (hi := hidx), hs_eq]
    rw [h1, list_range_map_sub, hfold _ _ fun k hk => List.mem_range.mp (List.mem_reverse.mp hk)]
    rw [hrev_fin, List.foldl_map]
    congr 1
    rw [List.foldl_reverse, sumFormulas_eq_foldr, sqSingleListF, List.foldr_map]
    refine list_foldr_congr_mem (List.finRange n) _ _ _ fun i _ acc => ?_
    simp [i.isLt]
  have hpair : sumPairLtFW u = encIntNCFormula (sumFormulas Int (sqPairLtListF Int n)) := by
    dsimp only [sumPairLtFW]
    have hinner : ∀ (i : Fin n) (acc : NCFormula Int 2),
        sumPairInnerFW u (List.replicate i.val true) (encIntNCFormula acc) =
          encIntNCFormula ((List.finRange n).foldr (fun j a =>
            if i < j then .add (.mul (pairBitLtF Int n i j) (pairBitLtF Int n i j)) a else a)
            acc) := by
      intro i acc
      dsimp only [sumPairInnerFW]
      have hrw1 : (List.range n).foldl (fun a l => sumPairInnerStepW
            (pairWord u (List.replicate i.val true)) (List.replicate l true) a)
            (encIntNCFormula acc) =
          ((List.range n).map fun l => n - 1 - l).foldl (fun a l =>
            if hl : l < n then
              if i.val < l then
                let g := encIntNCFormula (pairBitLtF Int n i ⟨l, hl⟩)
                astAddW (astMulW g g) a
              else a
            else a) (encIntNCFormula acc) := by
        rw [List.foldl_map]
        refine list_foldl_congr_mem (List.range n) _ _ _ fun a l hl_mem => ?_
        have hl : l < n := List.mem_range.mp hl_mem
        have hsub : n - 1 - l < n := by omega
        dsimp only [sumPairInnerStepW]
        rw [fstWord_pairWord, sndWord_pairWord, unaryLT_eq, List.length_replicate,
          dropUnary_eq, List.length_drop, List.length_cons, List.length_replicate]
        change (if decide (i.val < n - (l + 1)) = true then _ else a) = _
        have heq : n - (l + 1) = n - 1 - l := by omega
        simp only [heq, hsub, ↓reduceDIte, decide_eq_true_eq]
        split_ifs with hilt
        · have hpair_eq : pairBitLtFW u (List.replicate i.val true) (u.drop (l + 1)) =
              encIntNCFormula (pairBitLtF Int n i ⟨n - 1 - l, hsub⟩) := by
            have hi' : (List.replicate i.val true).length < u.length := by
              rw [List.length_replicate]; exact i.isLt
            have hj' : (u.drop (l + 1)).length < u.length := by
              rw [List.length_drop]; omega
            have hf1 : (⟨(List.replicate i.val true).length, hi'⟩ : Fin n) = i :=
              Fin.ext (by simp)
            have hlen_drop : (u.drop (l + 1)).length = n - 1 - l := by
              rw [List.length_drop]; dsimp only [n]; omega
            have hf2 : (⟨(u.drop (l + 1)).length, hj'⟩ : Fin n) = ⟨n - 1 - l, hsub⟩ :=
              Fin.ext hlen_drop
            rw [pairBitLtFW_eq_enc u _ _ (hi := hi') (hj := hj')]
            dsimp only [n] at hf1 hf2 ⊢
            rw [hf1, hf2]
          rw [hpair_eq]
        · rfl
      have hfold2 : ∀ (L : List (Fin n)) (a : NCFormula Int 2),
          L.foldl (fun st j => if i.val < j.val then
              astAddW (astMulW (encIntNCFormula (pairBitLtF Int n i j))
                (encIntNCFormula (pairBitLtF Int n i j))) st else st)
            (encIntNCFormula a) =
          encIntNCFormula (L.foldl (fun st j => if i < j then
              .add (.mul (pairBitLtF Int n i j) (pairBitLtF Int n i j)) st else st) a) := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons j jl ihj =>
            intro a
            simp only [List.foldl_cons]
            by_cases hilt : i < j
            · have hiltv : i.val < j.val := hilt
              simp only [hilt, hiltv, ↓reduceIte]
              exact ihj (((pairBitLtF Int n i j).mul (pairBitLtF Int n i j)).add a)
            · have hiltv : ¬ (i.val < j.val) := hilt
              simp only [hilt, hiltv, ↓reduceIte]
              exact ihj a
      rw [hrw1, list_range_map_sub, hrev_fin, List.foldl_map]
      have hsimpl : ((List.finRange n).reverse.foldl (fun a (j : Fin n) =>
            if hl : j.val < n then
              if i.val < j.val then
                astAddW (astMulW (encIntNCFormula (pairBitLtF Int n i ⟨j.val, hl⟩))
                  (encIntNCFormula (pairBitLtF Int n i ⟨j.val, hl⟩))) a
              else a
            else a) (encIntNCFormula acc)) =
          ((List.finRange n).reverse.foldl (fun st (j : Fin n) =>
            if i.val < j.val then
              astAddW (astMulW (encIntNCFormula (pairBitLtF Int n i j))
                (encIntNCFormula (pairBitLtF Int n i j))) st
            else st) (encIntNCFormula acc)) :=
        list_foldl_congr_mem (List.finRange n).reverse _ _ _ fun a j _ => by simp [j.isLt]
      rw [hsimpl, hfold2, List.foldl_reverse]
    have houter_rw : (List.range n).foldl (fun acc k =>
          sumPairInnerFW u (dropUnary (true :: List.replicate k true) u) acc)
          (encIntNCFormula (.const 0)) =
        ((List.finRange n).reverse.foldl (fun st (i : Fin n) =>
          sumPairInnerFW u (List.replicate i.val true) st) (encIntNCFormula (.const 0))) := by
      have hm1 : (List.range n).foldl (fun acc k =>
            sumPairInnerFW u (dropUnary (true :: List.replicate k true) u) acc)
            (encIntNCFormula (.const 0)) =
          ((List.range n).map fun k => n - 1 - k).foldl (fun acc x =>
            sumPairInnerFW u (List.replicate x true) acc) (encIntNCFormula (.const 0)) := by
        rw [List.foldl_map]
        refine list_foldl_congr_mem (List.range n) _ _ _ fun acc k hk_mem => ?_
        have hk : k < n := List.mem_range.mp hk_mem
        dsimp only [sumPairInnerFW]
        refine list_foldl_congr_mem (List.range n) _ _ _ fun a l _ => ?_
        dsimp only [sumPairInnerStepW]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          unaryLT_eq, unaryLT_eq, List.length_replicate]
        have hlen_d : (dropUnary (true :: List.replicate k true) u).length = n - 1 - k := by
          rw [dropUnary_eq, List.length_drop, List.length_cons, List.length_replicate]
          dsimp [n]; omega
        rw [hlen_d]
        split_ifs
        · rw [pairBitLtFW_congr_len u _ (List.replicate (n - 1 - k) true) _
            (hlen_d.trans (List.length_replicate).symm)]
        · rfl
      exact hm1.trans (by rw [list_range_map_sub, hrev_fin, List.foldl_map])
    have houter2 : ∀ (L : List (Fin n)) (a : NCFormula Int 2),
        L.foldl (fun st i => sumPairInnerFW u (List.replicate i.val true) st) (encIntNCFormula a) =
        encIntNCFormula (L.foldl (fun st i => (List.finRange n).foldr (fun j acc =>
          if i < j then .add (.mul (pairBitLtF Int n i j) (pairBitLtF Int n i j)) acc else acc) st) a) := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons i tl ih =>
          intro a
          simp only [List.foldl_cons, hinner i a]
          exact ih ((List.finRange n).foldr (fun j acc =>
            if i < j then .add (.mul (pairBitLtF Int n i j) (pairBitLtF Int n i j)) acc else acc) a)
    rw [houter_rw, houter2, List.foldl_reverse, sumFormulas_eq_foldr, sqPairLtListF, foldr_flatMap_add]
    congr 1
    refine list_foldr_congr_mem (List.finRange n) _ _ _ fun i _ acc => ?_
    exact (foldr_filterMap_ite_add _ _ _ _).symm
  have hbuild_eq : disjSqFormulaBuildW u = encIntNCFormula (disjSqFormulaHalfSize Int n) := by
    dsimp only [disjSqFormulaBuildW, disjSqFormulaHalfSize, negFormula]
    rw [hpow2, hsing, hpair]
    rfl
  have hrat := intFormulaToRat_disjSqFormulaHalfSize n
  have ht1 := hy13_theorem1_repaired_and_halfsize ℚ n
  refine ⟨hbuild_eq ▸ decIntNCFormula_enc _, hrat ▸ ht1.2.1, hrat ▸ ht1.2.2.2⟩

end Type0ClockedBuilders

/-! ## Section 4: Peano-Free Four-Barrier Fence, Master Package, & Isolated Capstone -/

/-- **Peano-Free Four-Barrier Fence & `Type 0` Lattice Bridge
(`hy13_four_barriers_and_type0_peano_free`):**
Couples the constructive `Type 0` clocked `BMPolyTimeFn` / `BMDecidableInP` builders for
`disjSqFormulaBuildW`, `disjSqInterCountW`, `disjSqEntryUnaryW`, and `disjSqSupportBitW` alongside
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis` with relativization / algebrization
(`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`), Pich
`VTC⁰`/`VNC¹` unprovability (`PichVTC0AndVNC1Unprovability`), and choice-free constructive
separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`). -/
theorem hy13_four_barriers_and_type0_peano_free :
    (type_of% @disjSqEval_clocked_polytime) ∧
    (type_of% @disjSqEval_agree) ∧
    (type_of% @disjSqFormulaBuildW_clocked_polytime) ∧
    (type_of% @disjSqFormulaBuildW_agree) ∧
    (type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@disjSqEval_clocked_polytime,
   @disjSqEval_agree,
   @disjSqFormulaBuildW_clocked_polytime,
   @disjSqFormulaBuildW_agree,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **HY13 Non-Commutative Monotone Circuit & Formula Separation Package** uniting
Modules 1–3 (`[HY13-0BB, E1..E5]`), kernel `decide` witnesses, `TR19-100`/`Nisan '91`/`HWY '11`
cross-module anchors, clocked `Type 0` builders, and the Peano-free four-barrier fence. -/
structure HY13NoncommMonotoneSepPackage : Prop where
  -- Module 1 (`disjSqPoly`, `[HY13-E1, E3]`, `Theorem 1`, `pruneHomogCircuit`, `Lemma 4`).
  module1CircuitAndFormula : type_of% @hy13_module1_circuit_and_formula_core
  -- Module 2 (`[HY13-E2, E4]` padded-block alignment, `KLMY21`/`Klauck10` bridges, `Lemma 5`).
  module2DecompAndCorruption : type_of% @hy13_module2_decomp_and_corruption_core
  -- Module 3 (`Theorem 2`, `[HY13-E5]` `§4` rank vs. `nonnegRank`, full separations).
  module3SepAndRank : type_of% @hy13_module3_sep_and_rank_core
  -- Kernel `decide` witnesses (`disjSqNat`, `blockChoice`, `1 + n + binom(n, 2)` dimensions).
  decideWitnesses : type_of% @hy13_kernel_decide_witnesses
  -- Cross-module complexity anchors (`TR19-100`, `Nisan '91`, `HWY '11`).
  crossModuleAnchors : type_of% @hy13_cross_module_anchors_bridge
  -- Constructive `Type 0` clocked builders & Peano-free 4-barrier fence.
  type0AndBarriersPeanoFree : type_of% @hy13_four_barriers_and_type0_peano_free

/-- **Peano-Free Master Atlas (`hy13_noncomm_monotone_sep_peano_free_atlas`):**
Constructive witness of `HY13NoncommMonotoneSepPackage` with zero Peano consistency assumption. -/
theorem hy13_noncomm_monotone_sep_peano_free_atlas :
    HY13NoncommMonotoneSepPackage where
  module1CircuitAndFormula := hy13_module1_circuit_and_formula_core
  module2DecompAndCorruption := hy13_module2_decomp_and_corruption_core
  module3SepAndRank := hy13_module3_sep_and_rank_core
  decideWitnesses := hy13_kernel_decide_witnesses
  crossModuleAnchors := hy13_cross_module_anchors_bridge
  type0AndBarriersPeanoFree := hy13_four_barriers_and_type0_peano_free

/-- **Isolated Peano-Consistent Grand Capstone (`hy13_noncomm_monotone_sep_grand_capstone`):**
The sole theorem in the `HY13` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `HY13NoncommMonotoneSepPackage`
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem hy13_noncomm_monotone_sep_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    HY13NoncommMonotoneSepPackage ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨hy13_noncomm_monotone_sep_peano_free_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.HY13NoncommMonotoneSepAtlas
