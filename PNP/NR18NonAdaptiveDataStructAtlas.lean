/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NR18AlonBoppanaFlowerCore
import PNP.NR18NonAdaptiveCellProbeCore
import PNP.NR18DynamicMedianPredLBTheorem
import PNP.PD06InformationTransferTreeCore
import PNP.DynamicCellProbePD06Atlas
import PNP.AlonBoppanaSunflowerApproxCore
import PNP.LPPPYZ24NonAdaptiveDictHashAtlas
import PNP.AsymmetricCommDataStructuresMNSW98Atlas
import PNP.SuccinctDataStructuresGM07Atlas
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Non-Adaptive Cell-Probe Set Maintenance from Sunflowers (`NR18`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, pure `BinaryMachine` `Type 0`
complexity bridge) for Sivaramakrishnan Natarajan Ramamoorthy and Anup Rao, *"Lower Bounds on
Non-Adaptive Data Structures Maintaining Sets of Numbers, from Sunflowers"* (*ECCC TR17-040*, 2017;
*CCC 2018*, LIPIcs Vol. 102, Art. 27, `doi:10.4230/LIPIcs.CCC.2018.27`):

1. **`NR18NonAdaptiveDataStructPackage` & `nr18_nonadaptive_data_struct_atlas` (§1):**
   Unites every component of the `NR18` formalization from zero black boxes:
   - Alon–Boppana `Flower Lemma` (`nr18_lemma9_flower_lemma`, `nr18_lemma9_flower_lemma_uniform`
     with uniform dummy-address padding), logarithmic inversion (`nr18_prop6_log_inversion`),
     binomial entropy bounds (`nr18_prop7_sum_choose_mul_two_pow_le`), finite chronogram/threshold
     lemmas (`median_b_four_threshold_*`, `pred_a_thirtytwo_threshold`), and finite conditional
     entropy step (`condEntropy_le_prob_of_det_on_false`, `condEntropy_chronogram_coord`).
   - Non-adaptive `min + delete`, `insert + median`, and `insert + pred` lower bounds (`Claims 10,
     12, 14` and `Theorems 1, 11, 13`), proved contrapositively via `Lemma 9` without floor pitfalls.
   - Asymmetric adaptive/non-adaptive separations: `Theorem 2` (`Claims 15–17`, median chronogram
     with `CCC '18` `w ^ 2 * t_ins ^ 2` denominator and `p / (3 * b * (b + 1))` fit) and
     `Theorem 3` (`Lemma 18` even/odd blocks with `≥ a / 2` error tie repair and `a ≥ 32` bound).
   - Explicit `O(log n)` balanced BST upper bound (`Theorem 19`: `nr18_theorem19_bst_ub`).
2. **Live Cross-Module Bridges & `DynamicCellProbePD06Atlas` Scope Closure (§2):**
   - Directly extends `PNP.DynamicCellProbePD06Atlas` (`DynamicCellProbePD06Atlas#L85-89`) from
     symmetric binary-tree `PartialSums_N` (`Θ((δ / w) log N)`) to asymmetric adaptive vs.
     non-adaptive dynamic set-maintenance separations on the shared `ProbeTree` / `CellProbeDS`
     model.
   - Links `PNP.AlonBoppanaSunflowerApproxCore` (monotone circuit clique/coloring exponential bounds
     from the same sunflower/flower machinery), `PNP.LPPPYZ24NonAdaptiveDictHashAtlas` (extending
     static non-adaptive dictionaries & `BMRS02` support bounds to dynamic snapshots),
     `PNP.AsymmetricCommDataStructuresMNSW98Atlas`, and `PNP.SuccinctDataStructuresGM07Atlas`.
3. **Kernel `decide` Witnesses, Parameter-Threshold Counterexamples, & `Type 0` Deciders (§3):**
   - Concrete `decide`-checked witnesses for `IsFlower`, `bstDS 1` full execution, height-`3`
     (`n = 8`) BST non-adaptive update/predecessor and adaptive minimum traces, chronogram `b = 3` vs.
     `b = 4`/`8` thresholds, predecessor `a = 16` vs. `a = 32` and even-`a` tie thresholds, and
     `Prop 6`'s `b * c ≥ 2` guard (`3/2 * 6/5 < 2`).
   - Computable `Type 0` clocked `CorePolyTimeFn` / `BMPolyTimeFn` word deciders tied by `decide`
     to `bstDS 1` and dynamic `setPred` over `Fin 4`, plus Peano-free 4-barriers synthesis.
4. **Isolated Peano-Consistent Capstone (§4):**
   `nr18_grand_barrier_and_escape_capstone` is the sole declaration in the `NR18` suite assuming
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.NR18NonAdaptiveDataStructAtlas

open PNP.NR18AlonBoppanaFlowerCore
open PNP.NR18NonAdaptiveCellProbeCore
open PNP.NR18DynamicMedianPredLBTheorem
open PNP.PD06InformationTransferTreeCore

/-! ## Section 1: Unified NR18 Data-Structure Package & Headline Theorem -/

/-- **Unified Natarajan Ramamoorthy–Rao (2018) Package (`NR18NonAdaptiveDataStructPackage`):**
Bundles the Alon–Boppana flower lemma, Prop 6/7 combinatorial and finite entropy tools,
non-adaptive set-maintenance lower bounds (`Theorems 1, 11, 13`), chronogram median lower bound
(`Theorem 2`, `Claims 15–17`), predecessor trade-off (`Theorem 3`, `Lemma 18`), and the matching
`O(log n)` BST upper bound (`Theorem 19`). -/
structure NR18NonAdaptiveDataStructPackage : Prop where
  -- Alon–Boppana Flower Lemma (`Lemma 9`): `n > (p - 1)^(t + 1)` yields a `t`-flower of `p` petals.
  lemma9_flower : type_of% @nr18_lemma9_flower_lemma.{0}
  -- Uniform padded Flower Lemma (`padToSize X t` produces exact size-`t` petals).
  lemma9_flower_uniform : type_of% @nr18_lemma9_flower_lemma_uniform
  -- Proposition 6 logarithmic inversion (`a * log₂(a * b) ≥ c` with `b * c ≥ 2`).
  prop6_log_inversion : type_of% @nr18_prop6_log_inversion
  -- Proposition 7 cumulative binomial-entropy sum bound.
  prop7_binomial_sum : type_of% @nr18_prop7_sum_choose_mul_two_pow_le
  -- Median chronogram real threshold `≥ 1/6` for `k ≥ 1`, `b ≥ 4k`.
  median_threshold_sixth : type_of% @median_b_four_threshold_sixth
  -- Stronger median chronogram real threshold `≥ 1/4` for `k ≥ 2`, `b ≥ 4k`.
  median_threshold_quarter : type_of% @median_b_four_threshold_quarter
  -- Predecessor `a ≥ 32` threshold (`log₂(a + 1) ≤ a/4` and `2 log₂ a ≤ 5a/16`).
  pred_threshold_32 : type_of% @pred_a_thirtytwo_threshold
  -- Conditional entropy bound `H[X | Y] ≤ Pr[E = true]` when `E = false` fixes `X` from `Y`.
  cond_entropy_det_on_false : type_of% @condEntropy_le_prob_of_det_on_false.{0, 0}
  -- Uniform chronogram matrix coordinate conditional entropy `H[S_i | S_{-i}] = b`.
  cond_entropy_chronogram_coord : type_of% @condEntropy_chronogram_coord
  -- Claim 10: flower petal encoding bound for non-adaptive `min + delete`.
  claim10_min_del_flower : type_of% @nr18_claim10_min_del_flower_bound
  -- Theorem 1 polynomial core bound for non-adaptive `min + delete`.
  theorem1_nonadapt_min_del_poly : type_of% @nr18_theorem1_nonadapt_min_del_poly_lb
  -- Theorem 1 logarithmic lower bound for non-adaptive `min + delete`.
  theorem1_nonadapt_min_del : type_of% @nr18_theorem1_nonadapt_min_del_lb
  -- Claim 12: flower petal encoding bound for non-adaptive `insert + median`.
  claim12_ins_med_flower : type_of% @nr18_claim12_ins_med_flower_bound
  -- Theorem 11 polynomial core bound for non-adaptive `insert + median`.
  theorem11_nonadapt_ins_med_poly : type_of% @nr18_theorem11_nonadapt_ins_med_poly_lb
  -- Theorem 11 logarithmic lower bound for non-adaptive `insert + median`.
  theorem11_nonadapt_ins_med : type_of% @nr18_theorem11_nonadapt_ins_med_lb
  -- Claim 14: flower petal encoding bound for non-adaptive `insert + predecessor`.
  claim14_ins_pred_flower : type_of% @nr18_claim14_ins_pred_flower_bound
  -- Theorem 13 polynomial core bound for non-adaptive `insert + predecessor`.
  theorem13_nonadapt_ins_pred_poly : type_of% @nr18_theorem13_nonadapt_ins_pred_poly_lb
  -- Theorem 13 logarithmic lower bound for non-adaptive `insert + predecessor`.
  theorem13_nonadapt_ins_pred : type_of% @nr18_theorem13_nonadapt_ins_pred_lb
  -- Claim 15: chronogram Phase-2 memory outside bucket `i` determined by `(S_{-i}, C_i, |S_i|, j)`.
  claim15_chronogram_core : type_of% @nr18_claim15_chronogram_core_determines
  -- Claim 16: chronogram target-rank black element reveals prefix sum `∑_{ℓ≤j} |S_i^ℓ|`.
  claim16_chronogram_prefix_sum : type_of% @nr18_claim16_chronogram_prefix_sum_determined
  -- Claim 17: single-bit row entropy conditioned on prefix and core bounded by `Pr[E_i ∧ j]`.
  claim17_chronogram_entropy : type_of% @nr18_claim17_chronogram_entropy_step
  -- Theorem 2 expected chronogram probe lower bound (`a/6`, and `a/4` when `2 ≤ w * t_ins`).
  theorem2_chrono_expected : type_of% @nr18_theorem2_chrono_expected_lb
  -- Theorem 2 polynomial core bound (`n ≤ (672 * w^2 * t_ins^2 * t_med)^(t_ins + 1)`).
  theorem2_median_poly : type_of% @nr18_theorem2_median_poly_lb
  -- Theorem 2 adaptive median lower bound `Ω(n^(1/(t_ins+1)) / (w^2 * t_ins^2))`.
  theorem2_median_lb : type_of% @nr18_theorem2_median_lb
  -- Lemma 18 even-`a` block decoding with repaired `≥ a/2` error threshold.
  lemma18_pred_a_block : type_of% @nr18_lemma18_pred_a_block
  -- Lemma 18 `(a + 1)`-block decoding preserving `(a/2 + 1) * |Z'| ≤ a * t_ins`.
  lemma18_pred_odd_block : type_of% @nr18_lemma18_pred_odd_block
  -- Theorem 3 block-encoding trade-off step via `Prop 7` and `a ≥ 32`.
  theorem3_block_encoding : type_of% @nr18_theorem3_block_encoding_bound
  -- Theorem 3 adaptive insert / non-adaptive predecessor trade-off lower bound.
  theorem3_nonadapt_pred_lb : type_of% @nr18_theorem3_nonadapt_pred_lb
  -- Theorem 19 (`Appendix A`): balanced BST achieving `4h + 1` non-adaptive `ins`/`del`/`pred`
  -- and `≤ 2h + 2` adaptive `min`/`median`.
  theorem19_bst_ub : type_of% @nr18_theorem19_bst_ub

/-- **NR18 Grand Atlas Witness (`nr18_nonadaptive_data_struct_atlas`):**
Certifies every theorem in `NR18NonAdaptiveDataStructPackage` unconditionally (`0` axioms beyond
standard Lean logic `{propext, Classical.choice, Quot.sound}`). -/
theorem nr18_nonadaptive_data_struct_atlas : NR18NonAdaptiveDataStructPackage where
  lemma9_flower := @nr18_lemma9_flower_lemma.{0}
  lemma9_flower_uniform := @nr18_lemma9_flower_lemma_uniform
  prop6_log_inversion := @nr18_prop6_log_inversion
  prop7_binomial_sum := @nr18_prop7_sum_choose_mul_two_pow_le
  median_threshold_sixth := @median_b_four_threshold_sixth
  median_threshold_quarter := @median_b_four_threshold_quarter
  pred_threshold_32 := @pred_a_thirtytwo_threshold
  cond_entropy_det_on_false := @condEntropy_le_prob_of_det_on_false.{0, 0}
  cond_entropy_chronogram_coord := @condEntropy_chronogram_coord
  claim10_min_del_flower := @nr18_claim10_min_del_flower_bound
  theorem1_nonadapt_min_del_poly := @nr18_theorem1_nonadapt_min_del_poly_lb
  theorem1_nonadapt_min_del := @nr18_theorem1_nonadapt_min_del_lb
  claim12_ins_med_flower := @nr18_claim12_ins_med_flower_bound
  theorem11_nonadapt_ins_med_poly := @nr18_theorem11_nonadapt_ins_med_poly_lb
  theorem11_nonadapt_ins_med := @nr18_theorem11_nonadapt_ins_med_lb
  claim14_ins_pred_flower := @nr18_claim14_ins_pred_flower_bound
  theorem13_nonadapt_ins_pred_poly := @nr18_theorem13_nonadapt_ins_pred_poly_lb
  theorem13_nonadapt_ins_pred := @nr18_theorem13_nonadapt_ins_pred_lb
  claim15_chronogram_core := @nr18_claim15_chronogram_core_determines
  claim16_chronogram_prefix_sum := @nr18_claim16_chronogram_prefix_sum_determined
  claim17_chronogram_entropy := @nr18_claim17_chronogram_entropy_step
  theorem2_chrono_expected := @nr18_theorem2_chrono_expected_lb
  theorem2_median_poly := @nr18_theorem2_median_poly_lb
  theorem2_median_lb := @nr18_theorem2_median_lb
  lemma18_pred_a_block := @nr18_lemma18_pred_a_block
  lemma18_pred_odd_block := @nr18_lemma18_pred_odd_block
  theorem3_block_encoding := @nr18_theorem3_block_encoding_bound
  theorem3_nonadapt_pred_lb := @nr18_theorem3_nonadapt_pred_lb
  theorem19_bst_ub := @nr18_theorem19_bst_ub

/-- **NR18 Headline Separations & Matching BST Dichotomy (`nr18_headline`):**
Single-statement summary of all five flagship NR18 results and the explicit `O(log n)` upper bound:
1. Non-adaptive `min + delete` requires `Ω(log n / (log log n + log w))` (`Theorem 1`);
2. Non-adaptive `insert + median` requires `Ω(log n / (log log n + log w))` (`Theorem 11`);
3. Non-adaptive `insert + pred` requires `Ω(log n / (log log n + log w))` (`Theorem 13`);
4. Non-adaptive `insert` + adaptive `median` requires `t_med ≥ Ω(n^(1/(t_ins+1)) / (w^2 t_ins^2))`
   (`Theorem 2`);
5. Adaptive `insert` + non-adaptive `pred` satisfies the `Theorem 3` trade-off;
6. Balanced BST `bstDS h` matches `4h + 1` non-adaptive `ins`/`del`/`pred` and `≤ 2h + 2` adaptive
   `min`/`median` (`Theorem 19`). -/
theorem nr18_headline :
    type_of% @nr18_theorem1_nonadapt_min_del_lb ∧
    type_of% @nr18_theorem11_nonadapt_ins_med_lb ∧
    type_of% @nr18_theorem13_nonadapt_ins_pred_lb ∧
    type_of% @nr18_theorem2_median_lb ∧
    type_of% @nr18_theorem3_nonadapt_pred_lb ∧
    type_of% @nr18_theorem19_bst_ub :=
  ⟨@nr18_theorem1_nonadapt_min_del_lb, @nr18_theorem11_nonadapt_ins_med_lb,
   @nr18_theorem13_nonadapt_ins_pred_lb, @nr18_theorem2_median_lb,
   @nr18_theorem3_nonadapt_pred_lb, @nr18_theorem19_bst_ub⟩

/-! ## Section 2: Cross-Module Bridges (`PD06`, `Alon–Boppana`, `LPPPYZ24`, `MNSW98`, `GM07`) -/

/-- **Live `PD06` Scope Closure & Five-Atlas Dynamic/Static Data-Structure Bridge (`nr18_cross_atlas_bridges`):**
Unites NR18 with five published repository atlases over compatible cell-probe and sunflower models:
1. **`DynamicCellProbePD06Atlas` (`DynamicCellProbePD06Atlas#L85-89` closure):** Connects `PD06`'s
   symmetric binary-tree `Θ((δ / w) log N)` partial-sums dichotomy (`dynamic_partial_sums_tight_theta_log_n`)
   with `NR18`'s asymmetric non-adaptive vs. adaptive set-maintenance separations (`nr18_headline`)
   over the same `PD06InformationTransferTreeCore.CellProbeDS` model (`bstDS` + `NonAdaptOp`).
2. **`AlonBoppanaSunflowerApproxCore` (1987):** Pairs constructive Erdős–Rado sunflowers and
   superpolynomial monotone clique/coloring circuit lower bounds (`2 ^ t`) with NR18's Flower Lemma.
3. **`LPPPYZ24NonAdaptiveDictHashAtlas` (2024):** Extends static non-adaptive dictionaries and the
   `BMRS02` membership support lower bound (`setSnapshot_bmrs_support_lb`, `setSnapshotToLPPPYZ24`)
   to dynamic set-maintenance snapshots.
4. **`AsymmetricCommDataStructuresMNSW98Atlas` (1998):** Projects dynamic snapshots to `2t`-round
   asymmetric deterministic protocols (`setSnapshotToMNSW98`) alongside `mnsw98_headline`.
5. **`SuccinctDataStructuresGM07Atlas` (2007):** Projects dynamic snapshots to `GM07SuccinctCellProbeCore.SuccinctDS`
   (`setSnapshotToGM07`) alongside `succinct_data_structures_gm07_headline`. -/
theorem nr18_cross_atlas_bridges :
    PNP.DynamicCellProbePD06Atlas.DynamicCellProbePD06AtlasPkg ∧
    type_of% @PNP.DynamicCellProbePD06Atlas.dynamic_partial_sums_tight_theta_log_n ∧
    type_of% @nr18_headline ∧
    type_of% @PNP.AlonBoppanaSunflowerApproxCore.ab_erdos_rado_sunflower ∧
    type_of% @PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_clique_coloring_monotone_lb ∧
    type_of% @PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_superpoly_clique_coloring_lb ∧
    PNP.LPPPYZ24NonAdaptiveDictHashAtlas.LPPPYZ24NonAdaptiveDictHashPackage ∧
    type_of% @PNP.LPPPYZ24NonAdaptiveDictHashAtlas.lpppyz24_optimal_nonAdaptive_dichotomy ∧
    type_of% @setSnapshot_bmrs_support_lb ∧
    (∀ {n w s t : ℕ} {D Q : Type} (ds : CellProbeDS (SetOp n) (Option (Fin n)) w)
      (setupOps : D → List (SetOp n))
      (queryMap : Q →
        PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptQuery s (Fin (2 ^ w)) (Option (Fin n)) t)
      (target : D → Q → Option (Fin n)),
      (∀ d q, (queryMap q).eval (fun j : Fin s => (runOps ds (setupOps d) ds.initMem).2 j.val) =
        target d q) →
      Nonempty (PNP.LPPPYZ24NonAdaptiveDictAndHashCore.NonAdaptCellProbeDS D Q (Option (Fin n)) s
        (Fin (2 ^ w)) t target) ∧
      Nonempty (PNP.GM07SuccinctCellProbeCore.SuccinctDS D Q (Option (Fin n)) s (Fin (2 ^ w)) t
        target)) ∧
    PNP.AsymmetricCommDataStructuresMNSW98Atlas.MNSW98AsymmetricCommDataStructuresPackage ∧
    type_of% @PNP.AsymmetricCommDataStructuresMNSW98Atlas.mnsw98_headline ∧
    type_of% @setSnapshotToMNSW98 ∧
    PNP.SuccinctDataStructuresGM07Atlas.SuccinctDataStructuresGM07Package ∧
    type_of% @PNP.SuccinctDataStructuresGM07Atlas.succinct_data_structures_gm07_headline :=
  ⟨PNP.DynamicCellProbePD06Atlas.dynamic_cell_probe_pd06_atlas,
   @PNP.DynamicCellProbePD06Atlas.dynamic_partial_sums_tight_theta_log_n,
   nr18_headline,
   @PNP.AlonBoppanaSunflowerApproxCore.ab_erdos_rado_sunflower,
   @PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_clique_coloring_monotone_lb,
   @PNP.AlonBoppanaSunflowerApproxCore.alon_boppana_superpoly_clique_coloring_lb,
   PNP.LPPPYZ24NonAdaptiveDictHashAtlas.lpppyz24_nonAdaptive_dict_hash_grand_atlas,
   @PNP.LPPPYZ24NonAdaptiveDictHashAtlas.lpppyz24_optimal_nonAdaptive_dichotomy,
   @setSnapshot_bmrs_support_lb,
   fun ds setupOps queryMap target hmatch =>
     ⟨⟨setSnapshotToLPPPYZ24 ds setupOps queryMap target hmatch⟩,
      ⟨setSnapshotToGM07 ds setupOps queryMap target hmatch⟩⟩,
   PNP.AsymmetricCommDataStructuresMNSW98Atlas.mnsw98_asymmetric_comm_data_structures_atlas,
   @PNP.AsymmetricCommDataStructuresMNSW98Atlas.mnsw98_headline,
   @setSnapshotToMNSW98,
   PNP.SuccinctDataStructuresGM07Atlas.succinct_data_structures_gm07_grand_atlas,
   @PNP.SuccinctDataStructuresGM07Atlas.succinct_data_structures_gm07_headline⟩

/-! ## Section 3: Kernel-Checked `decide` Witnesses & Clocked `Type 0` `BMPolyTimeFn` Deciders -/

/-- Extract the `[k]`-th single-bit prefix slice from a `BinaryMachine` word `w`. -/
def nr18WordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => nr18WordBitWindow k w.tail

/-- `nr18WordBitWindow k` lies in `CorePolyTimeFn`. -/
theorem nr18CoreWordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (nr18WordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

/-- Boolean indicator `w[k] = true` for bit `k` of a `BinaryMachine` word `w`. -/
def nr18WordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  nr18WordBitWindow k w == [true]

/-- Single-bit word predicate `[nr18WordBitBool k w]` lies in `CorePolyTimeFn`. -/
theorem nr18CoreWordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nr18WordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (nr18CoreWordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

/-- Balanced binary decision-tree evaluator reading `rem` bits starting at `idx` and applying
`leaf` to the resulting integer index. -/
def nr18BitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if nr18WordBitBool idx w then nr18BitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else nr18BitTreeEval leaf (idx + 1) r (2 * acc) w

/-- `nr18BitTreeEval leaf idx rem acc` lies in `CorePolyTimeFn` by structural induction on `rem`. -/
theorem nr18CoreBitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nr18BitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (nr18CoreWordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [nr18BitTreeEval]; cases nr18WordBitBool idx w <;> rfl

/-- Leaf predicate for `Fin 2` predecessor-existence (`3`-bit `[s0, s1, q0]`): true iff some
`y ≤ q0` lies in `{0, 1}`. -/
def nr18Bst1HasPredLeaf (acc : Nat) : Bool :=
  let s0 := (acc / 4) % 2 == 1
  let s1 := (acc / 2) % 2 == 1
  let q0 := acc % 2 == 1
  s0 || (q0 && s1)

/-- Leaf predicate for `Fin 4` predecessor-existence (`6`-bit `[s0, s1, s2, s3, q1, q0]`): true iff
some `y ≤ 2*q1 + q0` lies in `{0, 1, 2, 3}`. -/
def nr18Bst2HasPredLeaf (acc : Nat) : Bool :=
  let s0 := (acc / 32) % 2 == 1
  let s1 := (acc / 16) % 2 == 1
  let s2 := (acc / 8) % 2 == 1
  let s3 := (acc / 4) % 2 == 1
  let q := acc % 4
  s0 || (decide (1 ≤ q) && s1) || (decide (2 ≤ q) && s2) || (decide (3 ≤ q) && s3)

/-- Constructive `Type 0` Boolean decider on `3`-bit words `[s0, s1, q0]` computing whether
`setPred S q` is `some _` on the dynamic universe `Fin 2`. -/
def nr18Bst1HasPredWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  nr18BitTreeEval nr18Bst1HasPredLeaf 0 3 0 w

/-- Constructive `Type 0` Boolean decider on `6`-bit words `[s0, s1, s2, s3, q1, q0]` computing
whether `setPred S q` is `some _` on the dynamic universe `Fin 4`. -/
def nr18Bst2HasPredWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  nr18BitTreeEval nr18Bst2HasPredLeaf 0 6 0 w

/-- Concrete height-`1` BST (`bstDS 1`) setup inserting `0` (if `s0`) and `1` (if `s1`). -/
def nr18Bst1SetupOps (s0 s1 : Bool) : List (SetOp 2) :=
  (if s0 then [SetOp.insert ⟨0, by decide⟩] else []) ++
  (if s1 then [SetOp.insert ⟨1, by decide⟩] else [])

/-- Concrete height-`3` (`n = 8`) BST (`bstDS 3`) sequence exercising non-adaptive `insert`,
`delete`, `pred` (`4 * 3 + 1 = 13` addresses) and adaptive `min` (`≤ 2 * 3 + 2 = 8` probes). -/
def nr18Bst3SampleOps : List (SetOp 8) :=
  [.insert ⟨5, by decide⟩, .insert ⟨2, by decide⟩, .insert ⟨6, by decide⟩,
   .min, .pred ⟨4, by decide⟩, .delete ⟨2, by decide⟩, .min, .pred ⟨3, by decide⟩]

/-- Kernel-decidable trace evaluator on height-`3` BST (`n = 8`) using `bstUpdateRun`,
`bstPredOp`, and `bstMinTree` directly without expanding `4^13` `ProbeTree` nodes. -/
def nr18Bst3SimTrace (m : Mem 3) : List (SetOp 8) → List (Option (Fin 8))
  | [] => []
  | .insert x :: rest =>
      let op := bstUpdateOp 3 (by decide) true x
      let res := op.eval fun j => m (op.addrs j)
      let m' : Mem 3 := fun a =>
        match List.find? (fun j : Fin 13 => op.addrs j == a) (List.finRange 13) with
        | some j => res.2 j
        | none => m a
      res.1 :: nr18Bst3SimTrace m' rest
  | .delete x :: rest =>
      let op := bstUpdateOp 3 (by decide) false x
      let res := op.eval fun j => m (op.addrs j)
      let m' : Mem 3 := fun a =>
        match List.find? (fun j : Fin 13 => op.addrs j == a) (List.finRange 13) with
        | some j => res.2 j
        | none => m a
      res.1 :: nr18Bst3SimTrace m' rest
  | .pred x :: rest =>
      let op := bstPredOp 3 x
      (op.eval fun j => m (op.addrs j)).1 :: nr18Bst3SimTrace m rest
  | .min :: rest =>
      let res := evalTree (bstMinTree 3) m
      res.1 :: nr18Bst3SimTrace res.2 rest
  | .median :: rest =>
      let res := evalTree (bstMedianTree 3) m
      res.1 :: nr18Bst3SimTrace res.2 rest

/-- Concrete 5-set family on `ℕ` (`Fin 5 → Finset ℕ`) exhibiting a computable `2`-flower of
`2` petals with disjoint singleton/pair sets `(0, 2)`. -/
def nr18ToyFlowerFamily : Fin 5 → Finset ℕ
  | 0 => {1}
  | 1 => {1, 2}
  | 2 => {3}
  | 3 => {2, 4}
  | 4 => {3, 5}

/-- Concrete kernel-checked `decide` witnesses for `NR18`:
1. Finite `IsFlower nr18ToyFlowerFamily 2 2` witness (explicit `0 < 2` petals with empty core) and
   `padToSize` size-`2` uniformity on all `5` sets;
2. Exhaustive `decide` verification across all `8` `(s0, s1, q0) : Bool × Bool × Bool` states that
   `bstDS 1` `.pred` existence matches `nr18Bst1HasPredWord [s0, s1, q0]`;
3. Concrete `bstDS 3` (`n = 8`, `4 * 3 + 1 = 13` non-adaptive update/pred cells) trace and
   `bstMinTree 3` probe bound `≤ 5` (`≤ 2 * 3 + 2`), plus `nr18Bst2HasPredWord` concrete tests;
4. Explicit parameter-threshold and paper-errata witnesses (`[NR18-E0..E2]`):
   - Chronogram `b = 3, k = 1` fails both `log₂(b + 1) ≤ 3/2` (`4^2 > 2^3`) and `log₂ b ≤ b/2`
     (`3^2 > 2^3`); `b = 4, k = 1` fails the `1/4` margin (`5^4 > 2^9`) while passing `1/6`
     (`5^12 ≤ 128^4`); `b = 8, k = 2` passes `1/4` (`9^2 ≤ 2^8`);
   - Predecessor `a = 16` fails strict margin (`16^4 ≥ 2^16`) while `a = 32` satisfies both
     `pred_a_thirtytwo_threshold` exponentials (`33^4 ≤ 2^32` and `32^32 ≤ 2^(5*32)`), and `a = 4`
     even-tie witness (`4 / 2 ≤ 2` vs. `¬ (4 / 2 < 2)`);
   - `Prop 6` `b * c ≥ 2` guard counterexample (`b = 3/2, c = 6/5`: `3 * 6 < 2 * (2 * 5)`). -/
theorem nr18_type0_and_decide_witnesses_exact :
    ((∀ k : Fin 5, (nr18ToyFlowerFamily k).card ≤ 2) ∧
      (∀ k : Fin 5, (padToSize nr18ToyFlowerFamily 2 k).card = 2) ∧
      (nr18ToyFlowerFamily 0 ∩ nr18ToyFlowerFamily 2 = ∅) ∧
      (2 - 1) ^ (2 + 1) < 5) ∧
    (∀ s0 s1 q0 : Bool,
      (evalTree ((bstDS 1 (by decide)).prog (.pred ⟨if q0 then 1 else 0, by split_ifs <;> decide⟩))
        (runOps (bstDS 1 (by decide)) (nr18Bst1SetupOps s0 s1)
          (bstDS 1 (by decide)).initMem).2).1.isSome =
        nr18Bst1HasPredWord [s0, s1, q0]) ∧
    (nr18Bst3SimTrace (fun _ => 0) nr18Bst3SampleOps =
      [none, none, none, some ⟨2, by decide⟩, some ⟨2, by decide⟩,
       none, some ⟨5, by decide⟩, none] ∧
      treeProbes (bstMinTree 3) (fun _ => 0) ≤ 8 ∧
      nr18Bst2HasPredWord [false, true, false, true, true, false] = true ∧
      nr18Bst2HasPredWord [false, false, true, true, false, true] = false) ∧
    (2 ^ 3 < 4 ^ 2 ∧ 2 ^ 3 < 3 ^ 2 ∧ 2 ^ 9 < 5 ^ 4 ∧ 5 ^ 12 ≤ 128 ^ 4 ∧ 9 ^ 2 ≤ 2 ^ 8) ∧
    (2 ^ 16 ≤ 16 ^ 4 ∧ 33 ^ 4 ≤ 2 ^ 32 ∧ 32 ^ 32 ≤ 2 ^ (5 * 32) ∧
      4 / 2 ≤ 2 ∧ ¬ (4 / 2 < 2) ∧ 3 * 6 < 2 * (2 * 5)) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Direct constructive `IsFlower` witness on `nr18ToyFlowerFamily` (`0 < 2` with empty core),
complementing `nr18_lemma9_flower_lemma`. -/
theorem nr18_toy_explicit_flower : IsFlower nr18ToyFlowerFamily 2 2 := by
  let idx : Fin 2 → Fin 5 := fun i => if i.val = 0 then 0 else 2
  refine ⟨idx, ∅, ?_, by decide, fun i => ?_, fun i j hij => ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> revert hab <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢ <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`nr18Bst1HasPredWord` and `nr18Bst2HasPredWord` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem nr18_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nr18Bst1HasPredWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [nr18Bst1HasPredWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [nr18Bst1HasPredWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nr18Bst2HasPredWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [nr18Bst2HasPredWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [nr18Bst2HasPredWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nr18Bst1HasPredWord w]) :=
    nr18CoreBitTreeEval nr18Bst1HasPredLeaf 0 3 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [nr18Bst2HasPredWord w]) :=
    nr18CoreBitTreeEval nr18Bst2HasPredLeaf 0 6 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `NR18` + `PD06`/`AlonBoppana`/`LPPPYZ24`/`MNSW98`/`GM07` + `Type 0` +
Peano-Free 4-Barriers Bridge (`nr18_type0_and_peano_free_barriers_bridge`):**
Combines `NR18NonAdaptiveDataStructPackage`, all five cross-atlas data-structure and monotone
circuit bridges, `decide` witnesses, clocked `BinaryMachine` deciders (`HeytingFPBinaryBridge`),
`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
`HL25DecisionTreeAndSmallBiasBarrier`, and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem nr18_type0_and_peano_free_barriers_bridge :
    NR18NonAdaptiveDataStructPackage ∧
    type_of% @nr18_cross_atlas_bridges ∧
    type_of% @nr18_type0_and_decide_witnesses_exact ∧
    type_of% @nr18_toy_explicit_flower ∧
    type_of% @nr18_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨nr18_nonadaptive_data_struct_atlas, nr18_cross_atlas_bridges,
   nr18_type0_and_decide_witnesses_exact, nr18_toy_explicit_flower,
   nr18_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`nr18_grand_barrier_and_escape_capstone`):**
The **sole** theorem in the Natarajan Ramamoorthy–Rao (2018) formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`NR18NonAdaptiveDataStructPackage`, `LPPPYZ24NonAdaptiveDictHashAtlas.lpppyz24_grand_barrier_and_escape_capstone`,
and all Peano-free cross-atlas bridges with `hl25_grand_barrier_synthesis` and
`four_barrier_and_escape_route_synthesis`. -/
theorem nr18_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    NR18NonAdaptiveDataStructPackage ∧
    type_of% @nr18_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.LPPPYZ24NonAdaptiveDictHashAtlas.lpppyz24_grand_barrier_and_escape_capstone ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨nr18_nonadaptive_data_struct_atlas, nr18_type0_and_peano_free_barriers_bridge,
   @PNP.LPPPYZ24NonAdaptiveDictHashAtlas.lpppyz24_grand_barrier_and_escape_capstone,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.NR18NonAdaptiveDataStructAtlas
