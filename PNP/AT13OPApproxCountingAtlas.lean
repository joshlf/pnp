/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AT13OPFrameDecisionTreeCore
import PNP.AT13OPRestrictionAveraging
import PNP.AT13OPBoundedArithAndResWidth
import PNP.BKT14BoundedArithmeticHOPRandPLSAtlas
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.HeytingFPBinaryBridge
import PNP.CuttingPlanesWordArith
import PNP.ClockedPratt75PrimalityRepair
import PNP.GrandBarrierSynthesis

/-!
# AT13_OP Fragment of Approximate Counting & Ordering Principle — Master Synthesis Atlas

This zero-direct-Mathlib synthesis atlas unifies the four-module formalization of:

- **Albert Atserias and Neil Thapen**, *"The Ordering Principle in a Fragment of Approximate
  Counting"*, *ECCC Report TR13-149* (2013), `https://eccc.weizmann.ac.il/report/2013/149/`, and
  *ACM Transactions on Computational Logic* 15(3), Art. 19 (2014), `doi:10.1145/2629555`
  (**explicitly excluding `§5(ii)`** arbitrary-distribution narrow resolution),

and connects it to the five-module formalization of:

- **Samuel R. Buss, Leszek Aleksander Kołodziejczyk, and Neil Thapen**, *"Fragments of Approximate
  Counting"*, *The Journal of Symbolic Logic* 79(2), pp. 496–525 (2014), `doi:10.1017/jsl.2013.37`,

with zero direct `Mathlib.*` imports, zero black-boxes, and zero specification-only wrappers:

1. **Clocked `BMPolyTimeFn` & `InBM_P` `AT13_OP` Schedule Verifier (`Section 1`):**
   - Canonical binary encoding `encodeAT13ScheduleB t d s w` and polynomial-time clocked
     `BinaryMachine` verifier `at13ScheduleVerifier` / `at13ScheduleLang` checking the complete
     combinatorial parameter schedule `3 ≤ t ∧ max 2 (8 * d) ≤ s ∧ 2 * w + 3 ≤ s` governing
     the `s^8` restriction averaging (`Lemma 3`, `Lemma 2`) and `§5(i)` narrow resolution width
     lower bounds (`at13ScheduleLang_spec`, `at13Schedule_in_BM_P`).
2. **Concrete Kernel `decide` Separations & Negative Controls (`Section 2`):**
   - Kernel-checked parameter instantiations (`s = 8`, `s = 16`, `M = 4` forty-power error slack
     `4 * 4^4 ≤ 4^5`), positive acceptance and boundary negative controls of `at13ScheduleLang`,
     and the `[AT13-E2]` `Claim 2` non-vacuity guard (`m = 2 < d = 3`).
3. **Unified `AT13_OP` (`§1–§5(i)`) & `BKT '14` Atlas + Isolated Peano Capstone (`Section 3`):**
   - `at13_op_headline_separations`: packages `Lemma 2` avoiding-pair existence, `Theorem 1`
     syntactic `T¹₂(α) + sWPHP(PV(α)) ⊬ HOP` vs. `BKT '14` `T²₂(α)`/`APC₂` provability, and
     `§5(i)` narrow DAG resolution & propositional `PLS` width lower bounds (`§5(ii)` excluded).
   - `at13_op_peano_free_master_atlas`: Peano-free unification of all three `AT13_OP` core modules,
     `BKT '14`, and the four-barrier fence `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`.
   - `at13_op_peano_consistent_grand_capstone`: the sole declaration across all four modules
     assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.AT13OPApproxCountingAtlas

open PNP.AT13OPFrameDecisionTreeCore
open PNP.AT13OPRestrictionAveraging
open PNP.AT13OPBoundedArithAndResWidth
open PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
  (bkt14_prop4_relT22_proves_hop bkt14_prop4_apc2_hop_via_dwphp)
open PNP.BKT14T12InjectiveWPHPAndWRAMSeparation
  (bkt14_thm8_t12_iwphp_unprovable_hop bkt14_thm10_pls_refutation)
open PNP.BKT14PV1SurjectivePV2StudentTeacherSep (bkt14_thm14_pv1_sphp_pv2_unprovable_hop)
open PNP.BKT14BoundedArithmeticHOPRandPLSAtlas
  (propositionalTrans PropositionalPLS bkt14_peano_free_master_atlas)
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn core_const core_fst core_snd)
open PNP.CuttingPlanesWordArith
  (encodeNatB decodeNatB decodeNatB_encodeNatB addNatB addNatB_spec ltNatB ltNatB_iff mulNatB
    mulNatB_spec core_fst_of core_snd_of core_notW core_addNatB_of core_ltNatB_of core_mulNatB_of)
open PNP.ClockedPratt75PrimalityRepair (core_andW inBM_P_of_corePolyTimeFn)

/-! ## Section 1: Constructive `BMPolyTimeFn` & `InBM_P` `AT13_OP` Schedule Verifier -/

/-- Exact arithmetic equivalence for negated little-endian binary comparison `ltNatB a b = false`. -/
theorem ltNatB_false_iff (a b : Word) :
    ltNatB a b = false ↔ decodeNatB b ≤ decodeNatB a := by
  cases h : ltNatB a b with
  | false =>
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_contra hlt
      have ht : ltNatB a b = true := (ltNatB_iff a b).mpr (Nat.lt_of_not_le hlt)
      rw [h] at ht
      cases ht
  | true =>
      have hl : decodeNatB a < decodeNatB b := (ltNatB_iff a b).mp h
      exact ⟨fun hc => Bool.noConfusion hc, fun hle => by omega⟩

/-- Canonical binary encoding of an `AT13_OP` combinatorial averaging and `§5(i)` resolution-width
parameter tuple `(t, d, s, w)` via self-delimiting `pairWord` cells. -/
def encodeAT13ScheduleB (t d s w : Nat) : Word :=
  pairWord (pairWord (encodeNatB t) (encodeNatB d)) (pairWord (encodeNatB s) (encodeNatB w))

/-- Binary-word verifier checking the complete `AT13_OP` `s^8` (`n = s^8, p = s^4, q = s`) and
`§5(i)` width parameter admissibility condition `3 ≤ t ∧ max 2 (8 * d) ≤ s ∧ 2 * w + 3 ≤ s`. -/
def at13ScheduleLang (u : Word) : Bool :=
  let td := fstWord u
  let sw := sndWord u
  let tW := fstWord td
  let dW := sndWord td
  let sW := fstWord sw
  let wW := sndWord sw
  !ltNatB tW (encodeNatB 3) &&
    !ltNatB sW (encodeNatB 2) &&
    !ltNatB sW (mulNatB (encodeNatB 8) dW) &&
    !ltNatB sW (addNatB (mulNatB (encodeNatB 2) wW) (encodeNatB 3))

/-- Single-bit clocked `BinaryMachine` word transducer `[at13ScheduleLang u]`. -/
def at13ScheduleVerifier (u : Word) : Word :=
  [at13ScheduleLang u]

/-- **Soundness & Completeness of the `AT13_OP` Schedule Verifier (`at13ScheduleLang_spec`):**
`at13ScheduleLang` accepts `encodeAT13ScheduleB t d s w` if and only if
`3 ≤ t ∧ max 2 (8 * d) ≤ s ∧ 2 * w + 3 ≤ s`. -/
theorem at13ScheduleLang_spec (t d s w : Nat) :
    at13ScheduleLang (encodeAT13ScheduleB t d s w) = true ↔
      3 ≤ t ∧ max 2 (8 * d) ≤ s ∧ 2 * w + 3 ≤ s := by
  dsimp only [at13ScheduleLang, encodeAT13ScheduleB]
  simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true']
  rw [ltNatB_false_iff, ltNatB_false_iff, ltNatB_false_iff, ltNatB_false_iff,
    (mulNatB_spec _ _).2.1, (addNatB_spec _ _).2.1, (mulNatB_spec _ _).2.1,
    decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
    decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]
  omega

/-- `at13ScheduleVerifier` is computable inside the pure functional fragment `CorePolyTimeFn`. -/
theorem core_at13ScheduleVerifier : CorePolyTimeFn at13ScheduleVerifier :=
  let ht : CorePolyTimeFn (fun u => fstWord (fstWord u)) := core_fst_of core_fst
  let hd : CorePolyTimeFn (fun u => sndWord (fstWord u)) := core_snd_of core_fst
  let hs : CorePolyTimeFn (fun u => fstWord (sndWord u)) := core_fst_of core_snd
  let hw : CorePolyTimeFn (fun u => sndWord (sndWord u)) := core_snd_of core_snd
  let hc3 := core_notW (core_ltNatB_of ht (core_const (encodeNatB 3)))
  let hc2 := core_notW (core_ltNatB_of hs (core_const (encodeNatB 2)))
  let hc8d := core_notW (core_ltNatB_of hs (core_mulNatB_of (core_const (encodeNatB 8)) hd))
  let hcw := core_notW
    (core_ltNatB_of hs (core_addNatB_of (core_mulNatB_of (core_const (encodeNatB 2)) hw)
      (core_const (encodeNatB 3))))
  (core_andW (core_andW (core_andW hc3 hc2) hc8d) hcw).of_eq fun _ => rfl

/-- **Clocked `BMPolyTimeFn` & `InBM_P` Realization of `at13ScheduleVerifier`:**
the `AT13_OP` parameter-admissibility check is realized by a physical clocked `BinaryMachine`
transducer (`BMPolyTimeFn`) and `at13ScheduleLang` belongs to `ClockedAlternationCore.InBM_P`. -/
theorem at13Schedule_in_BM_P :
    BMPolyTimeFn at13ScheduleVerifier ∧
      PNP.ClockedAlternationCore.InBM_P at13ScheduleLang :=
  ⟨(corePolyTimeFn_iff_bmPolyTimeFn at13ScheduleVerifier).mp core_at13ScheduleVerifier,
   inBM_P_of_corePolyTimeFn core_at13ScheduleVerifier⟩

/-! ## Section 2: Concrete Kernel `decide` Separations & Negative Controls -/

/-- **Concrete Kernel-Checked Separations & Negative Controls (`at13_concrete_kernel_verifications`):**
1. Exact kernel `decide` witness of the `s^8` schedule (`n = 8^8 = 16777216`), elementary Bernoulli
   slack `(8 + 4)^1 < 2 * 8^1` and `(16 + 4)^2 < 2 * 16^2`, and `M = 4` forty-power error guard
   `4 * 4^4 ≤ 4^5`;
2. Positive binary-word acceptance `at13ScheduleLang (encodeAT13ScheduleB 3 2 16 6) = true` paired
   with negative-control rejections violating `3 ≤ t` (`t = 2`), `8 * d ≤ s` (`s = 15`), and
   `2 * w + 3 ≤ s` (`w = 7`);
3. Direct instances of `eighthPowerSchedule_spec 1 8` and `fortyPowerSchedule_error_le 4`;
4. `[AT13-E2]` `Claim 2` guard failure witness (`m = 2 < d = 3`, `m - d = 0`). -/
theorem at13_concrete_kernel_verifications :
    (8 ^ 8 = 16777216 ∧ (8 + 4) ^ 1 < 2 * 8 ^ 1 ∧ (16 + 4) ^ 2 < 2 * 16 ^ 2 ∧
      4 * 4 ^ 4 ≤ 4 ^ 5) ∧
    (at13ScheduleLang (encodeAT13ScheduleB 3 2 16 6) = true ∧
      at13ScheduleLang (encodeAT13ScheduleB 2 2 16 6) = false ∧
      at13ScheduleLang (encodeAT13ScheduleB 3 2 15 6) = false ∧
      at13ScheduleLang (encodeAT13ScheduleB 3 2 16 7) = false) ∧
    (type_of% (eighthPowerSchedule_spec 1 8 (by decide))) ∧
    (type_of% (fortyPowerSchedule_error_le 4 (by decide))) ∧
    (type_of% @claim2_negctrl_d_ge_m) := by
  refine ⟨by decide, ⟨?_, ?_, ?_, ?_⟩, eighthPowerSchedule_spec 1 8 (by decide),
    fortyPowerSchedule_error_le 4 (by decide), claim2_negctrl_d_ge_m⟩
  · exact (at13ScheduleLang_spec 3 2 16 6).mpr (by omega)
  · exact Bool.eq_false_iff.mpr fun h => by
      have hp := (at13ScheduleLang_spec 2 2 16 6).mp h
      omega
  · exact Bool.eq_false_iff.mpr fun h => by
      have hp := (at13ScheduleLang_spec 3 2 15 6).mp h
      omega
  · exact Bool.eq_false_iff.mpr fun h => by
      have hp := (at13ScheduleLang_spec 3 2 16 7).mp h
      omega

/-! ## Section 3: Unified `AT13_OP` (`§1–§5(i)`) & `BKT '14` Atlas + Peano Capstone -/

/-- **Headline `AT13_OP` Separations (`§1–§5(i)`, excluding `§5(ii)`):**
1. **`Lemma 2` & `Lemma 3` Tree-Averaging Avoiding Pair:** for `t ≥ 3`, depth bound `d`, and
   `s ≥ max 2 (8 * d)`, every `t` clocked functions `f_fn : Fin t → RelPV1Func 1` compiling to
   depth `≤ d` `FrameDT (s^8)` trees admit a restriction `ρ ∈ R(s^8, s^4, s)` and target
   `v < t * t` avoided on all `u < t` and all compatible orders `ord`;
2. **`Theorem 1` (`T¹₂(α) + sWPHP(PV(α)) ⊬ HOP`) vs. `BKT '14` `T²₂(α)`/`APC₂`:** for every
   oracle-free term `tTerm` (`3 ≤ t(c)`) and clocked `g : RelPV1Func 2`,
   `IsEmpty (T12AlphaProof 2 [] [at13SWPHPDisjHOPForm tTerm tTerm g])`, contrasting with
   relativized `T²₂(α)` and `APC₂` provability of `HOP` (`bkt14_prop4_*`);
3. **`§5(i)` Narrow DAG Resolution & Propositional `PLS` Width Lower Bounds (`§5(ii)` excluded):**
   for `L = 8 * m`, `1 ≤ m`, `3 ≤ t`, `max 2 (8 * d) ≤ 2 ^ m`, and `2 * w + 3 ≤ 2 ^ m`, there
   exists `v < t * t` forcing `w < π.width` for every general `DAGResProof` and `w / 5 < P.treeDepth`
   for every `PropositionalPLS` witnessing `hopBinaryCNF L ++ A_v`. -/
theorem at13_op_headline_separations :
    (∀ {t d s : Nat}, 3 ≤ t → max 2 (8 * d) ≤ s →
      ∀ (f_fn : Fin t → PNP.RelativizedBoundedArithmetic.RelPV1Func 1),
        (∀ u : Fin t, (relPV1ToFrameDT (s ^ 8) (f_fn u) (fun _ => u.val)).depth ≤ d) →
        ∃ (ρ : OrderRestr (s ^ 8) (s ^ 4) s) (v : Nat), v < t * t ∧
          ∀ (u : Fin t) (ord : TotalOrderList (s ^ 8)), ρ.CompatibleOrder ord →
            PNP.RelativizedBoundedArithmetic.evalRelPV1
              (PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore.encodeTwoOracle
                (stdTwoOracle (s ^ 8) ord))
              (f_fn u) (fun _ => u.val) ≠ v) ∧
    ((∀ (tTerm : PNP.RelativizedBoundedArithmetic.RelPV1Term 1),
        (∀ α β c, PNP.RelativizedBoundedArithmetic.evalRelTerm α (fun _ => c) tTerm =
          PNP.RelativizedBoundedArithmetic.evalRelTerm β (fun _ => c) tTerm) →
        (∀ c, 1 ≤ c → 3 ≤
          PNP.RelativizedBoundedArithmetic.evalRelTerm (fun _ => 0) (fun _ => c) tTerm) →
        ∀ (g : PNP.RelativizedBoundedArithmetic.RelPV1Func 2),
          IsEmpty (PNP.RelativizedBoundedArithmetic.T12AlphaProof 2 []
            [at13SWPHPDisjHOPForm tTerm tTerm g])) ∧
      (type_of% @bkt14_prop4_relT22_proves_hop) ∧
      (type_of% @bkt14_prop4_apc2_hop_via_dwphp)) ∧
    ((∀ {m t d w : Nat}, 1 ≤ m → 3 ≤ t → max 2 (8 * d) ≤ 2 ^ m → 2 * w + 3 ≤ 2 ^ m →
        ∀ (f_fn : Fin t → PNP.RelativizedBoundedArithmetic.RelPV1Func 1),
          (∀ u : Fin t,
            (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val)).depth ≤ d) →
          ∃ v : Nat, v < t * t ∧
            let L := 8 * m
            let Ts_bool := (List.finRange t).map fun u =>
              frameDTToBoolDT L v (relPV1ToFrameDT (2 ^ L) (f_fn u) (fun _ => u.val))
            ∀ π : PNP.DAGResolutionWidthSize.DAGResProof (hopBinaryCNF L ++ propositionalTrans Ts_bool),
              w < π.width) ∧
      (∀ {m t d w : Nat}, 1 ≤ m → 3 ≤ t → max 2 (8 * d) ≤ 2 ^ m → 2 * w + 3 ≤ 2 ^ m →
        ∀ (f_fn : Fin t → PNP.RelativizedBoundedArithmetic.RelPV1Func 1),
          (∀ u : Fin t,
            (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val)).depth ≤ d) →
          ∃ v : Nat, v < t * t ∧
            let L := 8 * m
            let Ts_bool := (List.finRange t).map fun u =>
              frameDTToBoolDT L v (relPV1ToFrameDT (2 ^ L) (f_fn u) (fun _ => u.val))
            ∀ P : PropositionalPLS (N L) (hopBinaryBoolDTs L ++ Ts_bool),
              w / 5 < P.treeDepth)) :=
  ⟨fun ht hs f_fn hdepth => at13_lem2_avoiding_pair_exists ht hs f_fn hdepth,
   ⟨at13_thm1_t12_swphp_unprovable_hop,
    @bkt14_prop4_relT22_proves_hop,
    @bkt14_prop4_apc2_hop_via_dwphp⟩,
   ⟨fun hm ht hs hw f_fn hdepth =>
      at13_sec5i_no_narrow_dagRes_of_propositional_swphp hm ht hs hw f_fn hdepth,
    fun hm ht hs hw f_fn hdepth =>
      at13_sec5i_no_small_width_propositional_pls hm ht hs hw f_fn hdepth⟩⟩

/-- **Complete Peano-Free `AT13_OP` (`§1–§5(i)`, excluding `§5(ii)`) Master Atlas:**
unites the constructive `BMPolyTimeFn` / `InBM_P` schedule verifier (`Section 1`), kernel checks
(`Section 2`), all core theorems across `AT13OPFrameDecisionTreeCore`,
`AT13OPRestrictionAveraging`, and `AT13OPBoundedArithAndResWidth` (total orders, `FrameDT`,
`Claims 1–2` + negative control, `Lemma 3`, `Lemma 2`, `Lemma 1`, `BlockSuffixState`, `Theorem 1`,
`§5(i)` narrow DAG resolution & `PLS` width lower bounds), the full `BKT '14` master atlas
(`bkt14_peano_free_master_atlas`), and the Peano-free four-barrier fence
(`UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`). -/
theorem at13_op_peano_free_master_atlas :
    -- Sections 1 & 2 (Constructive `InBM_P` schedule verifier & kernel verifications):
    (type_of% @at13Schedule_in_BM_P) ∧
    (type_of% @at13_concrete_kernel_verifications) ∧
    (type_of% @at13_op_headline_separations) ∧
    -- Module 1 (`AT13OPFrameDecisionTreeCore`):
    (type_of% @stdTwoOracle_isTotalOrderOn) ∧
    (type_of% @stdTwoOracle_no_hopWitness_of_ne_min) ∧
    (type_of% @allOrderRestr_spec) ∧
    (type_of% @allOrderRestr_nonempty) ∧
    (type_of% @relPV1ToFrameDT_valid) ∧
    (type_of% @relPV1ToFrameDT_depth_le) ∧
    (type_of% @relPV1ToFrameDT_surviving_leaf) ∧
    -- Module 2 (`AT13OPRestrictionAveraging`):
    (type_of% @claim1_counting_bound) ∧
    (type_of% @claim2_counting_bound) ∧
    (type_of% @claim2_negctrl_d_ge_m) ∧
    (type_of% @elementary_bernoulli_bound) ∧
    (type_of% @eighthPowerSchedule_spec) ∧
    (type_of% @fortyPowerSchedule_error_le) ∧
    (type_of% @at13_lem3_tree_averaging) ∧
    (type_of% @at13_lem3_root_strict_lt_two) ∧
    (type_of% @at13_lem2_avoiding_pair_exists) ∧
    -- Module 3 (`AT13OPBoundedArithAndResWidth`, `§4–§5(i)`, excluding `§5(ii)`):
    (type_of% @hopBodySwapped_isRelSigma0b) ∧
    (type_of% @relSat_hopBodySwapped_false_of_stdTwoOracle) ∧
    (type_of% @at13SWPHPDisjHOPForm_isRelSigma1b) ∧
    (type_of% @at13_lem1_swphp_amplification) ∧
    (type_of% @at13_t12_witnessing_pls) ∧
    (type_of% @blockSuffix_define_query) ∧
    (type_of% @blockSuffix_compress) ∧
    (type_of% @at13_block_pls_local_opt) ∧
    (type_of% @at13_thm1_t12_swphp_unprovable_hop) ∧
    (type_of% @propositionalTrans_hopBinaryBoolDTs) ∧
    (type_of% @at13_sec5i_no_narrow_dagRes_of_propositional_swphp) ∧
    (type_of% @at13_sec5i_no_small_width_propositional_pls) ∧
    (type_of% @at13_sec5i_dedup_size_bridge) ∧
    -- BKT '14 Comparison (`§2–§5`) & Peano-free four-barrier fence:
    (type_of% @bkt14_thm8_t12_iwphp_unprovable_hop) ∧
    (type_of% @bkt14_thm10_pls_refutation) ∧
    (type_of% @bkt14_thm14_pv1_sphp_pv2_unprovable_hop) ∧
    (type_of% @bkt14_peano_free_master_atlas) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨at13Schedule_in_BM_P,
   at13_concrete_kernel_verifications,
   at13_op_headline_separations,
   @stdTwoOracle_isTotalOrderOn,
   @stdTwoOracle_no_hopWitness_of_ne_min,
   @allOrderRestr_spec,
   @allOrderRestr_nonempty,
   @relPV1ToFrameDT_valid,
   @relPV1ToFrameDT_depth_le,
   @relPV1ToFrameDT_surviving_leaf,
   @claim1_counting_bound,
   @claim2_counting_bound,
   @claim2_negctrl_d_ge_m,
   @elementary_bernoulli_bound,
   @eighthPowerSchedule_spec,
   @fortyPowerSchedule_error_le,
   @at13_lem3_tree_averaging,
   @at13_lem3_root_strict_lt_two,
   @at13_lem2_avoiding_pair_exists,
   hopBodySwapped_isRelSigma0b,
   @relSat_hopBodySwapped_false_of_stdTwoOracle,
   @at13SWPHPDisjHOPForm_isRelSigma1b,
   at13_lem1_swphp_amplification,
   @at13_t12_witnessing_pls,
   @blockSuffix_define_query,
   @blockSuffix_compress,
   @at13_block_pls_local_opt,
   @at13_thm1_t12_swphp_unprovable_hop,
   @propositionalTrans_hopBinaryBoolDTs,
   @at13_sec5i_no_narrow_dagRes_of_propositional_swphp,
   @at13_sec5i_no_small_width_propositional_pls,
   @at13_sec5i_dedup_size_bridge,
   @bkt14_thm8_t12_iwphp_unprovable_hop,
   @bkt14_thm10_pls_refutation,
   @bkt14_thm14_pv1_sphp_pv2_unprovable_hop,
   @bkt14_peano_free_master_atlas,
   @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone
(`at13_op_peano_consistent_grand_capstone`):**
the **sole** declaration across all four `AT13_OP` modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`at13_op_peano_free_master_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, while keeping `§5(ii)` and
unrelativized `P` versus `NP` completely neutral. -/
theorem at13_op_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @at13_op_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨at13_op_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.AT13OPApproxCountingAtlas
