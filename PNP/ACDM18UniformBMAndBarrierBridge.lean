/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACDM18ExplicitPHFCharLeqPITTheorem
import PNP.ACDM18UniformBMWordArithCore

/-!
# Uniform `BinaryMachine` Realizations of `Theorem 1` (`ℚ`, `ℚ(i)`) and `Theorem 2` (`ZMod p`)

This module connects the algebraic **ACDM '18** PIT theorems from
V. Arvind, Abhranil Chatterjee, Rajit Datta, and Partha Mukhopadhyay,
*Beating Brute Force for Polynomial Identity Testing of General Depth-3 Circuits*,
ECCC `TR18-111` (`https://eccc.weizmann.ac.il/report/2018/111/`, `2018-06-04`; earlier arXiv
preprint *A Note on Polynomial Identity Testing for Depth-3 Circuits*, arXiv:1805.06692,
`https://doi.org/10.48550/arXiv.1805.06692`),
using the bit-length bounded codecs and FPT `StackBlock` compiler from
`PNP.ACDM18UniformBMWordArithCore`, with uniform clocked `BinaryMachine` classes
(`BMDecidableInP`, `ClockedAlternationCore.InBM_P`, and FPT `BinaryMachine.Program` clocks):

**Theorem 1 Uniform `BinaryMachine` Realizations over `ℚ` and `ℚ(i)` (`Section 1`):**
- Self-delimiting codecs (`encodeDepth3RatW`, `encodeDepth3GaussRatW`) and additive `2^d * poly`
  unreduced scalar bit-length bounds: the word-level Ryser evaluator `ryserCircuitEvalW` computes
  `ryserCircuitEvalOnes` exactly while every intermediate magnitude grows linearly in the input
  length and polynomially in `s, n, d` times `2 ^ d` (`ryserCircuitEvalW_spec`), giving
  `BMDecidableInP ∧ InBM_P` on `d ≤ c * Nat.log2 (n + 2)` and `2^{O(d)} * poly` FPT clocks.

**Theorem 2 Uniform `BinaryMachine` Realization over Fixed `ZMod p` (`Section 2`):**
- Choice-free `bitmaskSymmHomogNCABP`, `WordRingModel (ZMod p)` (`zmodWordModel`, `zmodWordCore`),
  and word-level diagonal Raz–Shpilka (`rsDiagHomogPITW`), proving `BMDecidableInP ∧ InBM_P` on
  `d ≤ c * Nat.log2 (n + 2)` and `2^{O(d)} * poly` FPT clocks for `d < p`
  (`acdm18_thm2_zmod_in_BM_P_and_fpt`), together with the word-level unary/range/`ZMod p`
  combinators consumed by `PNP.ACDM18PITBarrierAtlas`.
-/

set_option autoImplicit false

namespace PNP.ACDM18UniformBMAndBarrierBridge

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (Word pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
    sndWord_pairWord unpairWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge
  (BMDecidableInP BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_comp core_pair core_append core_eq core_ite core_iteBool
    core_fst core_snd core_headBit core_consBit
    core_loopBits_bounded core_unaryLenMul)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
    core_notW core_orW core_xorW core_out_bound core_revW_of
    encodeNatB decodeNatB decodeNatB_nil decodeNatB_cons decodeNatB_encodeNatB
    isCanonNatB isCanonNatB_encodeNatB eq_of_isCanonNatB_decode_eq
    core_isCanonNatB_of addNatB addNatB_spec core_addNatB_of subNatB subNatB_spec core_subNatB_of
    ltNatB ltNatB_iff core_ltNatB_of mulNatB mulNatB_spec core_mulNatB_of
    trimZerosW trimZerosW_spec core_trimZerosW_of
    encodeIntB decodeIntB isCanonIntB core_isCanonIntB_of encodeIntB_spec encodeIntB_inj
    mkIntB mkIntB_spec negIntB negIntB_eq core_negIntB_of
    addIntB addIntB_eq core_addIntB_of subIntB subIntB_eq core_subIntB_of
    mulIntB mulIntB_eq core_mulIntB_of)
open PNP.DAGResolutionWordCore
  (encodePairList decodePairList decodePairList_encode decodePairList_sound encodePairList_length_le
    length_le_encodePairList core_isPairList_of core_unpair_isSome_of)
open PNP.BinarySATToCanonicalCNF
  (pairListStateFoldl pairListStateFoldl_encode pairListStateFoldl_congr core_pairListStateFoldl
    pairListReverseW pairListReverseW_encode pairListReverseW_length_le core_pairListReverseW_of
    pairListConcatW pairListConcatW_encode pairListConcatW_length_le core_pairListConcatW_of)
open PNP.BinaryRatPolyWordCore
  (sa_pairWord_fst_snd_eq encodeNatB_length_le_log2 encodeIntB_length_le_log2
    isCanonRatB core_isCanonRatB_of encodeRatB decodeRatB isCanonRatB_encodeRatB
    decodeRatB_encodeRatB decodeRatB_den_pos eqRatB core_eqRatB_of eqRatB_iff
    negRatB core_negRatB_of negRatB_spec mulRatB core_mulRatB_of mulRatB_spec
    addRatB core_addRatB_of addRatB_spec
    pairListMap2W pairListMap2W_encode core_pairListMap2W_of
    pairListAllW pairListAllW_encode core_pairListAllW_of)
open PNP.ImpagliazzoFiveWorldsCore
  (core_boundedIndexFold unaryLe unaryLe_eq core_unaryLe core_unaryId core_dropUnary core_log2)
open PNP.ClockedPratt75PrimalityRepair
  (modStepW modNatB modPowStepW modPowNatB core_andW inBM_P_of_corePolyTimeFn)
open PNP.ClockedAlternationCore
  (bmEvaluate bmEvaluate_eq_evaluate bmEvaluate_mono_fuel InBM_P
    StackBlock SBState SB sbUpd sbUpd_eq_self sbUpd_override sbUpd_self sbUpd_ne sbUpd_ne'
    sb_weaken sb_nop sb_ret sb_push sb_seq1 sb_seq3_0 sb_seq3_1 sb_seq3_2
    sb_ifPop_empty sb_ifPop_false sb_ifPop_true sb_loop_exit sb_loop_step
    sbSeq1 sbSeq3 sbIfPop sbRet sbClear sb_clear sbRevInto sb_revInto
    sbCopyWord sb_copyWord sbPushLenOnes sb_pushLenOnes sbPackPair sb_packPair
    sbUnaryMul sb_unaryMul sbUnaryScaleConst sb_unaryScaleConst sbUnaryPowConst sb_unaryPowConst
    sbSimBM sb_simBM mkFin_ne compileStackProgram compileStackProgram_eval)
open PNP.AlgebraicNaturalProofsCore
  (LinearForm Depth3ProdGate Depth3SPS blockInnerProdPoly homogeneous_depth3_exp_lower_bound)
open PNP.NonCommutativeFormulaAndABP (HomogNCABP)
open PNP.RazShpilkaDeterministicNCPIT
  (razShpilkaZeroTest raz_shpilka_ncabp_zero_iff raz_shpilka_opCount_bound)
open PNP.ACDM18ScaledHadamardRyserCore
  (HomogDepth3Gate HomogDepth3SPS linearFormToHomog padDepth3Homog padDepth3Homog_size
    padDepth3Homog_isZero_iff ryserGateEvalOnes ryserCircuitEvalOnes ryserCircuitEvalOnes_eq GaussRat
    acdm18Thm1RatPIT acdm18_thm1_rat_pit acdm18Thm1GaussRatPIT acdm18_thm1_gaussRat_pit
    acdm18Thm1OpCount acdm18Thm1_opCount_bound depth3ToAlgCircuit depth3ToAlgCircuit_toMvPoly
    depth3ToAlgCircuit_isZeroPoly_iff)
open PNP.ACDM18Depth3NonCommABPPIT
  (symmHomogNCABP symmHomogNCABP_evalFormal ryserSingleBlock ryserSingleBlock_evalFormal
    castWidth evalFormal_castWidth acdm18Thm2PIT acdm18Thm2PITCounted
    acdm18_thm2_finiteField_pit acdm18_thm2_opCount_gamma3 acdm18_remark4_multilinear_any_char
    acdm18_prop1_depth3_char_gt_d_iff_ncZero)
open PNP.ACDM18ExplicitPHFCharLeqPITTheorem
  (decodeComp decodeComp_ge_one decodeComp_sum allPosComps allPosComps_spec allPosComps_length_le
    chooseLists chooseLists_length chooseLists_elem_prop listRankMap listRankMap_injOn
    fksPrimeLogBound fksPrimeMax fksPrimePHF fksPrimePHF_length_le fksPrimePHF_is_injective
    typePartList mem_typePartList typePartList_nodup blockHadamardLF
    liftTypeCircuit phfBucketGate phfBucketCircuit phfFilteredCircuit
    phfFilteredCircuit_isMultilinear phfFilteredCircuit_toMvPoly_eq_zero_of_zero
    acdm18_claim2_phf_iff_zero acdm18Thm3PIT acdm18Thm3PITCounted acdm18_thm3_smallChar_pit
    acdm18Thm3OpBound acdm18_thm3_opCount_bound
    acdm18_e1_gf2_buggy_counterexample acdm18_e2_iterated_hadamard_degree_counterexample)
open PNP.ACDM18UniformBMWordArithCore

/-! ## Section 1: Uniform `BinaryMachine` Realization of `Theorem 1` (`ℚ` & `ℚ(i)`) -/

private theorem mem_encodePairList_length_le :
    ∀ {xs : List Word} {x : Word}, x ∈ xs → x.length ≤ (encodePairList xs).length
  | _ :: _, x, hx => by
      rcases List.mem_cons.mp hx with rfl | h
      · rw [encodePairList, pairWord_length]; omega
      · have ih := mem_encodePairList_length_le h
        rw [encodePairList, pairWord_length]; omega

private theorem list_getD_append_left {α : Type} (a b : List α) (i : Nat) (d₀ : α) (h : i < a.length) :
    (a ++ b).getD i d₀ = a.getD i d₀ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem list_getD_append_right {α : Type} (a b : List α) (i : Nat) (d₀ : α) (h : a.length ≤ i) :
    (a ++ b).getD i d₀ = b.getD (i - a.length) d₀ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem homogLFRel_padLF {R : Type} [CommRing R] (M : WordRingModel R)
    {isExt : Word → Bool} {decExt : Word → R} {conv : Word → Word} {B : Nat}
    (hConv : ∀ {c : Word}, isExt c = true → c.length ≤ B →
      M.isCanon (conv c) = true ∧ M.decode (conv c) = decExt c ∧ M.magLen (conv c) ≤ 2 * B)
    {n : Nat} {lfW : Word} (hlf : isValidLFW isExt lfW (List.replicate n true) = true)
    (hlen : lfW.length ≤ B) :
    HomogLFRel M (2 * B) (padLFW (pairWord (conv (fstWord lfW))
      (pairListMap2W (fun cW _ => conv cW) (sndWord lfW) [])))
      (linearFormToHomog (decodeLF decExt n lfW)) := by
  have h1 := hlf; dsimp only [isValidLFW] at h1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rcases h1 with ⟨⟨⟨⟨_, hcExt⟩, hall⟩, hlt⟩, hge⟩
  rw [pairListAllW_iff] at hall; rcases hall with ⟨cs, hcsEq, hcsAll⟩
  have hcsLen : cs.length = n := by
    rw [hcsEq] at hlt hge
    have hm1 : ¬ n + 1 ≤ cs.length := by
      have hn1 : List.replicate (n + 1) true = true :: List.replicate n true := rfl
      intro h; rw [← hn1, (unaryTailSubW_isEmpty_iff (n + 1) cs).mpr h] at hlt; cases hlt
    have hm2 := (unaryTailSubW_isEmpty_iff n cs).mp (by simpa using hge)
    omega
  refine ⟨cs.map conv ++ [conv (fstWord lfW)], ?_, by simp [hcsLen], fun i => ?_⟩
  · dsimp only [padLFW]; rw [fstWord_pairWord, sndWord_pairWord, hcsEq, pairListMap2W_encode]
    exact (pairListConcatW_encode (cs.map fun c => conv c) [conv (fstWord lfW)]).symm ▸ rfl
  · have hfLen : (fstWord lfW).length ≤ B := le_trans (fstWord_length_le _) hlen
    have hsLen : (sndWord lfW).length ≤ B := le_trans (sndWord_length_le _) hlen
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h0 := hConv hcExt hfLen
      simp only [linearFormToHomog, Fin.snoc_last, Fin.val_last, decodeLF]
      rw [list_getD_append_right _ _ _ _ (by simp [hcsLen]), show n - (cs.map conv).length = 0 by simp [hcsLen]]
      exact h0
    · have hj := j.isLt
      have hcMem : cs.getD j.val [] ∈ cs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact List.getElem_mem (by omega)
      have hcL : (cs.getD j.val []).length ≤ B :=
        le_trans (mem_encodePairList_length_le hcMem) (hcsEq ▸ hsLen)
      have h0 := hConv (hcsAll _ hcMem) hcL
      simp only [linearFormToHomog, Fin.snoc_castSucc, Fin.val_castSucc, decodeLF]
      rw [list_getD_append_left _ _ _ _ (by simp [hcsLen, hj])]
      have hmap : (cs.map conv).getD j.val [] = conv (cs.getD j.val []) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : j.val < cs.length), Option.map_some, Option.getD_some,
          Option.getD_some]
      rw [hcsEq, decodePairList_encode, Option.getD_some, hmap]; exact h0

/-- Padding and mapping a valid `Depth3SPS` encoding produces a `HomogGatesRel` matching
`padDepth3Homog` with scalar magnitude bit-length bounded by `max (2 * B) 5`. -/
theorem padGatesW_rel {R : Type} [CommRing R] (M : WordRingModel R)
    {isExt : Word → Bool} {decExt : Word → R} {conv : Word → Word} {B : Nat}
    (hConv : ∀ {c : Word}, isExt c = true → c.length ≤ B →
      M.isCanon (conv c) = true ∧ M.decode (conv c) = decExt c ∧ M.magLen (conv c) ≤ 2 * B)
    {w : Word} (hv : isValidDepth3W isExt w = true) (hwB : w.length ≤ B) :
    HomogGatesRel M (max (2 * B) 5)
      (padGatesW M.zeroW M.oneW (fstWord w) (fstWord (sndWord w))
        (mapRawGatesW conv (sndWord (sndWord w))))
      (padDepth3Homog (decodeDepth3 decExt w).2.1 (fstWord w).length) := by
  have hv1 := hv; dsimp only [isValidDepth3W] at hv1; simp only [Bool.and_eq_true] at hv1
  rcases hv1 with ⟨⟨⟨⟨_, hdAll⟩, _⟩, hnAll⟩, hgs⟩
  have hdEq : fstWord w = List.replicate (fstWord w).length true := (isAllTrueW_iff _).mp hdAll
  have hnEq : fstWord (sndWord w) = List.replicate (fstWord (sndWord w)).length true := (isAllTrueW_iff _).mp hnAll
  rw [pairListAllW_iff] at hgs; rcases hgs with ⟨gs, hgsEq, hgsAll⟩
  let d := (fstWord w).length; let n := (fstWord (sndWord w)).length
  have hgsLen : (encodePairList gs).length ≤ B :=
    hgsEq ▸ le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) hwB)
  let rawG : Word → Word := fun gW => pairWord (conv (fstWord gW))
    (pairListMap2W (fun lfW _ => pairWord (conv (fstWord lfW))
      (pairListMap2W (fun cW _ => conv cW) (sndWord lfW) [])) (sndWord gW) [])
  let padG : Word → Word := fun gW => padGateW M.zeroW M.oneW (fstWord w) (fstWord (sndWord w)) (rawG gW)
  refine ⟨gs.map padG, ?_, ?_⟩
  · dsimp only [padGatesW, mapRawGatesW]; rw [hgsEq, pairListMap2W_encode, pairListMap2W_encode]
    simp only [fstWord_pairWord, sndWord_pairWord, List.map_map]; rfl
  · dsimp only [HomogGatesRel, padDepth3Homog, decodeDepth3]
    rw [hgsEq, decodePairList_encode, Option.getD_some, List.map_map]
    refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi1 _ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
    let gW := gs[i]'(by simpa using hi1)
    have hgMem : gW ∈ gs := List.getElem_mem _
    have hgLen : gW.length ≤ B := le_trans (mem_encodePairList_length_le hgMem) hgsLen
    have hgV := hgsAll gW hgMem
    have hgV' := hgV; dsimp only [isValidGateW] at hgV'; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgV'
    rcases hgV' with ⟨⟨⟨_, hcg⟩, hlt⟩, hlfs⟩
    rw [sndWord_pairWord] at hlfs; rw [pairListAllW_iff] at hlfs; rcases hlfs with ⟨lfs, hlfsEq, hlfsAll⟩
    have hlfsLen : lfs.length ≤ d := by
      rw [fstWord_pairWord, hdEq, hlfsEq] at hlt
      by_contra hnot
      rw [show true :: List.replicate d true = List.replicate (d + 1) true from rfl,
        (unaryTailSubW_isEmpty_iff (d + 1) lfs).mpr (by omega)] at hlt
      cases hlt
    have hc0 := hConv hcg (le_trans (fstWord_length_le _) hgLen)
    have hlfsB : (encodePairList lfs).length ≤ B := hlfsEq ▸ le_trans (sndWord_length_le _) hgLen
    have honeRel : HomogLFRel M (max (2 * B) 5) (padOneVecW M.zeroW M.oneW (fstWord (sndWord w)))
        (fun k : Fin (n + 1) => if k = Fin.last n then (1 : R) else 0) := by
      refine ⟨List.replicate n M.zeroW ++ [M.oneW], ?_, by simp, fun k => ?_⟩
      · dsimp only [padOneVecW]; rw [hnEq, pairListReplicateW_encode]
        exact (pairListConcatW_encode (List.replicate n M.zeroW) [M.oneW]).symm ▸ rfl
      · refine Fin.lastCases ?_ (fun j => ?_) k
        · simp only [Fin.val_last, ↓reduceIte]
          rw [list_getD_append_right _ _ _ _ (by simp), show n - (List.replicate n M.zeroW).length = 0 by simp]
          exact ⟨M.one_spec.1, M.one_spec.2.1, le_trans M.one_spec.2.2 (le_max_right _ _)⟩
        · simp only [Fin.val_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
          rw [list_getD_append_left _ _ _ _ (by simp [j.isLt])]
          have hg0 : (List.replicate n M.zeroW).getD j.val [] = M.zeroW := by
            simp [List.getD_eq_getElem?_getD, j.isLt]
          rw [hg0]; exact ⟨M.zero_spec.1, M.zero_spec.2.1, le_trans M.zero_spec.2.2 (le_max_right _ _)⟩
    let lfEnc := lfs.map fun lfW => padLFW (pairWord (conv (fstWord lfW))
      (pairListMap2W (fun cW _ => conv cW) (sndWord lfW) []))
    have hrawFst : fstWord (rawG gW) = conv (fstWord gW) := by
      dsimp only [rawG]; rw [fstWord_pairWord]
    have hrawSnd : sndWord (rawG gW) = encodePairList (lfs.map fun lfW =>
        pairWord (conv (fstWord lfW)) (pairListMap2W (fun cW _ => conv cW) (sndWord lfW) [])) := by
      dsimp only [rawG]; rw [sndWord_pairWord, hlfsEq, pairListMap2W_encode]
    refine ⟨by dsimp only [padG, padGateW]; rw [fstWord_pairWord, hrawFst]; exact hc0.1,
      by dsimp only [padG, padGateW, decodeGate]; rw [fstWord_pairWord, hrawFst]; exact hc0.2.1,
      by dsimp only [padG, padGateW]; rw [fstWord_pairWord, hrawFst]; exact le_trans hc0.2.2 (le_max_left _ _),
      lfEnc ++ List.replicate (d - lfs.length) (padOneVecW M.zeroW M.oneW (fstWord (sndWord w))),
      ?_, by simp [lfEnc, d]; omega, fun t => ?_⟩
    · dsimp only [padG, padGateW]
      rw [sndWord_pairWord, hrawSnd, pairListMap2W_encode, hdEq, unaryTailSubW_encode, List.length_map,
        pairListReplicateW_encode, pairListConcatW_encode]
      simp only [lfEnc, d, List.map_map]; rfl
    · have hlfs_len : (decodeGate decExt n gW).factors.length = lfs.length := by
        simp [decodeGate, hlfsEq, decodePairList_encode]
      dsimp only [padDepth3Homog]
      split_ifs with htf
      · have ht : t.val < lfs.length := by rw [← hlfs_len]; exact htf
        have hfac : (decodeGate decExt (fstWord (sndWord w)).length (gs[i]'(by simpa using hi1))).factors[t.val]'htf =
            decodeLF decExt n lfs[t.val] := by
          change (decodeGate decExt n gW).factors[t.val]'(hlfs_len ▸ ht) = decodeLF decExt n lfs[t.val]
          simp only [decodeGate, hlfsEq, decodePairList_encode, Option.getD_some, List.getElem_map]
        rw [hfac, list_getD_append_left _ _ _ _ (by simp [lfEnc, ht])]
        have hget : lfEnc.getD t.val [] = padLFW (pairWord (conv (fstWord lfs[t.val]))
            (pairListMap2W (fun cW _ => conv cW) (sndWord lfs[t.val]) [])) := by
          dsimp only [lfEnc]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht,
            Option.map_some, Option.getD_some]
        rw [hget]
        rcases homogLFRel_padLF M hConv (hnEq ▸ hlfsAll _ (List.getElem_mem ht))
          (le_trans (mem_encodePairList_length_le (List.getElem_mem ht)) hlfsB) with ⟨cs, hcsEq, hcsL, hcsS⟩
        exact ⟨cs, hcsEq, hcsL, fun k =>
          let hk := hcsS k; ⟨hk.1, hk.2.1, le_trans hk.2.2 (le_max_left _ _)⟩⟩
      · have ht : ¬ t.val < lfs.length := by rwa [← hlfs_len]
        rw [list_getD_append_right _ _ _ _ (by simp [lfEnc]; omega)]
        have hidx : t.val - lfEnc.length < d - lfs.length := by simp [lfEnc]; omega
        have hg : (List.replicate (d - lfs.length) (padOneVecW M.zeroW M.oneW (fstWord (sndWord w)))).getD
            (t.val - lfEnc.length) [] = padOneVecW M.zeroW M.oneW (fstWord (sndWord w)) := by
          simp [List.getD_eq_getElem?_getD, hidx]
        rw [hg]; exact honeRel

private theorem foldl_cond_sAdd_spec {α R : Type} [CommRing R] (M : WordRingModel R)
    (l : List α) (cond : α → Bool) (termW : α → Word) (termR : α → R) (D : Nat)
    (hterm : ∀ a ∈ l, cond a = true →
      M.isCanon (termW a) = true ∧ M.decode (termW a) = termR a ∧ M.magLen (termW a) ≤ D) :
    ∀ acc : Word, M.isCanon acc = true →
      let res := l.foldl (fun st a => if cond a then M.sAdd st (termW a) else st) acc
      M.isCanon res = true ∧
      M.decode res = M.decode acc + (l.map fun a => if cond a then termR a else 0).sum ∧
      M.magLen res ≤ M.magLen acc + l.length * (D + 5) := by
  induction l with
  | nil => intro acc hc; simp [hc]
  | cons a tl ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
      have ih' := ih fun x hx hc => hterm x (List.mem_cons_of_mem a hx) hc
      cases hc : cond a
      · obtain ⟨hc1, hd1, hm1⟩ := ih' acc hacc
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hd1 hm1 ⊢
        exact ⟨hc1, hd1, le_trans hm1 (by rw [Nat.add_mul, one_mul]; omega)⟩
      · have hta := hterm a List.mem_cons_self hc
        have hsa := M.add_spec hacc hta.1
        have hstC : M.isCanon (M.sAdd acc (termW a)) = true := by
          simpa [WordRingModel.sAdd, hacc, hta.1] using hsa.1
        obtain ⟨hc1, hd1, hm1⟩ := ih' (M.sAdd acc (termW a)) hstC
        refine ⟨hc1, ?_, ?_⟩
        · simp only [↓reduceIte] at hd1 ⊢
          have hdec : M.decode (M.sAdd acc (termW a)) = M.decode acc + termR a := by
            simp [WordRingModel.sAdd, hacc, hta.1, hsa.2.1, hta.2.1]
          rw [hd1, hdec, add_assoc]
        · simp only [↓reduceIte] at hm1 ⊢
          have hml : M.magLen (M.sAdd acc (termW a)) ≤ M.magLen acc + D + 5 := by
            have := (M.sOps_raw acc (termW a)).2.1.2; omega
          have hmul : (tl.length + 1) * (D + 5) = D + 5 + tl.length * (D + 5) := by ring
          omega

private theorem foldl_sMul_spec {α R : Type} [CommRing R] (M : WordRingModel R)
    (l : List α) (termW : α → Word) (termR : α → R) (D : Nat)
    (hterm : ∀ a ∈ l, M.isCanon (termW a) = true ∧ M.decode (termW a) = termR a ∧
      M.magLen (termW a) ≤ D) :
    ∀ acc : Word, M.isCanon acc = true →
      let res := l.foldl (fun st a => M.sMul st (termW a)) acc
      M.isCanon res = true ∧ M.decode res = M.decode acc * (l.map termR).prod ∧
      M.magLen res ≤ M.magLen acc + l.length * (D + 5) := by
  induction l with
  | nil => intro acc hc; simp [hc]
  | cons a tl ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, List.length_cons]
      have hta := hterm a List.mem_cons_self
      have hsm := M.mul_spec hacc hta.1
      have hstC : M.isCanon (M.sMul acc (termW a)) = true := by
        simpa [WordRingModel.sMul, hacc, hta.1] using hsm.1
      obtain ⟨hc1, hd1, hm1⟩ := ih (fun x hx => hterm x (List.mem_cons_of_mem a hx))
        (M.sMul acc (termW a)) hstC
      refine ⟨hc1, ?_, ?_⟩
      · have hdec : M.decode (M.sMul acc (termW a)) = M.decode acc * termR a := by
          simp [WordRingModel.sMul, hacc, hta.1, hsm.2.1, hta.2.1]
        rw [hd1, hdec, mul_assoc]
      · have hml : M.magLen (M.sMul acc (termW a)) ≤ M.magLen acc + D + 5 := by
          have := (M.sOps_raw acc (termW a)).2.2.2; omega
        have hmul : (tl.length + 1) * (D + 5) = D + 5 + tl.length * (D + 5) := by ring
        omega

private theorem list_zipIdx_sum_eq_fin {α R : Type} [AddCommMonoid R]
    (l : List α) {m : Nat} (hl : l.length = m) (g : Nat → R) :
    (l.zipIdx.map fun p => g p.2).sum = ∑ i : Fin m, g i.val := by
  have hmap : l.zipIdx.map (fun p => g p.2) = List.ofFn (fun i : Fin m => g i.val) := by
    refine List.ext_getElem (by simp [hl]) fun k hk1 _ => ?_
    simp [List.getElem_zipIdx]
  rw [hmap, Fin.sum_ofFn]

private theorem list_zipIdx_prod_eq_fin {α R : Type} [CommMonoid R]
    (l : List α) {m : Nat} (hl : l.length = m) (g : Nat → R) :
    (l.zipIdx.map fun p => g p.2).prod = ∏ i : Fin m, g i.val := by
  have hmap : l.zipIdx.map (fun p => g p.2) = List.ofFn (fun i : Fin m => g i.val) := by
    refine List.ext_getElem (by simp [hl]) fun k hk1 _ => ?_
    simp [List.getElem_zipIdx]
  rw [hmap, Fin.prod_ofFn]

private theorem listNthW_unary_pair_nil (k : Nat) (xs : List Word) :
    listNthW (PNP.SATCertificate.unary k) (pairWord [] (encodePairList xs)) = xs.getD k [] := by
  have hfold : ∀ (bs : List Bool) (w : Word),
      bs.foldl (fun acc _ => sndWord acc) w =
        (List.replicate bs.length true).foldl (fun acc _ => sndWord acc) w := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons _ tl ih => intro w; simp only [List.length_cons, List.replicate_succ, List.foldl_cons]; exact ih _
  have hlen : (PNP.SATCertificate.unary k).length = k + 1 := by
    simp [PNP.SATCertificate.unary]
  have hres : listNthW (PNP.SATCertificate.unary k) (pairWord [] (encodePairList xs)) =
      listNthW (List.replicate (k + 1) true) (encodePairList ([] :: xs)) := by
    dsimp only [listNthW]; rw [hfold, hlen]; rfl
  rw [hres, listNthW_encode (k + 1) ([] :: xs)]; rfl

/-- Word-level bitmask membership with prepended `false` and unary index equals `Nat.testBit`. -/
theorem bitmaskContainsB_cons_false_unary (sIdx k : Nat) :
    bitmaskContainsB (false :: encodeNatB sIdx) (PNP.SATCertificate.unary k) = sIdx.testBit k := by
  have hlen : (PNP.SATCertificate.unary k).length = k + 1 := by
    simp [PNP.SATCertificate.unary]
  have h := bitmaskContainsB_encodeNatB sIdx k
  dsimp only [bitmaskContainsB] at h ⊢
  rw [PNP.ImpagliazzoFiveWorldsCore.dropUnary_eq, List.length_replicate] at h
  rw [PNP.ImpagliazzoFiveWorldsCore.dropUnary_eq, hlen, List.drop_succ_cons]
  exact h

private theorem ryserDotW_spec {R : Type} [CommRing R] (M : WordRingModel R) {B m : Nat}
    {f1W f2W : Word} {f₁ f₂ : Fin m → R} (h1 : HomogLFRel M B f1W f₁) (h2 : HomogLFRel M B f2W f₂) :
    M.isCanon (ryserDotW M f1W f2W) = true ∧
    M.decode (ryserDotW M f1W f2W) = ∑ k : Fin m, f₁ k * f₂ k ∧
    M.magLen (ryserDotW M f1W f2W) ≤ m * (2 * B + 10) + 5 := by
  rcases h1 with ⟨c1, rfl, hc1L, hc1S⟩; rcases h2 with ⟨c2, rfl, hc2L, hc2S⟩
  dsimp only [ryserDotW]
  rw [PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq, pairListStateFoldl_encode, List.foldl_map]
  have hres := foldl_cond_sAdd_spec M c1.zipIdx (fun _ => true)
    (fun p => M.sMul p.1 (listNthW (PNP.SATCertificate.unary p.2)
      (pairWord [] (sndWord (pairWord (encodePairList c1) (encodePairList c2))))))
    (fun p => M.decode p.1 * M.decode (c2.getD p.2 [])) (2 * B + 5)
    (fun p hp _ => by
      obtain ⟨_, hm⟩ := List.mem_zipIdx hp; simp only [Nat.sub_zero] at hm
      have hk : p.2 < m := by omega
      have hp1 : p.1 = c1.getD p.2 [] := by
        rw [List.getD_eq_getElem?_getD, hm.2, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have h1k := hc1S ⟨p.2, hk⟩; have h2k := hc2S ⟨p.2, hk⟩
      rw [← hp1] at h1k
      have hsml := M.mul_spec h1k.1 h2k.1
      have h2c : M.isCanon (c2.getD p.2 []) = true := h2k.1
      have h2d : M.decode (c2.getD p.2 []) = f₂ ⟨p.2, hk⟩ := h2k.2.1
      have h2m : M.magLen (c2.getD p.2 []) ≤ B := h2k.2.2
      have h1m : M.magLen p.1 ≤ B := h1k.2.2
      have hnth : listNthW (PNP.SATCertificate.unary p.2)
          (pairWord [] (sndWord (pairWord (encodePairList c1) (encodePairList c2)))) = c2.getD p.2 [] := by
        rw [sndWord_pairWord]; exact listNthW_unary_pair_nil p.2 c2
      rw [hnth]
      refine ⟨by rw [WordRingModel.sMul, h1k.1, h2c]; exact hsml.1,
        by rw [WordRingModel.sMul, h1k.1, h2c]; simp only [Bool.and_self, ↓reduceIte]; exact hsml.2.1,
        le_trans (M.sOps_raw p.1 (c2.getD p.2 [])).2.2.2 (by omega)⟩)
    M.zeroW M.zero_spec.1
  have hfold_eq : c1.zipIdx.foldl (fun (acc : Word) (item : Word × Nat) =>
      M.sAdd acc (M.sMul (sndWord (pairWord (PNP.SATCertificate.unary item.2) item.1))
        (listNthW (fstWord (pairWord (PNP.SATCertificate.unary item.2) item.1))
          (pairWord [] (sndWord (pairWord (encodePairList c1) (encodePairList c2))))))) M.zeroW =
      c1.zipIdx.foldl (fun (st : Word) (a : Word × Nat) => M.sAdd st
        (M.sMul a.1 (listNthW (PNP.SATCertificate.unary a.2)
          (pairWord [] (sndWord (pairWord (encodePairList c1) (encodePairList c2))))))) M.zeroW := by
    refine congr_arg (fun fn => List.foldl fn M.zeroW c1.zipIdx) (funext fun st => funext fun a => ?_)
    simp only [fstWord_pairWord, sndWord_pairWord]
  simp only [↓reduceIte] at hres
  rw [hfold_eq]
  refine ⟨hres.1, ?_, ?_⟩
  · have hdec := hres.2.1
    simp only [M.zero_spec.2.1, zero_add] at hdec
    have heq : (c1.zipIdx.map fun p => M.decode p.1 * M.decode (c2.getD p.2 [])).sum =
        ∑ k : Fin m, f₁ k * f₂ k := by
      have hmap : c1.zipIdx.map (fun p => M.decode p.1 * M.decode (c2.getD p.2 [])) =
          c1.zipIdx.map (fun p => if h : p.2 < m then f₁ ⟨p.2, h⟩ * f₂ ⟨p.2, h⟩ else 0) := by
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨_, hm⟩ := List.mem_zipIdx hp; simp only [Nat.sub_zero] at hm
        have hk : p.2 < m := by omega
        have hp1 : p.1 = c1.getD p.2 [] := by
          rw [List.getD_eq_getElem?_getD, hm.2, List.getElem?_eq_getElem (by omega), Option.getD_some]
        rw [hp1, (hc1S ⟨p.2, hk⟩).2.1, (hc2S ⟨p.2, hk⟩).2.1]; simp [hk]
      rw [hmap, list_zipIdx_sum_eq_fin c1 hc1L (fun k => if h : k < m then f₁ ⟨k, h⟩ * f₂ ⟨k, h⟩ else 0)]
      exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    rw [hdec, ← heq]
  · have hm := hres.2.2; simp only [List.length_zipIdx, hc1L] at hm
    rw [show 2 * B + 5 + 5 = 2 * B + 10 from rfl] at hm
    have h0 := M.zero_spec.2.2; omega

private theorem ryserRowSumW_spec {R : Type} [CommRing R] (M : WordRingModel R) {B m d : Nat}
    {f1W fs2W : Word} {f₁ : Fin m → R} {f₂ : Fin d → (Fin m → R)}
    (h1 : HomogLFRel M B f1W f₁)
    (h2s : ∃ l2 : List Word, fs2W = encodePairList l2 ∧ l2.length = d ∧
      ∀ j : Fin d, HomogLFRel M B (l2.getD j.val []) (f₂ j))
    (sIdx : Nat) :
    M.isCanon (ryserRowSumW M (encodeNatB sIdx) f1W fs2W) = true ∧
    M.decode (ryserRowSumW M (encodeNatB sIdx) f1W fs2W) =
      ∑ j ∈ bitmaskFinset d sIdx, ∑ k : Fin m, f₁ k * f₂ j k ∧
    M.magLen (ryserRowSumW M (encodeNatB sIdx) f1W fs2W) ≤ d * (m * (2 * B + 10) + 10) + 5 := by
  rcases h2s with ⟨l2, rfl, hl2L, hl2S⟩
  dsimp only [ryserRowSumW]
  rw [PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq, pairListStateFoldl_encode, List.foldl_map]
  have hres := foldl_cond_sAdd_spec M l2.zipIdx
    (fun p => bitmaskContainsB (false :: fstWord (pairWord (encodeNatB sIdx) (pairWord f1W (encodePairList l2))))
      (PNP.SATCertificate.unary p.2))
    (fun p => ryserDotW M f1W p.1)
    (fun p => if h : p.2 < d then ∑ k : Fin m, f₁ k * f₂ ⟨p.2, h⟩ k else 0)
    (m * (2 * B + 10) + 5)
    (fun p hp _ => by
      obtain ⟨_, hm⟩ := List.mem_zipIdx hp; simp only [Nat.sub_zero] at hm
      have hj : p.2 < d := by omega
      have hp1 : p.1 = l2.getD p.2 [] := by
        rw [List.getD_eq_getElem?_getD, hm.2, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hd := ryserDotW_spec M h1 (hp1 ▸ hl2S ⟨p.2, hj⟩)
      exact ⟨hd.1, by simp [hd.2.1, hj], hd.2.2⟩)
    M.zeroW M.zero_spec.1
  have hfold_eq : l2.zipIdx.foldl (fun (acc : Word) (p : Word × Nat) =>
      if bitmaskContainsB (false :: fstWord (pairWord (encodeNatB sIdx) (pairWord f1W (encodePairList l2))))
          (fstWord (pairWord (PNP.SATCertificate.unary p.2) p.1)) then
        M.sAdd acc (ryserDotW M (fstWord (sndWord (pairWord (encodeNatB sIdx) (pairWord f1W (encodePairList l2)))))
          (sndWord (pairWord (PNP.SATCertificate.unary p.2) p.1)))
      else acc) M.zeroW =
      l2.zipIdx.foldl (fun (st : Word) (p : Word × Nat) =>
        if bitmaskContainsB (false :: fstWord (pairWord (encodeNatB sIdx) (pairWord f1W (encodePairList l2))))
            (PNP.SATCertificate.unary p.2) then M.sAdd st (ryserDotW M f1W p.1) else st) M.zeroW := by
    refine congr_arg (fun fn => List.foldl fn M.zeroW l2.zipIdx) (funext fun st => funext fun p => ?_)
    simp only [fstWord_pairWord, sndWord_pairWord]
  rw [hfold_eq]
  refine ⟨hres.1, ?_, ?_⟩
  · have hdec := hres.2.1; simp only [M.zero_spec.2.1, zero_add] at hdec; rw [hdec]
    have hmap : l2.zipIdx.map (fun a =>
        if bitmaskContainsB (false :: fstWord (pairWord (encodeNatB sIdx) (pairWord f1W (encodePairList l2))))
            (PNP.SATCertificate.unary a.2) then
          if h : a.2 < d then ∑ k : Fin m, f₁ k * f₂ ⟨a.2, h⟩ k else 0
        else 0) =
        l2.zipIdx.map (fun a =>
          if h : a.2 < d then if sIdx.testBit a.2 then ∑ k : Fin m, f₁ k * f₂ ⟨a.2, h⟩ k else 0 else 0) := by
      refine List.map_congr_left fun a _ => ?_
      rw [fstWord_pairWord, bitmaskContainsB_cons_false_unary]
      by_cases hj : a.2 < d <;> simp [hj]
    rw [hmap, list_zipIdx_sum_eq_fin l2 hl2L (fun k => if h : k < d then
      if sIdx.testBit k then ∑ t : Fin m, f₁ t * f₂ ⟨k, h⟩ t else 0 else 0)]
    have h1 : (∑ i : Fin d, if h : i.val < d then
          if sIdx.testBit i.val then ∑ t : Fin m, f₁ t * f₂ ⟨i.val, h⟩ t else 0 else 0) =
        ∑ i : Fin d, if sIdx.testBit i.val = true then ∑ t : Fin m, f₁ t * f₂ i t else 0 :=
      Finset.sum_congr rfl fun i _ => by simp only [i.isLt, ↓reduceDIte, Fin.eta]
    have h2 : (∑ i : Fin d, if sIdx.testBit i.val = true then ∑ t : Fin m, f₁ t * f₂ i t else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => sIdx.testBit i.val = true), ∑ t : Fin m, f₁ t * f₂ i t :=
      (Finset.sum_filter (s := Finset.univ) (p := fun i : Fin d => sIdx.testBit i.val = true)
        (f := fun i : Fin d => ∑ t : Fin m, f₁ t * f₂ i t)).symm
    exact h1.trans (h2.trans (Finset.sum_congr (by ext j; simp [bitmaskFinset]) fun _ _ => rfl))
  · have hm := hres.2.2; simp only [List.length_zipIdx, hl2L] at hm
    rw [show m * (2 * B + 10) + 5 + 5 = m * (2 * B + 10) + 10 from rfl] at hm
    have h0 := M.zero_spec.2.2; omega

private theorem ryserGateProdW_spec {R : Type} [CommRing R] (M : WordRingModel R) {B m d : Nat}
    {fs1W fs2W : Word} {f₁ f₂ : Fin d → (Fin m → R)}
    (h1s : ∃ l1 : List Word, fs1W = encodePairList l1 ∧ l1.length = d ∧
      ∀ i : Fin d, HomogLFRel M B (l1.getD i.val []) (f₁ i))
    (h2s : ∃ l2 : List Word, fs2W = encodePairList l2 ∧ l2.length = d ∧
      ∀ j : Fin d, HomogLFRel M B (l2.getD j.val []) (f₂ j))
    (sIdx : Nat) :
    M.isCanon (ryserGateProdW M (encodeNatB sIdx) fs1W fs2W) = true ∧
    M.decode (ryserGateProdW M (encodeNatB sIdx) fs1W fs2W) =
      ∏ i : Fin d, ∑ j ∈ bitmaskFinset d sIdx, ∑ k : Fin m, f₁ i k * f₂ j k ∧
    M.magLen (ryserGateProdW M (encodeNatB sIdx) fs1W fs2W) ≤ 4 * (d + 1) ^ 2 * (m + 1) * (B + 6) := by
  rcases h1s with ⟨l1, rfl, hl1L, hl1S⟩
  dsimp only [ryserGateProdW]; rw [pairListStateFoldl_encode]
  have hres := foldl_sMul_spec M l1.zipIdx
    (fun p => ryserRowSumW M (encodeNatB sIdx) p.1 fs2W)
    (fun p => if h : p.2 < d then ∑ j ∈ bitmaskFinset d sIdx, ∑ k : Fin m, f₁ ⟨p.2, h⟩ k * f₂ j k else 1)
    (d * (m * (2 * B + 10) + 10) + 5)
    (fun p hp => by
      obtain ⟨_, hm⟩ := List.mem_zipIdx hp; simp only [Nat.sub_zero] at hm
      have hi : p.2 < d := by omega
      have hp1 : p.1 = l1.getD p.2 [] := by
        rw [List.getD_eq_getElem?_getD, hm.2, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hr := ryserRowSumW_spec M (hp1 ▸ hl1S ⟨p.2, hi⟩) h2s sIdx
      exact ⟨hr.1, by simp [hr.2.1, hi], hr.2.2⟩)
    M.oneW M.one_spec.1
  have hl1_eq : l1.foldl (fun acc f1W => M.sMul acc (ryserRowSumW M (fstWord (pairWord (encodeNatB sIdx)
      (pairWord (encodePairList l1) fs2W))) f1W (sndWord (sndWord (pairWord (encodeNatB sIdx)
      (pairWord (encodePairList l1) fs2W)))))) M.oneW =
      l1.zipIdx.foldl (fun st p => M.sMul st (ryserRowSumW M (encodeNatB sIdx) p.1 fs2W)) M.oneW := by
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hz : ∀ (as : List Word) (k : Nat) (st : Word),
        as.foldl (fun acc f1W => M.sMul acc (ryserRowSumW M (encodeNatB sIdx) f1W fs2W)) st =
        (as.zipIdx k).foldl (fun acc p => M.sMul acc (ryserRowSumW M (encodeNatB sIdx) p.1 fs2W)) st := by
      intro as; induction as with
      | nil => intro _ _; rfl
      | cons a tl ih => intro k st; simp [List.zipIdx_cons, ih (k + 1)]
    exact hz l1 0 M.oneW
  rw [hl1_eq]
  refine ⟨hres.1, ?_, ?_⟩
  · have hdec := hres.2.1; simp only [M.one_spec.2.1, one_mul] at hdec; rw [hdec]
    rw [list_zipIdx_prod_eq_fin l1 hl1L (fun i => if h : i < d then
      ∑ j ∈ bitmaskFinset d sIdx, ∑ k : Fin m, f₁ ⟨i, h⟩ k * f₂ j k else 1)]
    exact Finset.prod_congr rfl fun i _ => by simp [i.isLt]
  · have hm := hres.2.2; simp only [List.length_zipIdx, hl1L] at hm
    have h0 := M.one_spec.2.2
    have hX : 6 ≤ (d + 1) * (m + 1) * (B + 6) := by
      have : 1 ≤ (d + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos m)
      nlinarith
    have hm' : d * (m * (2 * B + 10) + 10) + 10 ≤ 4 * (d + 1) * (m + 1) * (B + 6) := by
      have : m * (2 * B + 10) + 10 ≤ 4 * (m + 1) * (B + 6) := by nlinarith
      nlinarith
    have hmul_le : d * (d * (m * (2 * B + 10) + 10) + 5 + 5) ≤
        d * (4 * (d + 1) * (m + 1) * (B + 6)) := Nat.mul_le_mul_left d (by omega)
    have hdd : 5 + d * (4 * (d + 1) * (m + 1) * (B + 6)) ≤ 4 * (d + 1) ^ 2 * (m + 1) * (B + 6) := by
      have hsq : (d + 1) ^ 2 = d * (d + 1) + (d + 1) := by ring
      rw [hsq]; nlinarith
    omega

private theorem ryserBaseW_spec {R : Type} [CommRing R] (M : WordRingModel R) {B m d : Nat}
    {fs1W fs2W : Word} {G₁ G₂ : HomogDepth3Gate R m d}
    (h1s : ∃ l1 : List Word, fs1W = encodePairList l1 ∧ l1.length = d ∧
      ∀ i : Fin d, HomogLFRel M B (l1.getD i.val []) (G₁.factors i))
    (h2s : ∃ l2 : List Word, fs2W = encodePairList l2 ∧ l2.length = d ∧
      ∀ j : Fin d, HomogLFRel M B (l2.getD j.val []) (G₂.factors j)) :
    let res := ryserBaseW M (List.replicate d true) (List.replicate (2 ^ d) true) fs1W fs2W
    M.isCanon res = true ∧
    M.decode res = ∑ S : Finset (Fin d), (-1 : R) ^ (d - S.card) *
      ∏ i : Fin d, ∑ j ∈ S, ∑ k : Fin m, G₁.factors i k * G₂.factors j k ∧
    M.magLen res ≤ 8 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) := by
  let X := (d + 1) * (m + 1) * (B + 6)
  have hX : 6 ≤ X := by
    have : 1 ≤ (d + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos m)
    dsimp [X]; nlinarith
  have hfold : ∀ k : Nat, k ≤ 2 ^ d →
      let st := (List.range k).foldl
        (fun st _ => ryserBaseStep M (List.replicate d true) fs1W fs2W st) (pairWord [] M.zeroW)
      fstWord st = encodeNatB k ∧ M.isCanon (sndWord st) = true ∧
      M.decode (sndWord st) = ∑ idx ∈ Finset.range k, (-1 : R) ^ (d - (bitmaskFinset d idx).card) *
        ∏ i : Fin d, ∑ j ∈ bitmaskFinset d idx, ∑ t : Fin m, G₁.factors i t * G₂.factors j t ∧
      M.magLen (sndWord st) ≤ k * (4 * (d + 1) * X + 10) + 5 := by
    intro k hk; induction k with
    | zero => simp [encodeNatB, M.zero_spec.1, M.zero_spec.2.1, M.zero_spec.2.2]
    | succ k ih =>
        obtain ⟨hf, hc, hd, hm⟩ := ih (Nat.le_of_succ_le hk)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        let st := (List.range k).foldl
          (fun st _ => ryserBaseStep M (List.replicate d true) fs1W fs2W st) (pairWord [] M.zeroW)
        change fstWord (ryserBaseStep M (List.replicate d true) fs1W fs2W st) = encodeNatB (k + 1) ∧
          M.isCanon (sndWord (ryserBaseStep M (List.replicate d true) fs1W fs2W st)) = true ∧
          M.decode (sndWord (ryserBaseStep M (List.replicate d true) fs1W fs2W st)) =
            ∑ idx ∈ Finset.range (k + 1), (-1 : R) ^ (d - (bitmaskFinset d idx).card) *
              ∏ i : Fin d, ∑ j ∈ bitmaskFinset d idx, ∑ t : Fin m, G₁.factors i t * G₂.factors j t ∧
          M.magLen (sndWord (ryserBaseStep M (List.replicate d true) fs1W fs2W st)) ≤
            (k + 1) * (4 * (d + 1) * X + 10) + 5
        dsimp only [ryserBaseStep]; rw [hf]
        have ha := addNatB_spec (encodeNatB k) [true]
        have hf' : addNatB (encodeNatB k) [true] = encodeNatB (k + 1) :=
          eq_of_isCanonNatB_decode_eq ha.1 (isCanonNatB_encodeNatB (k + 1))
            (by rw [ha.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, show decodeNatB [true] = 1 by simp])
        obtain ⟨hgC, hgD, hgM⟩ := ryserGateProdW_spec M h1s h2s k
        have hpar := bitmaskCardParityB_spec d k
        let gp := ryserGateProdW M (encodeNatB k) fs1W fs2W
        let sgn := if bitmaskCardParityB (List.replicate d true) (encodeNatB k) then M.sNeg gp else gp
        have hsgn : M.isCanon sgn = true ∧
            M.decode sgn = (-1 : R) ^ (d - (bitmaskFinset d k).card) *
              ∏ i : Fin d, ∑ j ∈ bitmaskFinset d k, ∑ t : Fin m, G₁.factors i t * G₂.factors j t ∧
            M.magLen sgn ≤ 4 * (d + 1) ^ 2 * (m + 1) * (B + 6) + 5 := by
          dsimp only [sgn]; rw [hpar]; split_ifs with hodd
          · have ho := of_decide_eq_true hodd; have hng := M.neg_spec hgC
            have hsneg : M.sNeg gp = M.negW gp := by
              rw [WordRingModel.sNeg]; dsimp only [gp]; rw [hgC]; rfl
            rw [hsneg]; refine ⟨hng.1, ?_, le_trans hng.2.2 (by omega)⟩
            rw [hng.2.1, hgD, show (-1 : R) ^ (d - (bitmaskFinset d k).card) = -1 from by
              rw [← Nat.div_add_mod (d - (bitmaskFinset d k).card) 2, ho, pow_add, pow_mul, neg_one_sq]; simp,
              neg_one_mul]
          · have hev : (d - (bitmaskFinset d k).card) % 2 = 0 := by
              have := Nat.mod_two_eq_zero_or_one (d - (bitmaskFinset d k).card)
              have hne : (d - (bitmaskFinset d k).card) % 2 ≠ 1 := fun h => hodd (decide_eq_true h)
              omega
            refine ⟨hgC, ?_, by dsimp only [gp]; omega⟩
            rw [hgD, show (-1 : R) ^ (d - (bitmaskFinset d k).card) = 1 from by
              rw [← Nat.div_add_mod (d - (bitmaskFinset d k).card) 2, hev, pow_add, pow_mul, neg_one_sq]; simp,
              one_mul]
        have hsadd := M.add_spec hc hsgn.1
        have haddC : M.isCanon (M.sAdd (sndWord st) sgn) = true := by
          rw [WordRingModel.sAdd]; dsimp only [st]; rw [hc, hsgn.1]; exact hsadd.1
        refine ⟨by rw [fstWord_pairWord]; exact hf', by rw [sndWord_pairWord]; exact haddC, ?_, ?_⟩
        · rw [sndWord_pairWord, show M.sAdd (sndWord st) sgn = M.addW (sndWord st) sgn from by
            rw [WordRingModel.sAdd]; dsimp only [st]; rw [hc, hsgn.1]; rfl]
          rw [hsadd.2.1, hd, hsgn.2.1, Finset.sum_range_succ]
        · rw [sndWord_pairWord]
          change M.magLen (M.sAdd (sndWord st) sgn) ≤ (k + 1) * (4 * (d + 1) * X + 10) + 5
          have hm1 : M.magLen (M.sAdd (sndWord st) sgn) ≤ M.magLen (sndWord st) + M.magLen sgn + 5 :=
            (M.sOps_raw (sndWord st) sgn).2.1.2
          have hm_st : M.magLen (sndWord st) ≤ k * (4 * (d + 1) * X + 10) + 5 := hm
          have hmx : 4 * (d + 1) ^ 2 * (m + 1) * (B + 6) = 4 * (d + 1) * X := by dsimp [X]; ring
          have hmSgn : M.magLen sgn ≤ 4 * (d + 1) * X + 5 := by have := hsgn.2.2; omega
          have hfin : (k + 1) * (4 * (d + 1) * X + 10) + 5 =
              k * (4 * (d + 1) * X + 10) + 5 + (4 * (d + 1) * X + 10) := by ring
          omega
  obtain ⟨_, hc, hd, hm⟩ := hfold (2 ^ d) le_rfl
  dsimp only [ryserBaseW]; rw [List.length_replicate]
  refine ⟨hc, ?_, ?_⟩
  · rw [hd]
    symm
    refine Finset.sum_bij (fun (i : Fin (2 ^ d)) _ => (finTwoPowEquivFinset d i : Finset (Fin d)))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (finTwoPowEquivFinset d).injective h)
      (fun S _ => ⟨(finTwoPowEquivFinset d).symm S, Finset.mem_univ _, by simp⟩)
      (fun i _ => by rfl) |>.symm.trans ?_
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  · have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h1d : 1 ≤ (d + 1) := Nat.succ_pos d
    have hmx : 4 * (d + 1) ^ 2 * (m + 1) * (B + 6) = 4 * (d + 1) * X := by dsimp [X]; ring
    have h8x : 8 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) = 8 * 2 ^ d * (d + 1) * X := by dsimp [X]; ring
    have h10 : 10 ≤ 2 * (d + 1) * X := by nlinarith
    have hmul : 2 ^ d * (4 * (d + 1) * X + 10) ≤ 2 ^ d * (6 * (d + 1) * X) :=
      Nat.mul_le_mul_left (2 ^ d) (by nlinarith)
    have h6x : 2 ^ d * (6 * (d + 1) * X) + 5 ≤ 8 * 2 ^ d * (d + 1) * X := by nlinarith
    nlinarith

/-- Soundness and additive bit-length bound for `ryserCircuitEvalW`:
computes exact `ryserCircuitEvalOnes C1 C2` while `magLen` grows linearly in `B` and
polynomially in `s1, s2, m, d` times `2 ^ d` (never `2 ^ (2 ^ d)`). -/
theorem ryserCircuitEvalW_spec {R : Type} [CommRing R] (M : WordRingModel R) {B m d : Nat}
    {ws1 ws2 : Word} {C1 C2 : HomogDepth3SPS R m d}
    (h1 : HomogGatesRel M B ws1 C1) (h2 : HomogGatesRel M B ws2 C2) :
    let res := ryserCircuitEvalW M (List.replicate d true) (List.replicate (2 ^ d) true) ws1 ws2
    M.isCanon res = true ∧ M.decode res = ryserCircuitEvalOnes C1 C2 ∧
    M.magLen res ≤ 16 * (C1.size + 1) * (C2.size + 1) * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) := by
  rcases h1 with ⟨gWs1, rfl, hFor1⟩; rcases h2 with ⟨gWs2, rfl, hFor2⟩
  let D_base := 8 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6)
  have hD_pos : 48 ≤ D_base := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 1 ≤ (d + 1) ^ 2 := pow_pos (Nat.succ_pos d) 2
    have h3 : 1 ≤ m + 1 := Nat.succ_pos m
    have h4 : 6 ≤ B + 6 := by omega
    have h23 : 1 ≤ (d + 1) ^ 2 * (m + 1) := Nat.mul_pos h2 h3
    have h234 : 6 ≤ (d + 1) ^ 2 * (m + 1) * (B + 6) := by nlinarith
    have h1234 : 6 ≤ 2 ^ d * ((d + 1) ^ 2 * (m + 1) * (B + 6)) := by nlinarith
    dsimp [D_base]; nlinarith
  have hgate : ∀ (g1W g2W : Word) (G1 G2 : HomogDepth3Gate R m d),
      HomogGateRel M B g1W G1 → HomogGateRel M B g2W G2 →
      let gres := ryserGateW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W g2W
      M.isCanon gres = true ∧ M.decode gres = ryserGateEvalOnes G1 G2 ∧
      M.magLen gres ≤ 10 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) := by
    intro g1W g2W G1 G2 ⟨hc1, hd1, hm1, l1, hls1, hl1L, hl1S⟩ ⟨hc2, hd2, hm2, l2, hls2, hl2L, hl2S⟩
    obtain ⟨hbC, hbD, hbM⟩ := ryserBaseW_spec M ⟨l1, hls1, hl1L, hl1S⟩ ⟨l2, hls2, hl2L, hl2S⟩
    have h12 := M.mul_spec hc1 hc2
    have hs12C : M.isCanon (M.sMul (fstWord g1W) (fstWord g2W)) = true := by
      rw [WordRingModel.sMul, hc1, hc2]; exact h12.1
    have h123 := M.mul_spec hs12C hbC
    have hs12M : M.magLen (M.sMul (fstWord g1W) (fstWord g2W)) ≤ 2 * B + 5 := by
      have := (M.sOps_raw (fstWord g1W) (fstWord g2W)).2.2.2; omega
    dsimp only [ryserGateW, ryserGateEvalOnes]
    refine ⟨by rw [WordRingModel.sMul, hs12C, hbC]; exact h123.1, ?_, ?_⟩
    · rw [WordRingModel.sMul, hs12C, hbC]; simp only [Bool.and_self, ↓reduceIte]
      rw [h123.2.1, show M.sMul (fstWord g1W) (fstWord g2W) = M.mulW (fstWord g1W) (fstWord g2W) from by
        simp [WordRingModel.sMul, hc1, hc2], h12.2.1, hd1, hd2, hbD]
    · have hraw := (M.sOps_raw (M.sMul (fstWord g1W) (fstWord g2W))
          (ryserBaseW M (List.replicate d true) (List.replicate (2 ^ d) true) (sndWord g1W) (sndWord g2W))).2.2.2
      have h1_dp : 1 ≤ 2 ^ d * ((d + 1) ^ 2 * (m + 1)) :=
        Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos (pow_pos (Nat.succ_pos d) 2) (Nat.succ_pos m))
      have h1_b : 2 * B + 10 ≤ 2 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) := by
        rw [show 2 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) =
          2 * (2 ^ d * ((d + 1) ^ 2 * (m + 1))) * (B + 6) by ring]
        nlinarith
      nlinarith
  have hinner : ∀ (g1W : Word) (G1 : HomogDepth3Gate R m d), HomogGateRel M B g1W G1 →
      let ires := ryserInnerW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W (encodePairList gWs2)
      M.isCanon ires = true ∧
      M.decode ires = (C2.gates.map fun G2 => ryserGateEvalOnes G1 G2).sum ∧
      M.magLen ires ≤ C2.size * (10 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) + 5) + 5 := by
    intro g1W G1 hG1
    dsimp only [ryserInnerW]; rw [pairListStateFoldl_encode]
    have hiz : ∀ (lW : List Word) (lG : List (HomogDepth3Gate R m d)),
        List.Forall₂ (HomogGateRel M B) lW lG → ∀ acc : Word, M.isCanon acc = true →
        let res := lW.foldl (fun acc2 g2W => M.sAdd acc2
          (ryserGateW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W g2W)) acc
        M.isCanon res = true ∧ M.decode res = M.decode acc + (lG.map fun G2 => ryserGateEvalOnes G1 G2).sum ∧
        M.magLen res ≤ M.magLen acc + lG.length * (10 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) + 5) := by
      intro lW lG hF; induction hF with
      | nil => intro acc hc; simp [hc]
      | @cons gw1 g1 lW' lG' hhead _ ih =>
          intro acc hacc
          obtain ⟨hgC, hgD, hgM⟩ := hgate g1W gw1 G1 g1 hG1 hhead
          have hsa := M.add_spec hacc hgC
          have hsC : M.isCanon (M.sAdd acc
              (ryserGateW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W gw1)) = true := by
            rw [WordRingModel.sAdd, hacc, hgC]; exact hsa.1
          obtain ⟨hc1, hd1, hm1⟩ := ih _ hsC
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
          refine ⟨hc1, ?_, ?_⟩
          · rw [hd1, show M.sAdd acc (ryserGateW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W gw1) =
                M.addW acc (ryserGateW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W gw1) from by
              simp [WordRingModel.sAdd, hacc, hgC], hsa.2.1, hgD, add_assoc]
          · have hraw :=
              (M.sOps_raw acc (ryserGateW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W gw1)).2.1.2
            nlinarith
    have hres := hiz gWs2 C2.gates hFor2 M.zeroW M.zero_spec.1
    have hfold_eq : gWs2.foldl (fun acc2 g2W => M.sAdd acc2 (ryserGateW M
        (fstWord (pairWord (List.replicate d true) (pairWord (List.replicate (2 ^ d) true)
          (pairWord g1W (encodePairList gWs2)))))
        (fstWord (sndWord (pairWord (List.replicate d true) (pairWord (List.replicate (2 ^ d) true)
          (pairWord g1W (encodePairList gWs2))))))
        (fstWord (sndWord (sndWord (pairWord (List.replicate d true) (pairWord (List.replicate (2 ^ d) true)
          (pairWord g1W (encodePairList gWs2))))))) g2W)) M.zeroW =
        gWs2.foldl (fun acc2 g2W => M.sAdd acc2
          (ryserGateW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W g2W)) M.zeroW := by
      refine congr_arg (fun fn => List.foldl fn M.zeroW gWs2) (funext fun acc2 => funext fun g2W => ?_)
      simp only [fstWord_pairWord, sndWord_pairWord]
    rw [hfold_eq]
    rcases hres with ⟨hrc, hrd, hrm⟩
    rw [M.zero_spec.2.1, zero_add] at hrd
    have h0 := M.zero_spec.2.2
    exact ⟨hrc, hrd, by dsimp [HomogDepth3SPS.size]; omega⟩
  dsimp only [ryserCircuitEvalW]; rw [pairListStateFoldl_encode]
  have hou : ∀ (lW : List Word) (lG : List (HomogDepth3Gate R m d)),
      List.Forall₂ (HomogGateRel M B) lW lG → ∀ acc : Word, M.isCanon acc = true →
      let res := lW.foldl (fun acc1 g1W => M.sAdd acc1
        (ryserInnerW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W (encodePairList gWs2))) acc
      M.isCanon res = true ∧
      M.decode res = M.decode acc + (lG.map fun G1 => (C2.gates.map fun G2 => ryserGateEvalOnes G1 G2).sum).sum ∧
      M.magLen res ≤
        M.magLen acc + lG.length * (C2.size * (10 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) + 5) + 10) := by
    intro lW lG hF; induction hF with
    | nil => intro acc hc; simp [hc]
    | @cons gw1 g1 lW' lG' hhead _ ih =>
        intro acc hacc
        obtain ⟨hiC, hiD, hiM⟩ := hinner gw1 g1 hhead
        have hsa := M.add_spec hacc hiC
        have hsC : M.isCanon (M.sAdd acc
            (ryserInnerW M (List.replicate d true) (List.replicate (2 ^ d) true) gw1
              (encodePairList gWs2))) = true := by
          rw [WordRingModel.sAdd, hacc, hiC]; exact hsa.1
        obtain ⟨hc1, hd1, hm1⟩ := ih _ hsC
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
        refine ⟨hc1, ?_, ?_⟩
        · rw [hd1, show M.sAdd acc (ryserInnerW M (List.replicate d true) (List.replicate (2 ^ d) true) gw1
                (encodePairList gWs2)) =
              M.addW acc (ryserInnerW M (List.replicate d true) (List.replicate (2 ^ d) true) gw1
                (encodePairList gWs2)) from by
            simp [WordRingModel.sAdd, hacc, hiC], hsa.2.1, hiD, add_assoc]
        · have hraw := (M.sOps_raw acc (ryserInnerW M (List.replicate d true) (List.replicate (2 ^ d) true) gw1
              (encodePairList gWs2))).2.1.2
          nlinarith
  have hres := hou gWs1 C1.gates hFor1 M.zeroW M.zero_spec.1
  have hfeq : gWs1.foldl (fun acc g1W => M.sAdd acc (ryserInnerW M
      (fstWord (pairWord (List.replicate d true) (pairWord (List.replicate (2 ^ d) true)
        (pairWord (encodePairList gWs1) (encodePairList gWs2)))))
      (fstWord (sndWord (pairWord (List.replicate d true) (pairWord (List.replicate (2 ^ d) true)
        (pairWord (encodePairList gWs1) (encodePairList gWs2)))))) g1W
      (sndWord (sndWord (sndWord (pairWord (List.replicate d true) (pairWord (List.replicate (2 ^ d) true)
        (pairWord (encodePairList gWs1) (encodePairList gWs2))))))))) M.zeroW =
      gWs1.foldl (fun acc1 g1W => M.sAdd acc1
        (ryserInnerW M (List.replicate d true) (List.replicate (2 ^ d) true) g1W (encodePairList gWs2))) M.zeroW := by
    refine congr_arg (fun fn => List.foldl fn M.zeroW gWs1) (funext fun acc => funext fun g1W => ?_)
    simp only [fstWord_pairWord, sndWord_pairWord]
  rw [hfeq]
  rcases hres with ⟨hrc, hrd, hrm⟩
  rw [M.zero_spec.2.1, zero_add] at hrd
  have h0 := M.zero_spec.2.2
  refine ⟨hrc, hrd, ?_⟩
  let W := 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6)
  have h1_dp : 1 ≤ 2 ^ d * ((d + 1) ^ 2 * (m + 1)) :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos (pow_pos (Nat.succ_pos d) 2) (Nat.succ_pos m))
  have hP : 6 ≤ W := by
    dsimp [W]
    rw [show 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) = (2 ^ d * ((d + 1) ^ 2 * (m + 1))) * (B + 6) by ring]
    nlinarith
  have hW_eq : 10 * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) = 10 * W := by dsimp [W]; ring
  have h16_eq : 16 * (C1.size + 1) * (C2.size + 1) * 2 ^ d * (d + 1) ^ 2 * (m + 1) * (B + 6) =
      16 * ((C1.size + 1) * (C2.size + 1)) * W := by
    dsimp [W, HomogDepth3SPS.size]; ring
  rw [hW_eq] at hrm
  rw [h16_eq]
  have hstep2 : C2.size * (10 * W + 5) + 10 ≤ 11 * (C2.size + 1) * W := by nlinarith
  have hstep1 : 5 + C1.gates.length * (C2.size * (10 * W + 5) + 10) ≤
      W + C1.gates.length * (11 * (C2.size + 1) * W) := by
    have := Nat.mul_le_mul_left C1.gates.length hstep2; omega
  have hfin : W + C1.gates.length * (11 * (C2.size + 1) * W) ≤
      11 * ((C1.gates.length + 1) * (C2.size + 1)) * W := by
    rw [show 11 * ((C1.gates.length + 1) * (C2.size + 1)) * W =
      11 * (C2.size + 1) * W + C1.gates.length * (11 * (C2.size + 1) * W) by ring]
    have : W ≤ 11 * (C2.size + 1) * W := by nlinarith
    omega
  have h11 : 11 * ((C1.gates.length + 1) * (C2.size + 1)) * W ≤
      16 * ((C1.size + 1) * (C2.size + 1)) * W := by
    dsimp [HomogDepth3SPS.size]; nlinarith
  omega

/-- Concrete `WordRingModel ℚ` backed by canonical `RatB` encodings and `ratMagBitLen`. -/
def ratWordModel : WordRingModel ℚ where
  isCanon := isCanonRatB
  decode := decodeRatB
  magLen := ratMagBitLen
  zeroW := ratZeroW
  oneW := ratOneW
  isZeroW := isZeroRatB
  negW := negRatB
  conjW := id
  addW := addRatB
  mulW := mulRatB
  conjHom := RingHom.id ℚ
  lenScale := 3
  lenOff := 7
  magLen_le_length := ratMagBitLen_le_length
  canon_len_le := isCanonRatB_length_le
  zero_spec := ⟨by simpa [ratZeroW] using isCanonRatB_encodeRatB 0,
    by simpa [ratZeroW] using decodeRatB_encodeRatB 0, ratMagBitLen_zero_one.1⟩
  one_spec := ⟨by simpa [ratOneW] using isCanonRatB_encodeRatB 1,
    by simpa [ratOneW] using decodeRatB_encodeRatB 1, ratMagBitLen_zero_one.2⟩
  isZero_iff := fun h => isZeroRatB_iff h
  neg_spec := fun h => ⟨(negRatB_spec h).1, (negRatB_spec h).2, ratMagBitLen_negRatB_le _⟩
  conj_spec := fun h => ⟨h, rfl, le_rfl⟩
  add_spec := fun ha hb => ⟨(addRatB_spec ha hb).1, (addRatB_spec ha hb).2, ratMagBitLen_addRatB_le _ _⟩
  mul_spec := fun ha hb => ⟨(mulRatB_spec ha hb).1, (mulRatB_spec ha hb).2,
    le_trans (ratMagBitLen_mulRatB_le _ _) (Nat.le_succ _)⟩

private theorem ratWordModel_isCanon : ratWordModel.isCanon = isCanonRatB := rfl
private theorem ratWordModel_decode : ratWordModel.decode = decodeRatB := rfl
private theorem ratWordModel_magLen : ratWordModel.magLen = ratMagBitLen := rfl
private theorem ratWordModel_isZeroW : ratWordModel.isZeroW = isZeroRatB := rfl
private theorem ratWordModel_conjHom : ratWordModel.conjHom = RingHom.id ℚ := rfl

/-- `CorePolyTimeFn` bundle `WordRingCore ratWordModel`. -/
theorem ratWordCore : WordRingCore ratWordModel where
  core_isCanon := core_isCanonRatB_of
  core_isZero := core_isZeroRatB_of
  core_neg := core_negRatB_of
  core_conj := fun hf => hf
  core_add := core_addRatB_of
  core_mul := core_mulRatB_of

/-- Concrete `WordRingModel GaussRat` backed by common-denominator `GaussTriW` triples. -/
def gaussTriWordModel : WordRingModel GaussRat where
  isCanon := isCanonGaussTriW
  decode := decodeGaussTriW
  magLen := gaussTriBitLen
  zeroW := gaussTriZeroW
  oneW := gaussTriOneW
  isZeroW := isZeroGaussTriW
  negW := negGaussTriW
  conjW := conjGaussTriW
  addW := addGaussTriW
  mulW := mulGaussTriW
  conjHom := GaussRat.conj
  lenScale := 5
  lenOff := 15
  magLen_le_length := fun w => by
    dsimp only [gaussTriBitLen]
    exact max_le (le_trans (sndWord_length_le _) (fstWord_length_le w))
      (max_le (le_trans (sndWord_length_le _) (le_trans (fstWord_length_le _) (sndWord_length_le w)))
        (le_trans (sndWord_length_le _) (sndWord_length_le w)))
  canon_len_le := isCanonGaussTriW_length_le
  zero_spec := ⟨gaussTri_consts_and_zero_spec.1, gaussTri_consts_and_zero_spec.2.1,
    gaussTri_consts_and_zero_spec.2.2.1⟩
  one_spec := ⟨gaussTri_consts_and_zero_spec.2.2.2.1, gaussTri_consts_and_zero_spec.2.2.2.2.1,
    gaussTri_consts_and_zero_spec.2.2.2.2.2.1⟩
  isZero_iff := gaussTri_consts_and_zero_spec.2.2.2.2.2.2
  neg_spec := fun h => (gaussTri_ops_spec h h).1
  conj_spec := fun h => (gaussTri_ops_spec h h).2.1
  add_spec := fun ha hb => (gaussTri_ops_spec ha hb).2.2.1
  mul_spec := fun ha hb => (gaussTri_ops_spec ha hb).2.2.2

private theorem gaussTriWordModel_isCanon : gaussTriWordModel.isCanon = isCanonGaussTriW := rfl
private theorem gaussTriWordModel_decode : gaussTriWordModel.decode = decodeGaussTriW := rfl
private theorem gaussTriWordModel_isZeroW : gaussTriWordModel.isZeroW = isZeroGaussTriW := rfl
private theorem gaussTriWordModel_magLen : gaussTriWordModel.magLen = gaussTriBitLen := rfl
private theorem gaussTriWordModel_conjHom : gaussTriWordModel.conjHom = GaussRat.conj := rfl

/-- `CorePolyTimeFn` bundle `WordRingCore gaussTriWordModel`. -/
theorem gaussTriWordCore : WordRingCore gaussTriWordModel where
  core_isCanon := fun hf =>
    (core_andW (core_andW (core_andW (core_andW (core_andW (core_unpair_isSome_of hf)
      (core_unpair_isSome_of (core_snd_of hf))) (core_isCanonIntB_of (core_fst_of hf)))
      (core_isCanonIntB_of (core_fst_of (core_snd_of hf)))) (core_isCanonNatB_of (core_snd_of (core_snd_of hf))))
      (core_notW (core_isNil_of (core_snd_of (core_snd_of hf))))).of_eq fun _ => rfl
  core_isZero := core_isZeroGaussTriW_of
  core_neg := core_negGaussTriW_of
  core_conj := core_conjGaussTriW_of
  core_add := core_addGaussTriW_of
  core_mul := core_mulGaussTriW_of

private def thm1PITWord {R : Type} [CommRing R] (M : WordRingModel R)
    (conv : Word → Word) (pow2U w : Word) : Word :=
  let dU := fstWord w; let nU := fstWord (sndWord w)
  let hg := padGatesW M.zeroW M.oneW dU nU (mapRawGatesW conv (sndWord (sndWord w)))
  let hgc := mapHomogGatesW M.conjW hg
  ryserCircuitEvalW M dU pow2U hg hgc

private theorem core_thm1PITWord_of {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) {conv : Word → Word}
    (hConv : ∀ {g : Word → Word}, CorePolyTimeFn g → CorePolyTimeFn (fun u => conv (g u)))
    {fp fw : Word → Word} (hp : CorePolyTimeFn fp) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => thm1PITWord M conv (fp u) (fw u)) := by
  have hd := core_fst_of hw; have hn := core_fst_of (core_snd_of hw); have hgs := core_snd_of (core_snd_of hw)
  have hpad := (core_padAndMapGatesW_of (zeroW := M.zeroW) (oneW := M.oneW) (f := conv) hConv).1 hd hn
    ((core_padAndMapGatesW_of (zeroW := M.zeroW) (oneW := M.oneW) (f := conv) hConv).2.1 hgs)
  have hconj := (core_padAndMapGatesW_of (zeroW := M.zeroW) (oneW := M.oneW) (f := M.conjW) CM.core_conj).2.2 hpad
  exact core_ryserCircuitEvalW_of CM hd hp hpad hconj

private theorem thm1PITWord_spec {R : Type} [CommRing R] (M : WordRingModel R)
    {isExt : Word → Bool} {decExt : Word → R} {conv : Word → Word} {B : Nat}
    (hConv : ∀ {c : Word}, isExt c = true → c.length ≤ B →
      M.isCanon (conv c) = true ∧ M.decode (conv c) = decExt c ∧ M.magLen (conv c) ≤ 2 * B)
    {w : Word} (hv : isValidDepth3W isExt w = true) (hwB : w.length ≤ B) :
    let d := (fstWord w).length
    let Ch := padDepth3Homog (decodeDepth3 decExt w).2.1 d
    let res := thm1PITWord M conv (List.replicate (2 ^ d) true) w
    M.isCanon res = true ∧
    M.decode res = ryserCircuitEvalOnes Ch (Ch.mapRingHom M.conjHom) ∧
    M.magLen res ≤ 16 * (Ch.size + 1) ^ 2 * 2 ^ d * (d + 1) ^ 2 *
        ((fstWord (sndWord w)).length + 2) * (max (2 * B) 5 + 6) := by
  have hrel := padGatesW_rel M hConv hv hwB
  have hconjRel : HomogGatesRel M (max (2 * B) 5) (mapHomogGatesW M.conjW (padGatesW M.zeroW M.oneW (fstWord w)
      (fstWord (sndWord w)) (mapRawGatesW conv (sndWord (sndWord w)))))
      ((padDepth3Homog (decodeDepth3 decExt w).2.1 (fstWord w).length).mapRingHom M.conjHom) := by
    rcases hrel with ⟨gWs, hgEq, hFor⟩
    refine ⟨gWs.map fun gW => pairWord (M.conjW (fstWord gW)) (pairListMap2W (fun lfW _ =>
        pairListMap2W (fun cW _ => M.conjW cW) lfW []) (sndWord gW) []),
      by dsimp only [mapHomogGatesW]; rw [hgEq, pairListMap2W_encode], ?_⟩
    dsimp only [HomogDepth3SPS.mapRingHom]
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hFor.length_eq], fun i hi1 hi2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    have hgi := (List.forall₂_iff_get.mp hFor).2 i (by simpa using hi1) (by simpa using hi2)
    simp only [List.get_eq_getElem] at hgi
    rcases hgi with ⟨hcC, hcD, hcM, lfs, hls, hlen, hlS⟩
    have hcCj := M.conj_spec hcC
    refine ⟨by rw [fstWord_pairWord]; exact hcCj.1,
      by rw [fstWord_pairWord, hcCj.2.1, hcD],
      by rw [fstWord_pairWord]; exact le_trans hcCj.2.2 hcM,
      lfs.map fun lfW => pairListMap2W (fun cW _ => M.conjW cW) lfW [],
      by rw [sndWord_pairWord, hls, pairListMap2W_encode], by simp [hlen], fun j => ?_⟩
    rcases hlS j with ⟨cs, hcs, hcsL, hcsS⟩
    refine ⟨cs.map M.conjW, ?_, by simp [hcsL], fun k => ?_⟩
    · have hj : j.val < lfs.length := by rw [hlen]; exact j.isLt
      have hlget : (lfs.map fun lfW => pairListMap2W (fun cW _ => M.conjW cW) lfW []).getD j.val [] =
          pairListMap2W (fun cW _ => M.conjW cW) (lfs.getD j.val []) [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, Option.getD_some]
      rw [hlget, hcs, pairListMap2W_encode]
    · have hkL : k.val < cs.length := by rw [hcsL]; exact k.isLt
      have hkc : (cs.map M.conjW).getD k.val [] = M.conjW (cs.getD k.val []) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hkL, Option.map_some, Option.getD_some, Option.getD_some]
      have hs := hcsS k; have hcj := M.conj_spec hs.1
      rw [hkc]; exact ⟨hcj.1, by rw [hcj.2.1, hs.2.1], le_trans hcj.2.2 hs.2.2⟩
  have hev := ryserCircuitEvalW_spec M hrel hconjRel
  have hhv := hv; dsimp only [isValidDepth3W] at hhv; simp only [Bool.and_eq_true] at hhv
  have hdEq : fstWord w = List.replicate (fstWord w).length true := (isAllTrueW_iff _).mp hhv.1.1.1.2
  dsimp only [thm1PITWord] at hev ⊢; rw [← hdEq] at hev
  have hsEq : 16 * ((padDepth3Homog (decodeDepth3 decExt w).2.1 (fstWord w).length).size + 1) *
      (((padDepth3Homog (decodeDepth3 decExt w).2.1 (fstWord w).length).mapRingHom M.conjHom).size + 1) =
      16 * ((padDepth3Homog (decodeDepth3 decExt w).2.1 (fstWord w).length).size + 1) ^ 2 := by
    simp only [HomogDepth3SPS.size, HomogDepth3SPS.mapRingHom, List.length_map, sq, mul_assoc]
  rw [hsEq, Nat.add_assoc] at hev
  exact hev

/-- Encode `(n, C, d)` over `ℚ` into self-delimiting binary word with `leadingOnes = d`. -/
def encodeDepth3RatW (n : Nat) (C : Depth3SPS ℚ n) (d : Nat) : Word :=
  encodeDepth3W encodeRatB n C d

/-- Encode `(n, C, d)` over `ℚ(i)` into self-delimiting binary word with `leadingOnes = d`. -/
def encodeDepth3GaussRatW (n : Nat) (C : Depth3SPS GaussRat n) (d : Nat) : Word :=
  encodeDepth3W encodeGaussRatB n C d

/-- General-`d` white-box PIT language over encoded `ℚ` depth-3 circuits. -/
def depth3RatPITLang (w : Word) : Bool :=
  isValidDepth3W isCanonRatB w &&
    acdm18Thm1RatPIT (decodeDepth3 decodeRatB w).2.1 (decodeDepth3 decodeRatB w).2.2

/-- Polynomial-time slice language (`d ≤ c * Nat.log2 (n + 2)`) for `Theorem 1` over `ℚ`. -/
def depth3RatSliceLang (c : Nat) (w : Word) : Bool :=
  depth3RatPITLang w &&
    unaryLe (fstWord w) (List.replicate (c * Nat.log2 ((fstWord (sndWord w)).length + 2)) true)

/-- General-`d` white-box PIT language over encoded `ℚ(i)` depth-3 circuits. -/
def depth3GaussRatPITLang (w : Word) : Bool :=
  isValidDepth3W isCanonGaussRatB w &&
    acdm18Thm1GaussRatPIT (decodeDepth3 decodeGaussRatB w).2.1 (decodeDepth3 decodeGaussRatB w).2.2

/-- Polynomial-time slice language (`d ≤ c * Nat.log2 (n + 2)`) for `Theorem 1` over `ℚ(i)`. -/
def depth3GaussRatSliceLang (c : Nat) (w : Word) : Bool :=
  depth3GaussRatPITLang w &&
    unaryLe (fstWord w) (List.replicate (c * Nat.log2 ((fstWord (sndWord w)).length + 2)) true)

/-- Any valid `Depth3SPS` encoding with degree bound `d` satisfies `isValidDepth3W`. -/
theorem isValidDepth3W_encodeDepth3W {R : Type} (isSc : Word → Bool) (enc : R → Word)
    (hSc : ∀ r : R, isSc (enc r) = true) {n d : Nat} (C : Depth3SPS R n) (hd : C.HasProdDegreeBound d) :
    isValidDepth3W isSc (encodeDepth3W enc n C d) = true := by
  have hallR : ∀ m : Nat, isAllTrueW (List.replicate m true) = true := fun m =>
    (isAllTrueW_iff _).mpr (by simp)
  dsimp only [isValidDepth3W, encodeDepth3W]
  simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
    hallR, Bool.true_and, Bool.and_true]
  rw [pairListAllW_iff]
  refine ⟨C.gates.map (encodeGateW enc n), rfl, fun gW hgW => ?_⟩
  rcases List.mem_map.mp hgW with ⟨G, hGm, rfl⟩
  dsimp only [isValidGateW, encodeGateW]
  simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord, hSc, Bool.true_and,
    Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, ?_⟩
  · cases he : (unaryTailSubW (true :: List.replicate d true)
        (encodePairList (G.factors.map (encodeLFW enc n)))).isEmpty
    · rfl
    · exfalso
      rw [show true :: List.replicate d true = List.replicate (d + 1) true from rfl] at he
      have hle := (unaryTailSubW_isEmpty_iff (d + 1) _).mp he
      have := hd G hGm; simp at hle; omega
  · rw [pairListAllW_iff]
    refine ⟨G.factors.map (encodeLFW enc n), rfl, fun lfW hlfW => ?_⟩
    rcases List.mem_map.mp hlfW with ⟨L, _, rfl⟩
    dsimp only [isValidLFW, encodeLFW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord, hSc, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [pairListAllW_iff]; exact ⟨_, rfl, fun cW hcW => by rcases List.mem_map.mp hcW with ⟨i, _, rfl⟩; exact hSc _⟩
    · cases he : (unaryTailSubW (true :: List.replicate n true) _).isEmpty
      · rfl
      · exfalso
        rw [show true :: List.replicate n true = List.replicate (n + 1) true from rfl] at he
        have hle := (unaryTailSubW_isEmpty_iff (n + 1) _).mp he
        simp at hle
    · exact (unaryTailSubW_isEmpty_iff n _).mpr (by simp)

/-- Left-inverse law `decodeDepth3 dec (encodeDepth3W enc n C d) = ⟨n, C, d⟩`. -/
theorem decodeDepth3_encodeDepth3W {R : Type} (enc : R → Word) (dec : Word → R)
    (hdec : ∀ r, dec (enc r) = r) {n d : Nat} (C : Depth3SPS R n) :
    decodeDepth3 dec (encodeDepth3W enc n C d) = ⟨n, C, d⟩ := by
  have hmap_self : ∀ {α : Type} (f : α → α) (l : List α), (∀ x ∈ l, f x = x) → l.map f = l := by
    intro α f l hl; induction l with
    | nil => rfl
    | cons a tl ih => simp [hl a List.mem_cons_self, ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
  dsimp only [decodeDepth3, encodeDepth3W]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    List.length_replicate, List.length_replicate, decodePairList_encode, Option.getD_some, List.map_map]
  have hgates : C.gates.map (decodeGate dec n ∘ encodeGateW enc n) = C.gates := by
    refine hmap_self _ _ fun G _ => ?_
    dsimp only [Function.comp_apply, decodeGate, encodeGateW]
    rw [fstWord_pairWord, sndWord_pairWord, decodePairList_encode, Option.getD_some, List.map_map, hdec]
    congr 1; refine hmap_self _ _ fun L _ => ?_
    dsimp only [Function.comp_apply, decodeLF, encodeLFW]
    rw [fstWord_pairWord, sndWord_pairWord, decodePairList_encode, Option.getD_some, hdec]
    congr 1; funext i; simp [List.getD_eq_getElem?_getD, i.isLt, hdec]
  cases C; exact congrArg (fun gs => (⟨n, { gates := gs }, d⟩ : Sigma fun m => Depth3SPS R m × Nat)) hgates

/-- **`Theorem 1` over `ℚ` (Bit-Length Bounded + `BMDecidableInP` ∧ `InBM_P` on `d ≤ c * log₂(n + 2)`):**
For any fixed `c`, `depth3RatSliceLang c` is in both `BMDecidableInP` and `InBM_P`, and decides
`C.toMvPoly = 0` on every `encodeDepth3RatW n C d` with `C.HasProdDegreeBound d` and
`d ≤ c * Nat.log2 (n + 2)`. -/
theorem acdm18_thm1_rat_in_BM_P (c : Nat) :
    (BMDecidableInP (depth3RatSliceLang c) ∧ PNP.ClockedAlternationCore.InBM_P (depth3RatSliceLang c)) ∧
    (∀ {n d : Nat} (C : Depth3SPS ℚ n), C.HasProdDegreeBound d → d ≤ c * Nat.log2 (n + 2) →
      (depth3RatSliceLang c (encodeDepth3RatW n C d) = true ↔ C.toMvPoly = 0)) := by
  have hd := core_fst; have hr := core_snd; have hn := core_fst_of hr
  have hlog : CorePolyTimeFn (fun w => List.replicate (c * Nat.log2 ((fstWord (sndWord w)).length + 2)) true) :=
    (core_unaryConstMul c (core_unaryLog2Plus2W_of hn)).of_eq fun w => by
      rw [unaryLog2Plus2W_eq_length, List.length_replicate]
  have hcap : CorePolyTimeFn (fun w => List.replicate (((fstWord (sndWord w)).length + 2) ^ c) true) :=
    (core_unaryConstPow c (core_consBit_of (core_consBit_of hn true) true)).of_eq fun w => by simp
  have hpow := core_unaryPow2Clamped_of hcap hd
  have hdec := ratWordCore.core_isZero (core_thm1PITWord_of ratWordCore (conv := id) (fun {_} hf => hf) hpow core_id)
  refine ⟨bothBM_of_corePolyTimeFn ((core_andW (core_andW (core_isValidDepth3W_of (core_isCanonRatB_of core_id) core_id)
      hdec) (core_unaryLe hd hlog)).of_eq fun w => ?_), fun {n d} C hdC hlogd => ?_⟩
  · dsimp only [depth3RatSliceLang, depth3RatPITLang]; rw [unaryLe_eq]
    by_cases hv : isValidDepth3W isCanonRatB w = true
    · by_cases hsl : (fstWord w).length ≤ c * Nat.log2 ((fstWord (sndWord w)).length + 2)
      · have hle2 := two_pow_le_pow_of_le_mul_log2 hsl
        have hpos : 1 ≤ (List.replicate (((fstWord (sndWord w)).length + 2) ^ c) true).length := by
          rw [List.length_replicate]; exact Nat.pow_pos (by omega)
        have hp2 := unaryPow2Clamped_eq_of_le _ (fstWord w) hpos (by rw [List.length_replicate]; exact hle2)
        have hthm := thm1PITWord_spec ratWordModel (decExt := decodeRatB) (conv := id) (B := w.length)
          (fun hc hl => by
            rw [ratWordModel_isCanon, ratWordModel_decode, ratWordModel_magLen]
            exact ⟨hc, rfl, le_trans (ratMagBitLen_le_length _) (by dsimp only [id]; omega)⟩) hv le_rfl
        have heq0 : acdm18Thm1RatPIT (decodeDepth3 decodeRatB w).2.1 (decodeDepth3 decodeRatB w).2.2 =
            ratWordModel.isZeroW (thm1PITWord ratWordModel id (List.replicate (2 ^ (fstWord w).length) true) w) := by
          have hmapid : (padDepth3Homog (decodeDepth3 decodeRatB w).2.1 (fstWord w).length).mapRingHom (RingHom.id ℚ) =
              padDepth3Homog (decodeDepth3 decodeRatB w).2.1 (fstWord w).length := by
            cases padDepth3Homog (decodeDepth3 decodeRatB w).2.1 (fstWord w).length; simp [HomogDepth3SPS.mapRingHom]
          have hdec0 := hthm.2.1; rw [ratWordModel_conjHom, hmapid] at hdec0
          dsimp only [acdm18Thm1RatPIT]
          rw [Bool.eq_iff_iff, decide_eq_true_eq, ratWordModel.isZero_iff hthm.1, hdec0]
          rfl
        simp only [hv, hsl, Bool.true_and, List.length_replicate, hp2, heq0]
      · simp only [hv, List.length_replicate, decide_eq_false hsl, Bool.true_and, Bool.and_false]
    · simp only [hv, Bool.false_and]
  · have hv := isValidDepth3W_encodeDepth3W isCanonRatB encodeRatB isCanonRatB_encodeRatB C hdC
    have hde := decodeDepth3_encodeDepth3W encodeRatB decodeRatB decodeRatB_encodeRatB C (d := d)
    have hle : unaryLe (fstWord (encodeDepth3RatW n C d))
        (List.replicate (c * Nat.log2 ((fstWord (sndWord (encodeDepth3RatW n C d))).length + 2)) true) = true := by
      rw [unaryLe_eq]; simp [encodeDepth3RatW, encodeDepth3W, fstWord_pairWord, sndWord_pairWord, hlogd]
    simp only [depth3RatSliceLang, depth3RatPITLang, encodeDepth3RatW] at *
    rw [hv, hle, hde]; simp [acdm18_thm1_rat_pit C hdC]

/-- **`Theorem 1` over `ℚ` (General-`d` Uniform FPT `BinaryMachine`):** compiles into a clocked
`BinaryMachine.Program` running in `C * 2 ^ (K * leadingOnes w) * (w.length + 2) ^ K` steps. -/
theorem acdm18_thm1_rat_fpt_bm :
    ∃ (p : PNP.BinaryMachine.Program) (C K : Nat),
      ∀ w : Word, bmEvaluate p w (C * 2 ^ (K * leadingOnes w) * (w.length + 2) ^ K) =
        some (depth3RatPITLang w) := by
  let coreDec : Word → Word := fun u =>
    [isValidDepth3W isCanonRatB (fstWord u) &&
      ratWordModel.isZeroW (thm1PITWord ratWordModel id (sndWord u) (fstWord u))]
  have hCore : CorePolyTimeFn coreDec :=
    (core_andW (core_isValidDepth3W_of (core_isCanonRatB_of core_id) core_fst)
      (ratWordCore.core_isZero (core_thm1PITWord_of ratWordCore (conv := id)
        (fun {_} hf => hf) core_snd core_fst))).of_eq fun _ => rfl
  refine fptWrapLeadingOnes depth3RatPITLang coreDec hCore fun w => ?_
  dsimp only [coreDec, depth3RatPITLang]; rw [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  by_cases hv : isValidDepth3W isCanonRatB w = true
  · have hhv := hv; dsimp only [isValidDepth3W] at hhv; simp only [Bool.and_eq_true] at hhv
    have hdEq : fstWord w = List.replicate (fstWord w).length true := (isAllTrueW_iff _).mp hhv.1.1.1.2
    have hpw : w = pairWord (List.replicate (fstWord w).length true) (sndWord w) := by
      rw [← hdEq]; exact (sa_pairWord_fst_snd_eq hhv.1.1.1.1).symm
    have hlead : leadingOnes w = (fstWord w).length := by
      rw [hpw, leadingOnes_pairWord_replicate, fstWord_pairWord, List.length_replicate]
    have hthm := thm1PITWord_spec ratWordModel (decExt := decodeRatB) (conv := id) (B := w.length)
      (fun hc hl => by
        rw [ratWordModel_isCanon, ratWordModel_decode, ratWordModel_magLen]
        exact ⟨hc, rfl, le_trans (ratMagBitLen_le_length _) (by dsimp only [id]; omega)⟩) hv le_rfl
    have hdec := hthm.2.1; rw [ratWordModel_conjHom] at hdec
    have hmapid : (padDepth3Homog (decodeDepth3 decodeRatB w).2.1 (fstWord w).length).mapRingHom (RingHom.id ℚ) =
        padDepth3Homog (decodeDepth3 decodeRatB w).2.1 (fstWord w).length := by
      cases padDepth3Homog (decodeDepth3 decodeRatB w).2.1 (fstWord w).length; simp [HomogDepth3SPS.mapRingHom]
    rw [hmapid] at hdec
    have hz := ratWordModel.isZero_iff hthm.1
    rw [Bool.eq_iff_iff]; simp only [hv, Bool.true_and, hlead, acdm18Thm1RatPIT]
    rw [decide_eq_true_eq, hz, hdec]; rfl
  · simp [hv]

/-- **`Theorem 1` over `ℚ(i)` (Additive Bit-Length Bounded + `BMDecidableInP` ∧ `InBM_P` on
`d ≤ c * log₂(n + 2)` + General-`d` Uniform FPT):** exposes both the polynomial-time slice and
the general-`d` `2 ^ (O(d)) * poly` FPT `BinaryMachine` over Gaussian rationals. -/
theorem acdm18_thm1_gaussRat_in_BM_P_and_fpt (c : Nat) :
    (BMDecidableInP (depth3GaussRatSliceLang c) ∧
      PNP.ClockedAlternationCore.InBM_P (depth3GaussRatSliceLang c)) ∧
    (∀ {n d : Nat} (C : Depth3SPS GaussRat n), C.HasProdDegreeBound d → d ≤ c * Nat.log2 (n + 2) →
      (depth3GaussRatSliceLang c (encodeDepth3GaussRatW n C d) = true ↔ C.toMvPoly = 0)) ∧
    (∃ (p : PNP.BinaryMachine.Program) (C K : Nat),
      ∀ w : Word, bmEvaluate p w (C * 2 ^ (K * leadingOnes w) * (w.length + 2) ^ K) =
        some (depth3GaussRatPITLang w)) := by
  have hConv : ∀ {w cW : Word}, isCanonGaussRatB cW = true → cW.length ≤ w.length →
      gaussTriWordModel.isCanon (toGaussTriW cW) = true ∧
      gaussTriWordModel.decode (toGaussTriW cW) = decodeGaussRatB cW ∧
      gaussTriWordModel.magLen (toGaussTriW cW) ≤ 2 * w.length := fun {w cW} hc hl => by
    rw [gaussTriWordModel_isCanon, gaussTriWordModel_decode, gaussTriWordModel_magLen]
    let ts := toGaussTriW_spec hc
    exact ⟨ts.1, ts.2.1, le_trans ts.2.2 (by have := gaussRatMagBitLen_le_length cW; omega)⟩
  have hd := core_fst; have hn := core_fst_of core_snd
  have hlog : CorePolyTimeFn (fun w => List.replicate (c * Nat.log2 ((fstWord (sndWord w)).length + 2)) true) :=
    (core_unaryConstMul c (core_unaryLog2Plus2W_of hn)).of_eq fun w => by
      rw [unaryLog2Plus2W_eq_length, List.length_replicate]
  have hcap : CorePolyTimeFn (fun w => List.replicate (((fstWord (sndWord w)).length + 2) ^ c) true) :=
    (core_unaryConstPow c (core_consBit_of (core_consBit_of hn true) true)).of_eq fun w => by simp
  have hpow := core_unaryPow2Clamped_of hcap hd
  have hdec := gaussTriWordCore.core_isZero
    (core_thm1PITWord_of gaussTriWordCore (conv := toGaussTriW) (fun {_} hf => core_toGaussTriW_of hf) hpow core_id)
  refine ⟨bothBM_of_corePolyTimeFn ((core_andW (core_andW
      (core_isValidDepth3W_of (core_isCanonGaussRatB_of core_id) core_id) hdec) (core_unaryLe hd hlog)).of_eq
      fun w => ?_), fun {n d} C hdC hlogd => ?_, ?_⟩
  · dsimp only [depth3GaussRatSliceLang, depth3GaussRatPITLang]; rw [unaryLe_eq]
    by_cases hv : isValidDepth3W isCanonGaussRatB w = true
    · by_cases hsl : (fstWord w).length ≤ c * Nat.log2 ((fstWord (sndWord w)).length + 2)
      · have hpos : 1 ≤ (List.replicate (((fstWord (sndWord w)).length + 2) ^ c) true).length := by
          rw [List.length_replicate]; exact Nat.pow_pos (by omega)
        have hp2 := unaryPow2Clamped_eq_of_le _ (fstWord w) hpos
          (by rw [List.length_replicate]; exact two_pow_le_pow_of_le_mul_log2 hsl)
        have hthm := thm1PITWord_spec gaussTriWordModel (decExt := decodeGaussRatB) (conv := toGaussTriW)
          (B := w.length) (fun hc hl => hConv hc hl) hv le_rfl
        have hz := gaussTriWordModel.isZero_iff hthm.1
        have heq0 : acdm18Thm1GaussRatPIT (decodeDepth3 decodeGaussRatB w).2.1 (decodeDepth3 decodeGaussRatB w).2.2 =
            gaussTriWordModel.isZeroW (thm1PITWord gaussTriWordModel toGaussTriW
              (List.replicate (2 ^ (fstWord w).length) true) w) := by
          dsimp only [acdm18Thm1GaussRatPIT]
          rw [Bool.eq_iff_iff, decide_eq_true_eq, hz, hthm.2.1, gaussTriWordModel_conjHom]; rfl
        simp only [hv, hsl, Bool.true_and, List.length_replicate, hp2, heq0]
      · simp only [hv, List.length_replicate, decide_eq_false hsl, Bool.true_and, Bool.and_false]
    · simp only [hv, Bool.false_and]
  · have hv := isValidDepth3W_encodeDepth3W isCanonGaussRatB encodeGaussRatB isCanonGaussRatB_encodeGaussRatB C hdC
    have hde := decodeDepth3_encodeDepth3W encodeGaussRatB decodeGaussRatB decodeGaussRatB_encodeGaussRatB C (d := d)
    have hle : unaryLe (fstWord (encodeDepth3GaussRatW n C d))
        (List.replicate (c * Nat.log2 ((fstWord (sndWord (encodeDepth3GaussRatW n C d))).length + 2)) true) = true := by
      rw [unaryLe_eq]; simp [encodeDepth3GaussRatW, encodeDepth3W, fstWord_pairWord, sndWord_pairWord, hlogd]
    simp only [depth3GaussRatSliceLang, depth3GaussRatPITLang, encodeDepth3GaussRatW] at *
    rw [hv, hle, hde]; simp [acdm18_thm1_gaussRat_pit C hdC]
  · let coreDec : Word → Word := fun u =>
      [isValidDepth3W isCanonGaussRatB (fstWord u) &&
        gaussTriWordModel.isZeroW (thm1PITWord gaussTriWordModel toGaussTriW (sndWord u) (fstWord u))]
    have hCore : CorePolyTimeFn coreDec :=
      (core_andW (core_isValidDepth3W_of (core_isCanonGaussRatB_of core_id) core_fst)
        (gaussTriWordCore.core_isZero (core_thm1PITWord_of gaussTriWordCore (conv := toGaussTriW)
          (fun {_} hf => core_toGaussTriW_of hf) core_snd core_fst))).of_eq fun _ => rfl
    refine fptWrapLeadingOnes depth3GaussRatPITLang coreDec hCore fun w => ?_
    dsimp only [coreDec, depth3GaussRatPITLang]; rw [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
    by_cases hv : isValidDepth3W isCanonGaussRatB w = true
    · have hhv := hv; dsimp only [isValidDepth3W] at hhv; simp only [Bool.and_eq_true] at hhv
      have hdEq : fstWord w = List.replicate (fstWord w).length true := (isAllTrueW_iff _).mp hhv.1.1.1.2
      have hpw : w = pairWord (List.replicate (fstWord w).length true) (sndWord w) := by
        rw [← hdEq]; exact (sa_pairWord_fst_snd_eq hhv.1.1.1.1).symm
      have hlead : leadingOnes w = (fstWord w).length := by
        rw [hpw, leadingOnes_pairWord_replicate, fstWord_pairWord, List.length_replicate]
      have hthm := thm1PITWord_spec gaussTriWordModel (decExt := decodeGaussRatB) (conv := toGaussTriW)
        (B := w.length) (fun hc hl => hConv hc hl) hv le_rfl
      have hz := gaussTriWordModel.isZero_iff hthm.1
      rw [Bool.eq_iff_iff]; simp only [hv, Bool.true_and, hlead, acdm18Thm1GaussRatPIT]
      rw [decide_eq_true_eq, hz, hthm.2.1, gaussTriWordModel_conjHom]; rfl
    · simp [hv]

/-! ## Section 2: Uniform `BinaryMachine` Realization of `Theorem 2` (`ZMod p`, `d < p`) -/

/-- For `i < xs.length`, `xs.getD i d₀` equals `xs[i]`. -/
theorem list_getD_eq_getElem {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (d₀ : α) :
    xs.getD i d₀ = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- For `i < xs.length`, `(xs.map f).getD i d₂` equals `f (xs.getD i d₁)`. -/
theorem list_getD_map_lt {α β : Type} (f : α → β) (xs : List α) {i : Nat} (hi : i < xs.length)
    (d₁ : α) (d₂ : β) : (xs.map f).getD i d₂ = f (xs.getD i d₁) := by
  rw [list_getD_eq_getElem (xs.map f) (by simp [hi]), List.getElem_map, list_getD_eq_getElem xs hi]

/-- Every valid `isValidDepth3W` word has `leadingOnes w = (fstWord w).length`. -/
theorem leadingOnes_of_valid {isSc : Word → Bool} {w : Word} (hv : isValidDepth3W isSc w = true) :
    leadingOnes w = (fstWord w).length := by
  dsimp only [isValidDepth3W] at hv; simp only [Bool.and_eq_true] at hv
  have hdEq : fstWord w = List.replicate (fstWord w).length true := (isAllTrueW_iff _).mp hv.1.1.1.2
  have hpw : w = pairWord (List.replicate (fstWord w).length true) (sndWord w) := by
    rw [← hdEq]; exact (sa_pairWord_fst_snd_eq hv.1.1.1.1).symm
  rw [hpw, leadingOnes_pairWord_replicate, fstWord_pairWord, List.length_replicate]

/-- Sign parity characterization `(-1 : R) ^ k = if decide (k % 2 = 1) then -1 else 1`. -/
theorem neg_one_pow_parity {R : Type} [CommRing R] (k : Nat) :
    (-1 : R) ^ k = if decide (k % 2 = 1) then -1 else 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · rw [show decide (k % 2 = 1) = false by simp [h0], ← Nat.div_add_mod k 2, h0, pow_add, pow_mul, neg_one_sq]; simp
  · rw [show decide (k % 2 = 1) = true by simp [h1], ← Nat.div_add_mod k 2, h1, pow_add, pow_mul, neg_one_sq]; simp

/-- Choice-free width-`C.size * 2 ^ d` homogeneous noncommutative ABP computing `spsSymmNCPoly C`
by indexing Ryser subsets via `bitmaskFinset d sIdx.val`. -/
def bitmaskSymmHomogNCABP {R : Type} [CommRing R] {n d : Nat}
    (C : HomogDepth3SPS R n d) : HomogNCABP R n d (C.size * 2 ^ d) :=
  let blocks : Fin (C.gates.length * 2 ^ d) → HomogNCABP R n d 1 := fun p =>
    let idx := (finProdFinEquiv (m := C.gates.length) (n := 2 ^ d)).symm p
    ryserSingleBlock (C.gates.get idx.1) (bitmaskFinset d idx.2.val)
  castWidth (show C.gates.length * 2 ^ d * 1 = C.size * 2 ^ d from by simp [HomogDepth3SPS.size])
    (HomogNCABP.directSum blocks)

/-- Soundness of choice-free `bitmaskSymmHomogNCABP`: its formal noncommutative polynomial equals
`spsSymmNCPoly C`. -/
theorem bitmaskSymmHomogNCABP_evalFormal {R : Type} [CommRing R] {n d : Nat}
    (C : HomogDepth3SPS R n d) :
    (bitmaskSymmHomogNCABP C).evalFormal = PNP.ACDM18Depth3NonCommABPPIT.spsSymmNCPoly C := by
  classical
  unfold bitmaskSymmHomogNCABP
  rw [evalFormal_castWidth, HomogNCABP.evalFormal_directSum]
  trans ∑ idx : Fin C.gates.length × Fin (2 ^ d),
    (ryserSingleBlock (C.gates.get idx.1) (bitmaskFinset d idx.2.val)).evalFormal
  · exact Fintype.sum_equiv (finProdFinEquiv (m := C.gates.length) (n := 2 ^ d)).symm _ _ fun _ => rfl
  rw [Fintype.sum_prod_type]
  have hgate : ∀ gIdx : Fin C.gates.length,
      (∑ sIdx : Fin (2 ^ d), (ryserSingleBlock (C.gates.get gIdx) (bitmaskFinset d sIdx.val)).evalFormal) =
      PNP.ACDM18Depth3NonCommABPPIT.gateSymmNCPoly (C.gates.get gIdx) := fun gIdx => by
    let G := C.gates.get gIdx
    trans ∑ S : Finset (Fin d), (ryserSingleBlock G S).evalFormal
    · exact Fintype.sum_equiv (finTwoPowEquivFinset d) _ _ fun _ => rfl
    simp_rw [ryserSingleBlock_evalFormal]
    let B : Fin d → Fin d → PNP.NonCommutativeFormulaAndABP.NCPoly R n :=
      fun _ j => PNP.ACDM18Depth3NonCommABPPIT.homogLFToNCPoly (G.factors j)
    have hperm : ∀ S : Finset (Fin d), ((List.finRange d).map fun i => ∑ j ∈ S, B i j).prod =
        (∑ j ∈ S, PNP.ACDM18Depth3NonCommABPPIT.homogLFToNCPoly (G.factors j)) ^ d := fun S => by
      rw [show (List.finRange d).map (fun i => ∑ j ∈ S, B i j) =
        List.replicate d (∑ j ∈ S, PNP.ACDM18Depth3NonCommABPPIT.homogLFToNCPoly (G.factors j)) from
        List.ext_getElem (by simp) fun _ _ _ => by simp [B], List.prod_replicate]
    have hryser := PNP.ACDM18ScaledHadamardRyserCore.lemma1_nc_ryser_eq B
    unfold PNP.ACDM18ScaledHadamardRyserCore.ncPerm PNP.ACDM18ScaledHadamardRyserCore.ncRyser at hryser
    simp_rw [hperm] at hryser
    have hpull : (∑ S : Finset (Fin d), PNP.NonCommutativeFormulaAndABP.ncC (G.coeff * (-1 : R) ^ (d - S.card)) *
        (∑ j ∈ S, PNP.ACDM18Depth3NonCommABPPIT.homogLFToNCPoly (G.factors j)) ^ d) =
        PNP.NonCommutativeFormulaAndABP.ncC G.coeff * ∑ S : Finset (Fin d),
          (-1 : PNP.NonCommutativeFormulaAndABP.NCPoly R n) ^ (d - S.card) *
            (∑ j ∈ S, PNP.ACDM18Depth3NonCommABPPIT.homogLFToNCPoly (G.factors j)) ^ d := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_mul, mul_assoc]; congr 1; simp [map_pow]
    rw [hpull, ← hryser, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
  rw [Finset.sum_congr rfl fun gIdx _ => hgate gIdx]
  unfold PNP.ACDM18Depth3NonCommABPPIT.spsSymmNCPoly
  rw [show C.gates.map PNP.ACDM18Depth3NonCommABPPIT.gateSymmNCPoly =
    List.ofFn (fun gIdx : Fin C.gates.length => PNP.ACDM18Depth3NonCommABPPIT.gateSymmNCPoly (C.gates.get gIdx)) from
    List.ext_getElem (by simp) fun _ _ _ => by simp [List.get_eq_getElem], Fin.sum_ofFn]

/-- Choice-free `bitmaskSymmHomogNCABP` yields the exact same `razShpilkaZeroTest` verdict as
`symmHomogNCABP`. -/
theorem razShpilkaZeroTest_bitmaskSymmHomogNCABP_eq {F : Type} [Field F] [DecidableEq F]
    {n d : Nat} (C : HomogDepth3SPS F n d) :
    razShpilkaZeroTest (bitmaskSymmHomogNCABP C) = razShpilkaZeroTest (symmHomogNCABP C) := by
  rw [Bool.eq_iff_iff, raz_shpilka_ncabp_zero_iff, raz_shpilka_ncabp_zero_iff,
    bitmaskSymmHomogNCABP_evalFormal, symmHomogNCABP_evalFormal]

/-- A canonical `ZMod p` word is empty iff its decoded residue in `ZMod p` is `0`. -/
theorem isCanonZModB_isEmpty_iff {p : Nat} (hp : Nat.Prime p) {pW aW : Word}
    (hpD : decodeNatB pW = p) (ha : isCanonZModB pW aW = true) :
    aW.isEmpty = true ↔ decodeZModB p aW = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only [isCanonZModB] at ha; simp only [Bool.and_eq_true, ltNatB_iff, hpD] at ha
  constructor
  · intro he; rw [List.isEmpty_iff.mp he]; simp [decodeZModB]
  · intro hz
    have hd0 : decodeNatB aW = 0 := by
      have hdvd := (ZMod.natCast_eq_zero_iff (decodeNatB aW) p).mp hz
      by_contra hne; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
    have heq := eq_of_isCanonNatB_decode_eq ha.1 (isCanonNatB_encodeNatB 0)
      (hd0.trans (decodeNatB_encodeNatB 0).symm)
    simp [heq, encodeNatB]

/-- Concrete `WordRingModel (ZMod p)` backed by canonical `ZMod p` word arithmetic (`p.Prime`). -/
def zmodWordModel (p : Nat) [Fact p.Prime] : WordRingModel (ZMod p) where
  isCanon := isCanonZModB (encodeNatB p); decode := decodeZModB p; magLen := fun _ => 0
  zeroW := []; oneW := [true]; isZeroW := fun w => w.isEmpty
  negW := negZModB (encodeNatB p); conjW := id
  addW := addZModB (encodeNatB p); mulW := mulZModB (encodeNatB p); conjHom := RingHom.id (ZMod p)
  lenScale := 0; lenOff := (encodeNatB p).length
  magLen_le_length := fun _ => Nat.zero_le _
  canon_len_le := fun h => by simpa using isCanonZModB_length_le h
  zero_spec := ⟨by simp [isCanonZModB, isCanonNatB, ltNatB_iff, decodeNatB_encodeNatB, (Fact.out : Nat.Prime p).pos],
    by simp [decodeZModB], by decide⟩
  one_spec := ⟨by simp [isCanonZModB, isCanonNatB, ltNatB_iff, decodeNatB_encodeNatB, (Fact.out : Nat.Prime p).one_lt],
    by simp [decodeZModB], by decide⟩
  isZero_iff := fun h => isCanonZModB_isEmpty_iff Fact.out (decodeNatB_encodeNatB p) h
  neg_spec := fun h => let s :=
    (zmod_word_ops_spec Fact.out (isCanonNatB_encodeNatB p) (decodeNatB_encodeNatB p) h h).2.1
    ⟨s.1, s.2.2, le_rfl⟩
  conj_spec := fun h => ⟨h, rfl, le_rfl⟩
  add_spec := fun ha hb => let s :=
    (zmod_word_ops_spec Fact.out (isCanonNatB_encodeNatB p) (decodeNatB_encodeNatB p) ha hb).1
    ⟨s.1, s.2.2, by decide⟩
  mul_spec := fun ha hb => let s :=
    (zmod_word_ops_spec Fact.out (isCanonNatB_encodeNatB p) (decodeNatB_encodeNatB p) ha hb).2.2.2.1
    ⟨s.1, s.2.2, by decide⟩

/-- Definitional zero word `[]` of `zmodWordModel p`. -/
theorem zmodWordModel_zeroW (p : Nat) [Fact p.Prime] : (zmodWordModel p).zeroW = [] := rfl
/-- Definitional unit word `[true]` of `zmodWordModel p`. -/
theorem zmodWordModel_oneW (p : Nat) [Fact p.Prime] : (zmodWordModel p).oneW = [true] := rfl

/-- `CorePolyTimeFn` bundle `WordRingCore (zmodWordModel p)`. -/
theorem zmodWordCore (p : Nat) [Fact p.Prime] : WordRingCore (zmodWordModel p) where
  core_isCanon := fun hf => core_isCanonZModB_of (core_const (encodeNatB p)) hf
  core_isZero := core_isNil_of
  core_neg := fun hf => core_negZModB_of (core_const (encodeNatB p)) hf
  core_conj := fun hf => hf
  core_add := fun ha hb => core_addZModB_of (core_const (encodeNatB p)) ha hb
  core_mul := fun ha hb => core_mulZModB_of (core_const (encodeNatB p)) ha hb

private theorem modNatB_length_le (a m : Word) : (modNatB a m).length ≤ m.length := (modNatB_spec a m).2.1

/-- Word-length bounds for canonical `ZMod p` arithmetic (`addZModB`, `negZModB`, `subZModB`, `mulZModB`, `invZModB`).
-/
theorem zmod_ops_length_le (pW a b : Word) :
    (addZModB pW a b).length ≤ pW.length ∧ (negZModB pW a).length ≤ pW.length ∧
    (subZModB pW a b).length ≤ pW.length ∧ (mulZModB pW a b).length ≤ pW.length ∧
    (invZModB pW a).length ≤ pW.length := by
  have hmp : ∀ e, (modPowNatB a e pW).length ≤ pW.length := fun e => by
    have hgen : ∀ (xs acc : Word), acc.length ≤ pW.length → (xs.foldl (modPowStepW a pW) acc).length ≤ pW.length := by
      intro xs; induction xs with
      | nil => intro _ h; exact h
      | cons bit _ ih => intro _ _; exact ih _ (by cases bit <;> simp [modPowStepW, modNatB_length_le])
    exact hgen e.reverse (modNatB [true] pW) (modNatB_length_le [true] pW)
  refine ⟨modNatB_length_le _ _, ?_, modNatB_length_le _ _, modNatB_length_le _ _, ?_⟩
  · dsimp only [negZModB]; split_ifs <;> simp [modNatB_length_le]
  · dsimp only [invZModB]; split_ifs <;> simp [hmp]

private theorem modNatB_of_isCanonZModB {p : Nat} (hp : Nat.Prime p) {pW aW : Word}
    (hpD : decodeNatB pW = p) (ha : isCanonZModB pW aW = true) : modNatB aW pW = aW := by
  dsimp only [isCanonZModB] at ha; simp only [Bool.and_eq_true, ltNatB_iff] at ha
  have hm := modNatB_spec aW pW
  exact eq_of_isCanonNatB_decode_eq hm.1 ha.1
    (by rw [(hm.2.2 (hpD ▸ hp.pos)).1, Nat.mod_eq_of_lt ha.2])

private theorem encodePairList_length_le_of_bound (B : Nat) :
    ∀ (xs : List Word), (∀ x ∈ xs, x.length ≤ B) → (encodePairList xs).length ≤ xs.length * (2 * B + 1)
  | [], _ => by simp [encodePairList]
  | x :: tl, h => by
      have hx := h x List.mem_cons_self
      have htl := encodePairList_length_le_of_bound B tl fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [encodePairList, pairWord_length, List.length_cons, Nat.add_mul, one_mul]; omega

private theorem unpairWord_cons_len (b : Bool) (br : Word) :
    2 * (fstWord (b :: br)).length + (sndWord (b :: br)).length + 1 ≤ (b :: br).length := by
  cases hu : unpairWord (b :: br) with
  | none => simp [fstWord, sndWord, hu]
  | some _ =>
      have hp := pairWord_length (fstWord (b :: br)) (sndWord (b :: br))
      rw [sa_pairWord_fst_snd_eq (by rw [hu]; rfl)] at hp; omega

private theorem pairListStateFoldl_inv {step : Word → Word → Word → Word} (P : Word → Nat → Prop)
    (xsW init u : Word) (h0 : P init xsW.length)
    (hstep : ∀ item st rem remNext, 2 * item.length + remNext + 1 ≤ rem → rem ≤ xsW.length →
      P st rem → P (step item st u) remNext) :
    ∃ k ≤ xsW.length, P (pairListStateFoldl step xsW init u) k := by
  dsimp only [pairListStateFoldl]
  have hgen : ∀ (bits rem st : Word), rem.length ≤ xsW.length → P st rem.length →
      ∃ k ≤ xsW.length, P (sndWord (bits.foldl (fun acc _ =>
        let r := fstWord acc; let s := sndWord acc
        if r.isEmpty then acc else pairWord (sndWord r) (step (fstWord r) s u)) (pairWord rem st))) k := by
    intro bits; induction bits with
    | nil => intro rem st hle hP; exact ⟨rem.length, hle, by simpa using hP⟩
    | cons _ tl ih =>
        intro rem st hle hP; rw [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => exact ih [] st hle hP
        | cons b br =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hu := unpairWord_cons_len b br
            exact ih (sndWord (b :: br)) (step (fstWord (b :: br)) st u) (by omega) (hstep _ _ _ _ hu hle hP)
  exact hgen xsW xsW init le_rfl h0

private theorem pairListZipIdxW_len_bound (xsW : Word) :
    ∃ zs : List Word, PNP.BinarySATToCanonicalCNF.pairListZipIdxW xsW = encodePairList zs ∧
      zs.length ≤ xsW.length := by
  dsimp only [PNP.BinarySATToCanonicalCNF.pairListZipIdxW]
  obtain ⟨k, _, acc, hacc, hlen⟩ := pairListStateFoldl_inv
    (step := fun item st _ => pairWord (true :: fstWord st) (pairWord (pairWord (fstWord st) item) (sndWord st)))
    (fun st k => ∃ acc : List Word, sndWord st = encodePairList acc ∧ acc.length + k ≤ xsW.length)
    xsW (pairWord [false] []) [] ⟨[], by simp [encodePairList], by simp⟩
    (fun item st _ _ hlt _ ⟨acc, hEq, hL⟩ =>
      ⟨pairWord (fstWord st) item :: acc, by rw [sndWord_pairWord, hEq]; rfl, by simp only [List.length_cons]; omega⟩)
  exact ⟨acc.reverse, by rw [hacc, pairListReverseW_encode], by rw [List.length_reverse]; omega⟩

/-- Word-level conversion from unary length `u` to canonical binary `encodeNatB u.length`. -/
def unaryToNatBW (u : Word) : Word := u.foldl (fun acc _ => addNatB acc [true]) []

/-- Exact specification `unaryToNatBW (List.replicate k true) = encodeNatB k`. -/
theorem unaryToNatBW_replicate (k : Nat) : unaryToNatBW (List.replicate k true) = encodeNatB k := by
  dsimp only [unaryToNatBW]; induction k with
  | zero => simp [encodeNatB]
  | succ m ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have ha := addNatB_spec (encodeNatB m) [true]
      exact eq_of_isCanonNatB_decode_eq ha.1 (isCanonNatB_encodeNatB (m + 1))
        (by rw [ha.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, show decodeNatB [true] = 1 by simp])

/-- `CorePolyTimeFn` closure for `unaryToNatBW`. -/
theorem core_unaryToNatBW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryToNatBW (f u)) := by
  obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
  refine (core_boundedIndexFold (stepFn := fun _ _ st => addNatB st [true])
    hf (core_const []) (core_addNatB_of (core_snd_of core_snd) (core_const [true]))
    (fun u k st => k ≤ (f u).length ∧ st.length ≤ k + 1) (Cf + 2) Df (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (fun _ k st hk ⟨_, hst⟩ => ⟨hk, by
      have := (addNatB_spec st [true]).2.2; simp only [List.length_singleton] at this; omega⟩)
    (fun u _ _ ⟨hk, hst⟩ => by
      have := hCf u; have : 1 ≤ (u.length + 1) ^ Df := Nat.pow_pos (Nat.succ_pos _); rw [Nat.add_mul]; omega)).of_eq
    fun u => by
      dsimp only [unaryToNatBW]
      have hgen : ∀ (xs st : Word), (List.range xs.length).foldl (fun a _ => addNatB a [true]) st =
          xs.foldl (fun a _ => addNatB a [true]) st := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons _ tl ih => intro st; rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_cons,
          List.foldl_map, ih]
      exact hgen (f u) []

/-- Word-level unary range `[0, 1, ..., n - 1]` encoded as unary words. -/
def unaryRangeW (nU : Word) : Word :=
  pairListMap2W (fun u _ => List.replicate u.tail.length true) (PNP.BinarySATToCanonicalCNF.natRangeW (nU ++
    [false])) []

/-- Exact specification of `unaryRangeW (List.replicate n true)`. -/
theorem unaryRangeW_replicate (n : Nat) :
    unaryRangeW (List.replicate n true) = encodePairList ((List.range n).map fun k => List.replicate k true) := by
  dsimp only [unaryRangeW]
  rw [show List.replicate n true ++ [false] = PNP.SATCertificate.unary n from rfl,
    PNP.BinarySATToCanonicalCNF.natRangeW_eq, pairListMap2W_encode, List.map_map]
  congr 1; refine List.map_congr_left fun k _ => by
    simp [Function.comp_apply, List.length_tail, PNP.SATCertificate.unary]

/-- `CorePolyTimeFn` closure for `unaryRangeW`. -/
theorem core_unaryRangeW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryRangeW (f u)) :=
  core_pairListMap2W_of (PNP.BinarySATToCanonicalCNF.core_natRangeW_of (core_append hf (core_const [false])))
    (core_const []) (core_unaryId (core_tailW_of core_fst))

/-- Word-level binary range `[encodeNatB 0, ..., encodeNatB (n - 1)]`. -/
def natBinRangeW (nU : Word) : Word := pairListMap2W (fun u _ => unaryToNatBW u) (unaryRangeW nU) []

/-- Exact specification of `natBinRangeW (List.replicate n true)`. -/
theorem natBinRangeW_replicate (n : Nat) :
    natBinRangeW (List.replicate n true) = encodePairList ((List.range n).map encodeNatB) := by
  dsimp only [natBinRangeW]; rw [unaryRangeW_replicate, pairListMap2W_encode, List.map_map]
  congr 1; refine List.map_congr_left fun k _ => unaryToNatBW_replicate k

/-- `CorePolyTimeFn` closure for `natBinRangeW`. -/
theorem core_natBinRangeW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => natBinRangeW (f u)) :=
  core_pairListMap2W_of (core_unaryRangeW_of hf) (core_const []) (core_unaryToNatBW_of core_fst)

/-- Word-level vector relation matching `vW` against `v : Fin W → ZMod p` under modulus `pW`. -/
def ZModVecRel (p : Nat) (pW : Word) (W : Nat) (vW : Word) (v : Fin W → ZMod p) : Prop :=
  ∃ xs : List Word, vW = encodePairList xs ∧ xs.length = W ∧
    ∀ j : Fin W, isCanonZModB pW (xs.getD j.val []) = true ∧ decodeZModB p (xs.getD j.val []) = v j

/-- Word-level pivot-row relation matching `rW` against `r : PivotRow (ZMod p) W`. -/
def ZModPivotRowRel (p : Nat) (pW : Word) (W : Nat) (rW : Word)
    (r : PNP.RazShpilkaDeterministicNCPIT.PivotRow (ZMod p) W) : Prop :=
  rW = pairWord (List.replicate r.1.val true) (sndWord rW) ∧ ZModVecRel p pW W (sndWord rW) r.2

/-- Word-level echelon-basis relation matching `BW` against `B : PivotBasis (ZMod p) W`. -/
def ZModBasisRel (p : Nat) (pW : Word) (W : Nat) (BW : Word)
    (B : PNP.RazShpilkaDeterministicNCPIT.PivotBasis (ZMod p) W) : Prop :=
  ∃ rs : List Word, BW = encodePairList rs ∧ List.Forall₂ (ZModPivotRowRel p pW W) rs B

private def normVecW (pW vW : Word) : Word := pairListMap2W (fun x p => modNatB x p) vW pW
private def VecWordBound (pW : Word) (M : Nat) (vW : Word) : Prop :=
  ∃ xs : List Word, vW = encodePairList xs ∧ xs.length ≤ M ∧ ∀ x ∈ xs, x.length ≤ pW.length

private theorem normVecW_vec_bound (pW vW : Word) : VecWordBound pW vW.length (normVecW pW vW) := by
  dsimp only [normVecW, pairListMap2W, PNP.BinarySATToCanonicalCNF.pairListFlatMapW]
  obtain ⟨k, _, xs, hxsEq, hxsL, hxsB⟩ := pairListStateFoldl_inv
    (step := fun item st p => pairListConcatW (pairWord (modNatB item p) []) st)
    (fun st k => ∃ xs : List Word, st = encodePairList xs ∧ xs.length + k ≤ vW.length ∧ ∀ x ∈ xs, x.length ≤ pW.length)
    (pairListReverseW vW) [] pW ⟨[], rfl, by simpa using pairListReverseW_length_le vW, fun _ h => by cases h⟩
    (fun item _ _ _ hlt _ ⟨xs, hEq, hL, hB⟩ =>
      ⟨modNatB item pW :: xs, by rw [hEq, show pairWord (modNatB item pW) [] = encodePairList [modNatB item pW]
        from rfl,
        pairListConcatW_encode]; rfl, by simp only [List.length_cons]; omega,
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact modNatB_length_le _ _; exact hB x hx⟩)
  exact ⟨xs, hxsEq, by omega, hxsB⟩

private theorem normVecW_of_vecRel {p W : Nat} (hp : Nat.Prime p) {pW vW : Word}
    (hpD : decodeNatB pW = p) {v : Fin W → ZMod p} (hv : ZModVecRel p pW W vW v) :
    normVecW pW vW = vW := by
  rcases hv with ⟨xs, rfl, hxsL, hxsS⟩; dsimp only [normVecW]; rw [pairListMap2W_encode]; congr 1
  refine List.ext_getElem (by simp) fun k hk1 _ => by
    have hk : k < xs.length := by simpa using hk1
    have h1 := (hxsS ⟨k, by omega⟩).1; rw [list_getD_eq_getElem xs hk] at h1
    simpa using modNatB_of_isCanonZModB hp hpD h1

private def findPivotW (vW : Word) : Word :=
  pairListStateFoldl (fun x st _ => if (fstWord st).isEmpty then
    if x.isEmpty then pairWord [] (true :: sndWord st) else pairWord [true] (sndWord st) else st)
    vW (pairWord [] []) []

private theorem core_findPivotW_of {fv : Word → Word} (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => findPivotW (fv u)) := by
  let capW : Word → Word := fun u => true :: true :: true :: true :: fv u
  let stepFn : Word → Word → Word → Word := fun x st _ => if (fstWord st).isEmpty then
    if x.isEmpty then pairWord [] (true :: sndWord st) else pairWord [true] (sndWord st) else st
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of (core_fst_of (core_fst_of core_snd))) (core_iteBool (core_isNil_of core_fst)
      (core_pair (core_const []) (core_consBit_of (core_snd_of (core_fst_of core_snd)) true))
      (core_pair (core_const [true]) (core_snd_of (core_fst_of core_snd)))) (core_fst_of core_snd)).of_eq fun _ => rfl
  refine (core_pairListStateFoldl_len (itemStep := stepFn) hv (core_const (pairWord [] []))
    (core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of hv true) true) true) true) hstep
    (fun u st remLen => st = pairWord (fstWord st) (sndWord st) ∧ (fstWord st).length ≤ 1 ∧
      (sndWord st).length + remLen ≤ (fv u).length)
    (fun _ => ⟨by simp, by simp, by simp⟩)
    (fun _ st _ _ ⟨hpw, h1, h2⟩ => by (conv_lhs => rw [hpw, pairWord_length]); simp only [List.length_cons]; omega)
    (fun _ x st _ _ hstepLen _ ⟨hpw, h1, h2⟩ => by
      dsimp only [stepFn]; cases (fstWord st).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hpw, h1, by omega⟩
      · simp only [↓reduceIte]; cases x.isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp, by simp, by simp only [sndWord_pairWord]; omega⟩
        · simp only [↓reduceIte]; exact ⟨by simp, by simp, by
            simp only [sndWord_pairWord, List.length_cons]; omega⟩)).of_eq
    fun _ => by dsimp only [findPivotW]; exact pairListStateFoldl_congr fun _ _ => rfl

private theorem findPivotW_spec {p : Nat} (hp : Nat.Prime p) {pW : Word} (hpD : decodeNatB pW = p)
    {W : Nat} {vW : Word} {v : Fin W → ZMod p} (hv : ZModVecRel p pW W vW v) :
    match PNP.RazShpilkaDeterministicNCPIT.findPivot? v with
    | none => (fstWord (findPivotW vW)).isEmpty = true
    | some idx => (fstWord (findPivotW vW)).isEmpty = false ∧ sndWord (findPivotW vW) = List.replicate idx.val true :=
      by
  rcases hv with ⟨xs, rfl, hxsL, hxsS⟩; dsimp only [findPivotW]; rw [pairListStateFoldl_encode]
  let f : Word → Word → Word := fun st x => if (fstWord st).isEmpty then
    if x.isEmpty then pairWord [] (true :: sndWord st) else pairWord [true] (sndWord st) else st
  have hfr : ∀ (ys : List Word) (st : Word), (fstWord st).isEmpty = false → ys.foldl f st = st := by
    intro ys; induction ys with
    | nil => intro _ _; rfl | cons _ _ ih => intro st hs; rw [List.foldl_cons]; dsimp only [f]; rw [hs]; exact ih st hs
  have hstep : ∀ (l : List Word) (k : Nat) (hk : k + l.length = W),
      (∀ (j : Nat) (hj : j < l.length), isCanonZModB pW l[j] = true ∧ decodeZModB p l[j] = v ⟨k + j, by omega⟩) →
      let res := l.foldl f (pairWord [] (List.replicate k true))
      match ((List.finRange W).drop k).find? fun j => decide (v j ≠ 0) with
      | none => (fstWord res).isEmpty = true
      | some idx => (fstWord res).isEmpty = false ∧ sndWord res = List.replicate idx.val true := by
    intro l; induction l with
    | nil =>
        intro k hk _; rw [List.length_nil] at hk
        rw [List.drop_eq_nil_iff.mpr (by rw [List.length_finRange]; omega)]; simp
    | cons x tl ih =>
        intro k hk hxS; have hklt : k < W := by simp only [List.length_cons] at hk; omega
        have hdrop : (List.finRange W).drop k = ⟨k, hklt⟩ :: (List.finRange W).drop (k + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hklt])]; simp
        rw [hdrop, List.find?_cons, List.foldl_cons]
        dsimp only [f]; simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
        have hx0 := hxS 0 (Nat.zero_lt_succ _); simp only [List.getElem_cons_zero, Nat.add_zero] at hx0
        have he_iff := isCanonZModB_isEmpty_iff hp hpD hx0.1; rw [hx0.2] at he_iff
        by_cases hv0 : v ⟨k, hklt⟩ = 0
        · simp only [he_iff.mpr hv0, ↓reduceIte, hv0, ne_eq, not_true_eq_false, decide_false]
          rw [show true :: List.replicate k true = List.replicate (k + 1) true from by rw [List.replicate_succ]]
          exact ih (k + 1) (by simp only [List.length_cons] at hk; omega) fun j hj => by
            have h := hxS (j + 1) (Nat.succ_lt_succ hj)
            simpa [show k + (j + 1) = k + 1 + j by omega] using h
        · simp only [Bool.eq_false_iff.mpr fun h => hv0 (he_iff.mp h), Bool.false_eq_true, ↓reduceIte,
            hv0, ne_eq, not_false_eq_true, decide_true]
          rw [hfr tl (pairWord [true] (List.replicate k true)) (by simp)]; simp
  have hmain := hstep xs 0 (by omega) fun j hj => by
    have hget := hxsS ⟨0 + j, by omega⟩; rw [← list_getD_eq_getElem xs hj []]; simpa using hget
  simpa [PNP.RazShpilkaDeterministicNCPIT.findPivot?, f] using hmain

private def vecScaleW (pW cW vW : Word) : Word :=
  pairListMap2W (fun x u => mulZModB (fstWord u) (sndWord u) x) vW (pairWord pW cW)

private theorem core_vecScaleW_of {fp fc fv : Word → Word}
    (hp : CorePolyTimeFn fp) (hc : CorePolyTimeFn fc) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => vecScaleW (fp u) (fc u) (fv u)) :=
  core_pairListMap2W_of hv (core_pair hp hc) (core_mulZModB_of (core_fst_of core_snd) (core_snd_of core_snd) core_fst)

private theorem vecScaleW_spec {p : Nat} (hp : Nat.Prime p) {pW cW vW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p) (hc : isCanonZModB pW cW = true)
    {W : Nat} {v : Fin W → ZMod p} (hv : ZModVecRel p pW W vW v) :
    ZModVecRel p pW W (vecScaleW pW cW vW) (PNP.RazShpilkaDeterministicNCPIT.vecScale (decodeZModB p cW) v) := by
  rcases hv with ⟨xs, rfl, hxsL, hxsS⟩
  refine ⟨xs.map fun x => mulZModB pW cW x,
    by dsimp only [vecScaleW]; rw [pairListMap2W_encode]; simp only [fstWord_pairWord, sndWord_pairWord],
    by simp [hxsL], fun j => ?_⟩
  rw [list_getD_map_lt _ xs (by omega) [] []]
  have hsp := (zmod_word_ops_spec hp hpC hpD hc (hxsS j).1).2.2.2.1
  exact ⟨hsp.1, by rw [hsp.2.2, (hxsS j).2]; rfl⟩

private def vecHadamardW (pW vW dW : Word) : Word :=
  pairListMap2W (fun item u => mulZModB (fstWord u) (sndWord item) (listNthW (fstWord item) (pairWord [] (sndWord u))))
    (PNP.BinarySATToCanonicalCNF.pairListZipIdxW vW) (pairWord pW dW)

private theorem core_vecHadamardW_of {fp fv fd : Word → Word}
    (hp : CorePolyTimeFn fp) (hv : CorePolyTimeFn fv) (hd : CorePolyTimeFn fd) :
    CorePolyTimeFn (fun u => vecHadamardW (fp u) (fv u) (fd u)) :=
  core_pairListMap2W_of (PNP.BinarySATToCanonicalCNF.core_pairListZipIdxW_of hv) (core_pair hp hd)
    (core_mulZModB_of (core_fst_of core_snd) (core_snd_of core_fst)
      (core_listNthW_of (core_fst_of core_fst) (core_pair (core_const []) (core_snd_of core_snd))))

private theorem vecHadamardW_spec {p : Nat} (hp : Nat.Prime p) {pW vW dW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p) {W : Nat} {v d : Fin W → ZMod p}
    (hv : ZModVecRel p pW W vW v) (hd : ZModVecRel p pW W dW d) :
    ZModVecRel p pW W (vecHadamardW pW vW dW) (fun j => v j * d j) := by
  rcases hv with ⟨xs, rfl, hxsL, hxsS⟩; rcases hd with ⟨ds, rfl, _, hdsS⟩
  refine ⟨xs.zipIdx.map fun q => mulZModB pW q.1 (ds.getD q.2 []), ?_, by simp [hxsL], fun j => ?_⟩
  · dsimp only [vecHadamardW]; rw [PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq, pairListMap2W_encode, List.map_map]
    apply congrArg encodePairList; refine List.map_congr_left fun q _ => by
      simp only [Function.comp_apply, fstWord_pairWord, sndWord_pairWord, listNthW_unary_pair_nil]
  · have hj : j.val < xs.length := by omega
    rw [list_getD_eq_getElem _ (by simp [hj]), List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      ← list_getD_eq_getElem xs hj []]
    have hsp := (zmod_word_ops_spec hp hpC hpD (hxsS j).1 (hdsS j).1).2.2.2.1
    exact ⟨hsp.1, by rw [hsp.2.2, (hxsS j).2, (hdsS j).2]⟩

private def vecSubScaledW (pW vW cW bW : Word) : Word :=
  pairListMap2W (fun item u => subZModB (fstWord u) (sndWord item)
      (mulZModB (fstWord u) (fstWord (sndWord u)) (listNthW (fstWord item) (pairWord [] (sndWord (sndWord u))))))
    (PNP.BinarySATToCanonicalCNF.pairListZipIdxW vW) (pairWord pW (pairWord cW bW))

private theorem core_vecSubScaledW_of {fp fv fc fb : Word → Word}
    (hp : CorePolyTimeFn fp) (hv : CorePolyTimeFn fv) (hc : CorePolyTimeFn fc) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => vecSubScaledW (fp u) (fv u) (fc u) (fb u)) :=
  core_pairListMap2W_of (PNP.BinarySATToCanonicalCNF.core_pairListZipIdxW_of hv) (core_pair hp (core_pair hc hb))
    (core_subZModB_of (core_fst_of core_snd) (core_snd_of core_fst)
      (core_mulZModB_of (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd))
        (core_listNthW_of (core_fst_of core_fst) (core_pair (core_const []) (core_snd_of (core_snd_of core_snd))))))

private theorem vecSubScaledW_spec {p : Nat} (hp : Nat.Prime p) {pW vW cW bW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p) {W : Nat} {v b : Fin W → ZMod p}
    (hv : ZModVecRel p pW W vW v) (hc : isCanonZModB pW cW = true) (hb : ZModVecRel p pW W bW b) :
    ZModVecRel p pW W (vecSubScaledW pW vW cW bW)
      (PNP.RazShpilkaDeterministicNCPIT.vecSubScaled v (decodeZModB p cW) b) := by
  rcases hv with ⟨xs, rfl, hxsL, hxsS⟩; rcases hb with ⟨bs, rfl, _, hbsS⟩
  refine ⟨xs.zipIdx.map fun q => subZModB pW q.1 (mulZModB pW cW (bs.getD q.2 [])), ?_, by simp [hxsL], fun j => ?_⟩
  · dsimp only [vecSubScaledW]; rw [PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq, pairListMap2W_encode, List.map_map]
    apply congrArg encodePairList; refine List.map_congr_left fun q _ => by
      simp only [Function.comp_apply, fstWord_pairWord, sndWord_pairWord, listNthW_unary_pair_nil]
  · have hj : j.val < xs.length := by omega
    rw [list_getD_eq_getElem _ (by simp [hj]), List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      ← list_getD_eq_getElem xs hj []]
    have hmul := (zmod_word_ops_spec hp hpC hpD hc (hbsS j).1).2.2.2.1
    have hsub := (zmod_word_ops_spec hp hpC hpD (hxsS j).1 hmul.1).2.2.1
    exact ⟨hsub.1, by rw [hsub.2.2, (hxsS j).2, hmul.2.2, (hbsS j).2]; rfl⟩

/-- Word-level sum of an encoded vector of `ZMod p` residues. -/
def vecSumW (pW vW : Word) : Word := pairListStateFoldl (fun x acc p => addZModB p acc x) vW [] pW

/-- `CorePolyTimeFn` closure for `vecSumW`. -/
theorem core_vecSumW_of {fp fv : Word → Word} (hp : CorePolyTimeFn fp) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => vecSumW (fp u) (fv u)) :=
  (core_pairListStateFoldl_len (itemStep := fun x acc u => addZModB (fp u) acc x) hv (core_const []) hp
    (core_addZModB_of (core_comp hp (core_snd_of core_snd)) (core_fst_of core_snd) core_fst)
    (fun u st _ => st.length ≤ (fp u).length) (fun _ => Nat.zero_le _) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ => (zmod_ops_length_le _ _ _).1)).of_eq fun _ => by
    dsimp only [vecSumW]; exact pairListStateFoldl_congr fun _ _ => rfl

/-- Soundness of `vecSumW` against `∑ j : Fin W, v j` over `ZMod p`. -/
theorem vecSumW_spec {p : Nat} (hp : Nat.Prime p) {pW vW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p) {W : Nat} {v : Fin W → ZMod p}
    (hv : ZModVecRel p pW W vW v) :
    isCanonZModB pW (vecSumW pW vW) = true ∧ decodeZModB p (vecSumW pW vW) = ∑ j : Fin W, v j := by
  rcases hv with ⟨xs, rfl, hxsL, hxsS⟩; dsimp only [vecSumW]; rw [pairListStateFoldl_encode]
  have hgen : ∀ (l : List Word) (acc : Word), isCanonZModB pW acc = true → (∀ x ∈ l, isCanonZModB pW x = true) →
      isCanonZModB pW (l.foldl (fun a x => addZModB pW a x) acc) = true ∧
      decodeZModB p (l.foldl (fun a x => addZModB pW a x) acc) = decodeZModB p acc + (l.map (decodeZModB p)).sum := by
    intro l; induction l with
    | nil => intro _ hc _; simp [hc]
    | cons x _ ih =>
        intro _ hc hall; have ha := (zmod_word_ops_spec hp hpC hpD hc (hall x List.mem_cons_self)).1
        have hih := ih _ ha.1 fun y hy => hall y (List.mem_cons_of_mem _ hy)
        rw [List.foldl_cons, List.map_cons, List.sum_cons, hih.2, ha.2.2, add_assoc]; exact ⟨hih.1, rfl⟩
  obtain ⟨hc, hd⟩ := hgen xs [] (by simp [isCanonZModB, isCanonNatB, ltNatB_iff, hpD, hp.pos]) fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have h1 := (hxsS ⟨k, by omega⟩).1; rwa [list_getD_eq_getElem xs hk] at h1
  refine ⟨hc, ?_⟩
  rw [hd, show decodeZModB p [] = 0 by simp [decodeZModB], zero_add,
    show xs.map (decodeZModB p) = List.ofFn v from List.ext_getElem (by simp [hxsL]) fun k hk _ => by
      have hk' : k < xs.length := by simpa using hk
      have h1 := (hxsS ⟨k, by omega⟩).2; rw [list_getD_eq_getElem xs hk'] at h1; simp [h1], Fin.sum_ofFn]

private def reduceVecW (pW BW vW : Word) : Word :=
  pairListStateFoldl (fun rowW curV p => vecSubScaledW p curV (listNthW (fstWord rowW) curV) (sndWord rowW)) BW vW pW

private theorem vecSubScaledW_bound_of_enc (pW cW bW : Word) (zs : List Word) {M : Nat} (hL : zs.length ≤ M) :
    VecWordBound pW M (pairListMap2W (fun item u => subZModB (fstWord u) (sndWord item)
        (mulZModB (fstWord u) (fstWord (sndWord u)) (listNthW (fstWord item) (pairWord [] (sndWord (sndWord u))))))
      (encodePairList zs) (pairWord pW (pairWord cW bW))) := by
  rw [pairListMap2W_encode]
  refine ⟨_, rfl, by simp [hL], fun _ hy => ?_⟩
  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
  simp only [fstWord_pairWord]; exact (zmod_ops_length_le _ _ _).2.2.1

private theorem reduceVecW_vec_bound (pW BW vW : Word) {M : Nat} (h0 : VecWordBound pW M vW) :
    VecWordBound pW M (reduceVecW pW BW vW) := by
  obtain ⟨_, _, h⟩ := pairListStateFoldl_inv
    (step := fun rowW curV p => vecSubScaledW p curV (listNthW (fstWord rowW) curV) (sndWord rowW))
    (fun st _ => VecWordBound pW M st) BW vW pW h0 (fun _ _ _ _ _ _ ⟨_, hEq, hxl, _⟩ => by
      dsimp only [vecSubScaledW]; rw [hEq, PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq]
      exact vecSubScaledW_bound_of_enc pW _ _ _ (by simp [hxl]))
  exact h

private theorem core_reduceVecW_of {fp fB fv : Word → Word}
    (hp : CorePolyTimeFn fp) (hB : CorePolyTimeFn fB) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => reduceVecW (fp u) (fB u) (fv u)) := by
  let capW : Word → Word := fun u => List.replicate ((fv u).length * (2 * (fp u).length + 1) + (fv u).length) true
  have h1 := core_unaryId hv; have h2 := core_unaryId hp
  have hcap : CorePolyTimeFn capW :=
    (core_append (core_unaryLenMul h1 (core_append (core_append h2 h2) (core_const [true]))) h1).of_eq fun u => by
      simp only [capW, List.length_append, List.length_singleton, List.length_replicate, ← List.replicate_add]; congr 1;
        ring
  refine (core_pairListStateFoldl_len
    (itemStep := fun rowW curV u => vecSubScaledW (fp u) curV (listNthW (fstWord rowW) curV) (sndWord rowW))
    hB hv hcap (core_vecSubScaledW_of (core_comp hp (core_snd_of core_snd)) (core_fst_of core_snd)
      (core_listNthW_of (core_fst_of core_fst) (core_fst_of core_snd)) (core_snd_of core_fst))
    (fun u st _ => st = fv u ∨ VecWordBound (fp u) (fv u).length st) (fun _ => Or.inl rfl)
    (fun u _ _ _ hst => by
      dsimp only [capW]; rw [List.length_replicate]
      rcases hst with rfl | ⟨xs, rfl, hxl, hxb⟩
      · omega
      · have := le_trans (encodePairList_length_le_of_bound (fp u).length xs hxb) (Nat.mul_le_mul_right _ hxl); omega)
    (fun u _ _ _ _ _ _ hst => Or.inr (by
      rcases hst with rfl | ⟨_, hEq, hxl, _⟩
      · dsimp only [vecSubScaledW]; obtain ⟨zs, hzs, hzl⟩ := pairListZipIdxW_len_bound (fv u); rw [hzs]
        exact vecSubScaledW_bound_of_enc (fp u) _ _ zs hzl
      · dsimp only [vecSubScaledW]; rw [hEq, PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq]
        exact vecSubScaledW_bound_of_enc (fp u) _ _ _ (by simp [hxl])))).of_eq fun _ => by
    dsimp only [reduceVecW]; exact pairListStateFoldl_congr fun _ _ => rfl

private theorem reduceVecW_spec {p : Nat} (hp : Nat.Prime p) {pW BW vW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p)
    {W : Nat} {B : PNP.RazShpilkaDeterministicNCPIT.PivotBasis (ZMod p) W} {v : Fin W → ZMod p}
    (hB : ZModBasisRel p pW W BW B) (hv : ZModVecRel p pW W vW v) :
    ZModVecRel p pW W (reduceVecW pW BW vW) (PNP.RazShpilkaDeterministicNCPIT.reduceVec B v) := by
  rcases hB with ⟨rs, rfl, hFor⟩; dsimp only [reduceVecW]; rw [pairListStateFoldl_encode]
  induction hFor generalizing vW v with
  | nil => exact hv
  | @cons rW r _ _ hr _ ih =>
      rcases r with ⟨q, b⟩; rcases hr with ⟨hrEq, hbRel⟩; rcases hv with ⟨xs, hxsEq, hxsL, hxsS⟩
      rw [List.foldl_cons, show listNthW (fstWord rW) vW = xs.getD q.val [] by rw [hrEq, fstWord_pairWord, hxsEq,
        listNthW_encode]]
      have hsub := vecSubScaledW_spec hp hpC hpD ⟨xs, hxsEq, hxsL, hxsS⟩ (hxsS q).1 hbRel
      rw [(hxsS q).2] at hsub; exact ih hsub

private def insertPivotRowW (rowW BW : Word) : Word :=
  let st := pairListStateFoldl (fun qW st rW => if (fstWord st).isEmpty then
    if unaryLT (fstWord rW) (fstWord qW) then pairWord [true] (pairWord qW (pairWord rW (sndWord st)))
    else pairWord [] (pairWord qW (sndWord st))
      else pairWord [true] (pairWord qW (sndWord st))) BW (pairWord [] []) rowW
  pairListReverseW (if (fstWord st).isEmpty then pairWord rowW (sndWord st) else sndWord st)

private def insertWordList (rW : Word) : List Word → List Word
  | [] => [rW]
  | q :: tl => if unaryLT (fstWord rW) (fstWord q) then rW :: q :: tl else q :: insertWordList rW tl

private theorem insertWordList_len_mem (rW : Word) (bs : List Word) :
    (insertWordList rW bs).length = bs.length + 1 ∧ ∀ x ∈ insertWordList rW bs, x = rW ∨ x ∈ bs := by
  induction bs with
  | nil => simp [insertWordList]
  | cons q tl ih =>
      dsimp only [insertWordList]; split_ifs
      · exact ⟨rfl, fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact Or.inl rfl; exact Or.inr h⟩
      · refine ⟨by simp [ih.1], fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | h
        · exact Or.inr List.mem_cons_self
        · rcases ih.2 x h with rfl | ht; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem _ ht)

private theorem insertPivotRowW_eq_insert (rW : Word) (bs : List Word) :
    insertPivotRowW rW (encodePairList bs) = encodePairList (insertWordList rW bs) := by
  dsimp only [insertPivotRowW]; rw [pairListStateFoldl_encode]
  let f : Word → Word → Word := fun st qW => if (fstWord st).isEmpty then
    if unaryLT (fstWord rW) (fstWord qW) then pairWord [true] (pairWord qW (pairWord rW (sndWord st)))
    else pairWord [] (pairWord qW (sndWord st)) else pairWord [true] (pairWord qW (sndWord st))
  have hT : ∀ (l acc : List Word), l.foldl f (pairWord [true] (encodePairList acc)) =
      pairWord [true] (encodePairList (l.reverse ++ acc)) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons q _ ih =>
        intro acc; rw [List.foldl_cons]; dsimp only [f]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [show pairWord q (encodePairList acc) = encodePairList (q :: acc) from rfl, ih (q :: acc)]
        simp [List.reverse_cons, List.append_assoc]
  have hF : ∀ (l acc : List Word), let st := l.foldl f (pairWord [] (encodePairList acc))
      pairListReverseW (if (fstWord st).isEmpty then pairWord rW (sndWord st) else sndWord st) =
        encodePairList (acc.reverse ++ insertWordList rW l) := by
    intro l; induction l with
    | nil =>
        intro acc; simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte,
          insertWordList]
        rw [show pairWord rW (encodePairList acc) = encodePairList (rW :: acc) from rfl, pairListReverseW_encode,
          List.reverse_cons]
    | cons q tl ih =>
        intro acc; simp only [List.foldl_cons]; dsimp only [f, insertWordList]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
        cases unaryLT (fstWord rW) (fstWord q)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show pairWord q (encodePairList acc) = encodePairList (q :: acc) from rfl]
          have h1 := ih (q :: acc); simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h1;
            exact h1
        · simp only [↓reduceIte]
          rw [show pairWord q (pairWord rW (encodePairList acc)) = encodePairList (q :: rW :: acc) from rfl,
            hT tl (q :: rW :: acc), fstWord_pairWord, sndWord_pairWord]
          simp [pairListReverseW_encode, List.reverse_append, List.reverse_cons, List.append_assoc]
  have h0 := hF bs []; simp only [encodePairList, List.reverse_nil, List.nil_append] at h0; exact h0

private theorem core_insertPivotRowW_of {fr fB : Word → Word} (hr : CorePolyTimeFn fr) (hB : CorePolyTimeFn fB) :
    CorePolyTimeFn (fun u => insertPivotRowW (fr u) (fB u)) := by
  let capW : Word → Word := fun u => List.replicate ((fB u).length + 2 * (fr u).length + 6) true
  have hcap : CorePolyTimeFn capW :=
    (core_append (core_unaryId hB) (core_append (core_append (core_unaryId hr) (core_unaryId hr))
      (core_const (List.replicate 6 true)))).of_eq fun _ => by simp only [capW, ← List.replicate_add]; congr 1; ring
  let stepFn : Word → Word → Word → Word := fun qW st u => if (fstWord st).isEmpty then
    if unaryLT (fstWord (fr u)) (fstWord qW) then pairWord [true] (pairWord qW (pairWord (fr u) (sndWord st)))
    else pairWord [] (pairWord qW (sndWord st)) else pairWord [true] (pairWord qW (sndWord st))
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    let hq := core_fst; let hst := core_fst_of core_snd; let hru := core_comp hr (core_snd_of core_snd)
    (core_iteBool (core_isNil_of (core_fst_of hst)) (core_iteBool (core_unaryLT_word (core_fst_of hru) (core_fst_of hq))
      (core_pair (core_const [true]) (core_pair hq (core_pair hru (core_snd_of hst))))
      (core_pair (core_const []) (core_pair hq (core_snd_of hst))))
      (core_pair (core_const [true]) (core_pair hq (core_snd_of hst)))).of_eq fun _ => rfl
  have hfold := core_pairListStateFoldl_len (itemStep := stepFn) hB (core_const (pairWord [] [])) hcap hstep
    (fun u st remLen => st = pairWord (fstWord st) (sndWord st) ∧
      ((fstWord st = [] ∧ (sndWord st).length + remLen ≤ (fB u).length) ∨
       (fstWord st = [true] ∧ (sndWord st).length + remLen ≤ (fB u).length + 2 * (fr u).length + 1)))
    (fun _ => ⟨by simp, Or.inl ⟨by simp, by simp⟩⟩)
    (fun _ st _ _ ⟨hpw, hinv⟩ => by
      dsimp only [capW]; rw [List.length_replicate]; conv_lhs => rw [hpw, pairWord_length]
      rcases hinv with ⟨hf, hl⟩ | ⟨hf, hl⟩ <;> (rw [hf]; simp only [List.length_nil, List.length_singleton]; omega))
    (fun u qW st _ _ hstepLen _ ⟨_, hinv⟩ => by
      dsimp only [stepFn]; rcases hinv with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · simp only [hf, List.isEmpty_nil, ↓reduceIte]; cases unaryLT (fstWord (fr u)) (fstWord qW)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp, Or.inl ⟨by simp, by simp only [sndWord_pairWord, pairWord_length]; omega⟩⟩
        · simp only [↓reduceIte]
          exact ⟨by simp, Or.inr ⟨by simp, by simp only [sndWord_pairWord, pairWord_length]; omega⟩⟩
      · simp only [hf, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp, Or.inr ⟨by simp, by simp only [sndWord_pairWord, pairWord_length]; omega⟩⟩)
  exact (core_pairListReverseW_of (core_iteBool (core_isNil_of (core_fst_of hfold))
    (core_pair hr (core_snd_of hfold)) (core_snd_of hfold))).of_eq fun u => by
    dsimp only [insertPivotRowW]
    have hc : pairListStateFoldl stepFn (fB u) (pairWord [] []) u =
        pairListStateFoldl (fun qW st rW => if (fstWord st).isEmpty then
          if unaryLT (fstWord rW) (fstWord qW) then pairWord [true] (pairWord qW (pairWord rW (sndWord st)))
          else pairWord [] (pairWord qW (sndWord st)) else pairWord [true] (pairWord qW (sndWord st)))
        (fB u) (pairWord [] []) (fr u) := pairListStateFoldl_congr fun _ _ => rfl
    rw [hc]

private theorem insertPivotRowW_spec {p : Nat} {pW rW BW : Word} {W : Nat}
    {row : PNP.RazShpilkaDeterministicNCPIT.PivotRow (ZMod p) W}
    {B : PNP.RazShpilkaDeterministicNCPIT.PivotBasis (ZMod p) W}
    (hrow : ZModPivotRowRel p pW W rW row) (hB : ZModBasisRel p pW W BW B) :
    ZModBasisRel p pW W (insertPivotRowW rW BW) (PNP.RazShpilkaDeterministicNCPIT.insertPivotRow row B) := by
  rcases hB with ⟨rs, rfl, hFor⟩; refine ⟨insertWordList rW rs, insertPivotRowW_eq_insert rW rs, ?_⟩
  induction hFor with
  | nil => exact List.Forall₂.cons hrow List.Forall₂.nil
  | @cons qW q _ _ hq htl ih =>
      dsimp only [insertWordList, PNP.RazShpilkaDeterministicNCPIT.insertPivotRow]
      rw [show unaryLT (fstWord rW) (fstWord qW) = decide (row.1 < q.1) by
        rw [hrow.1, hq.1, fstWord_pairWord, fstWord_pairWord, unaryLT_eq, List.length_replicate, List.length_replicate];
          rfl]
      by_cases h : row.1 < q.1
      · simp only [h, decide_true, ↓reduceIte]; exact List.Forall₂.cons hrow (List.Forall₂.cons hq htl)
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact List.Forall₂.cons hq ih

private def insertVecW (pW BW vW : Word) : Word :=
  let rW := reduceVecW pW BW vW; let piv := findPivotW rW
  if (fstWord piv).isEmpty then BW
  else let jU := sndWord piv; insertPivotRowW (pairWord jU (vecScaleW pW (invZModB pW (listNthW jU rW)) rW)) BW

private theorem core_insertVecW_of {fp fB fv : Word → Word}
    (hp : CorePolyTimeFn fp) (hB : CorePolyTimeFn fB) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => insertVecW (fp u) (fB u) (fv u)) :=
  let hr := core_reduceVecW_of hp hB hv; let hpiv := core_findPivotW_of hr; let hj := core_snd_of hpiv
  (core_iteBool (core_isNil_of (core_fst_of hpiv)) hB (core_insertPivotRowW_of
    (core_pair hj (core_vecScaleW_of hp (core_invZModB_of hp (core_listNthW_of hj hr)) hr)) hB)).of_eq fun _ => rfl

private def insertVecGuardedW (pW wU BW vW : Word) : Word :=
  if unaryLT (pairListLenUnaryW BW) wU then insertVecW pW BW vW else BW

private theorem core_insertVecGuardedW_of {fp fw fB fv : Word → Word}
    (hp : CorePolyTimeFn fp) (hw : CorePolyTimeFn fw) (hB : CorePolyTimeFn fB) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun u => insertVecGuardedW (fp u) (fw u) (fB u) (fv u)) :=
  (core_iteBool (core_unaryLT_word (core_pairListLenUnaryW_of hB) hw) (core_insertVecW_of hp hB hv) hB).of_eq fun _ =>
    rfl

private theorem insertVecGuardedW_spec {p : Nat} [Fact p.Prime] {pW BW vW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p)
    {W : Nat} {B : PNP.RazShpilkaDeterministicNCPIT.PivotBasis (ZMod p) W} {v : Fin W → ZMod p}
    (hValid : PNP.RazShpilkaDeterministicNCPIT.ValidBasis B) (hB : ZModBasisRel p pW W BW B)
    (hv : ZModVecRel p pW W vW v) :
    ZModBasisRel p pW W (insertVecGuardedW pW (List.replicate W true) BW vW)
      (PNP.RazShpilkaDeterministicNCPIT.insertVec B v) := by
  have hp : Nat.Prime p := Fact.out
  have hred := reduceVecW_spec hp hpC hpD hB hv; have hpiv := findPivotW_spec hp hpD hred
  rcases hB with ⟨rs, rfl, hFor⟩; dsimp only [insertVecGuardedW, PNP.RazShpilkaDeterministicNCPIT.insertVec]
  rw [pairListLenUnaryW_encode, unaryLT_eq, List.length_replicate, List.length_replicate, hFor.length_eq]
  cases hf : PNP.RazShpilkaDeterministicNCPIT.findPivot? (PNP.RazShpilkaDeterministicNCPIT.reduceVec B v) with
  | none => rw [hf] at hpiv; split_ifs <;> simp [insertVecW, hpiv]; exact ⟨rs, rfl, hFor⟩; exact ⟨rs, rfl, hFor⟩
  | some idx =>
      rw [hf] at hpiv
      have hL' := (PNP.RazShpilkaDeterministicNCPIT.validBasis_insertVec hValid v).length_le
      dsimp only [PNP.RazShpilkaDeterministicNCPIT.insertVec] at hL'; rw [hf] at hL'
      have hinsLen : ∀ (r : PNP.RazShpilkaDeterministicNCPIT.PivotRow (ZMod p) W)
          (bs : PNP.RazShpilkaDeterministicNCPIT.PivotBasis (ZMod p) W),
          (PNP.RazShpilkaDeterministicNCPIT.insertPivotRow r bs).length = bs.length + 1 := by
        intro r bs; induction bs with | nil => rfl | cons _ _ ih =>
          dsimp only [PNP.RazShpilkaDeterministicNCPIT.insertPivotRow]; split_ifs <;> simp [ih]
      rw [hinsLen] at hL'
      simp only [show B.length < W by omega, decide_true, ↓reduceIte, insertVecW, hpiv.1, Bool.false_eq_true, hpiv.2]
      rcases hred with ⟨rxs, hrxsEq, hrxsL, hrxsS⟩
      rw [show listNthW (List.replicate idx.val true) (reduceVecW pW (encodePairList rs) vW) = rxs.getD idx.val [] by
        rw [hrxsEq, listNthW_encode]]
      have hinv := (zmod_word_ops_spec hp hpC hpD (hrxsS idx).1 (hrxsS idx).1).2.2.2.2
      have hsc := vecScaleW_spec hp hpC hpD hinv.1 ⟨rxs, hrxsEq, hrxsL, hrxsS⟩
      rw [hinv.2.2, (hrxsS idx).2] at hsc
      exact insertPivotRowW_spec ⟨by simp [sndWord_pairWord], by rw [sndWord_pairWord]; exact hsc⟩ ⟨rs, rfl, hFor⟩

private def BasisWordBound2 (pW : Word) (R M : Nat) (BW : Word) : Prop :=
  ∃ rs : List Word, BW = encodePairList rs ∧ rs.length ≤ R ∧
    ∀ r ∈ rs, r = pairWord (fstWord r) (sndWord r) ∧ (fstWord r).length ≤ M ∧ VecWordBound pW M (sndWord r)

private theorem basisWordBound2_length_le {pW BW : Word} {R M : Nat} (h : BasisWordBound2 pW R M BW) :
    BW.length ≤ R * (2 * (2 * M + M * (2 * pW.length + 1) + 1) + 1) := by
  rcases h with ⟨rs, rfl, hlen, hrows⟩
  refine le_trans (encodePairList_length_le_of_bound _ rs fun r hr => ?_) (Nat.mul_le_mul_right _ hlen)
  obtain ⟨hpw, hf, xs, hs, hxl, hxb⟩ := hrows r hr
  have hxsL := le_trans (encodePairList_length_le_of_bound pW.length xs hxb) (Nat.mul_le_mul_right _ hxl)
  have hrL : r.length = 2 * (fstWord r).length + (sndWord r).length + 1 := by
    conv_lhs => rw [hpw]
    exact pairWord_length _ _
  rw [hs] at hrL; omega

private theorem findPivotW_snd_le_len (xs : List Word) : (sndWord (findPivotW (encodePairList xs))).length ≤
  xs.length := by
  dsimp only [findPivotW]; rw [pairListStateFoldl_encode]
  let f : Word → Word → Word := fun st x => if (fstWord st).isEmpty then
    if x.isEmpty then pairWord [] (true :: sndWord st) else pairWord [true] (sndWord st) else st
  have hgen : ∀ (l : List Word) (st : Word), (sndWord (l.foldl f st)).length ≤ (sndWord st).length + l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x _ ih =>
        intro st; rw [List.foldl_cons, List.length_cons]
        have hih := ih (f st x)
        have hstep : (sndWord (f st x)).length ≤ (sndWord st).length + 1 := by
          dsimp only [f]; split_ifs <;> simp [sndWord_pairWord]
        omega
  simpa [f] using hgen xs (pairWord [] [])

private theorem insertVecGuardedW_preserves_bound2 {pW wU BW vW : Word} {M : Nat}
    (hB : BasisWordBound2 pW wU.length M BW) (hv : VecWordBound pW M vW) :
    BasisWordBound2 pW wU.length M (insertVecGuardedW pW wU BW vW) := by
  dsimp only [insertVecGuardedW]; rcases hB with ⟨rs, rfl, hrl, hrows⟩
  rw [pairListLenUnaryW_encode, unaryLT_eq, List.length_replicate]
  by_cases hlt : rs.length < wU.length
  · simp only [hlt, decide_true, ↓reduceIte, insertVecW]
    cases (fstWord (findPivotW (reduceVecW pW (encodePairList rs) vW))).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rxs, hrxsEq, hrxsL, _⟩ := reduceVecW_vec_bound pW (encodePairList rs) vW hv
      let jU := sndWord (findPivotW (reduceVecW pW (encodePairList rs) vW))
      let scW := vecScaleW pW (invZModB pW (listNthW jU (reduceVecW pW (encodePairList rs) vW)))
        (reduceVecW pW (encodePairList rs) vW)
      have hjL : jU.length ≤ M := by dsimp only [jU]; rw [hrxsEq]; exact le_trans (findPivotW_snd_le_len rxs) hrxsL
      have hscB : VecWordBound pW M scW := by
        dsimp only [scW, vecScaleW]; rw [hrxsEq, pairListMap2W_encode]
        refine ⟨_, rfl, by simp [hrxsL], fun _ hy => ?_⟩
        rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
        simp only [fstWord_pairWord, sndWord_pairWord]; exact (zmod_ops_length_le _ _ _).2.2.2.1
      change BasisWordBound2 pW wU.length M (insertPivotRowW (pairWord jU scW) (encodePairList rs))
      rw [insertPivotRowW_eq_insert]; obtain ⟨hLen, hMem⟩ := insertWordList_len_mem (pairWord jU scW) rs
      exact ⟨insertWordList (pairWord jU scW) rs, rfl, by omega, fun r hr => by
        rcases hMem r hr with rfl | hmem; exact ⟨by simp, by simpa using hjL, by simpa using hscB⟩; exact hrows r hmem⟩
    · simp only [↓reduceIte]; exact ⟨rs, rfl, hrl, hrows⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨rs, rfl, hrl, hrows⟩

private theorem vecHadamardW_bound_of_vec (pW : Word) {M : Nat} {vW dW : Word} (hv : VecWordBound pW M vW) :
    VecWordBound pW M (vecHadamardW pW vW dW) := by
  rcases hv with ⟨xs, rfl, hxl, _⟩; dsimp only [vecHadamardW]
  rw [PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq, pairListMap2W_encode]
  refine ⟨_, rfl, by simp [hxl], fun _ hy => ?_⟩
  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
  simp only [fstWord_pairWord, sndWord_pairWord]; exact (zmod_ops_length_le _ _ _).2.2.2.1

private def rsLayerCandsW (pW diagsW prevBW : Word) : Word :=
  PNP.BinarySATToCanonicalCNF.pairListFlatMapW
    (fun diagW u => pairListMap2W (fun rowW u2 => vecHadamardW (fstWord u2) (sndWord rowW) (sndWord u2))
      (sndWord u) (pairWord (fstWord u) diagW)) diagsW (pairWord pW prevBW)

private def rsLayerStepW (pW wU diagsW prevBW : Word) : Word :=
  pairListStateFoldl (fun candW acc u => insertVecGuardedW (fstWord u) (sndWord u) acc (normVecW (fstWord u) candW))
    (rsLayerCandsW pW diagsW prevBW) [] (pairWord pW wU)

private theorem core_basisCapW_of {fp fw fM : Word → Word} (hp : CorePolyTimeFn fp) (hw : CorePolyTimeFn fw)
    (hM : CorePolyTimeFn fM) :
    CorePolyTimeFn (fun u => List.replicate ((fw u).length * (2 * (2 * (fM u).length + (fM u).length *
      (2 * (fp u).length + 1) + 1) + 1)) true) :=
  let h1 := core_unaryId hw; let h2 := core_unaryId hM; let h3 := core_unaryId hp
  let hIn :=
    core_append (core_append (core_append h2 h2) (core_unaryLenMul h2 (core_append (core_append h3 h3) (core_const
    [true])))) (core_const [true])
  (core_unaryLenMul h1 (core_append (core_append hIn hIn) (core_const [true]))).of_eq fun _ => by
    simp only [List.length_append, List.length_singleton, List.length_replicate]; congr 1; ring

private theorem core_rsLayerStepW_of {fp fw fd fPrev : Word → Word} (hp : CorePolyTimeFn fp) (hw : CorePolyTimeFn fw)
    (hd : CorePolyTimeFn fd) (hPrev : CorePolyTimeFn fPrev) :
    CorePolyTimeFn (fun u => rsLayerStepW (fp u) (fw u) (fd u) (fPrev u)) := by
  have hCands : CorePolyTimeFn (fun u => rsLayerCandsW (fp u) (fd u) (fPrev u)) :=
    PNP.BinaryRatPolyWordCore.sa_core_pairListFlatMapW_any hd (core_pair hp hPrev)
      (core_pairListMap2W_of (core_snd_of core_snd) (core_pair (core_fst_of core_snd) core_fst)
        (core_vecHadamardW_of (core_fst_of core_snd) (core_snd_of core_fst) (core_snd_of core_snd)))
  refine (core_pairListStateFoldl_len (itemStep := fun candW acc u =>
    insertVecGuardedW (fp u) (fw u) acc (normVecW (fp u) candW))
    hCands (core_const []) (core_basisCapW_of hp hw hCands)
    (core_insertVecGuardedW_of (core_comp hp (core_snd_of core_snd)) (core_comp hw (core_snd_of core_snd))
      (core_fst_of core_snd) (core_pairListMap2W_of core_fst (core_comp hp (core_snd_of core_snd)) (core_modNatB_of
        core_fst core_snd)))
    (fun u st _ => BasisWordBound2 (fp u) (fw u).length (rsLayerCandsW (fp u) (fd u) (fPrev u)).length st)
    (fun _ => ⟨[], rfl, Nat.zero_le _, fun _ h => by cases h⟩)
    (fun _ _ _ _ h => by rw [List.length_replicate]; exact basisWordBound2_length_le h)
    (fun u item _ _ _ hstepLen hrem h => by
      obtain ⟨xs, hEq, hL, hB⟩ := normVecW_vec_bound (fp u) item
      exact insertVecGuardedW_preserves_bound2 h ⟨xs, hEq, by omega, hB⟩)).of_eq fun _ => by
    dsimp only [rsLayerStepW]; exact pairListStateFoldl_congr fun _ _ => by simp only [fstWord_pairWord,
      sndWord_pairWord]

private theorem rsLayerStepW_preserves_bound2 {pW wU diagsW prevBW : Word} {M : Nat}
    (hPrev : BasisWordBound2 pW wU.length M prevBW) :
    BasisWordBound2 pW wU.length M (rsLayerStepW pW wU diagsW prevBW) := by
  rcases hPrev with ⟨rs, rfl, _, hrows⟩
  obtain ⟨_, _, cs, hcsEq, hcsB⟩ := pairListStateFoldl_inv
    (step := fun diagW st u => pairListConcatW (pairListMap2W (fun rowW u2 =>
      vecHadamardW (fstWord u2) (sndWord rowW) (sndWord u2))
      (sndWord u) (pairWord (fstWord u) diagW)) st)
    (fun st _ => ∃ cs : List Word, st = encodePairList cs ∧ ∀ c ∈ cs, VecWordBound pW M c)
    (pairListReverseW diagsW) [] (pairWord pW (encodePairList rs)) ⟨[], rfl, fun _ h => by cases h⟩
    (fun _ _ _ _ _ _ ⟨_, hEq, hacc⟩ => by
      rw [hEq]; simp only [fstWord_pairWord, sndWord_pairWord, pairListMap2W_encode, pairListConcatW_encode]
      refine ⟨_, rfl, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hm | ha
      · rcases List.mem_map.mp hm with ⟨rowW, hrm, rfl⟩; exact vecHadamardW_bound_of_vec pW (hrows rowW hrm).2.2
      · exact hacc c ha)
  dsimp only [rsLayerStepW]
  rw [show rsLayerCandsW pW diagsW (encodePairList rs) = encodePairList cs from hcsEq, pairListStateFoldl_encode]
  have hfold : ∀ (l : List Word) (acc : Word), BasisWordBound2 pW wU.length M acc → (∀ c ∈ l, VecWordBound pW M c) →
      BasisWordBound2 pW wU.length M (l.foldl (fun a c => insertVecGuardedW pW wU a (normVecW pW c)) acc) := by
    intro l; induction l with
    | nil => intro _ ha _; exact ha
    | cons c _ ih =>
        intro acc ha hl; rw [List.foldl_cons]; obtain ⟨_, hcEq, hcL, _⟩ := hl c List.mem_cons_self
        have hnc : VecWordBound pW M (normVecW pW c) := by
          dsimp only [normVecW]; rw [hcEq, pairListMap2W_encode]
          refine ⟨_, rfl, by simp [hcL], fun _ hy => ?_⟩
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact modNatB_length_le _ _
        exact ih _ (insertVecGuardedW_preserves_bound2 ha hnc) fun x hx => hl x (List.mem_cons_of_mem _ hx)
  simpa [fstWord_pairWord, sndWord_pairWord] using hfold cs [] ⟨[], rfl, Nat.zero_le _, fun _ h => by cases h⟩ hcsB

private def rsLayerBasesW (pW dU startW diagsW : Word) : Word :=
  let wU := pairListLenUnaryW startW
  (List.range dU.length).foldl (fun acc _ =>
    rsLayerStepW pW wU diagsW acc) (insertVecGuardedW pW wU [] (normVecW pW startW))

private theorem core_rsLayerBasesW_of {fp fd fs fds : Word → Word} (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd)
    (hs : CorePolyTimeFn fs) (hds : CorePolyTimeFn fds) :
    CorePolyTimeFn (fun u => rsLayerBasesW (fp u) (fd u) (fs u) (fds u)) :=
  let hwU := core_pairListLenUnaryW_of hs
  (core_boundedIndexFold_len (stepFn := fun u _ st => rsLayerStepW (fp u) (pairListLenUnaryW (fs u)) (fds u) st)
    hd (core_insertVecGuardedW_of hp hwU (core_const []) (core_pairListMap2W_of hs hp (core_modNatB_of core_fst
      core_snd)))
    (core_basisCapW_of hp hwU hs) (core_rsLayerStepW_of (core_comp hp core_fst)
      (core_pairListLenUnaryW_of (core_comp hs core_fst)) (core_comp hds core_fst) (core_snd_of core_snd))
    (fun u _ st => BasisWordBound2 (fp u) (pairListLenUnaryW (fs u)).length (fs u).length st)
    (fun u => insertVecGuardedW_preserves_bound2 ⟨[], rfl, Nat.zero_le _, fun _ h =>
      by cases h⟩ (normVecW_vec_bound (fp u) (fs u)))
    (fun _ _ _ _ hinv => rsLayerStepW_preserves_bound2 hinv)
    (fun _ _ _ hinv => by rw [List.length_replicate]; exact basisWordBound2_length_le hinv)).of_eq fun _ => rfl

/-- Word-level deterministic diagonal Raz–Shpilka zero test (`acceptVec = 1`). -/
def rsDiagZeroTestW (pW dU startW diagsW : Word) : Bool :=
  pairListAllW (fun rowW p => (vecSumW p (sndWord rowW)).isEmpty) (rsLayerBasesW pW dU startW diagsW) pW

/-- `CorePolyTimeFn` closure for `rsDiagZeroTestW`. -/
theorem core_rsDiagZeroTestW_of {fp fd fs fds : Word → Word} (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd)
    (hs : CorePolyTimeFn fs) (hds : CorePolyTimeFn fds) :
    CorePolyTimeFn (fun u => [rsDiagZeroTestW (fp u) (fd u) (fs u) (fds u)]) :=
  core_pairListAllW_of (core_rsLayerBasesW_of hp hd hs hds) hp (core_isNil_of (core_vecSumW_of core_snd (core_snd_of
    core_fst)))

/-- `List.Forall₂` closure under list append. -/
theorem forall2_append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) : List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with | nil => exact h2 | cons ha _ ih => exact List.Forall₂.cons ha ih

private theorem rsDiagZeroTestW_spec {p m d W : Nat} [Fact p.Prime] {pW startW diagsW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p) (A : HomogNCABP (ZMod p) m d W)
    (diag : Fin m → Fin W → ZMod p) (hStart : ZModVecRel p pW W startW A.startVec)
    (hDiag : ∀ t i u v, A.layerWeight t i u v = if u = v then diag i v else 0) (hAcc : ∀ v, A.acceptVec v = 1)
    (hDiags : ∃ ds : List Word, diagsW = encodePairList ds ∧ ds.length = m ∧
      ∀ i : Fin m, ZModVecRel p pW W (ds.getD i.val []) (diag i)) :
    rsDiagZeroTestW pW (List.replicate d true) startW diagsW = razShpilkaZeroTest A := by
  have hp : Nat.Prime p := Fact.out
  have hStepEq : ∀ (t : Fin d) (i : Fin m) (v : Fin W → ZMod p),
      HomogNCABP.stepRow (A.layerWeight t i) v = fun j => v j * diag i j := fun t i v => by
    ext j; simp only [HomogNCABP.stepRow, hDiag]
    rw [Finset.sum_eq_single j]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ j) h
  rcases hDiags with ⟨ds, rfl, hdsL, hdsS⟩
  have hNormEq := normVecW_of_vecRel hp hpD hStart
  have hwU : pairListLenUnaryW startW = List.replicate W true := by
    rcases hStart with ⟨_, rfl, hL, _⟩; rw [pairListLenUnaryW_encode, hL]
  have hNil : ZModBasisRel p pW W [] ([] : PNP.RazShpilkaDeterministicNCPIT.PivotBasis (ZMod p) W) := ⟨[], rfl,
    List.Forall₂.nil⟩
  have hStepSpec : ∀ (t : Fin d) (prevBW : Word) (prevB : PNP.RazShpilkaDeterministicNCPIT.PivotBasis (ZMod p) W),
      ZModBasisRel p pW W prevBW prevB →
      ZModBasisRel p pW W (rsLayerStepW pW (List.replicate W true) (encodePairList ds) prevBW)
        (PNP.RazShpilkaDeterministicNCPIT.razShpilkaBasisStep (A.layerWeight t) prevB) := by
    intro t prevBW prevB ⟨rs, hPrevEq, hFor⟩; subst hPrevEq
    have hcands : ∃ cs : List Word, rsLayerCandsW pW (encodePairList ds) (encodePairList rs) = encodePairList cs ∧
        List.Forall₂ (ZModVecRel p pW W) cs
          ((List.finRange m).flatMap fun i => prevB.map fun row => HomogNCABP.stepRow (A.layerWeight t i) row.2) := by
      dsimp only [rsLayerCandsW]
      rw [PNP.BinaryRatPolyWordCore.sa_pairListFlatMapW_encode_at _
        (fun dW => rs.map fun rowW => vecHadamardW pW (sndWord rowW) dW) ds (pairWord pW (encodePairList rs))
        (fun _ => by simp [pairListMap2W_encode, fstWord_pairWord, sndWord_pairWord])]
      refine ⟨_, rfl, ?_⟩
      have hdsF : List.Forall₂ (fun dW (i : Fin m) => ZModVecRel p pW W dW (diag i)) ds (List.finRange m) :=
        List.forall₂_iff_get.mpr ⟨by simp [hdsL], fun k hk1 _ => by
          have h1 := hdsS ⟨k, by omega⟩; rw [list_getD_eq_getElem ds hk1] at h1; simpa using h1⟩
      have hfm : ∀ l1 l2, List.Forall₂ (fun dW (i : Fin m) => ZModVecRel p pW W dW (diag i)) l1 l2 →
          List.Forall₂ (ZModVecRel p pW W) (l1.flatMap fun dW => rs.map fun rowW => vecHadamardW pW (sndWord rowW) dW)
            (l2.flatMap fun i => prevB.map fun row => HomogNCABP.stepRow (A.layerWeight t i) row.2) := by
        intro l1 l2 hF; induction hF with
        | nil => exact List.Forall₂.nil
        | @cons dW i _ _ hd1 _ ihF =>
            simp only [List.flatMap_cons]; refine forall2_append ?_ ihF
            have hmap : ∀ r1 r2, List.Forall₂ (ZModPivotRowRel p pW W) r1 r2 →
                List.Forall₂ (ZModVecRel p pW W) (r1.map fun rowW => vecHadamardW pW (sndWord rowW) dW)
                  (r2.map fun row => HomogNCABP.stepRow (A.layerWeight t i) row.2) := by
              intro r1 r2 hrF; induction hrF with
              | nil => exact List.Forall₂.nil
              | @cons _ r _ _ hrh _ ihr =>
                  exact List.Forall₂.cons
                    (by dsimp only; rw [hStepEq t i r.2]; exact vecHadamardW_spec hp hpC hpD hrh.2 hd1) ihr
            exact hmap rs prevB hFor
      exact hfm ds (List.finRange m) hdsF
    rcases hcands with ⟨cs, hcsEq, hcsF⟩
    dsimp only [rsLayerStepW, PNP.RazShpilkaDeterministicNCPIT.razShpilkaBasisStep]; rw [hcsEq,
      pairListStateFoldl_encode]
    have hfold : ∀ l1 l2, List.Forall₂ (ZModVecRel p pW W) l1 l2 → ∀ accW accB,
        PNP.RazShpilkaDeterministicNCPIT.ValidBasis accB → ZModBasisRel p pW W accW accB →
        ZModBasisRel p pW W (l1.foldl (fun a c => insertVecGuardedW pW (List.replicate W true) a (normVecW pW c)) accW)
          (l2.foldl PNP.RazShpilkaDeterministicNCPIT.insertVec accB) := by
      intro l1 l2 hF; induction hF with
      | nil => intro _ _ _ hAcc; exact hAcc
      | @cons _ c _ _ hc _ ih =>
          intro _ _ hV hAcc; rw [List.foldl_cons, List.foldl_cons, normVecW_of_vecRel hp hpD hc]
          exact ih _ _ (PNP.RazShpilkaDeterministicNCPIT.validBasis_insertVec hV c) (insertVecGuardedW_spec hpC hpD hV
            hAcc hc)
    simpa [fstWord_pairWord,
      sndWord_pairWord] using hfold cs _ hcsF [] [] PNP.RazShpilkaDeterministicNCPIT.validBasis_nil hNil
  have hLayers : ∀ (k : Nat) (hk : k ≤ d), ZModBasisRel p pW W
      ((List.range k).foldl (fun acc _ => rsLayerStepW pW (List.replicate W true) (encodePairList ds) acc)
        (insertVecGuardedW pW (List.replicate W true) [] startW))
      (PNP.RazShpilkaDeterministicNCPIT.razShpilkaLayerBases A k hk) := by
    intro k; induction k with
    | zero => intro _; simpa [PNP.RazShpilkaDeterministicNCPIT.razShpilkaLayerBases] using
        insertVecGuardedW_spec hpC hpD PNP.RazShpilkaDeterministicNCPIT.validBasis_nil hNil hStart
    | succ k ih => intro hk; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                   exact hStepSpec ⟨k, hk⟩ _ _ (ih (Nat.le_of_succ_le hk))
  obtain ⟨rs, hrsEq, hFor⟩ := hLayers d le_rfl
  dsimp only [rsDiagZeroTestW, rsLayerBasesW, razShpilkaZeroTest]
  rw [hwU, hNormEq, List.length_replicate, hrsEq, pairListAllW_encode]
  have hallEq : ∀ lW lB, List.Forall₂ (ZModPivotRowRel p pW W) lW lB →
      (lW.all fun rowW => (vecSumW pW (sndWord rowW)).isEmpty) =
        (lB.all fun row => decide (HomogNCABP.dotVec row.2 A.acceptVec = 0)) := by
    intro lW lB hF; induction hF with
    | nil => rfl
    | @cons _ r _ _ hr _ ih =>
        rw [List.all_cons, List.all_cons, ih]; congr 1
        obtain ⟨hsC, hsD⟩ := vecSumW_spec hp hpC hpD hr.2
        rw [Bool.eq_iff_iff, decide_eq_true_eq, isCanonZModB_isEmpty_iff hp hpD hsC, hsD]; simp [HomogNCABP.dotVec,
          hAcc]
  exact hallEq rs _ hFor

private def diagSymmStartW (pW dU pow2U hgW : Word) : Word :=
  PNP.BinarySATToCanonicalCNF.pairListFlatMapW
    (fun gW u => pairListMap2W (fun mW u2 => if bitmaskCardParityB (fstWord (sndWord u2)) mW
        then negZModB (fstWord u2) (sndWord (sndWord u2)) else sndWord (sndWord u2))
      (natBinRangeW (sndWord (sndWord u))) (pairWord (fstWord u) (pairWord (fstWord (sndWord u)) (modNatB (fstWord gW)
        (fstWord u)))))
    hgW (pairWord pW (pairWord dU pow2U))

private def diagEntryW (pW maskW fsW iU : Word) : Word :=
  pairListStateFoldl (fun item acc u => if bitmaskContainsB (false :: fstWord u) (fstWord item) then
      addZModB (fstWord (sndWord u)) acc (listNthW (sndWord (sndWord u)) (sndWord item)) else acc)
    (PNP.BinarySATToCanonicalCNF.pairListZipIdxW fsW) [] (pairWord maskW (pairWord pW iU))

private def diagSymmDiagsW (pW mU pow2U hgW : Word) : Word :=
  pairListMap2W (fun iU u => PNP.BinarySATToCanonicalCNF.pairListFlatMapW
      (fun gW u2 => pairListMap2W (fun mW u3 =>
        diagEntryW (fstWord u3) mW (fstWord (sndWord u3)) (sndWord (sndWord u3)))
        (natBinRangeW (fstWord (sndWord u2))) (pairWord (fstWord u2) (pairWord (sndWord gW) (sndWord (sndWord u2)))))
      (sndWord (sndWord u)) (pairWord (fstWord u) (pairWord (fstWord (sndWord u)) iU)))
    (unaryRangeW mU) (pairWord pW (pairWord pow2U hgW))

/-- Full word-level diagonal Raz–Shpilka PIT on an encoded homogeneous gate list `hgW`. -/
def rsDiagHomogPITW (pW dU mU pow2U hgW : Word) : Bool :=
  rsDiagZeroTestW pW dU (diagSymmStartW pW dU pow2U hgW) (diagSymmDiagsW pW mU pow2U hgW)

private theorem core_diagEntryW_of {fp fm ffs fi : Word → Word} (hp : CorePolyTimeFn fp) (hm : CorePolyTimeFn fm)
    (hfs : CorePolyTimeFn ffs) (hi : CorePolyTimeFn fi) :
    CorePolyTimeFn (fun u => diagEntryW (fp u) (fm u) (ffs u) (fi u)) :=
  (core_pairListStateFoldl_len
    (itemStep := fun item acc u => if bitmaskContainsB (false :: fm u) (fstWord item) then
      addZModB (fp u) acc (listNthW (fi u) (sndWord item)) else acc)
    (PNP.BinarySATToCanonicalCNF.core_pairListZipIdxW_of hfs) (core_const []) hp
    (core_iteBool (core_bitmaskContainsB_of (core_consBit_of (core_comp hm (core_snd_of core_snd)) false) (core_fst_of
      core_fst))
      (core_addZModB_of (core_comp hp (core_snd_of core_snd)) (core_fst_of core_snd)
        (core_listNthW_of (core_comp hi (core_snd_of core_snd)) (core_snd_of core_fst))) (core_fst_of core_snd))
    (fun u st _ => st.length ≤ (fp u).length) (fun _ => Nat.zero_le _) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => by split_ifs; exact (zmod_ops_length_le _ _ _).1; exact h)).of_eq fun _ => by
    dsimp only [diagEntryW]; exact pairListStateFoldl_congr fun _ _ => by simp only [fstWord_pairWord, sndWord_pairWord]

/-- `CorePolyTimeFn` closure for `rsDiagHomogPITW`. -/
theorem core_rsDiagHomogPITW_of {fp fd fm fpw fhg : Word → Word} (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd)
    (hm : CorePolyTimeFn fm) (hpw : CorePolyTimeFn fpw) (hhg : CorePolyTimeFn fhg) :
    CorePolyTimeFn (fun u => [rsDiagHomogPITW (fp u) (fd u) (fm u) (fpw u) (fhg u)]) :=
  core_rsDiagZeroTestW_of hp hd
    (PNP.BinaryRatPolyWordCore.sa_core_pairListFlatMapW_any hhg (core_pair hp (core_pair hd hpw))
      (core_pairListMap2W_of (core_natBinRangeW_of (core_snd_of (core_snd_of core_snd)))
        (core_pair (core_fst_of core_snd) (core_pair (core_fst_of (core_snd_of core_snd))
          (core_modNatB_of (core_fst_of core_fst) (core_fst_of core_snd))))
        (core_iteBool (core_bitmaskCardParityB_of (core_fst_of (core_snd_of core_snd)) core_fst)
          (core_negZModB_of (core_fst_of core_snd) (core_snd_of (core_snd_of core_snd)))
          (core_snd_of (core_snd_of core_snd)))))
    (core_pairListMap2W_of (core_unaryRangeW_of hm) (core_pair hp (core_pair hpw hhg))
      (PNP.BinaryRatPolyWordCore.sa_core_pairListFlatMapW_any (core_snd_of (core_snd_of core_snd))
        (core_pair (core_fst_of core_snd) (core_pair (core_fst_of (core_snd_of core_snd)) core_fst))
        (core_pairListMap2W_of (core_natBinRangeW_of (core_fst_of (core_snd_of core_snd)))
          (core_pair (core_fst_of core_snd) (core_pair (core_snd_of core_fst) (core_snd_of (core_snd_of core_snd))))
          (core_diagEntryW_of (core_fst_of core_snd) core_fst (core_fst_of (core_snd_of core_snd))
            (core_snd_of (core_snd_of core_snd))))))

/-- Indexed lookup into `ls.flatMap (fun a => (List.range K).map (f a))` via `q / K` and `q % K`. -/
theorem flatMap_range_getD {α : Type} (ls : List α) (K : Nat) (f : α → Nat → Word)
    (hK : 0 < K) (q : Nat) (hq : q < ls.length * K) :
    (ls.flatMap fun a => (List.range K).map fun k => f a k).getD q [] =
      f (ls[q / K]'(Nat.div_lt_of_lt_mul (Nat.mul_comm ls.length K ▸ hq))) (q % K) := by
  induction ls generalizing q with
  | nil => simp at hq
  | cons a tl ih =>
      rw [List.flatMap_cons]
      by_cases hlt : q < K
      · rw [list_getD_append_left _ _ _ _ (by simp [hlt]), list_getD_eq_getElem _ (by simp [hlt])]
        simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      · have hq' : q - K < tl.length * K := by simp only [List.length_cons, Nat.add_mul, one_mul] at hq; omega
        rw [list_getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.length_range, ih (q - K) hq']
        have hdiv' : q / K = (q - K) / K + 1 := by
          conv_lhs => rw [show q = (q - K) + K by omega]
          exact Nat.add_div_right (q - K) hK
        have hmod' : (q - K) % K = q % K := (Nat.add_mod_right (q - K) K).symm.trans (congrArg (· % K) (by omega))
        simp [hdiv', hmod']

private theorem diagEntryW_spec {p m d : Nat} (hp : Nat.Prime p) {pW fsW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p) {G : HomogDepth3Gate (ZMod p) m d}
    (hfs : ∃ l : List Word, fsW = encodePairList l ∧ l.length = d ∧
      ∀ j : Fin d, ∃ cs : List Word, l.getD j.val [] = encodePairList cs ∧ cs.length = m ∧
        ∀ i : Fin m, isCanonZModB pW (cs.getD i.val []) = true ∧ decodeZModB p (cs.getD i.val []) = G.factors j i)
    (sIdx : Nat) (i : Fin m) :
    isCanonZModB pW (diagEntryW pW (encodeNatB sIdx) fsW (List.replicate i.val true)) = true ∧
    decodeZModB p (diagEntryW pW (encodeNatB sIdx) fsW (List.replicate i.val true)) =
      ∑ j ∈ bitmaskFinset d sIdx, G.factors j i := by
  rcases hfs with ⟨l, rfl, hlL, hlS⟩
  dsimp only [diagEntryW]; rw [PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq, pairListStateFoldl_encode,
    List.foldl_map]
  have hgen : ∀ (xs : List (Word × Nat)) (acc : Word), isCanonZModB pW acc = true →
      (∀ q ∈ xs, q.2 < d ∧ q.1 = l.getD q.2 []) →
      let res := xs.foldl (fun a q => if bitmaskContainsB (false :: encodeNatB sIdx) (PNP.SATCertificate.unary q.2) then
        addZModB pW a (listNthW (List.replicate i.val true) q.1) else a) acc
      isCanonZModB pW res = true ∧ decodeZModB p res = decodeZModB p acc +
        (xs.map fun q => if h : q.2 < d then if sIdx.testBit q.2 then G.factors ⟨q.2, h⟩ i else 0 else 0).sum := by
    intro xs; induction xs with
    | nil => intro _ hc _; simp [hc]
    | cons q _ ih =>
        intro acc hc hall; have hq := hall q List.mem_cons_self
        rw [List.foldl_cons, List.map_cons, List.sum_cons, bitmaskContainsB_cons_false_unary]
        rcases hlS ⟨q.2, hq.1⟩ with ⟨cs, hcsEq, _, hcsS⟩
        cases sIdx.testBit q.2
        · simp only [Bool.false_eq_true, ↓reduceIte, hq.1, ↓reduceDIte, zero_add]
          exact ih acc hc fun y hy => hall y (List.mem_cons_of_mem _ hy)
        · simp only [↓reduceIte, hq.1, ↓reduceDIte, hq.2, hcsEq, listNthW_encode]
          have ha := (zmod_word_ops_spec hp hpC hpD hc (hcsS i).1).1
          obtain ⟨hc1, hd1⟩ := ih _ ha.1 fun y hy => hall y (List.mem_cons_of_mem _ hy)
          exact ⟨hc1, by rw [hd1, ha.2.2, (hcsS i).2, add_assoc]⟩
  have hfe : (l.zipIdx.foldl (fun acc x => if bitmaskContainsB (false :: fstWord (pairWord (encodeNatB sIdx)
      (pairWord pW (List.replicate i.val true)))) (fstWord (pairWord (PNP.SATCertificate.unary x.2) x.1)) then
        addZModB (fstWord (sndWord (pairWord (encodeNatB sIdx) (pairWord pW (List.replicate i.val true))))) acc
          (listNthW (sndWord (sndWord (pairWord (encodeNatB sIdx) (pairWord pW (List.replicate i.val true)))))
            (sndWord (pairWord (PNP.SATCertificate.unary x.2) x.1))) else acc) []) =
      l.zipIdx.foldl (fun a q => if bitmaskContainsB (false :: encodeNatB sIdx) (PNP.SATCertificate.unary q.2) then
        addZModB pW a (listNthW (List.replicate i.val true) q.1) else a) [] :=
    congr_arg (fun fn => List.foldl fn [] l.zipIdx) (funext fun _ => funext fun _ => by simp only [fstWord_pairWord,
      sndWord_pairWord])
  rw [hfe]
  obtain ⟨hc, hd⟩ := hgen l.zipIdx [] (by simp [isCanonZModB, isCanonNatB, ltNatB_iff, hpD, hp.pos]) fun q hq => by
    obtain ⟨_, hm⟩ := List.mem_zipIdx hq; simp only [Nat.sub_zero] at hm
    exact ⟨by omega, by rw [list_getD_eq_getElem l (by omega), hm.2]⟩
  refine ⟨hc, ?_⟩
  rw [hd, show decodeZModB p [] = 0 by simp [decodeZModB], zero_add,
    list_zipIdx_sum_eq_fin l hlL (fun k => if h : k < d then if sIdx.testBit k then G.factors ⟨k, h⟩ i else 0 else 0),
    show (∑ j : Fin d, if h : j.val < d then if sIdx.testBit j.val then G.factors ⟨j.val, h⟩ i else 0 else 0) =
      ∑ j : Fin d, if sIdx.testBit j.val = true then G.factors j i else 0 from Finset.sum_congr rfl fun j _ =>
        by simp [j.isLt],
    ← Finset.sum_filter]; rfl

/-- Exact equivalence between `rsDiagHomogPITW` and `razShpilkaZeroTest (bitmaskSymmHomogNCABP H)`. -/
theorem rsDiagHomogPITW_spec {p m d B : Nat} [Fact p.Prime] {hgW : Word} {H : HomogDepth3SPS (ZMod p) m d}
    (hH : HomogGatesRel (zmodWordModel p) B hgW H) :
    rsDiagHomogPITW (encodeNatB p) (List.replicate d true) (List.replicate m true) (List.replicate (2 ^ d) true) hgW =
      razShpilkaZeroTest (bitmaskSymmHomogNCABP H) := by
  have hp : Nat.Prime p := Fact.out
  have hpC := isCanonNatB_encodeNatB p; have hpD := decodeNatB_encodeNatB p
  rcases hH with ⟨gWs, rfl, hFor⟩; have hlenEq : gWs.length = H.gates.length := hFor.length_eq
  let pW := encodeNatB p; let A := bitmaskSymmHomogNCABP H
  let hW : H.gates.length * 2 ^ d = H.size * 2 ^ d := rfl
  let diag : Fin m → Fin (H.size * 2 ^ d) → ZMod p := fun i q =>
    let idx := (finProdFinEquiv (m := H.gates.length) (n := 2 ^ d)).symm (Fin.cast hW.symm q)
    ∑ j ∈ bitmaskFinset d idx.2.val, (H.gates.get idx.1).factors j i
  have h1 : ∀ x : Fin (H.size * 2 ^ d), ((finProdFinEquiv (m := H.gates.length * 2 ^ d) (n := 1)).symm
      (Fin.cast (show H.gates.length * 2 ^ d * 1 = H.size * 2 ^ d from by simp [HomogDepth3SPS.size]).symm x)).1 =
      Fin.cast hW.symm x := fun x => by apply Fin.ext; simp [finProdFinEquiv, Fin.divNat]
  have hIdx : ∀ q : Fin (H.size * 2 ^ d),
      ((finProdFinEquiv (m := H.gates.length) (n := 2 ^ d)).symm (Fin.cast hW.symm q)).1 =
        ⟨q.val / 2 ^ d, Nat.div_lt_of_lt_mul (Nat.mul_comm H.gates.length (2 ^ d) ▸ q.isLt)⟩ ∧
      ((finProdFinEquiv (m := H.gates.length) (n := 2 ^ d)).symm (Fin.cast hW.symm q)).2.val = q.val % 2 ^ d := fun q =>
    ⟨by apply Fin.ext; simp [finProdFinEquiv, Fin.divNat], by simp [finProdFinEquiv, Fin.modNat]⟩
  have hStartRel : ZModVecRel p pW (H.size * 2 ^ d)
      (diagSymmStartW pW (List.replicate d true) (List.replicate (2 ^ d) true) (encodePairList gWs)) A.startVec := by
    dsimp only [diagSymmStartW]
    rw [PNP.BinaryRatPolyWordCore.sa_pairListFlatMapW_encode_at _
      (fun gW => (List.range (2 ^ d)).map fun sIdx => if bitmaskCardParityB (List.replicate d true) (encodeNatB sIdx)
        then negZModB pW (modNatB (fstWord gW) pW) else modNatB (fstWord gW) pW)
      gWs _ (fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord, natBinRangeW_replicate, pairListMap2W_encode, List.map_map]
        rfl)]
    refine ⟨_, rfl, by simp [List.length_flatMap, hlenEq, HomogDepth3SPS.size], fun q => ?_⟩
    have hq' : q.val < gWs.length * 2 ^ d := by rw [hlenEq]; exact q.isLt
    rw [flatMap_range_getD gWs (2 ^ d) _ (Nat.pow_pos (by decide)) q.val hq']
    have hdivLt : q.val / 2 ^ d < gWs.length := Nat.div_lt_of_lt_mul (Nat.mul_comm gWs.length (2 ^ d) ▸ hq')
    have hgRel := (List.forall₂_iff_get.mp hFor).2 (q.val / 2 ^ d) hdivLt (by rw [← hlenEq]; exact hdivLt)
    have hAStart : A.startVec q = (H.gates.get ⟨q.val / 2 ^ d, by rw [← hlenEq]; exact hdivLt⟩).coeff *
        (-1 : ZMod p) ^ (d - (bitmaskFinset d (q.val % 2 ^ d)).card) := by
      dsimp only [A, bitmaskSymmHomogNCABP, castWidth, HomogNCABP.directSum, ryserSingleBlock]
      rw [h1 q, (hIdx q).1, (hIdx q).2]
    have hgDec : decodeZModB p (fstWord (gWs.get ⟨q.val / 2 ^ d, hdivLt⟩)) =
        (H.gates.get ⟨q.val / 2 ^ d, by rw [← hlenEq]; exact hdivLt⟩).coeff := hgRel.2.1
    have hgGet : gWs[q.val / 2 ^ d]'hdivLt = gWs.get ⟨q.val / 2 ^ d, hdivLt⟩ := rfl
    rw [hgGet, modNatB_of_isCanonZModB hp hpD hgRel.1, bitmaskCardParityB_spec, hAStart, neg_one_pow_parity]
    split_ifs
    · have hn := (zmod_word_ops_spec hp hpC hpD hgRel.1 hgRel.1).2.1; exact ⟨hn.1, by rw [hn.2.2, hgDec, mul_neg_one]⟩
    · exact ⟨hgRel.1, by rw [hgDec, mul_one]⟩
  have hDiagsRel : ∃ ds : List Word, diagSymmDiagsW pW (List.replicate m true) (List.replicate (2 ^ d) true)
      (encodePairList gWs) = encodePairList ds ∧ ds.length = m ∧
      ∀ i : Fin m, ZModVecRel p pW (H.size * 2 ^ d) (ds.getD i.val []) (diag i) := by
    dsimp only [diagSymmDiagsW]; rw [unaryRangeW_replicate, pairListMap2W_encode, List.map_map]
    refine ⟨_, rfl, by simp, fun i => ?_⟩
    rw [list_getD_eq_getElem _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    simp only [Function.comp_apply, fstWord_pairWord, sndWord_pairWord]
    rw [PNP.BinaryRatPolyWordCore.sa_pairListFlatMapW_encode_at _
      (fun gW => (List.range (2 ^ d)).map fun sIdx =>
        diagEntryW pW (encodeNatB sIdx) (sndWord gW) (List.replicate i.val true))
      gWs _ (fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord, natBinRangeW_replicate, pairListMap2W_encode, List.map_map]
        rfl)]
    refine ⟨_, rfl, by simp [List.length_flatMap, hlenEq, HomogDepth3SPS.size], fun q => ?_⟩
    have hq' : q.val < gWs.length * 2 ^ d := by rw [hlenEq]; exact q.isLt
    rw [flatMap_range_getD gWs (2 ^ d) _ (Nat.pow_pos (by decide)) q.val hq']
    have hdivLt : q.val / 2 ^ d < gWs.length := Nat.div_lt_of_lt_mul (Nat.mul_comm gWs.length (2 ^ d) ▸ hq')
    have hgRel := (List.forall₂_iff_get.mp hFor).2 (q.val / 2 ^ d) hdivLt (by rw [← hlenEq]; exact hdivLt)
    rcases hgRel.2.2.2 with ⟨lfs, hlfsEq, hlfsL, hlfsS⟩
    have hde := diagEntryW_spec hp hpC hpD (G := H.gates.get ⟨q.val / 2 ^ d, by rw [← hlenEq]; exact hdivLt⟩)
      ⟨lfs, hlfsEq, hlfsL, fun j => by rcases hlfsS j with ⟨cs, hcsEq, hcsL, hcsS⟩; exact ⟨cs, hcsEq, hcsL, fun k =>
        ⟨(hcsS k).1, (hcsS k).2.1⟩⟩⟩
      (q.val % 2 ^ d) i
    dsimp only [diag]; rw [(hIdx q).1, (hIdx q).2]; exact hde
  refine rsDiagZeroTestW_spec hpC hpD A diag hStartRel (fun _ _ u v => ?_) (fun _ => rfl) hDiagsRel
  dsimp only [A, bitmaskSymmHomogNCABP, castWidth, HomogNCABP.directSum, ryserSingleBlock, diag]; rw [h1 u, h1 v]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : Fin.cast hW.symm u ≠ Fin.cast hW.symm v := fun h => huv (Fin.ext (congrArg Fin.val h))
    simp [huv, hne]

/-- `mapRawGatesW id` acts as the identity on the gate list of any valid `isValidDepth3W` word. -/
theorem mapRawGatesW_id_of_valid {isSc : Word → Bool} {w : Word} (hv : isValidDepth3W isSc w = true) :
    mapRawGatesW id (sndWord (sndWord w)) = sndWord (sndWord w) := by
  dsimp only [isValidDepth3W] at hv; simp only [Bool.and_eq_true] at hv
  rcases (pairListAllW_iff _ _ _).mp hv.2 with ⟨gs, hgsEq, hgsAll⟩
  dsimp only [mapRawGatesW]; rw [hgsEq, pairListMap2W_encode]; congr 1
  refine List.ext_getElem (by simp) fun k hk1 _ => ?_
  have hk : k < gs.length := by simpa using hk1
  have hgV := hgsAll gs[k] (List.getElem_mem hk); dsimp only [isValidGateW] at hgV; simp only [Bool.and_eq_true] at hgV
  rcases (pairListAllW_iff _ _ _).mp hgV.2 with ⟨lfs, hlfsEq, hlfsAll⟩
  simp only [List.getElem_map, id_eq]; rw [hlfsEq, pairListMap2W_encode]
  conv_rhs => rw [← sa_pairWord_fst_snd_eq hgV.1.1.1, hlfsEq]
  congr 2; refine List.ext_getElem (by simp) fun j hj1 _ => ?_
  have hj : j < lfs.length := by simpa using hj1
  have hlfV := hlfsAll lfs[j] (List.getElem_mem hj); dsimp only [isValidLFW] at hlfV;
    simp only [Bool.and_eq_true] at hlfV
  rcases (pairListAllW_iff _ _ _).mp hlfV.1.1.2 with ⟨cs, hcsEq, _⟩
  simp only [List.getElem_map]; rw [hcsEq, pairListMap2W_encode, List.map_id']
  conv_rhs => rw [← sa_pairWord_fst_snd_eq hlfV.1.1.1.1, hcsEq]

/-- Encode `(n, C, d)` over `ZMod p` into a self-delimiting word with `leadingOnes = d`. -/
def encodeDepth3ZModW (p n : Nat) (C : Depth3SPS (ZMod p) n) (d : Nat) : Word :=
  encodeDepth3W (encodeZModB p) n C d

/-- General-`d` white-box PIT language over `ZMod p` via `acdm18Thm2PIT` (`d < p`). -/
noncomputable def depth3ZModThm2Lang (p : Nat) [Fact p.Prime] (w : Word) : Bool :=
  isValidDepth3W (isCanonZModB (encodeNatB p)) w &&
    acdm18Thm2PIT (decodeDepth3 (decodeZModB p) w).2.1 (decodeDepth3 (decodeZModB p) w).2.2

/-- Polynomial-time slice (`d ≤ c * log₂(n + 2)`) for `Theorem 2` over fixed `ZMod p`. -/
noncomputable def depth3ZModThm2SliceLang (p : Nat) [Fact p.Prime] (c : Nat) (w : Word) : Bool :=
  depth3ZModThm2Lang p w &&
    unaryLe (fstWord w) (List.replicate (c * Nat.log2 ((fstWord (sndWord w)).length + 2)) true)

/-- **`Theorem 2` over Fixed Prime `ZMod p` (`BMDecidableInP ∧ InBM_P` on `d ≤ c * log₂(n + 2)` +
General-`d` `2^{O(d)} * poly` Uniform FPT):** realizes `acdm18Thm2PIT` via word-level diagonal
Raz–Shpilka (`rsDiagHomogPITW`). -/
theorem acdm18_thm2_zmod_in_BM_P_and_fpt (p : Nat) [Fact p.Prime] (c : Nat) :
    (BMDecidableInP (depth3ZModThm2SliceLang p c) ∧
      PNP.ClockedAlternationCore.InBM_P (depth3ZModThm2SliceLang p c)) ∧
    (∀ {n d : Nat} (C : Depth3SPS (ZMod p) n), C.HasProdDegreeBound d → d < p →
      d ≤ c * Nat.log2 (n + 2) →
      (depth3ZModThm2SliceLang p c (encodeDepth3ZModW p n C d) = true ↔ C.toMvPoly = 0)) ∧
    (∃ (prog : PNP.BinaryMachine.Program) (C K : Nat),
      ∀ w : Word, bmEvaluate prog w (C * 2 ^ (K * leadingOnes w) * (w.length + 2) ^ K) =
        some (depth3ZModThm2Lang p w)) := by
  have hp : Nat.Prime p := Fact.out
  have hEq : ∀ {w : Word}, isValidDepth3W (isCanonZModB (encodeNatB p)) w = true →
      acdm18Thm2PIT (decodeDepth3 (decodeZModB p) w).2.1 (decodeDepth3 (decodeZModB p) w).2.2 =
      rsDiagHomogPITW (encodeNatB p) (fstWord w) (true :: fstWord (sndWord w))
        (List.replicate (2 ^ (fstWord w).length) true)
        (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))) := fun {w} hv => by
    have hhv := hv; dsimp only [isValidDepth3W] at hhv; simp only [Bool.and_eq_true] at hhv
    have hdEq := (isAllTrueW_iff _).mp hhv.1.1.1.2; have hnEq := (isAllTrueW_iff _).mp hhv.1.2
    have hrel := padGatesW_rel (zmodWordModel p) (isExt := isCanonZModB (encodeNatB p)) (decExt := decodeZModB p)
      (conv := id) (B := w.length) (fun hc _ => ⟨hc, rfl, Nat.zero_le _⟩) hv le_rfl
    rw [zmodWordModel_zeroW, zmodWordModel_oneW, mapRawGatesW_id_of_valid hv] at hrel
    have hrs := rsDiagHomogPITW_spec hrel; rw [razShpilkaZeroTest_bitmaskSymmHomogNCABP_eq] at hrs
    change rsDiagHomogPITW (encodeNatB p) (List.replicate (fstWord w).length true)
      (List.replicate ((fstWord (sndWord w)).length + 1) true) _ _ = _ at hrs
    rw [← hdEq, ← show true :: fstWord (sndWord w) = List.replicate ((fstWord (sndWord w)).length + 1) true by
      rw [List.replicate_succ, ← hnEq]] at hrs; exact hrs.symm
  have hd := core_fst; have hn := core_fst_of core_snd; have hgs := core_snd_of core_snd
  have hlog : CorePolyTimeFn (fun w => List.replicate (c * Nat.log2 ((fstWord (sndWord w)).length + 2)) true) :=
    (core_unaryConstMul c (core_unaryLog2Plus2W_of hn)).of_eq fun _ => by rw [unaryLog2Plus2W_eq_length,
      List.length_replicate]
  have hcap : CorePolyTimeFn (fun w => List.replicate (((fstWord (sndWord w)).length + 2) ^ c) true) :=
    (core_unaryConstPow c (core_consBit_of (core_consBit_of hn true) true)).of_eq fun _ => by simp
  have hpit := core_rsDiagHomogPITW_of (core_const (encodeNatB p)) hd (core_consBit_of hn true)
    (core_unaryPow2Clamped_of hcap hd)
    ((core_padAndMapGatesW_of (zeroW := []) (oneW := [true]) (f := id) (fun {_} hf => hf)).1 hd hn hgs)
  refine ⟨bothBM_of_corePolyTimeFn ((core_andW (core_andW
      (core_isValidDepth3W_of (core_isCanonZModB_of (core_const (encodeNatB p)) core_id) core_id) hpit)
      (core_unaryLe hd hlog)).of_eq fun w => ?_), fun {n d} C hdC hdp hlogd => ?_, ?_⟩
  · dsimp only [depth3ZModThm2SliceLang, depth3ZModThm2Lang]; rw [unaryLe_eq]
    by_cases hv : isValidDepth3W (isCanonZModB (encodeNatB p)) w = true
    · by_cases hsl : (fstWord w).length ≤ c * Nat.log2 ((fstWord (sndWord w)).length + 2)
      · have hp2 := unaryPow2Clamped_eq_of_le (List.replicate (((fstWord (sndWord w)).length + 2) ^ c) true) (fstWord w)
          (by rw [List.length_replicate]; exact Nat.pow_pos (by omega))
          (by rw [List.length_replicate]; exact two_pow_le_pow_of_le_mul_log2 hsl)
        simp only [hv, hsl, Bool.true_and, List.length_replicate, hp2, hEq hv]
      · simp only [hv, List.length_replicate, decide_eq_false hsl, Bool.true_and, Bool.and_false]
    · simp only [hv, Bool.false_and]
  · have hv :=
    isValidDepth3W_encodeDepth3W (isCanonZModB (encodeNatB p)) (encodeZModB p) (isCanonZModB_encodeZModB hp.pos) C hdC
    have hde := decodeDepth3_encodeDepth3W (encodeZModB p) (decodeZModB p) (decodeZModB_encodeZModB hp.pos) C (d := d)
    have hle : unaryLe (fstWord (encodeDepth3ZModW p n C d))
        (List.replicate (c * Nat.log2 ((fstWord (sndWord (encodeDepth3ZModW p n C d))).length + 2)) true) = true := by
      rw [unaryLe_eq]; simp [encodeDepth3ZModW, encodeDepth3W, fstWord_pairWord, sndWord_pairWord, hlogd]
    simp only [depth3ZModThm2SliceLang, depth3ZModThm2Lang, encodeDepth3ZModW] at *
    rw [hv, hle, hde]; simp [acdm18_thm2_finiteField_pit (Or.inr (by rwa [ZMod.ringChar_zmod_n])) C hdC]
  · let coreDec : Word → Word := fun u => let w := fstWord u
      [isValidDepth3W (isCanonZModB (encodeNatB p)) w &&
        rsDiagHomogPITW (encodeNatB p) (fstWord w) (true :: fstWord (sndWord w)) (sndWord u)
          (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w)))]
    have hCore : CorePolyTimeFn coreDec :=
      (core_andW (core_isValidDepth3W_of (core_isCanonZModB_of (core_const (encodeNatB p)) core_id) core_fst)
        (core_rsDiagHomogPITW_of (core_const (encodeNatB p)) (core_fst_of core_fst)
          (core_consBit_of (core_fst_of (core_snd_of core_fst)) true) core_snd
          ((core_padAndMapGatesW_of (zeroW := []) (oneW := [true]) (f := id) (fun {_} hf => hf)).1
            (core_fst_of core_fst) (core_fst_of (core_snd_of core_fst)) (core_snd_of (core_snd_of core_fst))))).of_eq
              fun _ => rfl
    refine fptWrapLeadingOnes (depth3ZModThm2Lang p) coreDec hCore fun w => ?_
    dsimp only [coreDec, depth3ZModThm2Lang]; rw [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
    by_cases hv : isValidDepth3W (isCanonZModB (encodeNatB p)) w = true
    · simp only [hv, Bool.true_and, leadingOnes_of_valid hv, hEq hv]
    · simp [hv]

end PNP.ACDM18UniformBMAndBarrierBridge
