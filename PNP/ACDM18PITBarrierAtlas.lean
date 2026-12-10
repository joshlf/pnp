/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACDM18UniformBMAndBarrierBridge
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# ACDM '18 `Theorem 3` (`ZMod p` incl. `GF(2)`) Uniform `BinaryMachine` & Five-Barriers Atlas

This atlas module completes the uniform `BinaryMachine` realization and barrier synthesis for
V. Arvind, Abhranil Chatterjee, Rajit Datta, and Partha Mukhopadhyay,
*Beating Brute Force for Polynomial Identity Testing of General Depth-3 Circuits*,
ECCC `TR18-111` (`https://eccc.weizmann.ac.il/report/2018/111/`, `2018-06-04`; earlier arXiv
preprint *A Note on Polynomial Identity Testing for Depth-3 Circuits*, arXiv:1805.06692,
`https://doi.org/10.48550/arXiv.1805.06692`),
with zero direct `Mathlib.*` imports:

1. **Theorem 3 Uniform `BinaryMachine` Realization over EVERY `ZMod p` incl. `GF(2)` (`Section 1`):**
   - Bit-sliced composition/tuple/PHF word enumerators (`bitSliceW`, `unpackChunksW`,
     `phfFilteredGatesW`), `expThm3Block` (`fptWrapCoreWithExp`), and uniform `BMDecidableInP ∧
     InBM_P` on `2 * d * (Nat.log2 d + 2) ≤ c * Nat.log2 (n + 2)` together with
     `2^{O(d log d)} * poly` FPT clocks over all primes `p` including `GF(2)`
     (`acdm18_thm3_zmod_in_BM_P_and_fpt`, `acdm18_thm3_gf2_in_BM_P_and_fpt`).
2. **`HomogDepth3SizeClass` & Five-Barriers Synthesis (`Section 2`):**
   - Bridges `PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass` with ACDM '18 PIT and exponential
     depth-3 lower bounds (`acdm18_homogDepth3SizeClass_pit_and_lb_bridge`), unifies all five
     classical/algebraic/bounded-arithmetic barriers without `Peano` consistency
     (`acdm18_five_barriers_grand_synthesis`), and provides an isolated `Peano`-consistent capstone
     (`acdm18_peano_consistent_barrier_capstone`).
-/

set_option autoImplicit false

namespace PNP.ACDM18PITBarrierAtlas

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (Word pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (BMDecidableInP CorePolyTimeFn core_id core_const core_comp core_pair core_append core_eq
    core_iteBool core_fst core_snd core_unaryLenMul)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
    core_notW core_revW_of encodeNatB decodeNatB decodeNatB_cons decodeNatB_encodeNatB
    isCanonNatB isCanonNatB_encodeNatB eq_of_isCanonNatB_decode_eq
    addNatB addNatB_spec core_addNatB_of ltNatB ltNatB_iff core_ltNatB_of
    mulNatB mulNatB_spec core_mulNatB_of trimZerosW trimZerosW_spec core_trimZerosW_of)
open PNP.DAGResolutionWordCore (encodePairList decodePairList_encode)
open PNP.BinarySATToCanonicalCNF (pairListStateFoldl pairListStateFoldl_encode pairListStateFoldl_congr)
open PNP.BinaryRatPolyWordCore
  (encodeNatB_length_le_log2 pairListMap2W pairListMap2W_encode core_pairListMap2W_of
    pairListAllW pairListAllW_encode core_pairListAllW_of)
open PNP.ImpagliazzoFiveWorldsCore (unaryLe unaryLe_eq core_unaryLe core_unaryId core_log2)
open PNP.ClockedPratt75PrimalityRepair (modNatB core_andW)
open PNP.ClockedAlternationCore
  (bmEvaluate bmEvaluate_mono_fuel StackBlock SBState SB sbUpd sbUpd_self sbUpd_ne'
    sb_weaken sb_push sb_seq1 sbSeq1 sbClear sb_clear sbCopyWord sb_copyWord
    sbUnaryMul sb_unaryMul sbUnaryScaleConst sb_unaryScaleConst)
open PNP.AlgebraicNaturalProofsCore
  (LinearForm Depth3SPS blockInnerProdPoly homogeneous_depth3_exp_lower_bound)
open PNP.RazShpilkaDeterministicNCPIT (razShpilkaZeroTest raz_shpilka_ncabp_zero_iff)
open PNP.ACDM18ScaledHadamardRyserCore
  (HomogDepth3Gate HomogDepth3SPS padDepth3Homog padDepth3Homog_isZero_iff
    acdm18Thm1RatPIT acdm18_thm1_rat_pit depth3ToAlgCircuit depth3ToAlgCircuit_toMvPoly
    depth3ToAlgCircuit_isZeroPoly_iff)
open PNP.ACDM18Depth3NonCommABPPIT
  (symmHomogNCABP_evalFormal acdm18_remark4_multilinear_any_char)
open PNP.ACDM18ExplicitPHFCharLeqPITTheorem
  (allPosComps allPosComps_spec chooseLists_elem_prop listRankMap fksPrimeLogBound fksPrimeMax
    fksPrimePHF typePartList mem_typePartList typePartList_nodup blockHadamardLF
    liftTypeCircuit phfBucketGate phfBucketCircuit phfFilteredCircuit
    phfFilteredCircuit_isMultilinear phfFilteredCircuit_toMvPoly_eq_zero_of_zero
    acdm18_claim2_phf_iff_zero acdm18Thm3PIT acdm18_thm3_smallChar_pit
    acdm18_e1_gf2_buggy_counterexample)
open PNP.ACDM18UniformBMWordArithCore
open PNP.ACDM18UniformBMAndBarrierBridge

/-! ## Section 1: Uniform `BinaryMachine` Realization of `Theorem 3` (All `ZMod p` incl. `GF(2)`) -/

private theorem encodeNatB_inj {a b : Nat} (h : encodeNatB a = encodeNatB b) : a = b := by
  have := congrArg decodeNatB h; simpa [decodeNatB_encodeNatB] using this

private theorem decodeNatB_lt_pow : ∀ w : Word, decodeNatB w < 2 ^ w.length
  | [] => by simp [decodeNatB]
  | b :: tl => by
      have ih := decodeNatB_lt_pow tl
      rw [decodeNatB_cons, List.length_cons, Nat.pow_succ]; cases b <;> simp <;> omega

private theorem unaryToNatBW_eq_length (u : Word) : unaryToNatBW u = encodeNatB u.length := by
  have h : ∀ (xs st : Word), xs.foldl (fun a _ => addNatB a [true]) st =
      (List.replicate xs.length true).foldl (fun a _ => addNatB a [true]) st := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; simp only [List.length_cons, List.replicate_succ, List.foldl_cons]; exact ih _
  exact (h u []).trans (unaryToNatBW_replicate u.length)

private theorem finset_filter_lt_succ {d : Nat} (P : Fin d → Prop) [DecidablePred P] {k : Nat} (hk : k < d) :
    Finset.univ.filter (fun t : Fin d => t.val < k + 1 ∧ P t) =
      if P ⟨k, hk⟩ then insert ⟨k, hk⟩ (Finset.univ.filter fun t : Fin d => t.val < k ∧ P t)
      else Finset.univ.filter fun t : Fin d => t.val < k ∧ P t := by
  ext t; split_ifs with hP
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => if ht : t.val = k then Or.inl (Fin.ext ht) else Or.inr ⟨by omega, h2⟩,
      fun h => h.elim (fun h => h ▸ ⟨Nat.lt_succ_self _, hP⟩) fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by
        by_contra hge
        have heq : (⟨k, hk⟩ : Fin d) = t := Fin.ext (show k = t.val by omega)
        exact hP (heq.symm ▸ h2), h2⟩,
      fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

private theorem decodeNatB_testBit_range (n : Nat) :
    ∀ w : Nat, decodeNatB ((List.range w).map fun r => n.testBit r) = n % 2 ^ w
  | 0 => by simp [decodeNatB, Nat.mod_one]
  | w + 1 => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, decodeNatB_cons]
      have hs : (List.range w).map (fun r => n.testBit (r + 1)) = (List.range w).map fun r => (n / 2).testBit r :=
        List.map_congr_left fun _ _ => Nat.testBit_succ n _
      change 2 * decodeNatB ((List.range w).map fun r => n.testBit (r + 1)) + (if n.testBit 0 then 1 else 0) = _
      rw [hs, decodeNatB_testBit_range (n / 2) w, Nat.testBit_zero]
      have h1 := Nat.div_add_mod (n / 2) (2 ^ w); have h2 := Nat.div_add_mod n 2
      have hlt : n % 2 + 2 * ((n / 2) % 2 ^ w) < 2 ^ (w + 1) := by
        have := Nat.mod_lt (n / 2) (Nat.pow_pos (by decide : 0 < 2) (n := w)); rw [Nat.pow_succ]; omega
      have hmod : n % 2 ^ (w + 1) = n % 2 + 2 * ((n / 2) % 2 ^ w) := by
        conv_lhs => rw [show n = 2 ^ (w + 1) * ((n / 2) / 2 ^ w) + (n % 2 + 2 * ((n / 2) % 2 ^ w)) by
          rw [Nat.pow_succ]; linarith]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1'
      · simp [h0, hmod]
      · simp [h1', hmod, Nat.add_comm]

private def bitSliceW (idxW offU widthU : Word) : Word :=
  trimZerosW ((List.range widthU.length).foldl
    (fun acc r => bitmaskContainsB (false :: idxW) (offU ++ List.replicate r true ++ [false]) :: acc) []).reverse

private theorem core_bitSliceW_of {fi fo fw : Word → Word}
    (hi : CorePolyTimeFn fi) (ho : CorePolyTimeFn fo) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => bitSliceW (fi u) (fo u) (fw u)) :=
  core_trimZerosW_of (core_revW_of (core_boundedIndexFold_len
    (stepFn := fun u rU acc => bitmaskContainsB (false :: fi u) (fo u ++ rU ++ [false]) :: acc)
    hw (core_const []) hw
    ((core_iteBool (core_bitmaskContainsB_of (core_consBit_of (core_comp hi core_fst) false)
        (core_append (core_append (core_comp ho core_fst) (core_fst_of core_snd)) (core_const [false])))
      (core_consBit_of (core_snd_of core_snd) true) (core_consBit_of (core_snd_of core_snd) false)).of_eq fun _ => by
        cases bitmaskContainsB _ _ <;> rfl)
    (fun u k st => k ≤ (fw u).length ∧ st.length ≤ k) (fun _ => ⟨Nat.zero_le _, le_rfl⟩)
    (fun _ _ _ hk ⟨_, hl⟩ => ⟨hk, by simp; omega⟩) (fun _ _ _ ⟨hk, hl⟩ => le_trans hl hk)))

private theorem bitSliceW_spec (idx off width : Nat) :
    bitSliceW (encodeNatB idx) (List.replicate off true) (List.replicate width true) =
      encodeNatB ((idx / 2 ^ off) % 2 ^ width) := by
  dsimp only [bitSliceW]; rw [List.length_replicate]
  have hrev : ∀ w, ((List.range w).foldl (fun acc r => bitmaskContainsB (false :: encodeNatB idx)
      (List.replicate off true ++ List.replicate r true ++ [false]) :: acc) []).reverse =
      (List.range w).map fun r => (idx / 2 ^ off).testBit r := by
    intro w; induction w with
    | zero => rfl
    | succ w ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_cons, ih,
          List.map_append, List.map_singleton]; congr 2
        rw [← List.replicate_add, show List.replicate (off + w) true ++ [false] =
          PNP.SATCertificate.unary (off + w) from rfl, bitmaskContainsB_cons_false_unary,
          ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  rw [hrev width]; have ht := trimZerosW_spec ((List.range width).map fun r => (idx / 2 ^ off).testBit r)
  exact eq_of_isCanonNatB_decode_eq ht.1 (isCanonNatB_encodeNatB _)
    (by rw [ht.2.1, decodeNatB_testBit_range, decodeNatB_encodeNatB])

private def unpackChunksW (lenU widthU idxW : Word) : Word :=
  pairListMap2W (fun jU u => bitSliceW (fstWord u) (List.replicate (jU.length * (sndWord u).length) true) (sndWord u))
    (unaryRangeW lenU) (pairWord idxW widthU)

private theorem core_unpackChunksW_of {fl fw fi : Word → Word}
    (hl : CorePolyTimeFn fl) (hw : CorePolyTimeFn fw) (hi : CorePolyTimeFn fi) :
    CorePolyTimeFn (fun u => unpackChunksW (fl u) (fw u) (fi u)) :=
  core_pairListMap2W_of (core_unaryRangeW_of hl) (core_pair hi hw)
    (core_bitSliceW_of (core_fst_of core_snd) (core_unaryLenMul core_fst (core_snd_of core_snd)) (core_snd_of core_snd))

private theorem unpackChunksW_spec (L b idx : Nat) :
    unpackChunksW (List.replicate L true) (List.replicate b true) (encodeNatB idx) =
      encodePairList ((List.range L).map fun j => encodeNatB ((idx / 2 ^ (j * b)) % 2 ^ b)) := by
  dsimp only [unpackChunksW]; rw [unaryRangeW_replicate, pairListMap2W_encode, List.map_map]
  apply congrArg encodePairList; refine List.map_congr_left fun j _ => by
    simp only [Function.comp_apply, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
    exact bitSliceW_spec idx (j * b) b

private def packChunks (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: tl => x + 2 ^ b * packChunks b tl

private theorem packChunks_spec (b : Nat) : ∀ xs : List Nat, (∀ x ∈ xs, x < 2 ^ b) →
    packChunks b xs < 2 ^ (xs.length * b) ∧
    ∀ (j : Nat) (hj : j < xs.length), (packChunks b xs / 2 ^ (j * b)) % 2 ^ b = xs[j]
  | [], _ => ⟨by simp [packChunks], fun _ hj => by simp at hj⟩
  | x :: tl, h => by
      have hx := h x List.mem_cons_self
      obtain ⟨hlt, hget⟩ := packChunks_spec b tl fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hbd : packChunks b (x :: tl) < 2 ^ ((x :: tl).length * b) := by
        dsimp only [packChunks]
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
        have := Nat.mul_le_mul_left (2 ^ b) (Nat.succ_le_of_lt hlt); linarith
      refine ⟨hbd, fun j hj => ?_⟩
      cases j with
      | zero => simp [packChunks, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      | succ j =>
          simp only [packChunks, List.getElem_cons_succ]
          rw [show (j + 1) * b = b + j * b by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hx, Nat.zero_add]
          exact hget j (Nat.lt_of_succ_lt_succ hj)

private theorem unpackChunks_inj {L b idx₁ idx₂ : Nat} (hb : 0 < b)
    (h1 : idx₁ < 2 ^ (L * b)) (h2 : idx₂ < 2 ^ (L * b))
    (heq : ∀ j < L, (idx₁ / 2 ^ (j * b)) % 2 ^ b = (idx₂ / 2 ^ (j * b)) % 2 ^ b) : idx₁ = idx₂ := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hlt : k < L * b
  · have hj : k / b < L := Nat.div_lt_of_lt_mul (Nat.mul_comm L b ▸ hlt)
    have hr : k % b < b := Nat.mod_lt k hb
    have hk : k / b * b + k % b = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k b
    have hbit : ∀ n : Nat, n.testBit k = ((n / 2 ^ (k / b * b)) % 2 ^ b).testBit (k % b) := fun n => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, hk]
    rw [hbit idx₁, hbit idx₂, heq (k / b) hj]
  · have hle : 2 ^ (L * b) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hle), Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hle)]

private def listIdxOfW (ysW zW : Word) : Word :=
  sndWord (pairListStateFoldl (fun yW st z => if (fstWord st).isEmpty then
    if yW == z then pairWord [true] (sndWord st) else pairWord [] (true :: sndWord st) else st)
    ysW (pairWord [] []) zW)

private theorem core_listIdxOfW_of {fy fz : Word → Word} (hy : CorePolyTimeFn fy) (hz : CorePolyTimeFn fz) :
    CorePolyTimeFn (fun u => listIdxOfW (fy u) (fz u)) := by
  let stepFn : Word → Word → Word → Word := fun yW st u => if (fstWord st).isEmpty then
    if yW == fz u then pairWord [true] (sndWord st) else pairWord [] (true :: sndWord st) else st
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of (core_fst_of (core_fst_of core_snd)))
      (core_iteBool (core_eq core_fst (core_comp hz (core_snd_of core_snd)))
        (core_pair (core_const [true]) (core_snd_of (core_fst_of core_snd)))
        (core_pair (core_const []) (core_consBit_of (core_snd_of (core_fst_of core_snd)) true)))
      (core_fst_of core_snd)).of_eq fun _ => rfl
  refine (core_snd_of (core_pairListStateFoldl_len (itemStep := stepFn) hy (core_const (pairWord [] []))
    (core_consBit_of (core_consBit_of (core_consBit_of (core_consBit_of hy true) true) true) true) hstep
    (fun u st remLen => st = pairWord (fstWord st) (sndWord st) ∧ (fstWord st).length ≤ 1 ∧
      (sndWord st).length + remLen ≤ (fy u).length)
    (fun _ => ⟨by simp, by simp, by simp⟩)
    (fun _ st _ _ ⟨hpw, h1, h2⟩ => by (conv_lhs => rw [hpw, pairWord_length]); simp only [List.length_cons]; omega)
    (fun u yW st _ _ hstepLen _ ⟨hpw, h1, h2⟩ => by
      dsimp only [stepFn]; cases (fstWord st).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hpw, h1, by omega⟩
      · simp only [↓reduceIte]; cases yW == fz u
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp, by simp, by
            simp only [sndWord_pairWord, List.length_cons]; omega⟩
        · simp only [↓reduceIte]; exact ⟨by simp, by simp, by simp only [sndWord_pairWord]; omega⟩))).of_eq
    fun _ => by dsimp only [listIdxOfW]; exact congrArg sndWord (pairListStateFoldl_congr fun _ _ => rfl)

private theorem listIdxOfW_spec (ys : List Nat) (z : Nat) :
    listIdxOfW (encodePairList (ys.map encodeNatB)) (encodeNatB z) = List.replicate (ys.idxOf z) true := by
  dsimp only [listIdxOfW]; rw [pairListStateFoldl_encode]
  let f : Word → Word → Word := fun st yW => if (fstWord st).isEmpty then
    if yW == encodeNatB z then pairWord [true] (sndWord st) else pairWord [] (true :: sndWord st) else st
  have hfr : ∀ (l : List Word) (st : Word), (fstWord st).isEmpty = false → l.foldl f st = st := by
    intro l; induction l with
    | nil => intro _ _; rfl | cons _ _ ih => intro st hs; rw [List.foldl_cons]; dsimp only [f]; rw [hs]; exact ih st hs
  have hgen : ∀ (l : List Nat) (k : Nat), sndWord ((l.map encodeNatB).foldl f (pairWord [] (List.replicate k true))) =
      List.replicate (k + l.idxOf z) true := by
    intro l; induction l with
    | nil => intro _; simp [List.idxOf]
    | cons y _ ih =>
        intro k; simp only [List.map_cons, List.foldl_cons, List.idxOf_cons]; dsimp only [f]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
        by_cases hyz : y = z
        · subst hyz; simp only [beq_self_eq_true, ↓reduceIte]
          rw [hfr _ (pairWord [true] (List.replicate k true)) (by simp)]; simp
        · simp only [beq_false_of_ne fun h => hyz (encodeNatB_inj h), beq_false_of_ne hyz, Bool.false_eq_true,
          ↓reduceIte]
          rw [show true :: List.replicate k true = List.replicate (k + 1) true from by rw [List.replicate_succ],
            ih (k + 1), Nat.add_assoc, Nat.add_comm 1]
  simpa [f] using hgen ys 0

private def evalZetaVecW (mU qU q2W pPhfW aW ysW : Word) : Word :=
  pairListMap2W (fun iW u =>
      let zW := modNatB (modNatB (mulNatB (sndWord (fstWord (sndWord u)))
        (modNatB iW (fstWord (fstWord (sndWord u))))) (fstWord (fstWord (sndWord u)))) (sndWord (fstWord u))
      let idxU := listIdxOfW (sndWord (sndWord u)) zW
      if unaryLT idxU (fstWord (fstWord u)) then idxU ++ [false] else [false])
    (natBinRangeW mU) (pairWord (pairWord qU q2W) (pairWord (pairWord pPhfW aW) ysW))

private theorem core_evalZetaVecW_of {fm fq fq2 fp fa fys : Word → Word}
    (hm : CorePolyTimeFn fm) (hq : CorePolyTimeFn fq) (hq2 : CorePolyTimeFn fq2)
    (hp : CorePolyTimeFn fp) (ha : CorePolyTimeFn fa) (hys : CorePolyTimeFn fys) :
    CorePolyTimeFn (fun u => evalZetaVecW (fm u) (fq u) (fq2 u) (fp u) (fa u) (fys u)) :=
  let hqU := core_fst_of (core_fst_of core_snd); let hq2' := core_snd_of (core_fst_of core_snd)
  let hp' := core_fst_of (core_fst_of (core_snd_of core_snd))
  let ha' := core_snd_of (core_fst_of (core_snd_of core_snd)); let hys' := core_snd_of (core_snd_of core_snd)
  let hidx := core_listIdxOfW_of hys' (core_modNatB_of (core_modNatB_of (core_mulNatB_of ha'
    (core_modNatB_of core_fst hp')) hp') hq2')
  core_pairListMap2W_of (core_natBinRangeW_of hm) (core_pair (core_pair hq hq2) (core_pair (core_pair hp ha) hys))
    (core_iteBool (core_unaryLT_word hidx hqU) (core_append hidx (core_const [false])) (core_const [false]))

private def evalHashMap (m q : Nat) (hq : 0 < q) (pPhf a : Nat) (ys : List Nat) : Fin m → Fin q :=
  fun i => listRankMap q hq (q ^ 2) ys ⟨((a * (i.val % pPhf)) % pPhf) % q ^ 2, Nat.mod_lt _ (pow_pos hq 2)⟩

private theorem evalZetaVecW_spec {m q pPhf a : Nat} (hq : 0 < q) (hp : 0 < pPhf)
    {ys : List Nat} (hysL : ys.length = q) :
    evalZetaVecW (List.replicate m true) (List.replicate q true) (encodeNatB (q ^ 2))
      (encodeNatB pPhf) (encodeNatB a) (encodePairList (ys.map encodeNatB)) =
      encodePairList ((List.range m).map fun i =>
        if h : i < m then PNP.SATCertificate.unary (evalHashMap m q hq pPhf a ys ⟨i, h⟩).val else [false]) := by
  dsimp only [evalZetaVecW]; rw [natBinRangeW_replicate, pairListMap2W_encode, List.map_map]
  apply congrArg encodePairList; refine List.map_congr_left fun i hi => ?_
  have hiLt : i < m := List.mem_range.mp hi
  simp only [Function.comp_apply, fstWord_pairWord, sndWord_pairWord, hiLt, ↓reduceDIte]
  have hm1 := modNatB_spec (encodeNatB i) (encodeNatB pPhf)
  have hmul := mulNatB_spec (encodeNatB a) (modNatB (encodeNatB i) (encodeNatB pPhf))
  have hm2 := modNatB_spec (mulNatB (encodeNatB a) (modNatB (encodeNatB i) (encodeNatB pPhf))) (encodeNatB pPhf)
  have hm3 := modNatB_spec (modNatB (mulNatB (encodeNatB a) (modNatB (encodeNatB i) (encodeNatB pPhf)))
    (encodeNatB pPhf)) (encodeNatB (q ^ 2))
  have hzEq : modNatB (modNatB (mulNatB (encodeNatB a) (modNatB (encodeNatB i) (encodeNatB pPhf)))
      (encodeNatB pPhf)) (encodeNatB (q ^ 2)) = encodeNatB (((a * (i % pPhf)) % pPhf) % q ^ 2) :=
    eq_of_isCanonNatB_decode_eq hm3.1 (isCanonNatB_encodeNatB _) (by
      rw [(hm3.2.2 (by rw [decodeNatB_encodeNatB]; exact pow_pos hq 2)).1,
        (hm2.2.2 (by rw [decodeNatB_encodeNatB]; exact hp)).1, hmul.2.1,
        (hm1.2.2 (by rw [decodeNatB_encodeNatB]; exact hp)).1]; simp [decodeNatB_encodeNatB])
  rw [hzEq, listIdxOfW_spec, unaryLT_eq, List.length_replicate, List.length_replicate]
  dsimp only [evalHashMap, listRankMap]
  have hle : ys.idxOf (((a * (i % pPhf)) % pPhf) % q ^ 2) ≤ q := hysL ▸ List.idxOf_le_length
  by_cases hlt : ys.idxOf (((a * (i % pPhf)) % pPhf) % q ^ 2) < q
  · simp only [hlt, decide_true, ↓reduceIte, Nat.mod_eq_of_lt hlt]; rfl
  · rw [show ys.idxOf (((a * (i % pPhf)) % pPhf) % q ^ 2) = q by omega]; simp [Nat.mod_self]; rfl

private def natListSumW (xsW : Word) : Word := pairListStateFoldl (fun x acc _ => addNatB acc x) xsW [] []

private theorem core_natListSumW_of {fxs : Word → Word} (hxs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun u => natListSumW (fxs u)) := by
  let capW : Word → Word := fun u => true :: true :: fxs u
  refine (core_pairListStateFoldl_len (itemStep := fun x acc _ => addNatB acc x) hxs (core_const [])
    (core_consBit_of (core_consBit_of hxs true) true) (core_addNatB_of (core_fst_of core_snd) core_fst)
    (fun u st remLen => st.length + remLen ≤ (fxs u).length + 1) (fun _ => by simp)
    (fun _ _ _ _ h => by simp only [List.length_cons]; omega)
    (fun _ item st _ _ hstepLen _ h => by
      have ha := (addNatB_spec st item).2.2; omega)).of_eq fun _ => by
    dsimp only [natListSumW]; exact pairListStateFoldl_congr fun _ _ => rfl

private theorem natListSumW_spec (xs : List Nat) :
    natListSumW (encodePairList (xs.map encodeNatB)) = encodeNatB xs.sum := by
  dsimp only [natListSumW]; rw [pairListStateFoldl_encode]
  have hgen : ∀ (l : List Nat) (acc : Nat),
      (l.map encodeNatB).foldl (fun a x => addNatB a x) (encodeNatB acc) = encodeNatB (acc + l.sum) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x _ ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons, List.sum_cons]
        have ha := addNatB_spec (encodeNatB acc) (encodeNatB x)
        rw [eq_of_isCanonNatB_decode_eq ha.1 (isCanonNatB_encodeNatB (acc + x))
          (by rw [ha.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB]), ih, Nat.add_assoc]
  simpa [encodeNatB] using hgen xs 0

private def isValidCompW (dW csW : Word) : Bool :=
  pairListAllW (fun c _ => !c.isEmpty) csW [] && (natListSumW csW == dW)

private theorem isValidCompW_spec (d : Nat) (cs : List Nat) :
    isValidCompW (encodeNatB d) (encodePairList (cs.map encodeNatB)) = true ↔ cs ∈ allPosComps d := by
  dsimp only [isValidCompW]
  rw [Bool.and_eq_true, pairListAllW_encode, List.all_eq_true, natListSumW_spec, beq_iff_eq, allPosComps_spec]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun x hx => ?_, encodeNatB_inj h2⟩, fun ⟨h1, h2⟩ => ⟨fun w hw => ?_, congrArg encodeNatB h2⟩⟩
  · have hne := h1 (encodeNatB x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    by_cases hx0 : x = 0
    · subst hx0; simp [encodeNatB] at hne
    · omega
  · rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩; have := h1 x hx
    cases he : (encodeNatB x).isEmpty
    · rfl
    · have h0 := decodeNatB_encodeNatB x; rw [List.isEmpty_iff.mp he] at h0; simp [decodeNatB] at h0; omega

private def countEqUnaryW (fW jW : Word) : Word :=
  pairListStateFoldl (fun x acc j => if x == j then true :: acc else acc) fW [] jW

private theorem core_countEqUnaryW_of {ff fj : Word → Word} (hf : CorePolyTimeFn ff) (hj : CorePolyTimeFn fj) :
    CorePolyTimeFn (fun u => countEqUnaryW (ff u) (fj u)) := by
  let stepFn : Word → Word → Word → Word := fun x acc u => if x == fj u then true :: acc else acc
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eq core_fst (core_comp hj (core_snd_of core_snd)))
      (core_consBit_of (core_fst_of core_snd) true) (core_fst_of core_snd)).of_eq fun _ => rfl
  exact (core_pairListStateFoldl_len (itemStep := stepFn) hf (core_const []) hf hstep
    (fun u st remLen => st.length + remLen ≤ (ff u).length) (fun _ => by simp) (fun _ _ _ _ h => by omega)
    (fun _ _ _ _ _ hstepLen _ h => by
      dsimp only [stepFn]; split_ifs
      · simp only [List.length_cons]; omega
      · omega)).of_eq
    fun _ => by dsimp only [countEqUnaryW]; exact pairListStateFoldl_congr fun _ _ => rfl

private theorem countEqUnaryW_spec (xs : List Nat) (j : Nat) :
    countEqUnaryW (encodePairList (xs.map encodeNatB)) (encodeNatB j) = List.replicate (xs.count j) true := by
  dsimp only [countEqUnaryW]; rw [pairListStateFoldl_encode]
  have hgen : ∀ (l : List Nat) (k : Nat),
      (l.map encodeNatB).foldl (fun acc x => if x == encodeNatB j then true :: acc else acc) (List.replicate k true) =
        List.replicate (k + l.count j) true := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x _ ih =>
        intro k; simp only [List.map_cons, List.foldl_cons, List.count_cons]
        by_cases hxj : x = j
        · subst hxj; simp only [beq_self_eq_true, ↓reduceIte]
          rw [show true :: List.replicate k true = List.replicate (k + 1) true from by rw [List.replicate_succ],
            ih (k + 1)]; congr 1; omega
        · simp only [beq_false_of_ne fun h => hxj (encodeNatB_inj h), beq_false_of_ne hxj,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih k
  simpa using hgen xs 0

private def isTypePartW (qW csW fW : Word) : Bool :=
  pairListAllW (fun x q => ltNatB x q) fW qW &&
    pairListAllW (fun item f => unaryToNatBW (countEqUnaryW f (unaryToNatBW (fstWord item).tail)) == sndWord item)
      (PNP.BinarySATToCanonicalCNF.pairListZipIdxW csW) fW

private theorem core_isTypePartW_of {fq fcs ff : Word → Word}
    (hq : CorePolyTimeFn fq) (hcs : CorePolyTimeFn fcs) (hf : CorePolyTimeFn ff) :
    CorePolyTimeFn (fun u => [isTypePartW (fq u) (fcs u) (ff u)]) :=
  core_andW (core_pairListAllW_of hf hq (core_ltNatB_of core_fst core_snd))
    (core_pairListAllW_of (PNP.BinarySATToCanonicalCNF.core_pairListZipIdxW_of hcs) hf
      (core_eq (core_unaryToNatBW_of (core_countEqUnaryW_of core_snd
        (core_unaryToNatBW_of (core_tailW_of (core_fst_of core_fst))))) (core_snd_of core_fst)))

private theorem isTypePartW_spec {q : Nat} (cs xs : List Nat) (hcsL : cs.length = q) :
    isTypePartW (encodeNatB q) (encodePairList (cs.map encodeNatB)) (encodePairList (xs.map encodeNatB)) = true ↔
      (∀ x ∈ xs, x < q) ∧ ∀ j : Fin cs.length, xs.count j.val = cs.get j := by
  dsimp only [isTypePartW]
  rw [Bool.and_eq_true, pairListAllW_encode, PNP.BinarySATToCanonicalCNF.pairListZipIdxW_eq,
    pairListAllW_encode, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun x hx => by
      have := h1 (encodeNatB x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      rwa [ltNatB_iff, decodeNatB_encodeNatB, decodeNatB_encodeNatB] at this, fun j => ?_⟩
    have hmem : pairWord (PNP.SATCertificate.unary j.val) (encodeNatB (cs.get j)) ∈
        (cs.map encodeNatB).zipIdx.map fun p => pairWord (PNP.SATCertificate.unary p.2) p.1 :=
      List.mem_map.mpr ⟨(encodeNatB (cs.get j), j.val), List.mem_iff_getElem.mpr
        ⟨j.val, by simp, by simp [List.getElem_zipIdx]⟩, rfl⟩
    have hEq := h2 _ hmem; simp only [fstWord_pairWord, sndWord_pairWord, beq_iff_eq] at hEq
    rw [unaryToNatBW_eq_length (PNP.SATCertificate.unary j.val).tail, List.length_tail,
      show (PNP.SATCertificate.unary j.val).length = j.val + 1 by simp [PNP.SATCertificate.unary],
      Nat.add_sub_cancel, countEqUnaryW_spec, unaryToNatBW_replicate] at hEq
    exact encodeNatB_inj hEq
  · rintro ⟨h1, h2⟩; refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
      rw [ltNatB_iff, decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact h1 x hx
    · rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      obtain ⟨_, hm⟩ := List.mem_zipIdx hp; simp only [Nat.sub_zero, List.length_map] at hm
      have hp2 : p.2 < cs.length := by omega
      simp only [fstWord_pairWord, sndWord_pairWord, beq_iff_eq]
      rw [unaryToNatBW_eq_length (PNP.SATCertificate.unary p.2).tail, List.length_tail,
        show (PNP.SATCertificate.unary p.2).length = p.2 + 1 by simp [PNP.SATCertificate.unary],
        Nat.add_sub_cancel, countEqUnaryW_spec, unaryToNatBW_replicate, hm.2, List.getElem_map]
      exact congrArg encodeNatB (h2 ⟨p.2, hp2⟩)

private def bhEntryW (pW dU jW iU fW fsW : Word) : Word :=
  (List.range dU.length).foldl (fun acc t =>
    let tU := List.replicate t true
    if listNthW tU fW == jW then mulZModB pW acc (listNthW iU (listNthW tU fsW)) else acc) [true]

private theorem core_bhEntryW_of {fp fd fj fi ff ffs : Word → Word}
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hj : CorePolyTimeFn fj)
    (hi : CorePolyTimeFn fi) (hf : CorePolyTimeFn ff) (hfs : CorePolyTimeFn ffs) :
    CorePolyTimeFn (fun u => bhEntryW (fp u) (fd u) (fj u) (fi u) (ff u) (ffs u)) :=
  core_boundedIndexFold_len (stepFn := fun u tU acc =>
      if listNthW tU (ff u) == fj u then mulZModB (fp u) acc (listNthW (fi u) (listNthW tU (ffs u))) else acc)
    hd (core_const [true]) (core_consBit_of hp true)
    ((core_iteBool (core_eq (core_listNthW_of (core_fst_of core_snd) (core_comp hf core_fst)) (core_comp hj core_fst))
      (core_mulZModB_of (core_comp hp core_fst) (core_snd_of core_snd)
        (core_listNthW_of (core_comp hi core_fst) (core_listNthW_of (core_fst_of core_snd) (core_comp hfs core_fst))))
      (core_snd_of core_snd)).of_eq fun _ => rfl)
    (fun u _ st => st.length ≤ (fp u).length + 1) (fun _ => by simp)
    (fun _ _ _ _ hl => by split_ifs; exact le_trans (zmod_ops_length_le _ _ _).2.2.2.1 (Nat.le_succ _); exact hl)
    (fun _ _ _ hl => by simpa using hl)

private theorem bhEntryW_spec {p m d q : Nat} (hp : Nat.Prime p) {pW fsW : Word}
    (hpC : isCanonNatB pW = true) (hpD : decodeNatB pW = p) {G : HomogDepth3Gate (ZMod p) m d}
    (hfs : ∃ l : List Word, fsW = encodePairList l ∧ l.length = d ∧
      ∀ t : Fin d, ∃ cs : List Word, l.getD t.val [] = encodePairList cs ∧ cs.length = m ∧
        ∀ i : Fin m, isCanonZModB pW (cs.getD i.val []) = true ∧ decodeZModB p (cs.getD i.val []) = G.factors t i)
    (f : Fin d → Fin q) (j : Fin q) (i : Fin m) :
    isCanonZModB pW (bhEntryW pW (List.replicate d true) (encodeNatB j.val) (List.replicate i.val true)
      (encodePairList ((List.range d).map fun t => if h : t < d then encodeNatB (f ⟨t, h⟩).val else [])) fsW) = true ∧
    decodeZModB p (bhEntryW pW (List.replicate d true) (encodeNatB j.val) (List.replicate i.val true)
      (encodePairList ((List.range d).map fun t => if h : t < d then encodeNatB (f ⟨t, h⟩).val else [])) fsW) =
      blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors i := by
  rcases hfs with ⟨l, rfl, hlL, hlS⟩
  let fList := (List.range d).map fun t => if h : t < d then encodeNatB (f ⟨t, h⟩).val else []
  have hgen : ∀ k ≤ d,
      let acc := (List.range k).foldl (fun a t => if listNthW (List.replicate t true) (encodePairList fList) ==
        encodeNatB j.val then mulZModB pW a (listNthW (List.replicate i.val true)
          (listNthW (List.replicate t true) (encodePairList l))) else a) [true]
      isCanonZModB pW acc = true ∧
      decodeZModB p acc = ∏ t ∈ Finset.univ.filter (fun t : Fin d => t.val < k ∧ f t = j), G.factors t i := by
    intro k; induction k with
    | zero => intro _; refine ⟨by simp [isCanonZModB, isCanonNatB, ltNatB_iff, hpD,
        show decodeNatB [true] = 1 by decide, hp.one_lt], by
        rw [show (Finset.univ.filter fun t : Fin d => t.val < 0 ∧ f t = j) = ∅ by ext; simp]; simp [decodeZModB]⟩
    | succ k ih =>
        intro hk; have hkLt : k < d := hk; obtain ⟨hc, hd⟩ := ih (Nat.le_of_succ_le hk)
        have hfget : fList.getD k [] = encodeNatB (f ⟨k, hkLt⟩).val := by
          dsimp only [fList]
          rw [list_getD_eq_getElem _ (by simp [hkLt]), List.getElem_map, List.getElem_range]
          simp only [hkLt, ↓reduceDIte]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          listNthW_encode, listNthW_encode, hfget]
        rcases hlS ⟨k, hkLt⟩ with ⟨cs, hcsEq, _, hcsS⟩
        rw [hcsEq, listNthW_encode, finset_filter_lt_succ (fun t => f t = j) hkLt]
        by_cases hfk : f ⟨k, hkLt⟩ = j
        · simp only [hfk, beq_self_eq_true, ↓reduceIte]
          rw [Finset.prod_insert (by simp), mul_comm]
          have hm := (zmod_word_ops_spec hp hpC hpD hc (hcsS i).1).2.2.2.1
          exact ⟨hm.1, by rw [hm.2.2, hd, (hcsS i).2]⟩
        · simp only [beq_false_of_ne fun h => hfk (Fin.ext (encodeNatB_inj h)), hfk, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hc, hd⟩
  obtain ⟨hc, hd⟩ := hgen d le_rfl; dsimp only [bhEntryW]; rw [List.length_replicate]
  exact ⟨hc, hd.trans (by dsimp only [blockHadamardLF]; congr 1; ext t; simp)⟩

private def chunkTuple (b d q : Nat) (hq : 0 < q) (idx : Nat) : Fin d → Fin q :=
  fun t => ⟨((idx / 2 ^ (t.val * b)) % 2 ^ b) % q, Nat.mod_lt _ hq⟩

private def typePartChunkList (b d : Nat) (cs : List Nat) (hq : 0 < cs.length) : List (Fin d → Fin cs.length) :=
  ((List.range (2 ^ (d * b))).filter fun idx =>
    decide ((∀ t : Fin d, (idx / 2 ^ (t.val * b)) % 2 ^ b < cs.length) ∧
      ∀ j : Fin cs.length, ((List.range d).map fun t => (idx / 2 ^ (t * b)) % 2 ^ b).count j.val = cs.get j)).map
    (chunkTuple b d cs.length hq)

private theorem typePartChunkList_perm {b d : Nat} {cs : List Nat} (hq : 0 < cs.length)
    (hb : 0 < b) (hql : cs.length ≤ 2 ^ b) : (typePartChunkList b d cs hq).Perm (typePartList d cs.get) := by
  have hcount : ∀ (f : Fin d → Fin cs.length) (j : Fin cs.length),
      ((List.range d).map fun t => if h : t < d then (f ⟨t, h⟩).val else 0).count j.val =
        (Finset.univ.filter fun t : Fin d => f t = j).card := fun f j => by
    have h1 : ∀ k ≤ d, ((List.range k).map fun t => if h : t < d then (f ⟨t, h⟩).val else 0).count j.val =
        (Finset.univ.filter fun t : Fin d => t.val < k ∧ f t = j).card := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk; have hkLt : k < d := hk
          rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
            ih (Nat.le_of_succ_le hk), List.count_singleton, finset_filter_lt_succ (fun t => f t = j) hkLt]
          simp only [hkLt, ↓reduceDIte]
          by_cases hfk : f ⟨k, hkLt⟩ = j
          · have hnm : (⟨k, hkLt⟩ : Fin d) ∉ Finset.univ.filter (fun t : Fin d => t.val < k ∧ f t = j) := by simp
            simp only [hfk, ↓reduceIte, beq_self_eq_true, Finset.card_insert_of_notMem hnm]
          · simp only [hfk, ↓reduceIte, beq_false_of_ne fun h => hfk (Fin.ext h), Bool.false_eq_true, Nat.add_zero]
    simpa [Fin.isLt] using h1 d le_rfl
  have hnd : (typePartChunkList b d cs hq).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy => by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx hy
      refine unpackChunks_inj hb hx.1 hy.1 fun t ht => ?_
      have := congrArg Fin.val (congrFun hxy ⟨t, ht⟩)
      simp only [chunkTuple, Nat.mod_eq_of_lt (hx.2.1 ⟨t, ht⟩), Nat.mod_eq_of_lt (hy.2.1 ⟨t, ht⟩)] at this; exact this)
      ((List.nodup_range (n := 2 ^ (d * b))).filter _)
  refine (List.perm_ext_iff_of_nodup hnd (typePartList_nodup d cs.get)).mpr fun f => ?_
  rw [mem_typePartList]; simp only [typePartChunkList, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨idx, ⟨_, hlt, hcnt⟩, hfEq⟩ j => by
      subst hfEq
      rw [← hcount (chunkTuple b d cs.length hq idx) j, show ((List.range d).map fun t =>
        if h : t < d then (chunkTuple b d cs.length hq idx ⟨t, h⟩).val else 0) =
        (List.range d).map fun t => (idx / 2 ^ (t * b)) % 2 ^ b from List.map_congr_left fun t ht => by
          have ht' := List.mem_range.mp ht; simp [ht', chunkTuple, Nat.mod_eq_of_lt (hlt ⟨t, ht'⟩)]]; exact hcnt j,
    fun hf => ?_⟩
  let xs := (List.range d).map fun t => if h : t < d then (f ⟨t, h⟩).val else 0
  obtain ⟨hidxLt, hidxGet⟩ := packChunks_spec b xs fun x hx => by
    rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩; have ht' := List.mem_range.mp ht
    simp only [ht', ↓reduceDIte]; exact lt_of_lt_of_le (f ⟨t, ht'⟩).isLt hql
  have hxsL : xs.length = d := by simp [xs]
  have hdig : ∀ t : Fin d, (packChunks b xs / 2 ^ (t.val * b)) % 2 ^ b = (f t).val := fun t => by
    simpa [xs, t.isLt] using hidxGet t.val (by rw [hxsL]; exact t.isLt)
  refine ⟨packChunks b xs, ⟨hxsL ▸ hidxLt, fun t => by rw [hdig t]; exact (f t).isLt, fun j => ?_⟩,
    funext fun t => Fin.ext (by simp [chunkTuple, hdig t, Nat.mod_eq_of_lt (f t).isLt])⟩
  rw [show ((List.range d).map fun t => (packChunks b xs / 2 ^ (t * b)) % 2 ^ b) = xs from
    List.map_congr_left fun t ht => by have ht' := List.mem_range.mp ht; simp [xs, ht', hdig ⟨t, ht'⟩], hcount f j]
  exact hf j

private def mkFiltGate {R : Type} [CommRing R] {m d : Nat} (cs : List Nat) (ζ : Fin m → Fin cs.length)
    (G : HomogDepth3Gate R m d) (f : Fin d → Fin cs.length) (sIdx : Nat) :
    HomogDepth3Gate R (m * cs.length) cs.length :=
  { coeff := (-1 : R) ^ (cs.length - (bitmaskFinset cs.length sIdx).card) * G.coeff
    factors := fun j p => let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
      if ij.2 = j ∧ sIdx.testBit (ζ ij.1).val then
        blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1 else 0 }

private def bitmaskPhfFilteredCircuit {R : Type} [CommRing R] {m d : Nat} (H : HomogDepth3SPS R m d)
    (cs : List Nat) (fs : List (Fin d → Fin cs.length)) (ζ : Fin m → Fin cs.length) :
    HomogDepth3SPS R (m * cs.length) cs.length where
  gates := H.gates.flatMap fun G => fs.flatMap fun f => (List.range (2 ^ cs.length)).map (mkFiltGate cs ζ G f)

private theorem list_flatMap_sum {α M : Type} [AddCommMonoid M] (l : List α) (g : α → List M) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem bitmaskPhfFilteredCircuit_toMvPoly {R : Type} [CommRing R] {m d : Nat}
    (H : HomogDepth3SPS R m d) (cs : List Nat) {fs : List (Fin d → Fin cs.length)}
    (hperm : fs.Perm (typePartList d cs.get)) (ζ : Fin m → Fin cs.length) :
    (bitmaskPhfFilteredCircuit H cs fs ζ).toMvPoly = (phfFilteredCircuit H cs ζ).toMvPoly := by
  classical
  let mkG1 : HomogDepth3Gate R m d → (Fin d → Fin cs.length) → HomogDepth3Gate R (m * cs.length) cs.length :=
    fun G f => { coeff := G.coeff, factors := fun j p => let ij := (finProdFinEquiv (m := m) (n := cs.length)).symm p
      if ij.2 = j then blockHadamardLF (Finset.univ.filter fun t => f t = j) G.factors ij.1 else 0 }
  have hinner : ∀ (G : HomogDepth3Gate R m d) (f : Fin d → Fin cs.length),
      (((List.range (2 ^ cs.length)).map fun sIdx => (mkFiltGate cs ζ G f sIdx).toMvPoly)).sum =
      (PNP.ACDM18ScaledHadamardRyserCore.ryserScaledHadamardGate (mkG1 G f) (phfBucketGate R ζ)).toMvPoly := fun G f =>
        by
    let gS : Finset (Fin cs.length) → HomogDepth3Gate R (m * cs.length) cs.length := fun S =>
      { coeff := (-1 : R) ^ (cs.length - S.card) * ((mkG1 G f).coeff * (phfBucketGate R ζ).coeff)
        factors := fun j => PNP.ACDM18ScaledHadamardRyserCore.sumHomogLF S
          (fun k => PNP.ACDM18ScaledHadamardRyserCore.hadamardLF ((mkG1 G f).factors j)
            ((phfBucketGate R ζ).factors k)) }
    have hgateEq : ∀ sIdx : Fin (2 ^ cs.length), mkFiltGate cs ζ G f sIdx.val = gS (bitmaskFinset cs.length sIdx.val) :=
      fun sIdx => by
        dsimp only [mkFiltGate, gS]; congr 1
        · simp [mkG1, phfBucketGate]
        · funext j p; dsimp only [PNP.ACDM18ScaledHadamardRyserCore.sumHomogLF,
            PNP.ACDM18ScaledHadamardRyserCore.hadamardLF, mkG1, phfBucketGate]
          have hsum : (∑ k ∈ bitmaskFinset cs.length sIdx.val,
              (if (finProdFinEquiv.symm p).2 = j then blockHadamardLF (Finset.univ.filter fun t => f t = j)
                G.factors (finProdFinEquiv.symm p).1 else 0) * (if ζ (finProdFinEquiv.symm p).1 = k then (1 : R)
                  else 0)) =
              ∑ k ∈ bitmaskFinset cs.length sIdx.val, if k = ζ (finProdFinEquiv.symm p).1 then
                (if (finProdFinEquiv.symm p).2 = j then blockHadamardLF (Finset.univ.filter fun t => f t = j)
                  G.factors (finProdFinEquiv.symm p).1 else 0) else 0 :=
            Finset.sum_congr rfl fun k _ => by split_ifs <;> simp_all
          rw [hsum, Finset.sum_ite_eq']; simp only [bitmaskFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
    rw [show ((List.range (2 ^ cs.length)).map fun sIdx => (mkFiltGate cs ζ G f sIdx).toMvPoly) =
      List.ofFn fun sIdx : Fin (2 ^ cs.length) => (mkFiltGate cs ζ G f sIdx.val).toMvPoly from
      List.ext_getElem (by simp) fun _ _ _ => by simp, Fin.sum_ofFn]
    simp_rw [hgateEq]
    trans ∑ S : Finset (Fin cs.length), (gS S).toMvPoly
    · exact Fintype.sum_equiv (finTwoPowEquivFinset cs.length) _ _ fun _ => rfl
    unfold PNP.ACDM18ScaledHadamardRyserCore.ryserScaledHadamardGate HomogDepth3SPS.toMvPoly
    rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  unfold bitmaskPhfFilteredCircuit phfFilteredCircuit PNP.ACDM18ScaledHadamardRyserCore.ryserScaledHadamardCircuit
    liftTypeCircuit phfBucketCircuit HomogDepth3SPS.toMvPoly
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_flatMap, list_flatMap_sum, List.map_map]
  congr 1; refine List.map_congr_left fun G _ => ?_
  have hL : (fs.map fun a => ((List.range (2 ^ cs.length)).map (HomogDepth3Gate.toMvPoly ∘ mkFiltGate cs ζ G a)).sum) =
      fs.map fun f =>
        (PNP.ACDM18ScaledHadamardRyserCore.ryserScaledHadamardGate (mkG1 G f) (phfBucketGate R ζ)).toMvPoly :=
    List.map_congr_left fun f _ => hinner G f
  rw [hL]
  exact (hperm.map fun f => (PNP.ACDM18ScaledHadamardRyserCore.ryserScaledHadamardGate (mkG1 G f)
    (phfBucketGate R ζ)).toMvPoly).sum_eq

private def validFsW (dU qW bU pow2dbU csW : Word) : Word :=
  PNP.BinarySATToCanonicalCNF.pairListFlatMapW (fun idxW u =>
      let fW := unpackChunksW (fstWord (fstWord u)) (sndWord (fstWord u)) idxW
      if isTypePartW (fstWord (sndWord u)) (sndWord (sndWord u)) fW then pairWord fW [] else [])
    (natBinRangeW pow2dbU) (pairWord (pairWord dU bU) (pairWord qW csW))

private def filtGateLFW (pW dU mU qU zetaW fsW fW sIdxW jU : Word) : Word :=
  let ctx := pairWord (pairWord (pairWord pW dU) (pairWord qU zetaW)) (pairWord (pairWord fsW fW) (pairWord sIdxW jU))
  PNP.BinarySATToCanonicalCNF.pairListFlatMapW (fun iU u =>
      let c1 := fstWord u; let c2 := sndWord u
      let p := fstWord (fstWord c1); let d := sndWord (fstWord c1)
      let q := fstWord (sndWord c1); let z := sndWord (sndWord c1)
      let fs := fstWord (fstWord c2); let f := sndWord (fstWord c2)
      let s := fstWord (sndWord c2); let j := sndWord (sndWord c2)
      let bh := bhEntryW p d (unaryToNatBW j) iU f fs
      let okZ := bitmaskContainsB (false :: s) (listNthW iU z)
      pairListMap2W (fun jpU u5 => if (jpU == fstWord u5) && (sndWord (sndWord u5)).headD false
        then fstWord (sndWord u5) else [])
        (unaryRangeW q) (pairWord j (pairWord bh [okZ])))
    (unaryRangeW mU) ctx

private theorem core_filtGateLFW_of {fp fd fm fq fz ffs ff fs fj : Word → Word}
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hm : CorePolyTimeFn fm)
    (hq : CorePolyTimeFn fq) (hz : CorePolyTimeFn fz) (hfs : CorePolyTimeFn ffs)
    (hf : CorePolyTimeFn ff) (hs : CorePolyTimeFn fs) (hj : CorePolyTimeFn fj) :
    CorePolyTimeFn (fun u => filtGateLFW (fp u) (fd u) (fm u) (fq u) (fz u) (ffs u) (ff u) (fs u) (fj u)) :=
  let c1 := core_fst_of core_snd; let c2 := core_snd_of core_snd
  let j := core_snd_of (core_snd_of c2)
  PNP.BinaryRatPolyWordCore.sa_core_pairListFlatMapW_any (core_unaryRangeW_of hm)
    (core_pair (core_pair (core_pair hp hd) (core_pair hq hz)) (core_pair (core_pair hfs hf) (core_pair hs hj)))
    (core_pairListMap2W_of (core_unaryRangeW_of (core_fst_of (core_snd_of c1)))
      (core_pair j (core_pair (core_bhEntryW_of (core_fst_of (core_fst_of c1)) (core_snd_of (core_fst_of c1))
        (core_unaryToNatBW_of j) core_fst (core_snd_of (core_fst_of c2)) (core_fst_of (core_fst_of c2)))
        (core_bitmaskContainsB_of (core_consBit_of (core_fst_of (core_snd_of c2)) false)
          (core_listNthW_of core_fst (core_snd_of (core_snd_of c1))))))
      (core_iteBool (core_andW (core_eq core_fst (core_fst_of core_snd))
        (core_headBool_of (core_snd_of (core_snd_of core_snd)))) (core_fst_of (core_snd_of core_snd)) (core_const [])))

private theorem filtGateLFW_eq (pW dU : Word) (m q : Nat) (zetaW fsW fW sIdxW : Word) (j : Nat) :
    filtGateLFW pW dU (List.replicate m true) (List.replicate q true) zetaW fsW fW sIdxW (List.replicate j true) =
      encodePairList ((List.range m).flatMap fun i => (List.range q).map fun jp =>
        if (List.replicate jp true == List.replicate j true) &&
            bitmaskContainsB (false :: sIdxW) (listNthW (List.replicate i true) zetaW) then
          bhEntryW pW dU (encodeNatB j) (List.replicate i true) fW fsW else []) := by
  dsimp only [filtGateLFW]; rw [unaryRangeW_replicate]
  rw [PNP.BinaryRatPolyWordCore.sa_pairListFlatMapW_encode_at _ (fun iU => (List.range q).map fun jp =>
      if (List.replicate jp true == List.replicate j true) &&
          bitmaskContainsB (false :: sIdxW) (listNthW iU zetaW) then
        bhEntryW pW dU (encodeNatB j) iU fW fsW else []) _ _
    (fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord, unaryRangeW_replicate, pairListMap2W_encode,
        List.map_map, unaryToNatBW_replicate]; rfl), List.flatMap_map]

private def filtGateW (pW dU mU qU zetaW gW fW sIdxW : Word) : Word :=
  let cW := if bitmaskCardParityB qU sIdxW then negZModB pW (fstWord gW) else fstWord gW
  let ctx :=
    pairWord (pairWord (pairWord pW dU) (pairWord mU qU)) (pairWord (pairWord zetaW (sndWord gW)) (pairWord fW sIdxW))
  pairWord cW (pairListMap2W (fun jU u =>
      let c1 := fstWord u; let c2 := sndWord u
      filtGateLFW (fstWord (fstWord c1)) (sndWord (fstWord c1)) (fstWord (sndWord c1)) (sndWord (sndWord c1))
        (fstWord (fstWord c2)) (sndWord (fstWord c2)) (fstWord (sndWord c2)) (sndWord (sndWord c2)) jU)
    (unaryRangeW qU) ctx)

private theorem core_filtGateW_of {fp fd fm fq fz fg ff fs : Word → Word}
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hm : CorePolyTimeFn fm)
    (hq : CorePolyTimeFn fq) (hz : CorePolyTimeFn fz) (hg : CorePolyTimeFn fg)
    (hf : CorePolyTimeFn ff) (hs : CorePolyTimeFn fs) :
    CorePolyTimeFn (fun u => filtGateW (fp u) (fd u) (fm u) (fq u) (fz u) (fg u) (ff u) (fs u)) :=
  let c1 := core_fst_of core_snd; let c2 := core_snd_of core_snd
  core_pair (core_iteBool (core_bitmaskCardParityB_of hq hs) (core_negZModB_of hp (core_fst_of hg)) (core_fst_of hg))
    (core_pairListMap2W_of (core_unaryRangeW_of hq)
      (core_pair (core_pair (core_pair hp hd) (core_pair hm hq)) (core_pair (core_pair hz (core_snd_of hg)) (core_pair
        hf hs)))
      (core_filtGateLFW_of (core_fst_of (core_fst_of c1)) (core_snd_of (core_fst_of c1))
        (core_fst_of (core_snd_of c1)) (core_snd_of (core_snd_of c1))
        (core_fst_of (core_fst_of c2)) (core_snd_of (core_fst_of c2))
        (core_fst_of (core_snd_of c2)) (core_snd_of (core_snd_of c2)) core_fst))

private theorem filtGateW_eq (pW dU : Word) (m q : Nat) (zetaW gW fW : Word) (sIdx : Nat) :
    filtGateW pW dU (List.replicate m true) (List.replicate q true) zetaW gW fW (encodeNatB sIdx) =
      pairWord (if bitmaskCardParityB (List.replicate q true) (encodeNatB sIdx) then negZModB pW (fstWord gW)
        else fstWord gW)
        (encodePairList ((List.range q).map fun j =>
          filtGateLFW pW dU (List.replicate m true) (List.replicate q true) zetaW (sndWord gW) fW (encodeNatB sIdx)
            (List.replicate j true))) := by
  dsimp only [filtGateW]; congr 1
  rw [unaryRangeW_replicate, pairListMap2W_encode, List.map_map]
  apply congrArg encodePairList; refine List.map_congr_left fun j _ => by
    simp only [Function.comp_apply, fstWord_pairWord, sndWord_pairWord]

private def phfFilteredGatesW (pW dU mU csW qU qW bU pow2dbU pow2qU zetaW hgW : Word) : Word :=
  let ctx := pairWord (pairWord (pairWord pW dU) (pairWord mU qU)) (pairWord pow2qU zetaW)
  let vfs := validFsW dU qW bU pow2dbU csW
  PNP.BinarySATToCanonicalCNF.pairListFlatMapW (fun gW u0 =>
      PNP.BinarySATToCanonicalCNF.pairListFlatMapW (fun fW u1 =>
          pairListMap2W (fun sIdxW u2 =>
              let c := fstWord (fstWord u2); let c1 := fstWord c; let c2 := sndWord c
              filtGateW (fstWord (fstWord c1)) (sndWord (fstWord c1)) (fstWord (sndWord c1)) (sndWord (sndWord c1))
                (sndWord c2) (sndWord (fstWord u2)) (sndWord u2) sIdxW)
            (natBinRangeW (fstWord (sndWord (fstWord u1)))) (pairWord u1 fW))
        (sndWord u0) (pairWord (fstWord u0) gW))
    hgW (pairWord ctx vfs)

private theorem core_phfFilteredGatesW_of {fp fd fm fcs fq fqW fb fdb fq2 fz fhg : Word → Word}
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hm : CorePolyTimeFn fm) (hcs : CorePolyTimeFn fcs)
    (hq : CorePolyTimeFn fq) (hqW : CorePolyTimeFn fqW) (hb : CorePolyTimeFn fb) (hdb : CorePolyTimeFn fdb)
    (hq2 : CorePolyTimeFn fq2) (hz : CorePolyTimeFn fz) (hhg : CorePolyTimeFn fhg) :
    CorePolyTimeFn (fun u => phfFilteredGatesW (fp u) (fd u) (fm u) (fcs u) (fq u) (fqW u)
      (fb u) (fdb u) (fq2 u) (fz u) (fhg u)) := by
  have hvfs : CorePolyTimeFn (fun u => validFsW (fd u) (fqW u) (fb u) (fdb u) (fcs u)) :=
    PNP.BinaryRatPolyWordCore.sa_core_pairListFlatMapW_any (core_natBinRangeW_of hdb)
      (core_pair (core_pair hd hb) (core_pair hqW hcs))
      (let hfW :=
        core_unpackChunksW_of (core_fst_of (core_fst_of core_snd)) (core_snd_of (core_fst_of core_snd)) core_fst
       core_iteBool (core_isTypePartW_of (core_fst_of (core_snd_of core_snd)) (core_snd_of (core_snd_of core_snd)) hfW)
         (core_pair hfW (core_const [])) (core_const []))
  have hS := core_pairListMap2W_of
    (f := fun sIdxW u2 =>
      let c := fstWord (fstWord u2); let c1 := fstWord c; let c2 := sndWord c
      filtGateW (fstWord (fstWord c1)) (sndWord (fstWord c1)) (fstWord (sndWord c1)) (sndWord (sndWord c1))
        (sndWord c2) (sndWord (fstWord u2)) (sndWord u2) sIdxW)
    (core_natBinRangeW_of (core_fst_of (core_snd_of (core_fst_of core_snd))))
    (core_pair core_snd core_fst)
    (let c := core_fst_of (core_fst_of core_snd); let c1 := core_fst_of c; let c2 := core_snd_of c
     core_filtGateW_of (core_fst_of (core_fst_of c1)) (core_snd_of (core_fst_of c1))
       (core_fst_of (core_snd_of c1)) (core_snd_of (core_snd_of c1))
       (core_snd_of c2) (core_snd_of (core_fst_of core_snd)) (core_snd_of core_snd) core_fst)
  exact PNP.BinaryRatPolyWordCore.sa_core_pairListFlatMapW_any hhg
    (core_pair (core_pair (core_pair (core_pair hp hd) (core_pair hm hq)) (core_pair hq2 hz)) hvfs)
    (PNP.BinaryRatPolyWordCore.sa_core_pairListFlatMapW_any (core_snd_of core_snd)
      (core_pair (core_fst_of core_snd) core_fst) hS)

private theorem phfFilteredGatesW_rel {p m d B b : Nat} [Fact p.Prime] {hgW : Word}
    {H : HomogDepth3SPS (ZMod p) m d} (hH : HomogGatesRel (zmodWordModel p) B hgW H)
    {cs : List Nat} (hq : 0 < cs.length) (ζ : Fin m → Fin cs.length)
    {zetaW : Word} (hZeta : zetaW = encodePairList ((List.range m).map fun i =>
      if h : i < m then PNP.SATCertificate.unary (ζ ⟨i, h⟩).val else [false])) :
    HomogGatesRel (zmodWordModel p) 0
      (phfFilteredGatesW (encodeNatB p) (List.replicate d true) (List.replicate m true)
        (encodePairList (cs.map encodeNatB)) (List.replicate cs.length true) (encodeNatB cs.length)
        (List.replicate b true) (List.replicate (2 ^ (d * b)) true) (List.replicate (2 ^ cs.length) true) zetaW hgW)
      (bitmaskPhfFilteredCircuit H cs (typePartChunkList b d cs hq) ζ) := by
  have hp : Nat.Prime p := Fact.out
  have hpC := isCanonNatB_encodeNatB p; have hpD := decodeNatB_encodeNatB p
  let pW := encodeNatB p; let q := cs.length
  let validIdxs := (List.range (2 ^ (d * b))).filter fun idx =>
    decide ((∀ t : Fin d, (idx / 2 ^ (t.val * b)) % 2 ^ b < q) ∧
      ∀ j : Fin q, ((List.range d).map fun t => (idx / 2 ^ (t * b)) % 2 ^ b).count j.val = cs.get j)
  have hvfsEq : validFsW (List.replicate d true) (encodeNatB q) (List.replicate b true)
      (List.replicate (2 ^ (d * b)) true) (encodePairList (cs.map encodeNatB)) =
      encodePairList (validIdxs.map fun idx =>
        encodePairList ((List.range d).map fun t => encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b))) := by
    dsimp only [validFsW]; rw [natBinRangeW_replicate, PNP.BinaryRatPolyWordCore.sa_pairListFlatMapW_encode_at _
      (fun idxW => let fW := unpackChunksW (List.replicate d true) (List.replicate b true) idxW
        if isTypePartW (encodeNatB q) (encodePairList (cs.map encodeNatB)) fW then [fW] else []) _ _
      (fun _ => by simp only [fstWord_pairWord, sndWord_pairWord]; split_ifs <;> rfl)]
    apply congrArg encodePairList; rw [List.flatMap_map]
    have hgen : ∀ l : List Nat, (l.flatMap fun idx =>
        let fW := unpackChunksW (List.replicate d true) (List.replicate b true) (encodeNatB idx)
        if isTypePartW (encodeNatB q) (encodePairList (cs.map encodeNatB)) fW then [fW] else []) =
        (l.filter fun idx => decide ((∀ t : Fin d, (idx / 2 ^ (t.val * b)) % 2 ^ b < q) ∧
          ∀ j : Fin q, ((List.range d).map fun t => (idx / 2 ^ (t * b)) % 2 ^ b).count j.val = cs.get j)).map
          fun idx => encodePairList ((List.range d).map fun t => encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b)) := by
      intro l; induction l with
      | nil => rfl
      | cons idx _ ih =>
          rw [List.flatMap_cons, List.filter_cons, ih, unpackChunksW_spec]
          have hmm : ((List.range d).map fun t => encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b)) =
              ((List.range d).map fun t => (idx / 2 ^ (t * b)) % 2 ^ b).map encodeNatB := by
            rw [List.map_map]; rfl
          have hbe : isTypePartW (encodeNatB q) (encodePairList (cs.map encodeNatB))
              (encodePairList ((List.range d).map fun t => encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b))) =
              decide ((∀ t : Fin d, (idx / 2 ^ (t.val * b)) % 2 ^ b < q) ∧
                ∀ j : Fin q, ((List.range d).map fun t => (idx / 2 ^ (t * b)) % 2 ^ b).count j.val = cs.get j) := by
            rw [hmm, Bool.eq_iff_iff, isTypePartW_spec cs _ rfl, decide_eq_true_eq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨fun t => h1 _ (List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩), h2⟩,
              fun ⟨h1, h2⟩ => ⟨fun x hx => by
                rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩; exact h1 ⟨t, List.mem_range.mp ht⟩, h2⟩⟩
          dsimp only; rw [hbe]
          by_cases hdec : (∀ t : Fin d, (idx / 2 ^ (t.val * b)) % 2 ^ b < q) ∧
              ∀ j : Fin q, ((List.range d).map fun t => (idx / 2 ^ (t * b)) % 2 ^ b).count j.val = cs.get j
          · simp only [decide_eq_true hdec, ↓reduceIte, List.singleton_append, List.map_cons]
          · simp only [decide_eq_false hdec, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact hgen (List.range (2 ^ (d * b)))
  rcases hH with ⟨gWs, rfl, hFor⟩; dsimp only [phfFilteredGatesW]; rw [hvfsEq]
  let mkGate : Word → Word → Nat → Word := fun gW fW sIdx =>
    filtGateW pW (List.replicate d true) (List.replicate m true) (List.replicate q true) zetaW gW fW (encodeNatB sIdx)
  rw [PNP.BinaryRatPolyWordCore.sa_pairListFlatMapW_encode_at _ (fun gW => (validIdxs.map fun idx =>
      encodePairList ((List.range d).map fun t => encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b))).flatMap fun fW =>
      (List.range (2 ^ q)).map fun sIdx => mkGate gW fW sIdx) gWs _ (fun gW => by
        simp only [fstWord_pairWord, sndWord_pairWord]
        rw [PNP.BinaryRatPolyWordCore.sa_pairListFlatMapW_encode_at _
          (fun fW => (List.range (2 ^ q)).map fun sIdx => mkGate gW fW sIdx) _ _ (fun fW => by
            simp only [fstWord_pairWord, sndWord_pairWord, natBinRangeW_replicate, pairListMap2W_encode, List.map_map];
              rfl)])]
  refine ⟨_, rfl, ?_⟩
  have hfm : ∀ l1 l2, List.Forall₂ (HomogGateRel (zmodWordModel p) B) l1 l2 →
      List.Forall₂ (HomogGateRel (zmodWordModel p) 0)
        (l1.flatMap fun gW => (validIdxs.map fun idx => encodePairList ((List.range d).map fun t =>
          encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b))).flatMap fun fW => (List.range (2 ^ q)).map fun sIdx =>
            mkGate gW fW sIdx)
        (l2.flatMap fun G => (typePartChunkList b d cs hq).flatMap fun f =>
          (List.range (2 ^ q)).map (mkFiltGate cs ζ G f)) := by
    intro l1 l2 hF; induction hF with
    | nil => exact List.Forall₂.nil
    | @cons gW G _ _ hg _ ihG =>
        simp only [List.flatMap_cons]; refine forall2_append ?_ ihG
        dsimp only [typePartChunkList]; rw [List.flatMap_map, List.flatMap_map]
        have hidxs : ∀ l : List Nat, (∀ idx ∈ l, ∀ t : Fin d, (idx / 2 ^ (t.val * b)) % 2 ^ b < q) →
            List.Forall₂ (HomogGateRel (zmodWordModel p) 0)
              (l.flatMap fun idx => (List.range (2 ^ q)).map fun sIdx =>
                mkGate gW (encodePairList ((List.range d).map fun t => encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b))) sIdx)
              (l.flatMap fun idx => (List.range (2 ^ q)).map (mkFiltGate cs ζ G (chunkTuple b d q hq idx))) := by
          intro l hl; induction l with
          | nil => exact List.Forall₂.nil
          | cons idx _ ihI =>
              simp only [List.flatMap_cons]; refine forall2_append ?_ (ihI fun y hy => hl y (List.mem_cons_of_mem _ hy))
              refine List.forall₂_iff_get.mpr ⟨by simp, fun k hk1 _ => ?_⟩
              simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
              have hltIdx := hl idx List.mem_cons_self; have hgDec : decodeZModB p (fstWord gW) = G.coeff := hg.2.1
              let fIdxW := encodePairList ((List.range d).map fun t => encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b))
              have hcoeff : isCanonZModB pW (fstWord (mkGate gW fIdxW k)) = true ∧
                  decodeZModB p (fstWord (mkGate gW fIdxW k)) =
                    (-1 : ZMod p) ^ (q - (bitmaskFinset q k).card) * G.coeff := by
                dsimp only [mkGate]; rw [filtGateW_eq, fstWord_pairWord, bitmaskCardParityB_spec, neg_one_pow_parity]
                split_ifs
                · have hn := (zmod_word_ops_spec hp hpC hpD hg.1 hg.1).2.1
                  exact ⟨hn.1, by rw [hn.2.2, hgDec, neg_one_mul]⟩
                · exact ⟨hg.1, by rw [hgDec, one_mul]⟩
              refine ⟨hcoeff.1, hcoeff.2, le_rfl, (List.range q).map fun j =>
                  filtGateLFW pW (List.replicate d true) (List.replicate m true) (List.replicate q true) zetaW
                    (sndWord gW) fIdxW (encodeNatB k) (List.replicate j true),
                by dsimp only [mkGate]; rw [filtGateW_eq, sndWord_pairWord], by simp [q], fun j => ?_⟩
              rw [list_getD_eq_getElem _ (by simp [q, j.isLt]), List.getElem_map, List.getElem_range, filtGateLFW_eq]
              refine ⟨_, rfl, by simp [List.length_flatMap, q], fun r => ?_⟩
              rw [flatMap_range_getD (List.range m) q _ hq r.val (by simp [q, r.isLt])]
              have hdivLt : r.val / q < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m q ▸ r.isLt)
              have hmodLt : r.val % q < q := Nat.mod_lt r.val hq
              have hij1 : ((finProdFinEquiv (m := m) (n := q)).symm r).1 = ⟨r.val / q, hdivLt⟩ := by
                apply Fin.ext; simp [finProdFinEquiv, Fin.divNat]
              have hij2 : ((finProdFinEquiv (m := m) (n := q)).symm r).2 = ⟨r.val % q, hmodLt⟩ := by
                apply Fin.ext; simp [finProdFinEquiv, Fin.modNat]
              simp only [List.getElem_range, mkFiltGate, hij1, hij2]
              rw [hZeta, listNthW_encode, list_getD_eq_getElem _ (by simp [hdivLt]), List.getElem_map,
                List.getElem_range]; simp only [hdivLt, ↓reduceDIte, bitmaskContainsB_cons_false_unary]
              have hjeq : (List.replicate (r.val % q) true == List.replicate j.val true) =
                  decide ((⟨r.val % q, hmodLt⟩ : Fin q) = j) := by
                rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
                exact ⟨fun h => Fin.ext (by simpa using congrArg List.length h),
                  fun h => congrArg (fun n => List.replicate n true) (congrArg Fin.val h)⟩
              rw [hjeq]
              by_cases hcond : (⟨r.val % q, hmodLt⟩ : Fin q) = j ∧ k.testBit (ζ ⟨r.val / q, hdivLt⟩).val = true
              · simp only [hcond.1, hcond.2, decide_true, Bool.and_true, ↓reduceIte, and_self]
                rcases hg.2.2.2 with ⟨lfs, hlfsEq, hlfsL, hlfsS⟩
                have hbh := bhEntryW_spec hp hpC hpD (G := G)
                  ⟨lfs, hlfsEq, hlfsL, fun t => by rcases hlfsS t with ⟨c', hcE, hcL, hcS⟩; exact ⟨c', hcE, hcL,
                    fun i => ⟨(hcS i).1, (hcS i).2.1⟩⟩⟩
                  (chunkTuple b d q hq idx) j ⟨r.val / q, hdivLt⟩
                dsimp only [fIdxW]
                rw [show ((List.range d).map fun t => encodeNatB ((idx / 2 ^ (t * b)) % 2 ^ b)) =
                  (List.range d).map fun t => if h : t < d then encodeNatB (chunkTuple b d q hq idx ⟨t, h⟩).val
                    else [] from
                  List.map_congr_left fun t ht => by have ht' := List.mem_range.mp ht; simp [ht', chunkTuple,
                    Nat.mod_eq_of_lt (hltIdx ⟨t, ht'⟩)]]
                exact ⟨hbh.1, hbh.2, le_rfl⟩
              · have hbf : (decide ((⟨r.val % q, hmodLt⟩ : Fin q) = j) && k.testBit (ζ ⟨r.val / q, hdivLt⟩).val) =
                false := by
                  cases h1 : decide ((⟨r.val % q, hmodLt⟩ : Fin q) = j) <;> cases h2 : k.testBit (ζ ⟨r.val / q,
                    hdivLt⟩).val <;> simp_all
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, hcond]
                exact ⟨by simp [zmodWordModel, isCanonZModB, isCanonNatB, ltNatB_iff, hpD, hp.pos],
                  by simp [zmodWordModel, decodeZModB], le_rfl⟩
        exact hidxs validIdxs fun idx hidx => (of_decide_eq_true (List.mem_filter.mp hidx).2).1
  exact hfm gWs H.gates hFor

private def thm3EvalYIdxW (pW dU mU hgW csW qU qW bU mqU pow2dbU pow2qU q2W pPhfW aW yIdxW : Word) : Bool :=
  let zetaW := evalZetaVecW mU qU q2W pPhfW aW (unpackChunksW qU (bU ++ bU) yIdxW)
  rsDiagHomogPITW pW qU mqU pow2qU (phfFilteredGatesW pW dU mU csW qU qW bU pow2dbU pow2qU zetaW hgW)

private theorem core_thm3EvalYIdxW_of
    {fp fd fm fhg fcs fq fqW fb fmq fdb fq2 fqsq fpP fa fy : Word → Word}
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hm : CorePolyTimeFn fm)
    (hhg : CorePolyTimeFn fhg) (hcs : CorePolyTimeFn fcs) (hq : CorePolyTimeFn fq)
    (hqW : CorePolyTimeFn fqW) (hb : CorePolyTimeFn fb) (hmq : CorePolyTimeFn fmq)
    (hdb : CorePolyTimeFn fdb) (hq2 : CorePolyTimeFn fq2) (hqsq : CorePolyTimeFn fqsq)
    (hpP : CorePolyTimeFn fpP) (ha : CorePolyTimeFn fa) (hy : CorePolyTimeFn fy) :
    CorePolyTimeFn (fun u => [thm3EvalYIdxW (fp u) (fd u) (fm u) (fhg u) (fcs u) (fq u) (fqW u)
      (fb u) (fmq u) (fdb u) (fq2 u) (fqsq u) (fpP u) (fa u) (fy u)]) :=
  core_rsDiagHomogPITW_of hp hq hmq hq2
    (core_phfFilteredGatesW_of hp hd hm hcs hq hqW hb hdb hq2
      (core_evalZetaVecW_of hm hq hqsq hpP ha (core_unpackChunksW_of hq (core_append hb hb) hy)) hhg)

private def thm3ForCompW (pW dU mU hgW expPowW bU pow2dbU qU csW : Word) : Bool :=
  let qW := unaryToNatBW qU; let q2W := mulNatB qW qW
  let pLogU := true :: true :: List.replicate ((true :: unaryLog2Plus2W mU).length * (qU.length * qU.length)) true
  let pMaxU := List.replicate (16 * (pLogU.length * pLogU.length)) true
  let pow2q2bU := unaryPow2Clamped expPowW (List.replicate (qU.length * (bU ++ bU).length) true)
  let pow2qU := unaryPow2Clamped expPowW qU; let mqU := List.replicate (mU.length * qU.length) true
  let ctx := pairWord (pairWord (pairWord pW dU) (pairWord mU hgW))
    (pairWord (pairWord csW (pairWord qU qW)) (pairWord (pairWord bU mqU) (pairWord (pairWord pow2dbU pow2qU) q2W)))
  pairListAllW (fun p0W u1 =>
      pairListAllW (fun aW u2 =>
          pairListAllW (fun yIdxW u3 =>
              let c := fstWord (fstWord u3); let pPhf := sndWord (fstWord u3); let a := sndWord u3
              let c1 := fstWord c; let c2 := sndWord c; let c2a := fstWord c2; let c2b := sndWord c2
              let q := fstWord (sndWord c2a); let b := fstWord (fstWord c2b)
              let pw2q := sndWord (fstWord (sndWord c2b))
              thm3EvalYIdxW (fstWord (fstWord c1)) (sndWord (fstWord c1)) (fstWord (sndWord c1)) (sndWord (sndWord c1))
                (fstWord c2a) q (sndWord (sndWord c2a)) b (sndWord (fstWord c2b)) (fstWord (fstWord (sndWord c2b)))
                pw2q (sndWord (sndWord c2b)) pPhf a yIdxW)
            (natBinRangeW (fstWord (fstWord u2))) (pairWord (pairWord (sndWord (fstWord u2)) (sndWord u2)) aW))
        (natBinRangeW (fstWord (fstWord u1))) (pairWord (pairWord (sndWord (fstWord u1)) (sndWord u1)) (addNatB p0W
          [true])))
    (natBinRangeW (true :: pMaxU)) (pairWord (pairWord (true :: true :: pMaxU) pow2q2bU) ctx)

private theorem core_thm3ForCompW_of {fp fd fm fhg fexp fb fdb fq fcs : Word → Word}
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hm : CorePolyTimeFn fm)
    (hhg : CorePolyTimeFn fhg) (hexp : CorePolyTimeFn fexp) (hb : CorePolyTimeFn fb)
    (hdb : CorePolyTimeFn fdb) (hq : CorePolyTimeFn fq) (hcs : CorePolyTimeFn fcs) :
    CorePolyTimeFn (fun u => [thm3ForCompW (fp u) (fd u) (fm u) (fhg u) (fexp u) (fb u) (fdb u) (fq u) (fcs u)]) := by
  have hpLog : CorePolyTimeFn (fun u =>
      true :: true :: List.replicate ((true :: unaryLog2Plus2W (fm u)).length * ((fq u).length *
        (fq u).length)) true) :=
    (core_consBit_of (core_consBit_of (core_unaryLenMul
      (core_consBit_of (core_unaryLog2Plus2W_of hm) true) (core_unaryLenMul hq hq)) true) true).of_eq
      fun _ => by simp only [List.length_replicate]
  have hpMax : CorePolyTimeFn (fun u =>
      let pLogU := true :: true :: List.replicate ((true :: unaryLog2Plus2W (fm u)).length * ((fq u).length *
        (fq u).length)) true
      List.replicate (16 * (pLogU.length * pLogU.length)) true) :=
    (core_unaryConstMul 16 (core_unaryLenMul hpLog hpLog)).of_eq fun _ => by simp only [List.length_replicate]
  let yPred : Word → Word → Bool := fun yIdxW u3 =>
    let c := fstWord (fstWord u3); let pPhf := sndWord (fstWord u3); let a := sndWord u3
    let c1 := fstWord c; let c2 := sndWord c; let c2a := fstWord c2; let c2b := sndWord c2
    let q := fstWord (sndWord c2a); let b := fstWord (fstWord c2b); let pw2q := sndWord (fstWord (sndWord c2b))
    thm3EvalYIdxW (fstWord (fstWord c1)) (sndWord (fstWord c1)) (fstWord (sndWord c1)) (sndWord (sndWord c1))
      (fstWord c2a) q (sndWord (sndWord c2a)) b (sndWord (fstWord c2b)) (fstWord (fstWord (sndWord c2b)))
      pw2q (sndWord (sndWord c2b)) pPhf a yIdxW
  have hY : CorePolyTimeFn (fun p => [yPred (fstWord p) (sndWord p)]) :=
    let u3 := core_snd; let c := core_fst_of (core_fst_of u3); let pPhf := core_snd_of (core_fst_of u3)
    let a := core_snd_of u3; let c1 := core_fst_of c; let c2 := core_snd_of c; let c2a := core_fst_of c2
    let c2b := core_snd_of c2; let q := core_fst_of (core_snd_of c2a); let b := core_fst_of (core_fst_of c2b)
    let pw2q := core_snd_of (core_fst_of (core_snd_of c2b))
    core_thm3EvalYIdxW_of (core_fst_of (core_fst_of c1)) (core_snd_of (core_fst_of c1))
      (core_fst_of (core_snd_of c1)) (core_snd_of (core_snd_of c1)) (core_fst_of c2a) q
      (core_snd_of (core_snd_of c2a)) b (core_snd_of (core_fst_of c2b))
      (core_fst_of (core_fst_of (core_snd_of c2b))) pw2q (core_snd_of (core_snd_of c2b)) pPhf a core_fst
  let aPred : Word → Word → Bool := fun aW u2 =>
    pairListAllW yPred (natBinRangeW (fstWord (fstWord u2))) (pairWord (pairWord (sndWord (fstWord u2)) (sndWord u2))
      aW)
  have hA : CorePolyTimeFn (fun p => [aPred (fstWord p) (sndWord p)]) :=
    core_pairListAllW_of (pred := yPred) (core_natBinRangeW_of (core_fst_of (core_fst_of core_snd)))
      (core_pair (core_pair (core_snd_of (core_fst_of core_snd)) (core_snd_of core_snd)) core_fst) hY
  let pPred : Word → Word → Bool := fun p0W u1 =>
    pairListAllW aPred (natBinRangeW (fstWord (fstWord u1)))
      (pairWord (pairWord (sndWord (fstWord u1)) (sndWord u1)) (addNatB p0W [true]))
  have hP : CorePolyTimeFn (fun p => [pPred (fstWord p) (sndWord p)]) :=
    core_pairListAllW_of (pred := aPred) (core_natBinRangeW_of (core_fst_of (core_fst_of core_snd)))
      (core_pair (core_pair (core_snd_of (core_fst_of core_snd)) (core_snd_of core_snd))
        (core_addNatB_of core_fst (core_const [true]))) hA
  let qW := core_unaryToNatBW_of hq; let q2W := core_mulNatB_of qW qW
  let ctx := core_pair (core_pair (core_pair hp hd) (core_pair hm hhg))
    (core_pair (core_pair hcs (core_pair hq qW)) (core_pair (core_pair hb (core_unaryLenMul hm hq))
      (core_pair (core_pair hdb (core_unaryPow2Clamped_of hexp hq)) q2W)))
  exact core_pairListAllW_of (pred := pPred) (core_natBinRangeW_of (core_consBit_of hpMax true))
    (core_pair (core_pair (core_consBit_of (core_consBit_of hpMax true) true)
      (core_unaryPow2Clamped_of hexp (core_unaryLenMul hq (core_append hb hb)))) ctx) hP

private def thm3PITW (pW dU mU gsW hgW expPowW : Word) : Bool :=
  if dU.isEmpty then (vecSumW pW (pairListMap2W (fun gW _ => fstWord gW) gsW [])).isEmpty
  else
    let dW := unaryToNatBW dU; let bU := List.replicate dW.length true
    let pow2dbU := unaryPow2Clamped expPowW (List.replicate (dU.length * bU.length) true)
    let ctx :=
      pairWord (pairWord (pairWord pW dU) (pairWord mU hgW)) (pairWord (pairWord expPowW bU) (pairWord pow2dbU dW))
    pairListAllW (fun q0U u1 =>
        let qU := true :: q0U; let c := u1
        let expW := fstWord (fstWord (sndWord c)); let b := sndWord (fstWord (sndWord c))
        pairListAllW (fun csIdxW u2 =>
            let c2 := fstWord u2; let qU' := sndWord u2
            let csW := unpackChunksW qU' (sndWord (fstWord (sndWord c2))) csIdxW
            if isValidCompW (sndWord (sndWord (sndWord c2))) csW then
              thm3ForCompW (fstWord (fstWord (fstWord c2))) (sndWord (fstWord (fstWord c2)))
                (fstWord (sndWord (fstWord c2))) (sndWord (sndWord (fstWord c2)))
                (fstWord (fstWord (sndWord c2))) (sndWord (fstWord (sndWord c2)))
                (fstWord (sndWord (sndWord c2))) qU' csW
            else true)
          (natBinRangeW (unaryPow2Clamped expW (List.replicate (qU.length * b.length) true))) (pairWord c qU))
      (unaryRangeW dU) ctx

private theorem core_isValidCompW_of {fd fcs : Word → Word} (hd : CorePolyTimeFn fd) (hcs : CorePolyTimeFn fcs) :
    CorePolyTimeFn (fun u => [isValidCompW (fd u) (fcs u)]) :=
  core_andW (core_pairListAllW_of (pred := fun c _ => !c.isEmpty) hcs (core_const [])
    (core_notW (core_isNil_of core_fst))) (core_eq (core_natListSumW_of hcs) hd)

private theorem core_thm3PITW_of {fp fd fm fgs fhg fexp : Word → Word}
    (hp : CorePolyTimeFn fp) (hd : CorePolyTimeFn fd) (hm : CorePolyTimeFn fm)
    (hgs : CorePolyTimeFn fgs) (hhg : CorePolyTimeFn fhg) (hexp : CorePolyTimeFn fexp) :
    CorePolyTimeFn (fun u => [thm3PITW (fp u) (fd u) (fm u) (fgs u) (fhg u) (fexp u)]) := by
  let csPred : Word → Word → Bool := fun csIdxW u2 =>
    let c2 := fstWord u2; let qU' := sndWord u2
    let csW := unpackChunksW qU' (sndWord (fstWord (sndWord c2))) csIdxW
    if isValidCompW (sndWord (sndWord (sndWord c2))) csW then
      thm3ForCompW (fstWord (fstWord (fstWord c2))) (sndWord (fstWord (fstWord c2)))
        (fstWord (sndWord (fstWord c2))) (sndWord (sndWord (fstWord c2)))
        (fstWord (fstWord (sndWord c2))) (sndWord (fstWord (sndWord c2)))
        (fstWord (sndWord (sndWord c2))) qU' csW
    else true
  have hCs : CorePolyTimeFn (fun p => [csPred (fstWord p) (sndWord p)]) :=
    let c2 := core_fst_of core_snd; let qU := core_snd_of core_snd
    let pW := core_fst_of (core_fst_of (core_fst_of c2)); let dU := core_snd_of (core_fst_of (core_fst_of c2))
    let mU := core_fst_of (core_snd_of (core_fst_of c2)); let hgW := core_snd_of (core_snd_of (core_fst_of c2))
    let expW := core_fst_of (core_fst_of (core_snd_of c2)); let bU := core_snd_of (core_fst_of (core_snd_of c2))
    let pw2db := core_fst_of (core_snd_of (core_snd_of c2)); let dW := core_snd_of (core_snd_of (core_snd_of c2))
    let csW := core_unpackChunksW_of qU bU core_fst
    (core_iteBool (core_isValidCompW_of dW csW)
      (core_thm3ForCompW_of pW dU mU hgW expW bU pw2db qU csW) (core_const [true])).of_eq fun p => by
      dsimp only [csPred]; cases isValidCompW _ _ <;> rfl
  let qPred : Word → Word → Bool := fun q0U u1 =>
    let qU := true :: q0U; let c := u1
    let expW := fstWord (fstWord (sndWord c)); let b := sndWord (fstWord (sndWord c))
    pairListAllW csPred (natBinRangeW (unaryPow2Clamped expW (List.replicate (qU.length *
      b.length) true))) (pairWord c qU)
  have hQ : CorePolyTimeFn (fun p => [qPred (fstWord p) (sndWord p)]) :=
    core_pairListAllW_of (pred := csPred) (core_natBinRangeW_of (core_unaryPow2Clamped_of
      (core_fst_of (core_fst_of (core_snd_of core_snd)))
      (core_unaryLenMul (core_consBit_of core_fst true) (core_snd_of (core_fst_of (core_snd_of core_snd))))))
      (core_pair core_snd (core_consBit_of core_fst true)) hCs
  let dW := core_unaryToNatBW_of hd; let bU := core_unaryId dW
  let pw2db := core_unaryPow2Clamped_of hexp (core_unaryLenMul hd bU)
  exact (core_iteBool (core_isNil_of hd)
    (core_isNil_of (core_vecSumW_of hp (core_pairListMap2W_of (f := fun gW _ =>
      fstWord gW) hgs (core_const []) (core_fst_of core_fst))))
    (core_pairListAllW_of (pred := qPred) (core_unaryRangeW_of hd)
      (core_pair (core_pair (core_pair hp hd) (core_pair hm hhg))
        (core_pair (core_pair hexp bU) (core_pair pw2db dW))) hQ)).of_eq fun u => by
    dsimp only [thm3PITW]; cases (fd u).isEmpty <;> rfl

private theorem thm3EvalYIdxW_iff {p d B b : Nat} [Fact p.Prime] {w : Word}
    {H : HomogDepth3SPS (ZMod p) ((decodeDepth3 (decodeZModB p) w).1 + 1) d}
    (hrel : HomogGatesRel (zmodWordModel p) B
      (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))) H)
    (hdEq : fstWord w = List.replicate d true)
    {cs : List Nat} (hq : 0 < cs.length) (hPerm : (typePartChunkList b d cs hq).Perm (typePartList d cs.get))
    (p0 a yIdx : Nat) :
    let m := (decodeDepth3 (decodeZModB p) w).1 + 1
    let q := cs.length
    let ζ : Fin m → Fin q := evalHashMap m q hq (p0 + 1) a
      ((List.range q).map fun j => (yIdx / 2 ^ (j * (2 * b))) % 2 ^ (2 * b))
    thm3EvalYIdxW (encodeNatB p) (fstWord w) (List.replicate m true)
      (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w)))
      (encodePairList (cs.map encodeNatB)) (List.replicate q true) (encodeNatB q) (List.replicate b true)
      (List.replicate (m * q) true) (List.replicate (2 ^ (d * b)) true) (List.replicate (2 ^ q) true)
      (encodeNatB (q ^ 2)) (addNatB (encodeNatB p0) [true]) (encodeNatB a) (encodeNatB yIdx) = true ↔
    (phfFilteredCircuit H cs ζ).toMvPoly = 0 := by
  intro m q ζ
  have hrel' : HomogGatesRel (zmodWordModel p) B
      (padGatesW [] [true] (List.replicate d true) (fstWord (sndWord w)) (sndWord (sndWord w))) H := by
    rwa [← hdEq]
  have hadd : addNatB (encodeNatB p0) [true] = encodeNatB (p0 + 1) :=
    eq_of_isCanonNatB_decode_eq (addNatB_spec _ _).1 (isCanonNatB_encodeNatB _) (by
      rw [(addNatB_spec _ _).2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, show decodeNatB [true] = 1 by decide])
  have h2b : List.replicate b true ++ List.replicate b true = List.replicate (2 * b) true := by
    rw [← List.replicate_add, show b + b = 2 * b by omega]
  have hmap : ((List.range q).map fun j => encodeNatB ((yIdx / 2 ^ (j * (2 * b))) % 2 ^ (2 * b))) =
      ((List.range q).map fun j => (yIdx / 2 ^ (j * (2 * b))) % 2 ^ (2 * b)).map encodeNatB := by
    rw [List.map_map]; rfl
  have hzW : evalZetaVecW (List.replicate m true) (List.replicate q true) (encodeNatB (q ^ 2))
      (addNatB (encodeNatB p0) [true]) (encodeNatB a)
      (unpackChunksW (List.replicate q true) (List.replicate b true ++ List.replicate b true) (encodeNatB yIdx)) =
      encodePairList ((List.range m).map fun i =>
        if h : i < m then PNP.SATCertificate.unary (ζ ⟨i, h⟩).val else [false]) := by
    rw [hadd, h2b, unpackChunksW_spec, hmap]
    exact evalZetaVecW_spec (m := m) (q := q) hq (Nat.succ_pos p0) (by simp)
  dsimp only [thm3EvalYIdxW]
  rw [hzW, hdEq, rsDiagHomogPITW_spec (phfFilteredGatesW_rel (b := b) hrel' hq ζ rfl),
    razShpilkaZeroTest_bitmaskSymmHomogNCABP_eq, raz_shpilka_ncabp_zero_iff, symmHomogNCABP_evalFormal]
  have hPE := bitmaskPhfFilteredCircuit_toMvPoly H cs hPerm ζ
  rw [← acdm18_remark4_multilinear_any_char _ (hPE.symm ▸ phfFilteredCircuit_isMultilinear H cs ζ), hPE]

private theorem thm3PITW_spec {p : Nat} [Fact p.Prime] {w : Word}
    (hv : isValidDepth3W (isCanonZModB (encodeNatB p)) w = true) :
    thm3PITW (encodeNatB p) (fstWord w) (true :: fstWord (sndWord w)) (sndWord (sndWord w))
      (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w)))
      (List.replicate (2 ^ (2 * (fstWord w).length * (Nat.log2 (fstWord w).length + 2))) true) =
      acdm18Thm3PIT (decodeDepth3 (decodeZModB p) w).2.1 (decodeDepth3 (decodeZModB p) w).2.2 := by
  have hp : Nat.Prime p := Fact.out; have hpC := isCanonNatB_encodeNatB p; have hpD := decodeNatB_encodeNatB p
  have hhv := hv; dsimp only [isValidDepth3W] at hhv; simp only [Bool.and_eq_true] at hhv
  have hdEq := (isAllTrueW_iff _).mp hhv.1.1.1.2; have hnEq := (isAllTrueW_iff _).mp hhv.1.2
  have hbd := isValidDepth3W_hasProdDegreeBound (isCanonZModB (encodeNatB p)) (decodeZModB p) hv
  let d := (fstWord w).length; let m := (decodeDepth3 (decodeZModB p) w).1 + 1
  let C := (decodeDepth3 (decodeZModB p) w).2.1; let H := padDepth3Homog C d
  rw [Bool.eq_iff_iff, acdm18_thm3_smallChar_pit C hbd]; dsimp only [thm3PITW]
  by_cases hd0 : d = 0
  · have hfNil : fstWord w = [] := by dsimp only [d] at hd0; rw [hdEq, hd0]; rfl
    simp only [hfNil, List.isEmpty_nil, ↓reduceIte]
    rcases (pairListAllW_iff _ _ _).mp hhv.2 with ⟨gs, hgsEq, hgsAll⟩; rw [hgsEq, pairListMap2W_encode]
    have hVR : ZModVecRel p (encodeNatB p) gs.length (encodePairList (gs.map fun gW => fstWord gW))
        (fun j => decodeZModB p (fstWord (gs.get j))) := ⟨gs.map fstWord, rfl, by simp, fun j => by
      have hgV := hgsAll (gs.get j) (List.get_mem _ _); dsimp only [isValidGateW] at hgV;
        simp only [Bool.and_eq_true] at hgV
      rw [list_getD_map_lt fstWord gs j.isLt [] [], list_getD_eq_getElem gs j.isLt]; exact ⟨hgV.1.1.2, rfl⟩⟩
    obtain ⟨hsC, hsD⟩ := vecSumW_spec hp hpC hpD hVR
    rw [isCanonZModB_isEmpty_iff hp hpD hsC, hsD]
    have hCg : (C.gates.map fun G => G.coeff) = List.ofFn fun j : Fin gs.length => decodeZModB p (fstWord (gs.get j)) :=
      by
      dsimp only [C, decodeDepth3]; rw [hgsEq, decodePairList_encode, Option.getD_some, List.map_map]
      exact List.ext_getElem (by simp) fun _ _ _ => by simp [decodeGate]
    rw [← Fin.sum_ofFn, ← hCg]
    have h30 := acdm18_thm3_smallChar_pit C hbd; rw [show (decodeDepth3 (decodeZModB p) w).2.2 = 0 from hd0] at h30
    simpa [acdm18Thm3PIT] using h30
  · have hdPos : 1 ≤ d := Nat.pos_iff_ne_zero.mpr hd0
    have hne : (fstWord w).isEmpty = false := by
      rw [hdEq]; cases hdl : (fstWord w).length with | zero => dsimp only [d] at hd0; omega | succ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hrel := padGatesW_rel (zmodWordModel p) (isExt := isCanonZModB (encodeNatB p)) (decExt := decodeZModB p)
      (conv := id) (B := w.length) (fun hc _ => ⟨hc, rfl, Nat.zero_le _⟩) hv le_rfl
    rw [zmodWordModel_zeroW, zmodWordModel_oneW, mapRawGatesW_id_of_valid hv] at hrel
    let b := (encodeNatB d).length; let expW := List.replicate (2 ^ (2 * d * (Nat.log2 d + 2))) true
    have hExpPos : 1 ≤ expW.length := by simp [expW]; exact Nat.one_le_two_pow
    have hbPos : 0 < b := by
      by_contra h0; have hnil : encodeNatB d = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hdec := decodeNatB_encodeNatB d; rw [hnil] at hdec; simp [decodeNatB] at hdec; omega
    have hbLe : b ≤ Nat.log2 d + 1 := encodeNatB_length_le_log2 d
    have hdLt2b : d < 2 ^ b := by simpa [decodeNatB_encodeNatB] using decodeNatB_lt_pow (encodeNatB d)
    have hPowEq : ∀ e, e ≤ 2 * d * (Nat.log2 d + 2) →
        unaryPow2Clamped (List.replicate (2 ^ (2 * d * (Nat.log2 d + 2))) true) (List.replicate e true) =
          List.replicate (2 ^ e) true := fun e he => by
      simpa using unaryPow2Clamped_eq_of_le (List.replicate (2 ^ (2 * d * (Nat.log2 d + 2))) true)
        (List.replicate e true) hExpPos (by simp; exact Nat.pow_le_pow_right (by decide) he)
    have hmUeq : true :: fstWord (sndWord w) = List.replicate m true := by
      rw [List.replicate_succ]; exact congrArg (true :: ·) hnEq
    have hCompIff : ∀ (cs : List Nat) (hq : 0 < cs.length) (hqd : cs.length ≤ d),
        thm3ForCompW (encodeNatB p) (fstWord w) (true :: fstWord (sndWord w))
          (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w)))
          expW (List.replicate b true) (List.replicate (2 ^ (d * b)) true)
          (List.replicate cs.length true) (encodePairList (cs.map encodeNatB)) = true ↔
        ∀ (p0 a yIdx : Nat),
          p0 < 16 * ((Nat.log2 (m + 2) + 1) * (cs.length * cs.length) + 2) ^ 2 + 1 →
          a < 16 * ((Nat.log2 (m + 2) + 1) * (cs.length * cs.length) + 2) ^ 2 + 2 →
          yIdx < 2 ^ (cs.length * (2 * b)) →
          (phfFilteredCircuit H cs (evalHashMap m cs.length hq (p0 + 1) a
            ((List.range cs.length).map fun j => (yIdx / 2 ^ (j * (2 * b))) % 2 ^ (2 * b)))).toMvPoly = 0 := by
      intro cs hq hqd; let q := cs.length
      change thm3ForCompW (encodeNatB p) (fstWord w) (true :: fstWord (sndWord w))
          (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w)))
          expW (List.replicate b true) (List.replicate (2 ^ (d * b)) true)
          (List.replicate q true) (encodePairList (cs.map encodeNatB)) = true ↔ _
      have hPerm := typePartChunkList_perm (b := b) (d := d) (cs := cs) hq hbPos (le_of_lt (lt_of_le_of_lt hqd hdLt2b))
      have hMulQ2 : mulNatB (encodeNatB q) (encodeNatB q) = encodeNatB (q ^ 2) :=
        eq_of_isCanonNatB_decode_eq (mulNatB_spec _ _).1 (isCanonNatB_encodeNatB _)
          (by rw [(mulNatB_spec _ _).2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, sq])
      have hb2 : (List.replicate b true ++ List.replicate b true).length = 2 * b := by simp; omega
      have hP1 : true :: List.replicate (16 * (((Nat.log2 (m + 2) + 1) * (q * q) + 1 + 1) *
          ((Nat.log2 (m + 2) + 1) * (q * q) + 1 + 1))) true =
          List.replicate (16 * ((Nat.log2 (m + 2) + 1) * (q * q) + 2) ^ 2 + 1) true := by
        rw [← List.replicate_succ, sq]
      have hP2 : true :: List.replicate (16 * ((Nat.log2 (m + 2) + 1) * (q * q) + 2) ^ 2 + 1) true =
          List.replicate (16 * ((Nat.log2 (m + 2) + 1) * (q * q) + 2) ^ 2 + 2) true :=
        List.replicate_succ.symm
      dsimp only [thm3ForCompW, expW]
      simp only [unaryToNatBW_replicate, hMulQ2, hmUeq, unaryLog2Plus2W_eq_length, List.length_replicate,
        List.length_cons, hb2, hPowEq (q * (2 * b)) (by nlinarith), hPowEq q (by nlinarith), hP1, hP2,
        fstWord_pairWord, sndWord_pairWord, natBinRangeW_replicate, pairListAllW_encode, List.all_eq_true]
      have hAtom : ∀ (p0 a yIdx : Nat),
          let ζ := evalHashMap m q hq (p0 + 1) a ((List.range q).map fun j => (yIdx / 2 ^ (j * (2 * b))) % 2 ^ (2 * b))
          thm3EvalYIdxW (encodeNatB p) (fstWord w) (List.replicate m true)
            (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w)))
            (encodePairList (cs.map encodeNatB)) (List.replicate q true) (encodeNatB q) (List.replicate b true)
            (List.replicate (m * q) true) (List.replicate (2 ^ (d * b)) true) (List.replicate (2 ^ q) true)
            (encodeNatB (q ^ 2)) (addNatB (encodeNatB p0) [true]) (encodeNatB a) (encodeNatB yIdx) = true ↔
          (phfFilteredCircuit H cs ζ).toMvPoly = 0 := fun p0 a yIdx =>
        thm3EvalYIdxW_iff hrel hdEq hq hPerm p0 a yIdx
      exact ⟨fun hall p0 a yIdx hp0 ha hy => (hAtom p0 a yIdx).mp (by
          have := hall _ (List.mem_map.mpr ⟨p0, List.mem_range.mpr hp0, rfl⟩) _
            (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩) _ (List.mem_map.mpr ⟨yIdx, List.mem_range.mpr hy, rfl⟩)
          simpa only [fstWord_pairWord, sndWord_pairWord] using this),
        fun hall _ hw1 _ hw2 _ hw3 => by
          rcases List.mem_map.mp hw1 with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hw2 with ⟨a, ha, rfl⟩
          rcases List.mem_map.mp hw3 with ⟨yIdx, hy, rfl⟩
          simpa only [fstWord_pairWord, sndWord_pairWord] using
            (hAtom p0 a yIdx).mpr (hall p0 a yIdx (List.mem_range.mp hp0) (List.mem_range.mp ha) (List.mem_range.mp
              hy))⟩
    rw [unaryToNatBW_eq_length, show (fstWord w).length = d from rfl, List.length_replicate,
      hPowEq (d * b) (by nlinarith), hdEq, unaryRangeW_replicate, pairListAllW_encode, List.all_eq_true]
    rw [padDepth3Homog_isZero_iff C hbd]
    change _ ↔ H.toMvPoly = 0
    rw [acdm18_claim2_phf_iff_zero hdPos H]
    constructor
    · intro hall cs hcs hq ζ hζ
      have hcsS := (allPosComps_spec d cs).mp hcs
      have hqd : cs.length ≤ d := by
        have hls : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
          intro l; induction l with
          | nil => intro _; simp | cons x _ ih => intro h; simp; have := h x List.mem_cons_self
                                                  have := ih fun y hy => h y (List.mem_cons_of_mem _ hy); omega
        exact (hls cs hcsS.1).trans_eq hcsS.2
      have hcsLt : ∀ x ∈ cs, x < 2 ^ b := fun x hx => lt_of_le_of_lt (by
        have := List.le_sum_of_mem hx; omega) hdLt2b
      obtain ⟨hcsIdxLt, hcsIdxGet⟩ := packChunks_spec b cs hcsLt
      have h1 := hall (List.replicate (cs.length - 1) true)
        (List.mem_map.mpr ⟨cs.length - 1, List.mem_range.mpr (by omega), rfl⟩)
      simp only [fstWord_pairWord, sndWord_pairWord, show true :: List.replicate (cs.length - 1) true =
        List.replicate cs.length true by rw [← List.replicate_succ, show cs.length - 1 + 1 = cs.length by omega],
        List.length_replicate, show (encodeNatB d).length = b from rfl, hPowEq (cs.length * b) (by nlinarith),
        natBinRangeW_replicate, pairListAllW_encode, List.all_eq_true] at h1
      have h2 := h1 (encodeNatB (packChunks b cs)) (List.mem_map.mpr ⟨_, List.mem_range.mpr hcsIdxLt, rfl⟩)
      simp only [unpackChunksW_spec] at h2
      have hcsMap : ((List.range cs.length).map fun j => encodeNatB ((packChunks b cs / 2 ^ (j * b)) % 2 ^ b)) =
          cs.map encodeNatB := by
        rw [show ((List.range cs.length).map fun j => encodeNatB ((packChunks b cs / 2 ^ (j * b)) % 2 ^ b)) =
          ((List.range cs.length).map fun j => (packChunks b cs / 2 ^ (j * b)) % 2 ^ b).map encodeNatB by
            rw [List.map_map]; rfl]
        congr 1; exact List.ext_getElem (by simp) fun j hj _ => by simp; exact hcsIdxGet j (by simpa using hj)
      simp only [hcsMap, (isValidCompW_spec d cs).mpr hcs, ↓reduceIte, ← hdEq] at h2
      have hiff := (hCompIff cs hq hqd).mp h2
      let q := cs.length
      have hq2Lt : q ^ 2 < 2 ^ (2 * b) := by
        rw [sq, show 2 ^ (2 * b) = 2 ^ b * 2 ^ b by rw [show 2 * b = b + b by omega, Nat.pow_add]]
        exact Nat.mul_lt_mul'' (lt_of_le_of_lt hqd hdLt2b) (lt_of_le_of_lt hqd hdLt2b)
      by_cases hq1 : cs.length = 1
      · let y0 := (List.range q).map fun j => (0 / 2 ^ (j * (2 * b))) % 2 ^ (2 * b)
        rw [show ζ = evalHashMap m q hq 1 0 y0 from funext fun i => Fin.ext (by
          have h1' := (ζ i).isLt; have h2' := (evalHashMap m q hq 1 0 y0 i).isLt; dsimp only [q] at h2'; omega)]
        exact hiff 0 0 0 (Nat.succ_pos _) (Nat.succ_pos _) (Nat.pow_pos (by decide))
      · simp only [fksPrimePHF, hq1, ↓reduceDIte, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hζ
        rcases hζ with ⟨pPhf, ⟨hpLe, hpPr⟩, a, haLt, ys, hysMem, rfl⟩
        have hpPos : 1 ≤ pPhf := (of_decide_eq_true hpPr).one_lt.le
        have hPmaxLe : fksPrimeMax m q ≤ 16 * ((Nat.log2 (m + 2) + 1) * (q * q) + 2) ^ 2 := by
          dsimp only [fksPrimeMax, fksPrimeLogBound]
          have hch : q.choose 2 ≤ q * q := by
            rw [Nat.choose_two_right]; exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left q (Nat.sub_le q 1))
          have hlogM : Nat.log2 m ≤ Nat.log2 (m + 2) := by
            cases m with
            | zero => simp
            | succ k =>
                rw [Nat.le_log2 (by omega)]
                exact Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero k)) (by omega)
          have h1' : (Nat.log2 m + 1) * q.choose 2 + 1 + 1 ≤ (Nat.log2 (m + 2) + 1) * (q * q) + 2 := by
            have := Nat.mul_le_mul (Nat.add_le_add_right hlogM 1) hch; omega
          exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h1' 2)
        obtain ⟨hysL, _, hysLt⟩ := chooseLists_elem_prop q (q ^ 2) ys hysMem
        obtain ⟨hyLt, hyGet⟩ := packChunks_spec (2 * b) ys fun y hy => lt_trans (hysLt y hy) hq2Lt
        have hysEq : (List.range q).map (fun j => (packChunks (2 * b) ys / 2 ^ (j * (2 * b))) % 2 ^ (2 * b)) = ys :=
          List.ext_getElem (by simp [hysL]) fun j hj _ => by simp; exact hyGet j (by simpa [hysL] using hj)
        dsimp only [q] at hPmaxLe hysL
        change pPhf < fksPrimeMax m cs.length + 1 at hpLe
        have hsq2 : 4 ≤ ((Nat.log2 (m + 2) + 1) * (cs.length * cs.length) + 2) ^ 2 := by
          simpa using Nat.pow_le_pow_left (Nat.le_add_left 2 ((Nat.log2 (m + 2) + 1) * (cs.length * cs.length))) 2
        have hcall := hiff (pPhf - 1) a (packChunks (2 * b) ys) (by omega)
          (by have := max_le (show pPhf ≤ 16 * ((Nat.log2 (m + 2) + 1) * (cs.length * cs.length) + 2) ^ 2 by omega)
                (show 2 ≤ 16 * ((Nat.log2 (m + 2) + 1) * (cs.length * cs.length) + 2) ^ 2 by omega); omega)
          (hysL ▸ hyLt)
        rw [show pPhf - 1 + 1 = pPhf by omega, hysEq] at hcall; exact hcall
    · intro hAll wq hwq; rcases List.mem_map.mp hwq with ⟨q0, hq0, rfl⟩
      have hq0Lt := List.mem_range.mp hq0
      simp only [fstWord_pairWord, sndWord_pairWord, show true :: List.replicate q0 true = List.replicate (q0 +
        1) true by
        rw [← List.replicate_succ], List.length_replicate, show (encodeNatB d).length = b from rfl,
        hPowEq ((q0 + 1) * b) (by nlinarith), natBinRangeW_replicate, pairListAllW_encode, List.all_eq_true]
      intro wIdx hwIdx; rcases List.mem_map.mp hwIdx with ⟨csIdx, _, rfl⟩
      simp only [unpackChunksW_spec]
      let cs := (List.range (q0 + 1)).map fun j => (csIdx / 2 ^ (j * b)) % 2 ^ b
      have hcsL : cs.length = q0 + 1 := by simp [cs]
      rw [show ((List.range (q0 + 1)).map fun j => encodeNatB ((csIdx / 2 ^ (j * b)) % 2 ^ b)) = cs.map encodeNatB by
        dsimp only [cs]; rw [List.map_map]; rfl]
      by_cases hvc : isValidCompW (encodeNatB d) (encodePairList (cs.map encodeNatB)) = true
      · simp only [hvc, ↓reduceIte, ← hdEq, ← hcsL]
        have hcsMem := (isValidCompW_spec d cs).mp hvc
        refine (hCompIff cs (by omega) (by omega)).mpr fun p0 a yIdx _ _ _ =>
          phfFilteredCircuit_toMvPoly_eq_zero_of_zero H ((acdm18_claim2_phf_iff_zero hdPos H).mpr hAll) cs
            ((allPosComps_spec d cs).mp hcsMem).2 _
      · simp [hvc]

private def expThm3Block : StackBlock 12 1 :=
  let r0 : Fin 12 := ⟨0, by decide⟩; let r7 : Fin 12 := ⟨7, by decide⟩; let r8 : Fin 12 := ⟨8, by decide⟩
  let r9 : Fin 12 := ⟨9, by decide⟩; let r10 : Fin 12 := ⟨10, by decide⟩; let r11 : Fin 12 := ⟨11, by decide⟩
  sbSeq1 (sbLeadingOnes 12 r0 r8 r9 r10) (sbSeq1 (sbCopyWord 12 r8 r9 r10) (sbSeq1 (sbLog2Unary 12 r9 r10 r11)
    (sbSeq1 (.push r11 true) (sbSeq1 (.push r11 true) (sbSeq1 (sbUnaryMul 12 r8 r11 r9 r10)
      (sbSeq1 (sbUnaryScaleConst 12 2 r9 r7 r10) (sbSeq1 (sbClear 12 r9) (sbClear 12 r11))))))))

private theorem sb_expThm3Block (x : Word) :
    let st0 : SBState 12 := fun i => if i.val = 0 then x else []
    ∃ st', SB expThm3Block st0 0 st' (120 * (x.length + 2) ^ 2) ∧
      st' ⟨0, by decide⟩ = x ∧
      st' ⟨7, by decide⟩ = List.replicate (2 * leadingOnes x * (Nat.log2 (leadingOnes x) + 2)) true ∧
      (∀ r : Fin 12, r.val ≠ 0 → r.val ≠ 7 → st' r = []) := by
  let r0 : Fin 12 := ⟨0, by decide⟩; let r7 : Fin 12 := ⟨7, by decide⟩; let r8 : Fin 12 := ⟨8, by decide⟩
  let r9 : Fin 12 := ⟨9, by decide⟩; let r10 : Fin 12 := ⟨10, by decide⟩; let r11 : Fin 12 := ⟨11, by decide⟩
  let st0 : SBState 12 := fun i => if i.val = 0 then x else []
  let d := leadingOnes x; have hdLe : d ≤ x.length := leadingOnes_le_length x
  have hlogLe : Nat.log2 d ≤ d := by
    cases d with
    | zero => simp
    | succ k => exact le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (Nat.succ_ne_zero k)))
  have e1 := sb_leadingOnes (k := 12) (by decide : r0 ≠ r8) (by decide : r0 ≠ r9) (by decide : r0 ≠ r10)
    (by decide : r8 ≠ r9) (by decide : r8 ≠ r10) (by decide : r9 ≠ r10) st0 rfl rfl rfl
  let s1 := sbUpd st0 r8 (List.replicate d true)
  have e2 := sb_copyWord (k := 12) (by decide : r8 ≠ r9) (by decide : r8 ≠ r10) (by decide : r9 ≠ r10) s1 (by simp [s1,
    st0, r8, r10])
  let s2 := sbUpd s1 r9 (s1 r8 ++ s1 r9)
  have e3 := sb_log2Unary (k := 12) (by decide : r9 ≠ r10) (by decide : r9 ≠ r11) (by decide : r10 ≠ r11)
    d s2 (by simp [s2, s1, st0, r8, r9]) (by simp [s2, s1, st0, r8, r9, r10]) (by simp [s2, s1, st0, r8, r9, r11])
  let s3 := sbUpd (sbUpd s2 r9 []) r11 (List.replicate (Nat.log2 d) true)
  have e4 := sb_push r11 true s3; let s4 := sbUpd s3 r11 (true :: s3 r11)
  have e5 := sb_push r11 true s4; let s5 := sbUpd s4 r11 (true :: s4 r11)
  have e6 := sb_unaryMul (k := 12) (by decide : r8 ≠ r11) (by decide : r8 ≠ r9) (by decide : r8 ≠ r10)
    (by decide : r11 ≠ r9) (by decide : r11 ≠ r10) (by decide : r9 ≠ r10) s5
    (by simp [s5, s4, s3, s2, s1, st0, r8, r9, r10, r11])
  let s6 := sbUpd (sbUpd s5 r8 []) r9 (List.replicate ((s5 r8).length * (s5 r11).length) true ++ s5 r9)
  have e7 := sb_unaryScaleConst (k := 12) 2 (by decide : r9 ≠ r7) (by decide : r9 ≠ r10) (by decide : r7 ≠ r10)
    s6 (by simp [s6, s5, s4, s3, s2, s1, st0, r8, r9, r10, r11])
  let s7 := sbUpd s6 r7 (List.replicate (2 * (s6 r9).length) true ++ s6 r7)
  have e8 := sb_clear r9 s7; let s8 := sbUpd s7 r9 []
  have e9 := sb_clear r11 s8; let s9 := sbUpd s8 r11 []
  have hs5r8 : (s5 r8).length = d := by simp [s5, s4, s3, s2, s1, r8, r9, r11]
  have hs5r11 : (s5 r11).length = Nat.log2 d + 2 := by simp [s5, s4, s3, r11]
  have hs5r9 : s5 r9 = [] := by simp [s5, s4, s3, r9, r11]
  have hs6r9 : (s6 r9).length = d * (Nat.log2 d + 2) := by
    dsimp only [s6]; rw [sbUpd_self, hs5r9, List.append_nil, List.length_replicate, hs5r8, hs5r11]
  have hs6r7 : s6 r7 = [] := by simp [s6, s5, s4, s3, s2, s1, st0, r7, r8, r9, r11]
  refine ⟨s9, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5
    (sb_seq1 e6 (sb_seq1 e7 (sb_seq1 e8 e9)))))))) ?_, ?_, ?_, ?_⟩
  · have : (s1 r8).length = d := by simp [s1, r8]
    have : (s7 r9).length = d * (Nat.log2 d + 2) := by dsimp only [s7]; rw [sbUpd_ne' _ (by decide : r7 ≠ r9), hs6r9]
    have : (s8 r11).length = Nat.log2 d + 2 := by
      rw [show s8 r11 = s5 r11 by simp [s8, s7, s6, r7, r8, r9, r11], hs5r11]
    have : (st0 r0).length = x.length := rfl; nlinarith
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, st0, r7, r8, r9, r11]
  · dsimp only [s9, s8, s7]
    rw [sbUpd_ne' _ (by decide : r11 ≠ r7), sbUpd_ne' _ (by decide : r9 ≠ r7), sbUpd_self, hs6r7,
      List.append_nil, hs6r9, mul_assoc]
  · intro r hr0 hr7
    fin_cases r
    · exact absurd rfl hr0
    all_goals first
      | exact absurd rfl hr7
      | simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, st0, r7, r8, r9, r11]

/-- General-`d` white-box PIT language over **arbitrary** prime `ZMod p` (including `GF(2)`)
via `acdm18Thm3PIT`. -/
noncomputable def depth3ZModThm3Lang (p : Nat) [Fact p.Prime] (w : Word) : Bool :=
  isValidDepth3W (isCanonZModB (encodeNatB p)) w &&
    acdm18Thm3PIT (decodeDepth3 (decodeZModB p) w).2.1 (decodeDepth3 (decodeZModB p) w).2.2

/-- Polynomial-time slice (`2 * d * (Nat.log2 d + 2) ≤ c * Nat.log2 (n + 2)`) for `Theorem 3`
over fixed prime `ZMod p` (including `GF(2)`). -/
noncomputable def depth3ZModThm3SliceLang (p : Nat) [Fact p.Prime] (c : Nat) (w : Word) : Bool :=
  depth3ZModThm3Lang p w &&
    unaryLe (List.replicate (2 * (fstWord w).length * (Nat.log2 (fstWord w).length + 2)) true)
      (List.replicate (c * Nat.log2 ((fstWord (sndWord w)).length + 2)) true)

/-- **`Theorem 3` over EVERY Prime `ZMod p` (Including `GF(2)` and `p ≤ d`):**
1. Uniform polynomial-time `BMDecidableInP ∧ InBM_P` on the slice
   `2 * d * (Nat.log2 d + 2) ≤ c * Nat.log2 (n + 2)`.
2. Exact PIT completeness & soundness on every `encodeDepth3ZModW p n C d` in the slice.
3. General-`d` clocked `BinaryMachine.Program` running in
   `C * 2 ^ (K * (leadingOnes w * (Nat.log2 (leadingOnes w) + 2))) * (w.length + 2) ^ K` steps. -/
theorem acdm18_thm3_zmod_in_BM_P_and_fpt (p : Nat) [Fact p.Prime] (c : Nat) :
    (BMDecidableInP (depth3ZModThm3SliceLang p c) ∧
      PNP.ClockedAlternationCore.InBM_P (depth3ZModThm3SliceLang p c)) ∧
    (∀ {n d : Nat} (C : Depth3SPS (ZMod p) n), C.HasProdDegreeBound d →
      2 * d * (Nat.log2 d + 2) ≤ c * Nat.log2 (n + 2) →
      (depth3ZModThm3SliceLang p c (encodeDepth3ZModW p n C d) = true ↔ C.toMvPoly = 0)) ∧
    (∃ (prog : PNP.BinaryMachine.Program) (C K : Nat),
      ∀ w : Word, bmEvaluate prog w
        (C * 2 ^ (K * (leadingOnes w * (Nat.log2 (leadingOnes w) + 2))) * (w.length + 2) ^ K) =
        some (depth3ZModThm3Lang p w)) := by
  have hp : Nat.Prime p := Fact.out
  have hd := core_fst; have hn := core_fst_of core_snd; have hgs := core_snd_of core_snd
  have hexpU : CorePolyTimeFn (fun w =>
      List.replicate (2 * (fstWord w).length * (Nat.log2 (fstWord w).length + 2)) true) :=
    (core_unaryConstMul 2 (core_unaryLenMul hd (core_consBit_of (core_consBit_of (core_log2 hd) true) true))).of_eq
      fun _ => by simp only [List.length_cons, List.length_replicate, mul_assoc]
  have hlog : CorePolyTimeFn (fun w => List.replicate (c * Nat.log2 ((fstWord (sndWord w)).length + 2)) true) :=
    (core_unaryConstMul c (core_unaryLog2Plus2W_of hn)).of_eq fun _ => by rw [unaryLog2Plus2W_eq_length,
      List.length_replicate]
  have hcap : CorePolyTimeFn (fun w => List.replicate (((fstWord (sndWord w)).length + 2) ^ c) true) :=
    (core_unaryConstPow c (core_consBit_of (core_consBit_of hn true) true)).of_eq fun _ => by simp
  have hpit := core_thm3PITW_of (core_const (encodeNatB p)) hd (core_consBit_of hn true) hgs
    ((core_padAndMapGatesW_of (zeroW := []) (oneW := [true]) (f := id) (fun {_} hf => hf)).1 hd hn hgs)
    (core_unaryPow2Clamped_of hcap hexpU)
  refine ⟨bothBM_of_corePolyTimeFn ((core_andW (core_andW
      (core_isValidDepth3W_of (core_isCanonZModB_of (core_const (encodeNatB p)) core_id) core_id) hpit)
      (core_unaryLe hexpU hlog)).of_eq fun w => ?_), fun {n d} C hdC hlogd => ?_, ?_⟩
  · dsimp only [depth3ZModThm3SliceLang, depth3ZModThm3Lang]; rw [unaryLe_eq]
    by_cases hv : isValidDepth3W (isCanonZModB (encodeNatB p)) w = true
    · by_cases hsl : 2 * (fstWord w).length * (Nat.log2 (fstWord w).length + 2) ≤
          c * Nat.log2 ((fstWord (sndWord w)).length + 2)
      · have hp2 := unaryPow2Clamped_eq_of_le
          (List.replicate (((fstWord (sndWord w)).length + 2) ^ c) true)
          (List.replicate (2 * (fstWord w).length * (Nat.log2 (fstWord w).length + 2)) true)
          (by rw [List.length_replicate]; exact Nat.pow_pos (by omega))
          (by rw [List.length_replicate, List.length_replicate]; exact two_pow_le_pow_of_le_mul_log2 hsl)
        rw [List.length_replicate] at hp2
        simp only [hv, hsl, Bool.true_and, List.length_replicate, decide_true, Bool.and_true]
        rw [hp2, thm3PITW_spec hv]
      · simp only [hv, List.length_replicate, decide_eq_false hsl, Bool.true_and, Bool.and_false]
    · simp only [hv, Bool.false_and]
  · have hv :=
    isValidDepth3W_encodeDepth3W (isCanonZModB (encodeNatB p)) (encodeZModB p) (isCanonZModB_encodeZModB hp.pos) C hdC
    have hde := decodeDepth3_encodeDepth3W (encodeZModB p) (decodeZModB p) (decodeZModB_encodeZModB hp.pos) C (d := d)
    have hle : unaryLe (List.replicate (2 * (fstWord (encodeDepth3ZModW p n C d)).length *
        (Nat.log2 (fstWord (encodeDepth3ZModW p n C d)).length + 2)) true)
        (List.replicate (c * Nat.log2 ((fstWord (sndWord (encodeDepth3ZModW p n C d))).length + 2)) true) = true := by
      rw [unaryLe_eq]; simp [encodeDepth3ZModW, encodeDepth3W, fstWord_pairWord, sndWord_pairWord, hlogd]
    simp only [depth3ZModThm3SliceLang, depth3ZModThm3Lang, encodeDepth3ZModW] at *
    rw [hv, hle, hde]; simp [acdm18_thm3_smallChar_pit C hdC]
  · let coreDec : Word → Word := fun u => let w := fstWord u
      [isValidDepth3W (isCanonZModB (encodeNatB p)) w &&
        thm3PITW (encodeNatB p) (fstWord w) (true :: fstWord (sndWord w)) (sndWord (sndWord w))
          (padGatesW [] [true] (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))) (sndWord u)]
    have hCore : CorePolyTimeFn coreDec :=
      (core_andW (core_isValidDepth3W_of (core_isCanonZModB_of (core_const (encodeNatB p)) core_id) core_fst)
        (core_thm3PITW_of (core_const (encodeNatB p)) (core_fst_of core_fst)
          (core_consBit_of (core_fst_of (core_snd_of core_fst)) true) (core_snd_of (core_snd_of core_fst))
          ((core_padAndMapGatesW_of (zeroW := []) (oneW := [true]) (f := id) (fun {_} hf => hf)).1
            (core_fst_of core_fst) (core_fst_of (core_snd_of core_fst)) (core_snd_of (core_snd_of core_fst)))
          core_snd)).of_eq fun _ => rfl
    obtain ⟨prog, C, K, hprog⟩ := fptWrapCoreWithExp (depth3ZModThm3Lang p)
      (fun w => 2 * leadingOnes w * (Nat.log2 (leadingOnes w) + 2)) expThm3Block 120 2 sb_expThm3Block
      coreDec hCore fun w => by
        dsimp only [coreDec, depth3ZModThm3Lang]; rw [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        by_cases hv : isValidDepth3W (isCanonZModB (encodeNatB p)) w = true
        · simp only [hv, Bool.true_and, leadingOnes_of_valid hv, thm3PITW_spec hv]
        · simp [hv]
    refine ⟨prog, C, 2 * K, fun w => bmEvaluate_mono_fuel ?_ (hprog w)⟩
    rw [show K * (2 * leadingOnes w * (Nat.log2 (leadingOnes w) + 2)) =
      2 * K * (leadingOnes w * (Nat.log2 (leadingOnes w) + 2)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- Explicit **`GF(2)` (`ZMod 2`) Specialization** of `acdm18_thm3_zmod_in_BM_P_and_fpt`
(characteristic `2 ≤ d` for every nontrivial degree `d ≥ 2`). -/
theorem acdm18_thm3_gf2_in_BM_P_and_fpt (c : Nat) :
    (BMDecidableInP (depth3ZModThm3SliceLang 2 c) ∧
      PNP.ClockedAlternationCore.InBM_P (depth3ZModThm3SliceLang 2 c)) ∧
    (∀ {n d : Nat} (C : Depth3SPS (ZMod 2) n), C.HasProdDegreeBound d →
      2 * d * (Nat.log2 d + 2) ≤ c * Nat.log2 (n + 2) →
      (depth3ZModThm3SliceLang 2 c (encodeDepth3ZModW 2 n C d) = true ↔ C.toMvPoly = 0)) ∧
    (∃ (prog : PNP.BinaryMachine.Program) (C K : Nat),
      ∀ w : Word, bmEvaluate prog w
        (C * 2 ^ (K * (leadingOnes w * (Nat.log2 (leadingOnes w) + 2))) * (w.length + 2) ^ K) =
        some (depth3ZModThm3Lang 2 w)) :=
  acdm18_thm3_zmod_in_BM_P_and_fpt 2 c

/-! ## Section 2: `HomogDepth3SizeClass` Bridge & Five-Barriers Grand Synthesis -/

/-- **Algebraic Natural Proofs `HomogDepth3SizeClass` Bridge:**
Connects `PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass F k s` with unconditional
exponential lower bounds (`blockInnerProdPoly`), deterministic white-box PIT (`Theorem 1–3`,
incl. `GF(2)`), `depth3ToAlgCircuit` embedding, and the algebraic natural-proofs win–win dichotomy
and `ZMod p` half-density bound. -/
theorem acdm18_homogDepth3SizeClass_pit_and_lb_bridge :
    (∀ (F : Type) [Field F] (k s : Nat), s < 2 ^ k →
      blockInnerProdPoly k F ∉ PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass F k s) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] (k s : Nat) (P : MvPolynomial (Fin (2 * (8 * k))) F),
      P ∈ PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass F k s →
      ∃ C : Depth3SPS F (2 * (8 * k)),
        C.size ≤ s ∧ C.HasProdDegreeBound (2 * k) ∧ C.toMvPoly = P ∧
        (acdm18Thm3PIT C (2 * k) = true ↔ P = 0) ∧
        ((depth3ToAlgCircuit C).toMvPoly = P ∧ ((depth3ToAlgCircuit C).IsZeroPoly ↔ P = 0))) ∧
    (∀ (k s : Nat) (P : MvPolynomial (Fin (2 * (8 * k))) ℚ),
      P ∈ PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass ℚ k s →
      ∃ C : Depth3SPS ℚ (2 * (8 * k)),
        C.size ≤ s ∧ C.HasProdDegreeBound (2 * k) ∧ C.toMvPoly = P ∧
        (acdm18Thm1RatPIT C (2 * k) = true ↔ P = 0)) ∧
    (∀ (p k s d d_D : Nat) [Fact p.Prime]
        (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass (ZMod p) (2 * (8 * k)) d),
      (Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof (ZMod p) (2 * (8 * k)) d
          (PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass (ZMod p) k s) D_class) ↔
        ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet (ZMod p) (2 * (8 * k)) d
          (PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass (ZMod p) k s) D_class) ∧
      (∀ pi : PNP.AlgebraicNaturalProofs.AlgNaturalProof (ZMod p) (2 * (8 * k)) d
          (PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass (ZMod p) k s) D_class,
        pi.distinguisher.totalDegree ≤ d_D → 2 * d_D ≤ p →
        PNP.AlgebraicNaturalProofs.LargeCoeffDensity (2 * (8 * k)) d p 2
          (fun c => MvPolynomial.eval c pi.distinguisher ≠ 0))) :=
  ⟨fun _ _ _ _ hs ⟨C, hsz, hbd, hto⟩ => Nat.not_le.mpr hs (hsz.trans' (homogeneous_depth3_exp_lower_bound C hbd hto)),
   fun _ _ _ _ _ _ ⟨C, hsz, hbd, hto⟩ => ⟨C, hsz, hbd, hto, by rw [← hto]; exact acdm18_thm3_smallChar_pit C hbd,
     by rw [← hto]; exact ⟨depth3ToAlgCircuit_toMvPoly C, depth3ToAlgCircuit_isZeroPoly_iff C⟩⟩,
   fun _ _ _ ⟨C, hsz, hbd, hto⟩ => ⟨C, hsz, hbd, hto, by rw [← hto]; exact acdm18_thm1_rat_pit C hbd⟩,
   fun _ _ _ _ _ _ D_class =>
     ⟨PNP.AlgebraicNaturalProofs.alg_natural_proof_iff_no_universal_hitting_set _ D_class,
      fun pi hdD hp2 => PNP.AlgebraicNaturalProofs.algNaturalProof_implies_half_coeff_density pi hdD hp2⟩⟩

/-- **Unconditional ACDM '18 & Five-Barriers Grand Synthesis (Zero Consistency Assumptions):**
Unifies all uniform `BinaryMachine` realizations of ACDM '18 `Theorem 1` (`ℚ`, `ℚ(i)`), `Theorem 2`
(fixed `ZMod p`, `d < p`), and `Theorem 3` (all `ZMod p` including `GF(2)`), the
`HomogDepth3SizeClass` PIT/lower-bound bridge, the `GF(2)` regression witness, and the unconditional
barrier syntheses across Relativization, Boolean Natural Proofs, Algebrization, Bounded Arithmetic
(`V⁰`, `VTC⁰`, `VNC¹`), and Algebraic Natural Proofs. -/
theorem acdm18_five_barriers_grand_synthesis :
    ((∀ c : Nat, BMDecidableInP (depth3RatSliceLang c) ∧
        PNP.ClockedAlternationCore.InBM_P (depth3RatSliceLang c)) ∧
      (∀ c : Nat, BMDecidableInP (depth3GaussRatSliceLang c) ∧
        PNP.ClockedAlternationCore.InBM_P (depth3GaussRatSliceLang c)) ∧
      (∀ (p : Nat) [Fact p.Prime] (c : Nat), BMDecidableInP (depth3ZModThm2SliceLang p c) ∧
        PNP.ClockedAlternationCore.InBM_P (depth3ZModThm2SliceLang p c)) ∧
      (∀ (p : Nat) [Fact p.Prime] (c : Nat), BMDecidableInP (depth3ZModThm3SliceLang p c) ∧
        PNP.ClockedAlternationCore.InBM_P (depth3ZModThm3SliceLang p c)) ∧
      (∃ (prog : PNP.BinaryMachine.Program) (C K : Nat),
        ∀ w : Word, bmEvaluate prog w
          (C * 2 ^ (K * (leadingOnes w * (Nat.log2 (leadingOnes w) + 2))) * (w.length + 2) ^ K) =
          some (depth3ZModThm3Lang 2 w))) ∧
    ((∀ (F : Type) [Field F] (k s : Nat), s < 2 ^ k →
        blockInnerProdPoly k F ∉ PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass F k s) ∧
      (let L0 : LinearForm (ZMod 2) 2 := ⟨0, ![1, 0]⟩
       let L1 : LinearForm (ZMod 2) 2 := ⟨0, ![0, 1]⟩
       let Lsum : LinearForm (ZMod 2) 2 := ⟨0, ![1, 1]⟩
       let Cnz : Depth3SPS (ZMod 2) 2 := ⟨[⟨1, [L0, L1]⟩]⟩
       let Cz : Depth3SPS (ZMod 2) 2 := ⟨[⟨1, [L0, L0]⟩, ⟨1, [L1, L1]⟩, ⟨1, [Lsum, Lsum]⟩]⟩
       Cnz.toMvPoly ≠ 0 ∧ acdm18Thm3PIT Cnz 2 = false ∧ Cz.toMvPoly = 0 ∧ acdm18Thm3PIT Cz 2 = true)) ∧
    (PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
      (∀ {S invDenom : Nat → Nat} (F_prf : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F_prf invDenom →
        ∀ P_b : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_b ∧
              PNP.NaturalProofsBarrier.LargeDensity P_b invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_b S)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat) (C : PNP.AlgebraicNaturalProofs.PolyClass F n)
          (D_class : PNP.AlgebraicNaturalProofs.DistinguisherClass F n d),
        Nonempty (PNP.AlgebraicNaturalProofs.AlgNaturalProof F n d C D_class) ↔
          ¬ PNP.AlgebraicNaturalProofs.UniversalHittingSet F n d C D_class) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) :=
  let h5 := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  let hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  let he1 := acdm18_e1_gf2_buggy_counterexample
  ⟨⟨fun c => (acdm18_thm1_rat_in_BM_P c).1, fun c => (acdm18_thm1_gaussRat_in_BM_P_and_fpt c).1,
    fun p _ c => (acdm18_thm2_zmod_in_BM_P_and_fpt p c).1, fun p _ c => (acdm18_thm3_zmod_in_BM_P_and_fpt p c).1,
    (acdm18_thm3_gf2_in_BM_P_and_fpt 1).2.2⟩,
   ⟨acdm18_homogDepth3SizeClass_pit_and_lb_bridge.1, he1.2.2.1, he1.2.2.2.1, he1.2.2.2.2.2.1, he1.2.2.2.2.2.2⟩,
   ⟨h5.1.2.2.2, h5.1.2.1, h5.1.2.2.1.2, h5.2.2.2.2.2.1, hv.1.2.2.2.2.2, hv.1.2.2.2.1⟩⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier Capstone:**
Combines `acdm18_five_barriers_grand_synthesis` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under the single isolated
assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem acdm18_peano_consistent_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (p : Nat) [Fact p.Prime] (c : Nat), BMDecidableInP (depth3ZModThm3SliceLang p c) ∧
        PNP.ClockedAlternationCore.InBM_P (depth3ZModThm3SliceLang p c)) ∧
    (∀ (F : Type) [Field F] (k s : Nat), s < 2 ^ k →
        blockInnerProdPoly k F ∉ PNP.AlgebraicNaturalProofs.HomogDepth3SizeClass F k s) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) :=
  let hg := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let h5 := acdm18_five_barriers_grand_synthesis
  ⟨h5.1.2.2.2.1, h5.2.1.1, ⟨hg.1.1.1, hg.1.1.2.2.2.2.2.2⟩, hg.2.2.2.1, hg.2.2.2.2.2.1⟩

end PNP.ACDM18PITBarrierAtlas
