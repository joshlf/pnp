/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACDM18ScaledHadamardRyserCore
import PNP.BinaryRatPolyWordCore
import PNP.ClockedPratt75PrimalityRepair
import PNP.ImpagliazzoFiveWorldsCore
import Mathlib.Tactic.Ring

/-!
# Bit-Length Bounded Field Codecs, FPT Stack Compiler, & Word-Ring Ryser Evaluator (`ACDM '18`)

This module supplies the uniform `BinaryMachine` word-arithmetic and Ryser-evaluation core for
V. Arvind, Abhranil Chatterjee, Rajit Datta, and Partha Mukhopadhyay,
*Beating Brute Force for Polynomial Identity Testing of General Depth-3 Circuits*,
ECCC `TR18-111` (`https://eccc.weizmann.ac.il/report/2018/111/`, `2018-06-04`; earlier arXiv
preprint *A Note on Polynomial Identity Testing for Depth-3 Circuits*, arXiv:1805.06692,
`https://doi.org/10.48550/arXiv.1805.06692`):

1. **Loop Combinators, Power-of-Two Clamping, & Bitmasks (`Section 1A`):**
   - Bounded `CorePolyTimeFn` loop combinators (`core_boundedIndexFold_len`,
     `core_pairListStateFoldl_len`), `unaryPow2Clamped`, `listNthW`, `pairListReplicateW`, and
     exact bitmask parity `bitmaskCardParityB`.
2. **Additive Bit-Length Rationals (`ratMagBitLen`) & Gaussian Triples (`GaussTriW`, `Section 1B`):**
   - Resolves `[P2-ACDM18-Q-BITLENGTH]` with additive magnitude bit-length bounds on `negRatB`,
     `addRatB`, `mulRatB`, and common-denominator Gaussian rational triples `GaussTriW`.
3. **Computable `ZMod p` Field Operations (`Section 1C`):**
   - Exposes `modNatB`, `modPowNatB`, canonical `ZMod p` codecs (`isCanonZModB`, `encodeZModB`,
     `decodeZModB`), and prime-modulus ring/field operations (`addZModB`, `negZModB`, `subZModB`,
     `mulZModB`, `invZModB`).
4. **Uniform FPT `StackBlock` Compiler (`Section 1D`):**
   - Implements `sbLeadingOnes`, `sbHalveUnary`, `sbLog2Unary`, `sbPow2OfUnary`, and the generic
     exponential-padding compiler `fptWrapCoreWithExp` (`C * 2 ^ (K * expFn x) * (|x| + 2) ^ K`).
5. **Depth-3 Word Codecs & `WordRingModel` Ryser Evaluator (`Section 2`):**
   - Defines self-delimiting `encodeDepth3W`, syntactic check `isValidDepth3W`, total decoder
     `decodeDepth3`, abstract `WordRingModel` / `WordRingCore`, `padGatesW`, `mapRawGatesW`,
     `mapHomogGatesW`, and `CorePolyTimeFn`-total `ryserCircuitEvalW`.
-/

set_option autoImplicit false

namespace PNP.ACDM18UniformBMWordArithCore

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
open PNP.AlgebraicNaturalProofsCore (LinearForm Depth3ProdGate Depth3SPS)
open PNP.ACDM18ScaledHadamardRyserCore
  (HomogDepth3Gate HomogDepth3SPS linearFormToHomog padDepth3Homog GaussRat)

/-! ## Section 1: Bit-Length Bounded Field Codecs, Loop Helpers, & FPT Stack Compiler -/

/-! ### 1A. `CorePolyTimeFn` Loop, List, Power-of-Two, & Bitmask Helpers -/

/-- Lift `CorePolyTimeFn` singleton deciders directly to `BMDecidableInP`. -/
theorem bmDecidableInP_of_corePolyTimeFn {L : Word → Bool}
    (h : CorePolyTimeFn (fun x => [L x])) : BMDecidableInP L :=
  (PNP.SecondOrderBoundedArith.bmPolyTimeFn_singleton_iff_inBM_P L).mp
    ((corePolyTimeFn_iff_bmPolyTimeFn (fun x => [L x])).mp h)

/-- Strictly less-than unary length predicate `a.length < b.length`. -/
def unaryLT (a b : Word) : Bool :=
  unaryLe (true :: a) b

/-- `unaryLT a b = true ↔ a.length < b.length`. -/
theorem unaryLT_eq (a b : Word) : unaryLT a b = decide (a.length < b.length) := by
  dsimp only [unaryLT]
  rw [unaryLe_eq, List.length_cons]
  rfl

/-- `CorePolyTimeFn` closure for `unaryLT`. -/
theorem core_unaryLT_word {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => [unaryLT (fa u) (fb u)]) :=
  (core_unaryLe (core_consBit_of ha true) hb).of_eq fun _ => rfl

/-- Variant of `core_boundedIndexFold` deriving polynomial length bounds from a `CorePolyTimeFn`
upper-bound word `boundFn`. -/
theorem core_boundedIndexFold_len
    {budgetFn initFn boundFn : Word → Word} {stepFn : Word → Word → Word → Word}
    (hbud : CorePolyTimeFn budgetFn) (hinit : CorePolyTimeFn initFn)
    (hbound : CorePolyTimeFn boundFn)
    (hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (Inv : Word → Nat → Word → Prop)
    (hInv0 : ∀ u, Inv u 0 (initFn u))
    (hInvStep : ∀ u k st, k < (budgetFn u).length → Inv u k st →
      Inv u (k + 1) (stepFn u (List.replicate k true) st))
    (hBd : ∀ u k st, Inv u k st → st.length ≤ (boundFn u).length) :
    CorePolyTimeFn (fun u =>
      (List.range (budgetFn u).length).foldl
        (fun st k => stepFn u (List.replicate k true) st) (initFn u)) := by
  obtain ⟨cB, kB, _, hB⟩ := core_out_bound hbound
  exact core_boundedIndexFold hbud hinit hstep Inv cB kB hInv0 hInvStep
    fun u k st hinv => le_trans (hBd u k st hinv) (hB u)

/-- Variant of `core_pairListStateFoldl` deriving polynomial length bounds from a `CorePolyTimeFn`
upper-bound word `boundFn`. -/
theorem core_pairListStateFoldl_len {xsFn initFn boundFn : Word → Word}
    {itemStep : Word → Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn) (hbound : CorePolyTimeFn boundFn)
    (hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (P : Word → Word → Nat → Prop)
    (hP0 : ∀ u, P u (initFn u) (xsFn u).length)
    (hPbound : ∀ u st remLen, remLen ≤ (xsFn u).length → P u st remLen →
      st.length ≤ (boundFn u).length)
    (hPstep : ∀ u item st remLen remNext,
      2 * item.length + remNext + 1 ≤ remLen → remLen ≤ (xsFn u).length → P u st remLen →
        P u (itemStep item st u) remNext) :
    CorePolyTimeFn (fun u => pairListStateFoldl itemStep (xsFn u) (initFn u) u) := by
  obtain ⟨cB, kB, _, hB⟩ := core_out_bound hbound
  exact core_pairListStateFoldl hxs hinit hstep P cB kB hP0
    (fun u st remLen hrem hP => le_trans (hPbound u st remLen hrem hP) (hB u)) hPstep

/-- Repeat a unary budget word `c` times (`List.replicate (c * (f u).length) true`) in
`CorePolyTimeFn`. -/
theorem core_unaryConstMul {f : Word → Word} (c : Nat) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (c * (f u).length) true) := by
  induction c with
  | zero => exact (core_const []).of_eq fun _ => by simp
  | succ c ih =>
      have h1 : CorePolyTimeFn (fun u => List.replicate (f u).length true) := core_unaryId hf
      exact (core_append h1 ih).of_eq fun u => by
        rw [← List.replicate_add]; congr 1; ring

/-- Raise `(f u).length` to a constant power `e` in unary (`CorePolyTimeFn`). -/
theorem core_unaryConstPow {f : Word → Word} (e : Nat) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate ((f u).length ^ e) true) := by
  induction e with
  | zero => exact (core_const [true]).of_eq fun _ => by simp
  | succ e ih =>
      have h1 : CorePolyTimeFn (fun u => List.replicate (f u).length true) := core_unaryId hf
      exact (core_unaryLenMul ih h1).of_eq fun u => by
        simp [Nat.pow_succ]

/-- Check whether every bit of `w` is `true` (`w = List.replicate w.length true`). -/
def isAllTrueW (w : Word) : Bool :=
  w.foldl (fun acc b => acc && b) true

/-- `isAllTrueW w = true ↔ w = List.replicate w.length true`. -/
theorem isAllTrueW_iff (w : Word) :
    isAllTrueW w = true ↔ w = List.replicate w.length true := by
  dsimp only [isAllTrueW]
  have hgen : ∀ (xs : Word) (b : Bool),
      xs.foldl (fun acc c => acc && c) b = true ↔
        b = true ∧ xs = List.replicate xs.length true := by
    intro xs
    induction xs with
    | nil => intro b; simp
    | cons c tl ih =>
        intro b
        rw [List.foldl_cons, ih]
        cases b <;> cases c <;> simp [List.replicate_succ]
  simpa using hgen w true

/-- `CorePolyTimeFn` closure for `isAllTrueW`. -/
theorem core_isAllTrueW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isAllTrueW (f u)]) := by
  let stepFn : Bool → Word → Word → Word := fun bit acc _ =>
    if acc == [true] then [bit] else [false]
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_eq (core_fst_of core_snd) (core_const [true]))
      (core_ite (core_headBool_of core_fst) (core_const [true]) (core_const [false]))
      (core_const [false])).of_eq fun p => by
      dsimp only [stepFn]
      cases (fstWord p).headD false <;>
        cases fstWord (sndWord p) == [true] <;> simp [List.head?_cons]
  have hfold := core_loopBits_bounded hf (core_const [true]) hstep
    (fun _ acc => acc = [true] ∨ acc = [false]) 1 1
    (fun _ => Or.inl rfl)
    (fun u bit acc h => by
      have h1 : 1 ≤ (u.length + 1) ^ 1 := Nat.pow_pos (Nat.succ_pos _)
      refine ⟨by rcases h with rfl | rfl <;> (simp only [List.length_singleton]; omega), ?_⟩
      rcases h with rfl | rfl <;> cases bit <;> simp [stepFn])
  refine hfold.of_eq fun u => ?_
  dsimp only [isAllTrueW]
  generalize f u = xs
  have hgen : ∀ b : Bool, xs.foldl (fun acc c => stepFn c acc u) [b] =
      [xs.foldl (fun acc c => acc && c) b] := by
    induction xs with
    | nil => intro b; simp
    | cons c tl ih =>
        intro b
        simp only [List.foldl_cons]
        cases b
        · simp only [stepFn, show ([false] == [true]) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and]
          exact ih false
        · simp only [stepFn, beq_self_eq_true, ↓reduceIte, Bool.true_and]
          exact ih c
  exact hgen true

/-- Extract the `|idxW|`-th element of a pair-encoded list `xsW` (`[]` if out of bounds). -/
def listNthW (idxW xsW : Word) : Word :=
  fstWord (idxW.foldl (fun acc _ => sndWord acc) xsW)

/-- Exact `encodePairList` specification for `listNthW`. -/
theorem listNthW_encode (k : Nat) (xs : List Word) :
    listNthW (List.replicate k true) (encodePairList xs) = xs.getD k [] := by
  dsimp only [listNthW]
  have hgen : ∀ (n : Nat) (ys : List Word),
      (List.replicate n true).foldl (fun acc _ => sndWord acc) (encodePairList ys) =
        encodePairList (ys.drop n) := by
    intro n
    induction n with
    | zero => intro ys; simp
    | succ n ih =>
        intro ys
        cases ys with
        | nil =>
            have hsnd0 : sndWord ([] : Word) = [] := by
              simp [sndWord, unpairWord, PNP.SATCertificate.parseUnary]
            rw [List.replicate_succ, List.foldl_cons, show encodePairList [] = ([] : Word) from rfl,
              hsnd0, List.drop_nil]
            simpa [encodePairList] using ih []
        | cons y tl =>
            simp only [List.replicate_succ, List.foldl_cons, encodePairList, sndWord_pairWord,
              List.drop_succ_cons]
            exact ih tl
  rw [hgen k xs]
  cases h : xs.drop k with
  | nil =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (List.drop_eq_nil_iff.mp h)]
      rfl
  | cons y _ =>
      have hdrop : ∀ (j : Nat) (ys : List Word) (y0 : Word) (tl : List Word),
          ys.drop j = y0 :: tl → ys.getD j [] = y0 := by
        intro j; induction j with
        | zero => intro ys y0 tl hj; simp only [List.drop_zero] at hj; rw [hj]; rfl
        | succ j ih =>
            intro ys y0 tl hj
            cases ys with
            | nil => simp at hj
            | cons a as => simp only [List.drop_succ_cons] at hj; exact ih as y0 tl hj
      rw [hdrop k xs y _ h]
      simp [encodePairList, fstWord_pairWord]

/-- `CorePolyTimeFn` closure for `listNthW`. -/
theorem core_listNthW_of {fIdx fXs : Word → Word}
    (hi : CorePolyTimeFn fIdx) (hx : CorePolyTimeFn fXs) :
    CorePolyTimeFn (fun u => listNthW (fIdx u) (fXs u)) := by
  obtain ⟨cX, kX, _, hX⟩ := core_out_bound hx
  exact core_fst_of (core_loopBits_bounded hi hx (core_snd_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (fXs u).length) cX kX
    (fun _ => le_rfl)
    (fun u _ acc hle => ⟨le_trans hle (hX u), le_trans (sndWord_length_le acc) hle⟩))

/-- Unary length of a pair-encoded list (`List.replicate xs.length true`). -/
def pairListLenUnaryW (xsW : Word) : Word :=
  pairListStateFoldl (fun _ st _ => true :: st) xsW [] []

/-- Exact `encodePairList` specification for `pairListLenUnaryW`. -/
theorem pairListLenUnaryW_encode (xs : List Word) :
    pairListLenUnaryW (encodePairList xs) = List.replicate xs.length true := by
  dsimp only [pairListLenUnaryW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List Word) (k : Nat),
      ys.foldl (fun st _ => true :: st) (List.replicate k true) =
        List.replicate (k + ys.length) true := by
    intro ys
    induction ys with
    | nil => intro k; simp
    | cons _ tl ih =>
        intro k
        rw [List.foldl_cons, List.length_cons, ← List.replicate_succ, ih (k + 1)]
        congr 1; omega
  rw [show ([] : Word) = List.replicate 0 true from rfl, hgen xs 0]
  simp

/-- `CorePolyTimeFn` closure for `pairListLenUnaryW`. -/
theorem core_pairListLenUnaryW_of {fXs : Word → Word} (hx : CorePolyTimeFn fXs) :
    CorePolyTimeFn (fun u => pairListLenUnaryW (fXs u)) :=
  (core_pairListStateFoldl_len (itemStep := fun _ st _ => true :: st) hx (core_const []) hx
    (core_consBit_of (core_fst_of core_snd) true)
    (fun u st remLen => st.length + remLen ≤ (fXs u).length)
    (fun _ => by simp)
    (fun _ st remLen _ h => by omega)
    (fun _ _ _ _ _ h1 _ h2 => by rw [List.length_cons]; omega)).of_eq fun u => by
    dsimp only [pairListLenUnaryW]
    exact pairListStateFoldl_congr fun _ _ => rfl

/-- Build `encodePairList (List.replicate nU.length valW)` from unary `nU`. -/
def pairListReplicateW (nU valW : Word) : Word :=
  nU.foldl (fun acc _ => pairWord valW acc) []

/-- Exact `encodePairList` specification for `pairListReplicateW`. -/
theorem pairListReplicateW_encode (n : Nat) (valW : Word) :
    pairListReplicateW (List.replicate n true) valW = encodePairList (List.replicate n valW) := by
  dsimp only [pairListReplicateW]
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons]
      have hstep : ∀ (xs : List Bool) (w : Word),
          xs.foldl (fun acc _ => pairWord valW acc) (pairWord valW w) =
            pairWord valW (xs.foldl (fun acc _ => pairWord valW acc) w) := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons _ tl ihx => intro w; simp only [List.foldl_cons, ihx]
      rw [hstep, ih]
      rfl

/-- `CorePolyTimeFn` closure for `pairListReplicateW`. -/
theorem core_pairListReplicateW_of {fN fVal : Word → Word}
    (hn : CorePolyTimeFn fN) (hv : CorePolyTimeFn fVal) :
    CorePolyTimeFn (fun u => pairListReplicateW (fN u) (fVal u)) := by
  let capW : Word → Word := fun u =>
    List.replicate ((fN u).length * (2 * (fVal u).length + 1) + 1) true
  have h1 := core_unaryId hn
  have h2 := core_unaryId hv
  have hcap : CorePolyTimeFn capW :=
    (core_append (core_unaryLenMul h1 (core_append (core_append h2 h2) (core_const [true])))
      (core_const [true])).of_eq fun u => by
      simp only [capW, List.length_append, List.length_singleton, List.length_replicate]
      rw [show ([true] : Word) = List.replicate 1 true from rfl, ← List.replicate_add]
      congr 1; ring
  have hfold := core_boundedIndexFold_len (stepFn := fun u _ st => pairWord (fVal u) st)
    hn (core_const []) hcap
    (core_pair (core_comp hv core_fst) (core_snd_of core_snd))
    (fun u k st => k ≤ (fN u).length ∧ st.length ≤ k * (2 * (fVal u).length + 1))
    (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (fun u k st hk ⟨_, hst⟩ => by
      refine ⟨hk, ?_⟩
      rw [pairWord_length, Nat.add_mul, one_mul]
      omega)
    (fun u k st ⟨hk, hst⟩ => by
      have hm : k * (2 * (fVal u).length + 1) ≤ (fN u).length * (2 * (fVal u).length + 1) :=
        Nat.mul_le_mul_right _ hk
      simp only [capW, List.length_replicate]
      omega)
  refine hfold.of_eq fun u => ?_
  have hgen : ∀ (xs : List Bool) (st : Word),
      (List.range xs.length).foldl (fun a _ => pairWord (fVal u) a) st =
        xs.foldl (fun a _ => pairWord (fVal u) a) st := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons _ tl ih =>
        intro st
        rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_cons]
        have hmap : ((List.range tl.length).map Nat.succ).foldl
            (fun a _ => pairWord (fVal u) a) (pairWord (fVal u) st) =
            (List.range tl.length).foldl (fun a _ => pairWord (fVal u) a)
              (pairWord (fVal u) st) := by
          rw [List.foldl_map]
        rw [hmap, ih]
  exact hgen (fN u) []

/-- Compute `min (2 ^ expW.length) capW.length` as a unary word of `true`s in `CorePolyTimeFn`. -/
def unaryPow2Clamped (capW expW : Word) : Word :=
  expW.foldl (fun acc _ =>
    if unaryLe (acc ++ acc) capW then acc ++ acc else capW)
    (if capW.isEmpty then [] else [true])

/-- When `1 ≤ capW.length` and `2 ^ expW.length ≤ capW.length`, `unaryPow2Clamped capW expW`
equals `List.replicate (2 ^ expW.length) true`. -/
theorem unaryPow2Clamped_eq_of_le (capW expW : Word) (hpos : 1 ≤ capW.length)
    (hle : 2 ^ expW.length ≤ capW.length) :
    unaryPow2Clamped capW expW = List.replicate (2 ^ expW.length) true := by
  dsimp only [unaryPow2Clamped]
  have hne : capW.isEmpty = false := List.isEmpty_eq_false_iff.mpr fun h => by
    rw [h] at hpos; simp at hpos
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hgen : ∀ (xs : List Bool) (a : Nat),
      2 ^ (a + xs.length) ≤ capW.length →
      xs.foldl (fun acc _ => if unaryLe (acc ++ acc) capW then acc ++ acc else capW)
        (List.replicate (2 ^ a) true) = List.replicate (2 ^ (a + xs.length)) true := by
    intro xs
    induction xs with
    | nil => intro a _; simp
    | cons _ tl ih =>
        intro a hpow
        have hstep_le : 2 ^ (a + 1) ≤ capW.length := by
          refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hpow
          simp only [List.length_cons]; omega
        have hrep : List.replicate (2 ^ a) true ++ List.replicate (2 ^ a) true =
            List.replicate (2 ^ (a + 1)) true := by
          rw [← List.replicate_add, Nat.pow_succ, Nat.mul_two]
        have hle_b : unaryLe (List.replicate (2 ^ a) true ++ List.replicate (2 ^ a) true) capW = true := by
          rw [unaryLe_eq, hrep, List.length_replicate]; exact decide_eq_true hstep_le
        rw [List.foldl_cons, hle_b]
        simp only [↓reduceIte, hrep]
        have htl := ih (a + 1) (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hpow)
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using htl
  simpa using hgen expW 0 (by simpa using hle)

/-- `CorePolyTimeFn` closure for `unaryPow2Clamped`. -/
theorem core_unaryPow2Clamped_of {fCap fExp : Word → Word}
    (hcap : CorePolyTimeFn fCap) (hexp : CorePolyTimeFn fExp) :
    CorePolyTimeFn (fun u => unaryPow2Clamped (fCap u) (fExp u)) := by
  have hstep : CorePolyTimeFn (fun p =>
      let acc := fstWord (sndWord p)
      let cap := fCap (sndWord (sndWord p))
      if unaryLe (acc ++ acc) cap then acc ++ acc else cap) := by
    have hacc := core_fst_of core_snd
    have hdbl := core_append hacc hacc
    have hcapw := core_comp hcap (core_snd_of core_snd)
    exact (core_iteBool (core_unaryLe hdbl hcapw) hdbl hcapw).of_eq fun _ => rfl
  have hinit : CorePolyTimeFn (fun u => if (fCap u).isEmpty then [] else [true]) :=
    (core_iteBool (core_isNil_of hcap) (core_const []) (core_const [true])).of_eq fun _ => rfl
  obtain ⟨cC, kC, _, hC⟩ := core_out_bound hcap
  exact core_loopBits_bounded hexp hinit hstep
    (fun u acc => acc.length ≤ (fCap u).length) cC kC
    (fun u => by
      by_cases he : (fCap u).isEmpty
      · simp [he]
      · simp only [he, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
        exact Nat.pos_of_ne_zero fun h0 =>
          absurd (List.eq_nil_of_length_eq_zero h0)
            (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr he)))
    (fun u _ acc hacc => by
      refine ⟨le_trans hacc (hC u), ?_⟩
      split_ifs with hle
      · rw [unaryLe_eq] at hle; exact of_decide_eq_true hle
      · exact le_rfl)

/-- `Finset (Fin d)` corresponding to bit positions set in `sIdx`. -/
def bitmaskFinset (d sIdx : Nat) : Finset (Fin d) :=
  Finset.univ.filter fun j : Fin d => sIdx.testBit j.val

private theorem bitmaskFinset_injective (d : Nat) :
    Function.Injective (fun sIdx : Fin (2 ^ d) => bitmaskFinset d sIdx.val) := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · dsimp only at hab
    have ha : a.val.testBit k = decide ((⟨k, hk⟩ : Fin d) ∈ bitmaskFinset d a.val) := by
      simp [bitmaskFinset]
    have hb : b.val.testBit k = decide ((⟨k, hk⟩ : Fin d) ∈ bitmaskFinset d b.val) := by
      simp [bitmaskFinset]
    rw [ha, hb, hab]
  · have hda : a.val < 2 ^ k := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hdb : b.val < 2 ^ k := lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hda, Nat.testBit_lt_two_pow hdb]

/-- Computable bijection `Fin (2 ^ d) ≃ Finset (Fin d)` via binary bitmasks. -/
noncomputable def finTwoPowEquivFinset (d : Nat) : Fin (2 ^ d) ≃ Finset (Fin d) :=
  Equiv.ofBijective (fun sIdx => bitmaskFinset d sIdx.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨bitmaskFinset_injective d, by simp⟩)

/-- Test whether bit `jU.length` is set in LSB-first binary word `sB`. -/
def bitmaskContainsB (sB jU : Word) : Bool :=
  (PNP.ImpagliazzoFiveWorldsCore.dropUnary jU sB).headD false

/-- `bitmaskContainsB (encodeNatB sIdx) (List.replicate j true) = sIdx.testBit j`. -/
theorem bitmaskContainsB_encodeNatB (sIdx j : Nat) :
    bitmaskContainsB (encodeNatB sIdx) (List.replicate j true) = sIdx.testBit j := by
  dsimp only [bitmaskContainsB]
  rw [PNP.ImpagliazzoFiveWorldsCore.dropUnary_eq, List.length_replicate]
  induction j generalizing sIdx with
  | zero =>
      cases sIdx with
      | zero => simp [encodeNatB]
      | succ m =>
          rw [encodeNatB, List.drop_zero, List.headD_cons, Nat.testBit_zero]
  | succ j ih =>
      cases sIdx with
      | zero => simp [encodeNatB]
      | succ m =>
          rw [encodeNatB, List.drop_succ_cons, ih ((m + 1) / 2)]
          rw [Nat.testBit_succ]

/-- `CorePolyTimeFn` closure for `bitmaskContainsB`. -/
theorem core_bitmaskContainsB_of {fS fJ : Word → Word}
    (hs : CorePolyTimeFn fS) (hj : CorePolyTimeFn fJ) :
    CorePolyTimeFn (fun u => [bitmaskContainsB (fS u) (fJ u)]) :=
  (core_headBool_of (core_dropUnary hj hs)).of_eq fun _ => rfl

/-- Parity of `dU.length - (bitmaskFinset dU.length sIdx).card` computed directly from `sB`. -/
def bitmaskCardParityB (dU sB : Word) : Bool :=
  let res := (List.range dU.length).foldl
    (fun st j => if bitmaskContainsB sB (List.replicate j true) then st else [!(st.headD false)])
    [false]
  res.headD false

/-- Exact parity specification of `bitmaskCardParityB` (`true` iff `(d - S.card)` is odd). -/
theorem bitmaskCardParityB_spec (d sIdx : Nat) :
    bitmaskCardParityB (List.replicate d true) (encodeNatB sIdx) =
      decide ((d - (bitmaskFinset d sIdx).card) % 2 = 1) := by
  dsimp only [bitmaskCardParityB]
  rw [List.length_replicate]
  let S := bitmaskFinset d sIdx
  have hcard : d - S.card =
      ((List.finRange d).filter fun j : Fin d => !sIdx.testBit j.val).length := by
    have hcomp : d - S.card = (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hcomp]
    have hsub : Finset.univ \ S = Finset.univ.filter fun j : Fin d => !sIdx.testBit j.val := by
      ext j; simp [S, bitmaskFinset]
    rw [hsub]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _)]
    congr 1; ext j; simp
  have hgen : ∀ (k : Nat) (acc : Bool),
      (List.range k).foldl (fun st j =>
        if bitmaskContainsB (encodeNatB sIdx) (List.replicate j true) then st
        else [!(st.headD false)]) [acc] =
      [acc ^^ decide (((List.range k).filter fun j => !sIdx.testBit j).length % 2 = 1)] := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
        intro acc
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih acc, bitmaskContainsB_encodeNatB]
        simp only [List.filter_append, List.length_append, List.headD_cons]
        by_cases hb : sIdx.testBit k
        · simp [hb]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.filter_cons, Bool.not_false,
            List.filter_nil, List.length_singleton]
          rcases Nat.mod_two_eq_zero_or_one
              ((List.filter (fun j => !sIdx.testBit j) (List.range k)).length) with hmod | hmod <;>
            cases acc <;> simp [Nat.add_mod, hmod]
  rw [hgen d false]
  have hlen : ((List.range d).filter fun j => !sIdx.testBit j).length =
      ((List.finRange d).filter fun j : Fin d => !sIdx.testBit j.val).length := by
    have hmap : (List.finRange d).map Fin.val = List.range d := by
      apply List.ext_getElem (by simp)
      intro i _ _; simp
    conv_lhs => rw [← hmap, List.filter_map, List.length_map]
    rfl
  simp only [List.headD_cons, Bool.false_xor, hlen, ← hcard]
  rfl

/-- `CorePolyTimeFn` closure for `bitmaskCardParityB`. -/
theorem core_bitmaskCardParityB_of {fD fS : Word → Word}
    (hd : CorePolyTimeFn fD) (hs : CorePolyTimeFn fS) :
    CorePolyTimeFn (fun u => [bitmaskCardParityB (fD u) (fS u)]) := by
  have hfold := core_boundedIndexFold_len
    (stepFn := fun u idxW st =>
      if bitmaskContainsB (fS u) idxW then st else [!(st.headD false)])
    hd (core_const [false]) (core_const [true])
    ((core_iteBool (core_bitmaskContainsB_of (core_comp hs core_fst) (core_fst_of core_snd))
      (core_snd_of core_snd) (core_notW (core_headBool_of (core_snd_of core_snd)))).of_eq fun _ => rfl)
    (fun _ _ st => st = [false] ∨ st = [true])
    (fun _ => Or.inl rfl)
    (fun _ _ st _ hst => by
      split_ifs
      · exact hst
      · rcases hst with rfl | rfl <;> simp)
    (fun _ _ st hst => by rcases hst with rfl | rfl <;> simp)
  exact (core_headBool_of hfold).of_eq fun _ => rfl

/-! ### 1B. Rational Additive Bit-Length (`ratMagBitLen`) & Gaussian Triples (`GaussTriW`) -/

/-- Canonical binary encoding of `0 : ℚ`. -/
def ratZeroW : Word := encodeRatB 0

/-- Canonical binary encoding of `1 : ℚ`. -/
def ratOneW : Word := encodeRatB 1

/-- Test equality with `ratZeroW` on canonical rational words. -/
def isZeroRatB (w : Word) : Bool := eqRatB w ratZeroW

/-- Exact specification of `isZeroRatB` on canonical rational words. -/
theorem isZeroRatB_iff {w : Word} (hw : isCanonRatB w = true) :
    isZeroRatB w = true ↔ decodeRatB w = 0 := by
  rw [isZeroRatB, ratZeroW, eqRatB_iff hw (isCanonRatB_encodeRatB 0), decodeRatB_encodeRatB]

/-- `CorePolyTimeFn` closure for `isZeroRatB`. -/
theorem core_isZeroRatB_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isZeroRatB (f u)]) :=
  core_eqRatB_of hf (core_const ratZeroW)

/-- Combined numerator-magnitude and denominator bit-length `ratMagBitLen w`.
Unlike `pairWord` word length, `ratMagBitLen` grows strictly additively across arbitrary chains of
unreduced `addRatB` and `mulRatB` operations (`[P2-ACDM18-Q-BITLENGTH]`). -/
def ratMagBitLen (w : Word) : Nat :=
  max (sndWord (fstWord w)).length (sndWord w).length

/-- `ratMagBitLen ratZeroW ≤ 5` and `ratMagBitLen ratOneW ≤ 5`. -/
theorem ratMagBitLen_zero_one : ratMagBitLen ratZeroW ≤ 5 ∧ ratMagBitLen ratOneW ≤ 5 := by
  have hbd : ∀ q : ℚ, q.num.natAbs ≤ 1 → q.den ≤ 1 → ratMagBitLen (encodeRatB q) ≤ 5 := by
    intro q hn hd
    have h1 : (sndWord (fstWord (encodeRatB q))).length ≤ (encodeIntB q.num).length := by
      rw [encodeRatB, fstWord_pairWord]; exact sndWord_length_le _
    have h2 : (encodeIntB q.num).length ≤ Nat.log2 q.num.natAbs + 5 := encodeIntB_length_le_log2 _
    have hlogn : Nat.log2 q.num.natAbs = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with h | h <;> (rw [h]; decide)
    have h3 : (sndWord (encodeRatB q)).length ≤ Nat.log2 q.den + 1 := by
      rw [encodeRatB, sndWord_pairWord]; exact encodeNatB_length_le_log2 _
    have hlogd : Nat.log2 q.den = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h | h <;> (rw [h]; decide)
    dsimp only [ratMagBitLen]
    omega
  exact ⟨hbd 0 (by decide) (by decide), hbd 1 (by decide) (by decide)⟩

/-- Every bit-length component of `ratMagBitLen` is bounded by `w.length`. -/
theorem ratMagBitLen_le_length (w : Word) : ratMagBitLen w ≤ w.length := by
  dsimp only [ratMagBitLen]
  have h1 : (sndWord (fstWord w)).length ≤ w.length :=
    le_trans (sndWord_length_le _) (fstWord_length_le w)
  have h2 : (sndWord w).length ≤ w.length := sndWord_length_le w
  exact max_le h1 h2

/-- Word-length upper bound `w.length ≤ 3 * ratMagBitLen w + 7` for canonical rationals. -/
theorem isCanonRatB_length_le {w : Word} (hw : isCanonRatB w = true) :
    w.length ≤ 3 * ratMagBitLen w + 7 := by
  dsimp only [isCanonRatB] at hw
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨hu_w, hi_fst⟩, _⟩, _⟩
  have hpw := sa_pairWord_fst_snd_eq hu_w
  have hu_f : (unpairWord (fstWord w)).isSome = true := by
    dsimp only [isCanonIntB] at hi_fst
    simp only [Bool.and_eq_true] at hi_fst
    exact hi_fst.1.1
  have hpf := sa_pairWord_fst_snd_eq hu_f
  have hsig_len : (fstWord (fstWord w)).length = 1 := by
    dsimp only [isCanonIntB] at hi_fst
    simp only [Bool.and_eq_true] at hi_fst
    have hsig := hi_fst.2
    split_ifs at hsig with hemp
    · rw [beq_iff_eq] at hsig; rw [hsig]; rfl
    · simp only [Bool.or_eq_true, beq_iff_eq] at hsig
      rcases hsig with h | h <;> simp [h]
  have hfl : (fstWord w).length = (sndWord (fstWord w)).length + 3 := by
    conv_lhs => rw [← hpf, pairWord_length, hsig_len]
    ring
  conv_lhs => rw [← hpw, pairWord_length, hfl]
  dsimp only [ratMagBitLen]
  omega

private theorem decodeNatB_lt_two_pow : ∀ (w : Word), decodeNatB w < 2 ^ w.length
  | [] => by simp
  | b :: ws => by
      have ih := decodeNatB_lt_two_pow ws
      simp only [decodeNatB_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

private theorem isCanonNatB_length_le_of_lt :
    ∀ (w : Word) (m : Nat), isCanonNatB w = true → decodeNatB w < 2 ^ m → w.length ≤ m
  | [], _, _, _ => Nat.zero_le _
  | [b], m, hc, hd => by
      have hb : b = true := by simpa [isCanonNatB] using hc
      subst hb
      have h1 : 1 < 2 ^ m := by simpa [decodeNatB] using hd
      cases m with | zero => simp at h1 | succ m => simp
  | _ :: c :: tl, m, hc, hd => by
      have hsub : isCanonNatB (c :: tl) = true := by
        dsimp only [isCanonNatB] at hc ⊢
        simpa [List.reverse_cons] using hc
      cases m with
      | zero =>
          simp only [Nat.pow_zero] at hd
          rw [decodeNatB_cons] at hd
          have hnz : 0 < decodeNatB (c :: tl) := by
            by_contra h0
            have hz : decodeNatB (c :: tl) = 0 := by omega
            have he := eq_of_isCanonNatB_decode_eq hsub (isCanonNatB_encodeNatB 0)
              (hz.trans (decodeNatB_encodeNatB 0).symm)
            simp [encodeNatB] at he
          omega
      | succ m =>
          rw [decodeNatB_cons, Nat.pow_succ] at hd
          have hd' : decodeNatB (c :: tl) < 2 ^ m := by omega
          have ih := isCanonNatB_length_le_of_lt (c :: tl) m hsub hd'
          simp only [List.length_cons] at ih ⊢; omega

/-- Tight additive word-length bound `(mulNatB a b).length ≤ a.length + b.length` from
canonicality and `decodeNatB < 2 ^ w.length`. -/
theorem mulNatB_length_le_add (a b : Word) :
    (mulNatB a b).length ≤ a.length + b.length := by
  have hm := mulNatB_spec a b
  refine isCanonNatB_length_le_of_lt _ _ hm.1 ?_
  rw [hm.2.1, pow_add]
  have ha : decodeNatB a + 1 ≤ 2 ^ a.length := decodeNatB_lt_two_pow a
  have hb : decodeNatB b + 1 ≤ 2 ^ b.length := decodeNatB_lt_two_pow b
  have hmul := Nat.mul_le_mul ha hb
  nlinarith

private theorem mkIntB_sndWord_length_le (neg : Bool) (mag : Word) :
    (sndWord (mkIntB neg mag)).length ≤ mag.length := by
  dsimp only [mkIntB]
  have ht := (trimZerosW_spec mag).2.2
  split_ifs
  · simp [sndWord_pairWord]
  · simp [sndWord_pairWord]; exact ht

private theorem mulIntB_sndWord_length_le (x y : Word) :
    (sndWord (mulIntB x y)).length ≤ (sndWord x).length + (sndWord y).length := by
  dsimp only [mulIntB]
  exact le_trans (mkIntB_sndWord_length_le _ _) (mulNatB_length_le_add _ _)

/-- `negRatB` preserves `ratMagBitLen`. -/
theorem ratMagBitLen_negRatB_le (a : Word) : ratMagBitLen (negRatB a) ≤ ratMagBitLen a := by
  dsimp only [ratMagBitLen, negRatB, negIntB]
  rw [fstWord_pairWord, sndWord_pairWord]
  exact max_le (le_trans (mkIntB_sndWord_length_le _ _) (le_max_left _ _)) (le_max_right _ _)

/-- `mulRatB` is strictly additive in `ratMagBitLen`: `ratMagBitLen (mulRatB a b) ≤ ratMagBitLen a + ratMagBitLen b`. -/
theorem ratMagBitLen_mulRatB_le (a b : Word) :
    ratMagBitLen (mulRatB a b) ≤ ratMagBitLen a + ratMagBitLen b := by
  dsimp only [ratMagBitLen, mulRatB]
  rw [fstWord_pairWord, sndWord_pairWord]
  have hnum := mulIntB_sndWord_length_le (fstWord a) (fstWord b)
  have hden := mulNatB_length_le_add (sndWord a) (sndWord b)
  omega

/-- `addRatB` grows `ratMagBitLen` additively by at most `1`:
`ratMagBitLen (addRatB a b) ≤ ratMagBitLen a + ratMagBitLen b + 1`. -/
theorem ratMagBitLen_addRatB_le (a b : Word) :
    ratMagBitLen (addRatB a b) ≤ ratMagBitLen a + ratMagBitLen b + 1 := by
  dsimp only [ratMagBitLen, addRatB]
  rw [fstWord_pairWord, sndWord_pairWord]
  have hden := mulNatB_length_le_add (sndWord a) (sndWord b)
  have hm1 : (sndWord (mulIntB (pairWord [false] (sndWord a)) (fstWord b))).length ≤
      (sndWord a).length + (sndWord (fstWord b)).length := by
    simpa [sndWord_pairWord] using mulIntB_sndWord_length_le (pairWord [false] (sndWord a)) (fstWord b)
  have hm2 : (sndWord (mulIntB (fstWord a) (pairWord [false] (sndWord b)))).length ≤
      (sndWord (fstWord a)).length + (sndWord b).length := by
    simpa [sndWord_pairWord] using mulIntB_sndWord_length_le (fstWord a) (pairWord [false] (sndWord b))
  have hadd : ∀ x y : Word, (sndWord (addIntB x y)).length ≤ max (sndWord x).length (sndWord y).length + 1 := by
    intro x y
    dsimp only [addIntB]
    split_ifs with hs hlt
    · exact le_trans (mkIntB_sndWord_length_le _ _) (addNatB_spec _ _).2.2
    · have hle : decodeNatB (sndWord x) ≤ decodeNatB (sndWord y) :=
        Nat.le_of_lt ((ltNatB_iff (sndWord x) (sndWord y)).mp hlt)
      have := (subNatB_spec hle).2.2
      have hm := mkIntB_sndWord_length_le (fstWord y == [true]) (subNatB (sndWord y) (sndWord x))
      omega
    · have hge : decodeNatB (sndWord y) ≤ decodeNatB (sndWord x) := by
        by_contra hlt_not
        exact hlt ((ltNatB_iff (sndWord x) (sndWord y)).mpr (by omega))
      have := (subNatB_spec hge).2.2
      have hm := mkIntB_sndWord_length_le (fstWord x == [true]) (subNatB (sndWord x) (sndWord y))
      omega
  have ha := hadd (mulIntB (pairWord [false] (sndWord a)) (fstWord b))
    (mulIntB (fstWord a) (pairWord [false] (sndWord b)))
  omega

/-- Canonical binary encoding of external Gaussian rationals `GaussRat` as `(re, im)` pairs of
`ℚ` words. -/
def isCanonGaussRatB (w : Word) : Bool :=
  (unpairWord w).isSome && isCanonRatB (fstWord w) && isCanonRatB (sndWord w)

/-- Encode `z : GaussRat` into its canonical binary word. -/
def encodeGaussRatB (z : GaussRat) : Word :=
  pairWord (encodeRatB z.re) (encodeRatB z.im)

/-- Decode a binary word into `GaussRat`. -/
def decodeGaussRatB (w : Word) : GaussRat :=
  ⟨decodeRatB (fstWord w), decodeRatB (sndWord w)⟩

/-- `encodeGaussRatB z` satisfies `isCanonGaussRatB`. -/
theorem isCanonGaussRatB_encodeGaussRatB (z : GaussRat) :
    isCanonGaussRatB (encodeGaussRatB z) = true := by
  simp [isCanonGaussRatB, encodeGaussRatB, isCanonRatB_encodeRatB]

/-- `decodeGaussRatB (encodeGaussRatB z) = z`. -/
@[simp] theorem decodeGaussRatB_encodeGaussRatB (z : GaussRat) :
    decodeGaussRatB (encodeGaussRatB z) = z := by
  ext <;> simp [decodeGaussRatB, encodeGaussRatB, decodeRatB_encodeRatB]

/-- `CorePolyTimeFn` closure for `isCanonGaussRatB`. -/
theorem core_isCanonGaussRatB_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isCanonGaussRatB (f u)]) :=
  (core_andW (core_andW (core_unpair_isSome_of hf) (core_isCanonRatB_of (core_fst_of hf)))
    (core_isCanonRatB_of (core_snd_of hf))).of_eq fun _ => rfl

/-- Componentwise rational magnitude bit-length of an external `GaussRat` word. -/
def gaussRatMagBitLen (w : Word) : Nat :=
  max (ratMagBitLen (fstWord w)) (ratMagBitLen (sndWord w))

/-- `gaussRatMagBitLen w ≤ w.length`. -/
theorem gaussRatMagBitLen_le_length (w : Word) : gaussRatMagBitLen w ≤ w.length :=
  max_le (le_trans (ratMagBitLen_le_length _) (fstWord_length_le w))
    (le_trans (ratMagBitLen_le_length _) (sndWord_length_le w))

/-- Internal common-denominator Gaussian rational triple `(reInt, imInt, denNat)` keeping all
multiplication bit-lengths strictly additive (`d` multiplications scale linearly in `d`). -/
def isCanonGaussTriW (w : Word) : Bool :=
  (unpairWord w).isSome && (unpairWord (sndWord w)).isSome &&
    isCanonIntB (fstWord w) && isCanonIntB (fstWord (sndWord w)) &&
    isCanonNatB (sndWord (sndWord w)) && !(sndWord (sndWord w)).isEmpty

/-- Convert external `GaussRatB` (`(n1/d1, n2/d2)`) into common-denominator `GaussTriW`
`((n1 * d2, n2 * d1), d1 * d2)`. -/
def toGaussTriW (gW : Word) : Word :=
  let rW := fstWord gW
  let iW := sndWord gW
  let d1 := sndWord rW
  let d2 := sndWord iW
  pairWord (mulIntB (fstWord rW) (pairWord [false] d2))
    (pairWord (mulIntB (fstWord iW) (pairWord [false] d1)) (mulNatB d1 d2))

/-- Decode `GaussTriW` to `GaussRat`. -/
def decodeGaussTriW (w : Word) : GaussRat :=
  let denQ : ℚ := (decodeNatB (sndWord (sndWord w)) : ℚ)
  ⟨(decodeIntB (fstWord w) : ℚ) / denQ,
   (decodeIntB (fstWord (sndWord w)) : ℚ) / denQ⟩

/-- Canonical `GaussTriW` for `0` and `1`. -/
def gaussTriZeroW : Word := pairWord (encodeIntB 0) (pairWord (encodeIntB 0) (encodeNatB 1))
/-- Canonical `GaussTriW` for `1`. -/
def gaussTriOneW : Word := pairWord (encodeIntB 1) (pairWord (encodeIntB 0) (encodeNatB 1))

/-- Common-denominator `GaussTriW` zero test. -/
def isZeroGaussTriW (w : Word) : Bool :=
  (sndWord (fstWord w)).isEmpty && (sndWord (fstWord (sndWord w))).isEmpty

/-- Common-denominator `GaussTriW` negation. -/
def negGaussTriW (w : Word) : Word :=
  pairWord (negIntB (fstWord w)) (pairWord (negIntB (fstWord (sndWord w))) (sndWord (sndWord w)))

/-- Common-denominator `GaussTriW` complex conjugation. -/
def conjGaussTriW (w : Word) : Word :=
  pairWord (fstWord w) (pairWord (negIntB (fstWord (sndWord w))) (sndWord (sndWord w)))

/-- Common-denominator `GaussTriW` addition. -/
def addGaussTriW (a b : Word) : Word :=
  let dA := pairWord [false] (sndWord (sndWord a))
  let dB := pairWord [false] (sndWord (sndWord b))
  let re := addIntB (mulIntB (fstWord a) dB) (mulIntB (fstWord b) dA)
  let im := addIntB (mulIntB (fstWord (sndWord a)) dB) (mulIntB (fstWord (sndWord b)) dA)
  let den := mulNatB (sndWord (sndWord a)) (sndWord (sndWord b))
  pairWord re (pairWord im den)

/-- Common-denominator `GaussTriW` multiplication `(ac - bd, ad + bc, DE)`. -/
def mulGaussTriW (a b : Word) : Word :=
  let aRe := fstWord a
  let aIm := fstWord (sndWord a)
  let bRe := fstWord b
  let bIm := fstWord (sndWord b)
  let re := subIntB (mulIntB aRe bRe) (mulIntB aIm bIm)
  let im := addIntB (mulIntB aRe bIm) (mulIntB aIm bRe)
  let den := mulNatB (sndWord (sndWord a)) (sndWord (sndWord b))
  pairWord re (pairWord im den)

/-- Magnitude bit-length of a `GaussTriW` triple. -/
def gaussTriBitLen (w : Word) : Nat :=
  max (sndWord (fstWord w)).length
    (max (sndWord (fstWord (sndWord w))).length (sndWord (sndWord w)).length)

/-- Word-length upper bound `w.length ≤ 5 * gaussTriBitLen w + 15` for canonical `GaussTriW`. -/
theorem isCanonGaussTriW_length_le {w : Word} (hw : isCanonGaussTriW w = true) :
    w.length ≤ 5 * gaussTriBitLen w + 15 := by
  dsimp only [isCanonGaussTriW] at hw
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨⟨⟨hu_w, hu_s⟩, hi_re⟩, hi_im⟩, _⟩, _⟩
  have hintLen : ∀ z, isCanonIntB z = true → z.length = (sndWord z).length + 3 := fun z hz => by
    dsimp only [isCanonIntB] at hz
    simp only [Bool.and_eq_true] at hz
    have hpu := sa_pairWord_fst_snd_eq hz.1.1
    have hsig := hz.2
    have hsl : (fstWord z).length = 1 := by
      split_ifs at hsig
      · rw [beq_iff_eq] at hsig; rw [hsig]; rfl
      · simp only [Bool.or_eq_true, beq_iff_eq] at hsig
        rcases hsig with h | h <;> simp [h]
    conv_lhs => rw [← hpu, pairWord_length, hsl]
    ring
  have hre := hintLen (fstWord w) hi_re
  have him := hintLen (fstWord (sndWord w)) hi_im
  have hps := sa_pairWord_fst_snd_eq hu_s
  have hpw := sa_pairWord_fst_snd_eq hu_w
  have hsl : (sndWord w).length =
      2 * (fstWord (sndWord w)).length + (sndWord (sndWord w)).length + 1 := by
    conv_lhs => rw [← hps, pairWord_length]
  conv_lhs => rw [← hpw, pairWord_length, hsl, hre, him]
  dsimp only [gaussTriBitLen]
  omega

/-- Positive denominator lemma for `isCanonGaussTriW`. -/
theorem decodeGaussTriW_den_pos {w : Word} (hw : isCanonGaussTriW w = true) :
    0 < decodeNatB (sndWord (sndWord w)) := by
  dsimp only [isCanonGaussTriW] at hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  have hc := hw.1.2
  have hne : sndWord (sndWord w) ≠ [] := List.isEmpty_eq_false_iff.mp hw.2
  by_contra h0
  have hz : decodeNatB (sndWord (sndWord w)) = 0 := by omega
  have heq := eq_of_isCanonNatB_decode_eq hc (isCanonNatB_encodeNatB 0)
    (hz.trans (decodeNatB_encodeNatB 0).symm)
  exact hne (by simpa [encodeNatB] using heq)

/-- Exact zero, one, and zero-test specs for `GaussTriW`. -/
theorem gaussTri_consts_and_zero_spec :
    isCanonGaussTriW gaussTriZeroW = true ∧ decodeGaussTriW gaussTriZeroW = 0 ∧
    gaussTriBitLen gaussTriZeroW ≤ 5 ∧
    isCanonGaussTriW gaussTriOneW = true ∧ decodeGaussTriW gaussTriOneW = 1 ∧
    gaussTriBitLen gaussTriOneW ≤ 5 ∧
    (∀ {w : Word}, isCanonGaussTriW w = true → (isZeroGaussTriW w = true ↔ decodeGaussTriW w = 0)) := by
  have hne1 : (!(encodeNatB 1).isEmpty) = true := by
    cases he : (encodeNatB 1).isEmpty
    · rfl
    · exfalso
      have h0 : decodeNatB (encodeNatB 1) = 0 := by rw [List.isEmpty_iff.mp he]; rfl
      rw [decodeNatB_encodeNatB] at h0; cases h0
  have hc0 : isCanonGaussTriW gaussTriZeroW = true := by
    dsimp only [isCanonGaussTriW, gaussTriZeroW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      (encodeIntB_spec 0).1, isCanonNatB_encodeNatB, hne1, Bool.and_self]
  have hd0 : decodeGaussTriW gaussTriZeroW = 0 := by
    ext <;> simp [decodeGaussTriW, gaussTriZeroW, (encodeIntB_spec 0).2, decodeNatB_encodeNatB]
  have hbitBd : ∀ z : Int, z.natAbs ≤ 1 →
      gaussTriBitLen (pairWord (encodeIntB z) (pairWord (encodeIntB 0) (encodeNatB 1))) ≤ 5 := by
    intro z hz
    have h1 := le_trans (sndWord_length_le (encodeIntB z)) (encodeIntB_length_le_log2 z)
    have h2 := le_trans (sndWord_length_le (encodeIntB 0)) (encodeIntB_length_le_log2 0)
    have h3 := encodeNatB_length_le_log2 1
    have hlz : Nat.log2 z.natAbs = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with h | h <;> (rw [h]; decide)
    have hl0 : Nat.log2 (0 : Int).natAbs = 0 := by decide
    have hl1 : Nat.log2 1 = 0 := by decide
    dsimp only [gaussTriBitLen]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    omega
  have hb0 : gaussTriBitLen gaussTriZeroW ≤ 5 := hbitBd 0 (by decide)
  have hc1 : isCanonGaussTriW gaussTriOneW = true := by
    dsimp only [isCanonGaussTriW, gaussTriOneW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      (encodeIntB_spec 1).1, (encodeIntB_spec 0).1, isCanonNatB_encodeNatB, hne1, Bool.and_self]
  have hd1 : decodeGaussTriW gaussTriOneW = 1 := by
    ext <;> simp [decodeGaussTriW, gaussTriOneW, (encodeIntB_spec 1).2, (encodeIntB_spec 0).2,
      decodeNatB_encodeNatB]
  have hb1 : gaussTriBitLen gaussTriOneW ≤ 5 := hbitBd 1 (by decide)
  refine ⟨hc0, hd0, hb0, hc1, hd1, hb1, fun {w} hw => ?_⟩
  have hden_pos : (0 : ℚ) < (decodeNatB (sndWord (sndWord w)) : ℚ) := by
    exact_mod_cast decodeGaussTriW_den_pos hw
  have hcanon := hw
  dsimp only [isCanonGaussTriW] at hcanon
  simp only [Bool.and_eq_true] at hcanon
  have hint_zero : ∀ z : Word, isCanonIntB z = true →
      ((sndWord z).isEmpty = true ↔ decodeIntB z = 0) := fun z hz => by
    have hz_c := hz
    dsimp only [isCanonIntB] at hz_c
    simp only [Bool.and_eq_true] at hz_c
    constructor
    · intro hempty
      simp only [hempty, ↓reduceIte, beq_iff_eq] at hz_c
      have hnil : sndWord z = [] := by cases h : sndWord z <;> simp_all
      dsimp only [decodeIntB]; rw [hz_c.2, hnil]; rfl
    · intro hdz
      have hd_nat : decodeNatB (sndWord z) = 0 := by
        dsimp only [decodeIntB] at hdz
        cases hb : fstWord z == [true]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdz; exact_mod_cast hdz
        · simp only [hb, ↓reduceIte] at hdz; exact_mod_cast neg_eq_zero.mp hdz
      have heq := eq_of_isCanonNatB_decode_eq hz_c.1.2 (isCanonNatB_encodeNatB 0)
        (hd_nat.trans (decodeNatB_encodeNatB 0).symm)
      have hnil : sndWord z = [] := by simpa [encodeNatB] using heq
      rw [hnil]; rfl
  have hre_z := hint_zero (fstWord w) hcanon.1.1.1.2
  have him_z := hint_zero (fstWord (sndWord w)) hcanon.1.1.2
  dsimp only [isZeroGaussTriW, decodeGaussTriW]
  simp only [Bool.and_eq_true, hre_z, him_z, GaussRat.ext_iff]
  have hq0 : ∀ z : Int, (z : ℚ) / (decodeNatB (sndWord (sndWord w)) : ℚ) = 0 ↔ z = 0 := fun z => by
    rw [div_eq_zero_iff]
    constructor
    · rintro (hz | hd); exact_mod_cast hz; exact absurd hd (ne_of_gt hden_pos)
    · intro hz; left; exact_mod_cast hz
  exact ⟨fun ⟨a, b⟩ => ⟨(hq0 _).mpr a, (hq0 _).mpr b⟩,
    fun ⟨a, b⟩ => ⟨(hq0 _).mp a, (hq0 _).mp b⟩⟩

private theorem mulNatB_nonempty_of_pos {a b : Word}
    (ha : 0 < decodeNatB a) (hb : 0 < decodeNatB b) : (mulNatB a b).isEmpty = false := by
  have hm := mulNatB_spec a b
  cases he : (mulNatB a b).isEmpty
  · rfl
  · exfalso
    have hnil := List.isEmpty_iff.mp he
    have h0 : decodeNatB (mulNatB a b) = 0 := by rw [hnil]; rfl
    rw [hm.2.1] at h0
    have hp := Nat.mul_pos ha hb
    omega

/-- `toGaussTriW` specification on canonical `GaussRatB` inputs. -/
theorem toGaussTriW_spec {gW : Word} (hg : isCanonGaussRatB gW = true) :
    isCanonGaussTriW (toGaussTriW gW) = true ∧
    decodeGaussTriW (toGaussTriW gW) = decodeGaussRatB gW ∧
    gaussTriBitLen (toGaussTriW gW) ≤ 2 * gaussRatMagBitLen gW := by
  dsimp only [isCanonGaussRatB] at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨_, hr⟩, hi⟩
  have hd1 := decodeRatB_den_pos hr
  have hd2 := decodeRatB_den_pos hi
  have hm := mulNatB_spec (sndWord (fstWord gW)) (sndWord (sndWord gW))
  have hne := mulNatB_nonempty_of_pos hd1 hd2
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [isCanonGaussTriW, toGaussTriW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      mulIntB_eq, (encodeIntB_spec _).1, hm.1, hne, Bool.not_false, Bool.and_self]
  · ext
    · dsimp only [decodeGaussTriW, decodeGaussRatB, toGaussTriW, decodeRatB]
      simp only [fstWord_pairWord, sndWord_pairWord, mulIntB_eq, (encodeIntB_spec _).2, hm.2.1]
      have hda : decodeIntB (pairWord [false] (sndWord (sndWord gW))) =
          (decodeNatB (sndWord (sndWord gW)) : Int) := by
        simp [decodeIntB, fstWord_pairWord, sndWord_pairWord]
      rw [hda]
      have hd1q : (decodeNatB (sndWord (fstWord gW)) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd1
      have hd2q : (decodeNatB (sndWord (sndWord gW)) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd2
      push_cast; field_simp [hd1q, hd2q]
    · dsimp only [decodeGaussTriW, decodeGaussRatB, toGaussTriW, decodeRatB]
      simp only [fstWord_pairWord, sndWord_pairWord, mulIntB_eq, (encodeIntB_spec _).2, hm.2.1]
      have hda : decodeIntB (pairWord [false] (sndWord (fstWord gW))) =
          (decodeNatB (sndWord (fstWord gW)) : Int) := by
        simp [decodeIntB, fstWord_pairWord, sndWord_pairWord]
      rw [hda]
      have hd1q : (decodeNatB (sndWord (fstWord gW)) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd1
      have hd2q : (decodeNatB (sndWord (sndWord gW)) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd2
      push_cast; field_simp [hd1q, hd2q]
  · dsimp only [gaussTriBitLen, toGaussTriW, gaussRatMagBitLen, ratMagBitLen]
    simp only [fstWord_pairWord, sndWord_pairWord]
    have h1 := mulIntB_sndWord_length_le (fstWord (fstWord gW)) (pairWord [false] (sndWord (sndWord gW)))
    have h2 := mulIntB_sndWord_length_le (fstWord (sndWord gW)) (pairWord [false] (sndWord (fstWord gW)))
    have h3 := mulNatB_length_le_add (sndWord (fstWord gW)) (sndWord (sndWord gW))
    simp only [sndWord_pairWord] at h1 h2
    omega

/-- Negation, conjugation, addition, and multiplication specs & additive bit-length bounds on
`GaussTriW`. -/
theorem gaussTri_ops_spec {a b : Word} (ha : isCanonGaussTriW a = true) (hb : isCanonGaussTriW b = true) :
    (isCanonGaussTriW (negGaussTriW a) = true ∧ decodeGaussTriW (negGaussTriW a) = -decodeGaussTriW a ∧
      gaussTriBitLen (negGaussTriW a) ≤ gaussTriBitLen a) ∧
    (isCanonGaussTriW (conjGaussTriW a) = true ∧
      decodeGaussTriW (conjGaussTriW a) = GaussRat.conj (decodeGaussTriW a) ∧
      gaussTriBitLen (conjGaussTriW a) ≤ gaussTriBitLen a) ∧
    (isCanonGaussTriW (addGaussTriW a b) = true ∧
      decodeGaussTriW (addGaussTriW a b) = decodeGaussTriW a + decodeGaussTriW b ∧
      gaussTriBitLen (addGaussTriW a b) ≤ gaussTriBitLen a + gaussTriBitLen b + 1) ∧
    (isCanonGaussTriW (mulGaussTriW a b) = true ∧
      decodeGaussTriW (mulGaussTriW a b) = decodeGaussTriW a * decodeGaussTriW b ∧
      gaussTriBitLen (mulGaussTriW a b) ≤ gaussTriBitLen a + gaussTriBitLen b + 1) := by
  have ha_c := ha; dsimp only [isCanonGaussTriW] at ha_c; simp only [Bool.and_eq_true] at ha_c
  have hda := decodeGaussTriW_den_pos ha; have hdb := decodeGaussTriW_den_pos hb
  have hm := mulNatB_spec (sndWord (sndWord a)) (sndWord (sndWord b))
  have hne := mulNatB_nonempty_of_pos hda hdb
  have hdaq : (decodeNatB (sndWord (sndWord a)) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hda
  have hdbq : (decodeNatB (sndWord (sndWord b)) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdb
  have haddInt : ∀ x y : Word, (sndWord (addIntB x y)).length ≤ max (sndWord x).length (sndWord y).length + 1 := by
    intro x y; dsimp only [addIntB]; split_ifs with hs hlt
    · exact le_trans (mkIntB_sndWord_length_le _ _) (addNatB_spec _ _).2.2
    · have := (subNatB_spec (Nat.le_of_lt ((ltNatB_iff (sndWord x) (sndWord y)).mp hlt))).2.2
      have := mkIntB_sndWord_length_le (fstWord y == [true]) (subNatB (sndWord y) (sndWord x)); omega
    · have hge : decodeNatB (sndWord y) ≤ decodeNatB (sndWord x) := by
        by_contra; exact hlt ((ltNatB_iff (sndWord x) (sndWord y)).mpr (by omega))
      have := (subNatB_spec hge).2.2
      have := mkIntB_sndWord_length_le (fstWord x == [true]) (subNatB (sndWord x) (sndWord y)); omega
  have hsubInt : ∀ x y : Word, (sndWord (subIntB x y)).length ≤ max (sndWord x).length (sndWord y).length + 1 := by
    intro x y; exact le_trans (haddInt x (negIntB y)) (Nat.add_le_add_right
      (max_le_max_left _ (mkIntB_sndWord_length_le _ _)) 1)
  have hda1 : decodeIntB (pairWord [false] (sndWord (sndWord a))) = (decodeNatB (sndWord (sndWord a)) : Int) := by
    simp [decodeIntB, fstWord_pairWord, sndWord_pairWord]
  have hda2 : decodeIntB (pairWord [false] (sndWord (sndWord b))) = (decodeNatB (sndWord (sndWord b)) : Int) := by
    simp [decodeIntB, fstWord_pairWord, sndWord_pairWord]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp only [isCanonGaussTriW, negGaussTriW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      negIntB_eq, (encodeIntB_spec _).1, ha_c.1.2, ha_c.2, Bool.and_self]
  · ext <;> simp [decodeGaussTriW, negGaussTriW, negIntB_eq, (encodeIntB_spec _).2, neg_div]
  · dsimp only [gaussTriBitLen, negGaussTriW, negIntB]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    have h1 := mkIntB_sndWord_length_le (!(fstWord (fstWord a) == [true])) (sndWord (fstWord a))
    have h2 := mkIntB_sndWord_length_le (!(fstWord (fstWord (sndWord a)) == [true])) (sndWord (fstWord (sndWord a)))
    omega
  · dsimp only [isCanonGaussTriW, conjGaussTriW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      ha_c.1.1.1.2, negIntB_eq, (encodeIntB_spec _).1, ha_c.1.2, ha_c.2, Bool.and_self]
  · ext <;> simp [decodeGaussTriW, conjGaussTriW, negIntB_eq, (encodeIntB_spec _).2, GaussRat.conj, neg_div]
  · dsimp only [gaussTriBitLen, conjGaussTriW, negIntB]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    have h2 := mkIntB_sndWord_length_le (!(fstWord (fstWord (sndWord a)) == [true])) (sndWord (fstWord (sndWord a)))
    omega
  · dsimp only [isCanonGaussTriW, addGaussTriW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      addIntB_eq, (encodeIntB_spec _).1, hm.1, hne, Bool.not_false, Bool.and_self]
  · ext
    · change _ = (decodeGaussTriW a).re + (decodeGaussTriW b).re
      dsimp only [decodeGaussTriW, addGaussTriW]
      simp only [fstWord_pairWord, sndWord_pairWord, addIntB_eq, (encodeIntB_spec _).2, mulIntB_eq, hm.2.1, hda1,
        hda2]; push_cast; field_simp [hdaq, hdbq]
    · change _ = (decodeGaussTriW a).im + (decodeGaussTriW b).im
      dsimp only [decodeGaussTriW, addGaussTriW]
      simp only [fstWord_pairWord, sndWord_pairWord, addIntB_eq, (encodeIntB_spec _).2, mulIntB_eq, hm.2.1, hda1,
        hda2]; push_cast; field_simp [hdaq, hdbq]
  · dsimp only [gaussTriBitLen, addGaussTriW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    have h1 := mulIntB_sndWord_length_le (fstWord a) (pairWord [false] (sndWord (sndWord b)))
    have h2 := mulIntB_sndWord_length_le (fstWord b) (pairWord [false] (sndWord (sndWord a)))
    have h3 := mulIntB_sndWord_length_le (fstWord (sndWord a)) (pairWord [false] (sndWord (sndWord b)))
    have h4 := mulIntB_sndWord_length_le (fstWord (sndWord b)) (pairWord [false] (sndWord (sndWord a)))
    simp only [sndWord_pairWord] at h1 h2 h3 h4
    have ha1 := haddInt (mulIntB (fstWord a) (pairWord [false] (sndWord (sndWord b))))
      (mulIntB (fstWord b) (pairWord [false] (sndWord (sndWord a))))
    have ha2 := haddInt (mulIntB (fstWord (sndWord a)) (pairWord [false] (sndWord (sndWord b))))
      (mulIntB (fstWord (sndWord b)) (pairWord [false] (sndWord (sndWord a))))
    have hd := mulNatB_length_le_add (sndWord (sndWord a)) (sndWord (sndWord b)); omega
  · dsimp only [isCanonGaussTriW, mulGaussTriW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      subIntB_eq, addIntB_eq, (encodeIntB_spec _).1, hm.1, hne, Bool.not_false, Bool.and_self]
  · ext
    · change _ = (decodeGaussTriW a).re * (decodeGaussTriW b).re - (decodeGaussTriW a).im * (decodeGaussTriW b).im
      dsimp only [decodeGaussTriW, mulGaussTriW]
      simp only [fstWord_pairWord, sndWord_pairWord, subIntB_eq, (encodeIntB_spec _).2, mulIntB_eq, hm.2.1]
      push_cast; field_simp [hdaq, hdbq]
    · change _ = (decodeGaussTriW a).re * (decodeGaussTriW b).im + (decodeGaussTriW a).im * (decodeGaussTriW b).re
      dsimp only [decodeGaussTriW, mulGaussTriW]
      simp only [fstWord_pairWord, sndWord_pairWord, addIntB_eq, (encodeIntB_spec _).2, mulIntB_eq, hm.2.1]
      push_cast; field_simp [hdaq, hdbq]
  · dsimp only [gaussTriBitLen, mulGaussTriW]
    rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    have h1 := mulIntB_sndWord_length_le (fstWord a) (fstWord b)
    have h2 := mulIntB_sndWord_length_le (fstWord (sndWord a)) (fstWord (sndWord b))
    have h3 := mulIntB_sndWord_length_le (fstWord a) (fstWord (sndWord b))
    have h4 := mulIntB_sndWord_length_le (fstWord (sndWord a)) (fstWord b)
    have hs1 := hsubInt (mulIntB (fstWord a) (fstWord b)) (mulIntB (fstWord (sndWord a)) (fstWord (sndWord b)))
    have ha2 := haddInt (mulIntB (fstWord a) (fstWord (sndWord b))) (mulIntB (fstWord (sndWord a)) (fstWord b))
    have hd := mulNatB_length_le_add (sndWord (sndWord a)) (sndWord (sndWord b)); omega

/-- `CorePolyTimeFn` closures for `GaussTriW` operations. -/
theorem core_toGaussTriW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => toGaussTriW (f u)) := by
  have hr := core_fst_of hf
  have hi := core_snd_of hf
  have hd1 := core_snd_of hr
  have hd2 := core_snd_of hi
  exact core_pair (core_mulIntB_of (core_fst_of hr) (core_pair (core_const [false]) hd2))
    (core_pair (core_mulIntB_of (core_fst_of hi) (core_pair (core_const [false]) hd1))
      (core_mulNatB_of hd1 hd2))

/-- `CorePolyTimeFn` closure for `conjGaussTriW`. -/
theorem core_conjGaussTriW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => conjGaussTriW (f u)) :=
  core_pair (core_fst_of hf) (core_pair (core_negIntB_of (core_fst_of (core_snd_of hf)))
    (core_snd_of (core_snd_of hf)))

/-- `CorePolyTimeFn` closure for `negGaussTriW`. -/
theorem core_negGaussTriW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => negGaussTriW (f u)) :=
  core_pair (core_negIntB_of (core_fst_of hf))
    (core_pair (core_negIntB_of (core_fst_of (core_snd_of hf))) (core_snd_of (core_snd_of hf)))

/-- `CorePolyTimeFn` closure for `addGaussTriW`. -/
theorem core_addGaussTriW_of {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => addGaussTriW (fa u) (fb u)) := by
  have hdA := core_pair (core_const [false]) (core_snd_of (core_snd_of ha))
  have hdB := core_pair (core_const [false]) (core_snd_of (core_snd_of hb))
  have hre := core_addIntB_of (core_mulIntB_of (core_fst_of ha) hdB) (core_mulIntB_of (core_fst_of hb) hdA)
  have him := core_addIntB_of (core_mulIntB_of (core_fst_of (core_snd_of ha)) hdB)
    (core_mulIntB_of (core_fst_of (core_snd_of hb)) hdA)
  exact core_pair hre (core_pair him (core_mulNatB_of (core_snd_of (core_snd_of ha))
    (core_snd_of (core_snd_of hb))))

/-- `CorePolyTimeFn` closure for `mulGaussTriW`. -/
theorem core_mulGaussTriW_of {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun u => mulGaussTriW (fa u) (fb u)) := by
  have haRe := core_fst_of ha
  have haIm := core_fst_of (core_snd_of ha)
  have hbRe := core_fst_of hb
  have hbIm := core_fst_of (core_snd_of hb)
  have hre := core_subIntB_of (core_mulIntB_of haRe hbRe) (core_mulIntB_of haIm hbIm)
  have him := core_addIntB_of (core_mulIntB_of haRe hbIm) (core_mulIntB_of haIm hbRe)
  exact core_pair hre (core_pair him (core_mulNatB_of (core_snd_of (core_snd_of ha))
    (core_snd_of (core_snd_of hb))))

/-- `CorePolyTimeFn` closure for `isZeroGaussTriW`. -/
theorem core_isZeroGaussTriW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isZeroGaussTriW (f u)]) :=
  (core_andW (core_isNil_of (core_snd_of (core_fst_of hf)))
    (core_isNil_of (core_snd_of (core_fst_of (core_snd_of hf))))).of_eq fun _ => rfl

/-! ### 1C. Public `modNatB` / `modPowNatB` & `ZMod p` Field Operations -/

private theorem decodeNatB_append_singleton (xs : Word) (b : Bool) :
    decodeNatB (xs ++ [b]) = decodeNatB xs + 2 ^ xs.length * (if b then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp only [List.cons_append, decodeNatB_cons, ih, List.length_cons, Nat.pow_succ]; ring

private theorem modStepW_spec {b r : Word} (hb : 0 < decodeNatB b)
    (hr : decodeNatB r < decodeNatB b) (bit : Bool) :
    isCanonNatB (modStepW b r bit) = true ∧
    decodeNatB (modStepW b r bit) = (2 * decodeNatB r + if bit then 1 else 0) % decodeNatB b ∧
    decodeNatB (modStepW b r bit) < decodeNatB b ∧ (modStepW b r bit).length ≤ b.length := by
  have hlt0 : ltNatB [] b = true := (ltNatB_iff _ _).mpr (by simpa [decodeNatB] using hb)
  have htr := trimZerosW_spec (bit :: r)
  have hd2 : decodeNatB (trimZerosW (bit :: r)) = 2 * decodeNatB r + if bit then 1 else 0 := by
    rw [htr.2.1, decodeNatB_cons]
  simp only [modStepW, hlt0, ↓reduceIte]
  by_cases hlt : ltNatB (trimZerosW (bit :: r)) b = true
  · have hlt' : decodeNatB (trimZerosW (bit :: r)) < decodeNatB b := (ltNatB_iff _ _).mp hlt
    simp only [hlt, ↓reduceIte]
    exact ⟨htr.1, by rw [hd2, Nat.mod_eq_of_lt (hd2 ▸ hlt')], hlt',
      isCanonNatB_length_le_of_lt _ _ htr.1 (lt_trans hlt' (decodeNatB_lt_two_pow b))⟩
  · have hge : decodeNatB b ≤ decodeNatB (trimZerosW (bit :: r)) := by
      have := mt (ltNatB_iff _ _).mpr (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hlt)); omega
    have hsub := subNatB_spec hge
    have hltSub : decodeNatB (subNatB (trimZerosW (bit :: r)) b) < decodeNatB b := by
      rw [hsub.2.1, hd2]; cases bit <;> simp <;> omega
    have hmod : (2 * decodeNatB r + if bit then 1 else 0) % decodeNatB b =
        decodeNatB (trimZerosW (bit :: r)) - decodeNatB b := by
      rw [← hd2, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by rw [hd2]; cases bit <;> simp <;> omega)]
    simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hsub.1, by rw [hsub.2.1, hmod], hltSub,
      isCanonNatB_length_le_of_lt _ _ hsub.1 (lt_trans hltSub (decodeNatB_lt_two_pow b))⟩

/-- Public canonical, value, and length specification for `modNatB`. -/
theorem modNatB_spec (a b : Word) :
    isCanonNatB (modNatB a b) = true ∧ (modNatB a b).length ≤ b.length ∧
    (0 < decodeNatB b → decodeNatB (modNatB a b) = decodeNatB a % decodeNatB b ∧
      decodeNatB (modNatB a b) < decodeNatB b) := by
  by_cases hb : 0 < decodeNatB b
  · have hgen : ∀ (xs r : Word), isCanonNatB r = true → decodeNatB r < decodeNatB b →
        isCanonNatB (xs.foldl (modStepW b) r) = true ∧
        decodeNatB (xs.foldl (modStepW b) r) =
          (decodeNatB r * 2 ^ xs.length + decodeNatB xs.reverse) % decodeNatB b ∧
        decodeNatB (xs.foldl (modStepW b) r) < decodeNatB b := by
      intro xs; induction xs with
      | nil => intro r hc hr; simp [hc, decodeNatB_nil, Nat.mod_eq_of_lt hr, hr]
      | cons bit tl ih =>
        intro r _ hr; have hs := modStepW_spec hb hr bit
        obtain ⟨hc', hd', hlt'⟩ := ih (modStepW b r bit) hs.1 hs.2.2.1
        refine ⟨hc', ?_, hlt'⟩
        rw [List.foldl_cons, hd', hs.2.1, List.reverse_cons, decodeNatB_append_singleton,
          List.length_reverse, List.length_cons, pow_succ]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]; congr 1; ring
    obtain ⟨hc, hd, hlt⟩ := hgen a.reverse [] rfl (by simpa [decodeNatB] using hb)
    simp only [decodeNatB_nil, Nat.zero_mul, Nat.zero_add, List.reverse_reverse] at hc hd hlt
    exact ⟨hc, isCanonNatB_length_le_of_lt _ _ hc (lt_trans hlt (decodeNatB_lt_two_pow b)),
      fun _ => ⟨hd, hlt⟩⟩
  · have hlt0 : ltNatB [] b = false := Bool.eq_false_iff.mpr fun h =>
      hb (by simpa [decodeNatB] using (ltNatB_iff _ _).mp h)
    have hnil : ∀ xs : Word, xs.foldl (modStepW b) [] = [] := by
      intro xs; induction xs with
      | nil => rfl | cons bit tl ih => simp [List.foldl_cons, modStepW, hlt0, ih]
    simp [modNatB, hnil, isCanonNatB, hb]

/-- Public `CorePolyTimeFn` closure for `modNatB`. -/
theorem core_modNatB_of {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun w => modNatB (fa w) (fb w)) := by
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hb
  have hbit := core_headBool_of core_fst; have hacc := core_fst_of core_snd
  have hbw := core_comp hb (core_snd_of core_snd)
  have hr2 := core_trimZerosW_of (core_ite hbit (core_consBit_of hacc true) (core_consBit_of hacc false))
  have hstep : CorePolyTimeFn (fun p =>
      modStepW (fb (sndWord (sndWord p))) (fstWord (sndWord p)) ((fstWord p).headD false)) :=
    (core_ite (core_ltNatB_of (core_const []) hbw)
      (core_ite (core_ltNatB_of hr2 hbw) hr2 (core_subNatB_of hr2 hbw)) (core_const [])).of_eq fun p => by
      dsimp only [modStepW]
      cases (fstWord p).headD false <;> cases ltNatB [] (fb (sndWord (sndWord p))) <;> simp [List.head?_cons]
  exact core_loopBits_bounded (stepFn := fun bit acc w => modStepW (fb w) acc bit)
    (core_revW_of ha) (core_const []) hstep
    (fun w acc => acc.length ≤ (fb w).length ∧
      (0 < decodeNatB (fb w) → isCanonNatB acc = true ∧ decodeNatB acc < decodeNatB (fb w))) Cb Db
    (fun w => ⟨Nat.zero_le _, fun h => ⟨rfl, by simpa [decodeNatB] using h⟩⟩)
    (fun w bit acc ⟨hlen, hinv⟩ => by
      refine ⟨le_trans hlen (hCb w), ?_⟩
      by_cases hb0 : 0 < decodeNatB (fb w)
      · have hs := modStepW_spec hb0 (hinv hb0).2 bit; exact ⟨hs.2.2.2, fun _ => ⟨hs.1, hs.2.2.1⟩⟩
      · have hlt0 : ltNatB [] (fb w) = false := Bool.eq_false_iff.mpr fun h =>
          hb0 (by simpa [decodeNatB] using (ltNatB_iff _ _).mp h)
        simp [modStepW, hlt0, hb0])

/-- Public specification for `modPowNatB`. -/
theorem modPowNatB_spec (a e m : Word) (hm : 1 < decodeNatB m) :
    isCanonNatB (modPowNatB a e m) = true ∧
    (modPowNatB a e m).length ≤ m.length ∧
    decodeNatB (modPowNatB a e m) = (decodeNatB a ^ decodeNatB e) % decodeNatB m := by
  have hm0 : 0 < decodeNatB m := by omega
  have hgen : ∀ (xs acc : Word), isCanonNatB acc = true → decodeNatB acc < decodeNatB m →
      isCanonNatB (xs.foldl (modPowStepW a m) acc) = true ∧
      decodeNatB (xs.foldl (modPowStepW a m) acc) =
        (decodeNatB acc ^ (2 ^ xs.length) * decodeNatB a ^ decodeNatB xs.reverse) % decodeNatB m ∧
      decodeNatB (xs.foldl (modPowStepW a m) acc) < decodeNatB m := by
    intro xs; induction xs with
    | nil => intro acc hc hlt; simp [hc, decodeNatB_nil, Nat.mod_eq_of_lt hlt, hlt]
    | cons bit tl ih =>
      intro acc _ _; have hsq := modNatB_spec (mulNatB acc acc) m
      have hsqD : decodeNatB (modNatB (mulNatB acc acc) m) =
          (decodeNatB acc * decodeNatB acc) % decodeNatB m := by
        rw [(hsq.2.2 hm0).1, (mulNatB_spec acc acc).2.1]
      have hnextC : isCanonNatB (modPowStepW a m acc bit) = true := by
        cases bit <;> simp [modPowStepW, hsq.1, (modNatB_spec _ m).1]
      have hnextLt : decodeNatB (modPowStepW a m acc bit) < decodeNatB m := by
        cases bit <;> simp [modPowStepW, (hsq.2.2 hm0).2, ((modNatB_spec _ m).2.2 hm0).2]
      have hnextD : decodeNatB (modPowStepW a m acc bit) =
          (decodeNatB acc ^ 2 * decodeNatB a ^ (if bit then 1 else 0)) % decodeNatB m := by
        cases bit
        · simp [modPowStepW, hsqD, sq]
        · dsimp only [modPowStepW]
          simp only [↓reduceIte, pow_one]
          rw [((modNatB_spec _ m).2.2 hm0).1, (mulNatB_spec _ a).2.1, hsqD,
            Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          ring_nf
      obtain ⟨hc', hd', hlt'⟩ := ih (modPowStepW a m acc bit) hnextC hnextLt
      refine ⟨hc', ?_, hlt'⟩
      rw [List.foldl_cons, hd', hnextD, List.reverse_cons, decodeNatB_append_singleton,
        List.length_reverse, List.length_cons]
      rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      congr 1; rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, pow_succ']
      cases bit <;> simp [Nat.add_comm]
  have h1 := modNatB_spec [true] m
  obtain ⟨hc, hd, hlt⟩ := hgen e.reverse (modNatB [true] m) h1.1 (h1.2.2 hm0).2
  have h1d : decodeNatB (modNatB [true] m) = 1 := by
    rw [(h1.2.2 hm0).1]; exact Nat.mod_eq_of_lt hm
  simp only [h1d, one_pow, one_mul, List.reverse_reverse] at hc hd hlt
  exact ⟨hc, isCanonNatB_length_le_of_lt _ _ hc (lt_trans hlt (decodeNatB_lt_two_pow m)), hd⟩

/-- Public `CorePolyTimeFn` closure for `modPowNatB`. -/
theorem core_modPowNatB_of {fa fe fm : Word → Word}
    (ha : CorePolyTimeFn fa) (he : CorePolyTimeFn fe) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun w => modPowNatB (fa w) (fe w) (fm w)) := by
  obtain ⟨Cm, Dm, _, hCm⟩ := core_out_bound hm
  have hbit := core_headBool_of core_fst; have hacc := core_fst_of core_snd
  have hw := core_snd_of core_snd
  have hsq := core_modNatB_of (core_mulNatB_of hacc hacc) (core_comp hm hw)
  have hstep : CorePolyTimeFn (fun p =>
      modPowStepW (fa (sndWord (sndWord p))) (fm (sndWord (sndWord p)))
        (fstWord (sndWord p)) ((fstWord p).headD false)) :=
    (core_ite hbit (core_modNatB_of (core_mulNatB_of hsq (core_comp ha hw)) (core_comp hm hw)) hsq).of_eq
      fun p => by dsimp only [modPowStepW]; cases (fstWord p).headD false <;> rfl
  exact core_loopBits_bounded (stepFn := fun bit acc w => modPowStepW (fa w) (fm w) acc bit)
    (core_revW_of he) (core_modNatB_of (core_const [true]) hm) hstep
    (fun w acc => acc.length ≤ (fm w).length) Cm Dm
    (fun w => (modNatB_spec [true] (fm w)).2.1)
    (fun w bit acc hlen => ⟨le_trans hlen (hCm w), by
      cases bit <;> simp [modPowStepW, (modNatB_spec _ (fm w)).2.1]⟩)

/-- Canonical `ZMod p` field element recognizer relative to modulus word `pW`. -/
def isCanonZModB (pW aW : Word) : Bool :=
  isCanonNatB aW && ltNatB aW pW

/-- Encode `x : ZMod p` into canonical LSB-first binary word `encodeNatB x.val`. -/
def encodeZModB (p : Nat) (x : ZMod p) : Word :=
  encodeNatB x.val

/-- Decode a binary word to `ZMod p`. -/
def decodeZModB (p : Nat) (aW : Word) : ZMod p :=
  (decodeNatB aW : ZMod p)

/-- Canonical `encodeZModB` predicates and round-trip. -/
theorem isCanonZModB_encodeZModB {p : Nat} (hp : 0 < p) (x : ZMod p) :
    isCanonZModB (encodeNatB p) (encodeZModB p x) = true := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  simp only [isCanonZModB, encodeZModB, Bool.and_eq_true, isCanonNatB_encodeNatB, ltNatB_iff,
    decodeNatB_encodeNatB, ZMod.val_lt, and_self]

/-- `decodeZModB p (encodeZModB p x) = x` when `0 < p`. -/
theorem decodeZModB_encodeZModB {p : Nat} (hp : 0 < p) (x : ZMod p) :
    decodeZModB p (encodeZModB p x) = x := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  simp [decodeZModB, encodeZModB, decodeNatB_encodeNatB]

/-- Every `isCanonZModB pW aW = true` word satisfies `aW.length ≤ pW.length`. -/
theorem isCanonZModB_length_le {pW aW : Word} (h : isCanonZModB pW aW = true) :
    aW.length ≤ pW.length := by
  dsimp only [isCanonZModB] at h
  simp only [Bool.and_eq_true, ltNatB_iff] at h
  exact isCanonNatB_length_le_of_lt aW pW.length h.1 (lt_trans h.2 (decodeNatB_lt_two_pow pW))

/-- `CorePolyTimeFn` closure for `isCanonZModB`. -/
theorem core_isCanonZModB_of {fP fA : Word → Word}
    (hp : CorePolyTimeFn fP) (ha : CorePolyTimeFn fA) :
    CorePolyTimeFn (fun u => [isCanonZModB (fP u) (fA u)]) :=
  (core_andW (core_isCanonNatB_of ha) (core_ltNatB_of ha hp)).of_eq fun _ => rfl

/-- Addition in `ZMod (decodeNatB pW)`. -/
def addZModB (pW aW bW : Word) : Word := modNatB (addNatB aW bW) pW

/-- Negation in `ZMod (decodeNatB pW)`. -/
def negZModB (pW aW : Word) : Word :=
  if aW.isEmpty then [] else if ltNatB aW pW then modNatB (subNatB pW aW) pW else []

/-- Subtraction in `ZMod (decodeNatB pW)`. -/
def subZModB (pW aW bW : Word) : Word := addZModB pW aW (negZModB pW bW)

/-- Multiplication in `ZMod (decodeNatB pW)`. -/
def mulZModB (pW aW bW : Word) : Word := modNatB (mulNatB aW bW) pW

/-- Field inverse in `ZMod (decodeNatB pW)` via Fermat `a ^ (p - 2) % p` (with `0⁻¹ = 0`). -/
def invZModB (pW aW : Word) : Word :=
  if aW.isEmpty then [] else modPowNatB aW (subNatB pW [false, true]) pW

/-- Exact field-operation and length specifications for `ZMod p` word arithmetic (`p.Prime`). -/
theorem zmod_word_ops_spec {p : Nat} (hp : Nat.Prime p) {pW aW bW : Word}
    (_hpW : isCanonNatB pW = true) (hpD : decodeNatB pW = p)
    (ha : isCanonZModB pW aW = true) (hb : isCanonZModB pW bW = true) :
    (isCanonZModB pW (addZModB pW aW bW) = true ∧ (addZModB pW aW bW).length ≤ pW.length ∧
      decodeZModB p (addZModB pW aW bW) = decodeZModB p aW + decodeZModB p bW) ∧
    (isCanonZModB pW (negZModB pW aW) = true ∧ (negZModB pW aW).length ≤ pW.length ∧
      decodeZModB p (negZModB pW aW) = -decodeZModB p aW) ∧
    (isCanonZModB pW (subZModB pW aW bW) = true ∧ (subZModB pW aW bW).length ≤ pW.length ∧
      decodeZModB p (subZModB pW aW bW) = decodeZModB p aW - decodeZModB p bW) ∧
    (isCanonZModB pW (mulZModB pW aW bW) = true ∧ (mulZModB pW aW bW).length ≤ pW.length ∧
      decodeZModB p (mulZModB pW aW bW) = decodeZModB p aW * decodeZModB p bW) ∧
    (isCanonZModB pW (invZModB pW aW) = true ∧ (invZModB pW aW).length ≤ pW.length ∧
      decodeZModB p (invZModB pW aW) = (decodeZModB p aW)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < decodeNatB pW := by rw [hpD]; exact hp.one_lt
  have hp0 : 0 < decodeNatB pW := by omega
  have hadd := modNatB_spec (addNatB aW bW) pW
  have hmul := modNatB_spec (mulNatB aW bW) pW
  have hneg : ∀ xW : Word, isCanonZModB pW xW = true →
      isCanonZModB pW (negZModB pW xW) = true ∧ (negZModB pW xW).length ≤ pW.length ∧
        decodeZModB p (negZModB pW xW) = -decodeZModB p xW := fun xW hx => by
    have hx_lt : decodeNatB xW < p := by
      dsimp only [isCanonZModB] at hx; simp only [Bool.and_eq_true, ltNatB_iff] at hx
      rw [← hpD]; exact hx.2
    dsimp only [negZModB]
    cases he : xW.isEmpty
    · have hlt : ltNatB xW pW = true := (ltNatB_iff _ _).mpr (by rw [hpD]; exact hx_lt)
      simp only [Bool.false_eq_true, hlt, ↓reduceIte]
      have hs := modNatB_spec (subNatB pW xW) pW
      have hsubD : decodeNatB (subNatB pW xW) = decodeNatB pW - decodeNatB xW :=
        (subNatB_spec (by rw [hpD]; exact le_of_lt hx_lt)).2.1
      refine ⟨by simp [isCanonZModB, hs.1, ltNatB_iff, (hs.2.2 hp0).2], hs.2.1, ?_⟩
      dsimp only [decodeZModB]
      rw [(hs.2.2 hp0).1, hsubD, hpD, ZMod.natCast_mod, Nat.cast_sub (le_of_lt hx_lt)]; simp
    · rw [List.isEmpty_iff.mp he]
      exact ⟨by simp [isCanonZModB, isCanonNatB, ltNatB_iff, hp0], by simp, by simp [decodeZModB]⟩
  have ha_neg := hneg aW ha; have hb_neg := hneg bW hb
  have hsub_all : isCanonZModB pW (subZModB pW aW bW) = true ∧ (subZModB pW aW bW).length ≤ pW.length ∧
      decodeZModB p (subZModB pW aW bW) = decodeZModB p aW - decodeZModB p bW := by
    have hadd_sub := modNatB_spec (addNatB aW (negZModB pW bW)) pW
    refine ⟨by simp [subZModB, addZModB, isCanonZModB, hadd_sub.1, ltNatB_iff, (hadd_sub.2.2 hp0).2],
      hadd_sub.2.1, ?_⟩
    dsimp only [decodeZModB, subZModB, addZModB]
    rw [(hadd_sub.2.2 hp0).1, (addNatB_spec _ _).2.1, hpD, ZMod.natCast_mod, Nat.cast_add]
    change (decodeNatB aW : ZMod p) + decodeZModB p (negZModB pW bW) = _
    rw [hb_neg.2.2, sub_eq_add_neg]; rfl
  have hinv_all : isCanonZModB pW (invZModB pW aW) = true ∧ (invZModB pW aW).length ≤ pW.length ∧
      decodeZModB p (invZModB pW aW) = (decodeZModB p aW)⁻¹ := by
    dsimp only [invZModB]
    cases he : aW.isEmpty
    · have hne : aW ≠ [] := List.isEmpty_eq_false_iff.mp he
      have ha_c : isCanonNatB aW = true := by
        dsimp only [isCanonZModB] at ha; simp only [Bool.and_eq_true] at ha; exact ha.1
      have ha_lt : decodeNatB aW < p := by
        dsimp only [isCanonZModB] at ha; simp only [Bool.and_eq_true, ltNatB_iff] at ha
        rw [← hpD]; exact ha.2
      have ha_pos : 0 < decodeNatB aW := by
        by_contra h0
        have heq := eq_of_isCanonNatB_decode_eq ha_c (isCanonNatB_encodeNatB 0)
          ((show decodeNatB aW = 0 by omega).trans (decodeNatB_encodeNatB 0).symm)
        exact hne (by simpa [encodeNatB] using heq)
      have h2_le : decodeNatB [false, true] ≤ decodeNatB pW := by
        rw [show decodeNatB [false, true] = 2 by decide, hpD]; exact hp.two_le
      have hpow := modPowNatB_spec aW (subNatB pW [false, true]) pW hp1
      have hsub2 : decodeNatB (subNatB pW [false, true]) = p - 2 := by
        rw [(subNatB_spec h2_le).2.1, hpD]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp only [isCanonZModB, hpow.1, Bool.true_and, ltNatB_iff, hpow.2.2]
                 exact Nat.mod_lt _ hp0, hpow.2.1, ?_⟩
      dsimp only [decodeZModB]; rw [hpow.2.2, hpD, hsub2, ZMod.natCast_mod, Nat.cast_pow]
      have ha_nz : (decodeNatB aW : ZMod p) ≠ 0 := fun h0 => by
        have := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff (decodeNatB aW) p).mp h0); omega
      have hmul_eq : (decodeNatB aW : ZMod p) * (decodeNatB aW : ZMod p) ^ (p - 2) = 1 := by
        nth_rw 1 [← pow_one (decodeNatB aW : ZMod p)]
        rw [← pow_add, show 1 + (p - 2) = p - 1 by have := hp.two_le; omega, ZMod.pow_card_sub_one_eq_one ha_nz]
      calc (decodeNatB aW : ZMod p) ^ (p - 2)
          = (decodeNatB aW : ZMod p)⁻¹ * ((decodeNatB aW : ZMod p) * (decodeNatB aW : ZMod p) ^ (p - 2)) := by
              rw [inv_mul_cancel_left₀ ha_nz]
        _ = (decodeNatB aW : ZMod p)⁻¹ := by rw [hmul_eq, mul_one]
    · rw [List.isEmpty_iff.mp he]; simp only [↓reduceIte]
      exact ⟨by simp [isCanonZModB, isCanonNatB, ltNatB_iff, hp0], by simp, by simp [decodeZModB]⟩
  refine ⟨⟨by simp [addZModB, isCanonZModB, hadd.1, ltNatB_iff, (hadd.2.2 hp0).2], hadd.2.1, ?_⟩,
    ha_neg, hsub_all, ⟨by simp [mulZModB, isCanonZModB, hmul.1, ltNatB_iff, (hmul.2.2 hp0).2], hmul.2.1, ?_⟩, hinv_all⟩
  · dsimp only [decodeZModB, addZModB]
    rw [(hadd.2.2 hp0).1, (addNatB_spec _ _).2.1, hpD, ZMod.natCast_mod, Nat.cast_add]
  · dsimp only [decodeZModB, mulZModB]
    rw [(hmul.2.2 hp0).1, (mulNatB_spec _ _).2.1, hpD, ZMod.natCast_mod, Nat.cast_mul]

/-- `CorePolyTimeFn` closures for `addZModB`, `negZModB`, `subZModB`, `mulZModB`, `invZModB`. -/
theorem core_addZModB_of {fP fA fB : Word → Word}
    (hp : CorePolyTimeFn fP) (ha : CorePolyTimeFn fA) (hb : CorePolyTimeFn fB) :
    CorePolyTimeFn (fun u => addZModB (fP u) (fA u) (fB u)) :=
  core_modNatB_of (core_addNatB_of ha hb) hp

/-- `CorePolyTimeFn` closure for `negZModB`. -/
theorem core_negZModB_of {fP fA : Word → Word}
    (hp : CorePolyTimeFn fP) (ha : CorePolyTimeFn fA) :
    CorePolyTimeFn (fun u => negZModB (fP u) (fA u)) :=
  (core_iteBool (core_isNil_of ha) (core_const [])
    (core_iteBool (core_ltNatB_of ha hp) (core_modNatB_of (core_subNatB_of hp ha) hp)
      (core_const []))).of_eq fun _ => rfl

/-- `CorePolyTimeFn` closure for `subZModB`. -/
theorem core_subZModB_of {fP fA fB : Word → Word}
    (hp : CorePolyTimeFn fP) (ha : CorePolyTimeFn fA) (hb : CorePolyTimeFn fB) :
    CorePolyTimeFn (fun u => subZModB (fP u) (fA u) (fB u)) :=
  core_addZModB_of hp ha (core_negZModB_of hp hb)

/-- `CorePolyTimeFn` closure for `mulZModB`. -/
theorem core_mulZModB_of {fP fA fB : Word → Word}
    (hp : CorePolyTimeFn fP) (ha : CorePolyTimeFn fA) (hb : CorePolyTimeFn fB) :
    CorePolyTimeFn (fun u => mulZModB (fP u) (fA u) (fB u)) :=
  core_modNatB_of (core_mulNatB_of ha hb) hp

/-- `CorePolyTimeFn` closure for `invZModB`. -/
theorem core_invZModB_of {fP fA : Word → Word}
    (hp : CorePolyTimeFn fP) (ha : CorePolyTimeFn fA) :
    CorePolyTimeFn (fun u => invZModB (fP u) (fA u)) :=
  (core_iteBool (core_isNil_of ha) (core_const [])
    (core_modPowNatB_of ha (core_subNatB_of hp (core_const [false, true])) hp)).of_eq fun _ => rfl

/-! ### 1D. Uniform FPT `StackBlock` Compiler (`2^{O(d)} * poly` & `2^{O(d log d)} * poly`) -/

/-- Number of leading `true` bits before the first `false` (or end of list). -/
def leadingOnes : Word → Nat
  | true :: tl => leadingOnes tl + 1
  | _ => 0

/-- For any `dU = List.replicate d true` and suffix `rest`, `leadingOnes (pairWord dU rest) = d`. -/
@[simp] theorem leadingOnes_pairWord_replicate (d : Nat) (rest : Word) :
    leadingOnes (pairWord (List.replicate d true) rest) = d := by
  have hgen : ∀ (m : Nat) (suf : Word),
      leadingOnes (List.replicate m true ++ false :: suf) = m := by
    intro m; induction m with
    | zero => intro suf; simp [leadingOnes]
    | succ m ih => intro suf; simp [List.replicate_succ, leadingOnes, ih]
  simpa [pairWord, PNP.SATCertificate.unary, List.append_assoc] using
    hgen d (List.replicate d true ++ rest)

/-- `leadingOnes w ≤ w.length`. -/
theorem leadingOnes_le_length : ∀ w : Word, leadingOnes w ≤ w.length
  | [] => Nat.zero_le _
  | false :: _ => Nat.zero_le _
  | true :: tl => Nat.succ_le_succ (leadingOnes_le_length tl)

/-- Copy leading `true` count `1^(leadingOnes src)` onto `rOut`, preserving `src` (`scr = tmp = []`). -/
def sbLeadingOnes (k : Nat) (src rOut scr tmp : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbCopyWord k src tmp scr)
    (sbSeq1 (.loop (sbIfPop tmp (sbRet 0) (sbRet 0) (sbSeq1 (.push rOut true) (sbRet 1))))
      (sbClear k tmp))

/-- `SB` specification for `sbLeadingOnes`. -/
theorem sb_leadingOnes {k : Nat} {src rOut scr tmp : Fin k}
    (_h12 : src ≠ rOut) (h13 : src ≠ scr) (h14 : src ≠ tmp)
    (_h23 : rOut ≠ scr) (h24 : rOut ≠ tmp) (h34 : scr ≠ tmp)
    (st : SBState k) (hOut : st rOut = []) (hScr : st scr = []) (hTmp : st tmp = []) :
    SB (sbLeadingOnes k src rOut scr tmp) st 0
      (sbUpd st rOut (List.replicate (leadingOnes (st src)) true))
      (15 * (st src).length + 20) := by
  have e1 := sb_copyWord h14 h13 h34.symm st hScr
  let s1 := sbUpd st tmp (st src ++ st tmp)
  have hloop : ∀ (w : Word) (sa : SBState k), sa tmp = w →
      ∃ st', SB (.loop (sbIfPop tmp (sbRet 0) (sbRet 0) (sbSeq1 (.push rOut true) (sbRet 1))))
        sa 0 st' (3 * w.length + 2) ∧
        st' rOut = List.replicate (leadingOnes w) true ++ sa rOut ∧
        (st' tmp).length ≤ w.length ∧
        (∀ r, r ≠ tmp → r ≠ rOut → st' r = sa r) := by
    intro w; induction w with
    | nil =>
        intro sa hw
        exact ⟨sa, sb_weaken (sb_loop_exit (sb_ifPop_empty hw (sb_ret (0 : Fin 2) sa))) (by omega),
          by simp [leadingOnes], by simp [hw], fun _ _ _ => rfl⟩
    | cons b tl ih =>
        intro sa hw
        cases b
        · let sb := sbUpd sa tmp tl
          exact ⟨sb, sb_weaken (sb_loop_exit (sb_ifPop_false hw (sb_ret (0 : Fin 2) sb))) (by simp),
            by simp [sb, h24, leadingOnes], by simp [sb], fun r hr1 _ => by simp [sb, hr1]⟩
        · let s'1 := sbUpd sa tmp tl
          let s'2 := sbUpd s'1 rOut (true :: s'1 rOut)
          obtain ⟨sf, hsf, hro, htl, hrest⟩ := ih s'2 (by simp [s'2, s'1, h24])
          refine ⟨sf, sb_weaken (sb_loop_step (sb_ifPop_true hw
              (sb_seq1 (sb_push rOut true s'1) (sb_ret (1 : Fin 2) s'2))) hsf) (by simp; omega), ?_, ?_, ?_⟩
          · rw [hro]
            simp only [s'2, s'1, sbUpd_ne _ h24, sbUpd_self, leadingOnes]
            rw [show (true :: sa rOut) = List.replicate 1 true ++ sa rOut from rfl,
              ← List.append_assoc, ← List.replicate_add]
          · exact le_trans htl (by simp)
          · intro r hr1 hr2; rw [hrest r hr1 hr2]; simp [s'2, s'1, hr1, hr2]
  obtain ⟨s2, e2, h2o, h2t, h2r⟩ := hloop (s1 tmp) s1 (by rfl)
  have e3 := sb_clear tmp s2
  have heq : sbUpd s2 tmp [] = sbUpd st rOut (List.replicate (leadingOnes (st src)) true) := by
    funext i
    by_cases it : i = tmp
    · rw [it, sbUpd_self, sbUpd_ne _ h24.symm, hTmp]
    · by_cases io : i = rOut
      · rw [io, sbUpd_ne _ h24, sbUpd_self, h2o]
        simp only [s1, sbUpd_self, sbUpd_ne _ h24, hTmp, hOut, List.append_nil]
      · rw [sbUpd_ne _ it, h2r i it io, sbUpd_ne _ io]
        simp only [s1, sbUpd_ne _ it]
  have hs1t : (s1 tmp).length = (st src).length := by simp [s1, hTmp]
  have hcomb := sb_seq1 e1 (sb_seq1 e2 e3)
  rw [heq] at hcomb
  refine sb_weaken hcomb ?_
  calc (7 * (st src).length + 5) + ((3 * (s1 tmp).length + 2) + (2 * (s2 tmp).length + 2))
      = 7 * (st src).length + 3 * (st src).length + 2 * (s2 tmp).length + 9 := by rw [hs1t]; ring
    _ ≤ 7 * (st src).length + 3 * (st src).length + 2 * (st src).length + 9 := by
        exact Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (h2t.trans_eq hs1t)) _) 9
    _ ≤ 15 * (st src).length + 20 := by omega

/-- Pop `rA` in pairs, pushing `|rA| / 2` `true`s onto `rHalf`. -/
def sbHalveUnary (k : Nat) (rA rHalf : Fin k) : StackBlock k 1 :=
  .loop (sbIfPop rA (sbRet 0) (sbRet 0)
    (sbIfPop rA (sbRet 0) (sbRet 0) (sbSeq1 (.push rHalf true) (sbRet 1))))

/-- `SB` specification for `sbHalveUnary`. -/
theorem sb_halveUnary {k : Nat} {rA rHalf : Fin k} (hne : rA ≠ rHalf)
    (n : Nat) (st : SBState k) (ha : st rA = List.replicate n true) :
    SB (sbHalveUnary k rA rHalf) st 0
      (sbUpd (sbUpd st rA []) rHalf (List.replicate (n / 2) true ++ st rHalf)) (2 * n + 4) := by
  induction n using Nat.strong_induction_on generalizing st with
  | _ n ih =>
      rcases n with _ | _ | m
      · have heq : sbUpd (sbUpd st rA []) rHalf (List.replicate 0 true ++ st rHalf) = st := by
          funext i; by_cases ihf : i = rHalf <;> by_cases ia : i = rA <;> simp [sbUpd, ihf, ia, ha, hne]
        rw [Nat.zero_div, heq]; exact sb_weaken (sb_loop_exit (sb_ifPop_empty ha (sb_ret (0 : Fin 2) st))) (by omega)
      · let s1 := sbUpd st rA []
        have ha1 : st rA = true :: [] := by simpa using ha
        have heq : sbUpd (sbUpd st rA []) rHalf (List.replicate (1 / 2) true ++ st rHalf) = s1 := by
          funext i; by_cases ihf : i = rHalf <;> by_cases ia : i = rA <;> simp [s1, sbUpd, ihf, ia, hne]
        rw [heq]; exact sb_weaken (sb_loop_exit (sb_ifPop_true ha1 (sb_ifPop_empty (by simp)
          (sb_ret (0 : Fin 2) s1)))) (by omega)
      · let s1 := sbUpd st rA (List.replicate (m + 1) true); let s2 := sbUpd s1 rA (List.replicate m true)
        let s3 := sbUpd s2 rHalf (true :: s2 rHalf)
        have ha1 : st rA = true :: List.replicate (m + 1) true := by simpa [List.replicate_succ] using ha
        have ha2 : s1 rA = true :: List.replicate m true := by simp [s1, List.replicate_succ]
        have hih := ih m (by omega) s3 (by simp [s3, s2, hne])
        have heq : sbUpd (sbUpd s3 rA []) rHalf (List.replicate (m / 2) true ++ s3 rHalf) =
            sbUpd (sbUpd st rA []) rHalf (List.replicate ((m + 2) / 2) true ++ st rHalf) := by
          funext i; by_cases ihf : i = rHalf
          · rw [ihf]; simp [s3, s2, s1, hne.symm]
            rw [show true :: st rHalf = List.replicate 1 true ++ st rHalf from rfl, ← List.append_assoc,
              ← List.replicate_add, show m / 2 + 1 = (m + 2) / 2 by omega]
          · by_cases ia : i = rA
            · rw [ia, sbUpd_ne _ hne, sbUpd_self, sbUpd_ne _ hne, sbUpd_self]
            · simp [s3, s2, s1, ihf, ia]
        rw [heq] at hih
        exact sb_weaken (sb_loop_step (sb_ifPop_true ha1 (sb_ifPop_true ha2
          (sb_seq1 (sb_push rHalf true s2) (sb_ret (1 : Fin 2) s3)))) hih) (by omega)

/-- Compute `1^(Nat.log2 |rA|)` onto `rLog`, consuming `rA` (`rHalf = rLog = []`). -/
def sbLog2Unary (k : Nat) (rA rHalf rLog : Fin k) : StackBlock k 1 :=
  .loop (sbIfPop rA (sbRet 0) (sbRet 0) (sbIfPop rA (sbRet 0) (sbRet 0)
    (sbSeq1 (.push rHalf true) (sbSeq1 (sbHalveUnary k rA rHalf)
      (sbSeq1 (.push rLog true) (sbSeq1 (sbRevInto k rHalf rA) (sbRet 1)))))))

/-- `SB` specification for `sbLog2Unary`. -/
theorem sb_log2Unary {k : Nat} {rA rHalf rLog : Fin k}
    (h12 : rA ≠ rHalf) (h13 : rA ≠ rLog) (h23 : rHalf ≠ rLog)
    (n : Nat) (st : SBState k) (ha : st rA = List.replicate n true) (hh : st rHalf = []) (hl : st rLog = []) :
    SB (sbLog2Unary k rA rHalf rLog) st 0
      (sbUpd (sbUpd st rA []) rLog (List.replicate (Nat.log2 n) true)) (24 * n + 32) := by
  have hgen : ∀ (m : Nat) (sa : SBState k), sa rA = List.replicate m true → sa rHalf = [] →
      SB (sbLog2Unary k rA rHalf rLog) sa 0
        (sbUpd (sbUpd sa rA []) rLog (List.replicate (Nat.log2 m) true ++ sa rLog)) (24 * m + 32) := by
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro sa ha hh; rcases m with _ | _ | r
        · have heq : sbUpd (sbUpd sa rA []) rLog (List.replicate (Nat.log2 0) true ++ sa rLog) = sa := by
            funext i; by_cases il : i = rLog <;> by_cases ia : i = rA <;> simp [sbUpd, il, ia, ha, h13]
          rw [heq]; exact sb_weaken (sb_loop_exit (sb_ifPop_empty ha (sb_ret (0 : Fin 2) sa))) (by omega)
        · have ha1 : sa rA = true :: [] := by simpa using ha
          have heq : sbUpd (sbUpd sa rA []) rLog (List.replicate (Nat.log2 1) true ++ sa rLog) = sbUpd sa rA [] := by
            funext i; rw [show Nat.log2 1 = 0 by decide]
            by_cases il : i = rLog <;> by_cases ia : i = rA <;> simp [sbUpd, il, ia, h13, h13.symm]
          rw [heq]; exact sb_weaken (sb_loop_exit (sb_ifPop_true ha1
            (sb_ifPop_empty (by simp) (sb_ret (0 : Fin 2) (sbUpd sa rA []))))) (by omega)
        · have ha1 : sa rA = true :: List.replicate (r + 1) true := by simpa [List.replicate_succ] using ha
          let s1 := sbUpd sa rA (List.replicate (r + 1) true)
          have ha2 : s1 rA = true :: List.replicate r true := by simp [s1, List.replicate_succ]
          let s2 := sbUpd s1 rA (List.replicate r true); let s3 := sbUpd s2 rHalf (true :: s2 rHalf)
          have eH := sb_halveUnary h12 r s3 (by simp [s3, s2, h12])
          let s4 := sbUpd (sbUpd s3 rA []) rHalf (List.replicate (r / 2) true ++ s3 rHalf)
          let s5 := sbUpd s4 rLog (true :: s4 rLog); have eR := sb_revInto h12.symm s5
          let s6 := sbUpd (sbUpd s5 rHalf []) rA ((s5 rHalf).reverse ++ s5 rA)
          have h5half : s5 rHalf = List.replicate ((r + 2) / 2) true := by
            simp only [s5, s4, s3, s2, s1, sbUpd_ne _ h23, sbUpd_self, sbUpd_ne _ h12.symm, hh]
            rw [show (true :: ([] : Word)) = List.replicate 1 true from rfl, ← List.replicate_add,
              show r / 2 + 1 = (r + 2) / 2 by omega]
          have h6a : s6 rA = List.replicate ((r + 2) / 2) true := by simp [s6, h5half, s5, s4, h13.symm, h12]
          have h6h : s6 rHalf = [] := by simp [s6, h12.symm]
          have hih := ih ((r + 2) / 2) (Nat.div_lt_self (by omega) (by decide)) s6 h6a h6h
          have hlog_eq : Nat.log2 (r + 2) = Nat.log2 ((r + 2) / 2) + 1 := by
            rw [Nat.log2_def]; simp [show 2 ≤ r + 2 by omega]
          have heq : sbUpd (sbUpd s6 rA []) rLog (List.replicate (Nat.log2 ((r + 2) / 2)) true ++ s6 rLog) =
              sbUpd (sbUpd sa rA []) rLog (List.replicate (Nat.log2 (r + 2)) true ++ sa rLog) := by
            funext i; by_cases il : i = rLog
            · rw [il, sbUpd_self, sbUpd_self]
              have hs6l : s6 rLog = true :: sa rLog := by simp [s6, s5, s4, s3, s2, s1, h13.symm, h23.symm]
              rw [hs6l, hlog_eq, show (true :: sa rLog) = List.replicate 1 true ++ sa rLog from rfl,
                ← List.append_assoc, ← List.replicate_add]
            · by_cases ia : i = rA
              · rw [ia, sbUpd_ne _ h13, sbUpd_self, sbUpd_ne _ h13, sbUpd_self]
              · by_cases ihf : i = rHalf
                · rw [ihf, sbUpd_ne _ h23, sbUpd_ne _ h12.symm, sbUpd_ne _ h23, sbUpd_ne _ h12.symm, h6h, hh]
                · simp [s6, s5, s4, s3, s2, s1, il, ia, ihf]
          rw [heq] at hih
          have hstep_sb := sb_loop_step (sb_ifPop_true ha1 (sb_ifPop_true ha2 (sb_seq1 (sb_push rHalf true s2)
            (sb_seq1 eH (sb_seq1 (sb_push rLog true s4) (sb_seq1 eR (sb_ret (1 : Fin 2) s6))))))) hih
          rw [show (s5 rHalf).length = (r + 2) / 2 by rw [h5half, List.length_replicate]] at hstep_sb
          have hdiv_le : 27 * ((r + 2) / 2) ≤ 14 * r + 27 := by omega
          exact sb_weaken hstep_sb (by omega)
  simpa [hl] using hgen n st ha hh

/-- Compute `1 ^ (2 ^ |rExp|)` on `rOut`, consuming `rExp` (`rOut = rTmp = rScr = []`). -/
def sbPow2OfUnary (k : Nat) (rExp rOut rTmp rScr : Fin k) : StackBlock k 1 :=
  sbSeq1 (.push rOut true) (.loop (sbIfPop rExp (sbRet 0) (sbRet 0)
    (sbSeq1 (sbCopyWord k rOut rTmp rScr) (sbSeq1 (sbRevInto k rTmp rOut) (sbRet 1)))))

/-- `SB` specification for `sbPow2OfUnary`. -/
theorem sb_pow2OfUnary {k : Nat} {rExp rOut rTmp rScr : Fin k}
    (h12 : rExp ≠ rOut) (h13 : rExp ≠ rTmp) (h14 : rExp ≠ rScr)
    (h23 : rOut ≠ rTmp) (h24 : rOut ≠ rScr) (h34 : rTmp ≠ rScr)
    (e : Nat) (st : SBState k) (he : st rExp = List.replicate e true)
    (ho : st rOut = []) (ht : st rTmp = []) (hs : st rScr = []) :
    SB (sbPow2OfUnary k rExp rOut rTmp rScr) st 0
      (sbUpd (sbUpd st rExp []) rOut (List.replicate (2 ^ e) true)) (26 * 2 ^ e) := by
  have hgen : ∀ (rem cur : Nat) (sa : SBState k),
      sa rExp = List.replicate rem true → sa rOut = List.replicate (2 ^ cur) true →
      sa rTmp = [] → sa rScr = [] →
      SB (.loop (sbIfPop rExp (sbRet 0) (sbRet 0)
        (sbSeq1 (sbCopyWord k rOut rTmp rScr) (sbSeq1 (sbRevInto k rTmp rOut) (sbRet 1))))) sa 0
        (sbUpd (sbUpd sa rExp []) rOut (List.replicate (2 ^ (cur + rem)) true))
        (24 * 2 ^ (cur + rem) - 24 * 2 ^ cur + 2 * rem + 2) := by
    intro rem; induction rem with
    | zero =>
        intro cur sa hre hro _ _
        have heq : sbUpd (sbUpd sa rExp []) rOut (List.replicate (2 ^ (cur + 0)) true) = sa := by
          funext i; by_cases io : i = rOut <;> by_cases ie : i = rExp <;> simp [sbUpd, io, ie, hro, hre, h12]
        rw [heq]; exact sb_weaken (sb_loop_exit (sb_ifPop_empty hre (sb_ret (0 : Fin 2) sa))) (by omega)
    | succ rem ih =>
        intro cur sa hre hro hrt hrs
        have hre1 : sa rExp = true :: List.replicate rem true := by simpa [List.replicate_succ] using hre
        let s1 := sbUpd sa rExp (List.replicate rem true)
        have eC := sb_copyWord h23 h24 h34 s1 (by simp [s1, h14, hrs])
        rw [show (s1 rOut).length = 2 ^ cur by simp [s1, h12, hro]] at eC
        let s2 := sbUpd s1 rTmp (s1 rOut ++ s1 rTmp)
        have h2o : s2 rOut = List.replicate (2 ^ cur) true := by simp [s2, s1, h12, h23, hro]
        have h2t : s2 rTmp = List.replicate (2 ^ cur) true := by simp [s2, s1, h12, h13, hro, hrt]
        have eR := sb_revInto h23.symm s2; rw [show (s2 rTmp).length = 2 ^ cur by rw [h2t, List.length_replicate]] at eR
        let s3 := sbUpd (sbUpd s2 rTmp []) rOut ((s2 rTmp).reverse ++ s2 rOut)
        have hih := ih (cur + 1) s3 (by simp [s3, s2, s1, h12.symm, h13.symm])
          (by simp [s3, h2o, h2t, Nat.pow_succ, Nat.mul_two]) (by simp [s3, h23.symm])
          (by simp [s3, s2, s1, h14, h24.symm, h34.symm, hrs])
        have heq : sbUpd (sbUpd s3 rExp []) rOut (List.replicate (2 ^ (cur + 1 + rem)) true) =
            sbUpd (sbUpd sa rExp []) rOut (List.replicate (2 ^ (cur + (rem + 1))) true) := by
          funext i; by_cases io : i = rOut
          · rw [io, sbUpd_self, sbUpd_self, show cur + 1 + rem = cur + (rem + 1) by omega]
          · by_cases ie : i = rExp
            · rw [ie, sbUpd_ne _ h12, sbUpd_self, sbUpd_ne _ h12, sbUpd_self]
            · by_cases it : i = rTmp
              · rw [it]; simp only [sbUpd_ne _ h23.symm, sbUpd_ne _ h13.symm, s3, sbUpd_self, hrt]
              · simp [s3, s2, s1, io, ie, it]
        rw [heq] at hih
        have hloop := sb_loop_step (sb_ifPop_true hre1 (sb_seq1 eC (sb_seq1 eR (sb_ret (1 : Fin 2) s3)))) hih
        have h2pow_le : 2 ^ (cur + 1) ≤ 2 ^ (cur + 1 + rem) := Nat.pow_le_pow_right (by decide) (by omega)
        have hcur_eq : 2 ^ (cur + 1) = 2 * 2 ^ cur := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [show cur + 1 + rem = cur + (rem + 1) by omega] at h2pow_le hloop
        have h1_cur : 1 ≤ 2 ^ cur := Nat.one_le_two_pow
        exact sb_weaken hloop (by omega)
  have e0 := sb_push rOut true st; let s0 := sbUpd st rOut (true :: st rOut)
  have eL := hgen e 0 s0 (by simp [s0, h12, he]) (by simp [s0, ho]) (by simp [s0, h23.symm, ht])
    (by simp [s0, h24.symm, hs])
  have heq : sbUpd (sbUpd s0 rExp []) rOut (List.replicate (2 ^ (0 + e)) true) =
      sbUpd (sbUpd st rExp []) rOut (List.replicate (2 ^ e) true) := by
    funext i; by_cases io : i = rOut <;> by_cases ie : i = rExp <;> simp [s0, sbUpd, io, ie]
  rw [heq, show 2 ^ (0 + e) = 2 ^ e by rw [Nat.zero_add]] at eL
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hle : e ≤ 2 ^ e := by
    have hfn : ∀ m : Nat, m ≤ 2 ^ m := fun m => by
      induction m with
      | zero => omega
      | succ m ihm => have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    exact hfn e
  exact sb_weaken (sb_seq1 e0 eL) (by simp only [Nat.pow_zero, Nat.mul_one]; omega)

private theorem pairWord_eq_pairProof (a b : Word) : pairWord a b = PNP.OptimalProofSystems.pairProof a b :=
  rfl

/-- Generic FPT `StackBlock 12 2` wrapper compiling ANY `CorePolyTimeFn` decider `coreDec`
over `pairWord x (List.replicate (2 ^ expFn x) true)` into a clocked `BinaryMachine.Program`
running in `C * 2 ^ (K * expFn x) * (x.length + 2) ^ K` transitions. -/
theorem fptWrapCoreWithExp
    (L : Word → Bool) (expFn : Word → Nat) (expBlock : StackBlock 12 1)
    (cE kE : Nat)
    (hexp : ∀ x : Word,
      let st0 : SBState 12 := fun i => if i.val = 0 then x else []
      ∃ st', SB expBlock st0 0 st' (cE * (x.length + 2) ^ kE) ∧
        st' ⟨0, by decide⟩ = x ∧
        st' ⟨7, by decide⟩ = List.replicate (expFn x) true ∧
        (∀ r : Fin 12, r.val ≠ 0 → r.val ≠ 7 → st' r = []))
    (coreDec : Word → Word) (hCore : CorePolyTimeFn coreDec)
    (hSpec : ∀ x : Word, (coreDec (pairWord x (List.replicate (2 ^ expFn x) true))).headD false = L x) :
    ∃ (p : PNP.BinaryMachine.Program) (C K : Nat),
      ∀ x : Word, bmEvaluate p x (C * 2 ^ (K * expFn x) * (x.length + 2) ^ K) = some (L x) := by
  have hbm : CorePolyTimeFn (fun u => [(coreDec u).headD false]) := core_headBool_of hCore
  obtain ⟨pCore, ct, kt, hpCore⟩ := inBM_P_of_corePolyTimeFn hbm
  let r0 : Fin 12 := ⟨0, by decide⟩
  let r1 : Fin 12 := ⟨1, by decide⟩
  let r7 : Fin 12 := ⟨7, by decide⟩
  let r8 : Fin 12 := ⟨8, by decide⟩
  let r9 : Fin 12 := ⟨9, by decide⟩
  let r10 : Fin 12 := ⟨10, by decide⟩
  let buildU : StackBlock 12 1 :=
    sbSeq1 expBlock
      (sbSeq1 (sbPow2OfUnary 12 r7 r8 r9 r10)
        (sbSeq1 (sbPackPair 12 r0 r8 r9 r10)
          (sbSeq1 (sbClear 12 r0)
            (sbSeq1 (sbClear 12 r8)
              (sbSeq1 (sbRevInto 12 r9 r10) (sbRevInto 12 r10 r0))))))
  let buildFuel : StackBlock 12 1 :=
    sbSeq1 (sbPushLenOnes 12 r0 r7 r10)
      (sbSeq1 (.push r7 true)
        (sbSeq1 (.push r7 true)
          (sbSeq1 (sbUnaryPowConst 12 kt r7 r8 r9 r10)
            (sbSeq1 (sbUnaryScaleConst 12 ct r8 r1 r10)
              (sbSeq1 (sbClear 12 r7) (sbClear 12 r8))))))
  let simWrap : StackBlock 12 2 :=
    sbSeq3 (sbSimBM pCore 5) (sbRet 1) (sbRet 0) (sbRet 0)
  let progBlock : StackBlock 12 2 := sbSeq1 buildU (sbSeq1 buildFuel simWrap)
  have n01 : r0 ≠ r1 := mkFin_ne (by decide); have n07 : r0 ≠ r7 := mkFin_ne (by decide)
  have n08 : r0 ≠ r8 := mkFin_ne (by decide); have n09 : r0 ≠ r9 := mkFin_ne (by decide)
  have n0A : r0 ≠ r10 := mkFin_ne (by decide); have n17 : r1 ≠ r7 := mkFin_ne (by decide)
  have n18 : r1 ≠ r8 := mkFin_ne (by decide); have n1A : r1 ≠ r10 := mkFin_ne (by decide)
  have n78 : r7 ≠ r8 := mkFin_ne (by decide); have n79 : r7 ≠ r9 := mkFin_ne (by decide)
  have n7A : r7 ≠ r10 := mkFin_ne (by decide); have n89 : r8 ≠ r9 := mkFin_ne (by decide)
  have n8A : r8 ≠ r10 := mkFin_ne (by decide); have n9A : r9 ≠ r10 := mkFin_ne (by decide)
  let K0 := max kE 1
  let K_e := max kt 1 + K0 + 1
  let K := 2 * K_e
  let C_u := cE + 220
  let C_f := 21 * 4 ^ (kt + 1) * (kt + 1) + 8 * max ct 1 * 4 ^ (kt + 1) +
    8 * (max ct 1 + 1) + 2 * 4 ^ (kt + 1) + 2
  let C_s := C_u + C_f + (max ct 1 * 4 ^ (kt + 1) + 1) * (2 * pCore.length + 18) + 60
  let C := 6 + 15 * 12 + 27 + C_s * (8 * (C_s + 1) + 20 * 12 + 15) + 4
  refine ⟨compileStackProgram 12 progBlock, C, K, fun x => ?_⟩
  let u := pairWord x (List.replicate (2 ^ expFn x) true)
  let fuel := ct * (u.length + 2) ^ kt
  let st0 : SBState 12 := fun i => if i.val = 0 then x else []
  obtain ⟨stE, hSE, hE0, hE7, hErest⟩ := hexp x
  have hPow := sb_pow2OfUnary n78 n79 n7A n89 n8A n9A (expFn x) stE hE7
    (hErest r8 (by decide) (by decide)) (hErest r9 (by decide) (by decide)) (hErest r10 (by decide) (by decide))
  let stP := sbUpd (sbUpd stE r7 []) r8 (List.replicate (2 ^ expFn x) true)
  have hPack := sb_packPair n09 n0A n89 n8A n9A stP
    (by simp [stP, n7A.symm, n8A.symm, hErest r10 (by decide) (by decide)])
  let stK := sbUpd stP r9 (u ++ stP r9)
  have hPack' : SB (sbPackPair 12 r0 r8 r9 r10) stP 0 stK
      (14 * x.length + 7 * 2 ^ expFn x + 20) := by
    have hstP0 : stP r0 = x := by dsimp [stP]; rw [sbUpd_ne _ n08, sbUpd_ne _ n07, hE0]
    have hstP8 : stP r8 = List.replicate (2 ^ expFn x) true := by simp [stP]
    simpa [stK, hstP0, hstP8, u, pairWord_eq_pairProof] using hPack
  have hC0 := sb_clear r0 stK
  let stC0 := sbUpd stK r0 []
  have hC8 := sb_clear r8 stC0
  let stC8 := sbUpd stC0 r8 []
  have hR1 := sb_revInto n9A stC8
  let stR1 := sbUpd (sbUpd stC8 r9 []) r10 ((stC8 r9).reverse ++ stC8 r10)
  have hR2 := sb_revInto n0A.symm stR1
  let stU := sbUpd (sbUpd stR1 r10 []) r0 ((stR1 r10).reverse ++ stR1 r0)
  have hU0 : stU r0 = u := by
    have hk9 : stK r9 = u := by
      simp [stK, stP, n79.symm, n89.symm, hErest r9 (by decide) (by decide)]
    have hc9 : stC8 r9 = u := by simp [stC8, stC0, n09, n89, hk9]
    have hc10 : stC8 r10 = [] := by
      simp [stC8, stC0, stK, stP, n0A, n8A, n9A.symm, n7A.symm, hErest r10 (by decide) (by decide)]
    simp [stU, stR1, stC8, stC0, hc9, hc10, n0A.symm, n09, n08]
  have hUrest : ∀ r : Fin 12, r ≠ r0 → stU r = [] := fun r hr0 => by
    dsimp only [stU]; rw [sbUpd_ne _ hr0]
    by_cases hr10 : r = r10
    · rw [hr10, sbUpd_self]
    · rw [sbUpd_ne _ hr10]; dsimp only [stR1]; rw [sbUpd_ne _ hr10]
      by_cases hr9 : r = r9
      · rw [hr9, sbUpd_self]
      · rw [sbUpd_ne _ hr9]; dsimp only [stC8]
        by_cases hr8 : r = r8
        · rw [hr8, sbUpd_self]
        · rw [sbUpd_ne _ hr8]; dsimp only [stC0]
          rw [sbUpd_ne _ hr0]; dsimp only [stK]
          rw [sbUpd_ne _ hr9]; dsimp only [stP]
          rw [sbUpd_ne _ hr8]
          by_cases hr7 : r = r7
          · rw [hr7, sbUpd_self]
          · rw [sbUpd_ne _ hr7]
            exact hErest r (fun h => hr0 (Fin.ext h)) (fun h => hr7 (Fin.ext h))
  have hPL := sb_pushLenOnes (k := 12) (src := r0) (dst := r7) (scr := r10)
    (mkFin_ne (by decide)) n0A n7A stU (hUrest r10 (by decide))
  let sP1 := sbUpd stU r7 (List.replicate u.length true ++ stU r7)
  have hP1 := sb_push r7 true sP1
  let sP2 := sbUpd sP1 r7 (true :: sP1 r7)
  have hP2 := sb_push r7 true sP2
  let sP3 := sbUpd sP2 r7 (true :: sP2 r7)
  have hs3_7 : sP3 r7 = List.replicate (u.length + 2) true := by
    simp [sP3, sP2, sP1, hUrest r7 (by decide), List.replicate_succ]
  have hPowF := sb_unaryPowConst (k := 12) kt (rN := r7) (rOut := r8) (scr1 := r9) (scr2 := r10)
    n78 n79 n7A n89 n8A n9A sP3 (by simp [sP3, sP2, sP1, n78.symm, hUrest r8 (by decide)])
    (by simp [sP3, sP2, sP1, n79.symm, hUrest r9 (by decide)])
    (by simp [sP3, sP2, sP1, n7A.symm, hUrest r10 (by decide)])
    (by rw [hs3_7, List.length_replicate]; omega)
  let sPF := sbUpd sP3 r8 (List.replicate ((sP3 r7).length ^ kt) true)
  have hsPF8 : sPF r8 = List.replicate ((u.length + 2) ^ kt) true := by
    simp [sPF, hs3_7]
  have hSc := sb_unaryScaleConst ct n18.symm n8A n1A sPF
    (by simp [sPF, sP3, sP2, sP1, n8A.symm, n7A.symm, hUrest r10 (by decide)])
  let sSF := sbUpd sPF r1 (List.replicate (ct * (sPF r8).length) true ++ sPF r1)
  have hCF7 := sb_clear r7 sSF
  let sCF7 := sbUpd sSF r7 []
  have hCF8 := sb_clear r8 sCF7
  let stF := sbUpd sCF7 r8 []
  have hF0 : stF r0 = u := by
    simp only [stF, sCF7, sSF, sPF, sP3, sP2, sP1, sbUpd_ne _ n08, sbUpd_ne _ n07,
      sbUpd_ne _ n01, hU0]
  have hF1 : stF r1 = List.replicate fuel true := by
    have hsf1 : sPF r1 = [] := by
      simp [sPF, sP3, sP2, sP1, n18, n17, hUrest r1 (by decide)]
    have hmul : ct * (sPF r8).length = fuel := by rw [hsPF8, List.length_replicate]
    simp [stF, sCF7, sSF, hsf1, hmul, n17, n18]
  have hF26 : ∀ r : Fin 12, 2 ≤ r.val → r.val ≤ 6 → stF r = [] := fun r hr2 hr6 => by
    have hr0 : r ≠ r0 := fun h => by rw [h] at hr2; dsimp [r0] at hr2; omega
    have hr1 : r ≠ r1 := fun h => by rw [h] at hr2; dsimp [r1] at hr2; omega
    have hr7 : r ≠ r7 := fun h => by rw [h] at hr6; dsimp [r7] at hr6; omega
    have hr8 : r ≠ r8 := fun h => by rw [h] at hr6; dsimp [r8] at hr6; omega
    simp [stF, sCF7, sSF, sPF, sP3, sP2, sP1, hr1, hr7, hr8, hUrest r hr0]
  obtain ⟨stSim, hSim, _⟩ := sb_simBM pCore 5 fuel u stF hF0 hF1
    (hF26 ⟨2, by decide⟩ (by decide) (by decide)) (hF26 ⟨3, by decide⟩ (by decide) (by decide))
    (hF26 ⟨4, by decide⟩ (by decide) (by decide)) (hF26 ⟨5, by decide⟩ (by decide) (by decide))
    (hF26 ⟨6, by decide⟩ (by decide) (by decide))
  have hevCore : bmEvaluate pCore u fuel = some (L x) := (hpCore u).trans (congrArg some (hSpec x))
  rw [hevCore] at hSim
  have hSim2 : ∃ stEnd, SB simWrap stF (if L x then 1 else 0) stEnd
      (8 * u.length + (fuel + 1) * (2 * pCore.length + 18) + 21) := by
    cases hbL : L x
    · simp only [hbL, Bool.false_eq_true, ↓reduceIte] at hSim ⊢
      exact ⟨stSim, sb_weaken (sb_seq3_1 hSim (sb_ret (0 : Fin 2) stSim)) (by omega)⟩
    · simp only [hbL, ↓reduceIte] at hSim ⊢
      exact ⟨stSim, sb_weaken (sb_seq3_0 hSim (sb_ret (1 : Fin 2) stSim)) (by omega)⟩
  obtain ⟨stEnd, hSimWrap⟩ := hSim2
  have hPL' : SB (sbPushLenOnes 12 r0 r7 r10) stU 0 sP1 (7 * (stU r0).length + 7) := by
    simpa [sP1, hU0] using hPL
  have hFull := sb_seq1
    (sb_seq1 hSE (sb_seq1 hPow (sb_seq1 hPack' (sb_seq1 hC0 (sb_seq1 hC8 (sb_seq1 hR1 hR2))))))
    (sb_seq1 (sb_seq1 hPL' (sb_seq1 hP1 (sb_seq1 hP2 (sb_seq1 hPowF (sb_seq1 hSc
      (sb_seq1 hCF7 hCF8)))))) hSimWrap)
  rcases hFull with ⟨s, pk, hs_bd, hexec⟩
  change s ≤ _ at hs_bd
  let N := x.length + 2
  let E2 := 2 ^ expFn x
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  have hE2_pos : 1 ≤ E2 := Nat.one_le_two_pow
  let B := 2 ^ (K_e * expFn x) * N ^ K_e
  have hB1 : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos (by omega))
  have hBE : E2 ≤ B :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by dsimp [K_e]; omega)))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hBN : N ≤ B := by
    calc N = 1 * N ^ 1 := by ring
      _ ≤ 2 ^ (K_e * expFn x) * N ^ K_e :=
          Nat.mul_le_mul Nat.one_le_two_pow (Nat.pow_le_pow_right (by omega) (by dsimp [K_e]; omega))
  have hu_le : u.length + 2 ≤ 4 * E2 * N := by
    dsimp [u, N]; rw [pairWord_length, List.length_replicate]
    change 2 * x.length + E2 + 1 + 2 ≤ 4 * E2 * (x.length + 2)
    nlinarith [hE2_pos]
  have hpow_le_k : ∀ k ≤ kt + 1, (u.length + 2) ^ k ≤ 4 ^ (kt + 1) * B := by
    intro k hk
    have h1 := Nat.pow_le_pow_left hu_le k
    rw [mul_pow, mul_pow, ← pow_mul] at h1
    have h4 : 4 ^ k ≤ 4 ^ (kt + 1) := Nat.pow_le_pow_right (by decide) hk
    have h2 : 2 ^ (expFn x * k) ≤ 2 ^ (K_e * expFn x) :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by dsimp [K_e]; omega))
    have hNpow : N ^ k ≤ N ^ K_e := Nat.pow_le_pow_right (by omega) (by dsimp [K_e]; omega)
    calc (u.length + 2) ^ k ≤ 4 ^ k * 2 ^ (expFn x * k) * N ^ k := h1
      _ ≤ 4 ^ (kt + 1) * 2 ^ (K_e * expFn x) * N ^ K_e :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 h2) hNpow
      _ = 4 ^ (kt + 1) * B := by dsimp [B]; ring
  have hBkt := hpow_le_k kt (Nat.le_succ _)
  have hBkt1 := hpow_le_k (kt + 1) le_rfl
  have hBu : u.length ≤ 4 * B := by
    have hEN : E2 * N ≤ B := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by dsimp [K_e]; omega)))
      (calc N = N ^ 1 := (Nat.pow_one N).symm
        _ ≤ N ^ K_e := Nat.pow_le_pow_right (by omega) (by dsimp [K_e]; omega))
    have h4EN : 4 * E2 * N ≤ 4 * B := by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hEN
    omega
  have hSE_bd : cE * N ^ kE ≤ cE * B := Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.pow_le_pow_right (by omega) (by dsimp [K_e, K0]; omega))
    (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))
  have hfuel_bd : fuel ≤ max ct 1 * 4 ^ (kt + 1) * B := by
    calc fuel = ct * (u.length + 2) ^ kt := rfl
      _ ≤ max ct 1 * (4 ^ (kt + 1) * B) := Nat.mul_le_mul (le_max_left _ _) hBkt
      _ = _ := by ring
  have hs_le : s ≤ C_s * B := by
    have hsc0 : (stK r0).length ≤ N := by
      have : stK r0 = x := by dsimp [stK, stP]; rw [sbUpd_ne _ n09, sbUpd_ne _ n08, sbUpd_ne _ n07, hE0]
      rw [this]; dsimp [N]; omega
    have hsc8 : (stC0 r8).length = E2 := by
      dsimp [stC0, stK, stP]; rw [sbUpd_ne _ n08.symm, sbUpd_ne _ n89, sbUpd_self]; simp; rfl
    have hk9 : stK r9 = u := by
      simp [stK, stP, n79.symm, n89.symm, hErest r9 (by decide) (by decide)]
    have hc9 : stC8 r9 = u := by simp [stC8, stC0, n09, n89, hk9]
    have hc10 : stC8 r10 = [] := by
      simp [stC8, stC0, stK, stP, n0A, n8A, n9A.symm, n7A.symm, hErest r10 (by decide) (by decide)]
    have hcf7_l : (sSF r7).length = u.length + 2 := by
      dsimp only [sSF, sPF]; rw [sbUpd_ne _ n17.symm, sbUpd_ne _ n78, hs3_7, List.length_replicate]
    have hcf8_l : (sCF7 r8).length = (u.length + 2) ^ kt := by
      simp [sCF7, sSF, hsPF8, n18.symm, n78.symm]
    rw [hsc8, show (stC8 r9).length = u.length by rw [hc9],
      show (stR1 r10).length = u.length by simp [stR1, hc9, hc10],
      show (stU r0).length = u.length by rw [hU0],
      show (sP3 r7).length = u.length + 2 by rw [hs3_7, List.length_replicate],
      show (sPF r8).length = (u.length + 2) ^ kt by rw [hsPF8, List.length_replicate],
      hcf7_l, hcf8_l] at hs_bd
    have hmul_pow : (kt + 1) * ((u.length + 2) ^ kt * (7 * (u.length + 2) + 14) + 5) ≤
        21 * 4 ^ (kt + 1) * (kt + 1) * B := by
      have h1 : 1 ≤ (u.length + 2) ^ (kt + 1) := Nat.pow_pos (by omega)
      have hsub1 : (u.length + 2) ^ kt * (7 * (u.length + 2) + 14) ≤ 14 * (u.length + 2) ^ (kt + 1) := by
        calc (u.length + 2) ^ kt * (7 * (u.length + 2) + 14)
            ≤ (u.length + 2) ^ kt * (14 * (u.length + 2)) := Nat.mul_le_mul_left _ (by omega)
          _ = 14 * (u.length + 2) ^ (kt + 1) := by rw [pow_succ]; ring
      have h5 : 5 ≤ 7 * (u.length + 2) ^ (kt + 1) := by omega
      have hsum4 : (kt + 1) * ((u.length + 2) ^ kt * (7 * (u.length + 2) + 14) + 5) ≤
          (kt + 1) * (21 * (u.length + 2) ^ (kt + 1)) := Nat.mul_le_mul_left (kt + 1) (by omega)
      calc (kt + 1) * ((u.length + 2) ^ kt * (7 * (u.length + 2) + 14) + 5)
          ≤ 21 * (kt + 1) * (u.length + 2) ^ (kt + 1) := by simpa [mul_assoc, mul_left_comm] using hsum4
        _ ≤ 21 * (kt + 1) * (4 ^ (kt + 1) * B) := Nat.mul_le_mul_left _ hBkt1
        _ = 21 * 4 ^ (kt + 1) * (kt + 1) * B := by ring
    have hsc_le : ct * (7 * (u.length + 2) ^ kt + 7) + 1 ≤
        (8 * max ct 1 * 4 ^ (kt + 1) + 8 * (max ct 1 + 1)) * B := by
      have hct7 : ct * (7 * (u.length + 2) ^ kt + 7) ≤ max ct 1 * (7 * (4 ^ (kt + 1) * B) + 7 * B) :=
        Nat.mul_le_mul (le_max_left _ _)
          (Nat.add_le_add (Nat.mul_le_mul_left 7 hBkt) (Nat.mul_le_mul_left 7 hB1))
      have h8m : max ct 1 * (7 * (4 ^ (kt + 1) * B) + 7 * B) =
          (7 * max ct 1 * 4 ^ (kt + 1) + 7 * max ct 1) * B := by ring
      have heq2 : (8 * max ct 1 * 4 ^ (kt + 1) + 8 * (max ct 1 + 1)) * B =
          (8 * max ct 1 * 4 ^ (kt + 1) + 8 * max ct 1 + 7) * B + B := by ring
      rw [h8m] at hct7; rw [heq2]
      refine Nat.add_le_add (le_trans hct7 (Nat.mul_le_mul_right B ?_)) hB1
      rw [mul_assoc 7, mul_assoc 8]; omega
    have hsim_le : (fuel + 1) * (2 * pCore.length + 18) ≤
        (max ct 1 * 4 ^ (kt + 1) + 1) * (2 * pCore.length + 18) * B := by
      have hfu1 : fuel + 1 ≤ (max ct 1 * 4 ^ (kt + 1) + 1) * B := by
        rw [show (max ct 1 * 4 ^ (kt + 1) + 1) * B = max ct 1 * 4 ^ (kt + 1) * B + B by ring]
        exact Nat.add_le_add hfuel_bd hB1
      rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ hfu1
    have hcf8_bd : 2 * (u.length + 2) ^ kt + 2 ≤ (2 * 4 ^ (kt + 1) + 2) * B := by
      have h2 := Nat.mul_le_mul_left 2 hBkt
      rw [show (2 * 4 ^ (kt + 1) + 2) * B = 2 * (4 ^ (kt + 1) * B) + 2 * B by ring]; omega
    have hpart1 : 26 * 2 ^ expFn x + (14 * x.length + 7 * 2 ^ expFn x + 20) +
        (2 * (stK r0).length + 2) + (2 * E2 + 2) + (3 * u.length + 3) + (3 * u.length + 3) +
        (7 * u.length + 7) + 1 + 1 + (2 * (u.length + 2) + 2) + (8 * u.length + 21) ≤ 220 * B := by
      have h35E : 35 * E2 ≤ 35 * B := Nat.mul_le_mul_left 35 hBE
      have h14x : 14 * x.length ≤ 14 * B := Nat.mul_le_mul_left 14 (by dsimp [N] at hBN; omega)
      have h2K : 2 * (stK r0).length ≤ 2 * B := Nat.mul_le_mul_left 2 (le_trans hsc0 hBN)
      have h23U : 23 * u.length ≤ 23 * (4 * B) := Nat.mul_le_mul_left 23 hBu
      have h66 : 66 ≤ 66 * B := Nat.le_mul_of_pos_right 66 hB1
      change _ ≤ _; rw [show 2 ^ expFn x = E2 from rfl] at *; omega
    calc s ≤ cE * (x.length + 2) ^ kE +
            (26 * 2 ^ expFn x + (14 * x.length + 7 * 2 ^ expFn x + 20) +
              (2 * (stK r0).length + 2) + (2 * E2 + 2) + (3 * u.length + 3) + (3 * u.length + 3) +
              (7 * u.length + 7) + 1 + 1 + (2 * (u.length + 2) + 2) + (8 * u.length + 21)) +
            (kt + 1) * ((u.length + 2) ^ kt * (7 * (u.length + 2) + 14) + 5) +
            (ct * (7 * (u.length + 2) ^ kt + 7) + 1) +
            (2 * (u.length + 2) ^ kt + 2) + (fuel + 1) * (2 * pCore.length + 18) := by omega
      _ ≤ cE * B + 220 * B + 21 * 4 ^ (kt + 1) * (kt + 1) * B +
            (8 * max ct 1 * 4 ^ (kt + 1) + 8 * (max ct 1 + 1)) * B + (2 * 4 ^ (kt + 1) + 2) * B +
            (max ct 1 * 4 ^ (kt + 1) + 1) * (2 * pCore.length + 18) * B :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add hSE_bd hpart1) hmul_pow) hsc_le) hcf8_bd) hsim_le
      _ ≤ C_s * B := by
          rw [show C_s * B = (cE * B + 220 * B + 21 * 4 ^ (kt + 1) * (kt + 1) * B +
              (8 * max ct 1 * 4 ^ (kt + 1) + 8 * (max ct 1 + 1)) * B + (2 * 4 ^ (kt + 1) + 2) * B +
              (max ct 1 * 4 ^ (kt + 1) + 1) * (2 * pCore.length + 18) * B) + 60 * B by
            dsimp [C_s, C_u, C_f]; ring]
          exact Nat.le_add_right _ _
  have hB2_eq : B * B = 2 ^ (K * expFn x) * N ^ K := by
    dsimp [B, K]
    calc (2 ^ (K_e * expFn x) * N ^ K_e) * (2 ^ (K_e * expFn x) * N ^ K_e)
        = (2 ^ (K_e * expFn x) * 2 ^ (K_e * expFn x)) * (N ^ K_e * N ^ K_e) := by ring
      _ = 2 ^ (K_e * expFn x + K_e * expFn x) * N ^ (K_e + K_e) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (2 * K_e * expFn x) * N ^ (2 * K_e) := by congr 2 <;> ring
  have hB2_1 : 1 ≤ B * B := Nat.mul_pos hB1 hB1
  have hstep2 : s * (8 * (x.length + s) + 20 * 12 + 15) ≤
      C_s * (8 * (C_s + 1) + 20 * 12 + 15) * (B * B) := by
    have hstep1 : 8 * (x.length + s) + 20 * 12 + 15 ≤ (8 * (C_s + 1) + 20 * 12 + 15) * B := by
      have h15 : (20 * 12 + 15 : Nat) ≤ (20 * 12 + 15) * B := Nat.le_mul_of_pos_right _ hB1
      rw [show (8 * (C_s + 1) + 20 * 12 + 15) * B = 8 * (C_s * B) + 8 * B + (20 * 12 + 15) * B by ring]
      omega
    calc s * (8 * (x.length + s) + 20 * 12 + 15)
        ≤ (C_s * B) * ((8 * (C_s + 1) + 20 * 12 + 15) * B) := Nat.mul_le_mul hs_le hstep1
      _ = _ := by ring
  have hfuel_tot : 6 * x.length + 15 * 12 + 26 + s * (8 * (x.length + s) + 20 * 12 + 15) ≤
      C * 2 ^ (K * expFn x) * N ^ K - 1 := by
    have hxBB : x.length ≤ B * B := le_trans (by dsimp [N] at hBN; omega) (Nat.le_mul_of_pos_right _ hB1)
    have hc : (15 * 12 + 27 : Nat) ≤ (15 * 12 + 27) * (B * B) := Nat.le_mul_of_pos_right _ hB2_1
    have hsum_le : 6 * x.length + 15 * 12 + 27 + s * (8 * (x.length + s) + 20 * 12 + 15) ≤ C * (B * B) := by
      rw [show C * (B * B) = 6 * (B * B) + (15 * 12 + 27) * (B * B) +
          C_s * (8 * (C_s + 1) + 20 * 12 + 15) * (B * B) + 4 * (B * B) by dsimp [C]; ring]
      omega
    rw [hB2_eq, ← mul_assoc] at hsum_le; omega
  have hev := compileStackProgram_eval (k := 12) (by decide) progBlock
    (by
      have hinit_eq : (x :: List.replicate (12 - 1) ([] : Word)) =
          List.ofFn (fun i : Fin 12 => if i.val = 0 then x else []) := by
        apply List.ext_getElem (by simp)
        intro i _ _; cases i <;> simp
      rw [hinit_eq]
      exact hexec)
    hfuel_tot
  have hposC : 0 < C * 2 ^ (K * expFn x) * N ^ K :=
    Nat.mul_pos (Nat.mul_pos (by dsimp [C]; omega) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by omega))
  rwa [Nat.sub_add_cancel hposC] at hev

/-! ## Section 2: Theorem 1 Uniform `BinaryMachine` Realizations over `ℚ` and `ℚ(i)` -/

/-- Lift any `CorePolyTimeFn` singleton Boolean decider simultaneously to `BMDecidableInP` and
`PNP.ClockedAlternationCore.InBM_P`. -/
theorem bothBM_of_corePolyTimeFn {L : Word → Bool}
    (h : CorePolyTimeFn (fun x => [L x])) :
    BMDecidableInP L ∧ PNP.ClockedAlternationCore.InBM_P L := by
  have hbm := bmDecidableInP_of_corePolyTimeFn h
  refine ⟨hbm, ?_⟩
  obtain ⟨p, ct, kt, hp⟩ := hbm
  refine ⟨p, ct, kt, fun x => ?_⟩
  have hx := hp x
  rw [← PNP.ClockedAlternationCore.bmEvaluate_eq_evaluate] at hx
  exact PNP.ClockedAlternationCore.bmEvaluate_mono_fuel
    (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) kt)) hx

/-- Compile any `CorePolyTimeFn` decider over `pairWord x (List.replicate (2 ^ leadingOnes x) true)`
directly into a clocked FPT `BinaryMachine.Program` via `sbLeadingOnes`. -/
theorem fptWrapLeadingOnes
    (L : Word → Bool) (coreDec : Word → Word) (hCore : CorePolyTimeFn coreDec)
    (hSpec : ∀ x : Word,
      (coreDec (pairWord x (List.replicate (2 ^ leadingOnes x) true))).headD false = L x) :
    ∃ (p : PNP.BinaryMachine.Program) (C K : Nat),
      ∀ x : Word, bmEvaluate p x (C * 2 ^ (K * leadingOnes x) * (x.length + 2) ^ K) = some (L x) := by
  let r0 : Fin 12 := ⟨0, by decide⟩
  let r7 : Fin 12 := ⟨7, by decide⟩
  let r9 : Fin 12 := ⟨9, by decide⟩
  let r10 : Fin 12 := ⟨10, by decide⟩
  refine fptWrapCoreWithExp L leadingOnes (sbLeadingOnes 12 r0 r7 r9 r10) 15 1 ?_ coreDec hCore hSpec
  intro x
  let st0 : SBState 12 := fun i => if i.val = 0 then x else []
  have hsb := sb_leadingOnes (k := 12) (src := r0) (rOut := r7) (scr := r9) (tmp := r10)
    (mkFin_ne (by decide)) (mkFin_ne (by decide)) (mkFin_ne (by decide))
    (mkFin_ne (by decide)) (mkFin_ne (by decide)) (mkFin_ne (by decide))
    st0 rfl rfl rfl
  refine ⟨sbUpd st0 r7 (List.replicate (leadingOnes x) true),
    sb_weaken hsb (by simp [st0, r0]; omega), rfl, rfl, fun r hr0 hr7 => ?_⟩
  have hne : r ≠ r7 := fun h => hr7 (congrArg Fin.val h)
  rw [sbUpd_ne _ hne]
  exact ite_eq_right_iff.mpr fun h => absurd h hr0

/-- `pairListAllW pred xsW u = true` iff `xsW` decodes to a list all satisfying `pred · u`. -/
theorem pairListAllW_iff (pred : Word → Word → Bool) (xsW u : Word) :
    pairListAllW pred xsW u = true ↔
      ∃ xs : List Word, xsW = encodePairList xs ∧ ∀ x ∈ xs, pred x u = true := by
  constructor
  · intro h
    have h1 := h
    dsimp only [pairListAllW] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases hd : decodePairList xsW with _ | xs
    · simp [hd] at h1
    · have henc := decodePairList_sound hd
      refine ⟨xs, henc, ?_⟩
      rw [henc, pairListAllW_encode, List.all_eq_true] at h
      exact h
  · rintro ⟨xs, rfl, hall⟩
    rw [pairListAllW_encode, List.all_eq_true]
    exact hall

private theorem pairListStateFoldl_indep_u (step : Word → Word → Word) (xs init u₁ u₂ : Word) :
    pairListStateFoldl (fun item acc _ => step item acc) xs init u₁ =
      pairListStateFoldl (fun item acc _ => step item acc) xs init u₂ :=
  rfl

/-- Unary subtraction `List.replicate (a - xs.length) true` computed via `pairListStateFoldl`. -/
def unaryTailSubW (aU xsW : Word) : Word :=
  pairListStateFoldl (fun _ st _ => st.tail) xsW aU []

/-- Exact specification of `unaryTailSubW` on `(List.replicate a true, encodePairList xs)`. -/
theorem unaryTailSubW_encode (a : Nat) (xs : List Word) :
    unaryTailSubW (List.replicate a true) (encodePairList xs) =
      List.replicate (a - xs.length) true := by
  dsimp only [unaryTailSubW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (ys : List Word) (m : Nat),
      ys.foldl (fun st _ => st.tail) (List.replicate m true) =
        List.replicate (m - ys.length) true := by
    intro ys
    induction ys with
    | nil => intro m; simp
    | cons _ tl ih =>
        intro m
        rw [List.foldl_cons, List.length_cons]
        cases m with
        | zero => simpa using ih 0
        | succ m => simpa [List.replicate_succ, Nat.succ_sub_succ_eq_sub] using ih m
  exact hgen xs a

/-- `CorePolyTimeFn` closure for `unaryTailSubW`. -/
theorem core_unaryTailSubW_of {fa fx : Word → Word}
    (ha : CorePolyTimeFn fa) (hx : CorePolyTimeFn fx) :
    CorePolyTimeFn (fun u => unaryTailSubW (fa u) (fx u)) :=
  (core_pairListStateFoldl_len (itemStep := fun _ st _ => st.tail) hx ha ha
    (core_tailW_of (core_fst_of core_snd))
    (fun u st _ => st.length ≤ (fa u).length)
    (fun _ => le_rfl)
    (fun _ _ _ _ h => h)
    (fun _ _ st _ _ _ _ h => le_trans (by simp) h)).of_eq fun u => by
    dsimp only [unaryTailSubW]
    exact pairListStateFoldl_indep_u (fun _ st => st.tail) (fx u) (fa u) u []

/-- `(unaryTailSubW (List.replicate a true) (encodePairList xs)).isEmpty = true ↔ a ≤ xs.length`. -/
theorem unaryTailSubW_isEmpty_iff (a : Nat) (xs : List Word) :
    (unaryTailSubW (List.replicate a true) (encodePairList xs)).isEmpty = true ↔ a ≤ xs.length := by
  rw [unaryTailSubW_encode]
  cases h : a - xs.length with
  | zero => simp [show a ≤ xs.length by omega]
  | succ k => simp [List.replicate_succ, show ¬a ≤ xs.length by omega]

/-- Exact bit-length `(encodeNatB m).length = Nat.log2 m + 1` for `m ≥ 1`. -/
theorem encodeNatB_length_eq_log2_succ : ∀ {m : Nat}, 1 ≤ m → (encodeNatB m).length = Nat.log2 m + 1
  | 0, hm => by omega
  | 1, _ => by simp [encodeNatB, show Nat.log2 1 = 0 by decide]
  | k + 2, _ => by
      have hdiv_pos : 1 ≤ (k + 2) / 2 := by omega
      have hdiv_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have ih := encodeNatB_length_eq_log2_succ hdiv_pos
      have hlog : Nat.log2 (k + 2) = Nat.log2 ((k + 2) / 2) + 1 := by
        rw [Nat.log2_def]; simp [show 2 ≤ k + 2 by omega]
      conv_lhs => rw [encodeNatB]
      simp only [List.length_cons, ih, hlog]
decreasing_by exact hdiv_lt

private def incNatBStep (_ _ st : Word) : Word := addNatB st [true]

/-- Unary representation `List.replicate (Nat.log2 (nU.length + 2)) true`. -/
def unaryLog2Plus2W (nU : Word) : Word :=
  List.replicate
    (((List.range nU.length).foldl (fun st k => incNatBStep nU (List.replicate k true) st)
      [false, true]).tail.length)
    true

/-- Exact value of `unaryLog2Plus2W (List.replicate n true)`. -/
theorem unaryLog2Plus2W_eq (n : Nat) :
    unaryLog2Plus2W (List.replicate n true) = List.replicate (Nat.log2 (n + 2)) true := by
  have hfold : ∀ (k : Nat),
      (List.range k).foldl (fun st j =>
        incNatBStep (List.replicate n true) (List.replicate j true) st) [false, true] =
      encodeNatB (k + 2) := by
    intro k
    induction k with
    | zero => simp [encodeNatB]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [incNatBStep]
        have ha := addNatB_spec (encodeNatB (k + 2)) [true]
        refine eq_of_isCanonNatB_decode_eq ha.1 (isCanonNatB_encodeNatB (k + 3)) ?_
        rw [ha.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, show decodeNatB [true] = 1 by simp]
  dsimp only [unaryLog2Plus2W]
  rw [List.length_replicate, hfold n, List.length_tail, encodeNatB_length_eq_log2_succ (by omega)]
  simp

/-- `unaryLog2Plus2W` depends only on input word length. -/
theorem unaryLog2Plus2W_eq_length (z : Word) :
    unaryLog2Plus2W z = List.replicate (Nat.log2 (z.length + 2)) true := by
  have heq : unaryLog2Plus2W z = unaryLog2Plus2W (List.replicate z.length true) := by
    dsimp only [unaryLog2Plus2W]; simp [incNatBStep]
  rw [heq, unaryLog2Plus2W_eq]

/-- `CorePolyTimeFn` closure for `unaryLog2Plus2W`. -/
theorem core_unaryLog2Plus2W_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => unaryLog2Plus2W (f u)) := by
  let bCap : Word → Word := fun u => true :: true :: f u
  have hbCap : CorePolyTimeFn bCap := core_consBit_of (core_consBit_of hf true) true
  have hstep : CorePolyTimeFn (fun p =>
      incNatBStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_addNatB_of (core_snd_of core_snd) (core_const [true])).of_eq fun _ => rfl
  have hfold := core_boundedIndexFold_len hf (core_const [false, true]) hbCap hstep
    (fun u k st => k ≤ (f u).length ∧ st = encodeNatB (k + 2) ∧ st.length ≤ k + 2)
    (fun _ => ⟨Nat.zero_le _, by simp [encodeNatB], by decide⟩)
    (fun _ k st hk ⟨_, hs, hlen⟩ => by
      subst hs
      dsimp only [incNatBStep]
      have ha := addNatB_spec (encodeNatB (k + 2)) [true]
      have heq := eq_of_isCanonNatB_decode_eq ha.1 (isCanonNatB_encodeNatB (k + 3))
        (by rw [ha.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, show decodeNatB [true] = 1 by simp])
      refine ⟨hk, heq, le_trans ha.2.2 ?_⟩
      rw [show ([true] : Word).length = 1 by decide]
      omega)
    (fun u _ st ⟨hk, _, hlen⟩ => by
      dsimp only [bCap]; simp only [List.length_cons]
      omega)
  exact (core_unaryId (core_tailW_of hfold)).of_eq fun _ => rfl

/-- If `d ≤ c * Nat.log2 (n + 2)` then `2 ^ d ≤ (n + 2) ^ c`. -/
theorem two_pow_le_pow_of_le_mul_log2 {d c n : Nat} (hd : d ≤ c * Nat.log2 (n + 2)) :
    2 ^ d ≤ (n + 2) ^ c := by
  have hlog : ∀ m : Nat, 1 ≤ m → 2 ^ Nat.log2 m ≤ m := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        intro hm
        cases m with
        | zero => omega
        | succ k =>
            cases k with
            | zero => decide
            | succ r =>
                have hlog_def : Nat.log2 (r + 2) = Nat.log2 ((r + 2) / 2) + 1 := by
                  rw [Nat.log2_def]; simp [show 2 ≤ r + 2 by omega]
                rw [hlog_def, Nat.pow_succ]
                have hih := ih ((r + 2) / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
                omega
  calc 2 ^ d ≤ 2 ^ (c * Nat.log2 (n + 2)) := Nat.pow_le_pow_right (by decide) hd
    _ = (2 ^ Nat.log2 (n + 2)) ^ c := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (n + 2) ^ c := Nat.pow_le_pow_left (hlog (n + 2) (by omega)) c

/-- Encode a `LinearForm R n` as `pairWord (enc L.const) (encodePairList coeffs)`. -/
def encodeLFW {R : Type} (enc : R → Word) (n : Nat) (L : LinearForm R n) : Word :=
  pairWord (enc L.const) (encodePairList ((List.finRange n).map fun i => enc (L.coeffs i)))

/-- Encode a `Depth3ProdGate R n` as `pairWord (enc G.coeff) (encodePairList factors)`. -/
def encodeGateW {R : Type} (enc : R → Word) (n : Nat) (G : Depth3ProdGate R n) : Word :=
  pairWord (enc G.coeff) (encodePairList (G.factors.map (encodeLFW enc n)))

/-- Self-delimiting encoding of `(C : Depth3SPS R n, d)` with `leadingOnes = d`. -/
def encodeDepth3W {R : Type} (enc : R → Word) (n : Nat) (C : Depth3SPS R n) (d : Nat) : Word :=
  pairWord (List.replicate d true)
    (pairWord (List.replicate n true) (encodePairList (C.gates.map (encodeGateW enc n))))

/-- `leadingOnes (encodeDepth3W enc n C d) = d`. -/
@[simp] theorem leadingOnes_encodeDepth3W {R : Type} (enc : R → Word) (n : Nat)
    (C : Depth3SPS R n) (d : Nat) :
    leadingOnes (encodeDepth3W enc n C d) = d :=
  leadingOnes_pairWord_replicate d _

/-- Syntactic validity check for an encoded `LinearForm` relative to scalar check `isSc` and
unary dimension `nU`. -/
def isValidLFW (isSc : Word → Bool) (lfW nU : Word) : Bool :=
  (unpairWord lfW).isSome && isSc (fstWord lfW) &&
    pairListAllW (fun cW _ => isSc cW) (sndWord lfW) [] &&
    !(unaryTailSubW (true :: nU) (sndWord lfW)).isEmpty &&
    (unaryTailSubW nU (sndWord lfW)).isEmpty

/-- Syntactic validity check for an encoded `Depth3ProdGate` relative to `(dU, nU)`. -/
def isValidGateW (isSc : Word → Bool) (gW u : Word) : Bool :=
  (unpairWord gW).isSome && isSc (fstWord gW) &&
    !(unaryTailSubW (true :: fstWord u) (sndWord gW)).isEmpty &&
    pairListAllW (isValidLFW isSc) (sndWord gW) (sndWord u)

/-- Computable syntactic validity check for `encodeDepth3W` inputs relative to scalar check `isSc`. -/
def isValidDepth3W (isSc : Word → Bool) (w : Word) : Bool :=
  let dU := fstWord w
  let rest := sndWord w
  (unpairWord w).isSome && isAllTrueW dU &&
    (unpairWord rest).isSome && isAllTrueW (fstWord rest) &&
    pairListAllW (isValidGateW isSc) (sndWord rest) (pairWord dU (fstWord rest))

/-- `CorePolyTimeFn` closure for `isValidDepth3W`. -/
theorem core_isValidDepth3W_of {isSc : Word → Bool} {f : Word → Word}
    (hSc : CorePolyTimeFn (fun p => [isSc p])) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isValidDepth3W isSc (f u)]) := by
  have hLF : CorePolyTimeFn (fun p => [isValidLFW isSc (fstWord p) (sndWord p)]) :=
    core_andW (core_andW (core_andW (core_andW
      (core_unpair_isSome_of core_fst) (core_comp hSc (core_fst_of core_fst)))
      (core_pairListAllW_of (core_snd_of core_fst) (core_const []) (core_comp hSc core_fst)))
      (core_notW (core_isNil_of (core_unaryTailSubW_of (core_consBit_of core_snd true)
        (core_snd_of core_fst)))))
      (core_isNil_of (core_unaryTailSubW_of core_snd (core_snd_of core_fst)))
  have hGate : CorePolyTimeFn (fun p => [isValidGateW isSc (fstWord p) (sndWord p)]) :=
    core_andW (core_andW (core_andW
      (core_unpair_isSome_of core_fst) (core_comp hSc (core_fst_of core_fst)))
      (core_notW (core_isNil_of (core_unaryTailSubW_of
        (core_consBit_of (core_fst_of core_snd) true) (core_snd_of core_fst)))))
      (core_pairListAllW_of (core_snd_of core_fst) (core_snd_of core_snd) hLF)
  have hd := core_fst_of hf
  have hr := core_snd_of hf
  have hn := core_fst_of hr
  exact (core_andW (core_andW (core_andW (core_andW
    (core_unpair_isSome_of hf) (core_isAllTrueW_of hd))
    (core_unpair_isSome_of hr)) (core_isAllTrueW_of hn))
    (core_pairListAllW_of (core_snd_of hr) (core_pair hd hn) hGate)).of_eq fun _ => rfl

/-- Decode a linear form word `lfW` into `LinearForm R n`. -/
def decodeLF {R : Type} (dec : Word → R) (n : Nat) (lfW : Word) : LinearForm R n where
  const := dec (fstWord lfW)
  coeffs := fun i => dec (((decodePairList (sndWord lfW)).getD []).getD i.val [])

/-- Decode a product gate word `gW` into `Depth3ProdGate R n`. -/
def decodeGate {R : Type} (dec : Word → R) (n : Nat) (gW : Word) : Depth3ProdGate R n where
  coeff := dec (fstWord gW)
  factors := ((decodePairList (sndWord gW)).getD []).map (decodeLF dec n)

/-- Total decoder from binary words to `Σ n, Depth3SPS R n × Nat`. -/
def decodeDepth3 {R : Type} (dec : Word → R) (w : Word) :
    Sigma (fun n => Depth3SPS R n × Nat) :=
  let d := (fstWord w).length
  let n := (fstWord (sndWord w)).length
  ⟨n, { gates := ((decodePairList (sndWord (sndWord w))).getD []).map (decodeGate dec n) }, d⟩

/-- Every word passing `isValidDepth3W` decodes to a circuit satisfying `HasProdDegreeBound`. -/
theorem isValidDepth3W_hasProdDegreeBound {R : Type} (isSc : Word → Bool) (dec : Word → R)
    {w : Word} (hv : isValidDepth3W isSc w = true) :
    (decodeDepth3 dec w).2.1.HasProdDegreeBound (decodeDepth3 dec w).2.2 := by
  dsimp only [isValidDepth3W] at hv; simp only [Bool.and_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨_, hdAll⟩, _⟩, _⟩, hgs⟩
  have hdEq : fstWord w = List.replicate (fstWord w).length true := (isAllTrueW_iff _).mp hdAll
  rw [pairListAllW_iff] at hgs
  rcases hgs with ⟨gs, hgsEq, hgsAll⟩
  intro G hG; dsimp only [Depth3SPS.HasProdDegreeBound, decodeDepth3, Depth3SPS.gates] at hG ⊢
  rw [hgsEq, decodePairList_encode, Option.getD_some] at hG
  rcases List.mem_map.mp hG with ⟨gW, hgMem, hgEq⟩
  rw [← hgEq]
  have hgV := hgsAll gW hgMem
  dsimp only [isValidGateW] at hgV; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgV
  rw [fstWord_pairWord, hdEq] at hgV
  rcases (pairListAllW_iff _ _ _).mp hgV.2 with ⟨lfs, hlfsEq, _⟩
  dsimp only [decodeGate]; rw [hlfsEq, decodePairList_encode, Option.getD_some, List.length_map]
  have hTail := hgV.1.2
  rw [hlfsEq, show true :: List.replicate (fstWord w).length true =
      List.replicate ((fstWord w).length + 1) true from rfl] at hTail
  by_contra hlt
  rw [(unaryTailSubW_isEmpty_iff ((fstWord w).length + 1) lfs).mpr (by omega)] at hTail
  cases hTail

/-- Abstract word-encoded ring model with additive magnitude bit-length (`[P2-ACDM18-Q-BITLENGTH]`). -/
structure WordRingModel (R : Type) [CommRing R] where
  isCanon : Word → Bool
  decode : Word → R
  magLen : Word → Nat
  zeroW : Word
  oneW : Word
  isZeroW : Word → Bool
  negW : Word → Word
  conjW : Word → Word
  addW : Word → Word → Word
  mulW : Word → Word → Word
  conjHom : R →+* R
  lenScale : Nat
  lenOff : Nat
  magLen_le_length : ∀ w, magLen w ≤ w.length
  canon_len_le : ∀ {w}, isCanon w = true → w.length ≤ lenScale * magLen w + lenOff
  zero_spec : isCanon zeroW = true ∧ decode zeroW = 0 ∧ magLen zeroW ≤ 5
  one_spec : isCanon oneW = true ∧ decode oneW = 1 ∧ magLen oneW ≤ 5
  isZero_iff : ∀ {w}, isCanon w = true → (isZeroW w = true ↔ decode w = 0)
  neg_spec : ∀ {w}, isCanon w = true →
    isCanon (negW w) = true ∧ decode (negW w) = -decode w ∧ magLen (negW w) ≤ magLen w
  conj_spec : ∀ {w}, isCanon w = true →
    isCanon (conjW w) = true ∧ decode (conjW w) = conjHom (decode w) ∧ magLen (conjW w) ≤ magLen w
  add_spec : ∀ {a b}, isCanon a = true → isCanon b = true →
    isCanon (addW a b) = true ∧ decode (addW a b) = decode a + decode b ∧
    magLen (addW a b) ≤ magLen a + magLen b + 1
  mul_spec : ∀ {a b}, isCanon a = true → isCanon b = true →
    isCanon (mulW a b) = true ∧ decode (mulW a b) = decode a * decode b ∧
    magLen (mulW a b) ≤ magLen a + magLen b + 1

/-- Bundle of `CorePolyTimeFn` implementations for a `WordRingModel R`. -/
structure WordRingCore {R : Type} [CommRing R] (M : WordRingModel R) where
  core_isCanon : ∀ {f : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn (fun u => [M.isCanon (f u)])
  core_isZero : ∀ {f : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn (fun u => [M.isZeroW (f u)])
  core_neg : ∀ {f : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn (fun u => M.negW (f u))
  core_conj : ∀ {f : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn (fun u => M.conjW (f u))
  core_add : ∀ {fa fb : Word → Word},
    CorePolyTimeFn fa → CorePolyTimeFn fb → CorePolyTimeFn (fun u => M.addW (fa u) (fb u))
  core_mul : ∀ {fa fb : Word → Word},
    CorePolyTimeFn fa → CorePolyTimeFn fb → CorePolyTimeFn (fun u => M.mulW (fa u) (fb u))

/-- Guarded negation returning `zeroW` on malformed words (`CorePolyTimeFn`-total). -/
def WordRingModel.sNeg {R : Type} [CommRing R] (M : WordRingModel R) (a : Word) : Word :=
  if M.isCanon a then M.negW a else M.zeroW

/-- Guarded addition returning `zeroW` on malformed words (`CorePolyTimeFn`-total). -/
def WordRingModel.sAdd {R : Type} [CommRing R] (M : WordRingModel R) (a b : Word) : Word :=
  if M.isCanon a && M.isCanon b then M.addW a b else M.zeroW

/-- Guarded multiplication returning `zeroW` on malformed words (`CorePolyTimeFn`-total). -/
def WordRingModel.sMul {R : Type} [CommRing R] (M : WordRingModel R) (a b : Word) : Word :=
  if M.isCanon a && M.isCanon b then M.mulW a b else M.zeroW

/-- Unconditional canonicality and `magLen` bounds for `sNeg`, `sAdd`, `sMul`. -/
theorem WordRingModel.sOps_raw {R : Type} [CommRing R] (M : WordRingModel R) (a b : Word) :
    (M.isCanon (M.sNeg a) = true ∧ M.magLen (M.sNeg a) ≤ M.magLen a + 5) ∧
    (M.isCanon (M.sAdd a b) = true ∧ M.magLen (M.sAdd a b) ≤ M.magLen a + M.magLen b + 5) ∧
    (M.isCanon (M.sMul a b) = true ∧ M.magLen (M.sMul a b) ≤ M.magLen a + M.magLen b + 5) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [WordRingModel.sNeg]; split_ifs with h
    · exact ⟨(M.neg_spec h).1, le_trans (M.neg_spec h).2.2 (by omega)⟩
    · exact ⟨M.zero_spec.1, le_trans M.zero_spec.2.2 (by omega)⟩
  · dsimp only [WordRingModel.sAdd]; split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact ⟨(M.add_spec h.1 h.2).1, le_trans (M.add_spec h.1 h.2).2.2 (by omega)⟩
    · exact ⟨M.zero_spec.1, le_trans M.zero_spec.2.2 (by omega)⟩
  · dsimp only [WordRingModel.sMul]; split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact ⟨(M.mul_spec h.1 h.2).1, le_trans (M.mul_spec h.1 h.2).2.2 (by omega)⟩
    · exact ⟨M.zero_spec.1, le_trans M.zero_spec.2.2 (by omega)⟩

/-- `CorePolyTimeFn` closures for `sNeg`, `sAdd`, `sMul`. -/
theorem WordRingCore.core_sOps {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) :
    (∀ {f : Word → Word}, CorePolyTimeFn f → CorePolyTimeFn (fun u => M.sNeg (f u))) ∧
    (∀ {fa fb : Word → Word},
      CorePolyTimeFn fa → CorePolyTimeFn fb → CorePolyTimeFn (fun u => M.sAdd (fa u) (fb u))) ∧
    (∀ {fa fb : Word → Word},
      CorePolyTimeFn fa → CorePolyTimeFn fb → CorePolyTimeFn (fun u => M.sMul (fa u) (fb u))) := by
  refine ⟨fun hf => (core_iteBool (CM.core_isCanon hf) (CM.core_neg hf) (core_const M.zeroW)).of_eq
      fun _ => rfl,
    fun ha hb => (core_iteBool (core_andW (CM.core_isCanon ha) (CM.core_isCanon hb))
      (CM.core_add ha hb) (core_const M.zeroW)).of_eq fun _ => rfl,
    fun ha hb => (core_iteBool (core_andW (CM.core_isCanon ha) (CM.core_isCanon hb))
      (CM.core_mul ha hb) (core_const M.zeroW)).of_eq fun _ => rfl⟩

private def opFoldStep (op : Word → Word → Word) (cond : Word → Word → Bool)
    (term : Word → Word → Word) (item acc u : Word) : Word :=
  if cond item u then op acc (term item u) else acc

/-- Generic `CorePolyTimeFn` closure for any conditional `pairListStateFoldl` fold over `M` ops. -/
theorem core_pairListStateOp_of {R : Type} [CommRing R] {M : WordRingModel R}
    (op : Word → Word → Word) (initW : Word)
    (hinitC : M.isCanon initW = true) (hinitM : M.magLen initW ≤ 5)
    (hopC : ∀ {fa fb : Word → Word},
      CorePolyTimeFn fa → CorePolyTimeFn fb → CorePolyTimeFn (fun u => op (fa u) (fb u)))
    (hopRaw : ∀ a b, M.isCanon (op a b) = true ∧ M.magLen (op a b) ≤ M.magLen a + M.magLen b + 5)
    {xsFn : Word → Word} {cond : Word → Word → Bool} {term : Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn)
    (hc : CorePolyTimeFn (fun p => [cond (fstWord p) (sndWord p)]))
    (ht : CorePolyTimeFn (fun p => term (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun v => pairListStateFoldl
      (fun item acc u => if cond item u then op acc (term item u) else acc)
      (xsFn v) initW v) := by
  obtain ⟨cX, kX, _, hX⟩ := core_out_bound hxs
  obtain ⟨cT, kT, _, hT⟩ := core_out_bound ht
  let C0 := 2 * max cX 1 + 4
  let C1 := cT * C0 ^ kT + 5
  let K1 := kX + kT * max kX 1
  let Cfin := M.lenScale * (max cX 1 * C1 + 5) + M.lenOff
  have hiu : CorePolyTimeFn (fun p => pairWord (fstWord p) (sndWord (sndWord p))) :=
    core_pair core_fst (core_snd_of core_snd)
  have hCondP : CorePolyTimeFn (fun p => [cond (fstWord p) (sndWord (sndWord p))]) :=
    (core_comp hc hiu).of_eq fun _ => by simp
  have hTermP : CorePolyTimeFn (fun p => term (fstWord p) (sndWord (sndWord p))) :=
    (core_comp ht hiu).of_eq fun _ => by simp
  have hStep : CorePolyTimeFn (fun p =>
      opFoldStep op cond term (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hCondP (hopC (core_fst_of core_snd) hTermP) (core_fst_of core_snd)).of_eq
      fun _ => rfl
  refine (core_pairListStateFoldl hxs (core_const initW) hStep
    (fun v st remLen => M.isCanon st = true ∧
      M.magLen st ≤ ((xsFn v).length - remLen) * (C1 * (v.length + 1) ^ (kT * max kX 1)) + 5)
    Cfin K1
    (fun _ => ⟨hinitC, by simp [hinitM]⟩)
    (fun v st remLen _ ⟨hcan, hmag⟩ => by
      refine le_trans (M.canon_len_le hcan) ?_
      have hlenX : (xsFn v).length - remLen ≤ max cX 1 * (v.length + 1) ^ kX :=
        le_trans (Nat.sub_le _ _) (le_trans (hX v) (Nat.mul_le_mul_right _ (le_max_left cX 1)))
      have hpow_le : (v.length + 1) ^ kX * (v.length + 1) ^ (kT * max kX 1) =
          (v.length + 1) ^ K1 := by
        rw [← pow_add]
      have h1p : 1 ≤ (v.length + 1) ^ K1 := Nat.pow_pos (by omega)
      have hmul1 : ((xsFn v).length - remLen) * (C1 * (v.length + 1) ^ (kT * max kX 1)) ≤
          max cX 1 * C1 * (v.length + 1) ^ K1 := by
        calc ((xsFn v).length - remLen) * (C1 * (v.length + 1) ^ (kT * max kX 1))
            ≤ (max cX 1 * (v.length + 1) ^ kX) * (C1 * (v.length + 1) ^ (kT * max kX 1)) :=
              Nat.mul_le_mul_right _ hlenX
          _ = max cX 1 * C1 * ((v.length + 1) ^ kX * (v.length + 1) ^ (kT * max kX 1)) := by ring
          _ = max cX 1 * C1 * (v.length + 1) ^ K1 := by rw [hpow_le]
      have hC : Cfin * (v.length + 1) ^ K1 =
          M.lenScale * (max cX 1 * C1 * (v.length + 1) ^ K1 + 5 * (v.length + 1) ^ K1) +
            M.lenOff * (v.length + 1) ^ K1 := by
        dsimp only [Cfin]; ring
      rw [hC]
      have h5 : 5 ≤ 5 * (v.length + 1) ^ K1 := Nat.le_mul_of_pos_right 5 h1p
      have ho : M.lenOff ≤ M.lenOff * (v.length + 1) ^ K1 := Nat.le_mul_of_pos_right _ h1p
      have hs : M.lenScale * M.magLen st ≤
          M.lenScale * (max cX 1 * C1 * (v.length + 1) ^ K1 + 5 * (v.length + 1) ^ K1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega)
    (fun v item st remLen remNext hstepLen hremLe ⟨hcan, hmag⟩ => by
      dsimp only [opFoldStep]; split_ifs
      · have Npos : 1 ≤ v.length + 1 := by omega
        have hit : item.length ≤ max cX 1 * (v.length + 1) ^ max kX 1 :=
          le_trans (le_trans (show item.length ≤ remLen by omega) (le_trans hremLe (hX v)))
            (Nat.mul_le_mul (le_max_left cX 1) (Nat.pow_le_pow_right Npos (le_max_left kX 1)))
        have hv1 : v.length ≤ 1 * (v.length + 1) ^ max kX 1 := by
          have := Nat.pow_le_pow_right Npos (show 1 ≤ max kX 1 by omega)
          rw [pow_one] at this; omega
        have hpair : (pairWord item v).length + 1 ≤ C0 * (v.length + 1) ^ max kX 1 := by
          rw [pairWord_length]
          have h1 : 1 ≤ (v.length + 1) ^ max kX 1 := Nat.pow_pos Npos
          calc 2 * item.length + v.length + 1 + 1
              ≤ 2 * (max cX 1 * (v.length + 1) ^ max kX 1) +
                  1 * (v.length + 1) ^ max kX 1 + 2 * (v.length + 1) ^ max kX 1 := by omega
            _ ≤ C0 * (v.length + 1) ^ max kX 1 := by
                have : (2 * max cX 1 + 1 + 2) ≤ C0 := by dsimp only [C0]; omega
                calc 2 * (max cX 1 * (v.length + 1) ^ max kX 1) +
                      1 * (v.length + 1) ^ max kX 1 + 2 * (v.length + 1) ^ max kX 1
                    = (2 * max cX 1 + 1 + 2) * (v.length + 1) ^ max kX 1 := by ring
                  _ ≤ C0 * (v.length + 1) ^ max kX 1 := Nat.mul_le_mul_right _ this
        have ht1 : M.magLen (term item v) + 5 ≤ C1 * (v.length + 1) ^ (kT * max kX 1) := by
          have htm := le_trans (M.magLen_le_length _) (hT (pairWord item v))
          simp only [fstWord_pairWord, sndWord_pairWord] at htm
          have hp2 : cT * ((pairWord item v).length + 1) ^ kT ≤
              cT * C0 ^ kT * (v.length + 1) ^ (kT * max kX 1) := by
            have hpl := Nat.mul_le_mul_left cT (Nat.pow_le_pow_left hpair kT)
            rw [mul_pow, ← pow_mul, Nat.mul_comm (max kX 1) kT] at hpl
            simpa [mul_assoc] using hpl
          have h5 : 5 ≤ 5 * (v.length + 1) ^ (kT * max kX 1) :=
            Nat.le_mul_of_pos_right 5 (Nat.pow_pos Npos)
          dsimp only [C1]; rw [add_mul]; omega
        have hstepIdx : (xsFn v).length - remLen + 1 ≤ (xsFn v).length - remNext := by omega
        have hraw := hopRaw st (term item v)
        refine ⟨hraw.1, ?_⟩
        calc M.magLen (op st (term item v))
            ≤ M.magLen st + (M.magLen (term item v) + 5) := by have := hraw.2; omega
          _ ≤ ((xsFn v).length - remLen) * (C1 * (v.length + 1) ^ (kT * max kX 1)) + 5 +
                C1 * (v.length + 1) ^ (kT * max kX 1) := Nat.add_le_add hmag ht1
          _ = ((xsFn v).length - remLen + 1) * (C1 * (v.length + 1) ^ (kT * max kX 1)) + 5 := by ring
          _ ≤ ((xsFn v).length - remNext) * (C1 * (v.length + 1) ^ (kT * max kX 1)) + 5 :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ hstepIdx) 5
      · exact ⟨hcan, le_trans hmag (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 5)⟩)).of_eq
    fun v => pairListStateFoldl_congr fun _ _ => rfl

/-- Relation matching an encoded homogeneous linear form `fW` against `f : Fin m → R` (`magLen ≤ B`). -/
def HomogLFRel {R : Type} [CommRing R] (M : WordRingModel R) (B : Nat) {m : Nat}
    (fW : Word) (f : Fin m → R) : Prop :=
  ∃ cs : List Word, fW = encodePairList cs ∧ cs.length = m ∧
    ∀ i : Fin m, M.isCanon (cs.getD i.val []) = true ∧
      M.decode (cs.getD i.val []) = f i ∧ M.magLen (cs.getD i.val []) ≤ B

/-- Relation matching an encoded `HomogDepth3Gate R m d` against `gW` (`magLen ≤ B`). -/
def HomogGateRel {R : Type} [CommRing R] (M : WordRingModel R) (B : Nat) {m d : Nat}
    (gW : Word) (G : HomogDepth3Gate R m d) : Prop :=
  M.isCanon (fstWord gW) = true ∧ M.decode (fstWord gW) = G.coeff ∧ M.magLen (fstWord gW) ≤ B ∧
  ∃ fs : List Word, sndWord gW = encodePairList fs ∧ fs.length = d ∧
    ∀ j : Fin d, HomogLFRel M B (fs.getD j.val []) (G.factors j)

/-- Relation matching an encoded gate list `gsW` against `C : HomogDepth3SPS R m d` (`magLen ≤ B`). -/
def HomogGatesRel {R : Type} [CommRing R] (M : WordRingModel R) (B : Nat) {m d : Nat}
    (gsW : Word) (C : HomogDepth3SPS R m d) : Prop :=
  ∃ gWs : List Word, gsW = encodePairList gWs ∧ List.Forall₂ (HomogGateRel M B) gWs C.gates

/-- Scalar magnitude bit-length bound `≤ B` across all coefficients in an encoded `Depth3SPS`. -/
def Depth3WordsMagLe (mag : Word → Nat) (B : Nat) (gsW : Word) : Prop :=
  ∀ gWs, gsW = encodePairList gWs → ∀ gW ∈ gWs,
    mag (fstWord gW) ≤ B ∧ ∀ lfWs, sndWord gW = encodePairList lfWs → ∀ lfW ∈ lfWs,
      mag (fstWord lfW) ≤ B ∧ ∀ cs, sndWord lfW = encodePairList cs → ∀ c ∈ cs, mag c ≤ B

/-- Pad a linear form word `(const, coeffs)` to homogeneous vector `[coeffs..., const]`. -/
def padLFW (lfW : Word) : Word :=
  pairListConcatW (sndWord lfW) (pairWord (fstWord lfW) [])

/-- Homogeneous unit vector `[0, ..., 0, 1]` of length `nU.length + 1`. -/
def padOneVecW (zeroW oneW nU : Word) : Word :=
  pairListConcatW (pairListReplicateW nU zeroW) (pairWord oneW [])

/-- Pad an encoded `Depth3ProdGate` word to degree `dU.length` over `nU.length + 1` variables. -/
def padGateW (zeroW oneW dU nU gW : Word) : Word :=
  pairWord (fstWord gW)
    (pairListConcatW (pairListMap2W (fun lfW _ => padLFW lfW) (sndWord gW) [])
      (pairListReplicateW (unaryTailSubW dU (sndWord gW)) (padOneVecW zeroW oneW nU)))

/-- Homogenize and pad an entire encoded `Depth3SPS` gate list. -/
def padGatesW (zeroW oneW dU nU gsW : Word) : Word :=
  pairListMap2W (fun gW u => padGateW zeroW oneW (fstWord u) (sndWord u) gW) gsW (pairWord dU nU)

/-- Map scalar transform `f` over every scalar inside an encoded raw `Depth3SPS` gate list. -/
def mapRawGatesW (f : Word → Word) (gsW : Word) : Word :=
  pairListMap2W (fun gW _ => pairWord (f (fstWord gW))
    (pairListMap2W (fun lfW _ => pairWord (f (fstWord lfW))
      (pairListMap2W (fun cW _ => f cW) (sndWord lfW) [])) (sndWord gW) [])) gsW []

/-- Map scalar transform `f` over every scalar inside a padded homogeneous gate list. -/
def mapHomogGatesW (f : Word → Word) (gsW : Word) : Word :=
  pairListMap2W (fun gW _ => pairWord (f (fstWord gW))
    (pairListMap2W (fun lfW _ => pairListMap2W (fun cW _ => f cW) lfW []) (sndWord gW) [])) gsW []

/-- `CorePolyTimeFn` closures for `padGatesW`, `mapRawGatesW`, and `mapHomogGatesW`. -/
theorem core_padAndMapGatesW_of {zeroW oneW : Word} {f : Word → Word}
    (hf : ∀ {g : Word → Word}, CorePolyTimeFn g → CorePolyTimeFn (fun u => f (g u))) :
    (∀ {fd fn fg}, CorePolyTimeFn fd → CorePolyTimeFn fn → CorePolyTimeFn fg →
      CorePolyTimeFn (fun u => padGatesW zeroW oneW (fd u) (fn u) (fg u))) ∧
    (∀ {fg}, CorePolyTimeFn fg → CorePolyTimeFn (fun u => mapRawGatesW f (fg u))) ∧
    (∀ {fg}, CorePolyTimeFn fg → CorePolyTimeFn (fun u => mapHomogGatesW f (fg u))) := by
  have hf2 : CorePolyTimeFn (fun p => f (fstWord p)) := (hf core_fst).of_eq fun _ => rfl
  refine ⟨fun {fd fn fg} hd hn hg => ?_, fun {fg} hg => ?_, fun {fg} hg => ?_⟩
  · have hPadLF : CorePolyTimeFn (fun p => padLFW (fstWord p)) :=
      core_pairListConcatW_of (core_snd_of core_fst) (core_pair (core_fst_of core_fst) (core_const []))
    have hPadLFMap := core_pairListMap2W_of (f := fun lfW _ => padLFW lfW)
      (core_snd_of core_fst) (core_const []) hPadLF
    have hOne := core_pairListConcatW_of
      (core_pairListReplicateW_of (core_snd_of core_snd) (core_const zeroW))
      (core_const (pairWord oneW []))
    have hPadG : CorePolyTimeFn (fun p =>
        padGateW zeroW oneW (fstWord (sndWord p)) (sndWord (sndWord p)) (fstWord p)) :=
      core_pair (core_fst_of core_fst) (core_pairListConcatW_of hPadLFMap
        (core_pairListReplicateW_of
          (core_unaryTailSubW_of (core_fst_of core_snd) (core_snd_of core_fst)) hOne))
    exact (core_pairListMap2W_of
      (f := fun gW u => padGateW zeroW oneW (fstWord u) (sndWord u) gW)
      hg (core_pair hd hn) hPadG).of_eq fun _ => rfl
  · have hcList := core_pairListMap2W_of (f := fun cW _ => f cW)
      (core_snd_of core_fst) (core_const []) hf2
    have hlf : CorePolyTimeFn (fun p => pairWord (f (fstWord (fstWord p)))
        (pairListMap2W (fun cW _ => f cW) (sndWord (fstWord p)) [])) :=
      core_pair (hf (core_fst_of core_fst)) hcList
    have hlfList := core_pairListMap2W_of (f := fun lfW _ =>
        pairWord (f (fstWord lfW)) (pairListMap2W (fun cW _ => f cW) (sndWord lfW) []))
      (core_snd_of core_fst) (core_const []) hlf
    have hgGate : CorePolyTimeFn (fun p => pairWord (f (fstWord (fstWord p)))
        (pairListMap2W (fun lfW _ => pairWord (f (fstWord lfW))
          (pairListMap2W (fun cW _ => f cW) (sndWord lfW) [])) (sndWord (fstWord p)) [])) :=
      core_pair (hf (core_fst_of core_fst)) hlfList
    exact (core_pairListMap2W_of (f := fun gW _ => pairWord (f (fstWord gW))
        (pairListMap2W (fun lfW _ => pairWord (f (fstWord lfW))
          (pairListMap2W (fun cW _ => f cW) (sndWord lfW) [])) (sndWord gW) []))
      hg (core_const []) hgGate).of_eq fun _ => rfl
  · have hcList := core_pairListMap2W_of (f := fun cW _ => f cW) core_fst (core_const []) hf2
    have hlfList := core_pairListMap2W_of
      (f := fun lfW _ => pairListMap2W (fun cW _ => f cW) lfW [])
      (core_snd_of core_fst) (core_const []) hcList
    have hgGate : CorePolyTimeFn (fun p => pairWord (f (fstWord (fstWord p)))
        (pairListMap2W (fun lfW _ => pairListMap2W (fun cW _ => f cW) lfW [])
          (sndWord (fstWord p)) [])) :=
      core_pair (hf (core_fst_of core_fst)) hlfList
    exact (core_pairListMap2W_of (f := fun gW _ => pairWord (f (fstWord gW))
        (pairListMap2W (fun lfW _ => pairListMap2W (fun cW _ => f cW) lfW [])
          (sndWord gW) []))
      hg (core_const []) hgGate).of_eq fun _ => rfl

/-- Inner dot product of two encoded homogeneous linear forms `f1W, f2W`. -/
def ryserDotW {R : Type} [CommRing R] (M : WordRingModel R) (f1W f2W : Word) : Word :=
  pairListStateFoldl
    (fun item acc u =>
      M.sAdd acc (M.sMul (sndWord item) (listNthW (fstWord item) (pairWord [] (sndWord u)))))
    (PNP.BinarySATToCanonicalCNF.pairListZipIdxW f1W) M.zeroW (pairWord f1W f2W)

/-- Subset sum `∑_{j ∈ S} ryserDotW M f1W (fs2W[j])`. -/
def ryserRowSumW {R : Type} [CommRing R] (M : WordRingModel R) (maskW f1W fs2W : Word) : Word :=
  pairListStateFoldl
    (fun item acc u =>
      if bitmaskContainsB (false :: fstWord u) (fstWord item) then
        M.sAdd acc (ryserDotW M (fstWord (sndWord u)) (sndWord item))
      else acc)
    (PNP.BinarySATToCanonicalCNF.pairListZipIdxW fs2W) M.zeroW (pairWord maskW (pairWord f1W fs2W))

/-- Subset product `∏_{i} ryserRowSumW M maskW (fs1W[i]) fs2W`. -/
def ryserGateProdW {R : Type} [CommRing R] (M : WordRingModel R) (maskW fs1W fs2W : Word) : Word :=
  pairListStateFoldl
    (fun f1W acc u => M.sMul acc (ryserRowSumW M (fstWord u) f1W (sndWord (sndWord u))))
    fs1W M.oneW (pairWord maskW (pairWord fs1W fs2W))

/-- Single Ryser subset step updating bitmask counter and signed accumulator. -/
def ryserBaseStep {R : Type} [CommRing R] (M : WordRingModel R)
    (dU fs1W fs2W st : Word) : Word :=
  let maskW := fstWord st
  let term := ryserGateProdW M maskW fs1W fs2W
  let signed := if bitmaskCardParityB dU maskW then M.sNeg term else term
  pairWord (addNatB maskW [true]) (M.sAdd (sndWord st) signed)

/-- Sum Ryser signed products over `pow2U.length = 2 ^ d` masks. -/
def ryserBaseW {R : Type} [CommRing R] (M : WordRingModel R)
    (dU pow2U fs1W fs2W : Word) : Word :=
  sndWord ((List.range pow2U.length).foldl
    (fun st _ => ryserBaseStep M dU fs1W fs2W st) (pairWord [] M.zeroW))

/-- Single gate-pair contribution `c1 * c2 * ryserBaseW`. -/
def ryserGateW {R : Type} [CommRing R] (M : WordRingModel R) (dU pow2U g1W g2W : Word) : Word :=
  M.sMul (M.sMul (fstWord g1W) (fstWord g2W))
    (ryserBaseW M dU pow2U (sndWord g1W) (sndWord g2W))

/-- Inner sum fixing left homogeneous gate `g1W` against right gate list `gs2W`. -/
def ryserInnerW {R : Type} [CommRing R] (M : WordRingModel R)
    (dU pow2U g1W gs2W : Word) : Word :=
  pairListStateFoldl
    (fun g2W acc2 u2 => M.sAdd acc2
      (ryserGateW M (fstWord u2) (fstWord (sndWord u2)) (fstWord (sndWord (sndWord u2))) g2W))
    gs2W M.zeroW (pairWord dU (pairWord pow2U (pairWord g1W gs2W)))

/-- Full double sum over two homogeneous gate lists `gs1W, gs2W`. -/
def ryserCircuitEvalW {R : Type} [CommRing R] (M : WordRingModel R)
    (dU pow2U gs1W gs2W : Word) : Word :=
  pairListStateFoldl
    (fun g1W acc u => M.sAdd acc
      (ryserInnerW M (fstWord u) (fstWord (sndWord u)) g1W (sndWord (sndWord (sndWord u)))))
    gs1W M.zeroW (pairWord dU (pairWord pow2U (pairWord gs1W gs2W)))

private theorem core_ryserDotW_of {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) {f1 f2 : Word → Word}
    (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2) :
    CorePolyTimeFn (fun u => ryserDotW M (f1 u) (f2 u)) := by
  have hs := CM.core_sOps
  have hrawA : ∀ a b, M.isCanon (M.sAdd a b) = true ∧
      M.magLen (M.sAdd a b) ≤ M.magLen a + M.magLen b + 5 := fun a b => (M.sOps_raw a b).2.1
  have hfold := core_pairListStateOp_of M.sAdd M.zeroW M.zero_spec.1 M.zero_spec.2.2 hs.2.1 hrawA
    (xsFn := fun p => PNP.BinarySATToCanonicalCNF.pairListZipIdxW (fstWord p))
    (cond := fun _ _ => true)
    (term := fun item u => M.sMul (sndWord item) (listNthW (fstWord item) (pairWord [] (sndWord u))))
    (PNP.BinarySATToCanonicalCNF.core_pairListZipIdxW_of core_fst)
    (core_const [true])
    (hs.2.2 (core_snd_of core_fst)
      (core_listNthW_of (core_fst_of core_fst) (core_pair (core_const []) (core_snd_of core_snd))))
  exact (core_comp hfold (core_pair h1 h2)).of_eq fun u => by
    dsimp only [ryserDotW]; simp only [fstWord_pairWord, ↓reduceIte]

private theorem core_ryserRowSumW_of {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) {fm f1 f2s : Word → Word}
    (hm : CorePolyTimeFn fm) (h1 : CorePolyTimeFn f1) (h2s : CorePolyTimeFn f2s) :
    CorePolyTimeFn (fun u => ryserRowSumW M (fm u) (f1 u) (f2s u)) := by
  have hs := CM.core_sOps
  have hrawA : ∀ a b, M.isCanon (M.sAdd a b) = true ∧
      M.magLen (M.sAdd a b) ≤ M.magLen a + M.magLen b + 5 := fun a b => (M.sOps_raw a b).2.1
  have hfold := core_pairListStateOp_of M.sAdd M.zeroW M.zero_spec.1 M.zero_spec.2.2 hs.2.1 hrawA
    (xsFn := fun p => PNP.BinarySATToCanonicalCNF.pairListZipIdxW (sndWord (sndWord p)))
    (cond := fun item u => bitmaskContainsB (false :: fstWord u) (fstWord item))
    (term := fun item u => ryserDotW M (fstWord (sndWord u)) (sndWord item))
    (PNP.BinarySATToCanonicalCNF.core_pairListZipIdxW_of (core_snd_of core_snd))
    (core_bitmaskContainsB_of (core_consBit_of (core_fst_of core_snd) false) (core_fst_of core_fst))
    (core_ryserDotW_of CM (core_fst_of (core_snd_of core_snd)) (core_snd_of core_fst))
  exact (core_comp hfold (core_pair hm (core_pair h1 h2s))).of_eq fun u => by
    dsimp only [ryserRowSumW]; simp only [sndWord_pairWord]

private theorem core_ryserGateProdW_of {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) {fm f1s f2s : Word → Word}
    (hm : CorePolyTimeFn fm) (h1s : CorePolyTimeFn f1s) (h2s : CorePolyTimeFn f2s) :
    CorePolyTimeFn (fun u => ryserGateProdW M (fm u) (f1s u) (f2s u)) := by
  have hs := CM.core_sOps
  have hrawM : ∀ a b, M.isCanon (M.sMul a b) = true ∧
      M.magLen (M.sMul a b) ≤ M.magLen a + M.magLen b + 5 := fun a b => (M.sOps_raw a b).2.2
  have hfold := core_pairListStateOp_of M.sMul M.oneW M.one_spec.1 M.one_spec.2.2 hs.2.2 hrawM
    (xsFn := fun p => fstWord (sndWord p))
    (cond := fun _ _ => true)
    (term := fun f1W u => ryserRowSumW M (fstWord u) f1W (sndWord (sndWord u)))
    (core_fst_of core_snd)
    (core_const [true])
    (core_ryserRowSumW_of CM (core_fst_of core_snd) core_fst (core_snd_of (core_snd_of core_snd)))
  exact (core_comp hfold (core_pair hm (core_pair h1s h2s))).of_eq fun u => by
    dsimp only [ryserGateProdW]; simp only [fstWord_pairWord, sndWord_pairWord, ↓reduceIte]

private theorem core_ryserBaseW_of {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) {fd fp f1s f2s : Word → Word}
    (hd : CorePolyTimeFn fd) (hp : CorePolyTimeFn fp)
    (h1s : CorePolyTimeFn f1s) (h2s : CorePolyTimeFn f2s) :
    CorePolyTimeFn (fun u => ryserBaseW M (fd u) (fp u) (f1s u) (f2s u)) := by
  have hs := CM.core_sOps
  have hGP : CorePolyTimeFn (fun p =>
      ryserGateProdW M (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_ryserGateProdW_of CM core_fst (core_fst_of core_snd) (core_snd_of core_snd)
  obtain ⟨cG, kG, _, hG⟩ := core_out_bound hGP
  let C0 := cG * 6 ^ kG + 10
  let K1 := kG + 1
  let Cfin := 4 + M.lenScale * (C0 + 5) + M.lenOff
  have hStep : CorePolyTimeFn (fun q =>
      ryserBaseStep M (fstWord (fstWord q)) (fstWord (sndWord (sndWord (fstWord q))))
        (sndWord (sndWord (sndWord (fstWord q)))) (sndWord (sndWord q))) := by
    have hq := core_fst; have hst := core_snd_of core_snd; have hmask := core_fst_of hst
    have hgp := core_ryserGateProdW_of CM hmask
      (core_fst_of (core_snd_of (core_snd_of hq))) (core_snd_of (core_snd_of (core_snd_of hq)))
    have hsgn := core_iteBool (core_bitmaskCardParityB_of (core_fst_of hq) hmask) (hs.1 hgp) hgp
    exact (core_pair (core_addNatB_of hmask (core_const [true]))
      (hs.2.1 (core_snd_of hst) hsgn)).of_eq fun _ => rfl
  have hFold := core_boundedIndexFold (stepFn := fun q _ st =>
      ryserBaseStep M (fstWord q) (fstWord (sndWord (sndWord q)))
        (sndWord (sndWord (sndWord q))) st)
    (core_fst_of core_snd) (core_const (pairWord [] M.zeroW)) hStep
    (fun p k st => k ≤ (fstWord (sndWord p)).length ∧ fstWord st = encodeNatB k ∧
      (fstWord st).length ≤ k ∧ st = pairWord (fstWord st) (sndWord st) ∧
      M.isCanon (sndWord st) = true ∧
      M.magLen (sndWord st) ≤ k * (cG * (6 * (p.length + 1) ^ 1) ^ kG + 10) + 5)
    Cfin K1
    (fun _ => ⟨Nat.zero_le _, by simp [fstWord_pairWord, encodeNatB], by simp [fstWord_pairWord],
      by simp [fstWord_pairWord, sndWord_pairWord], by simp [sndWord_pairWord, M.zero_spec.1],
      by rw [sndWord_pairWord]; exact le_trans M.zero_spec.2.2 (by omega)⟩)
    (fun p k st hk ⟨_, hf, hlen, hpw, hcan, hmag⟩ => by
      dsimp only [ryserBaseStep]; have Npos : 1 ≤ p.length + 1 := by omega
      have ha := addNatB_spec (fstWord st) [true]
      have hf' : addNatB (fstWord st) [true] = encodeNatB (k + 1) :=
        eq_of_isCanonNatB_decode_eq ha.1 (isCanonNatB_encodeNatB (k + 1))
          (by rw [ha.2.1, hf, decodeNatB_encodeNatB, decodeNatB_encodeNatB, show decodeNatB [true] = 1 by simp])
      have hlen' : (encodeNatB (k + 1)).length ≤ k + 1 := by
        cases k with
        | zero => simp [encodeNatB]
        | succ m =>
            have hlenAdd := ha.2.2; have h1 : ([true] : Word).length = 1 := rfl
            rw [hf', hf] at hlenAdd; rw [hf] at hlen; omega
      refine ⟨hk, by rw [fstWord_pairWord]; exact hf', by rw [fstWord_pairWord, hf']; exact hlen',
        by simp [fstWord_pairWord, sndWord_pairWord], by rw [sndWord_pairWord]; exact (M.sOps_raw _ _).2.1.1, ?_⟩
      rw [sndWord_pairWord]
      let termW := ryserGateProdW M (fstWord st) (fstWord (sndWord (sndWord p))) (sndWord (sndWord (sndWord p)))
      have htermLen : M.magLen termW ≤ cG * (6 * (p.length + 1)) ^ kG := by
        have hp_len : (pairWord (fstWord st) (pairWord (fstWord (sndWord (sndWord p)))
            (sndWord (sndWord (sndWord p))))).length + 1 ≤ 6 * (p.length + 1) := by
          have h1 := fstWord_length_le (sndWord (sndWord p)); have h2 := sndWord_length_le (sndWord (sndWord p))
          have hs2 := sndWord_length_le (sndWord p); have hs1 := sndWord_length_le p
          have hkl : (fstWord st).length ≤ p.length := le_trans hlen (le_trans (le_of_lt hk)
            (le_trans (fstWord_length_le _) (sndWord_length_le p)))
          rw [pairWord_length, pairWord_length]; omega
        have hgb := le_trans (M.magLen_le_length _)
          (le_trans (hG _) (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left hp_len kG)))
        dsimp only [termW]; simpa [fstWord_pairWord, sndWord_pairWord] using hgb
      let argW := if bitmaskCardParityB (fstWord p) (fstWord st) then M.sNeg termW else termW
      have hsraw := M.sOps_raw (sndWord st) argW
      have hnegM : M.magLen argW ≤ cG * (6 * (p.length + 1)) ^ kG + 5 := by
        dsimp only [argW]; split_ifs
        · exact le_trans (M.sOps_raw termW []).1.2 (by omega)
        · omega
      have hstep1 : M.magLen (M.sAdd (sndWord st) argW) ≤
          M.magLen (sndWord st) + (cG * (6 * (p.length + 1)) ^ kG + 10) := by
        have := hsraw.2.1.2; omega
      rw [Nat.pow_one] at hmag ⊢
      calc M.magLen (M.sAdd (sndWord st) argW) ≤ M.magLen (sndWord st) + (cG * (6 * (p.length + 1)) ^ kG + 10) := hstep1
        _ ≤ k * (cG * (6 * (p.length + 1)) ^ kG + 10) + 5 + (cG * (6 * (p.length + 1)) ^ kG + 10) := by omega
        _ = (k + 1) * (cG * (6 * (p.length + 1)) ^ kG + 10) + 5 := by ring)
    (fun p k st ⟨hk, _, hlen, hpw, hcan, hmag⟩ => by
      have Npos : 1 ≤ p.length + 1 := by omega
      have hkl : k ≤ p.length + 1 :=
        le_trans hk (le_trans (fstWord_length_le _) (le_trans (sndWord_length_le p) (Nat.le_succ _)))
      have hsnd : (sndWord st).length ≤ (M.lenScale * (C0 + 5) + M.lenOff) * (p.length + 1) ^ K1 := by
        refine le_trans (M.canon_len_le hcan) ?_; rw [Nat.pow_one, mul_pow] at hmag
        have h1p : 1 ≤ (p.length + 1) ^ K1 := Nat.pow_pos Npos
        have h10 : 10 ≤ 10 * (p.length + 1) ^ kG := Nat.le_mul_of_pos_right 10 (Nat.pow_pos Npos)
        have hmul : (p.length + 1) * (cG * 6 ^ kG * (p.length + 1) ^ kG + 10 * (p.length + 1) ^ kG) =
            C0 * (p.length + 1) ^ K1 := by dsimp only [C0, K1]; rw [pow_succ']; ring
        have hm : M.magLen (sndWord st) ≤ C0 * (p.length + 1) ^ K1 + 5 := by
          rw [← hmul]; calc M.magLen (sndWord st) ≤ k * (cG * (6 ^ kG * (p.length + 1) ^ kG) + 10) + 5 := hmag
            _ ≤ (p.length + 1) * (cG * 6 ^ kG * (p.length + 1) ^ kG + 10 * (p.length + 1) ^ kG) + 5 := by
                refine Nat.add_le_add_right (Nat.mul_le_mul hkl ?_) 5; rw [mul_assoc]; omega
        have h5 : 5 ≤ 5 * (p.length + 1) ^ K1 := Nat.le_mul_of_pos_right 5 h1p
        have hsm : M.lenScale * M.magLen (sndWord st) ≤
            M.lenScale * (C0 * (p.length + 1) ^ K1 + 5 * (p.length + 1) ^ K1) :=
          Nat.mul_le_mul_left M.lenScale (by omega)
        have ho : M.lenOff ≤ M.lenOff * (p.length + 1) ^ K1 := Nat.le_mul_of_pos_right _ h1p
        rw [show (M.lenScale * (C0 + 5) + M.lenOff) * (p.length + 1) ^ K1 =
            M.lenScale * (C0 * (p.length + 1) ^ K1 + 5 * (p.length + 1) ^ K1) +
              M.lenOff * (p.length + 1) ^ K1 by ring]; omega
      conv_lhs => rw [hpw, pairWord_length]
      have hlen' : (fstWord st).length ≤ (p.length + 1) ^ K1 :=
        le_trans (le_trans hlen hkl) (Nat.le_self_pow (by dsimp [K1]; omega) _)
      have h1p : 1 ≤ (p.length + 1) ^ K1 := Nat.pow_pos Npos
      rw [show Cfin * (p.length + 1) ^ K1 =
          4 * (p.length + 1) ^ K1 + (M.lenScale * (C0 + 5) + M.lenOff) * (p.length + 1) ^ K1 by
        dsimp only [Cfin]; ring]; omega)
  exact (core_comp (core_snd_of hFold) (core_pair hd (core_pair hp (core_pair h1s h2s)))).of_eq fun u => by
    dsimp only [ryserBaseW]; simp only [fstWord_pairWord, sndWord_pairWord]

private theorem core_ryserGateW_of {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) {fd fp fg1 fg2 : Word → Word}
    (hd : CorePolyTimeFn fd) (hp : CorePolyTimeFn fp)
    (hg1 : CorePolyTimeFn fg1) (hg2 : CorePolyTimeFn fg2) :
    CorePolyTimeFn (fun u => ryserGateW M (fd u) (fp u) (fg1 u) (fg2 u)) :=
  CM.core_sOps.2.2 (CM.core_sOps.2.2 (core_fst_of hg1) (core_fst_of hg2))
    (core_ryserBaseW_of CM hd hp (core_snd_of hg1) (core_snd_of hg2))

private theorem core_ryserInnerW_of {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) {fd fp fg1 fg2 : Word → Word}
    (hd : CorePolyTimeFn fd) (hp : CorePolyTimeFn fp)
    (hg1 : CorePolyTimeFn fg1) (hg2 : CorePolyTimeFn fg2) :
    CorePolyTimeFn (fun u => ryserInnerW M (fd u) (fp u) (fg1 u) (fg2 u)) := by
  have hs := CM.core_sOps
  have hrawA : ∀ a b, M.isCanon (M.sAdd a b) = true ∧
      M.magLen (M.sAdd a b) ≤ M.magLen a + M.magLen b + 5 := fun a b => (M.sOps_raw a b).2.1
  have hInner := core_pairListStateOp_of M.sAdd M.zeroW M.zero_spec.1 M.zero_spec.2.2 hs.2.1 hrawA
    (xsFn := fun p => sndWord (sndWord (sndWord p)))
    (cond := fun _ _ => true)
    (term := fun g2W u2 =>
      ryserGateW M (fstWord u2) (fstWord (sndWord u2)) (fstWord (sndWord (sndWord u2))) g2W)
    (core_snd_of (core_snd_of core_snd)) (core_const [true])
    (core_ryserGateW_of CM (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd))
      (core_fst_of (core_snd_of (core_snd_of core_snd))) core_fst)
  exact (core_comp hInner (core_pair hd (core_pair hp (core_pair hg1 hg2)))).of_eq fun u => by
    dsimp only [ryserInnerW]
    rw [sndWord_pairWord, sndWord_pairWord, sndWord_pairWord]
    exact pairListStateFoldl_congr fun _ _ => by simp only [↓reduceIte]

/-- `CorePolyTimeFn` closure for `ryserCircuitEvalW`. -/
theorem core_ryserCircuitEvalW_of {R : Type} [CommRing R] {M : WordRingModel R}
    (CM : WordRingCore M) {fd fp fg1 fg2 : Word → Word}
    (hd : CorePolyTimeFn fd) (hp : CorePolyTimeFn fp)
    (hg1 : CorePolyTimeFn fg1) (hg2 : CorePolyTimeFn fg2) :
    CorePolyTimeFn (fun u => ryserCircuitEvalW M (fd u) (fp u) (fg1 u) (fg2 u)) := by
  have hs := CM.core_sOps
  have hrawA : ∀ a b, M.isCanon (M.sAdd a b) = true ∧
      M.magLen (M.sAdd a b) ≤ M.magLen a + M.magLen b + 5 := fun a b => (M.sOps_raw a b).2.1
  have hOuter := core_pairListStateOp_of M.sAdd M.zeroW M.zero_spec.1 M.zero_spec.2.2 hs.2.1 hrawA
    (xsFn := fun p => fstWord (sndWord (sndWord p)))
    (cond := fun _ _ => true)
    (term := fun g1W u =>
      ryserInnerW M (fstWord u) (fstWord (sndWord u)) g1W (sndWord (sndWord (sndWord u))))
    (core_fst_of (core_snd_of core_snd)) (core_const [true])
    (core_ryserInnerW_of CM (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd))
      core_fst (core_snd_of (core_snd_of (core_snd_of core_snd))))
  exact (core_comp hOuter (core_pair hd (core_pair hp (core_pair hg1 hg2)))).of_eq fun u => by
    dsimp only [ryserCircuitEvalW]
    rw [sndWord_pairWord, sndWord_pairWord, fstWord_pairWord]
    exact pairListStateFoldl_congr fun _ _ => by simp only [↓reduceIte]

end PNP.ACDM18UniformBMWordArithCore
