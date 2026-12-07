import PNP.HiraharaBerlekampWelchCore

/-!
# Reed–Solomon + Hadamard Truth-Table Codec and Poly-Time Decoder

Constructive `BinaryMachine` / `CorePolyTimeFn` / `BMPolyTimeFn` Reed–Solomon and Hadamard
truth-table codec & reconstruction package supporting Hirahara's (*FOCS* 2018) non-black-box
worst-case-to-average-case `GapBMKt` reduction:

1. **Compiled Word-Level Berlekamp–Welch Decoder (`Section 1`):**
   * Packages prime-field clamped unary operations (`fAddW`, `fSubW`, `fMulW`, `fInvW`,
     `uPowMod`), Gauss–Jordan RREF (`findPivotRowW`, `rrefColStepW`, `rrefMatW`,
     `rrefKernelVecW`), and top-down exact polynomial division (`polyExactDivW`) into
     `bwDecodeW`, proving `core_bwDecodeW : CorePolyTimeFn` and `bwDecodeW_eq`.
2. **Prime Selection, `enc0WordTT`, Hadamard Inner Decoding & `reconstructWordFromCircuitW` (`Section 2`):**
   * Chooses the canonical Bertrand prime `rsPrime n ∈ (8 * (n + 1), 16 * (n + 1)]` in
     `CorePolyTimeFn` (`core_rsPrime`).
   * Defines the Reed–Solomon + Walsh–Hadamard truth-table encoding `enc0WordTT x` on
     `2 * bitWidth (rsPrime |x|)` bits and proves via `walsh_orthogonality` /
     `walshHat_predictor_eq` and `bwDecodeZ_eq_of_errors_le` that any `B2Circuit` with
     disagreement count `≤ 2^(2 * w₀) / 32` is decoded verbatim back to `x` by
     `reconstructWordFromCircuitW` in `BMPolyTimeFn` (`bmPolyTimeFn_reconstructWordFromCircuitW`).

Literature context:
* Berlekamp (1968) & Welch (1986), unique Reed–Solomon decoding.
* Goldreich & Levin (1989), Hadamard hardcore bit & inner list/unique decoding.
* Sudan, Trevisan & Vadhan (2001), *Pseudorandom generators without the XOR lemma*, JCSS 62(2).
* Hirahara (2018), *Non-black-box worst-case to average-case reductions within NP*, FOCS 2018.
* Constructive Lean 4 average-case MCSP/Kolmogorov foundations in `cslib-frontier`
  (`Computability/Kolmogorov/AverageCase.lean`, `Computability/MCSP/ZeroErrorAverageCase.lean`).
-/

namespace PNP.HiraharaRSHadamardCodec

open PNP.HeytingRefutationLattice (pairWord unpairWord unpairWord_pairWord fstWord sndWord
  isPairWord pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList encodeWordList_length_le)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_id core_const core_consBit core_headBit core_tailW core_isNil
  core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded)
open PNP.ImpagliazzoFiveWorldsCore (core_boundedIndexFold dropUnary dropUnary_eq core_dropUnary
  unaryLe unaryLe_eq core_unaryLe takeUnary takeUnary_eq core_takeUnary core_unaryId
  core_unaryPolyPlusOne)
open PNP.BogdanovTrevisanAMDerandCore (core_andBit core_orBit core_notBit core_eqBit
  core_btUnaryMul btUnaryMul btUnaryMul_len btUnaryMul_allTrue bt_eq_replicate_of_allTrue
  core_polyUnary)
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open PNP.HardnessVsRandomnessNW (evalB2Fin finVecToWord wordToFinVec finVecToWord_length
  lookup_finVecToWord finVecToWord_wordToFinVec wordToFinVec_finVecToWord evalZModPoly
  allFinVecs allFinVecs_length mem_allFinVecs allFinVecs_nodup agreeCount
  nodup_length_le_of_inj_maps)
open PNP.YaoXORAndImpagliazzoHardcore (glPred glPred_cons glPred_comm walshChar
  walsh_orthogonality walshHat glPredictorSign walshHat_predictor_eq vecEqb
  vecEqb_eq_true_iff vecEqb_eq_false_iff walshSign)
open PNP.ImpagliazzoHardcoreCore (allVecs allVecs_length mem_allVecs allVecs_nodup
  countVecs sumVecsZ)
open PNP.UniversalMachineNKt (bitWidth encodeNatBits encodeNatBits_length decodeNatBits
  decodeNatBits_encodeNatBits encodeNatBits_decodeNatBits lt_two_pow_bitWidth bitWidth_mono
  two_pow_log2_le)
open PNP.HiraharaBerlekampWelchCore

/-! ## Section 1: Word-Encoded Berlekamp–Welch Unique Decoder (`bwDecodeW`) -/

/-- Exact unary length equality `a.length == b.length` via `unaryLe`. -/
def unaryEq (a b : Word) : Bool :=
  unaryLe a b && unaryLe b a

/-- `unaryEq a b = decide (a.length = b.length)`. -/
theorem unaryEq_eq (a b : Word) : unaryEq a b = decide (a.length = b.length) := by
  dsimp only [unaryEq]
  rw [unaryLe_eq, unaryLe_eq]
  cases h1 : decide (a.length ≤ b.length) <;> cases h2 : decide (b.length ≤ a.length)
  · simp_all; omega
  · simp_all; omega
  · simp_all; omega
  · simp_all; omega

/-- `unaryEq` compiles to `CorePolyTimeFn`. -/
theorem core_unaryEq {aFn bFn : Word → Word} (ha : CorePolyTimeFn aFn)
    (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => [unaryEq (aFn u) (bFn u)]) :=
  (core_andBit (core_unaryLe ha hb) (core_unaryLe hb ha)).of_eq fun _ => rfl

/-- Universal length bound for `wlGetW xsW idxU`: always `≤ xsW.length`. -/
theorem wlGetW_length_le (xsW idxU : Word) : (wlGetW xsW idxU).length ≤ xsW.length := by
  have hfold : ∀ (m : Nat) (acc : Word),
      ((List.replicate m true).foldl (fun rem _ => sndWord rem) acc).length ≤ acc.length := by
    intro m; induction m with
    | zero => intro acc; simp
    | succ m ih =>
        intro acc
        rw [List.replicate_succ, List.foldl_cons]
        exact le_trans (ih _) (sndWord_length_le acc)
  have hindep : ∀ (w₁ w₂ acc : Word), w₁.length = w₂.length →
      w₁.foldl (fun rem _ => sndWord rem) acc = w₂.foldl (fun rem _ => sndWord rem) acc := by
    intro w₁; induction w₁ with
    | nil => intro w₂ acc h; cases w₂ with | nil => rfl | cons _ _ => simp at h
    | cons _ ws₁ ih =>
        intro w₂ acc h; cases w₂ with | nil => simp at h | cons _ ws₂ =>
        simp only [List.foldl_cons]; exact ih ws₂ _ (by simpa using h)
  dsimp only [wlGetW]
  rw [hindep idxU (List.replicate idxU.length true) xsW (List.length_replicate ..).symm]
  exact le_trans (fstWord_length_le _) (hfold idxU.length xsW)

/-- Universal length bound for `wlBuildRange nU f` in terms of a uniform element bound `B`. -/
theorem wlBuildRange_length_le (nU : Word) (f : Word → Word) (B : Nat)
    (hf : ∀ k < nU.length, (f (List.replicate k true)).length ≤ B) :
    (wlBuildRange nU f).length ≤ nU.length * (2 * B + 1) := by
  have heq : wlBuildRange nU f = wlBuildRange (List.replicate nU.length true) f := by
    simp only [wlBuildRange, List.length_replicate]
  rw [heq, wlBuildRange_eq]
  have hle := encodeWordList_length_le B
    ((List.range nU.length).map fun k => f (List.replicate k true))
    (fun w hw => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      exact hf k (List.mem_range.mp hk))
  simpa only [List.length_map, List.length_range] using hle

/-- Universal length bound for `takeUnary qU w`: always `≤ qU.length`. -/
theorem takeUnary_length_le (qU w : Word) : (takeUnary qU w).length ≤ qU.length := by
  rw [takeUnary_eq, List.length_take]
  exact Nat.min_le_left _ _

/-- Clamped unary `ZMod q` addition `(a + b) mod q`, unconditionally bounded by `|qU|`. -/
def fAddW (qU aU bU : Word) : Word := takeUnary qU (uAddMod qU aU bU)

/-- Clamped unary `ZMod q` subtraction `(a - b) mod q`, unconditionally bounded by `|qU|`. -/
def fSubW (qU aU bU : Word) : Word := takeUnary qU (uSubMod qU aU bU)

/-- Clamped unary `ZMod q` multiplication `(a * b) mod q`, unconditionally bounded by `|qU|`. -/
def fMulW (qU aU bU : Word) : Word := takeUnary qU (uMulMod qU aU bU)

/-- Clamped unary `ZMod q` inverse `a^{-1} mod q`, unconditionally bounded by `|qU|`. -/
def fInvW (qU aU : Word) : Word := takeUnary qU (uInvMod qU aU)

/-- Unconditional length bound `|fAddW qU aU bU| ≤ |qU|`. -/
theorem fAddW_length_le (qU aU bU : Word) : (fAddW qU aU bU).length ≤ qU.length :=
  takeUnary_length_le qU _

/-- Unconditional length bound `|fSubW qU aU bU| ≤ |qU|`. -/
theorem fSubW_length_le (qU aU bU : Word) : (fSubW qU aU bU).length ≤ qU.length :=
  takeUnary_length_le qU _

/-- Unconditional length bound `|fMulW qU aU bU| ≤ |qU|`. -/
theorem fMulW_length_le (qU aU bU : Word) : (fMulW qU aU bU).length ≤ qU.length :=
  takeUnary_length_le qU _

/-- Unconditional length bound `|fInvW qU aU| ≤ |qU|`. -/
theorem fInvW_length_le (qU aU : Word) : (fInvW qU aU).length ≤ qU.length :=
  takeUnary_length_le qU _

/-- `fAddW` compiles to `CorePolyTimeFn`. -/
theorem core_fAddW {qFn aFn bFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => fAddW (qFn u) (aFn u) (bFn u)) :=
  core_takeUnary hq (core_uAddMod hq ha hb)

/-- `fSubW` compiles to `CorePolyTimeFn`. -/
theorem core_fSubW {qFn aFn bFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => fSubW (qFn u) (aFn u) (bFn u)) :=
  core_takeUnary hq (core_uSubMod hq ha hb)

/-- `fMulW` compiles to `CorePolyTimeFn`. -/
theorem core_fMulW {qFn aFn bFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => fMulW (qFn u) (aFn u) (bFn u)) :=
  core_takeUnary hq (core_uMulMod hq ha hb)

/-- `fInvW` compiles to `CorePolyTimeFn`. -/
theorem core_fInvW {qFn aFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (ha : CorePolyTimeFn aFn) :
    CorePolyTimeFn (fun u => fInvW (qFn u) (aFn u)) :=
  core_takeUnary hq (core_uInvMod hq ha)

/-- Exactness of `fAddW` on canonical `ZMod q` unary representations when `0 < q`. -/
theorem zmod_fAddW_eq {q : Nat} (hq : 0 < q) (a b : ZMod q) :
    fAddW (List.replicate q true) (List.replicate a.val true) (List.replicate b.val true) =
      List.replicate (a + b).val true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  dsimp only [fAddW]
  rw [zmod_uAddMod_eq hq, takeUnary_eq, List.length_replicate,
    List.take_of_length_le (by rw [List.length_replicate]; exact Nat.le_of_lt (ZMod.val_lt _))]

/-- Exactness of `fSubW` on canonical `ZMod q` unary representations when `0 < q`. -/
theorem zmod_fSubW_eq {q : Nat} (hq : 0 < q) (a b : ZMod q) :
    fSubW (List.replicate q true) (List.replicate a.val true) (List.replicate b.val true) =
      List.replicate (a - b).val true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  dsimp only [fSubW]
  rw [zmod_uSubMod_eq hq, takeUnary_eq, List.length_replicate,
    List.take_of_length_le (by rw [List.length_replicate]; exact Nat.le_of_lt (ZMod.val_lt _))]

/-- Exactness of `fMulW` on canonical `ZMod q` unary representations when `0 < q`. -/
theorem zmod_fMulW_eq {q : Nat} (hq : 0 < q) (a b : ZMod q) :
    fMulW (List.replicate q true) (List.replicate a.val true) (List.replicate b.val true) =
      List.replicate (a * b).val true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  dsimp only [fMulW]
  rw [zmod_uMulMod_eq hq, takeUnary_eq, List.length_replicate,
    List.take_of_length_le (by rw [List.length_replicate]; exact Nat.le_of_lt (ZMod.val_lt _))]

/-- Exactness of `fInvW` on ALL `a : ZMod q` (including `0`, where both sides return `0`)
for prime `q`. -/
theorem zmod_fInvW_eq {q : Nat} (hq : Nat.Prime q) (a : ZMod q) :
    fInvW (List.replicate q true) (List.replicate a.val true) =
      List.replicate (zmodInv q a).val true := by
  have : NeZero q := ⟨hq.ne_zero⟩
  dsimp only [fInvW]
  by_cases ha : a = 0
  · subst ha
    have hzval : (0 : ZMod q).val = 0 := ZMod.val_zero
    have hinv0 : zmodInv q (0 : ZMod q) = 0 := by
      dsimp only [zmodInv]
      have hnone : (List.range q).find? (fun k => decide (((0 : ZMod q).val * k) % q = 1)) = none := by
        rw [List.find?_eq_none]
        intro k _
        simp [hzval]
      rw [hnone, Option.getD_none]
      exact Nat.cast_zero
    have hu0 : uInvMod (List.replicate q true) [] = [] := by
      dsimp only [uInvMod]
      have hnil : ∀ (xs : List Nat) (acc : Word), acc = [] →
          xs.foldl (fun a k =>
            let p := uMulMod (List.replicate q true) [] (List.replicate k true)
            if unaryLe [true] p && !(unaryLe [true, true] p) then List.replicate k true else a)
            acc = [] := by
        intro xs; induction xs with
        | nil => intro acc h; exact h
        | cons k _ ih =>
            intro acc h; subst h
            rw [List.foldl_cons]
            apply ih
            have hm : uMulMod (List.replicate q true) [] (List.replicate k true) = [] := by
              dsimp only [uMulMod, btUnaryMul, uMod, uDivMod]
              simp [sndWord_pairWord]
            rw [hm]
            rfl
      exact hnil _ [] rfl
    rw [hzval, hinv0, hzval, List.replicate_zero, hu0, takeUnary_eq, List.take_nil]
  · rw [zmod_uInvMod_eq hq ha, takeUnary_eq, List.length_replicate,
      List.take_of_length_le (by rw [List.length_replicate]; exact Nat.le_of_lt (ZMod.val_lt _))]

/-- Unary modular exponentiation `x^e mod q` for unary `eU = 1^e`. -/
def uPowMod (qU xU eU : Word) : Word :=
  eU.foldl (fun acc _ => fMulW qU acc xU) (takeUnary qU [true])

/-- Unconditional length bound `|uPowMod qU xU eU| ≤ |qU|`. -/
theorem uPowMod_length_le (qU xU eU : Word) : (uPowMod qU xU eU).length ≤ qU.length := by
  have hfold : ∀ (xs : List Bool) (acc : Word),
      acc.length ≤ qU.length →
      (xs.foldl (fun a _ => fMulW qU a xU) acc).length ≤ qU.length := by
    intro xs; induction xs with
    | nil => intro _ h; exact h
    | cons _ _ ih => intro _ _; exact ih _ (fMulW_length_le _ _ _)
  exact hfold eU (takeUnary qU [true]) (takeUnary_length_le qU [true])

/-- `uPowMod` compiles to `CorePolyTimeFn`. -/
theorem core_uPowMod {qFn xFn eFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hx : CorePolyTimeFn xFn) (he : CorePolyTimeFn eFn) :
    CorePolyTimeFn (fun u => uPowMod (qFn u) (xFn u) (eFn u)) := by
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  let stepFn : Bool → Word → Word → Word := fun _ acc u => fMulW (qFn u) acc (xFn u)
  have hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_fMulW (core_comp hq' (core_snd_of core_snd)) (core_fst_of core_snd)
      (core_comp hx (core_snd_of core_snd))).of_eq fun _ => rfl
  exact (core_loopBits_bounded (stepFn := stepFn) he (core_takeUnary hq' (core_const [true])) hstep
    (fun u acc => acc.length ≤ (qFn u).length) wq.coeff wq.deg
    (fun u => takeUnary_length_le (qFn u) [true])
    (fun u _ acc hacc =>
      ⟨Nat.le_trans hacc (wq.toPolyWitness.len_le u), fMulW_length_le (qFn u) acc (xFn u)⟩)).of_eq
    fun _ => rfl

/-- Exactness of `uPowMod` on canonical `ZMod q` unary representations for `2 ≤ q`. -/
theorem zmod_uPowMod_eq {q : Nat} (hq : 2 ≤ q) (a : ZMod q) (k : Nat) :
    uPowMod (List.replicate q true) (List.replicate a.val true) (List.replicate k true) =
      List.replicate (a ^ k).val true := by
  have : NeZero q := ⟨by omega⟩
  have hqPos : 0 < q := by omega
  dsimp only [uPowMod]
  have h1 : takeUnary (List.replicate q true) [true] = List.replicate (1 : ZMod q).val true := by
    rw [takeUnary_eq, List.length_replicate, ZMod.val_one'' (by omega : q ≠ 1),
      List.take_of_length_le (by simp; omega)]
    rfl
  rw [h1]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show List.replicate (k + 1) true = List.replicate k true ++ [true] by
          rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add],
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih, zmod_fMulW_eq hqPos, pow_succ]

/-- Canonical unary encoding of `ZMod q` elements, vectors, and matrices. -/
def encZVec {q : Nat} (v : List (ZMod q)) : Word :=
  encodeWordList (v.map fun a => List.replicate a.val true)

/-- Canonical `WordList` encoding of a `List (List (ZMod q))` matrix. -/
def encZMat {q : Nat} (M : List (List (ZMod q))) : Word :=
  encodeWordList (M.map encZVec)

/-- Canonical `WordList` encoding of `List (Option Nat)` pivot rows (`none ↦ []`, `some r ↦ 1^(r+1)`). -/
def encPivsW (pivs : List (Option Nat)) : Word :=
  encodeWordList (pivs.map fun o => match o with | none => [] | some r => List.replicate (r + 1) true)

/-- `wlGetW (encZVec v) (1^k)` equals `List.replicate (v.getD k 0).val true` for every `k` when `0 < q`. -/
theorem wlGetW_encZVec {q : Nat} (hq : 0 < q) (v : List (ZMod q)) (k : Nat) :
    wlGetW (encZVec v) (List.replicate k true) = List.replicate (v.getD k 0).val true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  dsimp only [encZVec]
  rw [wlGetW_spec]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases v[k]? with
  | none => simp [ZMod.val_zero]
  | some a => rfl

/-- `takeUnary (1^q) (wlGetW (encZVec v) (1^k))` matches `List.replicate (v.getD k 0).val true`. -/
theorem takeUnary_wlGetW_encZVec {q : Nat} (hq : 0 < q) (v : List (ZMod q)) (k : Nat) :
    takeUnary (List.replicate q true) (wlGetW (encZVec v) (List.replicate k true)) =
      List.replicate (v.getD k 0).val true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [wlGetW_encZVec hq, takeUnary_eq, List.length_replicate,
    List.take_of_length_le (by rw [List.length_replicate]; exact Nat.le_of_lt (ZMod.val_lt _))]

/-- `wlGetW (encZMat M) (1^r)` equals `encZVec (M.getD r [])` for every `r`. -/
theorem wlGetW_encZMat {q : Nat} (M : List (List (ZMod q))) (r : Nat) :
    wlGetW (encZMat M) (List.replicate r true) = encZVec (M.getD r []) := by
  dsimp only [encZMat]
  rw [wlGetW_spec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases M[r]? with
  | none => rfl
  | some row => rfl

/-- `wlGetW (encPivsW pivs) (1^j)` decodes `(pivs.getD j none)`. -/
theorem wlGetW_encPivsW (pivs : List (Option Nat)) (j : Nat) :
    wlGetW (encPivsW pivs) (List.replicate j true) =
      match pivs.getD j none with | none => [] | some r => List.replicate (r + 1) true := by
  dsimp only [encPivsW]
  rw [wlGetW_spec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases pivs[j]? with
  | none => rfl
  | some o => rfl

/-- Congruence linking `wlBuildRange (1^m) f` with `encZVec ((List.range m).map g)`. -/
theorem wlBuildRange_eq_encZVec {q : Nat} (m : Nat) (f : Word → Word) (g : Nat → ZMod q)
    (h : ∀ k < m, f (List.replicate k true) = List.replicate (g k).val true) :
    wlBuildRange (List.replicate m true) f = encZVec ((List.range m).map g) := by
  rw [wlBuildRange_eq]
  dsimp only [encZVec]
  rw [List.map_map]
  refine congrArg encodeWordList (List.map_congr_left fun k hk => ?_)
  exact h k (List.mem_range.mp hk)

private def bwMatCellW (qU neU xU yU jU : Word) : Word :=
  if unaryLe neU jU then fSubW qU [] (fMulW qU yU (uPowMod qU xU (dropUnary neU jU)))
  else uPowMod qU xU jU

private theorem core_bwMatCellW {qFn neFn xFn yFn jFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hne : CorePolyTimeFn neFn)
    (hx : CorePolyTimeFn xFn) (hy : CorePolyTimeFn yFn) (hj : CorePolyTimeFn jFn) :
    CorePolyTimeFn (fun u => bwMatCellW (qFn u) (neFn u) (xFn u) (yFn u) (jFn u)) :=
  (core_iteBool (core_unaryLe hne hj)
    (core_fSubW hq (core_const []) (core_fMulW hq hy (core_uPowMod hq hx (core_dropUnary hne hj))))
    (core_uPowMod hq hx hj)).of_eq fun _ => rfl

private theorem bwMatCellW_length_le (qU neU xU yU jU : Word) :
    (bwMatCellW qU neU xU yU jU).length ≤ qU.length := by
  dsimp only [bwMatCellW]
  split_ifs
  · exact fSubW_length_le _ _ _
  · exact uPowMod_length_le _ _ _

private def bwMatRowW (qU neU ncolsU ysW iU : Word) : Word :=
  let xU := uMod qU iU
  let yU := takeUnary qU (wlGetW ysW iU)
  wlBuildRange ncolsU (bwMatCellW qU neU xU yU)

private theorem core_bwMatRowW {qFn neFn ncFn ysFn iFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hne : CorePolyTimeFn neFn) (hnc : CorePolyTimeFn ncFn)
    (hys : CorePolyTimeFn ysFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => bwMatRowW (qFn u) (neFn u) (ncFn u) (ysFn u) (iFn u)) := by
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  let cellFn : Word → Word → Word := fun u jU =>
    bwMatCellW (qFn u) (neFn u) (uMod (qFn u) (iFn u)) (takeUnary (qFn u) (wlGetW (ysFn u) (iFn u))) jU
  have hcell : CorePolyTimeFn (fun p => cellFn (fstWord p) (sndWord p)) :=
    core_bwMatCellW (core_comp hq' core_fst) (core_comp hne core_fst)
      (core_uMod (core_comp hq' core_fst) (core_comp hi core_fst))
      (core_takeUnary (core_comp hq' core_fst) (core_wlGetW (core_comp hys core_fst) (core_comp hi core_fst)))
      core_snd
  exact (core_wlBuildRange (f := cellFn) hnc hcell wq.coeff wq.deg fun u _ _ =>
    le_trans (bwMatCellW_length_le _ _ _ _ _) (wq.toPolyWitness.len_le u)).of_eq fun _ => rfl

/-- Word-level Berlekamp–Welch matrix builder `bwMatW qU nU eU ysW`. -/
def bwMatW (qU nU eU ysW : Word) : Word :=
  let neU := nU ++ eU
  let ncolsU := neU ++ eU ++ [true]
  wlBuildRange qU (bwMatRowW qU neU ncolsU ysW)

/-- `bwMatW` compiles to `CorePolyTimeFn`. -/
theorem core_bwMatW {qFn nFn eFn ysFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hn : CorePolyTimeFn nFn)
    (he : CorePolyTimeFn eFn) (hys : CorePolyTimeFn ysFn) :
    CorePolyTimeFn (fun u => bwMatW (qFn u) (nFn u) (eFn u) (ysFn u)) := by
  rcases hq with ⟨wq⟩; rcases hn with ⟨wn⟩; rcases he with ⟨we⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  have hn' : CorePolyTimeFn nFn := ⟨wn⟩
  have he' : CorePolyTimeFn eFn := ⟨we⟩
  let rowFn : Word → Word → Word := fun u iU =>
    let neU := nFn u ++ eFn u
    bwMatRowW (qFn u) neU (neU ++ eFn u ++ [true]) (ysFn u) iU
  have hne := core_append hn' he'
  have hncols := core_append (core_append hne he') (core_const [true])
  have hrow : CorePolyTimeFn (fun p => rowFn (fstWord p) (sndWord p)) :=
    core_bwMatRowW (core_comp hq' core_fst) (core_comp hne core_fst) (core_comp hncols core_fst)
      (core_comp hys core_fst) core_snd
  let cR := (wn.coeff + 2 * we.coeff + 1) * (2 * wq.coeff + 1) + 1
  let kR := max (max wn.deg we.deg) 1 + wq.deg
  refine (core_wlBuildRange (f := rowFn) hq' hrow cR kR fun u _ _ => ?_).of_eq fun _ => rfl
  dsimp only [rowFn, bwMatRowW]
  refine le_trans (wlBuildRange_length_le _ _ (qFn u).length fun _ _ => bwMatCellW_length_le _ _ _ _ _) ?_
  have hwq := wq.toPolyWitness.len_le u
  have hwn := wn.toPolyWitness.len_le u
  have hwe := we.toPolyWitness.len_le u
  have hn_le : (nFn u).length ≤ wn.coeff * (u.length + 1) ^ max (max wn.deg we.deg) 1 :=
    le_trans hwn (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  have he_le : (eFn u).length ≤ we.coeff * (u.length + 1) ^ max (max wn.deg we.deg) 1 :=
    le_trans hwe (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))))
  have h1 : 1 ≤ (u.length + 1) ^ max (max wn.deg we.deg) 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 : 1 ≤ (u.length + 1) ^ wq.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hl1 : (nFn u ++ eFn u ++ eFn u ++ [true]).length ≤
      (wn.coeff + 2 * we.coeff + 1) * (u.length + 1) ^ max (max wn.deg we.deg) 1 := by
    simp only [List.length_append, List.length_singleton]; nlinarith
  have hl2 : 2 * (qFn u).length + 1 ≤ (2 * wq.coeff + 1) * (u.length + 1) ^ wq.deg := by nlinarith
  have hexp : (u.length + 1) ^ max (max wn.deg we.deg) 1 * (u.length + 1) ^ wq.deg =
      (u.length + 1) ^ kR := by rw [← Nat.pow_add]
  have hmul := Nat.mul_le_mul hl1 hl2
  dsimp only [cR]
  calc _ ≤ _ := hmul
    _ = (wn.coeff + 2 * we.coeff + 1) * (2 * wq.coeff + 1) * (u.length + 1) ^ kR := by
        rw [← hexp]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Soundness of `bwMatW`: equals `encZMat (bwMatZ n e ys)` for prime `q`. -/
theorem bwMatW_eq {q : Nat} (hq : Nat.Prime q) (n e : Nat) (ys : List (ZMod q)) :
    bwMatW (List.replicate q true) (List.replicate n true) (List.replicate e true) (encZVec ys) =
      encZMat (bwMatZ n e ys) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  dsimp only [bwMatW, bwMatRowW, bwMatZ, encZMat]
  have hq2 : 2 ≤ q := hq.two_le
  have hne : List.replicate n true ++ List.replicate e true = List.replicate (n + e) true :=
    (List.replicate_add ..).symm
  have hnc : List.replicate (n + e) true ++ List.replicate e true ++ [true] =
      List.replicate (n + 2 * e + 1) true := by
    rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add, ← List.replicate_add]
    congr 1; omega
  rw [hne, hnc, wlBuildRange_eq, List.map_map]
  refine congrArg encodeWordList (List.map_congr_left fun i _ => ?_)
  dsimp only [Function.comp_apply, bwMatRowW, bwMatRowZ]
  rw [uMod_eq hq.pos, takeUnary_wlGetW_encZVec hq.pos ys i, ← ZMod.val_natCast (n := q) i]
  refine wlBuildRange_eq_encZVec (n + 2 * e + 1) _ _ fun j _ => ?_
  dsimp only [bwMatCellW]
  rw [unaryLe_eq, List.length_replicate, List.length_replicate]
  by_cases hj : n + e ≤ j
  · simp only [hj, decide_true, ↓reduceIte, dropUnary_eq, List.length_replicate, List.drop_replicate]
    rw [zmod_uPowMod_eq hq2, zmod_fMulW_eq hq.pos]
    have h0 : ([] : Word) = List.replicate (0 : ZMod q).val true := by simp [ZMod.val_zero]
    rw [h0, zmod_fSubW_eq hq.pos, zero_sub]
    simp only [show ¬ (j < n + e) by omega, ↓reduceIte]
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, zmod_uPowMod_eq hq2,
      show j < n + e by omega]

/-- Word-level pivot row finder: returns `[]` for `none` or `true :: 1^r0` for `some r0`. -/
def findPivotRowW (qU nrowsU pU cU MW : Word) : Word :=
  (List.range nrowsU.length).foldl (fun acc r =>
    let rU := List.replicate r true
    if acc.isEmpty && unaryLe pU rU && !(takeUnary qU (wlGetW (wlGetW MW rU) cU)).isEmpty then
      true :: rU
    else acc) []

/-- Length bound on `findPivotRowW`: always `≤ nrowsU.length + 1`. -/
theorem findPivotRowW_length_le (qU nrowsU pU cU MW : Word) :
    (findPivotRowW qU nrowsU pU cU MW).length ≤ nrowsU.length + 1 := by
  have hfold : ∀ m : Nat,
      ((List.range m).foldl (fun acc r =>
        let rU := List.replicate r true
        if acc.isEmpty && unaryLe pU rU && !(takeUnary qU (wlGetW (wlGetW MW rU) cU)).isEmpty then
          true :: rU
        else acc) []).length ≤ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only at ih ⊢
        split_ifs
        · simp only [List.length_cons, List.length_replicate]; exact Nat.le_refl _
        · omega
  exact le_trans (hfold nrowsU.length) (Nat.le_succ _)

/-- `findPivotRowW` compiles to `CorePolyTimeFn`. -/
theorem core_findPivotRowW {qFn nrFn pFn cFn MFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hnr : CorePolyTimeFn nrFn)
    (hp : CorePolyTimeFn pFn) (hc : CorePolyTimeFn cFn) (hM : CorePolyTimeFn MFn) :
    CorePolyTimeFn (fun u => findPivotRowW (qFn u) (nrFn u) (pFn u) (cFn u) (MFn u)) := by
  rcases hnr with ⟨wnr⟩
  have hnr' : CorePolyTimeFn nrFn := ⟨wnr⟩
  let stepFn : Word → Word → Word → Word := fun u rU acc =>
    if acc.isEmpty && unaryLe (pFn u) rU &&
        !(takeUnary (qFn u) (wlGetW (wlGetW (MFn u) rU) (cFn u))).isEmpty then
      true :: rU
    else acc
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hu := core_fst
    have hr := core_fst_of core_snd
    have hacc := core_snd_of core_snd
    have hcond := core_andBit (core_andBit (core_isNil_of hacc) (core_unaryLe (core_comp hp hu) hr))
      (core_notBit (core_isNil_of (core_takeUnary (core_comp hq hu)
        (core_wlGetW (core_wlGetW (core_comp hM hu) hr) (core_comp hc hu)))))
    exact (core_iteBool hcond (core_consBit_of hr true) hacc).of_eq fun _ => rfl
  refine (core_boundedIndexFold (stepFn := stepFn) hnr' (core_const []) hstep
    (fun u k acc => k ≤ (nrFn u).length ∧ acc.length ≤ k) (wnr.coeff + 1) wnr.deg
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k acc hk ⟨_, hacc⟩ => by
      dsimp only [stepFn]; refine ⟨hk, ?_⟩
      split_ifs
      · simp only [List.length_cons, List.length_replicate]; exact Nat.le_refl _
      · omega)
    (fun u k acc ⟨hk, hacc⟩ => by
      have h1 : 1 ≤ (u.length + 1) ^ wnr.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd := Nat.le_trans hacc (Nat.le_trans hk (wnr.toPolyWitness.len_le u))
      nlinarith)).of_eq fun _ => rfl

/-- Soundness of `findPivotRowW` matching `findPivotRowZ`. -/
theorem findPivotRowW_eq {q : Nat} (hq : 0 < q) (nrows p c : Nat) (M : List (List (ZMod q))) :
    findPivotRowW (List.replicate q true) (List.replicate nrows true)
      (List.replicate p true) (List.replicate c true) (encZMat M) =
      match findPivotRowZ nrows p c M with
      | none => []
      | some r0 => true :: List.replicate r0 true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  dsimp only [findPivotRowW, findPivotRowZ]
  rw [List.length_replicate]
  have hgen : ∀ m : Nat,
      (List.range m).foldl (fun acc r =>
        let rU := List.replicate r true
        if acc.isEmpty && unaryLe (List.replicate p true) rU &&
            !(takeUnary (List.replicate q true) (wlGetW (wlGetW (encZMat M) rU) (List.replicate c true))).isEmpty then
          true :: rU
        else acc) [] =
      match (List.range m).foldl (fun acc r =>
        match acc with
        | some k => some k
        | none => if p ≤ r ∧ (M.getD r []).getD c 0 ≠ 0 then some r else none) none with
      | none => []
      | some r0 => true :: List.replicate r0 true := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        conv_rhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih]
        cases hprev : (List.range m).foldl _ none with
        | some k => simp only [List.isEmpty_cons, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
        | none =>
            simp only [List.isEmpty_nil, Bool.true_and, unaryLe_eq, List.length_replicate,
              wlGetW_encZMat, takeUnary_wlGetW_encZVec hq]
            by_cases hpr : p ≤ m
            · by_cases hnz : (M.getD m []).getD c 0 ≠ 0
              · have hne0 : (M.getD m [] |>.getD c 0).val ≠ 0 := fun hz =>
                  hnz (ZMod.val_injective q (by simpa [ZMod.val_zero] using hz))
                have hem : (List.replicate ((M.getD m []).getD c 0).val true).isEmpty = false := by
                  cases hv : ((M.getD m []).getD c 0).val with
                  | zero => exact absurd hv hne0
                  | succ _ => rfl
                have hrhs : (if p ≤ m ∧ (M.getD m []).getD c 0 ≠ 0 then some m else none) = some m := by
                  split_ifs with hc
                  · rfl
                  · exact absurd ⟨hpr, hnz⟩ hc
                rw [hrhs]
                simp only [hpr, decide_true, Bool.true_and, hem, Bool.not_false, ↓reduceIte]
              · have h0 : (M.getD m [] |>.getD c 0).val = 0 := by
                  have h1 : (M.getD m []).getD c 0 = 0 := by by_contra hc; exact hnz hc
                  rw [h1, ZMod.val_zero]
                have hrhs : (if p ≤ m ∧ (M.getD m []).getD c 0 ≠ 0 then some m else none) = none := by
                  split_ifs with hc
                  · exact absurd hc.2 hnz
                  · rfl
                rw [hrhs]
                simp only [hpr, decide_true, Bool.true_and, h0, List.replicate_zero,
                  List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            · have hrhs : (if p ≤ m ∧ (M.getD m []).getD c 0 ≠ 0 then some m else none) = none := by
                split_ifs with hc
                · exact absurd hc.1 hpr
                · rfl
              rw [hrhs]
              simp only [hpr, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact hgen nrows

/-- Word-level `vecScaleZ`. -/
def vecScaleW (qU ncolsU sU vecW : Word) : Word :=
  wlBuildRange ncolsU fun jU => fMulW qU sU (takeUnary qU (wlGetW vecW jU))

/-- Length bound `|vecScaleW qU ncolsU sU vecW| ≤ |ncolsU| * (2 * |qU| + 1)`. -/
theorem vecScaleW_length_le (qU ncolsU sU vecW : Word) :
    (vecScaleW qU ncolsU sU vecW).length ≤ ncolsU.length * (2 * qU.length + 1) :=
  wlBuildRange_length_le _ _ qU.length fun _ _ => fMulW_length_le _ _ _

/-- `vecScaleW` compiles to `CorePolyTimeFn`. -/
theorem core_vecScaleW {qFn ncFn sFn vFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hnc : CorePolyTimeFn ncFn)
    (hs : CorePolyTimeFn sFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => vecScaleW (qFn u) (ncFn u) (sFn u) (vFn u)) := by
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  let elemFn : Word → Word → Word := fun u jU =>
    fMulW (qFn u) (sFn u) (takeUnary (qFn u) (wlGetW (vFn u) jU))
  have hfn : CorePolyTimeFn (fun p => elemFn (fstWord p) (sndWord p)) :=
    core_fMulW (core_comp hq' core_fst) (core_comp hs core_fst)
      (core_takeUnary (core_comp hq' core_fst) (core_wlGetW (core_comp hv core_fst) core_snd))
  refine (core_wlBuildRange (f := elemFn) hnc hfn wq.coeff wq.deg fun u _ _ =>
    le_trans (fMulW_length_le _ _ _) (wq.toPolyWitness.len_le u)).of_eq fun _ => rfl

/-- Exactness of `vecScaleW` matching `vecScaleZ` when `0 < q`. -/
theorem vecScaleW_eq {q : Nat} (hq : 0 < q) (ncols : Nat) (s : ZMod q) (a : List (ZMod q)) :
    vecScaleW (List.replicate q true) (List.replicate ncols true)
      (List.replicate s.val true) (encZVec a) = encZVec (vecScaleZ ncols s a) := by
  dsimp only [vecScaleW, vecScaleZ]
  rw [wlBuildRange_eq]
  conv_rhs => dsimp only [encZVec]
  rw [List.map_map]
  refine congrArg encodeWordList (List.map_congr_left fun j _ => ?_)
  dsimp only [Function.comp_apply]
  rw [takeUnary_wlGetW_encZVec hq, zmod_fMulW_eq hq]

/-- Word-level `vecSubMulZ`: row `a - s * b`. -/
def vecSubMulW (qU ncolsU aW sU bW : Word) : Word :=
  wlBuildRange ncolsU fun jU =>
    fSubW qU (takeUnary qU (wlGetW aW jU)) (fMulW qU sU (takeUnary qU (wlGetW bW jU)))

/-- Length bound `|vecSubMulW qU ncolsU aW sU bW| ≤ |ncolsU| * (2 * |qU| + 1)`. -/
theorem vecSubMulW_length_le (qU ncolsU aW sU bW : Word) :
    (vecSubMulW qU ncolsU aW sU bW).length ≤ ncolsU.length * (2 * qU.length + 1) :=
  wlBuildRange_length_le _ _ qU.length fun _ _ => fSubW_length_le _ _ _

/-- `vecSubMulW` compiles to `CorePolyTimeFn`. -/
theorem core_vecSubMulW {qFn ncFn aFn sFn bFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hnc : CorePolyTimeFn ncFn)
    (ha : CorePolyTimeFn aFn) (hs : CorePolyTimeFn sFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => vecSubMulW (qFn u) (ncFn u) (aFn u) (sFn u) (bFn u)) := by
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  let elemFn : Word → Word → Word := fun u jU =>
    fSubW (qFn u) (takeUnary (qFn u) (wlGetW (aFn u) jU))
      (fMulW (qFn u) (sFn u) (takeUnary (qFn u) (wlGetW (bFn u) jU)))
  have hfn : CorePolyTimeFn (fun p => elemFn (fstWord p) (sndWord p)) :=
    core_fSubW (core_comp hq' core_fst)
      (core_takeUnary (core_comp hq' core_fst) (core_wlGetW (core_comp ha core_fst) core_snd))
      (core_fMulW (core_comp hq' core_fst) (core_comp hs core_fst)
        (core_takeUnary (core_comp hq' core_fst) (core_wlGetW (core_comp hb core_fst) core_snd)))
  refine (core_wlBuildRange (f := elemFn) hnc hfn wq.coeff wq.deg fun u _ _ =>
    le_trans (fSubW_length_le _ _ _) (wq.toPolyWitness.len_le u)).of_eq fun _ => rfl

/-- Exactness of `vecSubMulW` matching `vecSubMulZ` when `0 < q`. -/
theorem vecSubMulW_eq {q : Nat} (hq : 0 < q) (ncols : Nat) (a : List (ZMod q))
    (s : ZMod q) (b : List (ZMod q)) :
    vecSubMulW (List.replicate q true) (List.replicate ncols true)
      (encZVec a) (List.replicate s.val true) (encZVec b) =
      encZVec (vecSubMulZ ncols a s b) := by
  dsimp only [vecSubMulW, vecSubMulZ]
  rw [wlBuildRange_eq]
  conv_rhs => dsimp only [encZVec]
  rw [List.map_map]
  refine congrArg encodeWordList (List.map_congr_left fun j _ => ?_)
  dsimp only [Function.comp_apply]
  rw [takeUnary_wlGetW_encZVec hq, takeUnary_wlGetW_encZVec hq, zmod_fMulW_eq hq, zmod_fSubW_eq hq]

/-- Word-level row swap `M1` swapping rows `pU` and `r0U` inside `MW`. -/
def rrefSwapRowsW (nrowsU pU r0U MW : Word) : Word :=
  wlBuildRange nrowsU fun rU =>
    if unaryEq rU pU then wlGetW MW r0U
    else if unaryEq rU r0U then wlGetW MW pU
    else wlGetW MW rU

/-- `rrefSwapRowsW` compiles to `CorePolyTimeFn`. -/
theorem core_rrefSwapRowsW {nrFn pFn r0Fn MFn : Word → Word}
    (hnr : CorePolyTimeFn nrFn) (hp : CorePolyTimeFn pFn)
    (hr0 : CorePolyTimeFn r0Fn) (hM : CorePolyTimeFn MFn) :
    CorePolyTimeFn (fun u => rrefSwapRowsW (nrFn u) (pFn u) (r0Fn u) (MFn u)) := by
  rcases hM with ⟨wM⟩
  have hM' : CorePolyTimeFn MFn := ⟨wM⟩
  let rowFn : Word → Word → Word := fun u rU =>
    if unaryEq rU (pFn u) then wlGetW (MFn u) (r0Fn u)
    else if unaryEq rU (r0Fn u) then wlGetW (MFn u) (pFn u)
    else wlGetW (MFn u) rU
  have hfn : CorePolyTimeFn (fun p => rowFn (fstWord p) (sndWord p)) :=
    (core_iteBool (core_unaryEq core_snd (core_comp hp core_fst))
      (core_wlGetW (core_comp hM' core_fst) (core_comp hr0 core_fst))
      (core_iteBool (core_unaryEq core_snd (core_comp hr0 core_fst))
        (core_wlGetW (core_comp hM' core_fst) (core_comp hp core_fst))
        (core_wlGetW (core_comp hM' core_fst) core_snd))).of_eq fun _ => rfl
  refine (core_wlBuildRange (f := rowFn) hnr hfn wM.coeff wM.deg fun u _ _ => ?_).of_eq fun _ => rfl
  dsimp only [rowFn]
  split_ifs
  · exact le_trans (wlGetW_length_le _ _) (wM.toPolyWitness.len_le u)
  · exact le_trans (wlGetW_length_le _ _) (wM.toPolyWitness.len_le u)
  · exact le_trans (wlGetW_length_le _ _) (wM.toPolyWitness.len_le u)

private def rrefM2RowW (qU ncolsU pU cU M1 pivVec rU : Word) : Word :=
  if unaryEq rU pU then pivVec
  else vecSubMulW qU ncolsU (wlGetW M1 rU) (takeUnary qU (wlGetW (wlGetW M1 rU) cU)) pivVec

private def rrefPivElemW (cU pU pivsW jU : Word) : Word :=
  if unaryEq jU cU then true :: pU else wlGetW pivsW jU

/-- Word-level Gauss–Jordan column elimination step `rrefColStepW`. -/
def rrefColStepW (qU nrowsU ncolsU cU st : Word) : Word :=
  let pU := fstWord st
  let pivsW := fstWord (sndWord st)
  let MW := sndWord (sndWord st)
  let r0Opt := findPivotRowW qU nrowsU pU cU MW
  if r0Opt.isEmpty then st
  else
    let r0U := r0Opt.tail
    let M1 := rrefSwapRowsW nrowsU pU r0U MW
    let invW := fInvW qU (takeUnary qU (wlGetW (wlGetW M1 pU) cU))
    let pivVec := vecScaleW qU ncolsU invW (wlGetW M1 pU)
    let M2 := wlBuildRange nrowsU (rrefM2RowW qU ncolsU pU cU M1 pivVec)
    let pivs' := wlBuildRange ncolsU (rrefPivElemW cU pU pivsW)
    pairWord (true :: pU) (pairWord pivs' M2)

/-- `rrefColStepW` compiles to `CorePolyTimeFn`. -/
theorem core_rrefColStepW {qFn nrFn ncFn cFn stFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hnr : CorePolyTimeFn nrFn)
    (hnc : CorePolyTimeFn ncFn) (hc : CorePolyTimeFn cFn) (hst : CorePolyTimeFn stFn) :
    CorePolyTimeFn (fun u => rrefColStepW (qFn u) (nrFn u) (ncFn u) (cFn u) (stFn u)) := by
  have hpU := core_fst_of hst
  have hpivsW := core_fst_of (core_snd_of hst)
  have hMW := core_snd_of (core_snd_of hst)
  have hr0Opt := core_findPivotRowW hq hnr hpU hc hMW
  have hr0U := core_tailW_of hr0Opt
  have hM1 := core_rrefSwapRowsW hnr hpU hr0U hMW
  have hinv := core_fInvW hq (core_takeUnary hq (core_wlGetW (core_wlGetW hM1 hpU) hc))
  have hpivVec := core_vecScaleW hq hnc hinv (core_wlGetW hM1 hpU)
  rcases hq with ⟨wq⟩; rcases hnc with ⟨wnc⟩; rcases hst with ⟨wst⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  have hnc' : CorePolyTimeFn ncFn := ⟨wnc⟩
  have hst' : CorePolyTimeFn stFn := ⟨wst⟩
  let rowFn : Word → Word → Word := fun u rU =>
    let pU := fstWord (stFn u); let MW := sndWord (sndWord (stFn u))
    let M1 := rrefSwapRowsW (nrFn u) pU (findPivotRowW (qFn u) (nrFn u) pU (cFn u) MW).tail MW
    let invW := fInvW (qFn u) (takeUnary (qFn u) (wlGetW (wlGetW M1 pU) (cFn u)))
    rrefM2RowW (qFn u) (ncFn u) pU (cFn u) M1 (vecScaleW (qFn u) (ncFn u) invW (wlGetW M1 pU)) rU
  have hM2_row : CorePolyTimeFn (fun p => rowFn (fstWord p) (sndWord p)) := by
    have hpU1 := core_comp hpU core_fst
    have hc1 := core_comp hc core_fst
    have hq1 := core_comp hq' core_fst
    have hnc1 := core_comp hnc' core_fst
    have hM11 := core_comp hM1 core_fst
    have hpiv1 := core_comp hpivVec core_fst
    exact (core_iteBool (core_unaryEq core_snd hpU1) hpiv1
      (core_vecSubMulW hq1 hnc1 (core_wlGetW hM11 core_snd)
        (core_takeUnary hq1 (core_wlGetW (core_wlGetW hM11 core_snd) hc1)) hpiv1)).of_eq
      fun _ => rfl
  let cM := wnc.coeff * (2 * wq.coeff + 1) + 1
  let kM := wnc.deg + wq.deg
  have hM2 : CorePolyTimeFn (fun u => wlBuildRange (nrFn u) (rowFn u)) := by
    refine core_wlBuildRange (f := rowFn) hnr hM2_row cM kM fun u _ _ => ?_
    have h1 : 1 ≤ (u.length + 1) ^ wnc.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : 1 ≤ (u.length + 1) ^ wq.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hbd : (ncFn u).length * (2 * (qFn u).length + 1) ≤ cM * (u.length + 1) ^ kM := by
      have hm := Nat.mul_le_mul (wnc.toPolyWitness.len_le u)
        (show 2 * (qFn u).length + 1 ≤ (2 * wq.coeff + 1) * (u.length + 1) ^ wq.deg by
          have := wq.toPolyWitness.len_le u; nlinarith)
      have hexp : (u.length + 1) ^ wnc.deg * (u.length + 1) ^ wq.deg = (u.length + 1) ^ kM := by
        rw [← Nat.pow_add]
      dsimp only [cM]
      calc _ ≤ _ := hm
        _ = wnc.coeff * (2 * wq.coeff + 1) * (u.length + 1) ^ kM := by rw [← hexp]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
    dsimp only [rowFn, rrefM2RowW]
    split_ifs
    · exact le_trans (vecScaleW_length_le _ _ _ _) hbd
    · exact le_trans (vecSubMulW_length_le _ _ _ _ _) hbd
  let pivFn : Word → Word → Word := fun u jU =>
    rrefPivElemW (cFn u) (fstWord (stFn u)) (fstWord (sndWord (stFn u))) jU
  have hpivs_row : CorePolyTimeFn (fun p => pivFn (fstWord p) (sndWord p)) :=
    (core_iteBool (core_unaryEq core_snd (core_comp hc core_fst))
      (core_consBit_of (core_comp hpU core_fst) true)
      (core_wlGetW (core_comp hpivsW core_fst) core_snd)).of_eq fun _ => rfl
  have hpivs' : CorePolyTimeFn (fun u => wlBuildRange (ncFn u) (pivFn u)) := by
    refine core_wlBuildRange (f := pivFn) hnc' hpivs_row (wst.coeff + 1) wst.deg fun u _ _ => ?_
    have hst_len := wst.toPolyWitness.len_le u
    have hpU_le : (fstWord (stFn u)).length ≤ (stFn u).length := fstWord_length_le _
    have hpivs_le : (fstWord (sndWord (stFn u))).length ≤ (stFn u).length :=
      le_trans (fstWord_length_le _) (sndWord_length_le _)
    have h1 : 1 ≤ (u.length + 1) ^ wst.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [pivFn, rrefPivElemW]
    split_ifs
    · simp only [List.length_cons]; nlinarith
    · exact le_trans (le_trans (wlGetW_length_le _ _) hpivs_le) (by nlinarith)
  exact (core_iteBool (core_isNil_of hr0Opt) hst'
    (core_pair (core_consBit_of hpU true) (core_pair hpivs' hM2))).of_eq fun _ => rfl

/-- Canonical word encoding of an `RREFStateZ q`. -/
def encRREFState {q : Nat} (st : RREFStateZ q) : Word :=
  pairWord (List.replicate st.1 true) (pairWord (encPivsW st.2.1) (encZMat st.2.2))

/-- Exactness of `rrefColStepW` matching `rrefColStepZ` for prime `q`. -/
theorem rrefColStepW_eq {q : Nat} (hq : Nat.Prime q) (nrows ncols c : Nat)
    (st : RREFStateZ q) :
    rrefColStepW (List.replicate q true) (List.replicate nrows true)
      (List.replicate ncols true) (List.replicate c true) (encRREFState st) =
      encRREFState (rrefColStepZ nrows ncols c st) := by
  dsimp only [rrefColStepW, rrefColStepZ, encRREFState]
  simp only [fstWord_pairWord, sndWord_pairWord, findPivotRowW_eq hq.pos]
  cases hfind : findPivotRowZ nrows st.1 c st.2.2 with
  | none => rfl
  | some r0 =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      have hM1 : rrefSwapRowsW (List.replicate nrows true) (List.replicate st.1 true)
          (List.replicate r0 true) (encZMat st.2.2) =
          encZMat ((List.range nrows).map fun r =>
            if r = st.1 then st.2.2.getD r0 []
            else if r = r0 then st.2.2.getD st.1 []
            else st.2.2.getD r []) := by
        dsimp only [rrefSwapRowsW]
        rw [wlBuildRange_eq]
        conv_rhs => dsimp only [encZMat]
        rw [List.map_map]
        refine congrArg encodeWordList (List.map_congr_left fun r _ => ?_)
        dsimp only [Function.comp_apply]
        simp only [unaryEq_eq, List.length_replicate]
        by_cases hrp : r = st.1
        · subst hrp; simp only [decide_true, ↓reduceIte, wlGetW_encZMat]
        · by_cases hrr0 : r = r0
          · subst hrr0
            simp only [hrp, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte, wlGetW_encZMat]
          · simp only [hrp, hrr0, decide_false, Bool.false_eq_true, ↓reduceIte, wlGetW_encZMat]
      set M1Z := (List.range nrows).map fun r =>
        if r = st.1 then st.2.2.getD r0 []
        else if r = r0 then st.2.2.getD st.1 []
        else st.2.2.getD r []
      rw [hM1, wlGetW_encZMat, takeUnary_wlGetW_encZVec hq.pos, zmod_fInvW_eq hq,
        vecScaleW_eq hq.pos]
      set invZ := zmodInv q ((M1Z.getD st.1 []).getD c 0)
      set pivVecZ := vecScaleZ ncols invZ (M1Z.getD st.1 [])
      have hM2 : wlBuildRange (List.replicate nrows true)
          (rrefM2RowW (List.replicate q true) (List.replicate ncols true)
            (List.replicate st.1 true) (List.replicate c true) (encZMat M1Z) (encZVec pivVecZ)) =
          encZMat ((List.range nrows).map fun r =>
            if r = st.1 then pivVecZ
            else vecSubMulZ ncols (M1Z.getD r []) ((M1Z.getD r []).getD c 0) pivVecZ) := by
        rw [wlBuildRange_eq]
        conv_rhs => dsimp only [encZMat]
        rw [List.map_map]
        refine congrArg encodeWordList (List.map_congr_left fun r _ => ?_)
        dsimp only [Function.comp_apply, rrefM2RowW]
        simp only [unaryEq_eq, List.length_replicate]
        by_cases hrp : r = st.1
        · simp only [hrp, decide_true, ↓reduceIte]
        · simp only [hrp, decide_false, Bool.false_eq_true, ↓reduceIte,
            wlGetW_encZMat, takeUnary_wlGetW_encZVec hq.pos, vecSubMulW_eq hq.pos]
      have hpivs : wlBuildRange (List.replicate ncols true)
          (rrefPivElemW (List.replicate c true) (List.replicate st.1 true) (encPivsW st.2.1)) =
          encPivsW ((List.range ncols).map fun j => if j = c then some st.1 else st.2.1.getD j none) := by
        rw [wlBuildRange_eq]
        conv_rhs => dsimp only [encPivsW]
        rw [List.map_map]
        refine congrArg encodeWordList (List.map_congr_left fun j _ => ?_)
        dsimp only [Function.comp_apply, rrefPivElemW]
        simp only [unaryEq_eq, List.length_replicate, wlGetW_encPivsW]
        by_cases hj : j = c
        · simp only [hj, decide_true, ↓reduceIte, List.replicate_succ]
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hM2, hpivs, ← List.replicate_succ]

/-- Word-level Gauss–Jordan RREF `rrefMatW`. -/
def rrefMatW (qU nrowsU ncolsU MW : Word) : Word :=
  let initPivs := wlBuildRange ncolsU fun _ => []
  (List.range ncolsU.length).foldl (fun st c =>
    rrefColStepW qU nrowsU ncolsU (List.replicate c true) st) (pairWord [] (pairWord initPivs MW))

private theorem wlGetW_wlBuildRange_length_le (nU : Word) (f : Word → Word) (B : Nat)
    (hf : ∀ k < nU.length, (f (List.replicate k true)).length ≤ B) (idx : Word) :
    (wlGetW (wlBuildRange nU f) idx).length ≤ B := by
  have hindep : ∀ (w₁ w₂ acc : Word), w₁.length = w₂.length →
      w₁.foldl (fun rem _ => sndWord rem) acc = w₂.foldl (fun rem _ => sndWord rem) acc := by
    intro w₁; induction w₁ with
    | nil => intro w₂ acc h; cases w₂ with | nil => rfl | cons _ _ => simp at h
    | cons _ ws₁ ih =>
        intro w₂ acc h; cases w₂ with | nil => simp at h | cons _ ws₂ =>
        simp only [List.foldl_cons]; exact ih ws₂ _ (by simpa using h)
  dsimp only [wlGetW]
  rw [hindep idx (List.replicate idx.length true) _ (List.length_replicate ..).symm]
  have heq : wlBuildRange nU f = wlBuildRange (List.replicate nU.length true) f := by
    simp only [wlBuildRange, List.length_replicate]
  rw [heq, wlBuildRange_eq]
  let xs := (List.range nU.length).map fun k => f (List.replicate k true)
  change (wlGetW (encodeWordList xs) (List.replicate idx.length true)).length ≤ B
  rw [wlGetW_spec, List.getD_eq_getElem?_getD]
  cases h : xs[idx.length]? with
  | none => simp only [Option.getD_none, List.length_nil, Nat.zero_le]
  | some w =>
      simp only [Option.getD_some]
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      exact hf k (List.mem_range.mp hk)

private theorem rrefColStepW_bounds (qU nrU ncU cU st : Word) (k Bp BM : Nat)
    (hk : k < ncU.length)
    (hp1 : isPairWord st = true) (hp2 : isPairWord (sndWord st) = true)
    (hpU : (fstWord st).length ≤ k)
    (hpivs : (fstWord (sndWord st)).length ≤ Bp)
    (hpivs_elem : ∀ idx : Word, (wlGetW (fstWord (sndWord st)) idx).length ≤ ncU.length + 1)
    (hMat : (sndWord (sndWord st)).length ≤ BM)
    (hBp : ncU.length * (2 * (ncU.length + 1) + 1) ≤ Bp)
    (hBM : nrU.length * (2 * (ncU.length * (2 * qU.length + 1)) + 1) ≤ BM) :
    let st' := rrefColStepW qU nrU ncU cU st
    isPairWord st' = true ∧ isPairWord (sndWord st') = true ∧
    (fstWord st').length ≤ k + 1 ∧
    (fstWord (sndWord st')).length ≤ Bp ∧
    (∀ idx : Word, (wlGetW (fstWord (sndWord st')) idx).length ≤ ncU.length + 1) ∧
    (sndWord (sndWord st')).length ≤ BM := by
  dsimp only [rrefColStepW]
  generalize hb : (findPivotRowW qU nrU (fstWord st) cU (sndWord (sndWord st))).isEmpty = b
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
    refine ⟨isPairWord_pairWord _ _, isPairWord_pairWord _ _, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · refine le_trans (wlBuildRange_length_le _ _ (ncU.length + 1) fun j _ => ?_) hBp
      dsimp only [rrefPivElemW]
      cases unaryEq (List.replicate j true) cU
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpivs_elem _
      · simp only [↓reduceIte, List.length_cons]; omega
    · intro idx
      refine wlGetW_wlBuildRange_length_le _ _ (ncU.length + 1) (fun j _ => ?_) idx
      dsimp only [rrefPivElemW]
      cases unaryEq (List.replicate j true) cU
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpivs_elem _
      · simp only [↓reduceIte, List.length_cons]; omega
    · refine le_trans (wlBuildRange_length_le _ _ (ncU.length * (2 * qU.length + 1)) fun r _ => ?_) hBM
      dsimp only [rrefM2RowW]
      cases unaryEq (List.replicate r true) (fstWord st)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact vecSubMulW_length_le _ _ _ _ _
      · simp only [↓reduceIte]; exact vecScaleW_length_le _ _ _ _
  · simp only [↓reduceIte]
    exact ⟨hp1, hp2, Nat.le_trans hpU (Nat.le_succ k), hpivs, hpivs_elem, hMat⟩

/-- `rrefMatW` compiles to `CorePolyTimeFn`. -/
theorem core_rrefMatW {qFn nrFn ncFn MFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hnr : CorePolyTimeFn nrFn)
    (hnc : CorePolyTimeFn ncFn) (hM : CorePolyTimeFn MFn) :
    CorePolyTimeFn (fun u => rrefMatW (qFn u) (nrFn u) (ncFn u) (MFn u)) := by
  let nilFn : Word → Word → Word := fun _ _ => []
  have hinitPivs : CorePolyTimeFn (fun u => wlBuildRange (ncFn u) (nilFn u)) :=
    core_wlBuildRange (f := nilFn) hnc (core_const []) 1 0 (fun _ _ _ => by simp [nilFn])
  have hinit := core_pair (core_const []) (core_pair hinitPivs hM)
  let stepFn : Word → Word → Word → Word := fun u cU st =>
    rrefColStepW (qFn u) (nrFn u) (ncFn u) cU st
  have hq_comp : CorePolyTimeFn (fun p => qFn (fstWord p)) := core_comp hq core_fst
  have hnr_comp : CorePolyTimeFn (fun p => nrFn (fstWord p)) := core_comp hnr core_fst
  have hnc_comp : CorePolyTimeFn (fun p => ncFn (fstWord p)) := core_comp hnc core_fst
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_rrefColStepW hq_comp hnr_comp hnc_comp
      (core_fst_of core_snd) (core_snd_of core_snd)).of_eq fun _ => rfl
  rcases hq with ⟨wq⟩; rcases hnr with ⟨wnr⟩; rcases hnc with ⟨wnc⟩; rcases hM with ⟨wM⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  have hnr' : CorePolyTimeFn nrFn := ⟨wnr⟩
  have hnc' : CorePolyTimeFn ncFn := ⟨wnc⟩
  have hM' : CorePolyTimeFn MFn := ⟨wM⟩
  let deg := max wq.deg (max wnr.deg (max wnc.deg wM.deg)) + 1
  let Bp (u : Word) := (ncFn u).length * (2 * ((ncFn u).length + 1) + 1)
  let BM (u : Word) := (MFn u).length + (nrFn u).length * (2 * ((ncFn u).length * (2 * (qFn u).length + 1)) + 1)
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    k ≤ (ncFn u).length ∧ isPairWord st = true ∧ isPairWord (sndWord st) = true ∧
    (fstWord st).length ≤ k ∧ (fstWord (sndWord st)).length ≤ Bp u ∧
    (∀ idx : Word, (wlGetW (fstWord (sndWord st)) idx).length ≤ (ncFn u).length + 1) ∧
    (sndWord (sndWord st)).length ≤ BM u
  let C := 2 * (wnc.coeff + 1) + 2 * (wnc.coeff * (2 * wnc.coeff + 3) + 1) +
    (wM.coeff + wnr.coeff * (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) + 1) + 10
  have hfold := core_boundedIndexFold (stepFn := stepFn) hnc' hinit hstep Inv C (3 * deg)
    (fun u => by
      refine ⟨Nat.zero_le _, isPairWord_pairWord _ _, isPairWord_pairWord _ _, ?_, ?_, ?_, ?_⟩
      · simp
      · simp only [sndWord_pairWord, fstWord_pairWord]
        refine le_trans (wlBuildRange_length_le _ _ 0 fun _ _ => Nat.le_refl _) ?_
        dsimp only [Bp]
        exact Nat.mul_le_mul_left _ (by omega)
      · simp only [sndWord_pairWord, fstWord_pairWord]
        exact fun idx => wlGetW_wlBuildRange_length_le _ _ 0 (fun _ _ => Nat.le_refl _) idx |>.trans
          (Nat.zero_le _)
      · simp only [sndWord_pairWord]; dsimp only [BM]; exact Nat.le_add_right _ _)
    (fun u k st hk ⟨_, hp1, hp2, hpU, hpivs, hpivs_elem, hMat⟩ =>
      ⟨hk, rrefColStepW_bounds (qFn u) (nrFn u) (ncFn u) (List.replicate k true) st
        k (Bp u) (BM u) hk hp1 hp2 hpU hpivs hpivs_elem hMat (Nat.le_refl _) (Nat.le_add_left _ _)⟩)
    (fun u k st ⟨hk, hp1, hp2, hpU, hpivs, _, hMat⟩ => by
      have hp1_eq : pairWord (fstWord st) (sndWord st) = st := by
        simpa only [isPairWord, beq_iff_eq] using hp1
      have hp2_eq : pairWord (fstWord (sndWord st)) (sndWord (sndWord st)) = sndWord st := by
        simpa only [isPairWord, beq_iff_eq] using hp2
      have hlen_st : st.length = 2 * (fstWord st).length +
          (2 * (fstWord (sndWord st)).length + (sndWord (sndWord st)).length + 1) + 1 := by
        conv_lhs => rw [← hp1_eq, pairWord_length, ← hp2_eq, pairWord_length]
      have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      set X := (u.length + 1) ^ deg
      have hX1 : 1 ≤ X := Nat.one_le_pow _ _ h1
      have hX2 : X ≤ X * X := Nat.le_mul_of_pos_right X hX1
      have hX3 : X * X ≤ X * X * X := Nat.le_mul_of_pos_right _ hX1
      have hXX3 : (u.length + 1) ^ (3 * deg) = X * X * X := by
        dsimp only [X]; rw [show 3 * deg = deg + deg + deg by omega, Nat.pow_add, Nat.pow_add]
      have hw_q : (qFn u).length ≤ wq.coeff * X :=
        le_trans (wq.toPolyWitness.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega)))
      have hw_nr : (nrFn u).length ≤ wnr.coeff * X :=
        le_trans (wnr.toPolyWitness.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega)))
      have hw_nc : (ncFn u).length ≤ wnc.coeff * X :=
        le_trans (wnc.toPolyWitness.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega)))
      have hw_M : (MFn u).length ≤ wM.coeff * X :=
        le_trans (wM.toPolyWitness.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega)))
      have hBp_bd : Bp u ≤ (wnc.coeff * (2 * wnc.coeff + 3)) * (X * X * X) := by
        dsimp only [Bp]
        have hnc2 : 2 * ((ncFn u).length + 1) + 1 ≤ (2 * wnc.coeff + 3) * X := by
          have h1' : 3 ≤ 3 * X := by have := Nat.mul_le_mul_left 3 hX1; omega
          have h2' := Nat.mul_le_mul_left 2 hw_nc
          rw [← Nat.mul_assoc] at h2'
          rw [Nat.add_mul]; omega
        have hm := Nat.mul_le_mul hw_nc hnc2
        calc _ ≤ wnc.coeff * X * ((2 * wnc.coeff + 3) * X) := hm
          _ = wnc.coeff * (2 * wnc.coeff + 3) * (X * X) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hX3
      have hBM_bd : BM u ≤ (wM.coeff + wnr.coeff * (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) + 1) *
          (X * X * X) := by
        dsimp only [BM]
        have hinner : (ncFn u).length * (2 * (qFn u).length + 1) ≤ (wnc.coeff * (2 * wq.coeff + 1)) * (X * X) := by
          have hq2 : 2 * (qFn u).length + 1 ≤ (2 * wq.coeff + 1) * X := by
            have h2' := Nat.mul_le_mul_left 2 hw_q
            rw [← Nat.mul_assoc] at h2'
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hm := Nat.mul_le_mul hw_nc hq2
          calc _ ≤ _ := hm
            _ = _ := by ring
        have houter : (nrFn u).length * (2 * ((ncFn u).length * (2 * (qFn u).length + 1)) + 1) ≤
            wnr.coeff * (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) * (X * X * X) := by
          have hXX1 : 1 ≤ X * X := Nat.le_trans hX1 hX2
          have hmul2 : 2 * ((ncFn u).length * (2 * (qFn u).length + 1)) + 1 ≤
              (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) * (X * X) := by
            have h2' : 2 * ((ncFn u).length * (2 * (qFn u).length + 1)) ≤
                2 * (wnc.coeff * (2 * wq.coeff + 1)) * (X * X) :=
              le_trans (Nat.mul_le_mul_left 2 hinner) (by rw [← Nat.mul_assoc])
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hm := Nat.mul_le_mul hw_nr hmul2
          calc _ ≤ _ := hm
            _ = _ := by ring
        have hM1 : (MFn u).length ≤ wM.coeff * (X * X * X) :=
          le_trans hw_M (Nat.mul_le_mul_left _ (le_trans hX2 hX3))
        have hadd := Nat.add_le_add hM1 houter
        have hrhs : wM.coeff * (X * X * X) +
            wnr.coeff * (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) * (X * X * X) ≤
            (wM.coeff + wnr.coeff * (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) + 1) * (X * X * X) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        exact le_trans hadd hrhs
      have hXXX : 1 ≤ X * X * X := le_trans hX1 (le_trans hX2 hX3)
      have hst_p : (fstWord st).length ≤ (wnc.coeff + 1) * (X * X * X) := by
        have hx := le_trans (le_trans hpU hk) hw_nc
        have hx3 := le_trans hx (Nat.mul_le_mul_left _ (le_trans hX2 hX3))
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hpivs_x : (fstWord (sndWord st)).length ≤ (wnc.coeff * (2 * wnc.coeff + 3)) * (X * X * X) :=
        le_trans hpivs hBp_bd
      have hMat_x : (sndWord (sndWord st)).length ≤
          (wM.coeff + wnr.coeff * (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) + 1) * (X * X * X) :=
        le_trans hMat hBM_bd
      rw [hlen_st, hXX3]
      have hbd1 : 2 * (fstWord st).length +
            (2 * (fstWord (sndWord st)).length + (sndWord (sndWord st)).length + 1) + 1 ≤
          2 * ((wnc.coeff + 1) * (X * X * X)) +
            (2 * ((wnc.coeff * (2 * wnc.coeff + 3)) * (X * X * X)) +
              (wM.coeff + wnr.coeff * (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) + 1) * (X * X * X)) +
            2 * (X * X * X) := by
        have h2 : 2 ≤ 2 * (X * X * X) := by
          have := Nat.mul_le_mul_left 2 hXXX; omega
        have hmul1 := Nat.mul_le_mul_left 2 hst_p
        have hmul2 := Nat.mul_le_mul_left 2 hpivs_x
        omega
      calc 2 * (fstWord st).length + (2 * (fstWord (sndWord st)).length + (sndWord (sndWord st)).length + 1) + 1
          ≤ _ := hbd1
        _ = (2 * (wnc.coeff + 1) + 2 * (wnc.coeff * (2 * wnc.coeff + 3)) +
              (wM.coeff + wnr.coeff * (2 * (wnc.coeff * (2 * wq.coeff + 1)) + 1) + 1) + 2) * (X * X * X) := by
            ring
        _ ≤ C * (X * X * X) := Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
  exact hfold.of_eq fun _ => by dsimp only [rrefMatW, stepFn, nilFn]

/-- Exactness of `rrefMatW` matching `rrefMatZ` for prime `q`. -/
theorem rrefMatW_eq {q : Nat} (hq : Nat.Prime q) (nrows ncols : Nat) (M : List (List (ZMod q))) :
    rrefMatW (List.replicate q true) (List.replicate nrows true) (List.replicate ncols true)
      (encZMat M) = encRREFState (rrefMatZ nrows ncols M) := by
  dsimp only [rrefMatW, rrefMatZ]
  rw [List.length_replicate]
  have hinit : wlBuildRange (List.replicate ncols true) (fun _ => []) =
      encPivsW (List.replicate ncols none) := by
    rw [wlBuildRange_eq]
    dsimp only [encPivsW]
    rw [List.map_const', List.length_range, List.map_replicate]
  have hinit_st : pairWord [] (pairWord (wlBuildRange (List.replicate ncols true) fun _ => [])
      (encZMat M)) = encRREFState (0, List.replicate ncols none, M) := by
    rw [hinit]; rfl
  rw [hinit_st]
  have hfold : ∀ m : Nat,
      (List.range m).foldl (fun st c =>
        rrefColStepW (List.replicate q true) (List.replicate nrows true)
          (List.replicate ncols true) (List.replicate c true) st)
        (encRREFState (0, List.replicate ncols none, M)) =
      encRREFState ((List.range m).foldl (fun st c => rrefColStepZ nrows ncols c st)
        (0, List.replicate ncols none, M)) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        conv_rhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih, rrefColStepW_eq hq]
  exact hfold ncols

private def rrefCFreeW (ncolsU pivsW : Word) : Word :=
  ((List.range ncolsU.length).foldl (fun acc j =>
    let jU := List.replicate j true
    if acc.isEmpty && (wlGetW pivsW jU).isEmpty then true :: jU else acc) []).tail

private theorem core_rrefCFreeW {ncFn pivFn : Word → Word}
    (hnc : CorePolyTimeFn ncFn) (hpivs : CorePolyTimeFn pivFn) :
    CorePolyTimeFn (fun u => rrefCFreeW (ncFn u) (pivFn u)) := by
  rcases hnc with ⟨wnc⟩
  have hnc' : CorePolyTimeFn ncFn := ⟨wnc⟩
  let stepFn : Word → Word → Word → Word := fun u jU acc =>
    if acc.isEmpty && (wlGetW (pivFn u) jU).isEmpty then true :: jU else acc
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool
      (core_andBit (core_isNil_of (core_snd_of core_snd))
        (core_isNil_of (core_wlGetW (core_comp hpivs core_fst) (core_fst_of core_snd))))
      (core_consBit_of (core_fst_of core_snd) true)
      (core_snd_of core_snd)).of_eq fun _ => rfl
  exact core_tailW_of (core_boundedIndexFold (stepFn := stepFn) hnc' (core_const []) hstep
    (fun u k acc => k ≤ (ncFn u).length ∧ acc.length ≤ k) (wnc.coeff + 1) wnc.deg
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k acc hk ⟨_, hacc⟩ => by
      dsimp only [stepFn]; refine ⟨hk, ?_⟩
      split_ifs
      · simp only [List.length_cons, List.length_replicate]; exact Nat.le_refl _
      · omega)
    (fun u k acc ⟨hk, hacc⟩ => by
      have h1 : 1 ≤ (u.length + 1) ^ wnc.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have := wnc.toPolyWitness.len_le u
      nlinarith))

/-- Word-level kernel vector extraction `rrefKernelVecW` matching `rrefKernelVecZ`. -/
def rrefKernelVecW (qU ncolsU st : Word) : Word :=
  let pivsW := fstWord (sndWord st)
  let MW := sndWord (sndWord st)
  let cFreeU := rrefCFreeW ncolsU pivsW
  wlBuildRange ncolsU fun jU =>
    if unaryEq jU cFreeU then takeUnary qU [true]
    else
      let piv := wlGetW pivsW jU
      if piv.isEmpty then []
      else fSubW qU [] (takeUnary qU (wlGetW (wlGetW MW piv.tail) cFreeU))

/-- `rrefKernelVecW` compiles to `CorePolyTimeFn`. -/
theorem core_rrefKernelVecW {qFn ncFn stFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hnc : CorePolyTimeFn ncFn) (hst : CorePolyTimeFn stFn) :
    CorePolyTimeFn (fun u => rrefKernelVecW (qFn u) (ncFn u) (stFn u)) := by
  have hpivsW := core_fst_of (core_snd_of hst)
  have hMW := core_snd_of (core_snd_of hst)
  have hcFreeU := core_rrefCFreeW hnc hpivsW
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  let elemFn : Word → Word → Word := fun u jU =>
    let qU := qFn u; let pivsW := fstWord (sndWord (stFn u)); let MW := sndWord (sndWord (stFn u))
    let cFreeU := rrefCFreeW (ncFn u) pivsW
    if unaryEq jU cFreeU then takeUnary qU [true]
    else
      let piv := wlGetW pivsW jU
      if piv.isEmpty then []
      else fSubW qU [] (takeUnary qU (wlGetW (wlGetW MW piv.tail) cFreeU))
  have hrow : CorePolyTimeFn (fun p => elemFn (fstWord p) (sndWord p)) := by
    have hq1 := core_comp hq' core_fst
    have hpivs1 := core_comp hpivsW core_fst
    have hM1 := core_comp hMW core_fst
    have hcf1 := core_comp hcFreeU core_fst
    have hpiv := core_wlGetW hpivs1 core_snd
    exact (core_iteBool (core_unaryEq core_snd hcf1) (core_takeUnary hq1 (core_const [true]))
      (core_iteBool (core_isNil_of hpiv) (core_const [])
        (core_fSubW hq1 (core_const [])
          (core_takeUnary hq1 (core_wlGetW (core_wlGetW hM1 (core_tailW_of hpiv)) hcf1))))).of_eq
      fun _ => rfl
  refine (core_wlBuildRange (f := elemFn) hnc hrow wq.coeff wq.deg fun u _ _ => by
    have hbd := wq.toPolyWitness.len_le u
    dsimp only [elemFn]
    split_ifs
    · exact le_trans (takeUnary_length_le _ _) hbd
    · exact Nat.zero_le _
    · exact le_trans (fSubW_length_le _ _ _) hbd).of_eq fun _ => rfl

/-- Exactness of `rrefKernelVecW` matching `rrefKernelVecZ` for prime `q`. -/
theorem rrefKernelVecW_eq {q : Nat} (hq : Nat.Prime q) (ncols : Nat) (st : RREFStateZ q) :
    rrefKernelVecW (List.replicate q true) (List.replicate ncols true) (encRREFState st) =
      encZVec (rrefKernelVecZ ncols st) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq2 : 2 ≤ q := hq.two_le
  dsimp only [rrefKernelVecW, rrefCFreeW, rrefKernelVecZ, encRREFState]
  simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
  have hcFree :
      ((List.range ncols).foldl (fun acc j =>
        let jU := List.replicate j true
        if acc.isEmpty && (wlGetW (encPivsW st.2.1) jU).isEmpty then true :: jU else acc) []).tail =
      List.replicate (((List.range ncols).find? fun j =>
        match st.2.1.getD j none with | none => true | some _ => false).getD 0) true := by
    have hgen : ∀ m : Nat,
        (List.range m).foldl (fun acc j =>
          let jU := List.replicate j true
          if acc.isEmpty && (wlGetW (encPivsW st.2.1) jU).isEmpty then true :: jU else acc) [] =
        match (List.range m).find? fun j =>
          match st.2.1.getD j none with | none => true | some _ => false with
        | none => []
        | some j0 => true :: List.replicate j0 true := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.find?_append, ih]
          cases hprev : (List.range m).find? _ with
          | some j0 => simp
          | none =>
              simp only [Option.none_or, List.find?_cons, List.find?_nil, wlGetW_encPivsW,
                List.isEmpty_nil, Bool.true_and]
              cases st.2.1.getD m none with
              | none => simp
              | some r => simp
    rw [hgen ncols]
    cases ((List.range ncols).find? _) with
    | none => rfl
    | some j0 => rfl
  rw [hcFree]
  set cFree := ((List.range ncols).find? fun j =>
    match st.2.1.getD j none with | none => true | some _ => false).getD 0
  refine wlBuildRange_eq_encZVec ncols _ _ fun j _ => ?_
  change (if unaryEq (List.replicate j true) (List.replicate cFree true) then
      takeUnary (List.replicate q true) [true]
    else
      let piv := wlGetW (encPivsW st.2.1) (List.replicate j true)
      if piv.isEmpty then []
      else fSubW (List.replicate q true) []
        (takeUnary (List.replicate q true)
          (wlGetW (wlGetW (encZMat st.2.2) piv.tail) (List.replicate cFree true)))) =
    List.replicate (if j = cFree then (1 : ZMod q)
      else match st.2.1.getD j none with
        | none => 0
        | some r => -((st.2.2.getD r []).getD cFree 0)).val true
  rw [unaryEq_eq, List.length_replicate, List.length_replicate]
  by_cases hj : j = cFree
  · simp only [hj, decide_true, ↓reduceIte, takeUnary_eq, List.length_replicate]
    rw [List.take_of_length_le (by simp only [List.length_singleton]; omega), ZMod.val_one'' hq.ne_one]
    rfl
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, wlGetW_encPivsW]
    cases st.2.1.getD j none with
    | none => simp only [List.isEmpty_nil, ↓reduceIte, ZMod.val_zero, List.replicate_zero]
    | some r =>
        have hem : (List.replicate (r + 1) true).isEmpty = false := rfl
        have htail : (List.replicate (r + 1) true).tail = List.replicate r true := rfl
        rw [hem, htail]
        simp only [Bool.false_eq_true, ↓reduceIte, wlGetW_encZMat, takeUnary_wlGetW_encZVec hq.pos]
        have h0 : ([] : Word) = List.replicate (0 : ZMod q).val true := by simp [ZMod.val_zero]
        rw [h0, zmod_fSubW_eq hq.pos, zero_sub]

/-- Word-level degree scan `dE` up to `e` for `polyExactDivW`. -/
def polyDegBoundedW (qU eU EW : Word) : Word :=
  ((List.range (eU.length + 1)).foldl (fun acc j =>
    let jU := List.replicate j true
    if !(takeUnary qU (wlGetW EW jU)).isEmpty then true :: jU else acc) []).tail

/-- `polyDegBoundedW` compiles to `CorePolyTimeFn`. -/
theorem core_polyDegBoundedW {qFn eFn EFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (he : CorePolyTimeFn eFn) (hE : CorePolyTimeFn EFn) :
    CorePolyTimeFn (fun u => polyDegBoundedW (qFn u) (eFn u) (EFn u)) := by
  rcases he with ⟨we⟩
  have he' : CorePolyTimeFn eFn := ⟨we⟩
  let stepFn : Word → Word → Word → Word := fun u jU acc =>
    if !(takeUnary (qFn u) (wlGetW (EFn u) jU)).isEmpty then true :: jU else acc
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool
      (core_notBit (core_isNil_of (core_takeUnary (core_comp hq core_fst)
        (core_wlGetW (core_comp hE core_fst) (core_fst_of core_snd)))))
      (core_consBit_of (core_fst_of core_snd) true)
      (core_snd_of core_snd)).of_eq fun _ => rfl
  refine (core_tailW_of (core_boundedIndexFold (stepFn := stepFn) (core_consBit_of he' true) (core_const []) hstep
    (fun u k acc => k ≤ (eFn u).length + 1 ∧ acc.length ≤ k) (we.coeff + 2) we.deg
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k acc hk ⟨_, hacc⟩ => by
      dsimp only [stepFn]; refine ⟨hk, ?_⟩
      split_ifs
      · simp only [List.length_cons, List.length_replicate]; exact Nat.le_refl _
      · omega)
    (fun u k acc ⟨hk, hacc⟩ => by
      have h1 : 1 ≤ (u.length + 1) ^ we.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have := we.toPolyWitness.len_le u
      nlinarith))).of_eq fun _ => rfl

private def polyDivRemElemW (qU dEU EW remW kU ckW jU : Word) : Word :=
  if unaryLe kU jU && unaryLe (dropUnary kU jU) dEU then
    fSubW qU (takeUnary qU (wlGetW remW jU))
      (fMulW qU ckW (takeUnary qU (wlGetW EW (dropUnary kU jU))))
  else takeUnary qU (wlGetW remW jU)

/-- One top-down exact polynomial division step at step index `stepU` (`k = n - 1 - step`). -/
def polyExactDivStepW (qU nU eU dEU invLW EW stepU st : Word) : Word :=
  let remW := fstWord st
  let quotAcc := sndWord st
  let kU := dropUnary (true :: stepU) nU
  let ckW := fMulW qU (takeUnary qU (wlGetW remW (kU ++ dEU))) invLW
  let remW' := wlBuildRange (nU ++ eU) (polyDivRemElemW qU dEU EW remW kU ckW)
  pairWord remW' (pairWord ckW quotAcc)

/-- `polyExactDivStepW` compiles to `CorePolyTimeFn`. -/
theorem core_polyExactDivStepW {qFn nFn eFn dFn invFn EFn sFn stFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hn : CorePolyTimeFn nFn) (he : CorePolyTimeFn eFn)
    (hd : CorePolyTimeFn dFn) (hinv : CorePolyTimeFn invFn) (hE : CorePolyTimeFn EFn)
    (hs : CorePolyTimeFn sFn) (hst : CorePolyTimeFn stFn) :
    CorePolyTimeFn (fun u =>
      polyExactDivStepW (qFn u) (nFn u) (eFn u) (dFn u) (invFn u) (EFn u) (sFn u) (stFn u)) := by
  have hrem := core_fst_of hst
  have hquot := core_snd_of hst
  have hk := core_dropUnary (core_consBit_of hs true) hn
  have hne := core_append hn he
  have hck := core_fMulW hq (core_takeUnary hq (core_wlGetW hrem (core_append hk hd))) hinv
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  let elemFn : Word → Word → Word := fun u jU =>
    let kU := dropUnary (true :: sFn u) (nFn u)
    let remW := fstWord (stFn u)
    let ckW := fMulW (qFn u) (takeUnary (qFn u) (wlGetW remW (kU ++ dFn u))) (invFn u)
    polyDivRemElemW (qFn u) (dFn u) (EFn u) remW kU ckW jU
  have hrem_elem : CorePolyTimeFn (fun p => elemFn (fstWord p) (sndWord p)) := by
    have hq1 := core_comp hq' core_fst
    have hk1 := core_comp hk core_fst
    have hd1 := core_comp hd core_fst
    have hrem1 := core_comp hrem core_fst
    have hE1 := core_comp hE core_fst
    have hck1 := core_comp hck core_fst
    have hdiff := core_dropUnary hk1 core_snd
    exact (core_iteBool (core_andBit (core_unaryLe hk1 core_snd) (core_unaryLe hdiff hd1))
      (core_fSubW hq1 (core_takeUnary hq1 (core_wlGetW hrem1 core_snd))
        (core_fMulW hq1 hck1 (core_takeUnary hq1 (core_wlGetW hE1 hdiff))))
      (core_takeUnary hq1 (core_wlGetW hrem1 core_snd))).of_eq fun _ => rfl
  have hrem' : CorePolyTimeFn (fun u => wlBuildRange (nFn u ++ eFn u) (elemFn u)) := by
    refine core_wlBuildRange (f := elemFn) hne hrem_elem wq.coeff wq.deg fun u _ _ => ?_
    have hbd := wq.toPolyWitness.len_le u
    dsimp only [elemFn, polyDivRemElemW]
    split_ifs
    · exact le_trans (fSubW_length_le _ _ _) hbd
    · exact le_trans (takeUnary_length_le _ _) hbd
  exact (core_pair hrem' (core_pair hck hquot)).of_eq fun _ => rfl

/-- Word-level top-down exact polynomial division `polyExactDivW`. -/
def polyExactDivW (qU nU eU QW EW : Word) : Word :=
  let dEU := polyDegBoundedW qU eU EW
  let invLW := fInvW qU (takeUnary qU (wlGetW EW dEU))
  let initRem := wlBuildRange (nU ++ eU) fun jU => takeUnary qU (wlGetW QW jU)
  sndWord ((List.range nU.length).foldl (fun st step =>
    polyExactDivStepW qU nU eU dEU invLW EW (List.replicate step true) st)
    (pairWord initRem []))

/-- `polyExactDivW` compiles to `CorePolyTimeFn`. -/
theorem core_polyExactDivW {qFn nFn eFn QFn EFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hn : CorePolyTimeFn nFn) (he : CorePolyTimeFn eFn)
    (hQ : CorePolyTimeFn QFn) (hE : CorePolyTimeFn EFn) :
    CorePolyTimeFn (fun u => polyExactDivW (qFn u) (nFn u) (eFn u) (QFn u) (EFn u)) := by
  have hd := core_polyDegBoundedW hq he hE
  have hinv := core_fInvW hq (core_takeUnary hq (core_wlGetW hE hd))
  have hne := core_append hn he
  rcases hq with ⟨wq⟩; rcases hn with ⟨wn⟩; rcases he with ⟨we⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  have hn' : CorePolyTimeFn nFn := ⟨wn⟩
  have he' : CorePolyTimeFn eFn := ⟨we⟩
  let qElemFn : Word → Word → Word := fun u jU => takeUnary (qFn u) (wlGetW (QFn u) jU)
  have hinitRem : CorePolyTimeFn (fun u => wlBuildRange (nFn u ++ eFn u) (qElemFn u)) :=
    core_wlBuildRange (f := qElemFn) hne
      (core_takeUnary (core_comp hq' core_fst) (core_wlGetW (core_comp hQ core_fst) core_snd))
      wq.coeff wq.deg (fun u _ _ => le_trans (takeUnary_length_le _ _) (wq.toPolyWitness.len_le u))
  let stepFn : Word → Word → Word → Word := fun u sU st =>
    let dEU := polyDegBoundedW (qFn u) (eFn u) (EFn u)
    let invLW := fInvW (qFn u) (takeUnary (qFn u) (wlGetW (EFn u) dEU))
    polyExactDivStepW (qFn u) (nFn u) (eFn u) dEU invLW (EFn u) sU st
  have hq1 := core_comp hq' core_fst
  have hn1 := core_comp hn' core_fst
  have he1 := core_comp he' core_fst
  have hd1 := core_comp hd core_fst
  have hinv1 := core_comp hinv core_fst
  have hE1 := core_comp hE core_fst
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_polyExactDivStepW hq1 hn1 he1 hd1 hinv1 hE1
      (core_fst_of core_snd) (core_snd_of core_snd)).of_eq fun _ => rfl
  let deg := max wq.deg (max wn.deg we.deg) + 1
  let Bq := fun u => (qFn u).length
  let Bne := fun u => (nFn u).length + (eFn u).length
  let C := 2 * (wn.coeff + we.coeff) * (2 * wq.coeff + 1) +
    wn.coeff * (2 * wq.coeff + 1) + 12
  have hfold := core_boundedIndexFold (stepFn := stepFn) hn' (core_pair hinitRem (core_const []))
    hstep
    (fun u k st => k ≤ (nFn u).length ∧ isPairWord st = true ∧
      (fstWord st).length ≤ Bne u * (2 * Bq u + 1) ∧
      (sndWord st).length ≤ k * (2 * Bq u + 1))
    C (2 * deg)
    (fun u => ⟨Nat.zero_le _, isPairWord_pairWord _ _,
      by
        simp only [fstWord_pairWord]
        refine le_trans (wlBuildRange_length_le _ _ (qFn u).length fun _ _ =>
          takeUnary_length_le _ _) ?_
        simp only [List.length_append]; dsimp only [Bne, Bq]; exact Nat.le_refl _,
      by simp⟩)
    (fun u k st hk ⟨_, _, _, hquot⟩ => by
      dsimp only [stepFn, polyExactDivStepW]
      refine ⟨hk, isPairWord_pairWord _ _, ?_, ?_⟩
      · simp only [fstWord_pairWord]
        refine le_trans (wlBuildRange_length_le _ _ (qFn u).length fun _ _ => by
          dsimp only [polyDivRemElemW]; split_ifs
          · exact fSubW_length_le _ _ _
          · exact takeUnary_length_le _ _) ?_
        simp only [List.length_append]; dsimp only [Bne, Bq]; exact Nat.le_refl _
      · simp only [sndWord_pairWord, pairWord_length, Nat.add_mul, Nat.one_mul]
        have hck : (fMulW (qFn u) (takeUnary (qFn u) (wlGetW (fstWord st)
            (dropUnary (true :: List.replicate k true) (nFn u) ++
              polyDegBoundedW (qFn u) (eFn u) (EFn u))))
            (fInvW (qFn u) (takeUnary (qFn u)
              (wlGetW (EFn u) (polyDegBoundedW (qFn u) (eFn u) (EFn u)))))).length ≤ Bq u :=
          fMulW_length_le _ _ _
        omega)
    (fun u k st ⟨hk, hp, hrem_bd, hquot_bd⟩ => by
      have hp_eq : pairWord (fstWord st) (sndWord st) = st := by
        simpa only [isPairWord, beq_iff_eq] using hp
      have hlen_st : st.length = 2 * (fstWord st).length + (sndWord st).length + 1 := by
        conv_lhs => rw [← hp_eq, pairWord_length]
      have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      set X := (u.length + 1) ^ deg
      have hX1 : 1 ≤ X := Nat.one_le_pow _ _ h1
      have hX2 : 1 ≤ X * X := Nat.mul_pos hX1 hX1
      have hXX2 : (u.length + 1) ^ (2 * deg) = X * X := by
        dsimp only [X]; rw [show 2 * deg = deg + deg by omega, Nat.pow_add]
      have hw_q : Bq u ≤ wq.coeff * X :=
        le_trans (wq.toPolyWitness.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega)))
      have hw_n : (nFn u).length ≤ wn.coeff * X :=
        le_trans (wn.toPolyWitness.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega)))
      have hw_e : (eFn u).length ≤ we.coeff * X :=
        le_trans (we.toPolyWitness.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega)))
      have hrem2 : (fstWord st).length ≤ (wn.coeff + we.coeff) * (2 * wq.coeff + 1) * (X * X) := by
        have hm := Nat.mul_le_mul
          (show Bne u ≤ (wn.coeff + we.coeff) * X by
            dsimp only [Bne]; rw [Nat.add_mul]; exact Nat.add_le_add hw_n hw_e)
          (show 2 * Bq u + 1 ≤ (2 * wq.coeff + 1) * X by nlinarith)
        calc _ ≤ _ := hrem_bd
          _ ≤ _ := hm
          _ = _ := by ring
      have hquot2 : (sndWord st).length ≤ wn.coeff * (2 * wq.coeff + 1) * (X * X) := by
        have hm := Nat.mul_le_mul (le_trans hk hw_n)
          (show 2 * Bq u + 1 ≤ (2 * wq.coeff + 1) * X by nlinarith)
        calc _ ≤ _ := hquot_bd
          _ ≤ _ := hm
          _ = _ := by ring
      rw [hlen_st, hXX2]
      have hbd1 : 2 * (fstWord st).length + (sndWord st).length + 1 ≤
          2 * ((wn.coeff + we.coeff) * (2 * wq.coeff + 1) * (X * X)) +
            wn.coeff * (2 * wq.coeff + 1) * (X * X) + 1 * (X * X) := by
        have h11 : 1 ≤ 1 * (X * X) := by simpa only [Nat.one_mul] using hX2
        have hm1 := Nat.mul_le_mul_left 2 hrem2
        omega
      calc 2 * (fstWord st).length + (sndWord st).length + 1
          ≤ _ := hbd1
        _ = (2 * ((wn.coeff + we.coeff) * (2 * wq.coeff + 1)) +
              wn.coeff * (2 * wq.coeff + 1) + 1) * (X * X) := by ring
        _ ≤ C * (X * X) := by
            dsimp only [C]
            refine Nat.mul_le_mul_right _ ?_
            have hassoc : 2 * ((wn.coeff + we.coeff) * (2 * wq.coeff + 1)) =
                2 * (wn.coeff + we.coeff) * (2 * wq.coeff + 1) := by ring
            omega)
  exact (core_snd_of hfold).of_eq fun _ => rfl

/-- Exactness of `polyExactDivW` matching `polyExactDivZ` for prime `q`. -/
theorem polyExactDivW_eq {q : Nat} (hq : Nat.Prime q) (n e : Nat) (Q E : List (ZMod q)) :
    polyExactDivW (List.replicate q true) (List.replicate n true) (List.replicate e true)
      (encZVec Q) (encZVec E) = encZVec (polyExactDivZ n e Q E) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  dsimp only [polyExactDivW, polyExactDivZ]
  have hdE : polyDegBoundedW (List.replicate q true) (List.replicate e true) (encZVec E) =
      List.replicate (((List.range (e + 1)).foldl
        (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none).getD 0) true := by
    dsimp only [polyDegBoundedW]
    rw [List.length_replicate]
    have hgen : ∀ m : Nat,
        (List.range m).foldl (fun acc j =>
          let jU := List.replicate j true
          if !(takeUnary (List.replicate q true) (wlGetW (encZVec E) jU)).isEmpty then
            true :: jU
          else acc) [] =
        match (List.range m).foldl
            (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none with
        | none => []
        | some d => true :: List.replicate d true := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
          conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          conv_rhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          rw [ih, takeUnary_wlGetW_encZVec hq.pos]
          by_cases hnz : E.getD m 0 ≠ 0
          · have hne0 : (E.getD m 0).val ≠ 0 := fun hz =>
              hnz (ZMod.val_injective q (by simpa [ZMod.val_zero] using hz))
            have hem : (List.replicate (E.getD m 0).val true).isEmpty = false := by
              cases hv : (E.getD m 0).val with
              | zero => exact absurd hv hne0
              | succ _ => rfl
            have hrhs : (if E.getD m 0 ≠ 0 then some m else
                (List.range m).foldl (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none) =
                some m := ite_eq_left_iff.mpr fun hc => absurd hnz hc
            rw [hrhs]
            simp only [hem, Bool.not_false, ↓reduceIte]
          · have h0 : (E.getD m 0).val = 0 := by
              have h1 : E.getD m 0 = 0 := by by_contra hc; exact hnz hc
              rw [h1, ZMod.val_zero]
            have hrhs : (if E.getD m 0 ≠ 0 then some m else
                (List.range m).foldl (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none) =
                (List.range m).foldl (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none :=
              ite_eq_right_iff.mpr fun hc => absurd hc hnz
            rw [hrhs]
            simp only [h0, List.replicate_zero, List.isEmpty_nil, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte]
    rw [hgen (e + 1)]
    cases ((List.range (e + 1)).foldl _ none) with
    | none => rfl
    | some d => rfl
  rw [hdE, takeUnary_wlGetW_encZVec hq.pos, zmod_fInvW_eq hq]
  set dE := ((List.range (e + 1)).foldl
    (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none).getD 0
  set invL := zmodInv q (E.getD dE 0)
  have hinit : wlBuildRange (List.replicate n true ++ List.replicate e true)
      (fun jU => takeUnary (List.replicate q true) (wlGetW (encZVec Q) jU)) =
      encZVec (padTruncPoly (n + e) Q) := by
    rw [← List.replicate_add]
    exact wlBuildRange_eq_encZVec (n + e) _ _ fun j _ => by
      rw [takeUnary_wlGetW_encZVec hq.pos]
  rw [hinit]
  have hfold : ∀ m : Nat,
      (List.range m).foldl (fun st step =>
        polyExactDivStepW (List.replicate q true) (List.replicate n true) (List.replicate e true)
          (List.replicate dE true) (List.replicate invL.val true) (encZVec E)
          (List.replicate step true) st)
        (pairWord (encZVec (padTruncPoly (n + e) Q)) []) =
      let stZ := (List.range m).foldl (fun (st : List (ZMod q) × List (ZMod q)) step =>
        polyExactDivStepZ n e dE invL E (n - 1 - step) st.1 st.2)
        (padTruncPoly (n + e) Q, [])
      pairWord (encZVec stZ.1) (encZVec stZ.2) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        conv_rhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih]
        dsimp only [polyExactDivStepW, polyExactDivStepZ]
        rw [fstWord_pairWord, sndWord_pairWord]
        have hk : dropUnary (true :: List.replicate m true) (List.replicate n true) =
            List.replicate (n - 1 - m) true := by
          rw [dropUnary_eq, List.length_cons, List.length_replicate, List.drop_replicate]
          congr 1; omega
        rw [hk, ← List.replicate_add, ← List.replicate_add, takeUnary_wlGetW_encZVec hq.pos,
          zmod_fMulW_eq hq.pos]
        set remZ := ((List.range m).foldl _ (padTruncPoly (n + e) Q, [])).1
        set quotZ := ((List.range m).foldl _ (padTruncPoly (n + e) Q, [])).2
        set k := n - 1 - m
        set ck := remZ.getD (k + dE) 0 * invL
        have hrem' : wlBuildRange (List.replicate (n + e) true)
            (polyDivRemElemW (List.replicate q true) (List.replicate dE true) (encZVec E)
              (encZVec remZ) (List.replicate k true) (List.replicate ck.val true)) =
            encZVec ((List.range (n + e)).map fun j =>
              if k ≤ j ∧ j - k ≤ dE then remZ.getD j 0 - ck * E.getD (j - k) 0
              else remZ.getD j 0) := by
          refine wlBuildRange_eq_encZVec (n + e) _ _ fun j _ => ?_
          dsimp only [polyDivRemElemW]
          rw [unaryLe_eq, List.length_replicate, List.length_replicate,
            dropUnary_eq, List.length_replicate, List.drop_replicate,
            unaryLe_eq, List.length_replicate, List.length_replicate,
            takeUnary_wlGetW_encZVec hq.pos, takeUnary_wlGetW_encZVec hq.pos,
            zmod_fMulW_eq hq.pos, zmod_fSubW_eq hq.pos]
          by_cases hkj : k ≤ j <;> by_cases hjk : j - k ≤ dE <;> simp [hkj, hjk]
        have hquot' : pairWord (List.replicate ck.val true) (encZVec quotZ) =
            encZVec (ck :: quotZ) := rfl
        rw [hrem', hquot']
  rw [List.length_replicate, hfold n, sndWord_pairWord]

/-- Full word-level Berlekamp–Welch decoder `bwDecodeW qU nU eU ysW`. -/
def bwDecodeW (qU nU eU ysW : Word) : Word :=
  let neU := nU ++ eU
  let ncolsU := neU ++ eU ++ [true]
  let st := rrefMatW qU qU ncolsU (bwMatW qU nU eU ysW)
  let kv := rrefKernelVecW qU ncolsU st
  let QW := wlBuildRange neU fun jU => takeUnary qU (wlGetW kv jU)
  let EW := wlBuildRange (eU ++ [true]) fun jU => takeUnary qU (wlGetW kv (neU ++ jU))
  polyExactDivW qU nU eU QW EW

/-- `bwDecodeW` compiles to `CorePolyTimeFn`. -/
theorem core_bwDecodeW {qFn nFn eFn ysFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hn : CorePolyTimeFn nFn)
    (he : CorePolyTimeFn eFn) (hys : CorePolyTimeFn ysFn) :
    CorePolyTimeFn (fun u => bwDecodeW (qFn u) (nFn u) (eFn u) (ysFn u)) := by
  have hne := core_append hn he
  have hncols := core_append (core_append hne he) (core_const [true])
  have hmat := core_bwMatW hq hn he hys
  have hst := core_rrefMatW hq hq hncols hmat
  have hkv := core_rrefKernelVecW hq hncols hst
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  let qElem : Word → Word → Word := fun u jU =>
    let neU := nFn u ++ eFn u; let ncolsU := neU ++ eFn u ++ [true]
    takeUnary (qFn u) (wlGetW (rrefKernelVecW (qFn u) ncolsU
      (rrefMatW (qFn u) (qFn u) ncolsU (bwMatW (qFn u) (nFn u) (eFn u) (ysFn u)))) jU)
  let eElem : Word → Word → Word := fun u jU =>
    let neU := nFn u ++ eFn u; let ncolsU := neU ++ eFn u ++ [true]
    takeUnary (qFn u) (wlGetW (rrefKernelVecW (qFn u) ncolsU
      (rrefMatW (qFn u) (qFn u) ncolsU (bwMatW (qFn u) (nFn u) (eFn u) (ysFn u)))) (neU ++ jU))
  have hQ : CorePolyTimeFn (fun u => wlBuildRange (nFn u ++ eFn u) (qElem u)) :=
    core_wlBuildRange (f := qElem) hne (core_takeUnary (core_comp hq' core_fst)
      (core_wlGetW (core_comp hkv core_fst) core_snd))
      wq.coeff wq.deg (fun u _ _ => le_trans (takeUnary_length_le _ _) (wq.toPolyWitness.len_le u))
  have hE : CorePolyTimeFn (fun u => wlBuildRange (eFn u ++ [true]) (eElem u)) :=
    core_wlBuildRange (f := eElem) (core_append he (core_const [true]))
      (core_takeUnary (core_comp hq' core_fst)
        (core_wlGetW (core_comp hkv core_fst) (core_append (core_comp hne core_fst) core_snd)))
      wq.coeff wq.deg (fun u _ _ => le_trans (takeUnary_length_le _ _) (wq.toPolyWitness.len_le u))
  exact (core_polyExactDivW hq' hn he hQ hE).of_eq fun _ => rfl

/-- Exactness of `bwDecodeW`: equals `encZVec (bwDecodeZ n e ys)` for prime `q`. -/
theorem bwDecodeW_eq {q : Nat} (hq : Nat.Prime q) (n e : Nat) (ys : List (ZMod q)) :
    bwDecodeW (List.replicate q true) (List.replicate n true) (List.replicate e true) (encZVec ys) =
      encZVec (bwDecodeZ n e ys) := by
  dsimp only [bwDecodeW, bwDecodeZ]
  have hne : List.replicate n true ++ List.replicate e true = List.replicate (n + e) true :=
    (List.replicate_add ..).symm
  have hnc : List.replicate (n + e) true ++ List.replicate e true ++ [true] =
      List.replicate (n + 2 * e + 1) true := by
    rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add, ← List.replicate_add]
    congr 1; omega
  have he1 : List.replicate e true ++ [true] = List.replicate (e + 1) true := by
    rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  rw [hne, hnc, he1, bwMatW_eq hq, rrefMatW_eq hq, rrefKernelVecW_eq hq]
  set kv := rrefKernelVecZ (n + 2 * e + 1) (rrefMatZ q (n + 2 * e + 1) (bwMatZ n e ys))
  have hlen_kv : kv.length = n + 2 * e + 1 := by
    dsimp only [kv, rrefKernelVecZ]
    simp
  have hQ : wlBuildRange (List.replicate (n + e) true)
      (fun jU => takeUnary (List.replicate q true) (wlGetW (encZVec kv) jU)) =
      encZVec (kv.take (n + e)) := by
    rw [wlBuildRange_eq]
    dsimp only [encZVec]
    have htake : (kv.take (n + e)).map (fun a : ZMod q => List.replicate a.val true) =
        (List.range (n + e)).map (fun j => List.replicate ((kv.take (n + e)).getD j 0).val true) := by
      apply List.ext_getElem
      · simp [List.length_take, hlen_kv]; omega
      · intro j hj1 hj2
        simp only [List.length_map, List.length_range] at hj2
        rw [List.getElem_map, List.getElem_map, List.getElem_range]
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj2,
          List.getElem?_eq_getElem (by omega : j < kv.length)]
    rw [htake]
    refine congrArg encodeWordList (List.map_congr_left fun j hj => ?_)
    have hj_lt := List.mem_range.mp hj
    rw [show encodeWordList (kv.map fun a => List.replicate a.val true) = encZVec kv from rfl,
      takeUnary_wlGetW_encZVec hq.pos]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj_lt]
  have hE : wlBuildRange (List.replicate (e + 1) true) (fun jU =>
      takeUnary (List.replicate q true)
        (wlGetW (encZVec kv) (List.replicate (n + e) true ++ jU))) =
      encZVec (kv.drop (n + e)) := by
    rw [wlBuildRange_eq]
    dsimp only [encZVec]
    have hdrop : (kv.drop (n + e)).map (fun a : ZMod q => List.replicate a.val true) =
        (List.range (e + 1)).map (fun j => List.replicate ((kv.drop (n + e)).getD j 0).val true) := by
      apply List.ext_getElem
      · simp [List.length_drop, hlen_kv]; omega
      · intro j hj1 hj2
        simp only [List.length_map, List.length_range] at hj2
        rw [List.getElem_map, List.getElem_map, List.getElem_range]
        simp only [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_eq_getElem (by omega : n + e + j < kv.length), Option.getD_some]
    rw [hdrop]
    refine congrArg encodeWordList (List.map_congr_left fun j _ => ?_)
    rw [← List.replicate_add,
      show encodeWordList (kv.map fun a => List.replicate a.val true) = encZVec kv from rfl,
      takeUnary_wlGetW_encZVec hq.pos]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hQ, hE, polyExactDivW_eq hq]

/-! ## Section 2: Bertrand Prime Selection, `enc0WordTT`, Hadamard Inner Decoding & `reconstructWordFromCircuitW` -/

/-! ### Subsection 2A: Polynomial-Time Bertrand Prime Selection (`rsPrimeW`, `rsPrime`) -/

private def isPrimeUnaryAux (pU : Word) : Word :=
  if unaryLe [true, true] pU then
    (List.range pU.length).foldl (fun acc d =>
      let dU := List.replicate d true
      if unaryLe [true, true] dU && (uMod dU pU).isEmpty then [] else acc) [true]
  else []

/-- Exact characterization of `isPrimeUnaryAux pU`: returns `[true]` iff `pU.length` is prime. -/
theorem isPrimeUnaryAux_eq (pU : Word) :
    isPrimeUnaryAux pU = if Nat.Prime pU.length then [true] else [] := by
  dsimp only [isPrimeUnaryAux]
  rw [unaryLe_eq, List.length_cons, List.length_cons, List.length_nil]
  by_cases hp2 : 2 ≤ pU.length
  · simp only [hp2, decide_true, ↓reduceIte]
    have hinv : ∀ k ≤ pU.length,
        ((List.range k).foldl (fun acc d =>
          let dU := List.replicate d true
          if unaryLe [true, true] dU && (uMod dU pU).isEmpty then [] else acc) [true] = [true] ↔
          ∀ d, 2 ≤ d → d < k → ¬ d ∣ pU.length) ∧
        ((List.range k).foldl (fun acc d =>
          let dU := List.replicate d true
          if unaryLe [true, true] dU && (uMod dU pU).isEmpty then [] else acc) [true] = [true] ∨
         (List.range k).foldl (fun acc d =>
          let dU := List.replicate d true
          if unaryLe [true, true] dU && (uMod dU pU).isEmpty then [] else acc) [true] = []) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          obtain ⟨ih_iff, ih_or⟩ := ih (Nat.le_of_succ_le hk)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set acc := (List.range k).foldl (fun acc d =>
            let dU := List.replicate d true
            if unaryLe [true, true] dU && (uMod dU pU).isEmpty then [] else acc) [true]
          simp only [unaryLe_eq, List.length_replicate, List.length_cons, List.length_nil]
          by_cases hk2 : 2 ≤ k
          · have hkpos : 0 < k := by omega
            have hum : uMod (List.replicate k true) pU = List.replicate (pU.length % k) true := by
              rw [show uMod (List.replicate k true) pU =
                  uMod (List.replicate k true) (List.replicate pU.length true) from by
                    simp only [uMod, uDivMod, List.length_replicate],
                uMod_eq hkpos]
            simp only [hk2, decide_true, Bool.true_and, hum, List.isEmpty_replicate]
            by_cases hdvd : k ∣ pU.length
            · have hm0 : pU.length % k = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
              have hdec : decide (pU.length % k = 0) = true := decide_eq_true hm0
              rw [hdec]
              simp only [↓reduceIte]
              refine ⟨⟨(fun h => by cases h), (fun h => absurd hdvd (h k hk2 (Nat.lt_succ_self k)))⟩,
                Or.inr True.intro⟩
            · have hm0 : pU.length % k ≠ 0 := fun h => hdvd (Nat.dvd_iff_mod_eq_zero.mpr h)
              have hdec : decide (pU.length % k = 0) = false := decide_eq_false hm0
              rw [hdec]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨⟨(fun h d hd2 hdk => ?_), (fun h => ih_iff.mpr fun d hd2 hdk => h d hd2 (by omega))⟩,
                ih_or⟩
              by_cases hdk_eq : d = k
              · subst hdk_eq; exact hdvd
              · exact ih_iff.mp h d hd2 (by omega)
          · have hk_f : (decide (2 ≤ k) && (uMod (List.replicate k true) pU).isEmpty) = false := by
              simp [hk2]
            rw [hk_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨fun h d hd2 hdk => ih_iff.mp h d hd2 (by omega),
              fun h => ih_iff.mpr fun d hd2 hdk => h d hd2 (by omega)⟩, ih_or⟩
    obtain ⟨hiff, hor⟩ := hinv pU.length (Nat.le_refl _)
    have hprime_iff : Nat.Prime pU.length ↔ ∀ d, 2 ≤ d → d < pU.length → ¬ d ∣ pU.length := by
      rw [Nat.prime_def_lt']
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hp2, h⟩⟩
    by_cases hpr : Nat.Prime pU.length
    · simp only [hpr, ↓reduceIte]
      exact hiff.mpr (hprime_iff.mp hpr)
    · simp only [hpr, ↓reduceIte]
      rcases hor with h1 | h2
      · exact absurd (hprime_iff.mpr (hiff.mp h1)) hpr
      · exact h2
  · have hnp : ¬ Nat.Prime pU.length := fun h => hp2 h.two_le
    simp only [hp2, decide_false, Bool.false_eq_true, hnp, ↓reduceIte]

/-- Unary primality test `isPrimeUnaryW pU = decide (Nat.Prime pU.length)`. -/
def isPrimeUnaryW (pU : Word) : Bool :=
  !(isPrimeUnaryAux pU).isEmpty

/-- `isPrimeUnaryW pU` equals `decide (Nat.Prime pU.length)`. -/
theorem isPrimeUnaryW_eq (pU : Word) : isPrimeUnaryW pU = decide (Nat.Prime pU.length) := by
  dsimp only [isPrimeUnaryW]
  rw [isPrimeUnaryAux_eq]
  by_cases h : Nat.Prime pU.length <;> simp [h]

private theorem core_isPrimeUnaryAux {pFn : Word → Word} (hp : CorePolyTimeFn pFn) :
    CorePolyTimeFn (fun u => isPrimeUnaryAux (pFn u)) := by
  let stepFn : Word → Word → Word → Word := fun u dU acc =>
    if unaryLe [true, true] dU && (uMod dU (pFn u)).isEmpty then [] else acc
  have hp1 : CorePolyTimeFn (fun p => pFn (fstWord p)) := core_comp hp core_fst
  have hdU := core_fst_of core_snd
  have hacc := core_snd_of core_snd
  have hcond := core_andBit (core_unaryLe (core_const [true, true]) hdU)
    (core_isNil_of (core_uMod hdU hp1))
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hcond (core_const []) hacc).of_eq fun _ => rfl
  have hfold := core_boundedIndexFold (stepFn := stepFn) hp (core_const [true]) hstep
    (fun _ _ st => st.length ≤ 1) 1 0
    (fun _ => Nat.le_refl _)
    (fun u _ st _ hst => by
      dsimp only [stepFn]; split_ifs
      · exact Nat.zero_le _
      · exact hst)
    (fun _ _ _ hst => by simp only [Nat.pow_zero, Nat.mul_one]; exact hst)
  exact (core_iteBool (core_unaryLe (core_const [true, true]) hp) hfold (core_const [])).of_eq
    fun _ => by dsimp only [isPrimeUnaryAux, stepFn]

/-- `isPrimeUnaryW` compiles to `CorePolyTimeFn`. -/
theorem core_isPrimeUnaryW {pFn : Word → Word} (hp : CorePolyTimeFn pFn) :
    CorePolyTimeFn (fun u => [isPrimeUnaryW (pFn u)]) :=
  (core_iteBool (core_isNil_of (core_isPrimeUnaryAux hp))
    (core_const [false]) (core_const [true])).of_eq fun u => by
    dsimp only [isPrimeUnaryW]
    cases (isPrimeUnaryAux (pFn u)).isEmpty <;> rfl

private def mul8U (w : Word) : Word :=
  let x2 := w ++ w
  let x4 := x2 ++ x2
  x4 ++ x4

private theorem mul8U_length (w : Word) : (mul8U w).length = 8 * w.length := by
  dsimp only [mul8U]; simp only [List.length_append]; omega

private theorem core_mul8U {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => mul8U (f u)) := by
  have h2 := core_append hf hf
  have h4 := core_append h2 h2
  exact (core_append h4 h4).of_eq fun _ => rfl

/-- Computable unary Bertrand prime selector in `(8 * (n + 1), 16 * (n + 1)]`. -/
def rsPrimeW (nU : Word) : Word :=
  let loU := mul8U (nU ++ [true])
  let hiU := loU ++ loU
  (List.range (hiU.length + 1)).foldl (fun acc k =>
    let kU := List.replicate k true
    if acc.isEmpty && unaryLe (true :: loU) kU && isPrimeUnaryW kU then kU else acc) []

/-- Canonical prime modulus `rsPrime n ∈ (8 * (n + 1), 16 * (n + 1)]` for word length `n`. -/
def rsPrime (n : Nat) : Nat :=
  (rsPrimeW (List.replicate n true)).length

private theorem rsPrimeW_depends_length (nU : Word) :
    rsPrimeW nU = rsPrimeW (List.replicate nU.length true) := by
  dsimp only [rsPrimeW]
  have hlo : (mul8U (nU ++ [true])).length = (mul8U (List.replicate nU.length true ++ [true])).length := by
    simp only [mul8U_length, List.length_append, List.length_singleton, List.length_replicate]
  have hhi : (mul8U (nU ++ [true]) ++ mul8U (nU ++ [true])).length =
      (mul8U (List.replicate nU.length true ++ [true]) ++
        mul8U (List.replicate nU.length true ++ [true])).length := by
    simp only [List.length_append, hlo]
  rw [hhi]
  refine congrArg (fun fn => (List.range _).foldl fn []) (funext fun acc => funext fun k => ?_)
  simp only [unaryLe_eq, List.length_cons, hlo]

/-- `rsPrimeW nU` always equals `List.replicate (rsPrime nU.length) true`. -/
theorem rsPrimeW_eq_replicate (nU : Word) :
    rsPrimeW nU = List.replicate (rsPrime nU.length) true := by
  rw [rsPrimeW_depends_length nU]
  have hrep : ∀ m : Nat, ∃ r : Nat,
      (List.range m).foldl (fun acc k =>
        let loU := mul8U (List.replicate nU.length true ++ [true])
        let kU := List.replicate k true
        if acc.isEmpty && unaryLe (true :: loU) kU && isPrimeUnaryW kU then kU else acc) [] =
      List.replicate r true := by
    intro m; induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
        obtain ⟨r, hr⟩ := ih
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hr]
        dsimp only
        split_ifs
        · exact ⟨m, rfl⟩
        · exact ⟨r, rfl⟩
  dsimp only [rsPrime, rsPrimeW]
  obtain ⟨r, hr⟩ := hrep _
  rw [hr, List.length_replicate]

/-- **Bertrand Prime Specification (`rsPrime_spec`):**
`rsPrime n` is prime and satisfies `8 * (n + 1) < rsPrime n ≤ 16 * (n + 1)`. -/
theorem rsPrime_spec (n : Nat) :
    Nat.Prime (rsPrime n) ∧ 8 * (n + 1) < rsPrime n ∧ rsPrime n ≤ 16 * (n + 1) := by
  have hL : 0 < 8 * (n + 1) := by omega
  obtain ⟨p₀, hp₀_pr, hp₀_gt, hp₀_le⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * (n + 1)) (by omega)
  let loU := mul8U (List.replicate n true ++ [true])
  let hiU := loU ++ loU
  have hlo : loU.length = 8 * (n + 1) := by
    dsimp only [loU]; rw [mul8U_length, List.length_append, List.length_replicate, List.length_singleton]
  have hhi : hiU.length = 16 * (n + 1) := by
    dsimp only [hiU]; rw [List.length_append, hlo]; omega
  let step := fun (acc : Word) (k : Nat) =>
    let kU := List.replicate k true
    if acc.isEmpty && unaryLe (true :: loU) kU && isPrimeUnaryW kU then kU else acc
  have hinv : ∀ m : Nat,
      (∀ w, (List.range m).foldl step [] = w → w = [] ∨
        (Nat.Prime w.length ∧ 8 * (n + 1) < w.length ∧ w.length < m)) ∧
      (∀ k < m, 8 * (n + 1) < k → Nat.Prime k →
        !((List.range m).foldl step []).isEmpty = true) := by
    intro m; induction m with
    | zero =>
        exact ⟨fun _ h => Or.inl h.symm, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
        obtain ⟨ih_ok, ih_ne⟩ := ih
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set acc := (List.range m).foldl step []
        dsimp only [step]
        simp only [unaryLe_eq, isPrimeUnaryW_eq, List.length_cons, List.length_replicate, hlo]
        by_cases hcond : acc.isEmpty && decide (8 * (n + 1) + 1 ≤ m) && decide (Nat.Prime m)
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          refine ⟨fun w hw => Or.inr ?_, fun _ _ _ _ => ?_⟩
          · subst hw; simp only [List.length_replicate]; exact ⟨hcond.2, by omega, Nat.lt_succ_self m⟩
          · simp only [List.isEmpty_replicate]
            have hmpos : m ≠ 0 := by omega
            simp [hmpos]
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun w hw => ?_, fun k hk hgt hpr => ?_⟩
          · rcases ih_ok w hw with h0 | ⟨hpr, h1, h2⟩
            · exact Or.inl h0
            · exact Or.inr ⟨hpr, h1, Nat.lt_succ_of_lt h2⟩
          · by_cases hkm : k = m
            · subst hkm
              by_cases hemp : acc.isEmpty
              · have : (acc.isEmpty && decide (8 * (n + 1) + 1 ≤ k) && decide (Nat.Prime k)) = true := by
                  simp [hemp, hgt, hpr]
                exact absurd this hcond
              · cases hacc : acc.isEmpty <;> simp_all
            · exact ih_ne k (by omega) hgt hpr
  obtain ⟨hok, hne⟩ := hinv (hiU.length + 1)
  have hp₀_lt : p₀ < hiU.length + 1 := by omega
  have hnonempty := hne p₀ hp₀_lt hp₀_gt hp₀_pr
  dsimp only [rsPrime, rsPrimeW]
  rcases hok _ rfl with hemp | ⟨hpr, hgt, hlt⟩
  · simp [hemp] at hnonempty
  · have hle : (rsPrimeW (List.replicate n true)).length ≤ hiU.length := by
      dsimp only [rsPrimeW]; exact Nat.le_of_lt_succ hlt
    rw [hhi] at hle
    exact ⟨hpr, hgt, hle⟩

/-- `rsPrime n` is always prime. -/
theorem rsPrime_prime (n : Nat) : Nat.Prime (rsPrime n) := (rsPrime_spec n).1

/-- `rsPrime n` is at least `9` (`8 < rsPrime n`). -/
theorem rsPrime_ge_nine (n : Nat) : 9 ≤ rsPrime n := by
  have := (rsPrime_spec n).2.1; omega

/-- Berlekamp–Welch budget `n + 2 * (rsPrime n / 4) < rsPrime n` holds for all `n`. -/
theorem rsPrime_bw_budget (n : Nat) : n + 2 * (rsPrime n / 4) < rsPrime n := by
  have hgt := (rsPrime_spec n).2.1
  omega

/-- `rsPrimeW` compiles to `CorePolyTimeFn`. -/
theorem core_rsPrimeW {nFn : Word → Word} (hn : CorePolyTimeFn nFn) :
    CorePolyTimeFn (fun u => rsPrimeW (nFn u)) := by
  let loFn : Word → Word := fun u => mul8U (nFn u ++ [true])
  let hiFn : Word → Word := fun u => loFn u ++ loFn u
  have hlo : CorePolyTimeFn loFn := core_mul8U (core_append hn (core_const [true]))
  have hhi : CorePolyTimeFn hiFn := core_append hlo hlo
  have hbud : CorePolyTimeFn (fun u => hiFn u ++ [true]) := core_append hhi (core_const [true])
  let stepFn : Word → Word → Word → Word := fun u kU acc =>
    if acc.isEmpty && unaryLe (true :: loFn u) kU && isPrimeUnaryW kU then kU else acc
  have hkU := core_fst_of core_snd
  have hacc := core_snd_of core_snd
  have hlo1 : CorePolyTimeFn (fun p => loFn (fstWord p)) := core_comp hlo core_fst
  have hcond := core_andBit (core_andBit (core_isNil_of hacc)
      (core_unaryLe (core_consBit_of hlo1 true) hkU))
    (core_isPrimeUnaryW hkU)
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hcond hkU hacc).of_eq fun _ => rfl
  rcases hhi with ⟨whi⟩
  have hfold := core_boundedIndexFold (stepFn := stepFn) hbud (core_const []) hstep
    (fun u _ acc => acc.length ≤ (hiFn u).length) whi.coeff whi.deg
    (fun _ => Nat.zero_le _)
    (fun u k acc hk hacc => by
      have hk_le : k ≤ (hiFn u).length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      dsimp only [stepFn]; split_ifs
      · simp only [List.length_replicate]; exact hk_le
      · exact hacc)
    (fun u _ acc hacc => le_trans hacc (whi.toPolyWitness.len_le u))
  exact hfold.of_eq fun _ => by
    dsimp only [rsPrimeW, hiFn, loFn, stepFn]
    rw [List.length_append, List.length_singleton]

/-! ### Subsection 2B: Unary ↔ Binary Helpers, `twoPowAndBitWidthW`, and `glPredW` -/

/-- Simultaneously compute `(2 ^ bitWidth q, bitWidth q)` in unary for `q = qU.length ≥ 1`. -/
def twoPowAndBitWidthW (qU : Word) : Word :=
  qU.foldl (fun acc _ =>
    let powU := fstWord acc
    let wU := sndWord acc
    if unaryLe powU qU then pairWord (powU ++ powU) (true :: wU) else acc)
    (pairWord [true] [])

/-- Exact correctness of `twoPowAndBitWidthW` when `1 ≤ qU.length`. -/
theorem twoPowAndBitWidthW_eq {qU : Word} (hq : 1 ≤ qU.length) :
    twoPowAndBitWidthW qU =
      pairWord (List.replicate (2 ^ bitWidth qU.length) true)
        (List.replicate (bitWidth qU.length) true) := by
  let q := qU.length
  let step : Word → Bool → Word := fun acc _ =>
    let powU := fstWord acc
    let wU := sndWord acc
    if unaryLe powU qU then pairWord (powU ++ powU) (true :: wU) else acc
  have hbit_le : bitWidth q ≤ q := by
    have hlog := two_pow_log2_le q hq
    have hpow_ge : Nat.log2 q + 1 ≤ 2 ^ Nat.log2 q := by
      have hgen : ∀ k : Nat, k + 1 ≤ 2 ^ k := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [Nat.pow_succ]; omega
      exact hgen _
    unfold bitWidth; omega
  have hinv : ∀ (xs : List Bool),
      xs.foldl step (pairWord [true] []) =
        pairWord (List.replicate (2 ^ min xs.length (bitWidth q)) true)
          (List.replicate (min xs.length (bitWidth q)) true) := by
    intro xs; induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
          List.length_singleton]
        dsimp only [step]
        simp only [fstWord_pairWord, sndWord_pairWord, unaryLe_eq, List.length_replicate]
        by_cases hlt : xs.length < bitWidth q
        · have hle_log : xs.length ≤ Nat.log2 q := by unfold bitWidth at hlt; omega
          have hpow_le : 2 ^ xs.length ≤ q :=
            le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle_log) (two_pow_log2_le q hq)
          have hmin : min xs.length (bitWidth q) = xs.length := Nat.min_eq_left (Nat.le_of_lt hlt)
          have hmin1 : min (xs.length + 1) (bitWidth q) = xs.length + 1 := Nat.min_eq_left hlt
          rw [hmin, hmin1]
          dsimp only [q] at hpow_le
          have hif : (if decide (2 ^ xs.length ≤ qU.length) = true then
                pairWord (List.replicate (2 ^ xs.length) true ++ List.replicate (2 ^ xs.length) true)
                  (true :: List.replicate xs.length true)
              else pairWord (List.replicate (2 ^ xs.length) true) (List.replicate xs.length true)) =
              pairWord (List.replicate (2 ^ (xs.length + 1)) true) (List.replicate (xs.length + 1) true) := by
            simp only [hpow_le, decide_true, ↓reduceIte, ← List.replicate_add, ← List.replicate_succ]
            rw [← Nat.two_mul, Nat.mul_comm 2, ← Nat.pow_succ]
          exact hif
        · have hge : bitWidth q ≤ xs.length := Nat.le_of_not_lt hlt
          have hmin : min xs.length (bitWidth q) = bitWidth q := Nat.min_eq_right hge
          have hmin1 : min (xs.length + 1) (bitWidth q) = bitWidth q := Nat.min_eq_right (by omega)
          rw [hmin, hmin1]
          have hnot_le : ¬ 2 ^ bitWidth q ≤ q := Nat.not_le_of_gt (lt_two_pow_bitWidth q)
          dsimp only [q] at hnot_le ⊢
          simp only [hnot_le, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [twoPowAndBitWidthW, hinv qU, Nat.min_eq_right hbit_le]

/-- `twoPowAndBitWidthW` compiles to `CorePolyTimeFn`. -/
theorem core_twoPowAndBitWidthW {qFn : Word → Word} (hq : CorePolyTimeFn qFn) :
    CorePolyTimeFn (fun u => twoPowAndBitWidthW (qFn u)) := by
  let stepFn : Bool → Word → Word → Word := fun _ acc u =>
    let qU := qFn u
    let powU := fstWord acc
    let wU := sndWord acc
    if unaryLe powU qU then pairWord (powU ++ powU) (true :: wU) else acc
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hqU : CorePolyTimeFn (fun p => qFn (sndWord (sndWord p))) := core_comp hq hu
  have hpow := core_fst_of hacc
  have hw := core_snd_of hacc
  have hstepAcc : CorePolyTimeFn (fun p =>
      stepFn (List.headD (fstWord p) false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_unaryLe hpow hqU)
      (core_pair (core_append hpow hpow) (core_consBit_of hw true))
      hacc).of_eq fun _ => rfl
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  have hfold := core_loopBits_bounded hq' (core_pair (core_const [true]) (core_const [])) hstepAcc
    (fun u acc => isPairWord acc = true ∧
      1 ≤ (fstWord acc).length ∧
      (fstWord acc).length ≤ 2 * (qFn u).length + 1 ∧
      (sndWord acc).length ≤ (fstWord acc).length)
    (6 * wq.coeff + 5) wq.deg
    (fun u => ⟨isPairWord_pairWord _ _, by simp only [fstWord_pairWord, List.length_singleton]; omega,
      by simp only [fstWord_pairWord, List.length_singleton]; omega,
      by simp only [fstWord_pairWord, sndWord_pairWord, List.length_nil]; omega⟩)
    (fun u _ acc ⟨hp, hp_pos, hp_le, hw_le⟩ => by
      have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by
        simpa only [isPairWord, beq_iff_eq] using hp
      have hacc_len : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
        conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
      have hq_bd := wq.toPolyWitness.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wq.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : acc.length ≤ (6 * wq.coeff + 5) * (u.length + 1) ^ wq.deg := by
        rw [hacc_len]
        have h3 : (sndWord acc).length ≤ 2 * (qFn u).length + 1 := le_trans hw_le hp_le
        have h4 : 2 * (fstWord acc).length + (sndWord acc).length + 1 ≤ 6 * (qFn u).length + 4 := by omega
        calc _ ≤ 6 * (qFn u).length + 4 := h4
          _ ≤ 6 * (wq.coeff * (u.length + 1) ^ wq.deg) + 4 * (u.length + 1) ^ wq.deg := by omega
          _ ≤ (6 * wq.coeff + 5) * (u.length + 1) ^ wq.deg := by
              rw [Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨hbd, ?_⟩
      dsimp only [stepFn]
      rw [unaryLe_eq]
      by_cases hle : (fstWord acc).length ≤ (qFn u).length
      · simp only [hle, decide_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
        refine ⟨isPairWord_pairWord _ _, ?_, ?_, ?_⟩
        · simp only [List.length_append]; omega
        · simp only [List.length_append]; omega
        · simp only [List.length_append, List.length_cons]; omega
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hp, hp_pos, hp_le, hw_le⟩)
  exact hfold.of_eq fun _ => by dsimp only [twoPowAndBitWidthW, stepFn]

/-- Encode unary `xU` (`x = xU.length`) as fixed-width `wU.length`-bit binary word `encodeNatBits`. -/
def unaryToBinW (wU xU : Word) : Word :=
  sndWord ((List.range wU.length).foldl (fun st _ =>
    let remU := fstWord st
    let acc := sndWord st
    let dm := uDivMod [true, true] remU
    let bit := !(sndWord dm).isEmpty
    pairWord (fstWord dm) (acc ++ [bit])) (pairWord xU []))

private theorem encodeNatBits_append_bit (k x : Nat) :
    encodeNatBits k x ++ [decide ((x / 2 ^ k) % 2 = 1)] = encodeNatBits (k + 1) x := by
  induction k generalizing x with
  | zero => simp [encodeNatBits]
  | succ k ih =>
      rw [encodeNatBits, List.cons_append]
      congr 1
      have hdiv : x / 2 ^ (k + 1) = (x / 2) / 2 ^ k := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv]
      exact ih (x / 2)

/-- `unaryToBinW (List.replicate w true) (List.replicate x true) = encodeNatBits w x`. -/
theorem unaryToBinW_eq (w x : Nat) :
    unaryToBinW (List.replicate w true) (List.replicate x true) = encodeNatBits w x := by
  have hgen : ∀ k : Nat,
      (List.range k).foldl (fun st _ =>
        let remU := fstWord st
        let acc := sndWord st
        let dm := uDivMod [true, true] remU
        let bit := !(sndWord dm).isEmpty
        pairWord (fstWord dm) (acc ++ [bit])) (pairWord (List.replicate x true) []) =
      pairWord (List.replicate (x / 2 ^ k) true) (encodeNatBits k x) := by
    intro k; induction k with
    | zero => simp [encodeNatBits]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        simp only [fstWord_pairWord, sndWord_pairWord]
        rw [show [true, true] = List.replicate 2 true from rfl,
          (uDivMod_eq (by decide : 0 < 2)).1, (uDivMod_eq (by decide : 0 < 2)).2,
          List.isEmpty_replicate]
        have hdiv : (x / 2 ^ k) / 2 = x / 2 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
        have hbit : (!decide ((x / 2 ^ k) % 2 = 0)) = decide ((x / 2 ^ k) % 2 = 1) := by
          have hm : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
          rcases hm with h | h <;> simp [h]
        rw [hdiv, hbit, encodeNatBits_append_bit]
  dsimp only [unaryToBinW]
  rw [List.length_replicate, hgen w, sndWord_pairWord]

/-- `unaryToBinW` works on arbitrary words `wU xU` (depending only on lengths). -/
theorem unaryToBinW_eq_lengths (wU xU : Word) :
    unaryToBinW wU xU = encodeNatBits wU.length xU.length := by
  let step := fun (st : Word) (_ : Nat) =>
    let remU := fstWord st
    let acc := sndWord st
    let dm := uDivMod [true, true] remU
    let bit := !(sndWord dm).isEmpty
    pairWord (fstWord dm) (acc ++ [bit])
  have hinv : ∀ (k : Nat) (r1 r2 acc : Word), r1.length = r2.length →
      sndWord ((List.range k).foldl step (pairWord r1 acc)) =
      sndWord ((List.range k).foldl step (pairWord r2 acc)) := by
    intro k; induction k with
    | zero => intro r1 r2 acc _; simp
    | succ k ih =>
        intro r1 r2 acc hlen
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_cons, List.foldl_map, List.foldl_map]
        dsimp only [step]
        simp only [fstWord_pairWord, sndWord_pairWord]
        have hdm : uDivMod [true, true] r1 = uDivMod [true, true] r2 := by
          simp only [uDivMod, hlen]
        rw [hdm]
  calc unaryToBinW wU xU
      = sndWord ((List.range wU.length).foldl step (pairWord (List.replicate xU.length true) [])) :=
        hinv wU.length xU (List.replicate xU.length true) [] (List.length_replicate ..).symm
    _ = unaryToBinW (List.replicate wU.length true) (List.replicate xU.length true) := by
        dsimp only [unaryToBinW]; rw [List.length_replicate]
    _ = encodeNatBits wU.length xU.length := unaryToBinW_eq wU.length xU.length

/-- `unaryToBinW` compiles to `CorePolyTimeFn`. -/
theorem core_unaryToBinW {wFn xFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hx : CorePolyTimeFn xFn) :
    CorePolyTimeFn (fun u => unaryToBinW (wFn u) (xFn u)) := by
  let stepFn : Word → Word → Word → Word := fun _ _ st =>
    let remU := fstWord st
    let acc := sndWord st
    let dm := uDivMod [true, true] remU
    let bit := !(sndWord dm).isEmpty
    pairWord (fstWord dm) (acc ++ [bit])
  have hst := core_snd_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  have hdm := core_uDivMod (core_const [true, true]) hrem
  have hbit := core_iteBool (core_isNil_of (core_snd_of hdm)) (core_const [false]) (core_const [true])
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_fst_of hdm) (core_append hacc hbit)).of_eq fun p => by
      dsimp only [stepFn]
      cases (sndWord (uDivMod [true, true] (fstWord (sndWord (sndWord p))))).isEmpty <;> rfl
  rcases hw with ⟨ww⟩; rcases hx with ⟨wx⟩
  have hw' : CorePolyTimeFn wFn := ⟨ww⟩
  have hinit := core_pair ⟨wx⟩ (core_const [])
  have hfold := core_boundedIndexFold (stepFn := stepFn) hw' hinit hstep
    (fun u k st => isPairWord st = true ∧ (fstWord st).length ≤ (xFn u).length ∧
      (sndWord st).length ≤ k ∧ k ≤ (wFn u).length)
    (2 * wx.coeff + ww.coeff + 2) (max wx.deg ww.deg)
    (fun u => ⟨isPairWord_pairWord _ _, by simp, by simp, Nat.zero_le _⟩)
    (fun u k st hk ⟨_, hrem_le, hacc_le, _⟩ => by
      dsimp only [stepFn]
      simp only [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, List.length_append,
        List.length_singleton, true_and]
      have hdm_eq : uDivMod [true, true] (fstWord st) =
          uDivMod (List.replicate 2 true) (List.replicate (fstWord st).length true) := by
        dsimp only [uDivMod]; rw [List.length_replicate]; rfl
      have hdm_le : (fstWord (uDivMod [true, true] (fstWord st))).length ≤ (fstWord st).length := by
        rw [hdm_eq, (uDivMod_eq (by decide : 0 < 2)).1, List.length_replicate]
        exact Nat.div_le_self _ _
      exact ⟨le_trans hdm_le hrem_le, by omega, hk⟩)
    (fun u k st ⟨hp, hrem_le, hacc_le, hk_le⟩ => by
      have hp_eq : pairWord (fstWord st) (sndWord st) = st := by
        simpa only [isPairWord, beq_iff_eq] using hp
      have hlen : st.length = 2 * (fstWord st).length + (sndWord st).length + 1 := by
        conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
      have h1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hx1 : (xFn u).length ≤ wx.coeff * (u.length + 1) ^ max wx.deg ww.deg :=
        le_trans (wx.toPolyWitness.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_left _ _)))
      have hw1 : (wFn u).length ≤ ww.coeff * (u.length + 1) ^ max wx.deg ww.deg :=
        le_trans (ww.toPolyWitness.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right _ _)))
      have hpow1 : 1 ≤ (u.length + 1) ^ max wx.deg ww.deg := Nat.one_le_pow _ _ h1
      rw [hlen]
      have hsum : 2 * (fstWord st).length + (sndWord st).length + 1 ≤
          2 * (wx.coeff * (u.length + 1) ^ max wx.deg ww.deg) +
            ww.coeff * (u.length + 1) ^ max wx.deg ww.deg +
            2 * (u.length + 1) ^ max wx.deg ww.deg := by omega
      calc _ ≤ _ := hsum
        _ = (2 * wx.coeff + ww.coeff + 2) * (u.length + 1) ^ max wx.deg ww.deg := by ring)
  exact (core_snd_of hfold).of_eq fun _ => by dsimp only [unaryToBinW, stepFn]

/-- Decode the first `wU.length` binary bits of `bW` into unary, clamped to `capU.length`. -/
def binToUnaryClampedW (capU wU bW : Word) : Word :=
  (List.range wU.length).foldl (fun acc j =>
    let remW := dropUnary (List.replicate (j + 1) true) wU
    let bit := (dropUnary remW bW).headD false
    let nxt := if bit then acc ++ acc ++ [true] else acc ++ acc
    if unaryLe nxt capU then nxt else capU) []

private theorem decodeNatBits_tail_le (bs : Word) : decodeNatBits bs.tail ≤ decodeNatBits bs := by
  cases bs with
  | nil => simp [decodeNatBits]
  | cons b tl => simp only [List.tail_cons, decodeNatBits]; cases b <;> simp <;> omega

private theorem decodeNatBits_drop_le (bs : Word) (k : Nat) :
    decodeNatBits (bs.drop k) ≤ decodeNatBits bs := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
      rw [show bs.drop (k + 1) = (bs.drop k).tail from by
        cases k with | zero => cases bs <;> rfl | succ _ => induction bs <;> simp_all]
      exact le_trans (decodeNatBits_tail_le _) (ih bs)

private theorem list_drop_eq_getElem_cons {α : Type} (xs : List α) (idx : Nat) (h : idx < xs.length) :
    xs.drop idx = xs[idx] :: xs.drop (idx + 1) := by
  induction idx generalizing xs with
  | zero => cases xs with | nil => exact absurd h (Nat.not_lt_zero _) | cons _ _ => rfl
  | succ idx ih =>
      cases xs with
      | nil => exact absurd h (Nat.not_lt_zero _)
      | cons _ tl => exact ih tl (Nat.lt_of_succ_lt_succ h)

/-- Exact correctness of `binToUnaryClampedW` when `wU.length ≤ bW.length` and the decoded integer
fits in `capU.length`. -/
theorem binToUnaryClampedW_eq {capU wU bW : Word} (hw : wU.length ≤ bW.length)
    (hcap : decodeNatBits (bW.take wU.length) ≤ capU.length) :
    binToUnaryClampedW capU wU bW = List.replicate (decodeNatBits (bW.take wU.length)) true := by
  let w := wU.length
  let step := fun (acc : Word) (j : Nat) =>
    let remW := dropUnary (List.replicate (j + 1) true) wU
    let bit := (dropUnary remW bW).headD false
    let nxt := if bit then acc ++ acc ++ [true] else acc ++ acc
    if unaryLe nxt capU then nxt else capU
  have hinv : ∀ m ≤ w,
      (List.range m).foldl step [] = List.replicate (decodeNatBits ((bW.take w).drop (w - m))) true := by
    intro m hm
    induction m with
    | zero =>
        simp only [List.range_zero, List.foldl_nil, Nat.sub_zero]
        have hlen : (bW.take w).length = w := List.length_take_of_le hw
        rw [List.drop_eq_nil_of_le (by omega)]
        rfl
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.le_of_succ_le hm)]
        dsimp only [step]
        have hrem_len : (dropUnary (List.replicate (m + 1) true) wU).length = w - (m + 1) := by
          rw [dropUnary_eq, List.length_replicate, List.length_drop]
        have hdrop_eq : dropUnary (dropUnary (List.replicate (m + 1) true) wU) bW =
            bW.drop (w - (m + 1)) := by
          rw [dropUnary_eq, hrem_len]
        have hidx_lt : w - (m + 1) < bW.length := by omega
        have hidx_take : w - (m + 1) < (bW.take w).length := by
          rw [List.length_take_of_le hw]; omega
        rw [hdrop_eq, list_drop_eq_getElem_cons bW _ hidx_lt, List.headD_cons]
        have htake_drop : (bW.take w).drop (w - (m + 1)) =
            bW[w - (m + 1)] :: (bW.take w).drop (w - m) := by
          have h1 := list_drop_eq_getElem_cons (bW.take w) (w - (m + 1)) hidx_take
          rw [List.getElem_take, show w - (m + 1) + 1 = w - m from by omega] at h1
          exact h1
        rw [htake_drop]
        have hval_le : decodeNatBits (bW[w - (m + 1)] :: (bW.take w).drop (w - m)) ≤ capU.length := by
          rw [← htake_drop]; exact le_trans (decodeNatBits_drop_le _ _) hcap
        have hdec : decodeNatBits (bW[w - (m + 1)] :: (bW.take w).drop (w - m)) =
            2 * decodeNatBits ((bW.take w).drop (w - m)) + (if bW[w - (m + 1)] then 1 else 0) := by
          simp only [decodeNatBits]; omega
        have hnxt_eq : (if bW[w - (m + 1)] = true then
              List.replicate (decodeNatBits ((bW.take w).drop (w - m))) true ++
              List.replicate (decodeNatBits ((bW.take w).drop (w - m))) true ++ [true]
            else
              List.replicate (decodeNatBits ((bW.take w).drop (w - m))) true ++
              List.replicate (decodeNatBits ((bW.take w).drop (w - m))) true) =
            List.replicate (decodeNatBits (bW[w - (m + 1)] :: (bW.take w).drop (w - m))) true := by
          cases hb : bW[w - (m + 1)]
          · simp only [Bool.false_eq_true, ↓reduceIte, ← List.replicate_add]
            congr 1; simp only [decodeNatBits, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, show [true] = List.replicate 1 true from rfl,
              ← List.replicate_add]
            congr 1; simp only [decodeNatBits, ↓reduceIte]; omega
        simp only [hnxt_eq, unaryLe_eq, List.length_replicate, hval_le, decide_true, ↓reduceIte]
  simpa [binToUnaryClampedW, step, w] using hinv w (Nat.le_refl w)

/-- `binToUnaryClampedW` compiles to `CorePolyTimeFn`. -/
theorem core_binToUnaryClampedW {capFn wFn bFn : Word → Word}
    (hcap : CorePolyTimeFn capFn) (hw : CorePolyTimeFn wFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => binToUnaryClampedW (capFn u) (wFn u) (bFn u)) := by
  let stepFn : Word → Word → Word → Word := fun u jU acc =>
    let remW := dropUnary (true :: jU) (wFn u)
    let bit := (dropUnary remW (bFn u)).headD false
    let nxt := if bit then acc ++ acc ++ [true] else acc ++ acc
    if unaryLe nxt (capFn u) then nxt else capFn u
  have hcap1 := core_comp hcap core_fst
  have hw1 := core_comp hw core_fst
  have hb1 := core_comp hb core_fst
  have hjU := core_fst_of core_snd
  have hacc := core_snd_of core_snd
  have hrem := core_dropUnary (core_consBit_of hjU true) hw1
  have hdropB := core_dropUnary hrem hb1
  have hbit : CorePolyTimeFn (fun p =>
      [(dropUnary (dropUnary (true :: fstWord (sndWord p)) (wFn (fstWord p))) (bFn (fstWord p))).headD false]) :=
    (core_iteBool (core_isNil_of hdropB) (core_const [false]) (core_comp core_headBit hdropB)).of_eq
      fun p => by
        cases dropUnary (dropUnary (true :: fstWord (sndWord p)) (wFn (fstWord p))) (bFn (fstWord p)) <;>
          rfl
  have hnxt : CorePolyTimeFn (fun p =>
      let remW := dropUnary (true :: fstWord (sndWord p)) (wFn (fstWord p))
      let bit := (dropUnary remW (bFn (fstWord p))).headD false
      if bit then sndWord (sndWord p) ++ sndWord (sndWord p) ++ [true]
      else sndWord (sndWord p) ++ sndWord (sndWord p)) := by
    have hacc2 := core_append hacc hacc
    exact (core_iteBool hbit (core_append hacc2 (core_const [true])) hacc2).of_eq fun _ => rfl
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_unaryLe hnxt hcap1) hnxt hcap1).of_eq fun _ => rfl
  rcases hcap with ⟨wcap⟩
  have hfold := core_boundedIndexFold (stepFn := stepFn) hw (core_const []) hstep
    (fun u _ acc => acc.length ≤ (capFn u).length) wcap.coeff wcap.deg
    (fun _ => Nat.zero_le _)
    (fun u _ acc _ _ => by
      dsimp only [stepFn]; rw [unaryLe_eq]
      generalize hcmp : decide ((if (dropUnary (dropUnary (true :: _) (wFn u)) (bFn u)).headD false = true then
        acc ++ acc ++ [true] else acc ++ acc).length ≤ (capFn u).length) = b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
      · simp only [↓reduceIte]; exact of_decide_eq_true hcmp)
    (fun u _ acc hle => le_trans hle (wcap.toPolyWitness.len_le u))
  exact hfold.of_eq fun _ => by dsimp only [binToUnaryClampedW, stepFn]; rfl

private def glPredAux (wU uW vW : Word) : Word :=
  (List.range wU.length).foldl (fun acc j =>
    let jU := List.replicate j true
    let a := (dropUnary jU uW).headD false
    let b := (dropUnary jU vW).headD false
    if xor (acc.headD false) (a && b) then [true] else []) []

/-- Word-level Goldreich–Levin inner-product parity predicate over `wU.length` bits. -/
def glPredW (wU uW vW : Word) : Bool :=
  !(glPredAux wU uW vW).isEmpty

private theorem glPredAux_fold (w : Nat) (b0 : Bool) (u v : Fin w → Bool) :
    (List.range w).foldl (fun acc j =>
      let jU := List.replicate j true
      let a := (dropUnary jU (finVecToWord u)).headD false
      let b := (dropUnary jU (finVecToWord v)).headD false
      if xor (acc.headD false) (a && b) then [true] else []) (if b0 then [true] else []) =
    if xor b0 (glPred u v) then [true] else [] := by
  induction w generalizing b0 with
  | zero =>
      have hu : glPred u v = false := rfl
      rw [hu, Bool.xor_false]
      simp
  | succ w ih =>
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      dsimp only
      have h0_u : (dropUnary (List.replicate 0 true) (finVecToWord u)).headD false = u 0 := by
        rw [dropUnary_eq, List.length_replicate, List.drop_zero,
          show (finVecToWord u).headD false = OracleCircuit.lookup (finVecToWord u) 0 from by
            cases hw : finVecToWord u <;> simp [OracleCircuit.lookup]]
        exact lookup_finVecToWord u 0
      have h0_v : (dropUnary (List.replicate 0 true) (finVecToWord v)).headD false = v 0 := by
        rw [dropUnary_eq, List.length_replicate, List.drop_zero,
          show (finVecToWord v).headD false = OracleCircuit.lookup (finVecToWord v) 0 from by
            cases hw : finVecToWord v <;> simp [OracleCircuit.lookup]]
        exact lookup_finVecToWord v 0
      have hb0_head : (if b0 then [true] else []).headD false = b0 := by cases b0 <;> rfl
      rw [h0_u, h0_v, hb0_head]
      let u' : Fin w → Bool := fun i => u i.succ
      let v' : Fin w → Bool := fun i => v i.succ
      have htail_u : (finVecToWord u).tail = finVecToWord u' := by
        apply List.ext_getElem
        · simp [u']
        · intro i h1 h2
          simp only [List.getElem_tail, finVecToWord, List.getElem_map, List.getElem_finRange, u']
          rfl
      have htail_v : (finVecToWord v).tail = finVecToWord v' := by
        apply List.ext_getElem
        · simp [v']
        · intro i h1 h2
          simp only [List.getElem_tail, finVecToWord, List.getElem_map, List.getElem_finRange, v']
          rfl
      have hcong : ∀ acc,
          (List.range w).foldl (fun acc j =>
            let jU := List.replicate (j + 1) true
            let a := (dropUnary jU (finVecToWord u)).headD false
            let b := (dropUnary jU (finVecToWord v)).headD false
            if xor (acc.headD false) (a && b) then [true] else []) acc =
          (List.range w).foldl (fun acc j =>
            let jU := List.replicate j true
            let a := (dropUnary jU (finVecToWord u')).headD false
            let b := (dropUnary jU (finVecToWord v')).headD false
            if xor (acc.headD false) (a && b) then [true] else []) acc := by
        intro acc
        refine congrArg (fun fn => (List.range w).foldl fn acc) (funext fun a => funext fun j => ?_)
        dsimp only
        have hd_u : dropUnary (List.replicate (j + 1) true) (finVecToWord u) =
            dropUnary (List.replicate j true) (finVecToWord u') := by
          rw [dropUnary_eq, dropUnary_eq, List.length_replicate, List.length_replicate,
            show (finVecToWord u).drop (j + 1) = (finVecToWord u).tail.drop j from by
              cases hw : finVecToWord u <;> simp [List.drop_succ_cons],
            htail_u]
        have hd_v : dropUnary (List.replicate (j + 1) true) (finVecToWord v) =
            dropUnary (List.replicate j true) (finVecToWord v') := by
          rw [dropUnary_eq, dropUnary_eq, List.length_replicate, List.length_replicate,
            show (finVecToWord v).drop (j + 1) = (finVecToWord v).tail.drop j from by
              cases hw : finVecToWord v <;> simp [List.drop_succ_cons],
            htail_v]
        rw [hd_u, hd_v]
      have ih' := ih (xor b0 (u 0 && v 0)) u' v'
      have hgl : glPred u v = xor (u 0 && v 0) (glPred u' v') := by
        have h1 := glPred_cons (u 0) (v 0) u' v'
        have hu' : PNP.ImpagliazzoHardcoreCore.vecCons (u 0) u' = u :=
          PNP.ImpagliazzoHardcoreCore.vecCons_eta u
        have hv' : PNP.ImpagliazzoHardcoreCore.vecCons (v 0) v' = v :=
          PNP.ImpagliazzoHardcoreCore.vecCons_eta v
        simpa [hu', hv'] using h1
      rw [hcong, ih', hgl, Bool.xor_assoc]

/-- Exactness of `glPredW` matching `glPred` on bit vectors of length `w`. -/
theorem glPredW_eq {w : Nat} (u v : Fin w → Bool) :
    glPredW (List.replicate w true) (finVecToWord u) (finVecToWord v) = glPred u v := by
  dsimp only [glPredW, glPredAux]
  rw [List.length_replicate]
  have h := glPredAux_fold w false u v
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at h
  rw [h]
  cases glPred u v <;> rfl

private theorem core_glPredAux {wFn uFn vFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hu : CorePolyTimeFn uFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun p => glPredAux (wFn p) (uFn p) (vFn p)) := by
  let stepFn : Word → Word → Word → Word := fun p jU acc =>
    let a := (dropUnary jU (uFn p)).headD false
    let b := (dropUnary jU (vFn p)).headD false
    if xor (acc.headD false) (a && b) then [true] else []
  have hu1 := core_comp hu core_fst
  have hv1 := core_comp hv core_fst
  have hjU := core_fst_of core_snd
  have hacc := core_snd_of core_snd
  have ha_eq : CorePolyTimeFn (fun q => [(dropUnary (fstWord (sndWord q)) (uFn (fstWord q))).headD false]) :=
    (core_iteBool (core_isNil_of (core_dropUnary hjU hu1)) (core_const [false])
      (core_comp core_headBit (core_dropUnary hjU hu1))).of_eq fun q => by
      cases dropUnary (fstWord (sndWord q)) (uFn (fstWord q)) <;> rfl
  have hb_eq : CorePolyTimeFn (fun q => [(dropUnary (fstWord (sndWord q)) (vFn (fstWord q))).headD false]) :=
    (core_iteBool (core_isNil_of (core_dropUnary hjU hv1)) (core_const [false])
      (core_comp core_headBit (core_dropUnary hjU hv1))).of_eq fun q => by
      cases dropUnary (fstWord (sndWord q)) (vFn (fstWord q)) <;> rfl
  have hacc_eq : CorePolyTimeFn (fun q => [(sndWord (sndWord q)).headD false]) :=
    (core_iteBool (core_isNil_of hacc) (core_const [false]) (core_comp core_headBit hacc)).of_eq fun q => by
      cases sndWord (sndWord q) <;> rfl
  have hxor := core_andBit ha_eq hb_eq
  have hnot_eq := core_notBit (core_eqBit hacc_eq hxor)
  have hstep : CorePolyTimeFn (fun q =>
      stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_iteBool hnot_eq (core_const [true]) (core_const [])).of_eq fun q => by
      dsimp only [stepFn]
      cases (sndWord (sndWord q)).headD false <;>
        cases (dropUnary (fstWord (sndWord q)) (uFn (fstWord q))).headD false <;>
        cases (dropUnary (fstWord (sndWord q)) (vFn (fstWord q))).headD false <;> rfl
  have hfold := core_boundedIndexFold (stepFn := stepFn) hw (core_const []) hstep
    (fun _ _ st => st.length ≤ 1) 1 0
    (fun _ => Nat.zero_le _)
    (fun _ _ _ _ _ => by dsimp only [stepFn]; split_ifs <;> simp)
    (fun _ _ _ h => by simp only [Nat.pow_zero, Nat.mul_one]; exact h)
  exact hfold.of_eq fun _ => by dsimp only [glPredAux, stepFn]

/-- `glPredW` compiles to `CorePolyTimeFn`. -/
theorem core_glPredW {wFn uFn vFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hu : CorePolyTimeFn uFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => [glPredW (wFn u) (uFn u) (vFn u)]) :=
  (core_iteBool (core_isNil_of (core_glPredAux hw hu hv))
    (core_const [false]) (core_const [true])).of_eq fun u => by
    dsimp only [glPredW]
    cases (glPredAux (wFn u) (uFn u) (vFn u)).isEmpty <;> rfl

/-! ### Subsection 2C: `enc0WordTT`, `enc0EvalW`, and Walsh–Hadamard Inner Decoding -/

/-- Truth-table input bit-length `2 * bitWidth (rsPrime n)` for encoding length-`n` words. -/
def enc0InputLen (n : Nat) : Nat := 2 * bitWidth (rsPrime n)

/-- Split `z : Fin (2 * w) → Bool` into its left `w`-bit block. -/
def splitLeftVec {w : Nat} (z : Fin (2 * w) → Bool) : Fin w → Bool :=
  fun j => z ⟨j.val, by omega⟩

/-- Split `z : Fin (2 * w) → Bool` into its right `w`-bit block. -/
def splitRightVec {w : Nat} (z : Fin (2 * w) → Bool) : Fin w → Bool :=
  fun j => z ⟨w + j.val, by omega⟩

/-- Concatenate two `w`-bit vectors into `Fin (2 * w) → Bool`. -/
def pairFinVec {w : Nat} (a b : Fin w → Bool) : Fin (2 * w) → Bool :=
  fun j => if h : j.val < w then a ⟨j.val, h⟩ else b ⟨j.val - w, by omega⟩

/-- Encode `k : Nat` as a `w`-bit vector via `encodeNatBits w k`. -/
def natToFinVec (w k : Nat) : Fin w → Bool :=
  wordToFinVec w (encodeNatBits w k)

/-- Encode binary word `x` as degree-`< |x|` coefficients in `ZMod q`. -/
def wordToZModPoly (q : Nat) (x : Word) : List (ZMod q) :=
  x.map fun b => if b then (1 : ZMod q) else 0

/-- Parametric RS + Walsh–Hadamard truth-table encoding for prime `q` and bit-width `w`. -/
def enc0WordTTParam (x : Word) (q w : Nat) (z : Fin (2 * w) → Bool) : Bool :=
  let i := decodeNatBits (finVecToWord (splitLeftVec z))
  if i < q then
    glPred (natToFinVec w (evalZModPoly (wordToZModPoly q x) (i : ZMod q)).val) (splitRightVec z)
  else false

/-- Reed–Solomon + Walsh–Hadamard truth-table encoding `Enc₀(x)` on `2 * bitWidth (rsPrime |x|)`
input bits: `(i, r) ↦ ⟨Eval(P_x, i), r⟩` for `i < rsPrime |x|`, and `false` otherwise. -/
def enc0WordTT (x : Word) (z : Fin (enc0InputLen x.length) → Bool) : Bool :=
  enc0WordTTParam x (rsPrime x.length) (bitWidth (rsPrime x.length)) z

private theorem decodeNatBits_lt_two_pow (bs : Word) : decodeNatBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [decodeNatBits]
  | cons b tl ih =>
      simp only [decodeNatBits, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

private theorem finVecToWord_natToFinVec (w k : Nat) :
    finVecToWord (natToFinVec w k) = encodeNatBits w k := by
  dsimp only [natToFinVec]
  exact finVecToWord_wordToFinVec (encodeNatBits_length w k)

private theorem natToFinVec_decodeNatBits {w : Nat} (v : Fin w → Bool) :
    natToFinVec w (decodeNatBits (finVecToWord v)) = v := by
  dsimp only [natToFinVec]
  have hlen : (finVecToWord v).length = w := finVecToWord_length v
  calc wordToFinVec w (encodeNatBits w (decodeNatBits (finVecToWord v)))
      = wordToFinVec w (encodeNatBits (finVecToWord v).length (decodeNatBits (finVecToWord v))) := by
        rw [hlen]
    _ = wordToFinVec w (finVecToWord v) := by rw [encodeNatBits_decodeNatBits]
    _ = v := wordToFinVec_finVecToWord v

private theorem decodeNatBits_finVecToWord_natToFinVec {w k : Nat} (hk : k < 2 ^ w) :
    decodeNatBits (finVecToWord (natToFinVec w k)) = k := by
  rw [finVecToWord_natToFinVec, decodeNatBits_encodeNatBits, Nat.mod_eq_of_lt hk]

private theorem finVecToWord_pairFinVec {w : Nat} (a b : Fin w → Bool) :
    finVecToWord (pairFinVec a b) = finVecToWord a ++ finVecToWord b := by
  apply List.ext_getElem
  · simp [Nat.two_mul]
  · intro i h1 h2
    simp only [finVecToWord, List.length_map, List.length_finRange] at h1
    simp only [finVecToWord, List.getElem_map, List.getElem_finRange, pairFinVec]
    by_cases hi : i < w
    · rw [List.getElem_append_left (by simp [hi])]
      simp [hi]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hi]

private theorem splitLeftVec_pairFinVec {w : Nat} (a b : Fin w → Bool) :
    splitLeftVec (pairFinVec a b) = a := by
  funext j; dsimp only [splitLeftVec, pairFinVec]; simp [j.isLt]

private theorem splitRightVec_pairFinVec {w : Nat} (a b : Fin w → Bool) :
    splitRightVec (pairFinVec a b) = b := by
  funext j; dsimp only [splitRightVec, pairFinVec]
  have h : ¬ (w + j.val < w) := by omega
  simp [h]

private theorem pairFinVec_split {w : Nat} (z : Fin (2 * w) → Bool) :
    pairFinVec (splitLeftVec z) (splitRightVec z) = z := by
  funext j; dsimp only [pairFinVec, splitLeftVec, splitRightVec]
  by_cases hj : j.val < w
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem filter_length_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (L₁ : List α) (L₂ : List β) (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (f : α → β) (g : β → α) (hf : ∀ a ∈ L₁, f a ∈ L₂) (hg : ∀ b ∈ L₂, g b ∈ L₁)
    (hgf : ∀ a ∈ L₁, g (f a) = a) (hfg : ∀ b ∈ L₂, f (g b) = b)
    (p : α → Bool) (q : β → Bool) (hpq : ∀ a ∈ L₁, p a = q (f a)) :
    (L₁.filter p).length = (L₂.filter q).length := by
  have h12 : (L₁.filter p).length ≤ (L₂.filter q).length :=
    nodup_length_le_of_inj_maps f (hnd₁.filter _)
      (fun a ha => by
        obtain ⟨haL, hap⟩ := List.mem_filter.mp ha
        exact List.mem_filter.mpr ⟨hf a haL, hpq a haL ▸ hap⟩)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1 := hgf a₁ (List.mem_filter.mp ha₁).1
        have h2 := hgf a₂ (List.mem_filter.mp ha₂).1
        rw [← h1, ← h2, heq])
  have h21 : (L₂.filter q).length ≤ (L₁.filter p).length :=
    nodup_length_le_of_inj_maps g (hnd₂.filter _)
      (fun b hb => by
        obtain ⟨hbL, hbq⟩ := List.mem_filter.mp hb
        have hga := hg b hbL
        exact List.mem_filter.mpr ⟨hga, by rw [hpq _ hga, hfg b hbL]; exact hbq⟩)
      (fun b₁ hb₁ b₂ hb₂ heq => by
        have h1 := hfg b₁ (List.mem_filter.mp hb₁).1
        have h2 := hfg b₂ (List.mem_filter.mp hb₂).1
        rw [← h1, ← h2, heq])
  omega

private theorem countVecs_eq_allFinVecs (n : Nat) (p : (Fin n → Bool) → Bool) :
    countVecs n p = ((allFinVecs n).filter p).length :=
  filter_length_eq_of_bij (allVecs n) (allFinVecs n) (allVecs_nodup n) (allFinVecs_nodup n)
    id id (fun v _ => mem_allFinVecs n v) (fun v _ => mem_allVecs v)
    (fun _ _ => rfl) (fun _ _ => rfl) p p (fun _ _ => rfl)

private theorem countVecs_range_natToFinVec (w : Nat) (p : (Fin w → Bool) → Bool) :
    ((List.range (2 ^ w)).filter (fun k => p (natToFinVec w k))).length = countVecs w p :=
  filter_length_eq_of_bij (List.range (2 ^ w)) (allVecs w) List.nodup_range (allVecs_nodup w)
    (natToFinVec w) (fun v => decodeNatBits (finVecToWord v))
    (fun _ _ => mem_allVecs _)
    (fun v _ => List.mem_range.mpr (by simpa [finVecToWord_length] using decodeNatBits_lt_two_pow (finVecToWord v)))
    (fun _ hk => decodeNatBits_finVecToWord_natToFinVec (List.mem_range.mp hk))
    (fun v _ => natToFinVec_decodeNatBits v)
    (fun k => p (natToFinVec w k)) p (fun _ _ => rfl)

private theorem list_filter_flatMap_length {α β : Type} (L : List α) (f : α → List β) (p : β → Bool) :
    ((L.flatMap f).filter p).length = (L.map fun x => ((f x).filter p).length).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.filter_append, ih]

private theorem allFinVecs_pair_filter_eq_sum (w : Nat) (p : (Fin (2 * w) → Bool) → Bool) :
    ((allFinVecs (2 * w)).filter p).length =
      ((List.range (2 ^ w)).map fun i =>
        countVecs w fun r => p (pairFinVec (natToFinVec w i) r)).sum := by
  let pairs := (List.range (2 ^ w)).flatMap fun i => (allVecs w).map fun r => (i, r)
  have hpairs_nd : pairs.Nodup := by
    dsimp only [pairs]
    refine List.nodup_flatMap.mpr ⟨fun i _ => (allVecs_nodup w).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne q hq₁ hq₂ => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq₁
    obtain ⟨_, _, h2⟩ := List.mem_map.mp hq₂
    exact hne (Prod.mk.inj h2).1.symm
  have hbij := filter_length_eq_of_bij (allFinVecs (2 * w)) pairs (allFinVecs_nodup _) hpairs_nd
    (fun z => (decodeNatBits (finVecToWord (splitLeftVec z)), splitRightVec z))
    (fun ir => pairFinVec (natToFinVec w ir.1) ir.2)
    (fun z _ => List.mem_flatMap.mpr ⟨decodeNatBits (finVecToWord (splitLeftVec z)),
      List.mem_range.mpr (by simpa [finVecToWord_length] using
        decodeNatBits_lt_two_pow (finVecToWord (splitLeftVec z))),
      List.mem_map.mpr ⟨splitRightVec z, mem_allVecs _, rfl⟩⟩)
    (fun _ _ => mem_allFinVecs _ _)
    (fun z _ => by dsimp only; rw [natToFinVec_decodeNatBits, pairFinVec_split])
    (fun ir hir => by
      obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hir
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      dsimp only
      rw [splitLeftVec_pairFinVec, splitRightVec_pairFinVec,
        decodeNatBits_finVecToWord_natToFinVec (List.mem_range.mp hi)])
    p (fun ir => p (pairFinVec (natToFinVec w ir.1) ir.2))
    (fun z _ => by dsimp only; rw [natToFinVec_decodeNatBits, pairFinVec_split])
  rw [hbij]
  dsimp only [pairs]
  rw [list_filter_flatMap_length]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [List.filter_map, List.length_map]
  rfl

/-- Word-level Horner-free evaluation of `evalZModPoly (wordToZModPoly q x) i` over unary `iU`. -/
def evalWordPolyW (qU x iU : Word) : Word :=
  fstWord ((List.range x.length).foldl (fun st j =>
    let acc := fstWord st
    let pw := sndWord st
    let b := (dropUnary (List.replicate j true) x).headD false
    let acc' := if b then fAddW qU acc pw else acc
    let pw' := fMulW qU pw iU
    pairWord acc' pw') (pairWord [] (takeUnary qU [true])))

/-- Exactness of `evalWordPolyW` matching `evalZModPoly (wordToZModPoly q x) i` for `2 ≤ q`. -/
theorem evalWordPolyW_eq {q : Nat} (hq : 2 ≤ q) (x : Word) (i : ZMod q) :
    evalWordPolyW (List.replicate q true) x (List.replicate i.val true) =
      List.replicate (evalZModPoly (wordToZModPoly q x) i).val true := by
  have hqpos : 0 < q := by omega
  have : NeZero q := ⟨Nat.ne_of_gt hqpos⟩
  let step := fun (st : Word) (j : Nat) =>
    let acc := fstWord st
    let pw := sndWord st
    let b := (dropUnary (List.replicate j true) x).headD false
    let acc' := if b then fAddW (List.replicate q true) acc pw else acc
    let pw' := fMulW (List.replicate q true) pw (List.replicate i.val true)
    pairWord acc' pw'
  have h1val : (1 : ZMod q).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hinv : ∀ m ≤ x.length,
      (List.range m).foldl step (pairWord [] (takeUnary (List.replicate q true) [true])) =
        pairWord (List.replicate (((List.range m).map fun k =>
            (wordToZModPoly q x).getD k 0 * i ^ k).sum).val true)
          (List.replicate (i ^ m).val true) := by
    intro m hm
    induction m with
    | zero =>
        simp only [List.range_zero, List.foldl_nil, List.map_nil, List.sum_nil, ZMod.val_zero,
          List.replicate_zero, pow_zero, h1val, takeUnary_eq, List.length_replicate]
        rw [List.take_of_length_le (by simp; omega), List.replicate_one]
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hm), List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        dsimp only [step]
        simp only [fstWord_pairWord, sndWord_pairWord]
        have hm_lt : m < x.length := by omega
        have hb_eq : (dropUnary (List.replicate m true) x).headD false = x[m] := by
          rw [dropUnary_eq, List.length_replicate, list_drop_eq_getElem_cons x m hm_lt, List.headD_cons]
        have hget : (wordToZModPoly q x).getD m 0 = if x[m] then (1 : ZMod q) else 0 := by
          dsimp only [wordToZModPoly]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm_lt,
            Option.map_some, Option.getD_some]
        rw [hb_eq, hget]
        have hpw : fMulW (List.replicate q true) (List.replicate (i ^ m).val true)
            (List.replicate i.val true) = List.replicate (i ^ (m + 1)).val true := by
          rw [zmod_fMulW_eq hqpos, pow_succ]
        rw [hpw]
        cases hxm : x[m]
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        · simp only [↓reduceIte, one_mul, zmod_fAddW_eq hqpos]
  dsimp only [evalWordPolyW]
  rw [hinv x.length (Nat.le_refl _), fstWord_pairWord,
    show x.length = (wordToZModPoly q x).length from by simp [wordToZModPoly],
    ← evalZModPoly_eq_range]

/-- `evalWordPolyW` compiles to `CorePolyTimeFn`. -/
theorem core_evalWordPolyW {qFn xFn iFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hx : CorePolyTimeFn xFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => evalWordPolyW (qFn u) (xFn u) (iFn u)) := by
  let stepFn : Word → Word → Word → Word := fun u jU st =>
    let acc := fstWord st
    let pw := sndWord st
    let b := (dropUnary jU (xFn u)).headD false
    let acc' := if b then fAddW (qFn u) acc pw else acc
    let pw' := fMulW (qFn u) pw (iFn u)
    pairWord acc' pw'
  have hq1 := core_comp hq core_fst
  have hx1 := core_comp hx core_fst
  have hi1 := core_comp hi core_fst
  have hjU := core_fst_of core_snd
  have hst := core_snd_of core_snd
  have hacc := core_fst_of hst
  have hpw := core_snd_of hst
  have hdropX := core_dropUnary hjU hx1
  have hb : CorePolyTimeFn (fun p =>
      [(dropUnary (fstWord (sndWord p)) (xFn (fstWord p))).headD false]) :=
    (core_iteBool (core_isNil_of hdropX) (core_const [false]) (core_comp core_headBit hdropX)).of_eq
      fun p => by cases dropUnary (fstWord (sndWord p)) (xFn (fstWord p)) <;> rfl
  have hacc' := core_iteBool hb (core_fAddW hq1 hacc hpw) hacc
  have hpw' := core_fMulW hq1 hpw hi1
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair hacc' hpw').of_eq fun _ => rfl
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  have hinit := core_pair (core_const []) (core_takeUnary hq' (core_const [true]))
  have hfold := core_boundedIndexFold (stepFn := stepFn) hx hinit hstep
    (fun u _ st => isPairWord st = true ∧
      (fstWord st).length ≤ (qFn u).length ∧ (sndWord st).length ≤ (qFn u).length)
    (3 * wq.coeff + 2) wq.deg
    (fun u => ⟨isPairWord_pairWord _ _, by simp,
      by simp [takeUnary_length_le]⟩)
    (fun u _ st _ ⟨_, ha_le, hp_le⟩ => by
      dsimp only [stepFn]
      simp only [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, true_and]
      refine ⟨?_, fMulW_length_le _ _ _⟩
      split_ifs
      · exact fAddW_length_le _ _ _
      · exact ha_le)
    (fun u _ st ⟨hp, ha_le, hp_le⟩ => by
      have hp_eq : pairWord (fstWord st) (sndWord st) = st := by
        simpa only [isPairWord, beq_iff_eq] using hp
      have hlen : st.length = 2 * (fstWord st).length + (sndWord st).length + 1 := by
        conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
      have hq_bd := wq.toPolyWitness.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wq.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [hlen]
      have hbd : 2 * (fstWord st).length + (sndWord st).length + 1 ≤
          3 * (wq.coeff * (u.length + 1) ^ wq.deg) + 2 * (u.length + 1) ^ wq.deg := by omega
      calc _ ≤ _ := hbd
        _ = (3 * wq.coeff + 2) * (u.length + 1) ^ wq.deg := by ring)
  exact (core_fst_of hfold).of_eq fun _ => by dsimp only [evalWordPolyW, stepFn]

/-- Word-level evaluator for `enc0WordTT x`: takes `(x, zW)` and computes `enc0WordTT x` on
`zW = finVecToWord z`. -/
def enc0EvalW (x zW : Word) : Bool :=
  let qU := rsPrimeW (List.replicate x.length true)
  let tp := twoPowAndBitWidthW qU
  let twoPowW := fstWord tp
  let wU := sndWord tp
  let iU := binToUnaryClampedW twoPowW wU zW
  if unaryLe (true :: iU) qU then
    let yU := evalWordPolyW qU x iU
    let yBin := unaryToBinW wU yU
    let rBin := dropUnary wU zW
    glPredW wU yBin rBin
  else false

/-- `enc0EvalW x (finVecToWord z) = enc0WordTT x z` for all `x` and `z : Fin (enc0InputLen x.length) → Bool`. -/
theorem enc0EvalW_eq (x : Word) (z : Fin (enc0InputLen x.length) → Bool) :
    enc0EvalW x (finVecToWord z) = enc0WordTT x z := by
  let q := rsPrime x.length
  let w := bitWidth q
  have hspec := rsPrime_spec x.length
  have hq2 : 2 ≤ q := by dsimp only [q]; omega
  have hq1 : 1 ≤ q := by omega
  have hqU : rsPrimeW (List.replicate x.length true) = List.replicate q true := by
    rw [rsPrimeW_eq_replicate, List.length_replicate]
  have htp : twoPowAndBitWidthW (List.replicate q true) =
      pairWord (List.replicate (2 ^ w) true) (List.replicate w true) := by
    simpa [q, w] using twoPowAndBitWidthW_eq (qU := List.replicate q true) (by simp [hq1])
  have hsplit : finVecToWord z =
      finVecToWord (splitLeftVec (w := w) z) ++ finVecToWord (splitRightVec (w := w) z) := by
    have hz : z = pairFinVec (w := w) (splitLeftVec (w := w) z) (splitRightVec (w := w) z) :=
      (pairFinVec_split (w := w) z).symm
    conv_lhs => rw [hz]
    exact finVecToWord_pairFinVec (w := w) _ _
  have htake : (finVecToWord z).take w = finVecToWord (splitLeftVec (w := w) z) := by
    rw [hsplit, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hdrop : (finVecToWord z).drop w = finVecToWord (splitRightVec (w := w) z) := by
    rw [hsplit, List.drop_append_of_le_length (by simp),
      List.drop_eq_nil_of_le (by simp), List.nil_append]
  have hi_lt : decodeNatBits ((finVecToWord z).take w) < 2 ^ w := by
    simpa [htake, finVecToWord_length] using
      decodeNatBits_lt_two_pow (finVecToWord (splitLeftVec (w := w) z))
  have hw_le : (List.replicate w true).length ≤ (finVecToWord z).length := by
    rw [List.length_replicate, finVecToWord_length]; change w ≤ 2 * w; omega
  have hiU : binToUnaryClampedW (List.replicate (2 ^ w) true) (List.replicate w true) (finVecToWord z) =
      List.replicate (decodeNatBits (finVecToWord (splitLeftVec (w := w) z))) true := by
    rw [binToUnaryClampedW_eq hw_le (by simp; omega), List.length_replicate, htake]
  dsimp only [enc0EvalW, enc0WordTT, enc0WordTTParam]
  rw [hqU, htp, fstWord_pairWord, sndWord_pairWord, hiU, unaryLe_eq, List.length_cons,
    List.length_replicate, List.length_replicate]
  by_cases hiq : decodeNatBits (finVecToWord (splitLeftVec (w := w) z)) < q
  · have hi_le : decodeNatBits (finVecToWord (splitLeftVec (w := w) z)) + 1 ≤ q := hiq
    have hiq' : decodeNatBits (finVecToWord (splitLeftVec z)) < rsPrime x.length := hiq
    simp only [hi_le, decide_true, ↓reduceIte, hiq']
    have : NeZero q := ⟨by omega⟩
    let iZ : ZMod q := (decodeNatBits (finVecToWord (splitLeftVec (w := w) z)) : Nat)
    have hiZ_val : iZ.val = decodeNatBits (finVecToWord (splitLeftVec (w := w) z)) := by
      simp [iZ, ZMod.val_natCast, Nat.mod_eq_of_lt hiq]
    have hyU : evalWordPolyW (List.replicate q true) x
        (List.replicate (decodeNatBits (finVecToWord (splitLeftVec (w := w) z))) true) =
        List.replicate (evalZModPoly (wordToZModPoly q x) iZ).val true := by
      rw [← hiZ_val]; exact evalWordPolyW_eq hq2 x iZ
    have hyBin : unaryToBinW (List.replicate w true)
        (List.replicate (evalZModPoly (wordToZModPoly q x) iZ).val true) =
        finVecToWord (natToFinVec w (evalZModPoly (wordToZModPoly q x) iZ).val) := by
      rw [unaryToBinW_eq, finVecToWord_natToFinVec]
    have hrBin : dropUnary (List.replicate w true) (finVecToWord z) =
        finVecToWord (splitRightVec (w := w) z) := by
      rw [dropUnary_eq, List.length_replicate, hdrop]
    rw [hyU, hyBin, hrBin, glPredW_eq]
  · have hi_nle : ¬ decodeNatBits (finVecToWord (splitLeftVec (w := w) z)) + 1 ≤ q := by omega
    have hiq' : ¬ decodeNatBits (finVecToWord (splitLeftVec z)) < rsPrime x.length := hiq
    simp only [hi_nle, decide_false, Bool.false_eq_true, ↓reduceIte, hiq']

/-- `enc0EvalW` compiles to `CorePolyTimeFn` (`x := fstWord u`, `zW := sndWord u`). -/
theorem core_enc0EvalW :
    CorePolyTimeFn (fun u => [enc0EvalW (fstWord u) (sndWord u)]) := by
  have hx := core_fst
  have hz := core_snd
  have hq := core_rsPrimeW (core_unaryId hx)
  have htp := core_twoPowAndBitWidthW hq
  have htwoPow := core_fst_of htp
  have hw := core_snd_of htp
  have hiU := core_binToUnaryClampedW htwoPow hw hz
  have hyU := core_evalWordPolyW hq hx hiU
  have hyBin := core_unaryToBinW hw hyU
  have hrBin := core_dropUnary hw hz
  have hpred := core_glPredW hw hyBin hrBin
  exact (core_iteBool (core_unaryLe (core_consBit_of hiU true) hq) hpred (core_const [false])).of_eq
    fun u => by
      dsimp only [enc0EvalW]
      cases unaryLe (true :: binToUnaryClampedW (fstWord (twoPowAndBitWidthW
          (rsPrimeW (List.replicate (fstWord u).length true))))
        (sndWord (twoPowAndBitWidthW (rsPrimeW (List.replicate (fstWord u).length true))))
        (sndWord u)) (rsPrimeW (List.replicate (fstWord u).length true)) <;> rfl

private theorem countVecs_add_not (n : Nat) (p : (Fin n → Bool) → Bool) :
    countVecs n p + countVecs n (fun r => !p r) = 2 ^ n := by
  have hlen : ∀ (L : List (Fin n → Bool)),
      (L.filter p).length + (L.filter (fun r => !p r)).length = L.length := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.filter_cons]
        cases p a <;> simp [List.length_cons] <;> omega
  dsimp only [countVecs]
  rw [hlen, allVecs_length]

private theorem countVecs_le_add_of_imp (n : Nat) (p q r : (Fin n → Bool) → Bool)
    (h : ∀ v, p v = true → q v = true ∨ r v = true) :
    countVecs n p ≤ countVecs n q + countVecs n r := by
  have hlen : ∀ (L : List (Fin n → Bool)),
      (L.filter p).length ≤ (L.filter q).length + (L.filter r).length := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.filter_cons]
        cases hp : p a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases q a <;> cases r a <;> simp <;> omega
        · rcases h a hp with hq | hr
          · simp only [hq, ↓reduceIte, List.length_cons]
            cases r a <;> simp <;> omega
          · simp only [hr, ↓reduceIte, List.length_cons]
            cases q a <;> simp <;> omega
  exact hlen (allVecs n)

private theorem glPred_agree_half {w : Nat} {u v : Fin w → Bool} (huv : u ≠ v) :
    2 * countVecs w (fun r => glPred u r == glPred v r) = 2 ^ w := by
  have horth := walsh_orthogonality w u v
  have hv_eq_f : vecEqb u v = false := (vecEqb_eq_false_iff u v).mpr huv
  rw [hv_eq_f] at horth
  simp only [Bool.false_eq_true, ↓reduceIte] at horth
  have hwh := walshHat_predictor_eq (glPred u) v
  have hsum_eq : walshHat (glPredictorSign (glPred u)) v =
      sumVecsZ w (fun r => walshChar u r * walshChar v r) := by
    dsimp only [walshHat, sumVecsZ, glPredictorSign, walshChar]
    congr 1; refine List.map_congr_left fun r _ => Int.mul_comm _ _
  rw [hsum_eq, horth] at hwh
  have hz : 2 * (countVecs w (fun r => glPred u r == glPred v r) : Int) = ((2 ^ w : Nat) : Int) := by
    omega
  exact_mod_cast hz

/-- **Walsh–Hadamard Unique Inner Decoding (`hadamard_unique_decode`):**
Whenever `A` errs against `glPred u` on `< 1 / 4` of `{0,1}^w`, `u` is the unique vector `v`
with `4 * agreeCount(A, glPred v) > 3 * 2 ^ w`. -/
theorem hadamard_unique_decode {w : Nat} (A : (Fin w → Bool) → Bool) (u v : Fin w → Bool)
    (herr : 4 * countVecs w (fun r => A r != glPred u r) < 2 ^ w) :
    (3 * 2 ^ w < 4 * countVecs w (fun r => A r == glPred v r)) ↔ v = u := by
  have hcomp : countVecs w (fun r => A r == glPred u r) +
      countVecs w (fun r => A r != glPred u r) = 2 ^ w := by
    have hnot : (fun r => A r != glPred u r) = fun r => !(A r == glPred u r) := by
      funext r; cases A r <;> cases glPred u r <;> rfl
    rw [hnot]; exact countVecs_add_not w _
  constructor
  · intro hgt
    by_contra hne
    have hhalf := glPred_agree_half (u := u) (v := v) (Ne.symm hne)
    have htri : countVecs w (fun r => A r == glPred v r) ≤
        countVecs w (fun r => glPred u r == glPred v r) +
        countVecs w (fun r => A r != glPred u r) := by
      refine countVecs_le_add_of_imp w _ _ _ fun r hr => ?_
      cases hAr : A r <;> cases hur : glPred u r <;> cases hvr : glPred v r <;> simp_all
    omega
  · intro heq; subst heq; omega

/-- Unary count of `r ∈ {0, ..., |twoPowW| - 1}` where circuit `circW` agrees with `⟨vBin, r⟩`. -/
def hadAgreeCount (wU twoPowW circW iBin vBin : Word) : Word :=
  (List.range twoPowW.length).foldl (fun acc r =>
    let rBin := unaryToBinW wU (List.replicate r true)
    let a := evalB2CircuitW circW (iBin ++ rBin)
    let b := glPredW wU vBin rBin
    if a == b then true :: acc else acc) []

private theorem hadAgreeCount_eq {w i v : Nat} (hi : i < 2 ^ w) (hv : v < 2 ^ w) (C : B2Circuit) :
    (hadAgreeCount (List.replicate w true) (List.replicate (2 ^ w) true) (encB2CircuitW C)
        (encodeNatBits w i) (encodeNatBits w v)).length =
      countVecs w (fun r =>
        evalB2Fin C (pairFinVec (natToFinVec w i) r) == glPred (natToFinVec w v) r) := by
  let step := fun (acc : Word) (r : Nat) =>
    let rBin := unaryToBinW (List.replicate w true) (List.replicate r true)
    let a := evalB2CircuitW (encB2CircuitW C) (encodeNatBits w i ++ rBin)
    let b := glPredW (List.replicate w true) (encodeNatBits w v) rBin
    if a == b then true :: acc else acc
  have hpred_eq : ∀ r : Nat,
      (evalB2CircuitW (encB2CircuitW C)
        (encodeNatBits w i ++ unaryToBinW (List.replicate w true) (List.replicate r true)) ==
         glPredW (List.replicate w true) (encodeNatBits w v)
           (unaryToBinW (List.replicate w true) (List.replicate r true))) =
      (evalB2Fin C (pairFinVec (natToFinVec w i) (natToFinVec w r)) ==
        glPred (natToFinVec w v) (natToFinVec w r)) := by
    intro r
    rw [unaryToBinW_eq, ← finVecToWord_natToFinVec w r, ← finVecToWord_natToFinVec w i,
      ← finVecToWord_natToFinVec w v, ← finVecToWord_pairFinVec, evalB2CircuitW_spec, glPredW_eq]
    rfl
  have _ := hi; have _ := hv
  have hinv : ∀ m : Nat,
      ((List.range m).foldl step []).length =
        ((List.range m).filter fun r =>
          evalB2Fin C (pairFinVec (natToFinVec w i) (natToFinVec w r)) ==
            glPred (natToFinVec w v) (natToFinVec w r)).length := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.filter_append, List.length_append]
        by_cases hcond : evalB2Fin C (pairFinVec (natToFinVec w i) (natToFinVec w m)) ==
            glPred (natToFinVec w v) (natToFinVec w m)
        · have hs : step ((List.range m).foldl step []) m = true :: (List.range m).foldl step [] := by
            dsimp only [step]; rw [hpred_eq m, hcond]; rfl
          rw [hs, List.length_cons, ih]; simp [hcond]
        · have hcond_f : (evalB2Fin C (pairFinVec (natToFinVec w i) (natToFinVec w m)) ==
              glPred (natToFinVec w v) (natToFinVec w m)) = false := Bool.eq_false_iff.mpr hcond
          have hs : step ((List.range m).foldl step []) m = (List.range m).foldl step [] := by
            dsimp only [step]; rw [hpred_eq m, hcond_f]; rfl
          rw [hs, ih]; simp [hcond_f]
  dsimp only [hadAgreeCount]
  rw [List.length_replicate, hinv (2 ^ w)]
  exact countVecs_range_natToFinVec w (fun r =>
    evalB2Fin C (pairFinVec (natToFinVec w i) r) == glPred (natToFinVec w v) r)

private theorem core_hadAgreeCount {wFn tpFn cFn iBinFn vBinFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (htp : CorePolyTimeFn tpFn) (hc : CorePolyTimeFn cFn)
    (hi : CorePolyTimeFn iBinFn) (hv : CorePolyTimeFn vBinFn) :
    CorePolyTimeFn (fun u => hadAgreeCount (wFn u) (tpFn u) (cFn u) (iBinFn u) (vBinFn u)) := by
  let stepFn : Word → Word → Word → Word := fun u rU acc =>
    let rBin := unaryToBinW (wFn u) rU
    let a := evalB2CircuitW (cFn u) (iBinFn u ++ rBin)
    let b := glPredW (wFn u) (vBinFn u) rBin
    if a == b then true :: acc else acc
  have hw1 := core_comp hw core_fst; have hc1 := core_comp hc core_fst
  have hi1 := core_comp hi core_fst; have hv1 := core_comp hv core_fst
  have hrU := core_fst_of core_snd; have hacc := core_snd_of core_snd
  have hrBin := core_unaryToBinW hw1 hrU
  have ha : CorePolyTimeFn (fun p => [evalB2CircuitW (cFn (fstWord p))
      (iBinFn (fstWord p) ++ unaryToBinW (wFn (fstWord p)) (fstWord (sndWord p)))]) :=
    (core_comp core_evalB2CircuitW (core_pair hc1 (core_append hi1 hrBin))).of_eq
      fun p => by simp only [fstWord_pairWord, sndWord_pairWord]
  have hb := core_glPredW hw1 hv1 hrBin
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_eqBit ha hb) (core_consBit_of hacc true) hacc).of_eq fun p => by
      dsimp only [stepFn]
      cases evalB2CircuitW (cFn (fstWord p))
        (iBinFn (fstWord p) ++ unaryToBinW (wFn (fstWord p)) (fstWord (sndWord p))) <;>
        cases glPredW (wFn (fstWord p)) (vBinFn (fstWord p))
          (unaryToBinW (wFn (fstWord p)) (fstWord (sndWord p))) <;> rfl
  rcases htp with ⟨wtp⟩; have htp' : CorePolyTimeFn tpFn := ⟨wtp⟩
  have hfold := core_boundedIndexFold (stepFn := stepFn) htp' (core_const []) hstep
    (fun u k acc => acc.length ≤ k ∧ k ≤ (tpFn u).length) wtp.coeff wtp.deg
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u _ acc hk ⟨hacc_le, _⟩ => by
      dsimp only [stepFn]; split_ifs
      · exact ⟨by simp; omega, hk⟩
      · exact ⟨by omega, hk⟩)
    (fun u _ acc ⟨hacc_le, hk_le⟩ => le_trans (le_trans hacc_le hk_le) (wtp.toPolyWitness.len_le u))
  exact hfold.of_eq fun _ => by dsimp only [hadAgreeCount, stepFn]

/-- Inner Walsh–Hadamard unique decoder over `v ∈ {0, ..., |qU| - 1}`. -/
def hadDecodeValW (qU wU twoPowW circW iU : Word) : Word :=
  let iBin := unaryToBinW wU iU
  let threeTwoPow := twoPowW ++ twoPowW ++ twoPowW
  (List.range qU.length).foldl (fun acc v =>
    let vU := List.replicate v true
    let c := hadAgreeCount wU twoPowW circW iBin (unaryToBinW wU vU)
    let c2 := c ++ c
    if unaryLe (true :: threeTwoPow) (c2 ++ c2) then vU else acc) []

private theorem hadDecodeValW_eq_replicate (qU wU twoPowW circW iU : Word) :
    ∃ v, hadDecodeValW qU wU twoPowW circW iU = List.replicate v true ∧
      (qU = [] → v = 0) ∧ (qU ≠ [] → v < qU.length) := by
  let iBin := unaryToBinW wU iU
  let threeTwoPow := twoPowW ++ twoPowW ++ twoPowW
  let step := fun (acc : Word) (v : Nat) =>
    let vU := List.replicate v true
    let c := hadAgreeCount wU twoPowW circW iBin (unaryToBinW wU vU)
    let c2 := c ++ c
    if unaryLe (true :: threeTwoPow) (c2 ++ c2) then vU else acc
  have hinv : ∀ m : Nat, ∃ v, (List.range m).foldl step [] = List.replicate v true ∧
      (m = 0 → v = 0) ∧ (0 < m → v < m) := by
    intro m; induction m with
    | zero => exact ⟨0, rfl, fun _ => rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
        obtain ⟨v, hv, hz, hpos⟩ := ih
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hv]
        dsimp only [step]; split_ifs
        · exact ⟨m, rfl, (fun h => by cases h), (fun _ => Nat.lt_succ_self m)⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · exact ⟨0, by rw [hz rfl], (fun h => by cases h), (fun _ => Nat.zero_lt_succ _)⟩
          · exact ⟨v, rfl, (fun h => by cases h), (fun _ => Nat.lt_succ_of_lt (hpos hm))⟩
  obtain ⟨v, hv, hz, hpos⟩ := hinv qU.length
  refine ⟨v, hv, fun h => hz (by simp [h]), fun h => hpos (List.length_pos_of_ne_nil h)⟩

private theorem hadDecodeValW_eq {q w i y : Nat} (hq : q < 2 ^ w) (hi : i < q) (hy : y < q)
    (C : B2Circuit)
    (herr : 4 * countVecs w (fun r =>
      evalB2Fin C (pairFinVec (natToFinVec w i) r) != glPred (natToFinVec w y) r) < 2 ^ w) :
    hadDecodeValW (List.replicate q true) (List.replicate w true) (List.replicate (2 ^ w) true)
        (encB2CircuitW C) (List.replicate i true) = List.replicate y true := by
  let threeTwoPow := List.replicate (2 ^ w) true ++ List.replicate (2 ^ w) true ++
    List.replicate (2 ^ w) true
  have h3_len : (true :: threeTwoPow).length = 3 * 2 ^ w + 1 := by
    simp only [threeTwoPow, List.length_cons, List.length_append, List.length_replicate]; omega
  let step := fun (acc : Word) (v : Nat) =>
    let vU := List.replicate v true
    let c := hadAgreeCount (List.replicate w true) (List.replicate (2 ^ w) true)
      (encB2CircuitW C) (unaryToBinW (List.replicate w true) (List.replicate i true))
      (unaryToBinW (List.replicate w true) vU)
    let c2 := c ++ c
    if unaryLe (true :: threeTwoPow) (c2 ++ c2) then vU else acc
  have hinv : ∀ m ≤ q, (List.range m).foldl step [] = if y < m then List.replicate y true else [] := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hm)]
        dsimp only [step]
        have hm_lt : m < 2 ^ w := by omega
        have hi_lt : i < 2 ^ w := by omega
        have hlen4 : (hadAgreeCount (List.replicate w true) (List.replicate (2 ^ w) true)
            (encB2CircuitW C) (unaryToBinW (List.replicate w true) (List.replicate i true))
            (unaryToBinW (List.replicate w true) (List.replicate m true)) ++
            hadAgreeCount (List.replicate w true) (List.replicate (2 ^ w) true)
            (encB2CircuitW C) (unaryToBinW (List.replicate w true) (List.replicate i true))
            (unaryToBinW (List.replicate w true) (List.replicate m true)) ++
            (hadAgreeCount (List.replicate w true) (List.replicate (2 ^ w) true)
            (encB2CircuitW C) (unaryToBinW (List.replicate w true) (List.replicate i true))
            (unaryToBinW (List.replicate w true) (List.replicate m true)) ++
            hadAgreeCount (List.replicate w true) (List.replicate (2 ^ w) true)
            (encB2CircuitW C) (unaryToBinW (List.replicate w true) (List.replicate i true))
            (unaryToBinW (List.replicate w true) (List.replicate m true)))).length =
            4 * countVecs w (fun r => evalB2Fin C (pairFinVec (natToFinVec w i) r) ==
              glPred (natToFinVec w m) r) := by
          simp only [List.length_append, unaryToBinW_eq, hadAgreeCount_eq hi_lt hm_lt]; omega
        rw [unaryLe_eq, h3_len, hlen4]
        have hdec := hadamard_unique_decode
          (fun r => evalB2Fin C (pairFinVec (natToFinVec w i) r))
          (natToFinVec w y) (natToFinVec w m) herr
        have hbij : natToFinVec w m = natToFinVec w y ↔ m = y := by
          constructor
          · intro h
            have := congrArg (fun v => decodeNatBits (finVecToWord v)) h
            rwa [decodeNatBits_finVecToWord_natToFinVec hm_lt,
              decodeNatBits_finVecToWord_natToFinVec (by omega)] at this
          · intro h; subst h; rfl
        rw [hbij] at hdec
        by_cases hmy : m = y
        · subst hmy
          have hgt : 3 * 2 ^ w + 1 ≤ 4 * countVecs w (fun r =>
              evalB2Fin C (pairFinVec (natToFinVec w i) r) == glPred (natToFinVec w m) r) := by
            have := hdec.mpr rfl; omega
          simp [hgt]
        · have hngt : ¬ 3 * 2 ^ w + 1 ≤ 4 * countVecs w (fun r =>
              evalB2Fin C (pairFinVec (natToFinVec w i) r) == glPred (natToFinVec w m) r) := by
            intro hle; exact hmy (hdec.mp (by omega))
          have hlt_iff : (y < m + 1) ↔ (y < m) := by omega
          simp [hngt, hlt_iff]
  dsimp only [hadDecodeValW]
  rw [List.length_replicate, hinv q (Nat.le_refl _)]
  simp only [hy, ↓reduceIte]

private theorem core_hadDecodeValW {qFn wFn tpFn cFn iFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hw : CorePolyTimeFn wFn) (htp : CorePolyTimeFn tpFn)
    (hc : CorePolyTimeFn cFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => hadDecodeValW (qFn u) (wFn u) (tpFn u) (cFn u) (iFn u)) := by
  let iBinFn : Word → Word := fun u => unaryToBinW (wFn u) (iFn u)
  let threeFn : Word → Word := fun u => tpFn u ++ tpFn u ++ tpFn u
  have hiBin : CorePolyTimeFn iBinFn := core_unaryToBinW hw hi
  have hthree : CorePolyTimeFn threeFn := core_append (core_append htp htp) htp
  let stepFn : Word → Word → Word → Word := fun u vU acc =>
    let c := hadAgreeCount (wFn u) (tpFn u) (cFn u) (iBinFn u) (unaryToBinW (wFn u) vU)
    let c2 := c ++ c
    let fourC := c2 ++ c2
    if unaryLe (true :: threeFn u) fourC then vU else acc
  have hw1 := core_comp hw core_fst; have htp1 := core_comp htp core_fst
  have hc1 := core_comp hc core_fst; have hiBin1 := core_comp hiBin core_fst
  have hthree1 := core_comp hthree core_fst
  have hvU := core_fst_of core_snd; have hacc := core_snd_of core_snd
  have hcCount := core_hadAgreeCount hw1 htp1 hc1 hiBin1 (core_unaryToBinW hw1 hvU)
  have hc2 := core_append hcCount hcCount
  have h4c := core_append hc2 hc2
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_unaryLe (core_consBit_of hthree1 true) h4c) hvU hacc).of_eq fun _ => rfl
  rcases hq with ⟨wq⟩; have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  have hfold := core_boundedIndexFold (stepFn := stepFn) hq' (core_const []) hstep
    (fun u _ acc => acc.length ≤ (qFn u).length) wq.coeff wq.deg
    (fun _ => Nat.zero_le _)
    (fun u k acc hk hacc => by
      dsimp only [stepFn]; split_ifs
      · simp only [List.length_replicate]; omega
      · exact hacc)
    (fun u _ acc hle => le_trans hle (wq.toPolyWitness.len_le u))
  exact hfold.of_eq fun _ => by dsimp only [hadDecodeValW, iBinFn, threeFn, stepFn]

/-! ### Subsection 2D: Word-Level Reconstruction (`reconstructWordFromCircuitW`) & Soundness -/

/-- Polynomial-time Reed–Solomon + Hadamard word decoder from `(1^|x|, encB2CircuitW C)`. -/
def reconstructWordFromCircuitW (nU circW : Word) : Word :=
  let qU := rsPrimeW nU
  let tp := twoPowAndBitWidthW qU
  let ysW := wlBuildRange qU fun iU => hadDecodeValW qU (sndWord tp) (fstWord tp) circW iU
  let decPolyW := bwDecodeW qU nU (fstWord (uDivMod [true, true, true, true] qU)) ysW
  (List.range nU.length).foldl (fun acc j =>
    acc ++ [!(wlGetW decPolyW (List.replicate j true)).isEmpty]) []

/-- `reconstructWordFromCircuitW` compiles to `CorePolyTimeFn`. -/
theorem core_reconstructWordFromCircuitW :
    CorePolyTimeFn (fun u => reconstructWordFromCircuitW (fstWord u) (sndWord u)) := by
  let nFn : Word → Word := fstWord; let cFn : Word → Word := sndWord
  let qFn : Word → Word := fun u => rsPrimeW (nFn u)
  let tpFn : Word → Word := fun u => twoPowAndBitWidthW (qFn u)
  let ysFn : Word → Word := fun u =>
    wlBuildRange (qFn u) (fun iU =>
      hadDecodeValW (qFn u) (sndWord (tpFn u)) (fstWord (tpFn u)) (cFn u) iU)
  let decFn : Word → Word := fun u =>
    bwDecodeW (qFn u) (nFn u) (fstWord (uDivMod [true, true, true, true] (qFn u))) (ysFn u)
  have hn := core_fst; have hc := core_snd
  have hq := core_rsPrimeW hn; have htp := core_twoPowAndBitWidthW hq
  have hval : CorePolyTimeFn (fun p =>
      hadDecodeValW (qFn (fstWord p)) (sndWord (tpFn (fstWord p))) (fstWord (tpFn (fstWord p)))
        (cFn (fstWord p)) (sndWord p)) :=
    core_hadDecodeValW (core_comp hq core_fst) (core_snd_of (core_comp htp core_fst))
      (core_fst_of (core_comp htp core_fst)) (core_comp hc core_fst) core_snd
  rcases hq with ⟨wq⟩; have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  have hys : CorePolyTimeFn ysFn :=
    core_wlBuildRange (f := fun u iU =>
        hadDecodeValW (qFn u) (sndWord (tpFn u)) (fstWord (tpFn u)) (cFn u) iU)
      hq' hval wq.coeff wq.deg fun u _ _ => by
      obtain ⟨v, hv, hz, hp⟩ := hadDecodeValW_eq_replicate (qFn u) (sndWord (tpFn u))
        (fstWord (tpFn u)) (cFn u) _
      rw [hv, List.length_replicate]
      have hbd : v ≤ (qFn u).length := by
        by_cases h0 : qFn u = []
        · rw [hz h0]; exact Nat.zero_le _
        · exact Nat.le_of_lt (hp h0)
      exact le_trans hbd (wq.toPolyWitness.len_le u)
  have he := core_fst_of (core_uDivMod (core_const [true, true, true, true]) hq')
  have hdec : CorePolyTimeFn decFn := core_bwDecodeW hq' hn he hys
  let stepFn : Word → Word → Word → Word := fun u jU acc =>
    acc ++ [!(wlGetW (decFn u) jU).isEmpty]
  have hget := core_wlGetW (core_comp hdec core_fst) (core_fst_of core_snd)
  have hbit := core_iteBool (core_isNil_of hget) (core_const [false]) (core_const [true])
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_append (core_snd_of core_snd) hbit).of_eq fun p => by
      dsimp only [stepFn]; cases (wlGetW (decFn (fstWord p)) (fstWord (sndWord p))).isEmpty <;> rfl
  rcases hn with ⟨wn⟩
  have hfold := core_boundedIndexFold (stepFn := stepFn) ⟨wn⟩ (core_const []) hstep
    (fun u k acc => acc.length ≤ k ∧ k ≤ (nFn u).length) wn.coeff wn.deg
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun _ _ _ hk ⟨h1, _⟩ => by dsimp only [stepFn]; simp; exact ⟨h1, hk⟩)
    (fun u _ acc ⟨h1, h2⟩ => le_trans (le_trans h1 h2) (wn.toPolyWitness.len_le u))
  exact hfold.of_eq fun _ => by dsimp only [reconstructWordFromCircuitW, stepFn, decFn, ysFn, tpFn, qFn, nFn, cFn]

/-- `reconstructWordFromCircuitW` belongs to `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_reconstructWordFromCircuitW :
    BMPolyTimeFn (fun u => reconstructWordFromCircuitW (fstWord u) (sndWord u)) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_reconstructWordFromCircuitW

private theorem dec_encZVec_wordToZModPoly {q : Nat} (hq : 2 ≤ q) (x : Word) :
    (List.range x.length).foldl (fun acc j =>
      acc ++ [!(wlGetW (encZVec (wordToZModPoly q x)) (List.replicate j true)).isEmpty]) [] = x := by
  have : NeZero q := ⟨by omega⟩
  have hfin : ∀ m ≤ x.length,
      (List.range m).foldl (fun acc j =>
        acc ++ [!(wlGetW (encZVec (wordToZModPoly q x)) (List.replicate j true)).isEmpty]) [] =
      x.take m := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (Nat.le_of_succ_le hm), List.take_succ_eq_append_getElem (by omega)]
        congr 2; rw [wlGetW_encZVec (by omega)]
        simp only [wordToZModPoly, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : m < x.length), Option.map_some, Option.getD_some]
        cases hxm : x[m]
        · simp
        · have h1v : (1 : ZMod q).val = 1 := by
            rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          simp [h1v]
  rw [hfin x.length (Nat.le_refl _), List.take_length]

private theorem reconstructWordFromCircuitW_of_prime (x : Word) (C : B2Circuit) (q w : Nat)
    (hq_pr : Nat.Prime q) (hq_lt_pow : q < 2 ^ w) (hpow_le_2q : 2 ^ w ≤ 2 * q)
    (hbw_bud : x.length + 2 * (q / 4) < q)
    (hqU : rsPrimeW (List.replicate x.length true) = List.replicate q true)
    (htp : twoPowAndBitWidthW (List.replicate q true) =
      pairWord (List.replicate (2 ^ w) true) (List.replicate w true))
    (herr : 32 * ((allFinVecs (2 * w)).filter
      (fun z => evalB2Fin C z != enc0WordTTParam x q w z)).length ≤ 2 ^ (2 * w)) :
    reconstructWordFromCircuitW (List.replicate x.length true) (encB2CircuitW C) = x := by
  let n := x.length; have hq_pos : 0 < q := hq_pr.pos
  have : NeZero q := ⟨hq_pr.ne_zero⟩; have hq2 : 2 ≤ q := hq_pr.two_le
  have heU : fstWord (uDivMod [true, true, true, true] (List.replicate q true)) =
      List.replicate (q / 4) true := by
    rw [show [true, true, true, true] = List.replicate 4 true from rfl, (uDivMod_eq (by decide : 0 < 4)).1]
  let rawW : Word → Word := fun iU =>
    hadDecodeValW (List.replicate q true) (List.replicate w true) (List.replicate (2 ^ w) true)
      (encB2CircuitW C) iU
  let raw : Nat → Word := fun i => rawW (List.replicate i true)
  let ys : List (ZMod q) := (List.range q).map fun i => ((raw i).length : ZMod q)
  have hraw_val : ∀ i : Nat, ∃ v < q, raw i = List.replicate v true := by
    intro i
    obtain ⟨v, hv, _, hp⟩ := hadDecodeValW_eq_replicate (List.replicate q true)
      (List.replicate w true) (List.replicate (2 ^ w) true) (encB2CircuitW C) (List.replicate i true)
    have hne : List.replicate q true ≠ [] := by simp [hq_pos.ne']
    exact ⟨v, by rw [List.length_replicate] at hp; exact hp hne, hv⟩
  have hys_enc : wlBuildRange (List.replicate q true) rawW = encZVec ys := by
    rw [wlBuildRange_eq]; dsimp only [encZVec, ys]; rw [List.map_map]
    refine congrArg encodeWordList (List.map_congr_left fun i _ => ?_)
    obtain ⟨v, hv, hr⟩ := hraw_val i; dsimp only [Function.comp_apply, raw] at hr ⊢
    rw [hr, List.length_replicate, ZMod.val_natCast, Nat.mod_eq_of_lt hv]
  have hys_len : ys.length = q := by dsimp only [ys]; rw [List.length_map, List.length_range]
  let target := enc0WordTTParam x q w
  let errAt : Nat → Nat := fun i =>
    countVecs w fun r => evalB2Fin C (pairFinVec (natToFinVec w i) r) !=
      target (pairFinVec (natToFinVec w i) r)
  have htot : ((List.range (2 ^ w)).map errAt).sum =
      ((allFinVecs (2 * w)).filter (fun z => evalB2Fin C z != target z)).length :=
    (allFinVecs_pair_filter_eq_sum w (fun z => evalB2Fin C z != target z)).symm
  let bad := (List.range q).filter fun i => decide (2 ^ w ≤ 4 * errAt i)
  have hbad_sum : bad.length * 2 ^ w ≤ 4 * ((List.range q).map errAt).sum := by
    have h1 : ∀ (L : List Nat), (L.filter fun i => decide (2 ^ w ≤ 4 * errAt i)).length * 2 ^ w ≤
        4 * (L.map errAt).sum := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          split_ifs with hdec
          · have ha : 2 ^ w ≤ 4 * errAt a := of_decide_eq_true hdec
            rw [List.length_cons, Nat.succ_mul]; omega
          · omega
    exact h1 (List.range q)
  have hrange_le : ((List.range q).map errAt).sum ≤ ((List.range (2 ^ w)).map errAt).sum := by
    have hsplit : List.range (2 ^ w) = List.range q ++ (List.range (2 ^ w - q)).map (q + ·) := by
      have := @List.range_add q (2 ^ w - q); rwa [show q + (2 ^ w - q) = 2 ^ w from by omega] at this
    rw [hsplit, List.map_append, List.sum_append]; exact Nat.le_add_right _ _
  have h2w_pos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hbad_le_e : bad.length ≤ q / 4 := by
    have h8 : 8 * bad.length * 2 ^ w ≤ 2 * q * 2 ^ w := by
      calc 8 * bad.length * 2 ^ w = 8 * (bad.length * 2 ^ w) := Nat.mul_assoc 8 bad.length (2 ^ w)
        _ ≤ 8 * (4 * ((List.range q).map errAt).sum) := Nat.mul_le_mul_left 8 hbad_sum
        _ = 32 * ((List.range q).map errAt).sum := by rw [← Nat.mul_assoc]
        _ ≤ 32 * ((List.range (2 ^ w)).map errAt).sum := Nat.mul_le_mul_left 32 hrange_le
        _ = 32 * ((allFinVecs (2 * w)).filter (fun z => evalB2Fin C z != target z)).length := by
            rw [htot]
        _ ≤ 2 ^ (2 * w) := herr
        _ = 2 ^ w * 2 ^ w := by rw [Nat.two_mul, Nat.pow_add]
        _ ≤ (2 * q) * 2 ^ w := Nat.mul_le_mul_right _ hpow_le_2q
    have h8q : 8 * bad.length ≤ 2 * q := Nat.le_of_mul_le_mul_right h8 h2w_pos
    omega
  let P := wordToZModPoly q x
  have hP_len : P.length = n := by simp [P, wordToZModPoly, n]
  have hgood : ∀ i < q, 4 * errAt i < 2 ^ w → ys.getD i 0 = evalZModPoly P (i : ZMod q) := by
    intro i hi hlt; have hi_pow : i < 2 ^ w := by omega
    let yVal := (evalZModPoly P (i : ZMod q)).val; have hy_lt : yVal < q := ZMod.val_lt _
    have henc_eq : ∀ r : Fin w → Bool,
        target (pairFinVec (natToFinVec w i) r) = glPred (natToFinVec w yVal) r := by
      intro r; dsimp only [target, enc0WordTTParam]
      rw [splitLeftVec_pairFinVec, splitRightVec_pairFinVec, decodeNatBits_finVecToWord_natToFinVec hi_pow]
      simp only [hi, ↓reduceIte]; rfl
    have herr_y : 4 * countVecs w (fun r =>
        evalB2Fin C (pairFinVec (natToFinVec w i) r) != glPred (natToFinVec w yVal) r) < 2 ^ w := by
      simpa [errAt, henc_eq] using hlt
    have hraw_i : raw i = List.replicate yVal true := hadDecodeValW_eq hq_lt_pow hi hy_lt C herr_y
    dsimp only [ys]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some, hraw_i, List.length_replicate, ZMod.natCast_zmod_val]
  have hbad_ys : (List.filter (fun i => decide (ys.getD i 0 ≠ evalZModPoly P (i : ZMod q)))
      (List.range q)).length ≤ q / 4 := by
    have hsub : (List.filter (fun i => decide (ys.getD i 0 ≠ evalZModPoly P (i : ZMod q)))
        (List.range q)).length ≤ bad.length := by
      refine nodup_length_le_of_inj_maps (fun i : Nat => i) (List.nodup_range.filter _)
        (fun i hi' => ?_) (fun _ _ _ _ h => h)
      obtain ⟨hir, hne⟩ := List.mem_filter.mp hi'
      refine List.mem_filter.mpr ⟨hir, decide_eq_true ?_⟩
      by_contra hlt
      exact absurd (hgood i (List.mem_range.mp hir) (Nat.lt_of_not_ge hlt)) (of_decide_eq_true hne)
    exact le_trans hsub hbad_le_e
  have hbw : bwDecodeW (List.replicate q true) (List.replicate n true) (List.replicate (q / 4) true)
      (encZVec ys) = encZVec P := by
    rw [bwDecodeW_eq hq_pr, bwDecodeZ_eq_of_errors_le hq_pr n (q / 4) hbw_bud P ys hP_len hys_len hbad_ys]
  have hys_enc' : wlBuildRange (List.replicate q true) (fun iU =>
      hadDecodeValW (List.replicate q true) (List.replicate w true) (List.replicate (2 ^ w) true)
        (encB2CircuitW C) iU) = encZVec ys := hys_enc
  dsimp only [reconstructWordFromCircuitW]
  rw [hqU, htp, fstWord_pairWord, sndWord_pairWord, heU, hys_enc', hbw, List.length_replicate]
  exact dec_encZVec_wordToZModPoly hq2 x

/-- **Exact RS + Hadamard Circuit Reconstruction Theorem (`reconstructWordFromCircuitW_spec`):**
Whenever `C : B2Circuit` disagrees with `enc0WordTT x` on at most `2 ^ (enc0InputLen x.length) / 32`
inputs, `reconstructWordFromCircuitW (List.replicate x.length true) (encB2CircuitW C)` recovers
`x` verbatim. -/
theorem reconstructWordFromCircuitW_spec (x : Word) (C : B2Circuit)
    (herr : 32 * ((allFinVecs (enc0InputLen x.length)).filter
      (fun z => evalB2Fin C z != enc0WordTT x z)).length ≤ 2 ^ (enc0InputLen x.length)) :
    reconstructWordFromCircuitW (List.replicate x.length true) (encB2CircuitW C) = x := by
  have hspec := rsPrime_spec x.length
  have hq_ge9 := rsPrime_ge_nine x.length
  have hpow_le_2q : 2 ^ bitWidth (rsPrime x.length) ≤ 2 * rsPrime x.length := by
    have hlog := two_pow_log2_le (rsPrime x.length) (by omega)
    dsimp only [bitWidth]; rw [Nat.pow_succ]; omega
  unfold enc0InputLen enc0WordTT at herr
  have hqU : rsPrimeW (List.replicate x.length true) = List.replicate (rsPrime x.length) true := by
    rw [rsPrimeW_eq_replicate, List.length_replicate]
  have htp : twoPowAndBitWidthW (List.replicate (rsPrime x.length) true) =
      pairWord (List.replicate (2 ^ bitWidth (rsPrime x.length)) true)
        (List.replicate (bitWidth (rsPrime x.length)) true) := by
    simpa [List.length_replicate] using
      twoPowAndBitWidthW_eq (qU := List.replicate (rsPrime x.length) true) (by simp; omega)
  exact reconstructWordFromCircuitW_of_prime x C (rsPrime x.length) (bitWidth (rsPrime x.length))
    hspec.1 (lt_two_pow_bitWidth _) hpow_le_2q (rsPrime_bw_budget x.length) hqU htp herr

/-- Agreement-count formulation of `reconstructWordFromCircuitW_spec`. -/
theorem reconstructWordFromCircuitW_spec_agree (x : Word) (C : B2Circuit)
    (hagree : 31 * 2 ^ (enc0InputLen x.length) ≤
      32 * agreeCount (enc0InputLen x.length) (evalB2Fin C) (enc0WordTT x)) :
    reconstructWordFromCircuitW (List.replicate x.length true) (encB2CircuitW C) = x := by
  have hsplit : ∀ (L : List (Fin (enc0InputLen x.length) → Bool)),
      (L.filter (fun z => evalB2Fin C z == enc0WordTT x z)).length +
        (L.filter (fun z => evalB2Fin C z != enc0WordTT x z)).length = L.length := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.filter_cons]
        cases evalB2Fin C a <;> cases enc0WordTT x a <;> simp <;> omega
  have htot := hsplit (allFinVecs (enc0InputLen x.length))
  rw [allFinVecs_length] at htot; dsimp only [agreeCount] at hagree
  exact reconstructWordFromCircuitW_spec x C (by omega)

end PNP.HiraharaRSHadamardCodec
