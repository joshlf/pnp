/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CuttingPlanesWordArith
import PNP.AlgebraicF2PolyWordCore
import PNP.SumOfSquaresCoreAndDuality

/-!
# Polynomial-Time Binary Rational & Multilinear Polynomial Word Core (`QPolyW`)

This module constructs deterministic polynomial-time (`CorePolyTimeFn`) arithmetic and
multilinear rational polynomial word codecs over binary `ℚ`:

1. **Pair-List Combinators & Canonical Binary Rational Arithmetic (`isCanonRatB`, `addRatB`, `mulRatB`, `eqRatB`):**
   - Represents rationals as numerator/positive-denominator pairs `pairWord numW denW` atop
     `PNP.CuttingPlanesWordArith` without division circuits or GCD normalization in arithmetic
     checks, proved closed under `CorePolyTimeFn` via additive bit-length potential bounds.
   - Establishes `Nat.log2` bit-length bounds `encodeNatB_length_le_log2`,
     `encodeIntB_length_le_log2`, and `encodeRatB_div_nat_length_le` so bounded-coefficient `SA`
     proofs translate cleanly to polynomial-length `SoS` proof words.
2. **Multilinear Monomial & Rational Polynomial Word Codecs (`QPolyW`):**
   - Bridges canonical unary monomial words (`checkMonoW`) and idempotent multiplication (`mulMonoW`
     via `insertVarMonoW`) to `SheraliAdamsCore.Monomial n` and `QMLPoly n`, with exact
     `CorePolyTimeFn` polynomial equivalence testing (`qPolyEqW`), scaling (`scaleQPolyW`),
     literal multiplication (`mulLitQPolyW`), general product (`mulQPolyW`), and linear clause
     multiplication (`clauseQPolyW`).

## References

- Ryan O'Donnell (2017), *SOS Is Not Obviously Automatizable, Even Approximately*, *ITCS 2017*,
  LIPIcs 67, 59:1–59:10 (`doi:10.4230/LIPIcs.ITCS.2017.59`).
- Albert Atserias and Tuomas Hakoniemi (2021), *Size-Degree Trade-offs for Sums-of-Squares and
  Positivstellensatz Proofs*, *SIAM J. Comput.* 50(2), 621–654.
- `cslib-frontier` (`SumOfSquares/{Basic,Pigeonhole,Positivstellensatz}.lean`) for complementary
  Lean 4 Sum-of-Squares formalization (`refutableInDegree_two_pigeonhole`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BinaryRatPolyWordCore

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.BinarySATToCanonicalCNF
open PNP.AlgebraicF2PolyWordCore
open PNP.CuttingPlanesWordArith hiding
  core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
open PNP.ThresholdAndNaturalProofsFrontier (intSum_cons intSum_nil)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: Pair-List Combinators, `Nat.log2` Bit-Lengths, & Binary Rational Arithmetic -/

/-- Reconstruct well-formed `pairWord` from `fstWord` and `sndWord`. -/
theorem sa_pairWord_fst_snd_eq {w : BWord} (h : (unpairWord w).isSome = true) :
    pairWord (fstWord w) (sndWord w) = w := by
  rcases hu : unpairWord w with _ | ⟨hd, tl⟩
  · rw [hu] at h; simp at h
  · have hu' := hu
    dsimp only [unpairWord] at hu'
    rcases hp : parseUnary w with _ | ⟨k, rest⟩
    · simp [hp] at hu'
    · simp only [hp] at hu'
      split_ifs at hu' with hkr
      simp only [Option.some.injEq, Prod.mk.injEq] at hu'
      rcases hu' with ⟨rfl, rfl⟩
      have hps := parseUnary_sound hp
      simp only [fstWord, sndWord, hu, Option.getD_some, pairWord]
      have htk : (rest.take k).length = k := by simp [Nat.min_eq_left hkr]
      rw [htk, List.append_assoc, List.take_append_drop, ← hps]

/-- `pairListFlatMapW` preserves `CorePolyTimeFn` under arbitrary polynomial element outputs. -/
theorem sa_core_pairListFlatMapW_any {xsFn uFn : BWord → BWord}
    {g : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hg : CorePolyTimeFn (fun p => g (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun v => pairListFlatMapW g (xsFn v) (uFn v)) := by
  have hrev := core_pairListReverseW_of hxs
  obtain ⟨Cr, Dr, hCr⟩ := core_out_len_bound hrev
  obtain ⟨Cu, Du, hCu⟩ := core_out_len_bound hu
  obtain ⟨Cg, Dg, hCg⟩ := core_out_len_bound hg
  let Din := max Dr Du
  let Cin := Cr + Cu + 2
  let Dg_out := Din * Dg
  let Cg_out := Cg * Cin ^ Dg + 1
  let step : BWord → BWord → BWord → BWord := fun item st v => pairListConcatW (g item (uFn v)) st
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pairListConcatW_of
      (core_comp hg (core_pair core_fst (core_comp hu (core_snd_of core_snd))))
      (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]; simp only [fstWord_pairWord, sndWord_pairWord]
  let W : BWord → Nat := fun v => Cg_out * (v.length + 1) ^ Dg_out
  have hg_item_le : ∀ v item, 2 * item.length + 1 ≤ (pairListReverseW (xsFn v)).length →
      (g item (uFn v)).length ≤ W v := by
    intro v item hitem
    have h1_in : 1 ≤ (v.length + 1) ^ Din := Nat.pow_pos (Nat.succ_pos _)
    have hr_v : (pairListReverseW (xsFn v)).length ≤ Cr * (v.length + 1) ^ Din :=
      le_trans (hCr v) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Dr Du)))
    have hu_v : (uFn v).length ≤ Cu * (v.length + 1) ^ Din :=
      le_trans (hCu v) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right Dr Du)))
    have hp_len : (pairWord item (uFn v)).length + 1 ≤ Cin * (v.length + 1) ^ Din := by
      rw [pairWord_length]
      have hd : Cin * (v.length + 1) ^ Din =
          Cr * (v.length + 1) ^ Din + Cu * (v.length + 1) ^ Din + 2 * (v.length + 1) ^ Din := by
        dsimp only [Cin]; simp only [Nat.add_mul]
      omega
    have hpow := Nat.pow_le_pow_left hp_len Dg
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hgv := le_trans (hCg (pairWord item (uFn v))) (Nat.mul_le_mul_left Cg hpow)
    rw [fstWord_pairWord, sndWord_pairWord, ← Nat.mul_assoc] at hgv
    dsimp only [W, Cg_out, Dg_out]
    exact le_trans hgv (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hfold := core_pairListStateFoldl hrev (core_const []) hstep
    (fun v st remLen => st.length + W v * remLen ≤ W v * (pairListReverseW (xsFn v)).length)
    (Cg_out * Cr) (Dg_out + Dr)
    (fun _ => by simp)
    (fun v st remLen _ _ => by
      have hr := hCr v
      have hmul : W v * (pairListReverseW (xsFn v)).length ≤
          (Cg_out * Cr) * (v.length + 1) ^ (Dg_out + Dr) := by
        calc W v * (pairListReverseW (xsFn v)).length
            ≤ (Cg_out * (v.length + 1) ^ Dg_out) * (Cr * (v.length + 1) ^ Dr) :=
              Nat.mul_le_mul (le_refl _) hr
          _ = (Cg_out * Cr) * (v.length + 1) ^ (Dg_out + Dr) := by
              rw [Nat.pow_add]; ring
      omega)
    (fun v item st remLen remNext hlt hrem hP => by
      dsimp only [step]
      have hc := pairListConcatW_length_le (g item (uFn v)) st
      have hgi := hg_item_le v item (by omega)
      have hdiff : 1 ≤ remLen - remNext := by omega
      have hsplit : W v * remLen = W v * (remLen - remNext) + W v * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hW1 : W v ≤ W v * (remLen - remNext) := Nat.le_mul_of_pos_right _ hdiff
      omega)
  exact hfold.of_eq fun _ => rfl

/-- Evaluation of `pairListFlatMapW` on `encodePairList xs`. -/
theorem sa_pairListFlatMapW_encode_at (g : BWord → BWord → BWord) (gs : BWord → List BWord)
    (xs : List BWord) (u : BWord) (hg : ∀ item, g item u = encodePairList (gs item)) :
    pairListFlatMapW g (encodePairList xs) u = encodePairList (xs.flatMap gs) := by
  dsimp only [pairListFlatMapW]
  rw [pairListReverseW_encode, pairListStateFoldl_encode]
  have hgen : ∀ (as bs : List BWord),
      as.foldl (fun st item => pairListConcatW (g item u) st) (encodePairList bs) =
        encodePairList ((as.reverse.flatMap gs) ++ bs) := by
    intro as
    induction as with
    | nil => intro bs; rfl
    | cons a rest ih =>
        intro bs
        simp only [List.foldl_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc]
        rw [hg a, pairListConcatW_encode]
        exact ih (gs a ++ bs)
  rw [show ([] : BWord) = encodePairList [] from rfl, hgen xs.reverse [],
    List.reverse_reverse, List.append_nil]

/-- Map `f · u` over a valid pair-list `xsW` using `pairListFlatMapW`. -/
def pairListMap2W (f : BWord → BWord → BWord) (xsW u : BWord) : BWord :=
  pairListFlatMapW (fun item v => pairWord (f item v) []) xsW u

/-- Evaluation of `pairListMap2W` on `encodePairList xs`. -/
theorem pairListMap2W_encode (f : BWord → BWord → BWord) (xs : List BWord) (u : BWord) :
    pairListMap2W f (encodePairList xs) u = encodePairList (xs.map fun item => f item u) := by
  dsimp only [pairListMap2W]
  have hf : (fun item v => pairWord (f item v) []) = (fun item v => encodePairList [f item v]) := rfl
  rw [hf, pairListFlatMapW_encode _ (fun item v => [f item v]) (fun _ _ => rfl)]
  congr 1
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

/-- `pairListMap2W` lifts through `CorePolyTimeFn`. -/
theorem core_pairListMap2W_of {xsFn uFn : BWord → BWord} {f : BWord → BWord → BWord}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun v => pairListMap2W f (xsFn v) (uFn v)) :=
  sa_core_pairListFlatMapW_any hxs hu (core_pair hf (core_const []))

/-- Universal quantifier over a pair-encoded list `xsW` relative to auxiliary parameter `u`. -/
def pairListAllW (pred : BWord → BWord → Bool) (xsW u : BWord) : Bool :=
  decide (decodePairList xsW |>.isSome) &&
    (pairListFlatMapW (fun item v => if pred item v then [] else pairWord [true] []) xsW u).isEmpty

/-- Evaluation of `pairListAllW` on `encodePairList xs`. -/
theorem pairListAllW_encode (pred : BWord → BWord → Bool) (xs : List BWord) (u : BWord) :
    pairListAllW pred (encodePairList xs) u = xs.all (fun item => pred item u) := by
  dsimp only [pairListAllW]
  rw [decodePairList_encode]
  simp only [Option.isSome_some, decide_true, Bool.true_and]
  rw [pairListFlatMapW_encode _ (fun item v => if pred item v then [] else [[true]])
    (fun item v => by cases pred item v <;> rfl)]
  induction xs with
  | nil => simp [encodePairList]
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.all_cons]
      cases hx : pred x u
      · simp [encodePairList, pairWord]
      · simpa using ih

/-- `pairListAllW` lifts through `CorePolyTimeFn`. -/
theorem core_pairListAllW_of {xsFn uFn : BWord → BWord} {pred : BWord → BWord → Bool}
    (hxs : CorePolyTimeFn xsFn) (hu : CorePolyTimeFn uFn)
    (hp : CorePolyTimeFn (fun p => [pred (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun v => [pairListAllW pred (xsFn v) (uFn v)]) := by
  have hg : CorePolyTimeFn (fun p =>
      (fun item v => if pred item v then ([] : BWord) else pairWord [true] [])
        (fstWord p) (sndWord p)) :=
    (core_ite hp (core_const []) (core_const (pairWord [true] []))).of_eq fun p => by
      simp only [List.head?_cons, Option.some.injEq, beq_iff_eq]
  have hfm := sa_core_pairListFlatMapW_any
    (g := fun item v => if pred item v then [] else pairWord [true] []) hxs hu hg
  exact (core_andW (core_isPairList_of hxs) (core_isNil_of hfm)).of_eq fun _ => rfl

/-- Logarithmic bit-length bound `(encodeNatB n).length ≤ Nat.log2 n + 1`. -/
theorem encodeNatB_length_le_log2 (n : Nat) : (encodeNatB n).length ≤ Nat.log2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [encodeNatB]
      | succ m =>
          cases m with
          | zero => simp [encodeNatB]
          | succ k =>
              have hdiv_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
              have ihd := ih ((k + 2) / 2) hdiv_lt
              have hlog : Nat.log2 (k + 2) = Nat.log2 ((k + 2) / 2) + 1 := by
                rw [Nat.log2_def]; simp [show 2 ≤ k + 2 by omega]
              have henc : (encodeNatB (k + 2)).length = (encodeNatB ((k + 2) / 2)).length + 1 := by
                conv_lhs => rw [encodeNatB]
                simp only [List.length_cons]
              have h_eq : k + 1 + 1 = k + 2 := rfl
              rw [h_eq]
              omega

/-- Logarithmic bit-length bound `(encodeIntB z).length ≤ Nat.log2 z.natAbs + 5`. -/
theorem encodeIntB_length_le_log2 (z : Int) : (encodeIntB z).length ≤ Nat.log2 z.natAbs + 5 := by
  dsimp only [encodeIntB]
  rw [pairWord_length, List.length_singleton]
  have hle := encodeNatB_length_le_log2 z.natAbs
  omega

/-- Canonical binary rational predicate: `pairWord numW denW` with `isCanonIntB numW`,
`isCanonNatB denW`, and `denW ≠ []` (`0 < decodeNatB denW`). -/
def isCanonRatB (w : BWord) : Bool :=
  (unpairWord w).isSome && isCanonIntB (fstWord w) &&
    isCanonNatB (sndWord w) && !(sndWord w).isEmpty

/-- `isCanonRatB` lifts through `CorePolyTimeFn`. -/
theorem core_isCanonRatB_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isCanonRatB (f x)]) :=
  (core_andW
    (core_andW
      (core_andW (core_unpair_isSome_of hf) (core_isCanonIntB_of (core_fst_of hf)))
      (core_isCanonNatB_of (core_snd_of hf)))
    (core_notW (core_isNil_of (core_snd_of hf)))).of_eq fun _ => rfl

/-- Canonical binary rational encoding `encodeRatB q` of `q : ℚ`. -/
def encodeRatB (q : ℚ) : BWord :=
  pairWord (encodeIntB q.num) (encodeNatB q.den)

/-- Decode a rational word `pairWord numW denW` to `ℚ`. -/
def decodeRatB (w : BWord) : ℚ :=
  (decodeIntB (fstWord w) : ℚ) / (decodeNatB (sndWord w) : ℚ)

/-- Every `encodeRatB q` is canonical. -/
theorem isCanonRatB_encodeRatB (q : ℚ) : isCanonRatB (encodeRatB q) = true := by
  dsimp only [isCanonRatB, encodeRatB]
  simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
    (encodeIntB_spec q.num).1, isCanonNatB_encodeNatB, Bool.true_and]
  cases he : (encodeNatB q.den).isEmpty
  · rfl
  · exfalso
    have hnil : encodeNatB q.den = [] := List.isEmpty_iff.mp he
    have hd : decodeNatB (encodeNatB q.den) = 0 := by rw [hnil]; rfl
    rw [decodeNatB_encodeNatB] at hd
    exact q.den_nz hd

/-- `decodeRatB` is left inverse to `encodeRatB`. -/
theorem decodeRatB_encodeRatB (q : ℚ) : decodeRatB (encodeRatB q) = q := by
  dsimp only [decodeRatB, encodeRatB]
  rw [fstWord_pairWord, sndWord_pairWord, (encodeIntB_spec q.num).2, decodeNatB_encodeNatB]
  exact Rat.num_div_den q

/-- Any canonical rational word has strictly positive denominator. -/
theorem decodeRatB_den_pos {w : BWord} (hw : isCanonRatB w = true) :
    0 < decodeNatB (sndWord w) := by
  dsimp only [isCanonRatB] at hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
  have hne : sndWord w ≠ [] := List.isEmpty_eq_false_iff.mp hw.2
  have hc : isCanonNatB (sndWord w) = true := hw.1.2
  by_contra hle
  have hz : decodeNatB (sndWord w) = 0 := by omega
  have heq := eq_of_isCanonNatB_decode_eq hc (isCanonNatB_encodeNatB 0)
    (hz.trans (decodeNatB_encodeNatB 0).symm)
  exact hne (by simpa [encodeNatB] using heq)

/-- Construct canonical binary rational word `pairWord (encodeIntB z) (encodeNatB d)` for `0 < d`. -/
def mkRatNatDen (z : Int) (d : Nat) : BWord :=
  pairWord (encodeIntB z) (encodeNatB d)

/-- `mkRatNatDen z d` is canonical whenever `0 < d`. -/
theorem isCanonRatB_mkRatNatDen (z : Int) {d : Nat} (hd : 0 < d) :
    isCanonRatB (mkRatNatDen z d) = true := by
  dsimp only [isCanonRatB, mkRatNatDen]
  simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
    (encodeIntB_spec z).1, isCanonNatB_encodeNatB, Bool.true_and]
  cases he : (encodeNatB d).isEmpty
  · rfl
  · exfalso
    have hnil : encodeNatB d = [] := List.isEmpty_iff.mp he
    have h0 : decodeNatB (encodeNatB d) = 0 := by rw [hnil]; rfl
    rw [decodeNatB_encodeNatB] at h0
    omega

/-- Decoding `mkRatNatDen z d` yields `(z : ℚ) / (d : ℚ)`. -/
theorem decodeRatB_mkRatNatDen (z : Int) (d : Nat) :
    decodeRatB (mkRatNatDen z d) = (z : ℚ) / (d : ℚ) := by
  dsimp only [decodeRatB, mkRatNatDen]
  rw [fstWord_pairWord, sndWord_pairWord, (encodeIntB_spec z).2, decodeNatB_encodeNatB]

/-- Bit-length bound for `mkRatNatDen z d`. -/
theorem mkRatNatDen_length_le (z : Int) (d : Nat) :
    (mkRatNatDen z d).length ≤ 2 * Nat.log2 z.natAbs + Nat.log2 d + 12 := by
  dsimp only [mkRatNatDen]
  rw [pairWord_length]
  have hz := encodeIntB_length_le_log2 z
  have hd := encodeNatB_length_le_log2 d
  omega

/-- Test whether a canonical rational word represents a nonnegative rational `0 ≤ decodeRatB w`. -/
def nonnegRatB (w : BWord) : Bool :=
  isCanonRatB w && !(fstWord (fstWord w) == [true])

/-- `nonnegRatB` lifts through `CorePolyTimeFn`. -/
theorem core_nonnegRatB_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [nonnegRatB (f x)]) :=
  core_andW (core_isCanonRatB_of hf)
    (core_notW (core_eq (core_fst_of (core_fst_of hf)) (core_const [true])))

/-- `nonnegRatB w = true` iff `w` is canonical and `0 ≤ decodeRatB w`. -/
theorem nonnegRatB_iff {w : BWord} :
    nonnegRatB w = true ↔ isCanonRatB w = true ∧ 0 ≤ decodeRatB w := by
  constructor
  · intro h
    dsimp only [nonnegRatB] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1, ?_⟩
    have hden : (0 : ℚ) < (decodeNatB (sndWord w) : ℚ) := by
      exact_mod_cast decodeRatB_den_pos h.1
    dsimp only [decodeRatB]
    refine div_nonneg ?_ (le_of_lt hden)
    dsimp only [decodeIntB]
    rw [h.2]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, Nat.cast_nonneg]
  · rintro ⟨hc, hnn⟩
    dsimp only [nonnegRatB]
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hc, ?_⟩
    have hci : isCanonIntB (fstWord w) = true := by
      dsimp only [isCanonRatB] at hc
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp hc).1).1).2
    have hden : (0 : ℚ) < (decodeNatB (sndWord w) : ℚ) := by
      exact_mod_cast decodeRatB_den_pos hc
    have hnum_nn : (0 : Int) ≤ decodeIntB (fstWord w) := by
      have hq : (0 : ℚ) ≤ (decodeIntB (fstWord w) : ℚ) := by
        have hm := mul_nonneg hnn (le_of_lt hden)
        dsimp only [decodeRatB] at hm
        rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at hm
      exact_mod_cast hq
    have hlt := ltIntB_iff (fstWord w) (encodeIntB 0) hci (encodeIntB_spec 0).1
    have hf0 : fstWord (fstWord w) = [false] ∨ fstWord (fstWord w) = [true] := by
      dsimp only [isCanonIntB] at hci
      simp only [Bool.and_eq_true] at hci
      rcases hci with ⟨_, hsig⟩
      split_ifs at hsig with hemp
      · rw [beq_iff_eq] at hsig; exact Or.inl hsig
      · simp only [Bool.or_eq_true, beq_iff_eq] at hsig; exact hsig
    rcases hf0 with hf0 | ht1
    · rw [hf0]; decide
    · exfalso
      have hpos : 0 < decodeNatB (sndWord (fstWord w)) := by
        dsimp only [isCanonIntB] at hci
        simp only [Bool.and_eq_true] at hci
        have hcm := hci.1.2
        have hemp : (sndWord (fstWord w)).isEmpty = false := by
          by_contra he
          have he' : (sndWord (fstWord w)).isEmpty = true := Bool.eq_true_of_not_eq_false he
          have hs := hci.2
          rw [he'] at hs; simp [ht1] at hs
        have hne : sndWord (fstWord w) ≠ [] := List.isEmpty_eq_false_iff.mp hemp
        by_contra h0
        have hz : decodeNatB (sndWord (fstWord w)) = 0 := by omega
        have heq := eq_of_isCanonNatB_decode_eq hcm (isCanonNatB_encodeNatB 0)
          (hz.trans (decodeNatB_encodeNatB 0).symm)
        exact hne (by simpa [encodeNatB] using heq)
      have hd_neg : decodeIntB (fstWord w) < 0 := by
        dsimp only [decodeIntB]
        rw [ht1]
        have ht1' : ([true] == [true]) = true := rfl
        simp only [ht1', ↓reduceIte]
        omega
      omega

/-- Exact cross-multiplication equality test `eqRatB a b` (`n_a * d_b = n_b * d_a`). -/
def eqRatB (a b : BWord) : Bool :=
  mulIntB (fstWord a) (pairWord [false] (sndWord b)) ==
    mulIntB (fstWord b) (pairWord [false] (sndWord a))

/-- `eqRatB` lifts through `CorePolyTimeFn`. -/
theorem core_eqRatB_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [eqRatB (fa x) (fb x)]) :=
  (core_eq
    (core_mulIntB_of (core_fst_of ha) (core_pair (core_const [false]) (core_snd_of hb)))
    (core_mulIntB_of (core_fst_of hb) (core_pair (core_const [false]) (core_snd_of ha)))).of_eq
    fun _ => rfl

/-- `eqRatB a b = true` iff `decodeRatB a = decodeRatB b` on canonical inputs. -/
theorem eqRatB_iff {a b : BWord} (ha : isCanonRatB a = true) (hb : isCanonRatB b = true) :
    eqRatB a b = true ↔ decodeRatB a = decodeRatB b := by
  dsimp only [eqRatB]
  rw [beq_iff_eq, mulIntB_eq, mulIntB_eq]
  have hda : decodeIntB (pairWord [false] (sndWord a)) = (decodeNatB (sndWord a) : Int) := by
    simp [decodeIntB, fstWord_pairWord, sndWord_pairWord]
  have hdb : decodeIntB (pairWord [false] (sndWord b)) = (decodeNatB (sndWord b) : Int) := by
    simp [decodeIntB, fstWord_pairWord, sndWord_pairWord]
  rw [hda, hdb]
  have hpa : (0 : ℚ) < (decodeNatB (sndWord a) : ℚ) := by
    exact_mod_cast decodeRatB_den_pos ha
  have hpb : (0 : ℚ) < (decodeNatB (sndWord b) : ℚ) := by
    exact_mod_cast decodeRatB_den_pos hb
  constructor
  · intro he
    have hz := encodeIntB_inj he
    dsimp only [decodeRatB]
    rw [div_eq_div_iff (ne_of_gt hpa) (ne_of_gt hpb)]
    exact_mod_cast hz
  · intro he
    dsimp only [decodeRatB] at he
    rw [div_eq_div_iff (ne_of_gt hpa) (ne_of_gt hpb)] at he
    have hz : decodeIntB (fstWord a) * (decodeNatB (sndWord b) : Int) =
        decodeIntB (fstWord b) * (decodeNatB (sndWord a) : Int) := by
      exact_mod_cast he
    rw [hz]

/-- Negation on binary rational words. -/
def negRatB (a : BWord) : BWord :=
  pairWord (negIntB (fstWord a)) (sndWord a)

/-- `negRatB` lifts through `CorePolyTimeFn`. -/
theorem core_negRatB_of {fa : BWord → BWord} (ha : CorePolyTimeFn fa) :
    CorePolyTimeFn (fun x => negRatB (fa x)) :=
  core_pair (core_negIntB_of (core_fst_of ha)) (core_snd_of ha)

/-- `negRatB` preserves canonicity and negates `decodeRatB`. -/
theorem negRatB_spec {a : BWord} (ha : isCanonRatB a = true) :
    isCanonRatB (negRatB a) = true ∧ decodeRatB (negRatB a) = -decodeRatB a := by
  have hc_num : isCanonIntB (negIntB (fstWord a)) = true := by
    rw [negIntB_eq]; exact (encodeIntB_spec _).1
  dsimp only [isCanonRatB] at ha
  simp only [Bool.and_eq_true] at ha
  refine ⟨?_, ?_⟩
  · dsimp only [isCanonRatB, negRatB]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      hc_num, ha.1.2, ha.2, Bool.and_self]
  · dsimp only [decodeRatB, negRatB]
    rw [fstWord_pairWord, sndWord_pairWord, negIntB_eq, (encodeIntB_spec _).2]
    simp [neg_div]

/-- Multiplication on binary rational words `(n1 * n2, d1 * d2)`. -/
def mulRatB (a b : BWord) : BWord :=
  pairWord (mulIntB (fstWord a) (fstWord b)) (mulNatB (sndWord a) (sndWord b))

/-- `mulRatB` lifts through `CorePolyTimeFn`. -/
theorem core_mulRatB_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => mulRatB (fa x) (fb x)) :=
  core_pair (core_mulIntB_of (core_fst_of ha) (core_fst_of hb))
    (core_mulNatB_of (core_snd_of ha) (core_snd_of hb))

/-- `mulRatB` preserves canonicity and multiplies `decodeRatB`. -/
theorem mulRatB_spec {a b : BWord} (ha : isCanonRatB a = true) (hb : isCanonRatB b = true) :
    isCanonRatB (mulRatB a b) = true ∧ decodeRatB (mulRatB a b) = decodeRatB a * decodeRatB b := by
  have hda := decodeRatB_den_pos ha
  have hdb := decodeRatB_den_pos hb
  have hm := mulNatB_spec (sndWord a) (sndWord b)
  have hne : (mulNatB (sndWord a) (sndWord b)).isEmpty = false := by
    cases he : (mulNatB (sndWord a) (sndWord b)).isEmpty
    · rfl
    · exfalso
      have hnil := List.isEmpty_iff.mp he
      have h0 : decodeNatB (mulNatB (sndWord a) (sndWord b)) = 0 := by rw [hnil]; rfl
      rw [hm.2.1] at h0
      have hp := Nat.mul_pos hda hdb
      omega
  refine ⟨?_, ?_⟩
  · dsimp only [isCanonRatB, mulRatB]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      mulIntB_eq, (encodeIntB_spec _).1, hm.1, hne, Bool.not_false, Bool.and_self]
  · dsimp only [decodeRatB, mulRatB]
    rw [fstWord_pairWord, sndWord_pairWord, mulIntB_eq, (encodeIntB_spec _).2, hm.2.1]
    push_cast
    ring

/-- Addition on binary rational words `(n1 * d2 + n2 * d1, d1 * d2)`.
Putting the second summand `b` (the running accumulator) in the second argument of `mulNatB` and
`mulIntB` keeps bit-length growth strictly additive in `a.length`. -/
def addRatB (a b : BWord) : BWord :=
  let dA := pairWord [false] (sndWord a)
  let dB := pairWord [false] (sndWord b)
  let num := addIntB (mulIntB dA (fstWord b)) (mulIntB (fstWord a) dB)
  let den := mulNatB (sndWord a) (sndWord b)
  pairWord num den

/-- `addRatB` lifts through `CorePolyTimeFn`. -/
theorem core_addRatB_of {fa fb : BWord → BWord}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => addRatB (fa x) (fb x)) := by
  let dA := core_pair (core_const [false]) (core_snd_of ha)
  let dB := core_pair (core_const [false]) (core_snd_of hb)
  let num := core_addIntB_of (core_mulIntB_of dA (core_fst_of hb)) (core_mulIntB_of (core_fst_of ha) dB)
  let den := core_mulNatB_of (core_snd_of ha) (core_snd_of hb)
  exact (core_pair num den).of_eq fun _ => rfl

/-- `addRatB` preserves canonicity and adds `decodeRatB`. -/
theorem addRatB_spec {a b : BWord} (ha : isCanonRatB a = true) (hb : isCanonRatB b = true) :
    isCanonRatB (addRatB a b) = true ∧ decodeRatB (addRatB a b) = decodeRatB a + decodeRatB b := by
  have hda := decodeRatB_den_pos ha
  have hdb := decodeRatB_den_pos hb
  have hm := mulNatB_spec (sndWord a) (sndWord b)
  have hne : (mulNatB (sndWord a) (sndWord b)).isEmpty = false := by
    cases he : (mulNatB (sndWord a) (sndWord b)).isEmpty
    · rfl
    · exfalso
      have hnil := List.isEmpty_iff.mp he
      have h0 : decodeNatB (mulNatB (sndWord a) (sndWord b)) = 0 := by rw [hnil]; rfl
      rw [hm.2.1] at h0
      have hp := Nat.mul_pos hda hdb
      omega
  refine ⟨?_, ?_⟩
  · dsimp only [isCanonRatB, addRatB]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      addIntB_eq, (encodeIntB_spec _).1, hm.1, hne, Bool.not_false, Bool.and_self]
  · dsimp only [decodeRatB, addRatB]
    rw [fstWord_pairWord, sndWord_pairWord, addIntB_eq, (encodeIntB_spec _).2,
      mulIntB_eq, mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2, hm.2.1]
    have hda_int : decodeIntB (pairWord [false] (sndWord a)) = (decodeNatB (sndWord a) : Int) := by
      simp [decodeIntB, fstWord_pairWord, sndWord_pairWord]
    have hdb_int : decodeIntB (pairWord [false] (sndWord b)) = (decodeNatB (sndWord b) : Int) := by
      simp [decodeIntB, fstWord_pairWord, sndWord_pairWord]
    rw [hda_int, hdb_int]
    have hda_q : (decodeNatB (sndWord a) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hda
    have hdb_q : (decodeNatB (sndWord b) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdb
    push_cast
    rw [div_add_div _ _ hda_q hdb_q]
    ring

private theorem mkIntB_length_le (neg : Bool) (mag : BWord) :
    (mkIntB neg mag).length ≤ mag.length + 3 := by
  dsimp only [mkIntB]
  have ht := (trimZerosW_spec mag).2.2
  split_ifs
  · simp [pairWord_length]
  · rw [pairWord_length, List.length_singleton]; omega

private theorem addIntB_length_le (a b : BWord) :
    (addIntB a b).length ≤ max (sndWord a).length (sndWord b).length + 4 := by
  dsimp only [addIntB]
  split_ifs with hsame hlt
  · have h := (addNatB_spec (sndWord a) (sndWord b)).2.2
    have hm := mkIntB_length_le (fstWord a == [true]) (addNatB (sndWord a) (sndWord b))
    omega
  · have hle : decodeNatB (sndWord a) ≤ decodeNatB (sndWord b) :=
      Nat.le_of_lt ((ltNatB_iff (sndWord a) (sndWord b)).mp hlt)
    have h := (subNatB_spec hle).2.2
    have hm := mkIntB_length_le (fstWord b == [true]) (subNatB (sndWord b) (sndWord a))
    omega
  · have hge : decodeNatB (sndWord b) ≤ decodeNatB (sndWord a) := by
      by_contra hlt_not
      exact hlt ((ltNatB_iff (sndWord a) (sndWord b)).mpr (by omega))
    have h := (subNatB_spec hge).2.2
    have hm := mkIntB_length_le (fstWord a == [true]) (subNatB (sndWord a) (sndWord b))
    omega

private theorem mulIntB_length_le (a b : BWord) :
    (mulIntB a b).length ≤ (sndWord b).length + 2 * (sndWord a).length + 3 := by
  dsimp only [mulIntB]
  have hm := mkIntB_length_le ((fstWord a == [true]) ^^ (fstWord b == [true]))
    (mulNatB (sndWord a) (sndWord b))
  have hl := (mulNatB_spec (sndWord a) (sndWord b)).2.2
  omega

private theorem addRatB_maxLen_le (a b : BWord) :
    max (fstWord (addRatB a b)).length (sndWord (addRatB a b)).length ≤
      max (fstWord b).length (sndWord b).length + 2 * a.length + 13 := by
  dsimp only [addRatB]
  rw [fstWord_pairWord, sndWord_pairWord]
  have hd_le := (mulNatB_spec (sndWord a) (sndWord b)).2.2
  have hfa := fstWord_length_le a
  have hsa := sndWord_length_le a
  have hsfb := sndWord_length_le (fstWord b)
  have hsfa := sndWord_length_le (fstWord a)
  have h1 := mulIntB_length_le (pairWord [false] (sndWord a)) (fstWord b)
  rw [sndWord_pairWord] at h1
  have h2 := mulIntB_length_le (fstWord a) (pairWord [false] (sndWord b))
  rw [sndWord_pairWord] at h2
  have ha := addIntB_length_le (mulIntB (pairWord [false] (sndWord a)) (fstWord b))
    (mulIntB (fstWord a) (pairWord [false] (sndWord b)))
  have hs1 := sndWord_length_le (mulIntB (pairWord [false] (sndWord a)) (fstWord b))
  have hs2 := sndWord_length_le (mulIntB (fstWord a) (pairWord [false] (sndWord b)))
  omega

private theorem mulRatB_length_le (a b : BWord) :
    (mulRatB a b).length ≤ 3 * b.length + 6 * a.length + 8 := by
  dsimp only [mulRatB]
  rw [pairWord_length]
  have h1 := mulIntB_length_le (fstWord a) (fstWord b)
  have h2 := (mulNatB_spec (sndWord a) (sndWord b)).2.2
  have hsfa := fstWord_length_le a
  have hssa := sndWord_length_le a
  have hsfb := fstWord_length_le b
  have hssb := sndWord_length_le b
  have hsfa2 := sndWord_length_le (fstWord a)
  have hsfb2 := sndWord_length_le (fstWord b)
  omega

/-- Bit-length bound for reduced rational `encodeRatB ((c : ℚ) / (d : ℚ))`. -/
theorem encodeRatB_div_nat_length_le (c d : Nat) (hd : 0 < d) :
    (encodeRatB ((c : ℚ) / (d : ℚ))).length ≤ 2 * Nat.log2 c + Nat.log2 d + 12 := by
  set q : ℚ := (c : ℚ) / (d : ℚ)
  have hmul_q : (q.num : ℚ) * (d : ℚ) = (c : ℚ) * (q.den : ℚ) := by
    have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
    have hnd : (q.num : ℚ) / (q.den : ℚ) = (c : ℚ) / (d : ℚ) := Rat.num_div_den q
    field_simp [hqden, hdq] at hnd ⊢
    exact_mod_cast hnd
  have hmul_z : q.num * (d : Int) = (c : Int) * (q.den : Int) := by exact_mod_cast hmul_q
  have hmul_nat : q.num.natAbs * d = c * q.den := by
    have ha := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul] using ha
  have hden_dvd : q.den ∣ d := by
    refine q.reduced.symm.dvd_of_dvd_mul_left ?_
    exact ⟨c, by rw [Nat.mul_comm q.den c]; exact hmul_nat⟩
  have hden_le : q.den ≤ d := Nat.le_of_dvd hd hden_dvd
  have hnum_le : q.num.natAbs ≤ c := by
    cases c with
    | zero =>
        simp only [Nat.zero_mul] at hmul_nat
        have h0 : q.num.natAbs = 0 := by
          rcases Nat.mul_eq_zero.mp hmul_nat with h | h
          · exact h
          · omega
        omega
    | succ c' =>
        have hnum_dvd : q.num.natAbs ∣ c' + 1 := by
          refine q.reduced.dvd_of_dvd_mul_right ?_
          exact ⟨d, by rw [← hmul_nat]⟩
        exact Nat.le_of_dvd (Nat.succ_pos c') hnum_dvd
  have hlog1 : Nat.log2 1 = 0 := by decide
  have hlog_mono : ∀ x y : Nat, x ≤ y → Nat.log2 x ≤ Nat.log2 y := by
    intro x y hxy
    induction y using Nat.strong_induction_on generalizing x with
    | _ y ih =>
        by_cases hy2 : y < 2
        · cases x with
          | zero => simp [Nat.log2]
          | succ x' =>
              cases x' with
              | zero => rw [hlog1]; exact Nat.zero_le _
              | succ x'' => omega
        · cases x with
          | zero => simp [Nat.log2]
          | succ x' =>
              cases x' with
              | zero => rw [hlog1]; exact Nat.zero_le _
              | succ x'' =>
                  have hyl : Nat.log2 y = Nat.log2 (y / 2) + 1 := by
                    rw [Nat.log2_def]; simp [show 2 ≤ y by omega]
                  have hxl : Nat.log2 (x'' + 2) = Nat.log2 ((x'' + 2) / 2) + 1 := by
                    rw [Nat.log2_def]; simp [show 2 ≤ x'' + 2 by omega]
                  rw [hxl, hyl]
                  exact Nat.succ_le_succ (ih (y / 2) (Nat.div_lt_self (by omega) (by decide))
                    ((x'' + 2) / 2) (Nat.div_le_div_right hxy))
  dsimp only [encodeRatB]
  rw [pairWord_length]
  have h1 := encodeIntB_length_le_log2 q.num
  have h2 := encodeNatB_length_le_log2 q.den
  have hl1 := hlog_mono _ _ hnum_le
  have hl2 := hlog_mono _ _ hden_le
  omega


/-! ## Section 2: Multilinear Monomial & Rational Polynomial Word Codecs (`QPolyW`) -/

private theorem isMonoSorted_of_pairwise_lt {n : Nat} :
    ∀ {vs : List (Fin n)}, vs.Pairwise (· < ·) → IsMonoSorted vs = true
  | [], _ => rfl
  | [_], _ => rfl
  | u :: v :: rest, hpw => by
      obtain ⟨hu, hvr⟩ := List.pairwise_cons.mp hpw
      have hlt : u.val < v.val := hu v List.mem_cons_self
      have hrest := isMonoSorted_of_pairwise_lt hvr
      simp [IsMonoSorted, hlt, hrest]

private theorem pairwise_lt_of_isMonoSorted {n : Nat} :
    ∀ {vs : List (Fin n)}, IsMonoSorted vs = true → vs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | u :: v :: rest, hs => by
      dsimp only [IsMonoSorted] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      have hrest := pairwise_lt_of_isMonoSorted hs.2
      refine List.pairwise_cons.mpr ⟨fun w hw => ?_, hrest⟩
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact Fin.mk_lt_mk.mpr hs.1
      · exact lt_trans (Fin.mk_lt_mk.mpr hs.1) ((List.pairwise_cons.mp hrest).1 w hmem)

private theorem mono_vars_eq_filter_finRange {n : Nat} (m : Monomial n) :
    m.vars = (List.finRange n).filter (· ∈ m.vars.toFinset) := by
  refine eq_of_isMonoSorted_mem_iff m.sorted ?_ ?_
  · exact isMonoSorted_of_pairwise_lt ((List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by
      simpa using h).filter _)
  · intro v
    simp [List.mem_filter, List.mem_finRange]

/-- Canonical unary-list encoding of `m : Monomial n` (identical to `encodeF2Mono m.vars.toFinset`). -/
def encodeMonoW {n : Nat} (m : Monomial n) : BWord :=
  encodePairList (m.vars.map fun v => unary v.val)

private theorem encodeMonoW_eq_encodeF2Mono {n : Nat} (m : Monomial n) :
    encodeMonoW m = encodeF2Mono m.vars.toFinset := by
  dsimp only [encodeMonoW, encodeF2Mono]
  congr 1
  exact congrArg (List.map fun v : Fin n => unary v.val) (mono_vars_eq_filter_finRange m)

private theorem encodeMonoW_one (n : Nat) : encodeMonoW (Monomial.one n) = [] := rfl

/-- Every `encodeMonoW m` passes `checkMonoW (unary n)`. -/
theorem checkMonoW_encodeMonoW {n : Nat} (m : Monomial n) :
    checkMonoW (unary n) (encodeMonoW m) = true := by
  rw [encodeMonoW_eq_encodeF2Mono]
  exact checkMonoW_encodeF2Mono _

/-- Length bound for canonical monomial words `encodeMonoW m`. -/
theorem encodeMonoW_length_le {n : Nat} (m : Monomial n) :
    (encodeMonoW m).length ≤ 4 * (n + 1) ^ 2 := by
  rw [encodeMonoW_eq_encodeF2Mono]
  exact encodeF2Mono_length_le _

/-- Decode a canonical monomial word `mW` into `Monomial n`. -/
def decodeMono (n : Nat) (mW : BWord) : Monomial n :=
  ⟨(List.finRange n).filter (· ∈ decodeF2MonoSet n mW),
    isMonoSorted_of_pairwise_lt ((List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by
      simpa using h).filter _)⟩

/-- `decodeMono n` is left inverse to `encodeMonoW`. -/
theorem decodeMono_encodeMonoW {n : Nat} (m : Monomial n) :
    decodeMono n (encodeMonoW m) = m := by
  rw [encodeMonoW_eq_encodeF2Mono]
  apply Monomial.ext_mem
  intro v
  simp [decodeMono, decodeF2MonoSet_encodeF2Mono]

/-- `encodeMonoW` recovers `mW` from `decodeMono n mW` when valid. -/
theorem encodeMonoW_decodeMono {n : Nat} {mW : BWord}
    (hm : checkMonoW (unary n) mW = true) :
    encodeMonoW (decodeMono n mW) = mW := by
  rw [encodeMonoW_eq_encodeF2Mono]
  have hmem : (decodeMono n mW).vars.toFinset = decodeF2MonoSet n mW := by
    ext v; simp [decodeMono]
  rw [hmem]
  exact (checkMonoW_eq_encodeF2Mono hm).symm

/-- Idempotent sorted multilinear monomial multiplication `mulMonoW m1W m2W`. -/
def mulMonoW (m1W m2W : BWord) : BWord :=
  pairListStateFoldl (fun vW st _ => insertVarMonoW vW st) m1W m2W []

private theorem core_mulMonoW_of {f1 f2 : BWord → BWord}
    (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2) :
    CorePolyTimeFn (fun x => mulMonoW (f1 x) (f2 x)) := by
  let itemStep : BWord → BWord → BWord → BWord := fun vW st _ => insertVarMonoW vW st
  have hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_insertVarMonoW_of core_fst (core_fst_of core_snd)
  obtain ⟨C1, D1, hC1⟩ := core_out_len_bound h1
  obtain ⟨C2, D2, hC2⟩ := core_out_len_bound h2
  let D := max D1 D2
  let C := 2 * C1 + C2 + 2
  have hfold := core_pairListStateFoldl h1 h2 hstep
    (fun u st remLen => st.length + 2 * remLen ≤ (f2 u).length + 2 * (f1 u).length)
    C D
    (fun _ => by omega)
    (fun u st remLen _ hP => by
      have h1_pow : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
      have ha : (f1 u).length ≤ C1 * (u.length + 1) ^ D :=
        le_trans (hC1 u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left D1 D2)))
      have hb : (f2 u).length ≤ C2 * (u.length + 1) ^ D :=
        le_trans (hC2 u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right D1 D2)))
      have hc : C * (u.length + 1) ^ D =
          2 * C1 * (u.length + 1) ^ D + C2 * (u.length + 1) ^ D + 2 * (u.length + 1) ^ D := by
        dsimp only [C]; simp only [Nat.add_mul, Nat.mul_assoc]
      have h2a : 2 * (f1 u).length ≤ 2 * C1 * (u.length + 1) ^ D := by
        calc 2 * (f1 u).length ≤ 2 * (C1 * (u.length + 1) ^ D) := Nat.mul_le_mul_left 2 ha
          _ = 2 * C1 * (u.length + 1) ^ D := (Nat.mul_assoc 2 _ _).symm
      omega)
    (fun u item st remLen remNext hlt _ hP => by
      dsimp only [itemStep]
      have hi := insertVarMonoW_length_le item st
      omega)
  exact hfold.of_eq fun _ => rfl

private theorem insertVarMonoW_encodeMonoW {n : Nat} (v : Fin n) (m : Monomial n) :
    insertVarMonoW (unary v.val) (encodeMonoW m) = encodeMonoW (m.mul (Monomial.var v)) := by
  rw [encodeMonoW_eq_encodeF2Mono, insertVarMonoW_encodeF2Mono, encodeMonoW_eq_encodeF2Mono]
  congr 1
  ext w
  simp [Monomial.mem_mul, Monomial.var, or_comm]

private theorem mulMonoW_spec {n : Nat} {m1W m2W : BWord}
    (h1 : checkMonoW (unary n) m1W = true) (h2 : checkMonoW (unary n) m2W = true) :
    checkMonoW (unary n) (mulMonoW m1W m2W) = true ∧
      decodeMono n (mulMonoW m1W m2W) = (decodeMono n m1W).mul (decodeMono n m2W) := by
  obtain ⟨S1, rfl⟩ := (checkMonoW_iff n m1W).mp h1
  obtain ⟨S2, rfl⟩ := (checkMonoW_iff n m2W).mp h2
  have hgen : ∀ (vs : List (Fin n)) (T : Finset (Fin n)),
      (vs.map fun v => unary v.val).foldl (fun st vW => insertVarMonoW vW st) (encodeF2Mono T) =
        encodeF2Mono (vs.toFinset ∪ T) := by
    intro vs
    induction vs with
    | nil => intro T; simp
    | cons v rest ih =>
        intro T
        simp only [List.map_cons, List.foldl_cons, insertVarMonoW_encodeF2Mono, ih]
        congr 1; ext w; simp [or_comm, or_left_comm, or_assoc]
  have hmul_eq : mulMonoW (encodeF2Mono S1) (encodeF2Mono S2) = encodeF2Mono (S1 ∪ S2) := by
    dsimp only [mulMonoW]
    conv_lhs => arg 2; dsimp only [encodeF2Mono]
    rw [pairListStateFoldl_encode, hgen]
    congr 1; ext w; simp
  rw [hmul_eq]
  refine ⟨checkMonoW_encodeF2Mono _, ?_⟩
  apply Monomial.ext_mem
  intro w
  simp [decodeMono, decodeF2MonoSet_encodeF2Mono, Monomial.mem_mul]

/-- Check that `tw` is a valid `(monoW, ratW)` term over variable count `nW = unary n`. -/
def checkQTermW (tw nW : BWord) : Bool :=
  (unpairWord tw).isSome && checkMonoW nW (fstWord tw) && isCanonRatB (sndWord tw)

private theorem core_checkQTermW_of {ft fn : BWord → BWord}
    (ht : CorePolyTimeFn ft) (hn : CorePolyTimeFn fn) :
    CorePolyTimeFn (fun x => [checkQTermW (ft x) (fn x)]) :=
  (core_andW (core_andW (core_unpair_isSome_of ht) (core_checkMonoW hn (core_fst_of ht)))
    (core_isCanonRatB_of (core_snd_of ht))).of_eq fun _ => rfl

/-- Check that `qW` is a valid pair-list of `(monoW, ratW)` terms over `nW = unary n`. -/
def checkQPolyW (nW qW : BWord) : Bool :=
  pairListAllW checkQTermW qW nW

/-- `checkQPolyW` lifts through `CorePolyTimeFn`. -/
theorem core_checkQPolyW_of {fn fq : BWord → BWord}
    (hn : CorePolyTimeFn fn) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x => [checkQPolyW (fn x) (fq x)]) :=
  core_pairListAllW_of hq hn (core_checkQTermW_of core_fst core_snd)

/-- Characterization of valid `QPolyW` encodings. -/
theorem checkQPolyW_iff {n : Nat} {qW : BWord} :
    checkQPolyW (unary n) qW = true ↔
      ∃ ts : List BWord, qW = encodePairList ts ∧
        ∀ tw ∈ ts, (unpairWord tw).isSome = true ∧
          checkMonoW (unary n) (fstWord tw) = true ∧ isCanonRatB (sndWord tw) = true := by
  dsimp only [checkQPolyW]
  constructor
  · intro h
    dsimp only [pairListAllW] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp h.1
    have henc := decodePairList_sound hts
    rw [henc] at h
    have hall := h.2
    have hpa : pairListAllW checkQTermW (encodePairList ts) (unary n) = true := by
      dsimp only [pairListAllW]
      rw [decodePairList_encode]
      simp [hall]
    rw [pairListAllW_encode, List.all_eq_true] at hpa
    refine ⟨ts, henc, fun tw htw => ?_⟩
    have htw' := hpa tw htw
    dsimp only [checkQTermW] at htw'
    simp only [Bool.and_eq_true] at htw'
    exact ⟨htw'.1.1, htw'.1.2, htw'.2⟩
  · rintro ⟨ts, rfl, hts⟩
    rw [pairListAllW_encode, List.all_eq_true]
    intro tw htw
    obtain ⟨h1, h2, h3⟩ := hts tw htw
    simp [checkQTermW, h1, h2, h3]

/-- Decode a valid rational polynomial word `qW` into `QMLPoly n`. -/
def decodeQPoly (n : Nat) (qW : BWord) : QMLPoly n :=
  ⟨((decodePairList qW).getD []).map fun tw => (decodeMono n (fstWord tw), decodeRatB (sndWord tw))⟩

/-- Decoding a pair-list polynomial word maps `pairWord` terms directly. -/
theorem decodeQPoly_encodePairList (n : Nat) (ts : List BWord) :
    decodeQPoly n (encodePairList ts) =
      ⟨ts.map fun tw => (decodeMono n (fstWord tw), decodeRatB (sndWord tw))⟩ := by
  simp [decodeQPoly]

/-- Concatenating valid `QPolyW` pair-lists adds decoded `QMLPoly`s. -/
theorem decodeQPoly_concat (n : Nat) (xs ys : List BWord) :
    decodeQPoly n (pairListConcatW (encodePairList xs) (encodePairList ys)) =
      (decodeQPoly n (encodePairList xs)).add (decodeQPoly n (encodePairList ys)) := by
  rw [pairListConcatW_encode, decodeQPoly_encodePairList, decodeQPoly_encodePairList,
    decodeQPoly_encodePairList, List.map_append]
  rfl

/-- Decoded term count is at most polynomial word bit-length. -/
theorem decodeQPoly_terms_length_le (n : Nat) (qW : BWord) :
    (decodeQPoly n qW).terms.length ≤ qW.length := by
  dsimp only [decodeQPoly]
  rcases hd : decodePairList qW with _ | ts
  · simp [hd]
  · have henc := decodePairList_sound hd
    have hle := length_le_encodePairList ts
    rw [← henc] at hle
    simp only [hd, Option.getD_some, List.length_map]
    exact hle

/-- Canonical encoding of `p : QMLPoly n` as a `QPolyW` pair-list. -/
def encodeQPoly {n : Nat} (p : QMLPoly n) : BWord :=
  encodePairList (p.terms.map fun mc => pairWord (encodeMonoW mc.1) (encodeRatB mc.2))

/-- Every `encodeQPoly p` passes `checkQPolyW (unary n)`. -/
theorem checkQPolyW_encodeQPoly {n : Nat} (p : QMLPoly n) :
    checkQPolyW (unary n) (encodeQPoly p) = true := by
  refine checkQPolyW_iff.mpr ⟨_, rfl, fun tw htw => ?_⟩
  obtain ⟨mc, _, rfl⟩ := List.mem_map.mp htw
  simp [unpairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    checkMonoW_encodeMonoW, isCanonRatB_encodeRatB]

/-- `decodeQPoly n` is left inverse to `encodeQPoly`. -/
theorem decodeQPoly_encodeQPoly {n : Nat} (p : QMLPoly n) :
    decodeQPoly n (encodeQPoly p) = p := by
  dsimp only [encodeQPoly, decodeQPoly]
  rw [decodePairList_encode, Option.getD_some, List.map_map]
  cases p with
  | mk ts =>
      congr 1
      have hcomp :
          ((fun tw => (decodeMono n (fstWord tw), decodeRatB (sndWord tw))) ∘
            fun mc : Monomial n × ℚ => pairWord (encodeMonoW mc.1) (encodeRatB mc.2)) = id := by
        funext mc
        simp [fstWord_pairWord, sndWord_pairWord, decodeMono_encodeMonoW, decodeRatB_encodeRatB]
      rw [hcomp, List.map_id]

/-- Sum the rational coefficients of all terms in `qW` whose monomial matches `tgtMW`. -/
def sumAtMonoW (tgtMW qW : BWord) : BWord :=
  pairListStateFoldl
    (fun tw st tgt => if fstWord tw == tgt then addRatB (sndWord tw) st else st)
    qW (encodeRatB 0) tgtMW

private theorem core_sumAtMonoW_of {ftgt fq : BWord → BWord}
    (htgt : CorePolyTimeFn ftgt) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x => sumAtMonoW (ftgt x) (fq x)) := by
  let itemStep : BWord → BWord → BWord → BWord :=
    fun tw st tgt => if fstWord tw == tgt then addRatB (sndWord tw) st else st
  have hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_tw := core_fst
    let p_st := core_fst_of core_snd
    let p_tgt := core_snd_of core_snd
    exact (core_ite (core_eq (core_fst_of p_tw) p_tgt)
      (core_addRatB_of (core_snd_of p_tw) p_st) p_st).of_eq fun p => by
      dsimp only [itemStep, p_tw, p_st, p_tgt]
      cases (fstWord (fstWord p) == sndWord (sndWord p)) <;> rfl
  obtain ⟨Cq, Dq, hCq⟩ := core_out_len_bound hq
  let K0 := (encodeRatB 0).length
  have hfold := core_pairListStateFoldl hq (core_const (encodeRatB 0))
    (itemStep := fun tw st u => itemStep tw st (ftgt u))
    ((core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp htgt (core_snd_of core_snd))))).of_eq fun p => by
        simp [fstWord_pairWord, sndWord_pairWord])
    (fun u st remLen =>
      (unpairWord st).isSome = true ∧
      max (fstWord st).length (sndWord st).length + 14 * remLen ≤ K0 + 14 * (fq u).length)
    (3 * (K0 + 14 * Cq) + 1) Dq
    (fun u => ⟨by simp [encodeRatB, unpairWord_pairWord], by
      have hf1 := fstWord_length_le (encodeRatB 0)
      have hs1 := sndWord_length_le (encodeRatB 0)
      dsimp only [K0]
      omega⟩)
    (fun u st remLen _ ⟨hu, hpot⟩ => by
      have hst_eq := sa_pairWord_fst_snd_eq hu
      have h1 : 1 ≤ (u.length + 1) ^ Dq := Nat.pow_pos (Nat.succ_pos _)
      have hq_le := hCq u
      have hK_le : K0 ≤ K0 * (u.length + 1) ^ Dq := Nat.le_mul_of_pos_right _ h1
      have hm_le : max (fstWord st).length (sndWord st).length ≤
          K0 * (u.length + 1) ^ Dq + 14 * (Cq * (u.length + 1) ^ Dq) := by omega
      have hp : st.length ≤ 2 * (fstWord st).length + (sndWord st).length + 1 := by
        conv_lhs => rw [← hst_eq]
        rw [pairWord_length]
      have hc : (3 * (K0 + 14 * Cq) + 1) * (u.length + 1) ^ Dq =
          3 * (K0 * (u.length + 1) ^ Dq) + 3 * 14 * (Cq * (u.length + 1) ^ Dq) +
            (u.length + 1) ^ Dq := by ring
      omega)
    (fun u tw st remLen remNext hlt _ ⟨hu, hpot⟩ => by
      dsimp only [itemStep]
      split_ifs
      · refine ⟨by simp [addRatB, unpairWord_pairWord], ?_⟩
        have hadd := addRatB_maxLen_le (sndWord tw) st
        have hsw := sndWord_length_le tw
        have hdiff : 2 * tw.length + 1 ≤ remLen - remNext := by omega
        omega
      · exact ⟨hu, by omega⟩)
  exact hfold.of_eq fun u => pairListStateFoldl_congr fun _ _ => rfl

private theorem sumAtMonoW_spec {n : Nat} {tgtMW : BWord} {ts : List BWord}
    (htgt : checkMonoW (unary n) tgtMW = true)
    (hts : ∀ tw ∈ ts, (unpairWord tw).isSome = true ∧
      checkMonoW (unary n) (fstWord tw) = true ∧ isCanonRatB (sndWord tw) = true) :
    isCanonRatB (sumAtMonoW tgtMW (encodePairList ts)) = true ∧
      decodeRatB (sumAtMonoW tgtMW (encodePairList ts)) =
        (decodeQPoly n (encodePairList ts)).coeff (decodeMono n tgtMW) := by
  dsimp only [sumAtMonoW]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (xs : List BWord) (acc : BWord),
      (∀ tw ∈ xs, (unpairWord tw).isSome = true ∧
        checkMonoW (unary n) (fstWord tw) = true ∧ isCanonRatB (sndWord tw) = true) →
      isCanonRatB acc = true →
      let res := xs.foldl
        (fun st tw => if fstWord tw == tgtMW then addRatB (sndWord tw) st else st) acc
      isCanonRatB res = true ∧
        decodeRatB res =
          decodeRatB acc + ratSum (xs.map fun tw => (decodeMono n (fstWord tw), decodeRatB (sndWord tw)))
            (fun mc => if mc.1 = decodeMono n tgtMW then mc.2 else 0) := by
    intro xs
    induction xs with
    | nil =>
        intro acc _ hacc
        simp [ratSum, hacc]
    | cons tw rest ih =>
        intro acc hxs hacc
        have htw := hxs tw List.mem_cons_self
        have hrest : ∀ y ∈ rest, (unpairWord y).isSome = true ∧
            checkMonoW (unary n) (fstWord y) = true ∧ isCanonRatB (sndWord y) = true :=
          fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        simp only [List.foldl_cons, List.map_cons, ratSum_cons]
        have heq_iff : fstWord tw = tgtMW ↔ decodeMono n (fstWord tw) = decodeMono n tgtMW := by
          constructor
          · intro h; rw [h]
          · intro h
            have h1 := encodeMonoW_decodeMono htw.2.1
            have h2 := encodeMonoW_decodeMono htgt
            rw [← h1, ← h2, h]
        by_cases hm : fstWord tw = tgtMW
        · have hm_d := heq_iff.mp hm
          simp only [hm, beq_self_eq_true, ↓reduceIte, hm_d]
          obtain ⟨hadd_c, hadd_d⟩ := addRatB_spec htw.2.2 hacc
          obtain ⟨hrc, hrd⟩ := ih (addRatB (sndWord tw) acc) hrest hadd_c
          refine ⟨hrc, ?_⟩
          rw [hrd, hadd_d]
          ring
        · have hm_d : decodeMono n (fstWord tw) ≠ decodeMono n tgtMW := fun h => hm (heq_iff.mpr h)
          have hmf : (fstWord tw == tgtMW) = false := beq_false_of_ne hm
          simp only [hmf, Bool.false_eq_true, ↓reduceIte, hm_d]
          obtain ⟨hrc, hrd⟩ := ih acc hrest hacc
          refine ⟨hrc, ?_⟩
          rw [hrd, zero_add]
  obtain ⟨hc, hd⟩ := hgen ts (encodeRatB 0) hts (isCanonRatB_encodeRatB 0)
  rw [decodeRatB_encodeRatB, zero_add] at hd
  rw [decodeQPoly_encodePairList]
  exact ⟨hc, hd⟩

/-- Coefficient-wise equality test `qPolyEqW pW qW` on valid `QPolyW` words. -/
def qPolyEqW (pW qW : BWord) : Bool :=
  pairListAllW
    (fun tw pq => eqRatB (sumAtMonoW (fstWord tw) (fstWord pq)) (sumAtMonoW (fstWord tw) (sndWord pq)))
    (pairListConcatW pW qW) (pairWord pW qW)

/-- `qPolyEqW` lifts through `CorePolyTimeFn`. -/
theorem core_qPolyEqW_of {fp fq : BWord → BWord}
    (hp : CorePolyTimeFn fp) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x => [qPolyEqW (fp x) (fq x)]) :=
  core_pairListAllW_of (core_pairListConcatW_of hp hq) (core_pair hp hq)
    (core_eqRatB_of
      (core_sumAtMonoW_of (core_fst_of core_fst) (core_fst_of core_snd))
      (core_sumAtMonoW_of (core_fst_of core_fst) (core_snd_of core_snd)))

/-- `qPolyEqW` characterizes `QMLPoly.Equiv` on valid `QPolyW` words. -/
theorem qPolyEqW_iff {n : Nat} {pW qW : BWord}
    (hp : checkQPolyW (unary n) pW = true) (hq : checkQPolyW (unary n) qW = true) :
    qPolyEqW pW qW = true ↔ (decodeQPoly n pW).Equiv (decodeQPoly n qW) := by
  obtain ⟨ps, rfl, hps⟩ := checkQPolyW_iff.mp hp
  obtain ⟨qs, rfl, hqs⟩ := checkQPolyW_iff.mp hq
  dsimp only [qPolyEqW]
  rw [pairListConcatW_encode, pairListAllW_encode, List.all_eq_true]
  have hpqs : ∀ tw ∈ ps ++ qs, (unpairWord tw).isSome = true ∧
      checkMonoW (unary n) (fstWord tw) = true ∧ isCanonRatB (sndWord tw) = true := by
    intro tw htw
    rcases List.mem_append.mp htw with hm | hm
    · exact hps tw hm
    · exact hqs tw hm
  constructor
  · intro h m
    by_cases hm_mem : ∃ tw ∈ ps ++ qs, decodeMono n (fstWord tw) = m
    · rcases hm_mem with ⟨tw, htw, rfl⟩
      have htw_ok := hpqs tw htw
      have heq_w := h tw htw
      simp only [fstWord_pairWord, sndWord_pairWord] at heq_w
      have sp := sumAtMonoW_spec htw_ok.2.1 hps
      have sq := sumAtMonoW_spec htw_ok.2.1 hqs
      rw [eqRatB_iff sp.1 sq.1, sp.2, sq.2] at heq_w
      exact heq_w
    · have hp0 : (decodeQPoly n (encodePairList ps)).coeff m = 0 := by
        apply QMLPoly.coeff_eq_zero_of_not_mem
        intro mc hmc
        rw [decodeQPoly_encodePairList] at hmc
        obtain ⟨tw, htw, rfl⟩ := List.mem_map.mp hmc
        exact fun heq => hm_mem ⟨tw, List.mem_append_left qs htw, heq⟩
      have hq0 : (decodeQPoly n (encodePairList qs)).coeff m = 0 := by
        apply QMLPoly.coeff_eq_zero_of_not_mem
        intro mc hmc
        rw [decodeQPoly_encodePairList] at hmc
        obtain ⟨tw, htw, rfl⟩ := List.mem_map.mp hmc
        exact fun heq => hm_mem ⟨tw, List.mem_append_right ps htw, heq⟩
      exact hp0.trans hq0.symm
  · intro heqv tw htw
    have htw_ok := hpqs tw htw
    simp only [fstWord_pairWord, sndWord_pairWord]
    have sp := sumAtMonoW_spec htw_ok.2.1 hps
    have sq := sumAtMonoW_spec htw_ok.2.1 hqs
    rw [eqRatB_iff sp.1 sq.1, sp.2, sq.2]
    exact heqv _

/-- Constant rational polynomial word `constQPolyW rW` representing `c · 1`. -/
def constQPolyW (rW : BWord) : BWord :=
  encodePairList [pairWord [] rW]

/-- `constQPolyW` lifts through `CorePolyTimeFn`. -/
theorem core_constQPolyW_of {fr : BWord → BWord} (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => constQPolyW (fr x)) :=
  core_pair (core_pair (core_const []) hr) (core_const [])

/-- Spec of `constQPolyW`: preserves validity and decodes to `QMLPoly.const`. -/
theorem constQPolyW_spec {n : Nat} {rW : BWord} (hr : isCanonRatB rW = true) :
    checkQPolyW (unary n) (constQPolyW rW) = true ∧
      (decodeQPoly n (constQPolyW rW)).Equiv (QMLPoly.const n (decodeRatB rW)) := by
  dsimp only [constQPolyW]
  have hc : checkQPolyW (unary n) (encodePairList [pairWord [] rW]) = true := by
    refine checkQPolyW_iff.mpr ⟨[pairWord [] rW], rfl, fun tw htw => ?_⟩
    rcases List.mem_singleton.mp htw with rfl
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord, hr,
      and_true, true_and]
    exact checkMonoW_encodeMonoW (Monomial.one n)
  refine ⟨hc, ?_⟩
  intro m
  rw [decodeQPoly_encodePairList]
  simp only [List.map_cons, List.map_nil, fstWord_pairWord, sndWord_pairWord]
  have hm1 : decodeMono n [] = Monomial.one n := decodeMono_encodeMonoW (Monomial.one n)
  rw [hm1, QMLPoly.coeff_const]
  dsimp only [QMLPoly.coeff]
  rw [ratSum_cons, ratSum_nil, add_zero]
  by_cases hmeq : Monomial.one n = m
  · subst hmeq; simp
  · have hne' : m ≠ Monomial.one n := fun e => hmeq e.symm
    simp [hmeq, hne']

/-- Scale a `QPolyW` word by rational `cW`. -/
def scaleQPolyW (cW qW : BWord) : BWord :=
  pairListMap2W (fun tw c => pairWord (fstWord tw) (mulRatB c (sndWord tw))) qW cW

/-- `scaleQPolyW` lifts through `CorePolyTimeFn`. -/
theorem core_scaleQPolyW_of {fc fq : BWord → BWord}
    (hc : CorePolyTimeFn fc) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x => scaleQPolyW (fc x) (fq x)) :=
  core_pairListMap2W_of hq hc
    (core_pair (core_fst_of core_fst) (core_mulRatB_of core_snd (core_snd_of core_fst)))

/-- Spec of `scaleQPolyW`: preserves validity and scales `decodeQPoly`. -/
theorem scaleQPolyW_spec {n : Nat} {cW qW : BWord}
    (hc : isCanonRatB cW = true) (hq : checkQPolyW (unary n) qW = true) :
    checkQPolyW (unary n) (scaleQPolyW cW qW) = true ∧
      (decodeQPoly n (scaleQPolyW cW qW)).Equiv
        ((decodeQPoly n qW).scale (decodeRatB cW)) := by
  obtain ⟨ts, rfl, hts⟩ := checkQPolyW_iff.mp hq
  dsimp only [scaleQPolyW]
  rw [pairListMap2W_encode]
  have hchk : checkQPolyW (unary n)
      (encodePairList (ts.map fun tw => pairWord (fstWord tw) (mulRatB cW (sndWord tw)))) = true := by
    refine checkQPolyW_iff.mpr ⟨_, rfl, fun tw' htw' => ?_⟩
    obtain ⟨tw, htw, rfl⟩ := List.mem_map.mp htw'
    have hok := hts tw htw
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      hok.2.1, true_and]
    exact (mulRatB_spec hc hok.2.2).1
  refine ⟨hchk, ?_⟩
  intro m
  rw [decodeQPoly_encodePairList, QMLPoly.coeff_scale, decodeQPoly_encodePairList]
  dsimp only [QMLPoly.coeff]
  clear hq hchk
  induction ts with
  | nil => simp [ratSum_nil]
  | cons tw rest ih =>
      have htw := hts tw List.mem_cons_self
      have ih' := ih (fun y hy => hts y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, fstWord_pairWord, sndWord_pairWord, ratSum_cons] at ih' ⊢
      rw [ih', (mulRatB_spec hc htw.2.2).2]
      by_cases hm : decodeMono n (fstWord tw) = m <;> simp [hm, mul_add]

/-- Multiply a `QPolyW` word by variable `vW = unary v.val`. -/
def mulVarQPolyW (vW qW : BWord) : BWord :=
  pairListMap2W (fun tw v => pairWord (insertVarMonoW v (fstWord tw)) (sndWord tw)) qW vW

/-- `mulVarQPolyW` lifts through `CorePolyTimeFn`. -/
theorem core_mulVarQPolyW_of {fv fq : BWord → BWord}
    (hv : CorePolyTimeFn fv) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x => mulVarQPolyW (fv x) (fq x)) :=
  core_pairListMap2W_of hq hv
    (core_pair (core_insertVarMonoW_of core_snd (core_fst_of core_fst)) (core_snd_of core_fst))

/-- Spec of `mulVarQPolyW`: preserves validity and multiplies by `QMLPoly.var v`. -/
theorem mulVarQPolyW_spec {n : Nat} (v : Fin n) {qW : BWord}
    (hq : checkQPolyW (unary n) qW = true) :
    checkQPolyW (unary n) (mulVarQPolyW (unary v.val) qW) = true ∧
      (decodeQPoly n (mulVarQPolyW (unary v.val) qW)).Equiv
        ((QMLPoly.var v).mul (decodeQPoly n qW)) := by
  obtain ⟨ts, rfl, hts⟩ := checkQPolyW_iff.mp hq
  dsimp only [mulVarQPolyW]
  rw [pairListMap2W_encode]
  have hchk : checkQPolyW (unary n)
      (encodePairList (ts.map fun tw =>
        pairWord (insertVarMonoW (unary v.val) (fstWord tw)) (sndWord tw))) = true := by
    refine checkQPolyW_iff.mpr ⟨_, rfl, fun tw' htw' => ?_⟩
    obtain ⟨tw, htw, rfl⟩ := List.mem_map.mp htw'
    have hok := hts tw htw
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      hok.2.2, and_true, true_and]
    obtain ⟨S, hS⟩ := (checkMonoW_iff n (fstWord tw)).mp hok.2.1
    rw [hS, insertVarMonoW_encodeF2Mono]
    exact checkMonoW_encodeF2Mono _
  refine ⟨hchk, ?_⟩
  intro m
  rw [decodeQPoly_encodePairList, decodeQPoly_encodePairList]
  have hv_mul : ∀ p : QMLPoly n, ((QMLPoly.var v).mul p).terms =
      p.terms.map (fun mc => ((Monomial.var v).mul mc.1, mc.2)) := fun p => by
    simp [QMLPoly.mul, QMLPoly.var]
  have hdec_ins : ∀ tw ∈ ts,
      decodeMono n (insertVarMonoW (unary v.val) (fstWord tw)) =
        (Monomial.var v).mul (decodeMono n (fstWord tw)) := fun tw htw => by
    have hm_ok := (hts tw htw).2.1
    conv_lhs => rw [← encodeMonoW_decodeMono hm_ok, insertVarMonoW_encodeMonoW, decodeMono_encodeMonoW]
    exact Monomial.mul_comm _ _
  dsimp only [QMLPoly.coeff]
  rw [hv_mul]
  dsimp only [QMLPoly.terms]
  congr 1
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro tw htw
  simp only [Function.comp_def, fstWord_pairWord, sndWord_pairWord, hdec_ins tw htw]

/-- Multiply a `QPolyW` word by literal word `litW = encodeLitW l`. -/
def mulLitQPolyW (litW qW : BWord) : BWord :=
  if fstWord litW == [true] then
    mulVarQPolyW (sndWord litW) qW
  else
    pairListConcatW qW (scaleQPolyW (encodeRatB (-1)) (mulVarQPolyW (sndWord litW) qW))

/-- `mulLitQPolyW` lifts through `CorePolyTimeFn`. -/
theorem core_mulLitQPolyW_of {flit fq : BWord → BWord}
    (hlit : CorePolyTimeFn flit) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x => mulLitQPolyW (flit x) (fq x)) := by
  let p_mv := core_mulVarQPolyW_of (core_snd_of hlit) hq
  exact (core_ite (core_eq (core_fst_of hlit) (core_const [true]))
    p_mv (core_pairListConcatW_of hq (core_scaleQPolyW_of (core_const (encodeRatB (-1))) p_mv))).of_eq
    fun x => by
      dsimp only [mulLitQPolyW, p_mv]
      cases (fstWord (flit x) == [true]) <;> rfl

/-- Spec of `mulLitQPolyW`: preserves validity and multiplies by `QMLPoly.ofLit l`. -/
theorem mulLitQPolyW_spec {n : Nat} (l : Lit n) {qW : BWord}
    (hq : checkQPolyW (unary n) qW = true) :
    checkQPolyW (unary n) (mulLitQPolyW (encodeLitW l) qW) = true ∧
      (decodeQPoly n (mulLitQPolyW (encodeLitW l) qW)).Equiv
        ((QMLPoly.ofLit l).mul (decodeQPoly n qW)) := by
  have hvar := mulVarQPolyW_spec l.var hq
  have hlit_eq : QMLPoly.ofLit l =
      if l.sign then QMLPoly.var l.var else (QMLPoly.one n).add ((QMLPoly.var l.var).scale (-1)) := by
    rcases l with ⟨v, (_ | _)⟩
    · simp [QMLPoly.ofLit, litPoly, QMLPoly.ofMLPoly, QMLPoly.add, QMLPoly.one, QMLPoly.var,
        QMLPoly.scale]
    · simp [QMLPoly.ofLit, litPoly, QMLPoly.ofMLPoly, QMLPoly.var, MLPoly.var]
  dsimp only [mulLitQPolyW, encodeLitW]
  rw [fstWord_pairWord, sndWord_pairWord]
  cases hs : l.sign
  · simp only [Bool.false_eq_true, beq_iff_eq, List.cons.injEq, and_true, ↓reduceIte]
    have hsc := scaleQPolyW_spec (isCanonRatB_encodeRatB (-1)) hvar.1
    obtain ⟨ts1, hts1, h1⟩ := checkQPolyW_iff.mp hq
    obtain ⟨ts2, hts2, h2⟩ := checkQPolyW_iff.mp hsc.1
    refine ⟨?_, ?_⟩
    · rw [hts2, hts1, pairListConcatW_encode]
      refine checkQPolyW_iff.mpr ⟨ts1 ++ ts2, rfl, fun tw htw => ?_⟩
      rcases List.mem_append.mp htw with hm | hm
      · exact h1 tw hm
      · exact h2 tw hm
    · intro m
      rw [hts2, hts1, decodeQPoly_concat, ← hts1, ← hts2, QMLPoly.coeff_add, hsc.2 m,
        QMLPoly.coeff_scale, decodeRatB_encodeRatB, hvar.2 m]
      have hl_ev : QMLPoly.ofLit l = (QMLPoly.one n).add ((QMLPoly.var l.var).scale (-1)) := by
        simpa [hs] using hlit_eq
      rw [hl_ev, (QMLPoly.add_mul_equiv _ _ _ m), QMLPoly.coeff_add,
        QMLPoly.one_mul_equiv _ m, (QMLPoly.scale_mul_equiv _ _ _ m), QMLPoly.coeff_scale]
  · simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨hvar.1, ?_⟩
    have hl_ev : QMLPoly.ofLit l = QMLPoly.var l.var := by simpa [hs] using hlit_eq
    rw [hl_ev]
    exact hvar.2

/-- Product of two `QPolyW` words `mulQPolyW pW qW`. -/
def mulQPolyW (pW qW : BWord) : BWord :=
  pairListFlatMapW
    (fun tw1 q =>
      pairListMap2W
        (fun tw2 tw1' => pairWord (mulMonoW (fstWord tw1') (fstWord tw2))
          (mulRatB (sndWord tw1') (sndWord tw2)))
        q tw1)
    pW qW

/-- `mulQPolyW` lifts through `CorePolyTimeFn`. -/
theorem core_mulQPolyW_of {fp fq : BWord → BWord}
    (hp : CorePolyTimeFn fp) (hq : CorePolyTimeFn fq) :
    CorePolyTimeFn (fun x => mulQPolyW (fp x) (fq x)) := by
  have hinner : CorePolyTimeFn (fun p =>
      pairListMap2W
        (fun tw2 tw1' => pairWord (mulMonoW (fstWord tw1') (fstWord tw2))
          (mulRatB (sndWord tw1') (sndWord tw2)))
        (sndWord p) (fstWord p)) :=
    core_pairListMap2W_of core_snd core_fst
      (core_pair (core_mulMonoW_of (core_fst_of core_snd) (core_fst_of core_fst))
        (core_mulRatB_of (core_snd_of core_snd) (core_snd_of core_fst)))
  exact sa_core_pairListFlatMapW_any hp hq hinner

/-- Spec of `mulQPolyW`: preserves validity and multiplies decoded `QMLPoly`s. -/
theorem mulQPolyW_spec {n : Nat} {pW qW : BWord}
    (hp : checkQPolyW (unary n) pW = true) (hq : checkQPolyW (unary n) qW = true) :
    checkQPolyW (unary n) (mulQPolyW pW qW) = true ∧
      (decodeQPoly n (mulQPolyW pW qW)).Equiv ((decodeQPoly n pW).mul (decodeQPoly n qW)) := by
  obtain ⟨ps, rfl, hps⟩ := checkQPolyW_iff.mp hp
  obtain ⟨qs, rfl, hqs⟩ := checkQPolyW_iff.mp hq
  let rowList : BWord → List BWord := fun tw1 =>
    qs.map fun tw2 => pairWord (mulMonoW (fstWord tw1) (fstWord tw2))
      (mulRatB (sndWord tw1) (sndWord tw2))
  dsimp only [mulQPolyW]
  have hrow_eq : ∀ tw1 : BWord,
      pairListMap2W
        (fun tw2 tw1' => pairWord (mulMonoW (fstWord tw1') (fstWord tw2))
          (mulRatB (sndWord tw1') (sndWord tw2)))
        (encodePairList qs) tw1 = encodePairList (rowList tw1) := fun tw1 => by
    rw [pairListMap2W_encode]
  rw [sa_pairListFlatMapW_encode_at _ rowList ps (encodePairList qs) hrow_eq]
  have hchk : checkQPolyW (unary n) (encodePairList (ps.flatMap rowList)) = true := by
    refine checkQPolyW_iff.mpr ⟨_, rfl, fun tw htw => ?_⟩
    obtain ⟨tw1, htw1, htw_r⟩ := List.mem_flatMap.mp htw
    obtain ⟨tw2, htw2, rfl⟩ := List.mem_map.mp htw_r
    have h1 := hps tw1 htw1
    have h2 := hqs tw2 htw2
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      (mulMonoW_spec h1.2.1 h2.2.1).1, (mulRatB_spec h1.2.2 h2.2.2).1, and_self]
  refine ⟨hchk, ?_⟩
  intro m
  rw [decodeQPoly_encodePairList, decodeQPoly_encodePairList, decodeQPoly_encodePairList]
  dsimp only [QMLPoly.coeff, QMLPoly.mul]
  clear hp hq hchk hrow_eq
  induction ps with
  | nil => simp [ratSum_nil]
  | cons tw1 rest ih =>
      have h1 := hps tw1 List.mem_cons_self
      have ih' := ih (fun y hy => hps y (List.mem_cons_of_mem _ hy))
      simp only [List.flatMap_cons, List.map_append, ratSum_append, List.map_cons,
        List.map_map] at ih' ⊢
      rw [ih']
      congr 1
      dsimp only [rowList]
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro tw2 htw2
      have h2 := hqs tw2 htw2
      simp only [Function.comp_def, fstWord_pairWord, sndWord_pairWord,
        (mulMonoW_spec h1.2.1 h2.2.1).2, (mulRatB_spec h1.2.2 h2.2.2).2]

private def litQPolyTermsW (ltW : BWord) : BWord :=
  if fstWord ltW == [true] then
    encodePairList [pairWord (encodePairList [sndWord ltW]) (encodeRatB 1)]
  else
    encodePairList
      [pairWord [] (encodeRatB 1),
       pairWord (encodePairList [sndWord ltW]) (encodeRatB (-1))]

private theorem core_litQPolyTermsW_of {fl : BWord → BWord} (hl : CorePolyTimeFn fl) :
    CorePolyTimeFn (fun x => litQPolyTermsW (fl x)) := by
  let vList := core_pair (core_snd_of hl) (core_const [])
  let posW := core_pair (core_pair vList (core_const (encodeRatB 1))) (core_const [])
  let negW := core_pair (core_pair (core_const []) (core_const (encodeRatB 1)))
    (core_pair (core_pair vList (core_const (encodeRatB (-1)))) (core_const []))
  exact (core_ite (core_eq (core_fst_of hl) (core_const [true])) posW negW).of_eq fun x => by
    dsimp only [litQPolyTermsW, posW, negW, vList, encodePairList]
    cases (fstWord (fl x) == [true]) <;> rfl

/-- Build the linear clause polynomial word `QMLPoly.ofClause c` from raw clause word `clW`. -/
def clauseQPolyW (clW : BWord) : BWord :=
  pairListConcatW
    (pairListFlatMapW (fun ltW _ => litQPolyTermsW ltW) clW [])
    (encodePairList [pairWord [] (encodeRatB (-1))])

/-- `clauseQPolyW` lifts through `CorePolyTimeFn`. -/
theorem core_clauseQPolyW_of {fc : BWord → BWord} (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => clauseQPolyW (fc x)) :=
  core_pairListConcatW_of
    (sa_core_pairListFlatMapW_any hc (core_const []) (core_litQPolyTermsW_of core_fst))
    (core_const (encodePairList [pairWord [] (encodeRatB (-1))]))

/-- Spec of `clauseQPolyW`: preserves validity and decodes to `QMLPoly.ofClause c`. -/
theorem clauseQPolyW_spec {n : Nat} (c : Clause n) :
    checkQPolyW (unary n) (clauseQPolyW (encodeClauseW c)) = true ∧
      (decodeQPoly n (clauseQPolyW (encodeClauseW c))).Equiv (QMLPoly.ofClause c) := by
  let litTermList : BWord → List BWord := fun ltW =>
    if fstWord ltW == [true] then
      [pairWord (encodePairList [sndWord ltW]) (encodeRatB 1)]
    else
      [pairWord [] (encodeRatB 1),
       pairWord (encodePairList [sndWord ltW]) (encodeRatB (-1))]
  have hlt_eq : ∀ ltW (_u : BWord), litQPolyTermsW ltW = encodePairList (litTermList ltW) :=
    fun ltW _ => by
    dsimp only [litQPolyTermsW, litTermList]
    cases (fstWord ltW == [true]) <;> rfl
  have hfm : pairListFlatMapW (fun ltW _ => litQPolyTermsW ltW) (encodeClauseW c) [] =
      encodePairList ((c.map encodeLitW).flatMap litTermList) := by
    dsimp only [encodeClauseW]
    exact pairListFlatMapW_encode _ (fun ltW _ => litTermList ltW) hlt_eq _ _
  have hconcat : clauseQPolyW (encodeClauseW c) =
      encodePairList ((c.map encodeLitW).flatMap litTermList ++ [pairWord [] (encodeRatB (-1))]) := by
    dsimp only [clauseQPolyW]
    rw [hfm, pairListConcatW_encode]
  have hchk : checkQPolyW (unary n) (clauseQPolyW (encodeClauseW c)) = true := by
    rw [hconcat]
    refine checkQPolyW_iff.mpr ⟨_, rfl, fun tw htw => ?_⟩
    rcases List.mem_append.mp htw with hm | hm
    · obtain ⟨ltW, hlt, htw_m⟩ := List.mem_flatMap.mp hm
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hlt
      have hm_v : checkMonoW (unary n) (encodePairList [unary l.var.val]) = true := by
        simpa [encodeMonoW, Monomial.var] using checkMonoW_encodeMonoW (Monomial.var l.var)
      have hm_one : checkMonoW (unary n) [] = true := checkMonoW_encodeMonoW (Monomial.one n)
      dsimp only [litTermList, encodeLitW] at htw_m
      rw [fstWord_pairWord, sndWord_pairWord] at htw_m
      cases hs : l.sign
      · rw [hs] at htw_m
        simp only [Bool.false_eq_true, beq_iff_eq, List.cons.injEq, and_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at htw_m
        rcases htw_m with rfl | rfl
        · simp [unpairWord_pairWord, fstWord_pairWord, sndWord_pairWord, hm_one, isCanonRatB_encodeRatB]
        · simp [unpairWord_pairWord, fstWord_pairWord, sndWord_pairWord, hm_v, isCanonRatB_encodeRatB]
      · rw [hs] at htw_m
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at htw_m
        rw [htw_m]
        simp [unpairWord_pairWord, fstWord_pairWord, sndWord_pairWord, hm_v, isCanonRatB_encodeRatB]
    · rcases List.mem_singleton.mp hm with rfl
      have hm_one : checkMonoW (unary n) [] = true := checkMonoW_encodeMonoW (Monomial.one n)
      simp [unpairWord_pairWord, fstWord_pairWord, sndWord_pairWord, hm_one, isCanonRatB_encodeRatB]
  refine ⟨hchk, ?_⟩
  have hdec_fm : (decodeQPoly n (encodePairList ((c.map encodeLitW).flatMap litTermList))).Equiv
      (QMLPoly.ofMLPoly (c.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n))) := by
    intro m
    rw [decodeQPoly_encodePairList, QMLPoly.coeff_ofMLPoly]
    clear hchk hconcat hfm hlt_eq
    induction c with
    | nil => simp [QMLPoly.coeff, ratSum_nil, MLPoly.coeff_zero]
    | cons l rest ih =>
        have hlt_enc : litTermList (encodeLitW l) =
            if l.sign then [pairWord (encodePairList [unary l.var.val]) (encodeRatB 1)]
            else [pairWord [] (encodeRatB 1),
              pairWord (encodePairList [unary l.var.val]) (encodeRatB (-1))] := by
          dsimp only [litTermList, encodeLitW]
          rw [fstWord_pairWord, sndWord_pairWord]
          cases l.sign <;> rfl
        have hlt_coeff :
            (QMLPoly.mk ((litTermList (encodeLitW l)).map fun tw =>
              (decodeMono n (fstWord tw), decodeRatB (sndWord tw)))).coeff m =
            ((litPoly l).coeff m : ℚ) := by
          rw [hlt_enc]
          have hm1 : decodeMono n [] = Monomial.one n := decodeMono_encodeMonoW (Monomial.one n)
          have hmv : decodeMono n (encodePairList [unary l.var.val]) = Monomial.var l.var := by
            simpa [encodeMonoW, Monomial.var] using decodeMono_encodeMonoW (Monomial.var l.var)
          have hne_mv : Monomial.one n ≠ Monomial.var l.var := fun h => by
            have hl := congrArg (fun x : Monomial n => x.vars.length) h
            simp [Monomial.one, Monomial.var] at hl
          cases hs : l.sign
          · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
              fstWord_pairWord, sndWord_pairWord, hm1, hmv, decodeRatB_encodeRatB]
            dsimp only [QMLPoly.coeff, litPoly]
            simp only [hs, Bool.false_eq_true, ↓reduceIte, ratSum_cons, ratSum_nil, add_zero,
              MLPoly.coeff, intSum_cons, intSum_nil, Int.add_zero]
            by_cases h1 : Monomial.one n = m <;> by_cases h2 : Monomial.var l.var = m
            · exact False.elim (hne_mv (h1.trans h2.symm))
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
          · simp only [↓reduceIte, List.map_cons, List.map_nil,
              fstWord_pairWord, sndWord_pairWord, hmv, decodeRatB_encodeRatB]
            dsimp only [QMLPoly.coeff, litPoly, MLPoly.var]
            simp only [hs, ↓reduceIte, ratSum_cons, ratSum_nil, add_zero,
              MLPoly.coeff, intSum_cons, intSum_nil, Int.add_zero]
            by_cases h2 : Monomial.var l.var = m <;> simp [h2]
        simp only [List.map_cons, List.flatMap_cons, List.map_append, QMLPoly.coeff] at ih ⊢
        rw [ratSum_append]
        have ih' : ratSum
            (((rest.map encodeLitW).flatMap litTermList).map fun tw =>
              (decodeMono n (fstWord tw), decodeRatB (sndWord tw)))
            (fun mc => if mc.1 = m then mc.2 else 0) =
            ((rest.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).coeff m : ℚ) := ih
        rw [ih']
        have hlt_coeff' : ratSum
            ((litTermList (encodeLitW l)).map fun tw =>
              (decodeMono n (fstWord tw), decodeRatB (sndWord tw)))
            (fun mc => if mc.1 = m then mc.2 else 0) = ((litPoly l).coeff m : ℚ) := hlt_coeff
        rw [hlt_coeff', List.foldr_cons, MLPoly.coeff_add, Int.cast_add]
  intro m
  rw [hconcat, decodeQPoly_encodePairList]
  dsimp only [QMLPoly.ofClause, clausePoly]
  rw [QMLPoly.coeff_ofMLPoly, MLPoly.compress_equiv _ m, MLPoly.coeff_add, MLPoly.coeff_const,
    Int.cast_add]
  have hf_m := hdec_fm m
  rw [decodeQPoly_encodePairList, QMLPoly.coeff_ofMLPoly] at hf_m
  simp only [List.map_append, List.map_cons, List.map_nil, fstWord_pairWord, sndWord_pairWord,
    decodeRatB_encodeRatB, QMLPoly.coeff] at hf_m ⊢
  rw [ratSum_append, hf_m, ratSum_cons, ratSum_nil, add_zero]
  have hm1 : decodeMono n [] = Monomial.one n := decodeMono_encodeMonoW (Monomial.one n)
  rw [hm1]
  by_cases hmeq : Monomial.one n = m
  · subst hmeq; simp
  · have hne' : m ≠ Monomial.one n := fun e => hmeq e.symm
    simp [hmeq, hne']

end PNP.BinaryRatPolyWordCore
