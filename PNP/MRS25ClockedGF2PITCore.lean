/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MRS25WhiteBoxAndClockedPITCore
import PNP.HeytingFPBinaryBridge
import PNP.BinarySATToCanonicalCNF
import PNP.BinaryRatPolyWordCore
import PNP.ClockedPratt75PrimalityRepair

/-!
# `Type 0` Clocked `CorePolyTimeFn` / `BMPolyTimeFn` GF(2) Nonassociative PIT (`MRS25`)

This module lifts the deterministic `poly(n, s, d)` white-box PIT algorithm of
`PNP.MRS25WhiteBoxAndClockedPITCore` (`Theorem 3`, `Claim 14`, `[MRS25-E2]`) over `ZMod 2`
onto a genuine `Type 0` clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `InBM_P` / `BMDecidableInP`
Boolean decider (`mrs25GF2PITLang`), eliminating any non-computable `Fin W → ZMod 2` closure gap:

1. **Self-Delimiting Circuit Codec (`encodeGF2Gate`, `encodeGF2PITInst`):**
   Represents `ZMod 2` scalars (`gf2ToBool`) and unary wire/degree indices (`List.replicate k true`)
   inside nested `pairWord` / `encodePairList` binary words.
2. **Bitwise `CorePolyTimeFn` White-Box Echelon Engine (`mrs25GF2PITLang`):**
   Implements `evalConstsGF2W`, `evalLeafGateVecGF2W`, `[MRS25-E2]`-guarded
   `evalProdGateVecGF2W`, `reduceVecGF2W`, `insertRowOrderedW`, capacity-bounded
   `insertBasisVecGF2W`, nested degree/product folds, and `layersBuildW` purely in the `15`-op
   `CorePolyTimeFn` fragment (`mrs25GF2PITLang_corePolyTimeFn`), compiling automatically to
   `BMPolyTimeFn`, `PolyTimeFn`, `ClockedAlternationCore.InBM_P`, and `BMDecidableInP`.
3. **Exact Soundness & Completeness (`mrs25GF2PITLang_correct`):**
   Proves `mrs25GF2PITLang (encodeGF2PITInst n d C) = true ↔ C.evalComm = (0, 0)` for every
   well-formed `C : NonAssocArithCircuit (ZMod 2) n` with `C.evalComm.HasDegreeLe d`.
-/

set_option autoImplicit false

namespace PNP.MRS25ClockedGF2PITCore

open PNP.FLOS20NonAssocHankelRankCore
open PNP.MRS25NonAssocAlgebraCore
open PNP.MRS25HomogenizationCore
open PNP.RazShpilkaDeterministicNCPIT
open PNP.MRS25WhiteBoxAndClockedPITCore
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord pairWord unpairWord pairWord_length
   fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le PolyTimeFn)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn BMPolyTimeFn BMDecidableInP
   core_id core_const core_consBit core_headBit core_tailW core_isNil
   core_fst core_snd core_comp core_pair core_append core_eq core_ite
   core_loopBits_bounded corePolyTimeFn_iff_bmPolyTimeFn CorePolyTimeFn.toPolyTimeFn)
open PNP.ClockedAlternationCore
  (InBM_P bmEvaluate_eq_evaluate bmEvaluate_mono_fuel)
open PNP.DAGResolutionWordCore
  (encodePairList decodePairList decodePairList_encode)
open PNP.BinarySATToCanonicalCNF
  (pairListStateFoldl pairListStateFoldl_encode core_pairListStateFoldl pairListStateFoldl_congr
   pairListReverseW pairListReverseW_encode pairListReverseW_length_le core_pairListReverseW_of
   pairListConcatW pairListConcatW_encode pairListConcatW_length_le core_pairListConcatW_of
   core_out_len_bound)
open PNP.BinaryRatPolyWordCore
  (sa_pairWord_fst_snd_eq pairListAllW pairListAllW_encode core_pairListAllW_of)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of
   core_headBool_of core_notW core_orW core_xorW core_out_bound core_revW_of)
open PNP.ClockedPratt75PrimalityRepair
  (core_andW core_pred_comp inBM_P_of_corePolyTimeFn dropPrefixU dropPrefixU_eq_drop
   core_dropPrefixU_of core_lenLe_of)

/-- Canonical `Bool` encoding of a `ZMod 2` scalar (`0 ↦ false`, `1 ↦ true`). -/
def gf2ToBool (c : ZMod 2) : Bool :=
  decide (c = 1)

private lemma gf2ToBool_zero : gf2ToBool 0 = false := by decide

private lemma gf2ToBool_one : gf2ToBool 1 = true := by decide

private lemma gf2ToBool_add (a b : ZMod 2) :
    gf2ToBool (a + b) = xor (gf2ToBool a) (gf2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma gf2ToBool_mul (a b : ZMod 2) :
    gf2ToBool (a * b) = (gf2ToBool a && gf2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma gf2ToBool_eq_false_iff (c : ZMod 2) :
    gf2ToBool c = false ↔ c = 0 := by
  rcases zmod2_cases c with rfl | rfl <;> decide

/-- Self-delimiting binary encoding of a single `NonAssocGate (ZMod 2) n` using unary wire indices. -/
def encodeGF2Gate {n : Nat} : NonAssocGate (ZMod 2) n → Word
  | .const c => pairWord [] [gf2ToBool c]
  | .var i => pairWord [false] (List.replicate i.val true)
  | .linComb c₁ a c₂ b =>
      pairWord [true, false]
        (pairWord [gf2ToBool c₁]
          (pairWord (List.replicate a true)
            (pairWord [gf2ToBool c₂] (List.replicate b true))))
  | .mul a b => pairWord [true, true] (pairWord (List.replicate a true) (List.replicate b true))

/-- Self-delimiting binary encoding of a complete `GF(2)` nonassociative PIT instance `(n, d, C)`. -/
def encodeGF2PITInst (n d : Nat) (C : NonAssocArithCircuit (ZMod 2) n) : Word :=
  pairWord (List.replicate n true)
    (pairWord (List.replicate d true)
      (pairWord (List.replicate C.out true)
        (encodePairList (C.gates.map encodeGF2Gate))))

private lemma core_iteBoolW {P : Word → Bool} {t e : Word → Word}
    (hP : CorePolyTimeFn (fun x => [P x])) (ht : CorePolyTimeFn t) (he : CorePolyTimeFn e) :
    CorePolyTimeFn (fun x => if P x then t x else e x) :=
  (core_ite hP ht he).of_eq fun x => by cases P x <;> rfl

private lemma core_boolIte {P : Word → Bool} {t e : Word → Bool}
    (hP : CorePolyTimeFn (fun x => [P x]))
    (ht : CorePolyTimeFn (fun x => [t x]))
    (he : CorePolyTimeFn (fun x => [e x])) :
    CorePolyTimeFn (fun x => [if P x then t x else e x]) :=
  (core_iteBoolW hP ht he).of_eq fun x => by cases P x <;> rfl

private lemma gf2_pair_len_le_self {z : Word} (hz : z ≠ []) :
    2 * (fstWord z).length + (sndWord z).length + 1 ≤ z.length := by
  cases hu : unpairWord z with
  | none =>
      simp only [fstWord, sndWord, hu, Option.getD_none, List.length_nil]
      cases z with
      | nil => exact absurd rfl hz
      | cons _ _ => simp
  | some _ =>
      have hp : z = pairWord (fstWord z) (sndWord z) :=
        (sa_pairWord_fst_snd_eq (by rw [hu]; rfl)).symm
      conv_rhs => rw [hp, pairWord_length]

private lemma gf2_pairListLinearFoldl {xsFn initFn : Word → Word}
    {itemStep : Word → Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn
      (fun p => itemStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (A B D : Nat)
    (hlen : ∀ u item st,
      (itemStep item st u).length ≤ st.length + A * item.length + B * (u.length + 1) ^ D) :
    CorePolyTimeFn (fun u => pairListStateFoldl itemStep (xsFn u) (initFn u) u) := by
  obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound hxs
  obtain ⟨Ci, Di, hCi⟩ := core_out_len_bound hinit
  let kB := max Di (D + Dx)
  let cB := Ci + (2 * A + B) * Cx
  let W : Word → Nat := fun u => 2 * A + B * (u.length + 1) ^ D
  refine core_pairListStateFoldl hxs hinit hstep
    (fun u st remLen => st.length + W u * remLen ≤ (initFn u).length + W u * (xsFn u).length)
    cB kB (fun _ => le_refl _)
    (fun u st remLen _ hP => by
      have hi : (initFn u).length ≤ Ci * (u.length + 1) ^ kB :=
        le_trans (hCi u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hx : (xsFn u).length ≤ Cx * (u.length + 1) ^ Dx := hCx u
      have hw : W u * (xsFn u).length ≤ (2 * A + B) * Cx * (u.length + 1) ^ kB := by
        have hWu : W u ≤ (2 * A + B) * (u.length + 1) ^ D := by
          dsimp only [W]
          have hD : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
          rw [Nat.add_mul]; exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hD) (le_refl _)
        have hm := Nat.mul_le_mul hWu hx
        rw [Nat.mul_assoc, Nat.mul_left_comm ((u.length + 1) ^ D) Cx, ← Nat.mul_assoc, ← Nat.pow_add] at hm
        exact le_trans hm (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have hsum : (initFn u).length + W u * (xsFn u).length ≤ cB * (u.length + 1) ^ kB := by
        dsimp only [cB]
        calc (initFn u).length + W u * (xsFn u).length
            ≤ Ci * (u.length + 1) ^ kB + (2 * A + B) * Cx * (u.length + 1) ^ kB :=
                Nat.add_le_add hi hw
          _ = (Ci + (2 * A + B) * Cx) * (u.length + 1) ^ kB := by rw [← Nat.add_mul]
      omega)
    (fun u item st remLen remNext hlt _ hP => by
      have hitem := hlen u item st
      have hdiff1 : 2 * item.length + 1 ≤ remLen - remNext := by omega
      have hdiff2 : W u * remLen = W u * (remLen - remNext) + W u * remNext := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hstepW : A * item.length + B * (u.length + 1) ^ D ≤ W u * (remLen - remNext) := by
        have hm : W u * (2 * item.length + 1) ≤ W u * (remLen - remNext) :=
          Nat.mul_le_mul_left (W u) hdiff1
        have hW1 : W u * (2 * item.length + 1) = W u * (2 * item.length) + W u := by
          rw [Nat.mul_add, Nat.mul_one]
        have hA : A * item.length ≤ W u * (2 * item.length) := by
          have h1 : A * item.length ≤ A * (2 * item.length) := Nat.mul_le_mul_left A (by omega)
          have h2 : A * (2 * item.length) ≤ W u * (2 * item.length) :=
            Nat.mul_le_mul_right (2 * item.length) (by dsimp only [W]; omega)
          exact le_trans h1 h2
        have hB : B * (u.length + 1) ^ D ≤ W u := by dsimp only [W]; omega
        omega
      omega)

/-- Unary-indexed bit lookup on a `Word` (`vec[idx.length]`, defaulting to `false`). -/
def getBitW (idxW vW : Word) : Bool :=
  (dropPrefixU idxW vW).headD false

private lemma core_getBitW_of {fi fv : Word → Word}
    (hi : CorePolyTimeFn fi) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun x => [getBitW (fi x) (fv x)]) :=
  core_headBool_of (core_dropPrefixU_of hi hv)

private lemma getBitW_replicate_eq_list_getD (k : Nat) (l : List Bool) :
    getBitW (List.replicate k true) l = l.getD k false := by
  dsimp only [getBitW]
  rw [dropPrefixU_eq_drop, List.length_replicate]
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
      cases l with
      | nil => rfl
      | cons _ bs =>
          simp only [List.drop_succ_cons, List.getD_cons_succ]
          exact ih bs

private lemma getBitW_replicate_lt (a b : Nat) :
    getBitW (List.replicate a true) (List.replicate b true) = decide (a < b) := by
  rw [getBitW_replicate_eq_list_getD]
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih =>
      cases b with
      | zero => rfl
      | succ b' =>
          simp only [List.replicate_succ, List.getD_cons_succ]
          rw [ih]; exact decide_eq_decide.mpr (by omega)

/-- Build a `false`-filled `Word` matching the number of gates in `gatesW`. -/
def zerosOfGatesW (gatesW : Word) : Word :=
  pairListStateFoldl (fun _ st _ => false :: st) gatesW [] []

private lemma core_zerosOfGatesW_of {fg : Word → Word} (hg : CorePolyTimeFn fg) :
    CorePolyTimeFn (fun x => zerosOfGatesW (fg x)) :=
  (gf2_pairListLinearFoldl (itemStep := fun _ st _ => false :: st) hg (core_const [])
    (core_consBit_of (core_fst_of core_snd) false) 0 1 0
    fun _ _ st => by simp).of_eq fun _ => rfl

private lemma zerosOfGatesW_encode (xs : List Word) :
    zerosOfGatesW (encodePairList xs) = List.replicate xs.length false := by
  dsimp only [zerosOfGatesW]
  rw [pairListStateFoldl_encode]
  suffices h : ∀ (ys : List Word) (k : Nat),
      ys.foldl (fun st _ => false :: st) (List.replicate k false) =
        List.replicate (k + ys.length) false by
    have h0 := h xs 0
    rwa [Nat.zero_add] at h0
  intro ys
  induction ys with
  | nil => intro k; simp
  | cons _ _ ih =>
      intro k
      simp only [List.foldl_cons, List.length_cons, ← List.replicate_succ]
      rw [ih (k + 1)]; congr 1; omega

private lemma xorWordsStep_len_helper :
    ∀ (bits ru rv acc : Word), bits.length = ru.length →
      (sndWord (sndWord (bits.foldl (fun st _ =>
        let ru' := fstWord st
        let rv' := fstWord (sndWord st)
        let acc' := sndWord (sndWord st)
        if ru'.isEmpty then st
        else pairWord ru'.tail (pairWord rv'.tail ((ru'.headD false ^^ rv'.headD false) :: acc')))
        (pairWord ru (pairWord rv acc))))).length = acc.length + ru.length
  | [], [], _, acc, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: bs, x :: ru', rv, acc, h => by
      simp only [List.length_cons] at h
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
      have ih := xorWordsStep_len_helper bs ru' rv.tail ((x ^^ rv.headD false) :: acc) (by omega)
      rw [ih]; simp only [List.length_cons]; omega

/-- Bitwise XOR of two equal-length `Word`s (computing addition over `GF(2)^W`). -/
def xorWordsW (u v : Word) : Word :=
  (sndWord (sndWord (u.foldl (fun st _ =>
    let ru := fstWord st
    let rv := fstWord (sndWord st)
    let acc := sndWord (sndWord st)
    if ru.isEmpty then st
    else pairWord ru.tail (pairWord rv.tail ((ru.headD false ^^ rv.headD false) :: acc)))
    (pairWord u (pairWord v []))))).reverse

private lemma xorWordsW_length (u v : Word) : (xorWordsW u v).length = u.length := by
  dsimp only [xorWordsW]
  rw [List.length_reverse, xorWordsStep_len_helper u u v [] rfl, List.length_nil, Nat.zero_add]

private lemma core_xorWordsW_of {fu fv : Word → Word}
    (hu : CorePolyTimeFn fu) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun x => xorWordsW (fu x) (fv x)) := by
  obtain ⟨Cu, Du, _, hCu⟩ := core_out_bound hu
  obtain ⟨Cv, Dv, _, hCv⟩ := core_out_bound hv
  let step : Bool → Word → Word → Word := fun _ st _ =>
    let ru := fstWord st
    let rv := fstWord (sndWord st)
    let acc := sndWord (sndWord st)
    if ru.isEmpty then st
    else pairWord ru.tail (pairWord rv.tail ((ru.headD false ^^ rv.headD false) :: acc))
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let pst := core_fst_of core_snd
    let pru := core_fst_of pst
    let prv := core_fst_of (core_snd_of pst)
    let pacc := core_snd_of (core_snd_of pst)
    let hbit := core_xorW (core_headBool_of pru) (core_headBool_of prv)
    let pconsW : CorePolyTimeFn (fun p =>
        let r := fstWord (fstWord (sndWord p))
        let v := fstWord (sndWord (fstWord (sndWord p)))
        (r.headD false ^^ v.headD false) :: sndWord (sndWord (fstWord (sndWord p)))) :=
      (core_iteBoolW hbit (core_consBit_of pacc true) (core_consBit_of pacc false)).of_eq fun p => by
        dsimp only [pacc, pru, prv, pst, hbit]
        cases (fstWord (fstWord (sndWord p))).headD false ^^
          (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
    exact (core_iteBoolW (core_isNil_of pru) pst
      (core_pair (core_tailW_of pru) (core_pair (core_tailW_of prv) pconsW))).of_eq fun _ => rfl
  let Din := max Du Dv
  let cB := 2 * Cu + 2 * Cv + 4
  have hfold := core_loopBits_bounded hu
    (core_pair hu (core_pair hv (core_const []))) hstep
    (fun x st => ∃ ru rv acc, st = pairWord ru (pairWord rv acc) ∧
      ru.length + acc.length ≤ (fu x).length ∧ rv.length ≤ (fv x).length)
    cB Din
    (fun x => ⟨fu x, fv x, [], rfl, by simp, le_rfl⟩)
    (fun x _ st ⟨ru, rv, acc, hst, hra, hrv⟩ => by
      subst hst
      have h1 : 1 ≤ (x.length + 1) ^ Din := Nat.pow_pos (Nat.succ_pos _)
      have hfu := le_trans (hCu x) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Du Dv)))
      have hfv := le_trans (hCv x) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right Du Dv)))
      have hbd : (pairWord ru (pairWord rv acc)).length ≤ cB * (x.length + 1) ^ Din := by
        rw [pairWord_length, pairWord_length]
        have hce : cB * (x.length + 1) ^ Din =
            2 * (Cu * (x.length + 1) ^ Din) + 2 * (Cv * (x.length + 1) ^ Din) +
              4 * (x.length + 1) ^ Din := by
          dsimp only [cB]; ring
        linarith
      refine ⟨hbd, ?_⟩
      dsimp only [step]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases ru with
      | nil => exact ⟨[], rv, acc, rfl, hra, hrv⟩
      | cons _ rus =>
          refine ⟨rus, rv.tail, _, rfl, ?_, ?_⟩
          · simp only [List.length_cons] at hra ⊢; omega
          · simp only [List.length_tail]; omega)
  exact (core_revW_of (core_snd_of (core_snd_of hfold))).of_eq fun _ => rfl

private lemma xorWordsW_eq_zipWith :
    ∀ u v : Word, u.length = v.length → xorWordsW u v = List.zipWith xor u v := by
  intro u v huv
  dsimp only [xorWordsW]
  have hgen : ∀ (bits xs ys acc : Word), bits.length = xs.length → xs.length = ys.length →
      (sndWord (sndWord (bits.foldl (fun st _ =>
        let ru := fstWord st
        let rv := fstWord (sndWord st)
        let acc' := sndWord (sndWord st)
        if ru.isEmpty then st
        else pairWord ru.tail (pairWord rv.tail ((ru.headD false ^^ rv.headD false) :: acc')))
        (pairWord xs (pairWord ys acc))))).reverse =
        acc.reverse ++ List.zipWith xor xs ys := by
    intro bits
    induction bits with
    | nil =>
        intro xs ys acc h1 h2
        cases xs with
        | nil => cases ys with
          | nil => simp
          | cons _ _ => simp at h2
        | cons _ _ => simp at h1
    | cons _ bs ih =>
        intro xs ys acc h1 h2
        cases xs with
        | nil => simp at h1
        | cons x xs' =>
            cases ys with
            | nil => simp at h2
            | cons y ys' =>
                simp only [List.length_cons] at h1 h2
                simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
                rw [ih xs' ys' ((x ^^ y) :: acc) (by omega) (by omega)]
                simp [List.zipWith_cons_cons]
  simpa using hgen u u v [] rfl huv

/-- Find the first `true` coordinate in `vW`, returning `true :: List.replicate p true` or `[]`. -/
def findPivotTagW (vW : Word) : Word :=
  sndWord (sndWord (vW.foldl (fun st _ =>
    let rem := fstWord st
    let idxW := fstWord (sndWord st)
    let res := sndWord (sndWord st)
    if res.isEmpty then
      if rem.isEmpty then st
      else if rem.headD false then pairWord [] (pairWord idxW (true :: idxW))
      else pairWord rem.tail (pairWord (true :: idxW) [])
    else st) (pairWord vW (pairWord [] []))))

private lemma core_findPivotTagW_of {fv : Word → Word} (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun x => findPivotTagW (fv x)) := by
  obtain ⟨Cv, Dv, _, hCv⟩ := core_out_bound hv
  let step : Bool → Word → Word → Word := fun _ st _ =>
    let rem := fstWord st
    let idxW := fstWord (sndWord st)
    let res := sndWord (sndWord st)
    if res.isEmpty then
      if rem.isEmpty then st
      else if rem.headD false then pairWord [] (pairWord idxW (true :: idxW))
      else pairWord rem.tail (pairWord (true :: idxW) [])
    else st
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let pst := core_fst_of core_snd
    let prem := core_fst_of pst
    let pidx := core_fst_of (core_snd_of pst)
    let pres := core_snd_of (core_snd_of pst)
    exact (core_iteBoolW (core_isNil_of pres)
      (core_iteBoolW (core_isNil_of prem) pst
        (core_iteBoolW (core_headBool_of prem)
          (core_pair (core_const []) (core_pair pidx (core_consBit_of pidx true)))
          (core_pair (core_tailW_of prem) (core_pair (core_consBit_of pidx true) (core_const [])))))
      pst).of_eq fun _ => rfl
  let cB := 4 * Cv + 5
  have hfold := core_loopBits_bounded hv
    (core_pair hv (core_pair (core_const []) (core_const []))) hstep
    (fun x st => ∃ rem idxW res, st = pairWord rem (pairWord idxW res) ∧
      rem.length + idxW.length ≤ (fv x).length ∧ res.length ≤ (fv x).length + 1)
    cB Dv
    (fun x => ⟨fv x, [], [], rfl, by simp, by simp⟩)
    (fun x _ st ⟨rem, idxW, res, hst, hri, hres⟩ => by
      subst hst
      have h1 : 1 ≤ (x.length + 1) ^ Dv := Nat.pow_pos (Nat.succ_pos _)
      have hfv := hCv x
      have hbd : (pairWord rem (pairWord idxW res)).length ≤ cB * (x.length + 1) ^ Dv := by
        rw [pairWord_length, pairWord_length]
        have hce : cB * (x.length + 1) ^ Dv = 4 * (Cv * (x.length + 1) ^ Dv) + 5 * (x.length + 1) ^ Dv := by
          dsimp only [cB]; ring
        linarith
      refine ⟨hbd, ?_⟩
      dsimp only [step]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases res with
      | cons _ _ => exact ⟨rem, idxW, _, rfl, hri, hres⟩
      | nil =>
          cases rem with
          | nil => exact ⟨[], idxW, [], rfl, hri, hres⟩
          | cons b rem' =>
              cases b
              · exact ⟨rem', true :: idxW, [], rfl, by simp only [List.length_cons] at hri ⊢; omega, hres⟩
              · exact ⟨[], idxW, true :: idxW, rfl,
                  by simp only [List.length_nil, Nat.zero_add]; simp only [List.length_cons] at hri; omega,
                  by simp only [List.length_cons] at hri ⊢; omega⟩)
  exact (core_snd_of (core_snd_of hfold)).of_eq fun _ => rfl

/-- Vector encoding `(Fin W → ZMod 2) ↦ Word` of length `W`. -/
def encodeGF2Vec {W : Nat} (v : Fin W → ZMod 2) : Word :=
  (List.finRange W).map fun j => gf2ToBool (v j)

private lemma encodeGF2Vec_length {W : Nat} (v : Fin W → ZMod 2) :
    (encodeGF2Vec v).length = W := by
  simp [encodeGF2Vec]

private lemma getBitW_encodeGF2Vec {W : Nat} (k : Nat) (v : Fin W → ZMod 2) :
    getBitW (List.replicate k true) (encodeGF2Vec v) = gf2ToBool (vecGetD v k) := by
  rw [getBitW_replicate_eq_list_getD]
  dsimp only [encodeGF2Vec, vecGetD]
  by_cases hk : k < W
  · have hlt : k < (List.finRange W).length := by simp [hk]
    simp only [hk, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt]
    simp
  · simp only [hk, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)]
    exact gf2ToBool_zero.symm

private lemma xorWordsW_encodeGF2Vec {W : Nat} (u v : Fin W → ZMod 2) :
    xorWordsW (encodeGF2Vec u) (encodeGF2Vec v) = encodeGF2Vec (fun j => u j + v j) := by
  rw [xorWordsW_eq_zipWith _ _ (by simp [encodeGF2Vec_length])]
  dsimp only [encodeGF2Vec]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_finRange]
    exact (gf2ToBool_add _ _).symm

private lemma findPivotTagW_encodeGF2Vec {W : Nat} (v : Fin W → ZMod 2) :
    findPivotTagW (encodeGF2Vec v) =
      match findPivot? v with
      | none => []
      | some p => true :: List.replicate p.val true := by
  dsimp only [findPivotTagW]
  have hgen : ∀ (bits : Word) (xs : List Bool) (idx : Nat),
      xs.length ≤ bits.length →
      sndWord (sndWord (bits.foldl (fun st _ =>
        let rem := fstWord st
        let idxW := fstWord (sndWord st)
        let res := sndWord (sndWord st)
        if res.isEmpty then
          if rem.isEmpty then st
          else if rem.headD false then pairWord [] (pairWord idxW (true :: idxW))
          else pairWord rem.tail (pairWord (true :: idxW) [])
        else st) (pairWord xs (pairWord (List.replicate idx true) [])))) =
      match xs.findIdx? (· == true) with
      | none => []
      | some k => true :: List.replicate (idx + k) true := by
    intro bits
    induction bits with
    | nil =>
        intro xs idx hle
        cases xs with
        | nil => simp
        | cons _ _ => simp at hle
    | cons _ bs ih =>
        intro xs idx hle
        cases xs with
        | nil =>
            simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            have hrem_nil : ∀ (ys : Word) (w : Word),
                sndWord (sndWord (ys.foldl (fun st _ =>
                  let rem := fstWord st; let idxW := fstWord (sndWord st); let res := sndWord (sndWord st)
                  if res.isEmpty then
                    if rem.isEmpty then st
                    else if rem.headD false then pairWord [] (pairWord idxW (true :: idxW))
                    else pairWord rem.tail (pairWord (true :: idxW) [])
                  else st) (pairWord [] (pairWord w [])))) = [] := by
              intro ys
              induction ys with
              | nil => intro w; simp
              | cons _ ys' ihy =>
                  intro w
                  simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte]
                  exact ihy w
            simpa using hrem_nil bs (List.replicate idx true)
        | cons b xs' =>
            simp only [List.length_cons] at hle
            simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
            cases b with
            | true =>
                simp only [↓reduceIte]
                have hfreeze : ∀ (ys : Word) (a b c : Word),
                    sndWord (sndWord (ys.foldl (fun st _ =>
                      let rem := fstWord st; let idxW := fstWord (sndWord st); let res := sndWord (sndWord st)
                      if res.isEmpty then
                        if rem.isEmpty then st
                        else if rem.headD false then pairWord [] (pairWord idxW (true :: idxW))
                        else pairWord rem.tail (pairWord (true :: idxW) [])
                      else st) (pairWord a (pairWord b (true :: c))))) = true :: c := by
                  intro ys
                  induction ys with
                  | nil => intro _ _ _; simp
                  | cons _ ys' ihy =>
                      intro a b c
                      simp only [List.foldl_cons, sndWord_pairWord, List.isEmpty_cons,
                        Bool.false_eq_true, ↓reduceIte]
                      exact ihy a b c
                exact hfreeze bs [] (List.replicate idx true) (List.replicate idx true)
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hrep : true :: List.replicate idx true = List.replicate (idx + 1) true :=
                  (List.replicate_succ (a := true) (n := idx)).symm
                rw [hrep, ih xs' (idx + 1) (by omega)]
                simp only [List.findIdx?_cons]
                cases xs'.findIdx? (· == true) with
                | none => rfl
                | some k => simp only [Option.map_some]; congr 2; omega
  have hgen0 := hgen (encodeGF2Vec v) (encodeGF2Vec v) 0 le_rfl
  simp only [List.replicate_zero] at hgen0
  rw [hgen0]
  cases hp : findPivot? v with
  | none =>
      have hv0 : v = vecZero := (findPivot?_eq_none_iff v).mp hp
      have hnone : (encodeGF2Vec v).findIdx? (· == true) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x hx
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        rw [hv0]; simp [gf2ToBool_zero]
      rw [hnone]
  | some p =>
      obtain ⟨hp1, hp0⟩ := findPivot?_eq_some hp
      have hp_true : gf2ToBool (v p) = true := by
        rcases zmod2_cases (v p) with hvp | hvp
        · exact absurd hvp hp1
        · rw [hvp]; exact gf2ToBool_one
      have hidx : (encodeGF2Vec v).findIdx? (· == true) = some p.val := by
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨by simp [encodeGF2Vec, List.length_finRange], by
          simp [encodeGF2Vec, hp_true], fun j hj => by
          have hjw : j < W := lt_trans hj p.isLt
          have hvj : v ⟨j, hjw⟩ = 0 := hp0 ⟨j, hjw⟩ hj
          simp [encodeGF2Vec, hvj, gf2ToBool_zero]⟩
      rw [hidx]; simp

/-- Compute `consts = evalNonAssocConstPart [] C.gates` as `Bool`s directly from `gatesW`. -/
def evalConstsGF2W (gatesW : Word) : Word :=
  pairListStateFoldl (fun item st _ =>
    let tag := fstWord item
    let body := sndWord item
    let bit : Bool :=
      if tag.isEmpty then body.headD false
      else if tag == [false] then false
      else if tag == [true, false] then
        let c₁ := (fstWord body).headD false
        let r₁ := sndWord body
        let r₂ := sndWord r₁
        (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
      else if tag == [true, true] then
        getBitW (fstWord body) st && getBitW (sndWord body) st
      else false
    st ++ [bit]) gatesW [] []

private lemma core_evalConstsGF2W_of {fg : Word → Word} (hg : CorePolyTimeFn fg) :
    CorePolyTimeFn (fun x => evalConstsGF2W (fg x)) := by
  let p_item := core_fst
  let p_st := core_fst_of core_snd
  let p_tag := core_fst_of p_item
  let p_body := core_snd_of p_item
  let p_r1 := core_snd_of p_body
  let p_r2 := core_snd_of p_r1
  let hlin := core_xorW
    (core_andW (core_headBool_of (core_fst_of p_body)) (core_getBitW_of (core_fst_of p_r1) p_st))
    (core_andW (core_headBool_of (core_fst_of p_r2)) (core_getBitW_of (core_snd_of p_r2) p_st))
  let hmul := core_andW (core_getBitW_of (core_fst_of p_body) p_st)
    (core_getBitW_of (core_snd_of p_body) p_st)
  let hbit := core_boolIte (core_isNil_of p_tag) (core_headBool_of p_body)
    (core_boolIte (core_eq p_tag (core_const [false])) (core_const [false])
      (core_boolIte (core_eq p_tag (core_const [true, false])) hlin
        (core_boolIte (core_eq p_tag (core_const [true, true])) hmul (core_const [false]))))
  let stepFn : Word → Word → Word → Word := fun item st _ =>
    let tag := fstWord item; let body := sndWord item
    let bit : Bool :=
      if tag.isEmpty then body.headD false
      else if tag == [false] then false
      else if tag == [true, false] then
        let c₁ := (fstWord body).headD false; let r₁ := sndWord body; let r₂ := sndWord r₁
        (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
      else if tag == [true, true] then
        getBitW (fstWord body) st && getBitW (sndWord body) st
      else false
    st ++ [bit]
  have hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_append p_st hbit).of_eq fun _ => rfl
  exact (gf2_pairListLinearFoldl (itemStep := stepFn) hg (core_const []) hstep 0 1 0
    fun _ _ st => by simp [stepFn]).of_eq fun _ => rfl

private lemma evalConstsGF2W_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n) :
    evalConstsGF2W (encodePairList (C.gates.map encodeGF2Gate)) =
      (evalNonAssocConstPart [] C.gates).map gf2ToBool := by
  dsimp only [evalConstsGF2W]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (gs : List (NonAssocGate (ZMod 2) n)) (acc : List (ZMod 2)),
      (gs.map encodeGF2Gate).foldl (fun st item =>
        let tag := fstWord item; let body := sndWord item
        let bit : Bool :=
          if tag.isEmpty then body.headD false
          else if tag == [false] then false
          else if tag == [true, false] then
            let c₁ := (fstWord body).headD false; let r₁ := sndWord body; let r₂ := sndWord r₁
            (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
          else if tag == [true, true] then
            getBitW (fstWord body) st && getBitW (sndWord body) st
          else false
        st ++ [bit]) (acc.map gf2ToBool) =
      (evalNonAssocConstPart acc gs).map gf2ToBool := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g _ ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, evalNonAssocConstPart]
        cases g with
        | const c =>
            simp only [encodeGF2Gate, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
              ↓reduceIte, List.headD_cons]
            have hm1 : acc.map gf2ToBool ++ [gf2ToBool c] = (acc ++ [c]).map gf2ToBool := by simp
            rw [hm1]; exact ih _
        | var i =>
            simp only [encodeGF2Gate, fstWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            have hm1 : acc.map gf2ToBool ++ [false] = (acc ++ [0]).map gf2ToBool := by
              simp [gf2ToBool_zero]
            rw [hm1]; exact ih _
        | linComb c₁ a c₂ b =>
            simp only [encodeGF2Gate, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, show ([true, false] == [false]) = false from rfl,
              beq_self_eq_true, List.headD_cons]
            rw [getBitW_replicate_eq_list_getD, getBitW_replicate_eq_list_getD]
            have hda : (acc.map gf2ToBool).getD a false = gf2ToBool (acc.getD a 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[a]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hdb : (acc.map gf2ToBool).getD b false = gf2ToBool (acc.getD b 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[b]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            rw [hda, hdb, ← gf2ToBool_mul, ← gf2ToBool_mul, ← gf2ToBool_add]
            have hm1 : acc.map gf2ToBool ++ [gf2ToBool (c₁ * acc.getD a 0 + c₂ * acc.getD b 0)] =
                (acc ++ [c₁ * acc.getD a 0 + c₂ * acc.getD b 0]).map gf2ToBool := by simp
            rw [hm1]; exact ih _
        | mul a b =>
            simp only [encodeGF2Gate, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, show ([true, true] == [false]) = false from rfl,
              show ([true, true] == [true, false]) = false from rfl, beq_self_eq_true]
            rw [getBitW_replicate_eq_list_getD, getBitW_replicate_eq_list_getD]
            have hda : (acc.map gf2ToBool).getD a false = gf2ToBool (acc.getD a 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[a]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hdb : (acc.map gf2ToBool).getD b false = gf2ToBool (acc.getD b 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[b]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            rw [hda, hdb, ← gf2ToBool_mul]
            have hm1 : acc.map gf2ToBool ++ [gf2ToBool (acc.getD a 0 * acc.getD b 0)] =
                (acc ++ [acc.getD a 0 * acc.getD b 0]).map gf2ToBool := by simp
            rw [hm1]; exact ih _
  have hm := hgen C.gates []
  simpa using hm

/-- Bitwise `evalLeafGateVec` over `GF(2)` for `p = pairWord gatesW (pairWord constsW iW)`. -/
def evalLeafGateVecGF2W (p : Word) : Word :=
  pairListStateFoldl (fun item st u =>
    let constsW := fstWord (sndWord u)
    let iW := sndWord (sndWord u)
    let tag := fstWord item
    let body := sndWord item
    let bit : Bool :=
      if tag.isEmpty then false
      else if tag == [false] then body == iW
      else if tag == [true, false] then
        let c₁ := (fstWord body).headD false; let r₁ := sndWord body; let r₂ := sndWord r₁
        (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
      else if tag == [true, true] then
        (getBitW (fstWord body) constsW && getBitW (sndWord body) st) ^^
        (getBitW (sndWord body) constsW && getBitW (fstWord body) st)
      else false
    st ++ [bit]) (fstWord p) [] p

private lemma core_evalLeafGateVecGF2W : CorePolyTimeFn evalLeafGateVecGF2W := by
  let p_item := core_fst
  let p_st := core_fst_of core_snd
  let p_u := core_snd_of core_snd
  let p_consts := core_fst_of (core_snd_of p_u)
  let p_iW := core_snd_of (core_snd_of p_u)
  let p_tag := core_fst_of p_item
  let p_body := core_snd_of p_item
  let p_r1 := core_snd_of p_body
  let p_r2 := core_snd_of p_r1
  let hlin := core_xorW
    (core_andW (core_headBool_of (core_fst_of p_body)) (core_getBitW_of (core_fst_of p_r1) p_st))
    (core_andW (core_headBool_of (core_fst_of p_r2)) (core_getBitW_of (core_snd_of p_r2) p_st))
  let hmul := core_xorW
    (core_andW (core_getBitW_of (core_fst_of p_body) p_consts)
      (core_getBitW_of (core_snd_of p_body) p_st))
    (core_andW (core_getBitW_of (core_snd_of p_body) p_consts)
      (core_getBitW_of (core_fst_of p_body) p_st))
  let hbit :=
    core_boolIte (core_isNil_of p_tag) (core_const [false])
      (core_boolIte (core_eq p_tag (core_const [false])) (core_eq p_body p_iW)
        (core_boolIte (core_eq p_tag (core_const [true, false])) hlin
          (core_boolIte (core_eq p_tag (core_const [true, true])) hmul (core_const [false]))))
  let stepFn : Word → Word → Word → Word := fun item st u =>
    let constsW := fstWord (sndWord u); let iW := sndWord (sndWord u)
    let tag := fstWord item; let body := sndWord item
    let bit : Bool :=
      if tag.isEmpty then false
      else if tag == [false] then body == iW
      else if tag == [true, false] then
        let c₁ := (fstWord body).headD false; let r₁ := sndWord body; let r₂ := sndWord r₁
        (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
      else if tag == [true, true] then
        (getBitW (fstWord body) constsW && getBitW (sndWord body) st) ^^
        (getBitW (sndWord body) constsW && getBitW (fstWord body) st)
      else false
    st ++ [bit]
  have hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_append p_st hbit).of_eq fun _ => rfl
  exact (gf2_pairListLinearFoldl (itemStep := stepFn) core_fst (core_const []) hstep 0 1 0
    fun _ _ st => by simp [stepFn]).of_eq fun _ => rfl

private lemma gf2_evalLeafGateVecGo_len {n : Nat}
    (consts : List (ZMod 2)) (i : Fin n) (vals : List (ZMod 2)) (gs : List (NonAssocGate (ZMod 2) n)) :
    (evalLeafGateVecGo consts i vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalLeafGateVecGo]
  | cons _ _ ih => simp only [evalLeafGateVecGo]; rw [ih]; simp [List.length_cons]; omega

private lemma evalLeafGateVecGF2W_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n)
    (i : Fin n) :
    let consts := evalNonAssocConstPart [] C.gates
    evalLeafGateVecGF2W (pairWord (encodePairList (C.gates.map encodeGF2Gate))
        (pairWord (consts.map gf2ToBool) (List.replicate i.val true))) =
      encodeGF2Vec (evalLeafGateVec C consts i) := by
  intro consts
  dsimp only [evalLeafGateVecGF2W]
  rw [fstWord_pairWord, pairListStateFoldl_encode]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hgen : ∀ (gs : List (NonAssocGate (ZMod 2) n)) (acc : List (ZMod 2)),
      (gs.map encodeGF2Gate).foldl (fun st item =>
        let tag := fstWord item; let body := sndWord item
        let bit : Bool :=
          if tag.isEmpty then false
          else if tag == [false] then body == List.replicate i.val true
          else if tag == [true, false] then
            let c₁ := (fstWord body).headD false; let r₁ := sndWord body; let r₂ := sndWord r₁
            (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
          else if tag == [true, true] then
            (getBitW (fstWord body) (consts.map gf2ToBool) && getBitW (sndWord body) st) ^^
            (getBitW (sndWord body) (consts.map gf2ToBool) && getBitW (fstWord body) st)
          else false
        st ++ [bit]) (acc.map gf2ToBool) =
      (evalLeafGateVecGo consts i acc gs).map gf2ToBool := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g _ ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, evalLeafGateVecGo]
        cases g with
        | const _ =>
            simp only [encodeGF2Gate, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            have hm1 : acc.map gf2ToBool ++ [false] = (acc ++ [0]).map gf2ToBool := by
              simp [gf2ToBool_zero]
            rw [hm1]; exact ih _
        | var j =>
            simp only [encodeGF2Gate, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            have hrep : (List.replicate j.val true == List.replicate i.val true) =
                gf2ToBool (if i = j then (1 : ZMod 2) else 0) := by
              by_cases hij : i = j
              · subst hij; simp [gf2ToBool_one]
              · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
                have hb : (List.replicate j.val true == List.replicate i.val true) = false := by
                  simp [hne]
                simp [hb, hij, gf2ToBool_zero]
            rw [hrep]
            have hm1 : acc.map gf2ToBool ++ [gf2ToBool (if i = j then (1 : ZMod 2) else 0)] =
                (acc ++ [if i = j then (1 : ZMod 2) else 0]).map gf2ToBool := by simp
            rw [hm1]; exact ih _
        | linComb c₁ a c₂ b =>
            simp only [encodeGF2Gate, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, show ([true, false] == [false]) = false from rfl,
              beq_self_eq_true, List.headD_cons]
            rw [getBitW_replicate_eq_list_getD, getBitW_replicate_eq_list_getD]
            have hda : (acc.map gf2ToBool).getD a false = gf2ToBool (acc.getD a 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[a]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hdb : (acc.map gf2ToBool).getD b false = gf2ToBool (acc.getD b 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[b]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            rw [hda, hdb, ← gf2ToBool_mul, ← gf2ToBool_mul, ← gf2ToBool_add]
            have hm1 : acc.map gf2ToBool ++ [gf2ToBool (c₁ * acc.getD a 0 + c₂ * acc.getD b 0)] =
                (acc ++ [c₁ * acc.getD a 0 + c₂ * acc.getD b 0]).map gf2ToBool := by simp
            rw [hm1]; exact ih _
        | mul a b =>
            simp only [encodeGF2Gate, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, show ([true, true] == [false]) = false from rfl,
              show ([true, true] == [true, false]) = false from rfl, beq_self_eq_true]
            rw [getBitW_replicate_eq_list_getD, getBitW_replicate_eq_list_getD,
              getBitW_replicate_eq_list_getD, getBitW_replicate_eq_list_getD]
            have hca : (consts.map gf2ToBool).getD a false = gf2ToBool (consts.getD a 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases consts[a]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hcb : (consts.map gf2ToBool).getD b false = gf2ToBool (consts.getD b 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases consts[b]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hda : (acc.map gf2ToBool).getD a false = gf2ToBool (acc.getD a 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[a]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hdb : (acc.map gf2ToBool).getD b false = gf2ToBool (acc.getD b 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[b]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            rw [hca, hcb, hda, hdb, ← gf2ToBool_mul, ← gf2ToBool_mul, ← gf2ToBool_add]
            have hm1 : acc.map gf2ToBool ++
                [gf2ToBool (consts.getD a 0 * acc.getD b 0 + consts.getD b 0 * acc.getD a 0)] =
                (acc ++ [consts.getD a 0 * acc.getD b 0 + consts.getD b 0 * acc.getD a 0]).map gf2ToBool := by
              simp
            rw [hm1]; exact ih _
  have hm := hgen C.gates []
  simp only [List.map_nil] at hm
  rw [hm]
  dsimp only [encodeGF2Vec, evalLeafGateVec]
  apply List.ext_getElem
  · simp only [gf2_evalLeafGateVecGo_len, List.length_map, List.length_finRange, List.length_nil,
      Nat.zero_add]
    rfl
  · intro j hj1 _
    simp only [List.getElem_map, List.getElem_finRange]
    have hlt : j < (evalLeafGateVecGo consts i [] C.gates).length := by
      simpa only [List.length_map] using hj1
    simp [List.getD_eq_getElem?_getD, hlt]

/-- Bitwise `evalProdGateVec` over `GF(2)` for
`p = pairWord (pairWord gatesW constsW) (pairWord isSameW (pairWord vLW vRW))`. -/
def evalProdGateVecGF2W (p : Word) : Word :=
  pairListStateFoldl (fun item st u =>
    let constsW := sndWord (fstWord u)
    let rest := sndWord u
    let isSame := (fstWord rest).headD false
    let vLW := fstWord (sndWord rest)
    let vRW := sndWord (sndWord rest)
    let tag := fstWord item
    let body := sndWord item
    let bit : Bool :=
      if tag.isEmpty then false
      else if tag == [false] then false
      else if tag == [true, false] then
        let c₁ := (fstWord body).headD false; let r₁ := sndWord body; let r₂ := sndWord r₁
        (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
      else if tag == [true, true] then
        let aW := fstWord body; let bW := sndWord body
        let cross :=
          if isSame then getBitW aW vLW && getBitW bW vLW
          else (getBitW aW vLW && getBitW bW vRW) ^^ (getBitW aW vRW && getBitW bW vLW)
        cross ^^ (getBitW aW st && getBitW bW constsW) ^^ (getBitW aW constsW && getBitW bW st)
      else false
    st ++ [bit]) (fstWord (fstWord p)) [] p

private lemma core_evalProdGateVecGF2W : CorePolyTimeFn evalProdGateVecGF2W := by
  let p_item := core_fst
  let p_st := core_fst_of core_snd
  let p_u := core_snd_of core_snd
  let p_consts := core_snd_of (core_fst_of p_u)
  let p_rest := core_snd_of p_u
  let p_isSame := core_headBool_of (core_fst_of p_rest)
  let p_vL := core_fst_of (core_snd_of p_rest)
  let p_vR := core_snd_of (core_snd_of p_rest)
  let p_tag := core_fst_of p_item
  let p_body := core_snd_of p_item
  let p_aW := core_fst_of p_body
  let p_bW := core_snd_of p_body
  let p_r1 := core_snd_of p_body
  let p_r2 := core_snd_of p_r1
  let hlin := core_xorW
    (core_andW (core_headBool_of (core_fst_of p_body)) (core_getBitW_of (core_fst_of p_r1) p_st))
    (core_andW (core_headBool_of (core_fst_of p_r2)) (core_getBitW_of (core_snd_of p_r2) p_st))
  let hcross := core_boolIte p_isSame
    (core_andW (core_getBitW_of p_aW p_vL) (core_getBitW_of p_bW p_vL))
    (core_xorW
      (core_andW (core_getBitW_of p_aW p_vL) (core_getBitW_of p_bW p_vR))
      (core_andW (core_getBitW_of p_aW p_vR) (core_getBitW_of p_bW p_vL)))
  let hmul := core_xorW
    (core_xorW hcross (core_andW (core_getBitW_of p_aW p_st) (core_getBitW_of p_bW p_consts)))
    (core_andW (core_getBitW_of p_aW p_consts) (core_getBitW_of p_bW p_st))
  let hbit :=
    core_boolIte (core_isNil_of p_tag) (core_const [false])
      (core_boolIte (core_eq p_tag (core_const [false])) (core_const [false])
        (core_boolIte (core_eq p_tag (core_const [true, false])) hlin
          (core_boolIte (core_eq p_tag (core_const [true, true])) hmul (core_const [false]))))
  let stepFn : Word → Word → Word → Word := fun item st u =>
    let constsW := sndWord (fstWord u); let rest := sndWord u
    let isSame := (fstWord rest).headD false
    let vLW := fstWord (sndWord rest); let vRW := sndWord (sndWord rest)
    let tag := fstWord item; let body := sndWord item
    let bit : Bool :=
      if tag.isEmpty then false
      else if tag == [false] then false
      else if tag == [true, false] then
        let c₁ := (fstWord body).headD false; let r₁ := sndWord body; let r₂ := sndWord r₁
        (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
      else if tag == [true, true] then
        let aW := fstWord body; let bW := sndWord body
        let cross :=
          if isSame then getBitW aW vLW && getBitW bW vLW
          else (getBitW aW vLW && getBitW bW vRW) ^^ (getBitW aW vRW && getBitW bW vLW)
        cross ^^ (getBitW aW st && getBitW bW constsW) ^^ (getBitW aW constsW && getBitW bW st)
      else false
    st ++ [bit]
  have hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_append p_st hbit).of_eq fun _ => rfl
  exact (gf2_pairListLinearFoldl (itemStep := stepFn) (core_fst_of core_fst) (core_const []) hstep 0 1 0
    fun _ _ st => by simp [stepFn]).of_eq fun _ => rfl

private lemma gf2_evalProdGateVecGo_len {n W : Nat}
    (consts : List (ZMod 2)) (vL vR : Fin W → ZMod 2) (isSame : Bool)
    (vals : List (ZMod 2)) (gs : List (NonAssocGate (ZMod 2) n)) :
    (evalProdGateVecGo consts vL vR isSame vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalProdGateVecGo]
  | cons _ _ ih => simp only [evalProdGateVecGo]; rw [ih]; simp [List.length_cons]; omega

private lemma evalProdGateVecGF2W_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n)
    (vL vR : Fin C.size → ZMod 2) (isSame : Bool) :
    let consts := evalNonAssocConstPart [] C.gates
    evalProdGateVecGF2W
        (pairWord (pairWord (encodePairList (C.gates.map encodeGF2Gate)) (consts.map gf2ToBool))
          (pairWord [isSame] (pairWord (encodeGF2Vec vL) (encodeGF2Vec vR)))) =
      encodeGF2Vec (evalProdGateVec C consts vL vR isSame) := by
  intro consts
  dsimp only [evalProdGateVecGF2W]
  rw [fstWord_pairWord, fstWord_pairWord, pairListStateFoldl_encode]
  simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  have hgen : ∀ (gs : List (NonAssocGate (ZMod 2) n)) (acc : List (ZMod 2)),
      (gs.map encodeGF2Gate).foldl (fun st item =>
        let tag := fstWord item; let body := sndWord item
        let bit : Bool :=
          if tag.isEmpty then false
          else if tag == [false] then false
          else if tag == [true, false] then
            let c₁ := (fstWord body).headD false; let r₁ := sndWord body; let r₂ := sndWord r₁
            (c₁ && getBitW (fstWord r₁) st) ^^ ((fstWord r₂).headD false && getBitW (sndWord r₂) st)
          else if tag == [true, true] then
            let aW := fstWord body; let bW := sndWord body
            let cross :=
              if isSame then getBitW aW (encodeGF2Vec vL) && getBitW bW (encodeGF2Vec vL)
              else (getBitW aW (encodeGF2Vec vL) && getBitW bW (encodeGF2Vec vR)) ^^
                   (getBitW aW (encodeGF2Vec vR) && getBitW bW (encodeGF2Vec vL))
            cross ^^ (getBitW aW st && getBitW bW (consts.map gf2ToBool)) ^^
            (getBitW aW (consts.map gf2ToBool) && getBitW bW st)
          else false
        st ++ [bit]) (acc.map gf2ToBool) =
      (evalProdGateVecGo consts vL vR isSame acc gs).map gf2ToBool := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g _ ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, evalProdGateVecGo]
        cases g with
        | const _ =>
            simp only [encodeGF2Gate, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            have hm1 : acc.map gf2ToBool ++ [false] = (acc ++ [0]).map gf2ToBool := by
              simp [gf2ToBool_zero]
            rw [hm1]; exact ih _
        | var _ =>
            simp only [encodeGF2Gate, fstWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            have hm1 : acc.map gf2ToBool ++ [false] = (acc ++ [0]).map gf2ToBool := by
              simp [gf2ToBool_zero]
            rw [hm1]; exact ih _
        | linComb c₁ a c₂ b =>
            simp only [encodeGF2Gate, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, show ([true, false] == [false]) = false from rfl,
              beq_self_eq_true, List.headD_cons]
            rw [getBitW_replicate_eq_list_getD, getBitW_replicate_eq_list_getD]
            have hda : (acc.map gf2ToBool).getD a false = gf2ToBool (acc.getD a 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[a]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hdb : (acc.map gf2ToBool).getD b false = gf2ToBool (acc.getD b 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[b]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            rw [hda, hdb, ← gf2ToBool_mul, ← gf2ToBool_mul, ← gf2ToBool_add]
            have hm1 : acc.map gf2ToBool ++ [gf2ToBool (c₁ * acc.getD a 0 + c₂ * acc.getD b 0)] =
                (acc ++ [c₁ * acc.getD a 0 + c₂ * acc.getD b 0]).map gf2ToBool := by simp
            rw [hm1]; exact ih _
        | mul a b =>
            simp only [encodeGF2Gate, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, show ([true, true] == [false]) = false from rfl,
              show ([true, true] == [true, false]) = false from rfl, beq_self_eq_true]
            rw [getBitW_encodeGF2Vec, getBitW_encodeGF2Vec, getBitW_encodeGF2Vec, getBitW_encodeGF2Vec,
              getBitW_replicate_eq_list_getD, getBitW_replicate_eq_list_getD,
              getBitW_replicate_eq_list_getD, getBitW_replicate_eq_list_getD]
            have hca : (consts.map gf2ToBool).getD a false = gf2ToBool (consts.getD a 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases consts[a]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hcb : (consts.map gf2ToBool).getD b false = gf2ToBool (consts.getD b 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases consts[b]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hda : (acc.map gf2ToBool).getD a false = gf2ToBool (acc.getD a 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[a]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            have hdb : (acc.map gf2ToBool).getD b false = gf2ToBool (acc.getD b 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
              cases acc[b]? with | none => exact gf2ToBool_zero.symm | some _ => rfl
            rw [hca, hcb, hda, hdb]
            have hcr : (if isSame then gf2ToBool (vecGetD vL a) && gf2ToBool (vecGetD vL b)
                else (gf2ToBool (vecGetD vL a) && gf2ToBool (vecGetD vR b)) ^^
                     (gf2ToBool (vecGetD vR a) && gf2ToBool (vecGetD vL b))) =
                gf2ToBool (if isSame then vecGetD vL a * vecGetD vL b
                  else vecGetD vL a * vecGetD vR b + vecGetD vR a * vecGetD vL b) := by
              cases isSame
              · simp only [Bool.false_eq_true, ↓reduceIte, gf2ToBool_mul, gf2ToBool_add]
              · simp only [↓reduceIte, gf2ToBool_mul]
            rw [hcr, ← gf2ToBool_mul, ← gf2ToBool_mul, ← gf2ToBool_add, ← gf2ToBool_add]
            have hm1 : acc.map gf2ToBool ++
                [gf2ToBool ((if isSame then vecGetD vL a * vecGetD vL b
                  else vecGetD vL a * vecGetD vR b + vecGetD vR a * vecGetD vL b) +
                  acc.getD a 0 * consts.getD b 0 + consts.getD a 0 * acc.getD b 0)] =
                (acc ++ [(if isSame then vecGetD vL a * vecGetD vL b
                  else vecGetD vL a * vecGetD vR b + vecGetD vR a * vecGetD vL b) +
                  acc.getD a 0 * consts.getD b 0 + consts.getD a 0 * acc.getD b 0]).map gf2ToBool := by
              simp
            rw [hm1]; exact ih _
  have hm := hgen C.gates []
  simp only [List.map_nil] at hm
  rw [hm]
  dsimp only [encodeGF2Vec, evalProdGateVec]
  apply List.ext_getElem
  · simp only [gf2_evalProdGateVecGo_len, List.length_map, List.length_finRange, List.length_nil,
      Nat.zero_add]
    rfl
  · intro j hj1 _
    simp only [List.getElem_map, List.getElem_finRange]
    have hlt : j < (evalProdGateVecGo consts vL vR isSame [] C.gates).length := by
      simpa only [List.length_map] using hj1
    simp [List.getD_eq_getElem?_getD, hlt]

/-- Encode a single `PivotRow (ZMod 2) W` as `pairWord (List.replicate p.val true) (encodeGF2Vec row)`. -/
def encodeGF2PivotRow {W : Nat} (r : PivotRow (ZMod 2) W) : Word :=
  pairWord (List.replicate r.1.val true) (encodeGF2Vec r.2)

/-- Encode a `PivotBasis (ZMod 2) W` as a self-delimiting `encodePairList`. -/
def encodeGF2Basis {W : Nat} (B : PivotBasis (ZMod 2) W) : Word :=
  encodePairList (B.map encodeGF2PivotRow)

/-- Bitwise `reduceVec` over `GF(2)`. -/
def reduceVecGF2W (basisW vW : Word) : Word :=
  pairListStateFoldl (fun row acc _ =>
    if getBitW (fstWord row) acc then xorWordsW acc (sndWord row) else acc) basisW vW []

private lemma core_reduceVecGF2W_of {fb fv : Word → Word}
    (hb : CorePolyTimeFn fb) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun x => reduceVecGF2W (fb x) (fv x)) := by
  let p_row := core_fst
  let p_acc := core_fst_of core_snd
  let stepFn : Word → Word → Word → Word := fun row acc _ =>
    if getBitW (fstWord row) acc then xorWordsW acc (sndWord row) else acc
  let hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_iteBoolW (core_getBitW_of (core_fst_of p_row) p_acc)
      (core_xorWordsW_of p_acc (core_snd_of p_row)) p_acc
  exact (gf2_pairListLinearFoldl (itemStep := stepFn) hb hv hstep 0 0 0 fun _ _ st => by
    dsimp only [stepFn]
    split_ifs
    · rw [xorWordsW_length]; omega
    · omega).of_eq fun _ => rfl

private lemma reduceVecGF2W_encode {W : Nat} (B : PivotBasis (ZMod 2) W) (v : Fin W → ZMod 2) :
    reduceVecGF2W (encodeGF2Basis B) (encodeGF2Vec v) = encodeGF2Vec (reduceVec B v) := by
  dsimp only [reduceVecGF2W, encodeGF2Basis]
  rw [pairListStateFoldl_encode]
  induction B generalizing v with
  | nil => rfl
  | cons r _ ih =>
      simp only [List.map_cons, List.foldl_cons, encodeGF2PivotRow, fstWord_pairWord,
        sndWord_pairWord, reduceVec]
      rw [getBitW_encodeGF2Vec]
      have hsub : (if gf2ToBool (vecGetD v r.1.val) then
          xorWordsW (encodeGF2Vec v) (encodeGF2Vec r.2) else encodeGF2Vec v) =
          encodeGF2Vec (vecSubScaled v (v r.1) r.2) := by
        have hvg : vecGetD v r.1.val = v r.1 := by simp [vecGetD, r.1.isLt]
        rw [hvg, xorWordsW_encodeGF2Vec]
        rcases zmod2_cases (v r.1) with hv | hv <;> rw [hv]
        · simp only [gf2ToBool_zero, Bool.false_eq_true, ↓reduceIte]
          congr 1; ext j; simp [vecSubScaled]
        · simp only [gf2ToBool_one, ↓reduceIte]
          congr 1; ext j; simp only [vecSubScaled, one_mul]
          rcases zmod2_cases (v j) with h1 | h1 <;> rcases zmod2_cases (r.2 j) with h2 | h2 <;>
            rw [h1, h2] <;> decide
      rw [hsub, ih]

/-- Ordered insertion of a pivot row `newRowW` into encoded basis `basisW` by unary pivot index `<`. -/
def insertRowOrderedW (newRowW basisW : Word) : Word :=
  let folded := pairListStateFoldl (fun item st nr =>
    let done := fstWord st
    let outRev := sndWord st
    if done.isEmpty && getBitW (fstWord nr) (fstWord item) then
      pairWord [true] (pairWord item (pairWord nr outRev))
    else
      pairWord done (pairWord item outRev)) basisW (pairWord [] []) newRowW
  let post := if (fstWord folded).isEmpty then pairWord newRowW (sndWord folded) else sndWord folded
  pairListReverseW post

private lemma insertRowOrderedW_length_le (newRowW basisW : Word) :
    (insertRowOrderedW newRowW basisW).length ≤ basisW.length + 2 * newRowW.length + 1 := by
  dsimp only [insertRowOrderedW, pairListStateFoldl]
  have hgen : ∀ (bits rem done outRev : Word),
      (done = [] ∨ done = [true]) →
      outRev.length + rem.length ≤ basisW.length + (if done.isEmpty then 0 else 2 * newRowW.length + 1) →
      let res := sndWord (bits.foldl (fun acc _ =>
        let rem' := fstWord acc; let st' := sndWord acc
        if rem'.isEmpty then acc
        else
          let item := fstWord rem'; let done' := fstWord st'; let out' := sndWord st'
          let stNext :=
            if done'.isEmpty && getBitW (fstWord newRowW) (fstWord item) then
              pairWord [true] (pairWord item (pairWord newRowW out'))
            else pairWord done' (pairWord item out')
          pairWord (sndWord rem') stNext) (pairWord rem (pairWord done outRev)))
      (if (fstWord res).isEmpty then pairWord newRowW (sndWord res) else sndWord res).length ≤
        basisW.length + 2 * newRowW.length + 1 := by
    intro bits
    induction bits with
    | nil =>
        intro rem done outRev hd hinv
        simp only [List.foldl_nil, sndWord_pairWord, fstWord_pairWord]
        rcases hd with rfl | rfl
        · simp only [List.isEmpty_nil, ↓reduceIte, pairWord_length] at hinv ⊢; omega
        · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hinv ⊢; omega
    | cons _ _ ih =>
        intro rem done outRev hd hinv
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            exact ih [] done outRev hd hinv
        | cons b rem' =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hle := gf2_pair_len_le_self (z := b :: rem') (by simp)
            by_cases hcond : (done.isEmpty && getBitW (fstWord newRowW) (fstWord (fstWord (b :: rem')))) = true
            · simp only [hcond, ↓reduceIte]
              have hdn : done = [] := by
                rcases hd with rfl | rfl
                · rfl
                · simp at hcond
              subst hdn
              simp only [List.isEmpty_nil, ↓reduceIte] at hinv
              apply ih _ [true] _ (Or.inr rfl)
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, pairWord_length]
              omega
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              apply ih _ done _ hd
              simp only [pairWord_length]
              omega
  exact le_trans (pairListReverseW_length_le _) (hgen basisW basisW [] [] (Or.inl rfl) (by simp))

private lemma core_insertRowOrderedW_of {fnr fb : Word → Word}
    (hnr : CorePolyTimeFn fnr) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => insertRowOrderedW (fnr x) (fb x)) := by
  obtain ⟨Cr, Dr, _, hCr⟩ := core_out_bound hnr
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hb
  let step : Word → Word → Word → Word := fun item st nr =>
    let done := fstWord st; let outRev := sndWord st
    if done.isEmpty && getBitW (fstWord nr) (fstWord item) then
      pairWord [true] (pairWord item (pairWord nr outRev))
    else pairWord done (pairWord item outRev)
  have hstep : CorePolyTimeFn (fun p =>
      step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_item := core_fst; let p_st := core_fst_of core_snd; let p_nr := core_snd_of core_snd
    let p_done := core_fst_of p_st; let p_out := core_snd_of p_st
    exact (core_iteBoolW
      (core_andW (core_isNil_of p_done) (core_getBitW_of (core_fst_of p_nr) (core_fst_of p_item)))
      (core_pair (core_const [true]) (core_pair p_item (core_pair p_nr p_out)))
      (core_pair p_done (core_pair p_item p_out))).of_eq fun _ => rfl
  let Din := max Dr Db
  let cB := 4 * Cr + 4 * Cb + 10
  have hstep_u : CorePolyTimeFn (fun p =>
      step (fstWord p) (fstWord (sndWord p)) (fnr (sndWord (sndWord p)))) :=
    (core_comp hstep (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_comp hnr (core_snd_of core_snd))))).of_eq fun _ => by simp
  have hfold_u := core_pairListStateFoldl (itemStep := fun item st u => step item st (fnr u))
    hb (core_const (pairWord [] [])) hstep_u
    (fun x st remLen => ∃ done outRev, st = pairWord done outRev ∧ (done = [] ∨ done = [true]) ∧
      outRev.length + remLen ≤ (fb x).length + (if done.isEmpty then 0 else 2 * (fnr x).length + 1))
    cB Din
    (fun _ => ⟨[], [], rfl, Or.inl rfl, by simp⟩)
    (fun x st remLen _ ⟨done, outRev, hst, hd, hinv⟩ => by
      subst hst
      have h1 : 1 ≤ (x.length + 1) ^ Din := Nat.pow_pos (Nat.succ_pos _)
      have hr_le := le_trans (hCr x) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Dr Db)))
      have hb_le := le_trans (hCb x) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right Dr Db)))
      have hd_len : done.length ≤ 1 := by rcases hd with rfl | rfl <;> simp
      have hout_le : outRev.length ≤ (fb x).length + 2 * (fnr x).length + 1 := by
        split_ifs at hinv <;> omega
      rw [pairWord_length]
      have hce : cB * (x.length + 1) ^ Din =
          4 * (Cr * (x.length + 1) ^ Din) + 4 * (Cb * (x.length + 1) ^ Din) +
            10 * (x.length + 1) ^ Din := by
        dsimp only [cB]; ring
      linarith)
    (fun x item st remLen remNext hlt _ ⟨done, outRev, hst, hd, hinv⟩ => by
      subst hst; dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord]
      by_cases hcond : (done.isEmpty && getBitW (fstWord (fnr x)) (fstWord item)) = true
      · simp only [hcond, ↓reduceIte]
        have hdn : done = [] := by
          rcases hd with rfl | rfl
          · rfl
          · simp at hcond
        subst hdn
        refine ⟨[true], pairWord item (pairWord (fnr x) outRev), rfl, Or.inr rfl, ?_⟩
        simp only [List.isEmpty_nil, ↓reduceIte] at hinv
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, pairWord_length]
        omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨done, pairWord item outRev, rfl, hd, ?_⟩
        simp only [pairWord_length]
        omega)
  have hfolded' := hfold_u.of_eq fun x => pairListStateFoldl_congr fun _ _ => rfl
  exact (core_pairListReverseW_of
    (core_iteBoolW (core_isNil_of (core_fst_of hfolded')) (core_pair hnr (core_snd_of hfolded'))
      (core_snd_of hfolded'))).of_eq fun _ => rfl

private lemma insertRowOrderedW_encode {W : Nat}
    (row : PivotRow (ZMod 2) W) (B : PivotBasis (ZMod 2) W) :
    insertRowOrderedW (encodeGF2PivotRow row) (encodeGF2Basis B) =
      encodeGF2Basis (insertPivotRow row B) := by
  dsimp only [insertRowOrderedW, encodeGF2Basis]
  rw [pairListStateFoldl_encode]
  have hgen : ∀ (bs : PivotBasis (ZMod 2) W) (acc : List Word),
      let folded := (bs.map encodeGF2PivotRow).foldl (fun st item =>
        let done := fstWord st; let outRev := sndWord st
        if done.isEmpty && getBitW (fstWord (encodeGF2PivotRow row)) (fstWord item) then
          pairWord [true] (pairWord item (pairWord (encodeGF2PivotRow row) outRev))
        else pairWord done (pairWord item outRev)) (pairWord [] (encodePairList acc))
      let post := if (fstWord folded).isEmpty then pairWord (encodeGF2PivotRow row) (sndWord folded)
        else sndWord folded
      pairListReverseW post =
        encodePairList (acc.reverse ++ (insertPivotRow row bs).map encodeGF2PivotRow) := by
    intro bs
    induction bs with
    | nil =>
        intro acc
        simp only [List.map_nil, List.foldl_nil, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_nil, ↓reduceIte, insertPivotRow, List.map_cons]
        rw [show pairWord (encodeGF2PivotRow row) (encodePairList acc) =
          encodePairList (encodeGF2PivotRow row :: acc) from rfl, pairListReverseW_encode, List.reverse_cons]
    | cons r rs ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_nil, Bool.true_and]
        have hbit : getBitW (fstWord (encodeGF2PivotRow row)) (fstWord (encodeGF2PivotRow r)) =
            decide (row.1.val < r.1.val) := by
          simp only [encodeGF2PivotRow, fstWord_pairWord]
          exact getBitW_replicate_lt row.1.val r.1.val
        have hdone_true : ∀ (rest : List Word) (as : List Word),
            rest.foldl (fun st item =>
              let done := fstWord st; let outRev := sndWord st
              if done.isEmpty && getBitW (fstWord (encodeGF2PivotRow row)) (fstWord item) then
                pairWord [true] (pairWord item (pairWord (encodeGF2PivotRow row) outRev))
              else pairWord done (pairWord item outRev)) (pairWord [true] (encodePairList as)) =
            pairWord [true] (encodePairList (rest.reverse ++ as)) := by
          intro rest
          induction rest with
          | nil => intro as; simp
          | cons hd tl ihr =>
              intro as
              simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, Bool.false_and, ↓reduceIte]
              rw [show pairWord hd (encodePairList as) = encodePairList (hd :: as) from rfl, ihr (hd :: as)]
              simp
        rw [hbit]
        by_cases hlt : row.1 < r.1
        · have hdv : decide (row.1.val < r.1.val) = true := decide_eq_true hlt
          simp only [hdv, ↓reduceIte, insertPivotRow, hlt]
          rw [show pairWord (encodeGF2PivotRow r) (pairWord (encodeGF2PivotRow row) (encodePairList acc)) =
            encodePairList (encodeGF2PivotRow r :: encodeGF2PivotRow row :: acc) from rfl,
            hdone_true (rs.map encodeGF2PivotRow) _]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, pairListReverseW_encode, List.reverse_append, List.reverse_cons,
            List.reverse_reverse, List.append_assoc, List.cons_append, List.nil_append]
          rfl
        · have hdv : decide (row.1.val < r.1.val) = false := decide_eq_false hlt
          simp only [hdv, Bool.false_eq_true, ↓reduceIte, insertPivotRow, hlt]
          rw [show pairWord (encodeGF2PivotRow r) (encodePairList acc) =
            encodePairList (encodeGF2PivotRow r :: acc) from rfl,
            ih (encodeGF2PivotRow r :: acc)]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
  have h0 := hgen B []
  simp only [encodePairList, List.reverse_nil, List.nil_append] at h0
  exact h0

/-- Bounded-capacity `(capRem, basisW, vecsW)` incremental insertion over `GF(2)`. -/
def insertBasisVecGF2W (stW vecW zeroVecW : Word) : Word :=
  let cap := fstWord stW
  let bw := sndWord stW
  let basisW := fstWord bw
  let vecsW := sndWord bw
  if cap.isEmpty || !(vecW.length == zeroVecW.length) || !(pairWord cap bw == stW) ||
      !(pairWord basisW vecsW == bw) then stW
  else
    let red := reduceVecGF2W basisW vecW
    let pivTag := findPivotTagW red
    if pivTag.isEmpty then stW
    else
      let newRow := pairWord pivTag.tail red
      let basis' := insertRowOrderedW newRow basisW
      let vecs' := pairListConcatW vecsW (pairWord vecW [])
      pairWord cap.tail (pairWord basis' vecs')

private def gf2BasisStepInv (st₀ zeroVecW st : Word) : Prop :=
  st = st₀ ∨
  ∃ cap basis vecs cap₀ basis₀ vecs₀,
    st₀ = pairWord cap₀ (pairWord basis₀ vecs₀) ∧
    st = pairWord cap (pairWord basis vecs) ∧
    cap.length ≤ cap₀.length ∧
    basis.length ≤ basis₀.length + (cap₀.length - cap.length) * (6 * zeroVecW.length + 3) ∧
    vecs.length ≤ vecs₀.length + (cap₀.length - cap.length) * (2 * zeroVecW.length + 1)

private lemma gf2BasisStepInv_refl (st₀ zeroVecW : Word) :
    gf2BasisStepInv st₀ zeroVecW st₀ :=
  Or.inl rfl

private lemma gf2BasisStepInv_trans {st₀ st₁ st₂ zeroVecW : Word}
    (h1 : gf2BasisStepInv st₀ zeroVecW st₁) (h2 : gf2BasisStepInv st₁ zeroVecW st₂) :
    gf2BasisStepInv st₀ zeroVecW st₂ := by
  rcases h1 with rfl | ⟨c1, b1, v1, c0, b0, v0, hs0, hs1, hc1, hb1, hv1⟩
  · exact h2
  · rcases h2 with rfl | ⟨c2, b2, v2, c1', b1', v1', hs1', hs2, hc2, hb2, hv2⟩
    · exact Or.inr ⟨c1, b1, v1, c0, b0, v0, hs0, hs1, hc1, hb1, hv1⟩
    · have heq : pairWord c1 (pairWord b1 v1) = pairWord c1' (pairWord b1' v1') := hs1.symm.trans hs1'
      have hc_eq : c1 = c1' := by
        simpa [fstWord_pairWord] using congrArg fstWord heq
      have hbv_eq : pairWord b1 v1 = pairWord b1' v1' := by
        simpa [sndWord_pairWord] using congrArg sndWord heq
      have hb_eq : b1 = b1' := by simpa [fstWord_pairWord] using congrArg fstWord hbv_eq
      have hv_eq : v1 = v1' := by simpa [sndWord_pairWord] using congrArg sndWord hbv_eq
      subst hc_eq hb_eq hv_eq
      have hdiff : c0.length - c2.length = (c0.length - c1.length) + (c1.length - c2.length) := by omega
      refine Or.inr ⟨c2, b2, v2, c0, b0, v0, hs0, hs2, le_trans hc2 hc1, ?_, ?_⟩
      · rw [hdiff, Nat.add_mul]; omega
      · rw [hdiff, Nat.add_mul]; omega

private lemma gf2BasisStepInv_len_le {st₀ zeroVecW st : Word}
    (h : gf2BasisStepInv st₀ zeroVecW st) :
    st.length ≤ 16 * st₀.length * (zeroVecW.length + 1) + 16 := by
  rcases h with rfl | ⟨cap, basis, vecs, c0, b0, v0, rfl, rfl, hcap, hb, hv⟩
  · have hmul : st.length ≤ st.length * (zeroVecW.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    linarith
  · have hc0 : c0.length ≤ (pairWord c0 (pairWord b0 v0)).length := by
      simpa [fstWord_pairWord] using fstWord_length_le (pairWord c0 (pairWord b0 v0))
    have hbv0 : (pairWord b0 v0).length ≤ (pairWord c0 (pairWord b0 v0)).length := by
      simpa [sndWord_pairWord] using sndWord_length_le (pairWord c0 (pairWord b0 v0))
    have hb0 : b0.length ≤ (pairWord c0 (pairWord b0 v0)).length :=
      le_trans (by simpa [fstWord_pairWord] using fstWord_length_le (pairWord b0 v0)) hbv0
    have hv0 : v0.length ≤ (pairWord c0 (pairWord b0 v0)).length :=
      le_trans (by simpa [sndWord_pairWord] using sndWord_length_le (pairWord b0 v0)) hbv0
    have hmul1 : (c0.length - cap.length) * (6 * zeroVecW.length + 3) ≤
        (pairWord c0 (pairWord b0 v0)).length * (6 * zeroVecW.length + 3) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ hc0)
    have hmul2 : (c0.length - cap.length) * (2 * zeroVecW.length + 1) ≤
        (pairWord c0 (pairWord b0 v0)).length * (2 * zeroVecW.length + 1) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ hc0)
    rw [pairWord_length, pairWord_length]
    nlinarith

private lemma gf2BasisStepInv_insert {st₀ zeroVecW st vec : Word}
    (h : gf2BasisStepInv st₀ zeroVecW st) :
    gf2BasisStepInv st₀ zeroVecW (insertBasisVecGF2W st vec zeroVecW) := by
  refine gf2BasisStepInv_trans h ?_
  dsimp only [insertBasisVecGF2W]
  split_ifs with hguard hpiv
  · exact Or.inl rfl
  · exact Or.inl rfl
  · have hbool : ((fstWord st).isEmpty || !(vec.length == zeroVecW.length) ||
        !(pairWord (fstWord st) (sndWord st) == st) ||
        !(pairWord (fstWord (sndWord st)) (sndWord (sndWord st)) == sndWord st)) = false :=
      Bool.eq_false_iff.mpr hguard
    have hst_eq : st = pairWord (fstWord st) (pairWord (fstWord (sndWord st)) (sndWord (sndWord st))) := by
      have hp1 : pairWord (fstWord st) (sndWord st) = st := by
        by_contra hne
        have : (!(pairWord (fstWord st) (sndWord st) == st)) = true := by simp [hne]
        simp [this] at hbool
      have hp2 : pairWord (fstWord (sndWord st)) (sndWord (sndWord st)) = sndWord st := by
        by_contra hne
        have : (!(pairWord (fstWord (sndWord st)) (sndWord (sndWord st)) == sndWord st)) = true := by
          simp [hne]
        simp [this] at hbool
      conv_lhs => rw [← hp1, ← hp2]
    have hcap_ne : (fstWord st).isEmpty = false := by
      by_contra hne
      have : (fstWord st).isEmpty = true := Bool.eq_true_of_not_eq_false hne
      simp [this] at hbool
    have hlen_eq : vec.length = zeroVecW.length := by
      by_contra hne
      have : (!(vec.length == zeroVecW.length)) = true := by simp [hne]
      simp [this] at hbool
    have hcap_pos : 1 ≤ (fstWord st).length := by
      cases hc : fstWord st
      · simp [hc] at hcap_ne
      · simp
    let basis := fstWord (sndWord st)
    let vecs := sndWord (sndWord st)
    have hred_len : (reduceVecGF2W basis vec).length = zeroVecW.length := by
      dsimp only [reduceVecGF2W, pairListStateFoldl]
      have hs : ∀ (bits rem acc : Word),
          (sndWord (bits.foldl (fun a _ =>
            let r := fstWord a; let v := sndWord a
            if r.isEmpty then a else pairWord (sndWord r)
              (if getBitW (fstWord (fstWord r)) v then xorWordsW v (sndWord (fstWord r)) else v))
            (pairWord rem acc))).length = acc.length := by
        intro bits; induction bits with
        | nil => intro _ _; simp
        | cons _ _ ih =>
            intro rem acc
            simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
            cases rem with
            | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ih [] acc
            | cons _ _ =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                rw [ih]
                split_ifs
                · exact xorWordsW_length _ _
                · rfl
      rw [hs, hlen_eq]
    have hpiv_bound : (findPivotTagW (reduceVecGF2W basis vec)).tail.length ≤ zeroVecW.length := by
      dsimp only [findPivotTagW]
      have hs : ∀ (bits rem idxW res : Word),
          idxW.length + rem.length ≤ zeroVecW.length →
          res.length ≤ zeroVecW.length + 1 →
          (sndWord (sndWord (bits.foldl (fun s _ =>
            let r := fstWord s; let iw := fstWord (sndWord s); let rs := sndWord (sndWord s)
            if rs.isEmpty then
              if r.isEmpty then s
              else if r.headD false then pairWord [] (pairWord iw (true :: iw))
              else pairWord r.tail (pairWord (true :: iw) [])
            else s) (pairWord rem (pairWord idxW res))))).tail.length ≤ zeroVecW.length := by
        intro bits; induction bits with
        | nil => intro _ _ res _ hres; simp; omega
        | cons _ _ ih =>
            intro rem idxW res hir hres
            simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
            cases res with
            | cons _ _ =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                exact ih rem idxW _ hir hres
            | nil =>
                cases rem with
                | nil =>
                    simp only [List.isEmpty_nil, ↓reduceIte]
                    exact ih [] idxW [] hir hres
                | cons b r' =>
                    cases b
                    · simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true,
                        ↓reduceIte, List.headD_cons, List.tail_cons]
                      exact ih r' (true :: idxW) [] (by simp at hir ⊢; omega) hres
                    · simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true,
                        ↓reduceIte, List.headD_cons]
                      exact ih [] idxW (true :: idxW) (by simp at hir ⊢; omega)
                        (by simp at hir ⊢; omega)
      exact hs _ _ [] [] (by simp [hred_len]) (by simp)
    have hnewRow : (pairWord (findPivotTagW (reduceVecGF2W basis vec)).tail
        (reduceVecGF2W basis vec)).length ≤ 3 * zeroVecW.length + 1 := by
      rw [pairWord_length, hred_len]; omega
    have hb' := insertRowOrderedW_length_le
      (pairWord (findPivotTagW (reduceVecGF2W basis vec)).tail (reduceVecGF2W basis vec)) basis
    have hv' := pairListConcatW_length_le vecs (pairWord vec [])
    have hvp : (pairWord vec []).length = 2 * zeroVecW.length + 1 := by
      rw [pairWord_length, List.length_nil, hlen_eq]
    have hsub1 : (fstWord st).length - (fstWord st).tail.length = 1 := by
      simp only [List.length_tail]; omega
    dsimp only [basis] at hb' hnewRow hred_len hpiv_bound
    dsimp only [vecs] at hv'
    refine Or.inr ⟨(fstWord st).tail,
      insertRowOrderedW
        (pairWord (findPivotTagW (reduceVecGF2W (fstWord (sndWord st)) vec)).tail
          (reduceVecGF2W (fstWord (sndWord st)) vec))
        (fstWord (sndWord st)),
      pairListConcatW (sndWord (sndWord st)) (pairWord vec []),
      fstWord st, fstWord (sndWord st), sndWord (sndWord st), hst_eq, rfl,
      by simp [List.length_tail], ?_, ?_⟩
    · rw [hsub1, Nat.one_mul]; omega
    · rw [hsub1, Nat.one_mul]; omega

private lemma core_insertBasisVecGF2W :
    CorePolyTimeFn (fun p =>
      insertBasisVecGF2W (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  let p_st := core_fst
  let p_vec := core_fst_of core_snd
  let p_zero := core_snd_of core_snd
  let p_cap := core_fst_of p_st
  let p_bw := core_snd_of p_st
  let p_basis := core_fst_of p_bw
  let p_vecs := core_snd_of p_bw
  let p_red := core_reduceVecGF2W_of p_basis p_vec
  let p_piv := core_findPivotTagW_of p_red
  let hlen_eq : CorePolyTimeFn (fun p =>
      [decide ((fstWord (sndWord p)).length = (sndWord (sndWord p)).length)]) :=
    (core_andW (core_lenLe_of p_vec p_zero) (core_lenLe_of p_zero p_vec)).of_eq fun _ => by
      congr 1; exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
  let hp1 := core_eq (core_pair p_cap p_bw) p_st
  let hp2 := core_eq (core_pair p_basis p_vecs) p_bw
  have hguard' : CorePolyTimeFn (fun p =>
      [(fstWord (fstWord p)).isEmpty ||
       !(fstWord (sndWord p)).length == (sndWord (sndWord p)).length ||
       !(pairWord (fstWord (fstWord p)) (sndWord (fstWord p)) == fstWord p) ||
       !(pairWord (fstWord (sndWord (fstWord p))) (sndWord (sndWord (fstWord p))) == sndWord (fstWord p))]) :=
    (core_orW
      (core_orW (core_isNil_of p_cap) (core_notW hlen_eq))
      (core_orW (core_notW hp1) (core_notW hp2))).of_eq fun p => by
    simp only [Bool.or_assoc]
    rfl
  let hnewRow := core_pair (core_tailW_of p_piv) p_red
  let hbasis' := core_insertRowOrderedW_of hnewRow p_basis
  let hvecs' := core_pairListConcatW_of p_vecs (core_pair p_vec (core_const []))
  exact (core_iteBoolW hguard' p_st
    (core_iteBoolW (core_isNil_of p_piv) p_st
      (core_pair (core_tailW_of p_cap) (core_pair hbasis' hvecs')))).of_eq fun _ => rfl

private lemma insertBasisVecGF2W_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n)
    (st : LayerBasis (ZMod 2) C.size) (hB : ValidBasis st.1) (v : Fin C.size → ZMod 2) :
    insertBasisVecGF2W
        (pairWord (List.replicate (C.size - st.1.length) false)
          (pairWord (encodeGF2Basis st.1) (encodePairList (st.2.map encodeGF2Vec))))
        (encodeGF2Vec v) (List.replicate C.size false) =
      pairWord (List.replicate (C.size - (insertBasisVec st v).1.length) false)
        (pairWord (encodeGF2Basis (insertBasisVec st v).1)
          (encodePairList ((insertBasisVec st v).2.map encodeGF2Vec))) := by
  dsimp only [insertBasisVecGF2W, insertBasisVec]
  simp only [fstWord_pairWord, sndWord_pairWord, encodeGF2Vec_length, List.length_replicate,
    beq_self_eq_true, Bool.not_true, Bool.or_false]
  rw [reduceVecGF2W_encode, findPivotTagW_encodeGF2Vec]
  cases hp : findPivot? (reduceVec st.1 v) with
  | none =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      cases hk : C.size - st.1.length <;> simp
  | some p =>
      have hB1 : ValidBasis (insertVec st.1 v) := validBasis_insertVec hB v
      have hlen_inc : (insertVec st.1 v).length = st.1.length + 1 := by
        dsimp only [insertVec]; rw [hp]
        have hins : ∀ B : PivotBasis (ZMod 2) C.size, ∀ row : PivotRow (ZMod 2) C.size,
            (insertPivotRow row B).length = B.length + 1 := fun B row => by
          induction B with
          | nil => rfl
          | cons _ _ ih => simp only [insertPivotRow]; split_ifs <;> simp [ih]
        exact hins _ _
      have hlt : st.1.length < C.size := by have := hB1.length_le; omega
      have hsub_pos : C.size - st.1.length = (C.size - (st.1.length + 1)) + 1 := by omega
      simp only [hsub_pos, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons]
      have hscale : vecScale ((reduceVec st.1 v p)⁻¹) (reduceVec st.1 v) = reduceVec st.1 v := by
        ext j
        have hvp : reduceVec st.1 v p = 1 := by
          have hne := (findPivot?_eq_some hp).1
          rcases zmod2_cases (reduceVec st.1 v p) with hx | hx
          · exact absurd hx hne
          · exact hx
        simp [vecScale, hvp]
      rw [hscale]
      have hrow_eq : pairWord (List.replicate p.val true) (encodeGF2Vec (reduceVec st.1 v)) =
          encodeGF2PivotRow (p, reduceVec st.1 v) := rfl
      rw [hrow_eq, insertRowOrderedW_encode,
        show pairWord (encodeGF2Vec v) ([] : Word) = encodePairList [encodeGF2Vec v] from rfl,
        pairListConcatW_encode]
      have hlen_sub : C.size - (insertPivotRow (p, reduceVec st.1 v) st.1).length =
          C.size - (st.1.length + 1) := by
        congr 1
        simpa [insertVec, hp, hscale] using hlen_inc
      rw [hlen_sub, List.map_append, List.map_singleton]

/-- Leaf-layer fold over `[List.replicate 0 true, ..., List.replicate (n - 1) true]`, where
`p = pairWord (pairWord gatesW (pairWord constsW zeroVecW)) (pairWord stW iListW)`. -/
def leafLayerFoldW (p : Word) : Word :=
  pairListStateFoldl (fun iW st u =>
    let cfg := fstWord u
    insertBasisVecGF2W st
      (evalLeafGateVecGF2W (pairWord (fstWord cfg) (pairWord (fstWord (sndWord cfg)) iW)))
      (sndWord (sndWord cfg)))
    (sndWord (sndWord p)) (fstWord (sndWord p)) p

private lemma core_leafLayerFoldW : CorePolyTimeFn leafLayerFoldW := by
  let p_cfg := core_fst_of (core_snd_of core_snd)
  let p_gates := core_fst_of p_cfg
  let p_consts := core_fst_of (core_snd_of p_cfg)
  let p_zero := core_snd_of (core_snd_of p_cfg)
  let p_st := core_fst_of core_snd
  let hvec := core_comp core_evalLeafGateVecGF2W (core_pair p_gates (core_pair p_consts core_fst))
  let stepFn : Word → Word → Word → Word := fun iW st u =>
    let cfg := fstWord u
    insertBasisVecGF2W st
      (evalLeafGateVecGF2W (pairWord (fstWord cfg) (pairWord (fstWord (sndWord cfg)) iW)))
      (sndWord (sndWord cfg))
  let hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp core_insertBasisVecGF2W (core_pair p_st (core_pair hvec p_zero))).of_eq fun _ => by
      dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
  exact (core_pairListStateFoldl (itemStep := stepFn) (core_snd_of core_snd) (core_fst_of core_snd) hstep
    (fun x st _ => gf2BasisStepInv (fstWord (sndWord x)) (sndWord (sndWord (fstWord x))) st)
    32 2
    (fun x => gf2BasisStepInv_refl _ _)
    (fun x st _ _ hP => by
      have hz : (sndWord (sndWord (fstWord x))).length ≤ x.length :=
        le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le x))
      have hs0 : (fstWord (sndWord x)).length ≤ x.length :=
        le_trans (fstWord_length_le _) (sndWord_length_le x)
      have hlen := gf2BasisStepInv_len_le hP
      have hsq : x.length * (x.length + 1) ≤ (x.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      have h1 : x.length ≤ (x.length + 1) ^ 2 :=
        le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide) _)
      have h2 : 1 ≤ (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      have hm : (fstWord (sndWord x)).length * ((sndWord (sndWord (fstWord x))).length + 1) ≤
          (x.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (le_trans hs0 (Nat.le_succ _)) (by omega)
      nlinarith)
    (fun _ _ _ _ _ _ _ hP => gf2BasisStepInv_insert hP)).of_eq fun _ => rfl

/-- Inner product fold over `vecs₂W` for fixed `(isEqDegW, vLW, stW)`, where
`p = pairWord (pairWord gatesW (pairWord constsW zeroVecW))
  (pairWord isEqDegW (pairWord vLW (pairWord stW vecs₂W)))`. -/
def prodInnerFoldW (p : Word) : Word :=
  pairListStateFoldl (fun vR st u =>
    let cfg := fstWord u
    let gatesW := fstWord cfg; let constsW := fstWord (sndWord cfg); let zeroVecW := sndWord (sndWord cfg)
    let r₁ := sndWord u
    let isEq := (fstWord r₁).headD false
    let vL := fstWord (sndWord r₁)
    let isSame := isEq && (vL == vR)
    insertBasisVecGF2W st
      (evalProdGateVecGF2W (pairWord (pairWord gatesW constsW) (pairWord [isSame] (pairWord vL vR))))
      zeroVecW)
    (sndWord (sndWord (sndWord (sndWord p))))
    (fstWord (sndWord (sndWord (sndWord p)))) p

private lemma prodInnerFoldW_inv (p : Word) :
    gf2BasisStepInv
      (fstWord (sndWord (sndWord (sndWord p))))
      (sndWord (sndWord (fstWord p)))
      (prodInnerFoldW p) := by
  dsimp only [prodInnerFoldW, pairListStateFoldl]
  have hgen : ∀ (bits rem st : Word),
      gf2BasisStepInv (fstWord (sndWord (sndWord (sndWord p)))) (sndWord (sndWord (fstWord p))) st →
      gf2BasisStepInv (fstWord (sndWord (sndWord (sndWord p)))) (sndWord (sndWord (fstWord p)))
        (sndWord (bits.foldl (fun acc _ =>
          let r := fstWord acc; let s := sndWord acc
          if r.isEmpty then acc else pairWord (sndWord r)
            (insertBasisVecGF2W s
              (evalProdGateVecGF2W (pairWord (pairWord (fstWord (fstWord p)) (fstWord (sndWord (fstWord p))))
                (pairWord [(fstWord (sndWord p)).headD false && (fstWord (sndWord (sndWord p)) == fstWord r)]
                  (pairWord (fstWord (sndWord (sndWord p))) (fstWord r)))))
              (sndWord (sndWord (fstWord p)))))
          (pairWord rem st))) := by
    intro bits; induction bits with
    | nil => intro _ st h; simpa using h
    | cons _ _ ih =>
        intro rem st h
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ih [] st h
        | cons _ _ =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            exact ih _ _ (gf2BasisStepInv_insert h)
  exact hgen _ _ _ (gf2BasisStepInv_refl _ _)

private lemma core_prodInnerFoldW : CorePolyTimeFn prodInnerFoldW := by
  let p_u := core_snd_of core_snd
  let p_cfg := core_fst_of p_u
  let p_gates := core_fst_of p_cfg
  let p_consts := core_fst_of (core_snd_of p_cfg)
  let p_zero := core_snd_of (core_snd_of p_cfg)
  let p_r1 := core_snd_of p_u
  let p_isEq := core_headBool_of (core_fst_of p_r1)
  let p_vL := core_fst_of (core_snd_of p_r1)
  let p_st := core_fst_of core_snd
  let hsame := core_andW p_isEq (core_eq p_vL core_fst)
  let hvec := core_comp core_evalProdGateVecGF2W
    (core_pair (core_pair p_gates p_consts) (core_pair hsame (core_pair p_vL core_fst)))
  let stepFn : Word → Word → Word → Word := fun vR st u =>
    let cfg := fstWord u
    let gatesW := fstWord cfg; let constsW := fstWord (sndWord cfg); let zeroVecW := sndWord (sndWord cfg)
    let r₁ := sndWord u
    let isEq := (fstWord r₁).headD false
    let vL := fstWord (sndWord r₁)
    let isSame := isEq && (vL == vR)
    insertBasisVecGF2W st
      (evalProdGateVecGF2W (pairWord (pairWord gatesW constsW) (pairWord [isSame] (pairWord vL vR))))
      zeroVecW
  let hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp core_insertBasisVecGF2W (core_pair p_st (core_pair hvec p_zero))).of_eq fun _ => by
      dsimp only [stepFn]; simp only [fstWord_pairWord, sndWord_pairWord]
  let p_init := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_id)))
  let p_xs := core_snd_of (core_snd_of (core_snd_of (core_snd_of core_id)))
  exact (core_pairListStateFoldl (itemStep := stepFn) p_xs p_init hstep
    (fun x st _ => gf2BasisStepInv (fstWord (sndWord (sndWord (sndWord x)))) (sndWord (sndWord (fstWord x))) st)
    32 2
    (fun x => gf2BasisStepInv_refl _ _)
    (fun x st _ _ hP => by
      have hz : (sndWord (sndWord (fstWord x))).length ≤ x.length :=
        le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le x))
      have hs0 : (fstWord (sndWord (sndWord (sndWord x)))).length ≤ x.length :=
        le_trans (fstWord_length_le _)
          (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le x)))
      have hlen := gf2BasisStepInv_len_le hP
      have h1 : x.length ≤ (x.length + 1) ^ 2 :=
        le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide) _)
      have h2 : 1 ≤ (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      have hm : (fstWord (sndWord (sndWord (sndWord x)))).length *
          ((sndWord (sndWord (fstWord x))).length + 1) ≤ (x.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (le_trans hs0 (Nat.le_succ _)) (by omega)
      nlinarith)
    (fun _ _ _ _ _ _ _ hP => gf2BasisStepInv_insert hP)).of_eq fun _ => rfl

/-- Middle product fold over `vecs₁W`, where
`p = pairWord (pairWord gatesW (pairWord constsW zeroVecW))
  (pairWord isEqDegW (pairWord stW (pairWord vecs₁W vecs₂W)))`. -/
def prodMidFoldW (p : Word) : Word :=
  pairListStateFoldl (fun vL st u =>
    let cfg := fstWord u
    let r₁ := sndWord u
    let isEqW := fstWord r₁
    let vecs₂W := sndWord (sndWord (sndWord r₁))
    prodInnerFoldW (pairWord cfg (pairWord isEqW (pairWord vL (pairWord st vecs₂W)))))
    (fstWord (sndWord (sndWord (sndWord p))))
    (fstWord (sndWord (sndWord p))) p

private lemma prodMidFoldW_inv (p : Word) :
    gf2BasisStepInv
      (fstWord (sndWord (sndWord p)))
      (sndWord (sndWord (fstWord p)))
      (prodMidFoldW p) := by
  dsimp only [prodMidFoldW, pairListStateFoldl]
  have hgen : ∀ (bits rem st : Word),
      gf2BasisStepInv (fstWord (sndWord (sndWord p))) (sndWord (sndWord (fstWord p))) st →
      gf2BasisStepInv (fstWord (sndWord (sndWord p))) (sndWord (sndWord (fstWord p)))
        (sndWord (bits.foldl (fun acc _ =>
          let r := fstWord acc; let s := sndWord acc
          if r.isEmpty then acc else pairWord (sndWord r)
            (prodInnerFoldW (pairWord (fstWord p) (pairWord (fstWord (sndWord p))
              (pairWord (fstWord r) (pairWord s (sndWord (sndWord (sndWord (sndWord p))))))))))
          (pairWord rem st))) := by
    intro bits; induction bits with
    | nil => intro _ st h; simpa using h
    | cons _ _ ih =>
        intro rem st h
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ih [] st h
        | cons b rem' =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hstep := prodInnerFoldW_inv (pairWord (fstWord p) (pairWord (fstWord (sndWord p))
              (pairWord (fstWord (b :: rem')) (pairWord st (sndWord (sndWord (sndWord (sndWord p))))))))
            simp only [fstWord_pairWord, sndWord_pairWord] at hstep
            exact ih _ _ (gf2BasisStepInv_trans h hstep)
  exact hgen _ _ _ (gf2BasisStepInv_refl _ _)

private lemma core_prodMidFoldW : CorePolyTimeFn prodMidFoldW := by
  let p_u := core_snd_of core_snd
  let p_cfg := core_fst_of p_u
  let p_r1 := core_snd_of p_u
  let p_isEq := core_fst_of p_r1
  let p_vecs2 := core_snd_of (core_snd_of (core_snd_of p_r1))
  let stepFn : Word → Word → Word → Word := fun vL st u =>
    let cfg := fstWord u; let r₁ := sndWord u
    let isEqW := fstWord r₁; let vecs₂W := sndWord (sndWord (sndWord r₁))
    prodInnerFoldW (pairWord cfg (pairWord isEqW (pairWord vL (pairWord st vecs₂W))))
  let hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp core_prodInnerFoldW
      (core_pair p_cfg (core_pair p_isEq (core_pair core_fst (core_pair (core_fst_of core_snd) p_vecs2))))).of_eq
      fun _ => rfl
  let p_init := core_fst_of (core_snd_of (core_snd_of core_id))
  let p_xs := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_id)))
  exact (core_pairListStateFoldl (itemStep := stepFn) p_xs p_init hstep
    (fun x st _ => gf2BasisStepInv (fstWord (sndWord (sndWord x))) (sndWord (sndWord (fstWord x))) st)
    32 2
    (fun _ => gf2BasisStepInv_refl _ _)
    (fun x st _ _ hP => by
      have hz : (sndWord (sndWord (fstWord x))).length ≤ x.length :=
        le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le x))
      have hs0 : (fstWord (sndWord (sndWord x))).length ≤ x.length :=
        le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le x))
      have hlen := gf2BasisStepInv_len_le hP
      have h1 : x.length ≤ (x.length + 1) ^ 2 :=
        le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide) _)
      have h2 : 1 ≤ (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      have hm : (fstWord (sndWord (sndWord x))).length *
          ((sndWord (sndWord (fstWord x))).length + 1) ≤ (x.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (le_trans hs0 (Nat.le_succ _)) (by omega)
      nlinarith)
    (fun x item st _ _ _ _ hP => by
      have hs := prodInnerFoldW_inv (pairWord (fstWord x) (pairWord (fstWord (sndWord x))
        (pairWord item (pairWord st (sndWord (sndWord (sndWord (sndWord x))))))))
      simp only [fstWord_pairWord, sndWord_pairWord] at hs
      exact gf2BasisStepInv_trans hP hs)).of_eq fun _ => rfl

/-- Look up the `idxW.length`-th layer in `layersW`. -/
def lookupLayerW (idxW layersW : Word) : Word :=
  fstWord (idxW.foldl (fun rem _ => sndWord rem) layersW)

private lemma core_lookupLayerW_of {fi fl : Word → Word}
    (hi : CorePolyTimeFn fi) (hl : CorePolyTimeFn fl) :
    CorePolyTimeFn (fun x => lookupLayerW (fi x) (fl x)) := by
  obtain ⟨Cl, Dl, _, hCl⟩ := core_out_bound hl
  exact core_fst_of (core_loopBits_bounded hi hl (core_snd_of (core_fst_of core_snd))
    (fun x acc => acc.length ≤ (fl x).length) Cl Dl (fun _ => le_rfl)
    fun x _ acc h => ⟨le_trans h (hCl x), le_trans (sndWord_length_le _) h⟩)

private lemma lookupLayerW_encode (k : Nat) (xs : List Word) :
    lookupLayerW (List.replicate k true) (encodePairList xs) = xs.getD k [] := by
  dsimp only [lookupLayerW]
  suffices h : ∀ (m : Nat) (ys : List Word),
      fstWord ((List.replicate m true).foldl (fun rem _ => sndWord rem) (encodePairList ys)) =
        ys.getD m [] from h k xs
  intro m
  induction m with
  | zero => intro ys; (cases ys <;> simp [encodePairList, fstWord_pairWord]); rfl
  | succ m ih =>
      intro ys
      cases ys with
      | nil =>
          simp only [encodePairList, List.replicate_succ, List.foldl_cons, sndWord]
          exact ih []
      | cons y ys' =>
          simp only [encodePairList, List.replicate_succ, List.foldl_cons, sndWord_pairWord,
            List.getD_cons_succ]
          exact ih ys'

/-- Outer product-degree fold over `[1..deg - 1]`, where
`p = pairWord (pairWord gatesW (pairWord constsW zeroVecW)) (pairWord degW (pairWord accLayersW d1ListW))`. -/
def prodOuterDegFoldW (p : Word) : Word :=
  let cfg := fstWord p
  let zeroVecW := sndWord (sndWord cfg)
  pairListStateFoldl (fun d₁W st u =>
    let cfg' := fstWord u
    let r₁ := sndWord u
    let degW := fstWord r₁
    let accLayersW := fstWord (sndWord r₁)
    let d₂W := dropPrefixU d₁W degW
    let vecs₁ := sndWord (lookupLayerW d₁W accLayersW)
    let vecs₂ := sndWord (lookupLayerW d₂W accLayersW)
    let isEqW := [d₁W == d₂W]
    prodMidFoldW (pairWord cfg' (pairWord isEqW (pairWord st (pairWord vecs₁ vecs₂)))))
    (sndWord (sndWord (sndWord p))) (pairWord zeroVecW (pairWord [] [])) p

private lemma prodOuterDegFoldW_inv (p : Word) :
    gf2BasisStepInv
      (pairWord (sndWord (sndWord (fstWord p))) (pairWord [] []))
      (sndWord (sndWord (fstWord p)))
      (prodOuterDegFoldW p) := by
  dsimp only [prodOuterDegFoldW, pairListStateFoldl]
  have hgen : ∀ (bits rem st : Word),
      gf2BasisStepInv (pairWord (sndWord (sndWord (fstWord p))) (pairWord [] []))
        (sndWord (sndWord (fstWord p))) st →
      gf2BasisStepInv (pairWord (sndWord (sndWord (fstWord p))) (pairWord [] []))
        (sndWord (sndWord (fstWord p)))
        (sndWord (bits.foldl (fun acc _ =>
          let r := fstWord acc; let s := sndWord acc
          if r.isEmpty then acc else pairWord (sndWord r)
            (prodMidFoldW (pairWord (fstWord p) (pairWord [fstWord r == dropPrefixU (fstWord r) (fstWord (sndWord p))]
              (pairWord s (pairWord (sndWord (lookupLayerW (fstWord r) (fstWord (sndWord (sndWord p)))))
                (sndWord (lookupLayerW (dropPrefixU (fstWord r) (fstWord (sndWord p)))
                  (fstWord (sndWord (sndWord p)))))))))))
          (pairWord rem st))) := by
    intro bits; induction bits with
    | nil => intro _ st h; simpa using h
    | cons _ _ ih =>
        intro rem st h
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ih [] st h
        | cons b rem' =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hs := prodMidFoldW_inv (pairWord (fstWord p)
              (pairWord [fstWord (b :: rem') == dropPrefixU (fstWord (b :: rem')) (fstWord (sndWord p))]
                (pairWord st (pairWord (sndWord (lookupLayerW (fstWord (b :: rem')) (fstWord (sndWord (sndWord p)))))
                  (sndWord (lookupLayerW (dropPrefixU (fstWord (b :: rem')) (fstWord (sndWord p)))
                    (fstWord (sndWord (sndWord p)))))))))
            simp only [fstWord_pairWord, sndWord_pairWord] at hs
            exact ih _ _ (gf2BasisStepInv_trans h hs)
  exact hgen _ _ _ (gf2BasisStepInv_refl _ _)

private lemma core_prodOuterDegFoldW : CorePolyTimeFn prodOuterDegFoldW := by
  let p_u := core_snd_of core_snd
  let p_cfg := core_fst_of p_u
  let p_r1 := core_snd_of p_u
  let p_deg := core_fst_of p_r1
  let p_acc := core_fst_of (core_snd_of p_r1)
  let p_d2 := core_dropPrefixU_of core_fst p_deg
  let p_v1 := core_snd_of (core_lookupLayerW_of core_fst p_acc)
  let p_v2 := core_snd_of (core_lookupLayerW_of p_d2 p_acc)
  let p_eq := core_eq core_fst p_d2
  let stepFn : Word → Word → Word → Word := fun d₁W st u =>
    let cfg' := fstWord u; let r₁ := sndWord u
    let degW := fstWord r₁; let accLayersW := fstWord (sndWord r₁)
    let d₂W := dropPrefixU d₁W degW
    let vecs₁ := sndWord (lookupLayerW d₁W accLayersW)
    let vecs₂ := sndWord (lookupLayerW d₂W accLayersW)
    prodMidFoldW (pairWord cfg' (pairWord [d₁W == d₂W] (pairWord st (pairWord vecs₁ vecs₂))))
  let hstep : CorePolyTimeFn
      (fun p => stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp core_prodMidFoldW
      (core_pair p_cfg (core_pair p_eq (core_pair (core_fst_of core_snd) (core_pair p_v1 p_v2))))).of_eq
      fun _ => rfl
  let p_zero := core_snd_of (core_snd_of (core_fst_of core_id))
  let p_init := core_pair p_zero (core_pair (core_const []) (core_const []))
  let p_xs := core_snd_of (core_snd_of (core_snd_of core_id))
  exact (core_pairListStateFoldl (itemStep := stepFn) p_xs p_init hstep
    (fun x st _ => gf2BasisStepInv
      (pairWord (sndWord (sndWord (fstWord x))) (pairWord [] []))
      (sndWord (sndWord (fstWord x))) st)
    48 2
    (fun _ => gf2BasisStepInv_refl _ _)
    (fun x st _ _ hP => by
      have hz : (sndWord (sndWord (fstWord x))).length ≤ x.length :=
        le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le x))
      have hlen := gf2BasisStepInv_len_le hP
      have hst0_len : (pairWord (sndWord (sndWord (fstWord x))) (pairWord [] [])).length ≤ 2 * x.length + 2 := by
        rw [pairWord_length, pairWord_length, List.length_nil]; omega
      have h1 : x.length ≤ (x.length + 1) ^ 2 :=
        le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide) _)
      have h2 : 1 ≤ (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      have hm : (2 * x.length + 2) * ((sndWord (sndWord (fstWord x))).length + 1) ≤
          2 * (x.length + 1) ^ 2 := by
        rw [Nat.pow_two]; nlinarith
      nlinarith)
    (fun x item st _ _ _ _ hP => by
      have hs := prodMidFoldW_inv (pairWord (fstWord x)
        (pairWord [item == dropPrefixU item (fstWord (sndWord x))]
          (pairWord st (pairWord
            (sndWord (lookupLayerW item (fstWord (sndWord (sndWord x)))))
            (sndWord (lookupLayerW (dropPrefixU item (fstWord (sndWord x)))
              (fstWord (sndWord (sndWord x)))))))))
      simp only [fstWord_pairWord, sndWord_pairWord] at hs
      exact gf2BasisStepInv_trans hP hs)).of_eq fun _ => rfl

/-- Build `[List.replicate s true, ..., List.replicate (s + k - 1) true]` from `(startCnt, countW)`. -/
def rangeFromW (startCnt countW : Word) : Word :=
  pairListReverseW (sndWord (sndWord (countW.foldl (fun st _ =>
    let rem := fstWord st
    let cnt := fstWord (sndWord st)
    let acc := sndWord (sndWord st)
    if rem.isEmpty then st
    else pairWord rem.tail (pairWord (true :: cnt) (pairWord cnt acc)))
    (pairWord countW (pairWord startCnt [])))))

private lemma core_rangeFromW_of {fs fc : Word → Word}
    (hs : CorePolyTimeFn fs) (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => rangeFromW (fs x) (fc x)) := by
  obtain ⟨Cs, Ds, _, hCs⟩ := core_out_bound hs
  obtain ⟨Cc, Dc, _, hCc⟩ := core_out_bound hc
  let step : Bool → Word → Word → Word := fun _ st _ =>
    let rem := fstWord st; let cnt := fstWord (sndWord st); let acc := sndWord (sndWord st)
    if rem.isEmpty then st else pairWord rem.tail (pairWord (true :: cnt) (pairWord cnt acc))
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let pst := core_fst_of core_snd
    let prem := core_fst_of pst; let pcnt := core_fst_of (core_snd_of pst)
    let pacc := core_snd_of (core_snd_of pst)
    exact (core_iteBoolW (core_isNil_of prem) pst
      (core_pair (core_tailW_of prem) (core_pair (core_consBit_of pcnt true) (core_pair pcnt pacc)))).of_eq
      fun _ => rfl
  let Din := max Ds Dc
  let Cin := Cs + Cc + 1
  let cB := 2 * Cin * Cin + 8 * Cin + 8
  have hfold := core_loopBits_bounded hc
    (core_pair hc (core_pair hs (core_const []))) hstep
    (fun x st => ∃ rem cnt acc, st = pairWord rem (pairWord cnt acc) ∧
      (fs x).length ≤ cnt.length ∧
      rem.length + cnt.length ≤ (fs x).length + (fc x).length ∧
      acc.length ≤ (cnt.length - (fs x).length) * (2 * ((fs x).length + (fc x).length) + 1))
    cB (2 * Din)
    (fun x => ⟨fc x, fs x, [], rfl, le_rfl, by omega, by simp⟩)
    (fun x _ st ⟨rem, cnt, acc, hst, hge, hrc, hacc⟩ => by
      subst hst
      have h1 : 1 ≤ (x.length + 1) ^ Din := Nat.pow_pos (Nat.succ_pos _)
      have h1_2 : 1 ≤ (x.length + 1) ^ (2 * Din) := Nat.pow_pos (Nat.succ_pos _)
      have hfs := le_trans (hCs x) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left Ds Dc)))
      have hfc := le_trans (hCc x) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right Ds Dc)))
      have hsum_le : (fs x).length + (fc x).length ≤ Cin * (x.length + 1) ^ Din := by
        dsimp only [Cin]
        have hmul : (Cs + Cc + 1) * (x.length + 1) ^ Din =
            Cs * (x.length + 1) ^ Din + Cc * (x.length + 1) ^ Din + (x.length + 1) ^ Din := by ring
        linarith
      have hcnt_le : cnt.length - (fs x).length ≤ (fs x).length + (fc x).length := by omega
      have hacc_le : acc.length ≤ 2 * Cin * Cin * (x.length + 1) ^ (2 * Din) + Cin * (x.length + 1) ^ Din := by
        calc acc.length ≤ (cnt.length - (fs x).length) * (2 * ((fs x).length + (fc x).length) + 1) := hacc
          _ ≤ (Cin * (x.length + 1) ^ Din) * (2 * (Cin * (x.length + 1) ^ Din) + 1) :=
              Nat.mul_le_mul (le_trans hcnt_le hsum_le) (by linarith)
          _ = 2 * Cin * Cin * ((x.length + 1) ^ Din * (x.length + 1) ^ Din) +
              Cin * (x.length + 1) ^ Din := by ring
          _ = 2 * Cin * Cin * (x.length + 1) ^ (2 * Din) + Cin * (x.length + 1) ^ Din := by
              rw [← Nat.pow_add, show Din + Din = 2 * Din by omega]
      have hpow_le : (x.length + 1) ^ Din ≤ (x.length + 1) ^ (2 * Din) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hbd : (pairWord rem (pairWord cnt acc)).length ≤ cB * (x.length + 1) ^ (2 * Din) := by
        rw [pairWord_length, pairWord_length]
        dsimp only [cB]
        nlinarith
      refine ⟨hbd, ?_⟩
      dsimp only [step]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], cnt, acc, rfl, hge, hrc, hacc⟩
      | cons _ rem' =>
          refine ⟨rem', true :: cnt, pairWord cnt acc, rfl,
            by simp only [List.length_cons]; omega,
            by simp only [List.length_cons] at hrc ⊢; omega, ?_⟩
          rw [pairWord_length, List.length_cons]
          have hsub : cnt.length + 1 - (fs x).length = (cnt.length - (fs x).length) + 1 := by omega
          rw [hsub, Nat.add_mul, Nat.one_mul]
          omega)
  exact (core_pairListReverseW_of (core_snd_of (core_snd_of hfold))).of_eq fun _ => rfl

private lemma rangeFromW_eq (s k : Nat) :
    rangeFromW (List.replicate s true) (List.replicate k true) =
      encodePairList ((List.range k).map fun j => List.replicate (s + j) true) := by
  dsimp only [rangeFromW]
  have hgen : ∀ (m c : Nat) (acc : List Word),
      ((List.replicate m true).foldl (fun st _ =>
        let rem := fstWord st; let cnt := fstWord (sndWord st); let acc' := sndWord (sndWord st)
        if rem.isEmpty then st else pairWord rem.tail (pairWord (true :: cnt) (pairWord cnt acc')))
        (pairWord (List.replicate m true) (pairWord (List.replicate c true) (encodePairList acc)))) =
      pairWord [] (pairWord (List.replicate (c + m) true)
        (encodePairList (((List.range m).map fun j => List.replicate (c + j) true).reverse ++ acc))) := by
    intro m
    induction m with
    | zero => intro c acc; simp
    | succ m ih =>
        intro c acc
        simp only [List.replicate_succ, List.foldl_cons, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        have htu : true :: List.replicate c true = List.replicate (c + 1) true :=
          (List.replicate_succ (a := true) (n := c)).symm
        rw [htu, show pairWord (List.replicate c true) (encodePairList acc) =
          encodePairList (List.replicate c true :: acc) from rfl, ih (c + 1) (List.replicate c true :: acc)]
        have hr : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
        rw [hr, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
          Nat.add_zero, show c + 1 + m = c + (m + 1) by omega]
        have hmap : List.map (fun j => List.replicate (c + 1 + j) true) (List.range m) =
            List.map (fun j => List.replicate (c + j) true) ((List.range m).map (· + 1)) := by
          rw [List.map_map]
          exact List.map_congr_left fun j _ => by dsimp; congr 1; omega
        rw [hmap]
        rfl
  have h0 := hgen k s []
  simp only [show encodePairList [] = ([] : Word) from rfl] at h0
  rw [h0, sndWord_pairWord, sndWord_pairWord, pairListReverseW_encode, List.append_nil,
    List.reverse_reverse]

/-- Build the `(d + 1)`-layer `(basisW, vecsW)` pair-list matching `whiteBoxLayersGo`, where
`p = pairWord dW (pairWord gatesW (pairWord constsW (pairWord nW zeroVecW)))`. -/
def layersBuildW (p : Word) : Word :=
  let dW := fstWord p
  let r₁ := sndWord p
  let gatesW := fstWord r₁
  let r₂ := sndWord r₁
  let constsW := fstWord r₂
  let r₃ := sndWord r₂
  let nW := fstWord r₃
  let zeroVecW := sndWord r₃
  let cfg := pairWord gatesW (pairWord constsW zeroVecW)
  sndWord (sndWord ((true :: dW).foldl (fun st _ =>
    let rem := fstWord st
    let degW := fstWord (sndWord st)
    let accLayers := sndWord (sndWord st)
    if rem.isEmpty then st
    else
      let newLayer :=
        if degW.isEmpty then pairWord [] []
        else if degW.tail.isEmpty then
          sndWord (leafLayerFoldW (pairWord cfg (pairWord (pairWord zeroVecW (pairWord [] [])) (rangeFromW [] nW))))
        else
          sndWord (prodOuterDegFoldW (pairWord cfg (pairWord degW (pairWord accLayers (rangeFromW [true] degW.tail)))))
      pairWord rem.tail (pairWord (true :: degW) (pairListConcatW accLayers (pairWord newLayer []))))
    (pairWord (true :: dW) (pairWord [] []))))

private lemma leafLayerFoldW_inv (p : Word) :
    gf2BasisStepInv
      (fstWord (sndWord p))
      (sndWord (sndWord (fstWord p)))
      (leafLayerFoldW p) := by
  dsimp only [leafLayerFoldW, pairListStateFoldl]
  have hgen : ∀ (bits rem st : Word),
      gf2BasisStepInv (fstWord (sndWord p)) (sndWord (sndWord (fstWord p))) st →
      gf2BasisStepInv (fstWord (sndWord p)) (sndWord (sndWord (fstWord p)))
        (sndWord (bits.foldl (fun a _ =>
          let r' := fstWord a; let s' := sndWord a
          if r'.isEmpty then a else pairWord (sndWord r')
            (insertBasisVecGF2W s'
              (evalLeafGateVecGF2W
                (pairWord (fstWord (fstWord p)) (pairWord (fstWord (sndWord (fstWord p))) (fstWord r'))))
              (sndWord (sndWord (fstWord p)))))
          (pairWord rem st))) := by
    intro bits; induction bits with
    | nil => intro _ s hs; simpa using hs
    | cons _ _ ihb =>
        intro r s hs
        simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord]
        cases r with
        | nil => simp only [List.isEmpty_nil, ↓reduceIte]; exact ihb [] s hs
        | cons _ _ =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            exact ihb _ _ (gf2BasisStepInv_insert hs)
  exact hgen _ _ _ (gf2BasisStepInv_refl _ _)

private lemma core_layersBuildW : CorePolyTimeFn layersBuildW := by
  let p_u := core_snd_of core_snd
  let p_d := core_fst_of p_u
  let p_r1 := core_snd_of p_u
  let p_gates := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_consts := core_fst_of p_r2
  let p_r3 := core_snd_of p_r2
  let p_n := core_fst_of p_r3
  let p_zero := core_snd_of p_r3
  let p_cfg := core_pair p_gates (core_pair p_consts p_zero)
  let p_st := core_fst_of core_snd
  let p_rem := core_fst_of p_st
  let p_deg := core_fst_of (core_snd_of p_st)
  let p_acc := core_snd_of (core_snd_of p_st)
  let p_leaf := core_snd_of (core_comp core_leafLayerFoldW
    (core_pair p_cfg (core_pair (core_pair p_zero (core_pair (core_const []) (core_const [])))
      (core_rangeFromW_of (core_const []) p_n))))
  let p_prod := core_snd_of (core_comp core_prodOuterDegFoldW
    (core_pair p_cfg (core_pair p_deg (core_pair p_acc
      (core_rangeFromW_of (core_const [true]) (core_tailW_of p_deg))))))
  let p_newLayer := core_iteBoolW (core_isNil_of p_deg) (core_const (pairWord [] []))
    (core_iteBoolW (core_isNil_of (core_tailW_of p_deg)) p_leaf p_prod)
  let step : Bool → Word → Word → Word := fun _ st x =>
    let r₁ := sndWord x
    let gatesW := fstWord r₁; let r₂ := sndWord r₁
    let constsW := fstWord r₂; let r₃ := sndWord r₂
    let nW := fstWord r₃; let zeroVecW := sndWord r₃
    let cfg := pairWord gatesW (pairWord constsW zeroVecW)
    let rem := fstWord st; let degW := fstWord (sndWord st); let accLayers := sndWord (sndWord st)
    if rem.isEmpty then st
    else
      let newLayer :=
        if degW.isEmpty then pairWord [] []
        else if degW.tail.isEmpty then
          sndWord (leafLayerFoldW (pairWord cfg (pairWord (pairWord zeroVecW (pairWord [] [])) (rangeFromW [] nW))))
        else
          sndWord (prodOuterDegFoldW (pairWord cfg (pairWord degW (pairWord accLayers (rangeFromW [true] degW.tail)))))
      pairWord rem.tail (pairWord (true :: degW) (pairListConcatW accLayers (pairWord newLayer [])))
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBoolW (core_isNil_of p_rem) p_st
      (core_pair (core_tailW_of p_rem)
        (core_pair (core_consBit_of p_deg true)
          (core_pairListConcatW_of p_acc (core_pair p_newLayer (core_const [])))))).of_eq fun _ => rfl
  let cB := 120
  have hfold := core_loopBits_bounded (stepFn := step) (core_consBit_of core_fst true)
    (core_pair (core_consBit_of core_fst true) (core_pair (core_const []) (core_const [])))
    hstep
    (fun x st => ∃ rem degW acc, st = pairWord rem (pairWord degW acc) ∧
      rem.length + degW.length ≤ (fstWord x).length + 1 ∧
      acc.length ≤ degW.length * (64 * (x.length + 1) ^ 2 + 35))
    cB 3
    (fun x => ⟨true :: fstWord x, [], [], rfl, by simp, by simp⟩)
    (fun x _ st ⟨rem, degW, acc, hst, hrd, ha⟩ => by
      subst hst
      have hdx : (fstWord x).length ≤ x.length := fstWord_length_le x
      have hdeg_le : degW.length ≤ x.length + 1 := by omega
      have h1 : 1 ≤ (x.length + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
      have hcube : degW.length * (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 := by
        rw [show (x.length + 1) ^ 3 = (x.length + 1) * (x.length + 1) ^ 2 by ring]
        exact Nat.mul_le_mul_right _ hdeg_le
      have hx1' : x.length + 1 ≤ (x.length + 1) ^ 3 := Nat.le_self_pow (by decide) _
      have ha_le : acc.length ≤ 64 * (x.length + 1) ^ 3 + 35 * (x.length + 1) := by
        calc acc.length ≤ degW.length * (64 * (x.length + 1) ^ 2 + 35) := ha
          _ = 64 * (degW.length * (x.length + 1) ^ 2) + 35 * degW.length := by ring
          _ ≤ 64 * (x.length + 1) ^ 3 + 35 * (x.length + 1) := by gcongr
      have hbd : (pairWord rem (pairWord degW acc)).length ≤ cB * (x.length + 1) ^ 3 := by
        rw [pairWord_length, pairWord_length]
        dsimp only [cB]; nlinarith
      refine ⟨hbd, ?_⟩
      dsimp only [step]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], degW, acc, rfl, hrd, ha⟩
      | cons _ rem' =>
          let cfg := pairWord (fstWord (sndWord x))
            (pairWord (fstWord (sndWord (sndWord x))) (sndWord (sndWord (sndWord (sndWord x)))))
          let zeroVecW := sndWord (sndWord (sndWord (sndWord x)))
          have hz_le : zeroVecW.length ≤ x.length :=
            le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _)
              (le_trans (sndWord_length_le _) (sndWord_length_le x)))
          have hst0_len : (pairWord zeroVecW (pairWord [] [])).length ≤ 2 * x.length + 2 := by
            rw [pairWord_length, pairWord_length, List.length_nil]; omega
          let newL := if degW.isEmpty then pairWord [] []
            else if degW.tail.isEmpty then
              sndWord (leafLayerFoldW (pairWord cfg (pairWord (pairWord zeroVecW (pairWord [] []))
                (rangeFromW [] (fstWord (sndWord (sndWord (sndWord x))))))))
            else
              sndWord (prodOuterDegFoldW (pairWord cfg (pairWord degW (pairWord acc
                (rangeFromW [true] degW.tail)))))
          have hnew_bd : newL.length ≤ 32 * (x.length + 1) ^ 2 + 16 := by
            dsimp only [newL]
            split_ifs
            · simp only [pairWord_length, List.length_nil]
              have : 1 ≤ (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
              nlinarith
            · have hinv := leafLayerFoldW_inv
                (pairWord cfg (pairWord (pairWord zeroVecW (pairWord [] []))
                  (rangeFromW [] (fstWord (sndWord (sndWord (sndWord x)))))))
              simp only [cfg, fstWord_pairWord, sndWord_pairWord] at hinv
              have hlen := gf2BasisStepInv_len_le hinv
              have hsnd := sndWord_length_le
                (leafLayerFoldW (pairWord cfg (pairWord (pairWord zeroVecW (pairWord [] []))
                  (rangeFromW [] (fstWord (sndWord (sndWord (sndWord x))))))))
              have hm : (pairWord zeroVecW (pairWord [] [])).length * (zeroVecW.length + 1) ≤
                  2 * (x.length + 1) ^ 2 := by
                rw [Nat.pow_two]; nlinarith
              nlinarith
            · have hinv := prodOuterDegFoldW_inv
                (pairWord cfg (pairWord degW (pairWord acc (rangeFromW [true] degW.tail))))
              simp only [cfg, fstWord_pairWord, sndWord_pairWord] at hinv
              have hlen := gf2BasisStepInv_len_le hinv
              have hsnd := sndWord_length_le
                (prodOuterDegFoldW (pairWord cfg (pairWord degW (pairWord acc (rangeFromW [true] degW.tail)))))
              have hm : (pairWord zeroVecW (pairWord [] [])).length * (zeroVecW.length + 1) ≤
                  2 * (x.length + 1) ^ 2 := by
                rw [Nat.pow_two]; nlinarith
              nlinarith
          have hcat := pairListConcatW_length_le acc (pairWord newL [])
          rw [pairWord_length, List.length_nil] at hcat
          refine ⟨rem', true :: degW, pairListConcatW acc (pairWord newL []), rfl,
            by simp only [List.length_cons] at hrd ⊢; omega, ?_⟩
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega)
  exact (core_snd_of (core_snd_of hfold)).of_eq fun _ => rfl

private lemma encodeGF2Vec_inj {W : Nat} {u v : Fin W → ZMod 2}
    (h : encodeGF2Vec u = encodeGF2Vec v) : u = v := by
  funext j
  have hj := congrArg (getBitW (List.replicate j.val true)) h
  rw [getBitW_encodeGF2Vec, getBitW_encodeGF2Vec] at hj
  simp only [vecGetD, j.isLt, ↓reduceDIte] at hj
  rcases zmod2_cases (u j) with hu | hu <;> rcases zmod2_cases (v j) with hv | hv <;>
    simp_all [gf2ToBool_zero, gf2ToBool_one]

private lemma gf2_insertBasisVec_fst {W : Nat} (st : LayerBasis (ZMod 2) W) (v : Fin W → ZMod 2) :
    (insertBasisVec st v).1 = insertVec st.1 v := by
  dsimp only [insertBasisVec, insertVec]
  cases findPivot? (reduceVec st.1 v) <;> rfl

private lemma foldl_insertBasisVec_valid {F : Type} [Field F] [DecidableEq F] {α : Type} {W : Nat}
    (f : α → Fin W → F) (xs : List α) (st : LayerBasis F W) (hB : ValidBasis st.1) :
    ValidBasis (xs.foldl (fun cur x => insertBasisVec cur (f x)) st).1 := by
  induction xs generalizing st with
  | nil => exact hB
  | cons x xs ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_
      dsimp only [insertBasisVec, insertVec]
      cases hp : findPivot? (reduceVec st.1 (f x)) with
      | none => exact hB
      | some p =>
          have hv := validBasis_insertVec hB (f x)
          dsimp only [insertVec] at hv
          rw [hp] at hv
          exact hv

private lemma leafLayerFoldW_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n) :
    let consts := evalNonAssocConstPart [] C.gates
    let cfg := pairWord (encodePairList (C.gates.map encodeGF2Gate))
      (pairWord (consts.map gf2ToBool) (List.replicate C.size false))
    let stLeaf := (List.finRange n).foldl (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], [])
    leafLayerFoldW (pairWord cfg
      (pairWord (pairWord (List.replicate C.size false) (pairWord [] [])) (rangeFromW [] (List.replicate n true)))) =
      pairWord (List.replicate (C.size - stLeaf.1.length) false)
        (pairWord (encodeGF2Basis stLeaf.1) (encodePairList (stLeaf.2.map encodeGF2Vec))) := by
  intro consts cfg stLeaf
  have hrng : rangeFromW [] (List.replicate n true) =
      encodePairList ((List.finRange n).map fun i => List.replicate i.val true) := by
    have h0 := rangeFromW_eq 0 n
    simp only [List.replicate_zero, Nat.zero_add] at h0
    rw [h0]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      rfl
  dsimp only [leafLayerFoldW]
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [hrng, pairListStateFoldl_encode, List.foldl_map]
  simp only [cfg, fstWord_pairWord, sndWord_pairWord]
  have hgen : ∀ (is : List (Fin n)) (st : LayerBasis (ZMod 2) C.size),
      ValidBasis st.1 →
      is.foldl (fun cur i =>
        insertBasisVecGF2W cur
          (evalLeafGateVecGF2W (pairWord (encodePairList (C.gates.map encodeGF2Gate))
            (pairWord (consts.map gf2ToBool) (List.replicate i.val true))))
          (List.replicate C.size false))
        (pairWord (List.replicate (C.size - st.1.length) false)
          (pairWord (encodeGF2Basis st.1) (encodePairList (st.2.map encodeGF2Vec)))) =
      pairWord (List.replicate (C.size -
          (is.foldl (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) st).1.length) false)
        (pairWord
          (encodeGF2Basis (is.foldl (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) st).1)
          (encodePairList
            ((is.foldl (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) st).2.map
              encodeGF2Vec))) := by
    intro is
    induction is with
    | nil => intro st _; rfl
    | cons i is' ih =>
        intro st hB
        simp only [List.foldl_cons]
        rw [evalLeafGateVecGF2W_encode, insertBasisVecGF2W_encode C st hB]
        have hB1 : ValidBasis (insertBasisVec st (evalLeafGateVec C consts i)).1 := by
          rw [gf2_insertBasisVec_fst]; exact validBasis_insertVec hB _
        exact ih _ hB1
  exact hgen (List.finRange n) ([], []) validBasis_nil

private lemma prodInnerFoldW_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n)
    (d₁ d₂ : Nat) (vL : Fin C.size → ZMod 2)
    (vs₂ : List (Fin C.size → ZMod 2)) (st : LayerBasis (ZMod 2) C.size) (hB : ValidBasis st.1) :
    let consts := evalNonAssocConstPart [] C.gates
    let cfg := pairWord (encodePairList (C.gates.map encodeGF2Gate))
      (pairWord (consts.map gf2ToBool) (List.replicate C.size false))
    let encSt := pairWord (List.replicate (C.size - st.1.length) false)
      (pairWord (encodeGF2Basis st.1) (encodePairList (st.2.map encodeGF2Vec)))
    let fin := vs₂.foldl (fun cur₂ vR =>
      insertBasisVec cur₂ (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) st
    prodInnerFoldW (pairWord cfg (pairWord [decide (d₁ = d₂)]
        (pairWord (encodeGF2Vec vL) (pairWord encSt (encodePairList (vs₂.map encodeGF2Vec)))))) =
      pairWord (List.replicate (C.size - fin.1.length) false)
        (pairWord (encodeGF2Basis fin.1) (encodePairList (fin.2.map encodeGF2Vec))) := by
  intro consts cfg encSt fin
  dsimp only [prodInnerFoldW]
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [pairListStateFoldl_encode, List.foldl_map]
  simp only [cfg, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  have hgen : ∀ (vs : List (Fin C.size → ZMod 2)) (cur : LayerBasis (ZMod 2) C.size),
      ValidBasis cur.1 →
      vs.foldl (fun stW vR =>
        insertBasisVecGF2W stW
          (evalProdGateVecGF2W (pairWord (pairWord (encodePairList (C.gates.map encodeGF2Gate))
              (consts.map gf2ToBool))
            (pairWord [decide (d₁ = d₂) && (encodeGF2Vec vL == encodeGF2Vec vR)]
              (pairWord (encodeGF2Vec vL) (encodeGF2Vec vR)))))
          (List.replicate C.size false))
        (pairWord (List.replicate (C.size - cur.1.length) false)
          (pairWord (encodeGF2Basis cur.1) (encodePairList (cur.2.map encodeGF2Vec)))) =
      pairWord (List.replicate (C.size -
          (vs.foldl (fun cur₂ vR => insertBasisVec cur₂
            (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur).1.length) false)
        (pairWord
          (encodeGF2Basis (vs.foldl (fun cur₂ vR => insertBasisVec cur₂
            (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur).1)
          (encodePairList
            ((vs.foldl (fun cur₂ vR => insertBasisVec cur₂
              (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur).2.map
              encodeGF2Vec))) := by
    intro vs
    induction vs with
    | nil => intro cur _; rfl
    | cons vR vs' ih =>
        intro cur hBc
        simp only [List.foldl_cons]
        have his : (encodeGF2Vec vL == encodeGF2Vec vR) = decide (vL = vR) := by
          by_cases heq : vL = vR
          · subst heq; simp
          · have hne : encodeGF2Vec vL ≠ encodeGF2Vec vR := fun h => heq (encodeGF2Vec_inj h)
            simp [hne, heq]
        rw [his, evalProdGateVecGF2W_encode, insertBasisVecGF2W_encode C cur hBc]
        exact ih _ (by rw [gf2_insertBasisVec_fst]; exact validBasis_insertVec hBc _)
  exact hgen vs₂ st hB

private lemma prodMidFoldW_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n)
    (d₁ d₂ : Nat) (vs₁ vs₂ : List (Fin C.size → ZMod 2))
    (st : LayerBasis (ZMod 2) C.size) (hB : ValidBasis st.1) :
    let consts := evalNonAssocConstPart [] C.gates
    let cfg := pairWord (encodePairList (C.gates.map encodeGF2Gate))
      (pairWord (consts.map gf2ToBool) (List.replicate C.size false))
    let encSt := pairWord (List.replicate (C.size - st.1.length) false)
      (pairWord (encodeGF2Basis st.1) (encodePairList (st.2.map encodeGF2Vec)))
    let fin := vs₁.foldl (fun cur₁ vL =>
      vs₂.foldl (fun cur₂ vR =>
        insertBasisVec cur₂ (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) st
    prodMidFoldW (pairWord cfg (pairWord [decide (d₁ = d₂)] (pairWord encSt
        (pairWord (encodePairList (vs₁.map encodeGF2Vec)) (encodePairList (vs₂.map encodeGF2Vec)))))) =
      pairWord (List.replicate (C.size - fin.1.length) false)
        (pairWord (encodeGF2Basis fin.1) (encodePairList (fin.2.map encodeGF2Vec))) := by
  intro consts cfg encSt fin
  dsimp only [prodMidFoldW]
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [pairListStateFoldl_encode, List.foldl_map]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hgen : ∀ (xs : List (Fin C.size → ZMod 2)) (cur : LayerBasis (ZMod 2) C.size),
      ValidBasis cur.1 →
      xs.foldl (fun stW vL =>
        prodInnerFoldW (pairWord cfg (pairWord [decide (d₁ = d₂)]
          (pairWord (encodeGF2Vec vL) (pairWord stW (encodePairList (vs₂.map encodeGF2Vec)))))))
        (pairWord (List.replicate (C.size - cur.1.length) false)
          (pairWord (encodeGF2Basis cur.1) (encodePairList (cur.2.map encodeGF2Vec)))) =
      pairWord (List.replicate (C.size -
          (xs.foldl (fun cur₁ vL => vs₂.foldl (fun cur₂ vR => insertBasisVec cur₂
            (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur).1.length) false)
        (pairWord
          (encodeGF2Basis (xs.foldl (fun cur₁ vL => vs₂.foldl (fun cur₂ vR => insertBasisVec cur₂
            (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur).1)
          (encodePairList
            ((xs.foldl (fun cur₁ vL => vs₂.foldl (fun cur₂ vR => insertBasisVec cur₂
              (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur).2.map
              encodeGF2Vec))) := by
    intro xs
    induction xs with
    | nil => intro cur _; rfl
    | cons vL xs' ih =>
        intro cur hBc
        simp only [List.foldl_cons]
        rw [prodInnerFoldW_encode C d₁ d₂ vL vs₂ cur hBc]
        exact ih _ (foldl_insertBasisVec_valid _ vs₂ cur hBc)
  exact hgen vs₁ st hB

private lemma dropPrefixU_replicate (a b : Nat) :
    dropPrefixU (List.replicate a true) (List.replicate b true) = List.replicate (b - a) true := by
  rw [dropPrefixU_eq_drop, List.length_replicate, List.drop_replicate]

private lemma prodOuterDegFoldW_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n)
    (k : Nat) (acc : List (LayerBasis (ZMod 2) C.size)) (hacc : acc.length = k + 2) :
    let consts := evalNonAssocConstPart [] C.gates
    let cfg := pairWord (encodePairList (C.gates.map encodeGF2Gate))
      (pairWord (consts.map gf2ToBool) (List.replicate C.size false))
    let encL : LayerBasis (ZMod 2) C.size → Word := fun st =>
      pairWord (encodeGF2Basis st.1) (encodePairList (st.2.map encodeGF2Vec))
    let fin := ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
      let d₂ := acc.length - d₁
      let vecs₁ := (acc.getD d₁ ([], [])).2
      let vecs₂ := (acc.getD d₂ ([], [])).2
      vecs₁.foldl (fun cur₁ vL =>
        vecs₂.foldl (fun cur₂ vR =>
          insertBasisVec cur₂ (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR))))
          cur₁) cur) ([], [])
    prodOuterDegFoldW (pairWord cfg (pairWord (List.replicate (k + 2) true)
        (pairWord (encodePairList (acc.map encL)) (rangeFromW [true] (List.replicate (k + 1) true))))) =
      pairWord (List.replicate (C.size - fin.1.length) false)
        (pairWord (encodeGF2Basis fin.1) (encodePairList (fin.2.map encodeGF2Vec))) := by
  intro consts cfg encL fin
  have hrng : rangeFromW [true] (List.replicate (k + 1) true) =
      encodePairList (((List.range (k + 1)).map (· + 1)).map fun d₁ => List.replicate d₁ true) := by
    have h0 := rangeFromW_eq 1 (k + 1)
    simp only [List.replicate_one] at h0
    rw [h0, List.map_map]
    congr 1
    exact List.map_congr_left fun j _ => by dsimp; congr 1; omega
  dsimp only [prodOuterDegFoldW]
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [hrng, pairListStateFoldl_encode, List.foldl_map]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hgen : ∀ (ds : List Nat) (cur : LayerBasis (ZMod 2) C.size),
      (∀ d₁ ∈ ds, 1 ≤ d₁ ∧ d₁ < acc.length) → ValidBasis cur.1 →
      ds.foldl (fun stW d₁ =>
        let d₂W := dropPrefixU (List.replicate d₁ true) (List.replicate (k + 2) true)
        let vecs₁ := sndWord (lookupLayerW (List.replicate d₁ true) (encodePairList (acc.map encL)))
        let vecs₂ := sndWord (lookupLayerW d₂W (encodePairList (acc.map encL)))
        let isEqW := [List.replicate d₁ true == d₂W]
        prodMidFoldW (pairWord cfg (pairWord isEqW (pairWord stW (pairWord vecs₁ vecs₂)))))
        (pairWord (List.replicate (C.size - cur.1.length) false)
          (pairWord (encodeGF2Basis cur.1) (encodePairList (cur.2.map encodeGF2Vec)))) =
      pairWord (List.replicate (C.size -
          (ds.foldl (fun cur' d₁ =>
            let d₂ := acc.length - d₁
            let vecs₁ := (acc.getD d₁ ([], [])).2
            let vecs₂ := (acc.getD d₂ ([], [])).2
            vecs₁.foldl (fun cur₁ vL => vecs₂.foldl (fun cur₂ vR => insertBasisVec cur₂
              (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur') cur).1.length)
          false)
        (pairWord
          (encodeGF2Basis (ds.foldl (fun cur' d₁ =>
            let d₂ := acc.length - d₁
            let vecs₁ := (acc.getD d₁ ([], [])).2
            let vecs₂ := (acc.getD d₂ ([], [])).2
            vecs₁.foldl (fun cur₁ vL => vecs₂.foldl (fun cur₂ vR => insertBasisVec cur₂
              (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur') cur).1)
          (encodePairList
            ((ds.foldl (fun cur' d₁ =>
              let d₂ := acc.length - d₁
              let vecs₁ := (acc.getD d₁ ([], [])).2
              let vecs₂ := (acc.getD d₂ ([], [])).2
              vecs₁.foldl (fun cur₁ vL => vecs₂.foldl (fun cur₂ vR => insertBasisVec cur₂
                (evalProdGateVec C consts vL vR (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur') cur).2.map
              encodeGF2Vec))) := by
    intro ds
    induction ds with
    | nil => intro cur _ _; rfl
    | cons d₁ ds' ih =>
        intro cur hds hBc
        simp only [List.foldl_cons]
        have hd₁ := hds d₁ List.mem_cons_self
        have hd₂ : acc.length - d₁ < acc.length := by omega
        have hget1 : lookupLayerW (List.replicate d₁ true) (encodePairList (acc.map encL)) =
            encL (acc.getD d₁ ([], [])) := by
          rw [lookupLayerW_encode]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hd₁.2]
          rfl
        have hget2 : lookupLayerW (List.replicate (k + 2 - d₁) true) (encodePairList (acc.map encL)) =
            encL (acc.getD (acc.length - d₁) ([], [])) := by
          rw [lookupLayerW_encode, ← hacc]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hd₂]
          rfl
        have heqw : (List.replicate d₁ true == List.replicate (k + 2 - d₁) true) =
            decide (d₁ = acc.length - d₁) := by
          rw [← hacc]
          by_cases heq : d₁ = acc.length - d₁
          · simp only [← heq, beq_self_eq_true, decide_true]
          · have hne : List.replicate d₁ true ≠ List.replicate (acc.length - d₁) true := by
              intro h; exact heq (by simpa using congrArg List.length h)
            simp [hne, heq]
        rw [dropPrefixU_replicate, hget1, hget2, heqw]
        simp only [encL, sndWord_pairWord]
        rw [prodMidFoldW_encode C d₁ (acc.length - d₁)
          (acc.getD d₁ ([], [])).2 (acc.getD (acc.length - d₁) ([], [])).2 cur hBc]
        have hBv : ValidBasis ((acc.getD d₁ ([], [])).2.foldl (fun cur₁ vL =>
            (acc.getD (acc.length - d₁) ([], [])).2.foldl (fun cur₂ vR =>
              insertBasisVec cur₂ (evalProdGateVec C consts vL vR
                (decide (d₁ = acc.length - d₁) && decide (vL = vR)))) cur₁) cur).1 := by
          have hs : ∀ (vs : List (Fin C.size → ZMod 2)) (c : LayerBasis (ZMod 2) C.size),
              ValidBasis c.1 →
              ValidBasis (vs.foldl (fun cur₁ vL =>
                (acc.getD (acc.length - d₁) ([], [])).2.foldl (fun cur₂ vR =>
                  insertBasisVec cur₂ (evalProdGateVec C consts vL vR
                    (decide (d₁ = acc.length - d₁) && decide (vL = vR)))) cur₁) c).1 := by
            intro vs
            induction vs with
            | nil => intro c hc; exact hc
            | cons _ _ ihv =>
                intro c hc; simp only [List.foldl_cons]
                exact ihv _ (foldl_insertBasisVec_valid _ _ c hc)
          exact hs _ cur hBc
        exact ih _ (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hBv
  have hcongr := hgen ((List.range (k + 1)).map (· + 1)) ([], [])
    (fun d₁ hd₁ => by rcases List.mem_map.mp hd₁ with ⟨x, hx, rfl⟩; rw [List.mem_range] at hx; omega)
    validBasis_nil
  have hzero : sndWord (sndWord cfg) = List.replicate C.size false := by
    simp only [cfg, sndWord_pairWord]
  have hinit_eq : pairWord (List.replicate C.size false) (pairWord [] []) =
      pairWord (List.replicate (C.size - ([] : PivotBasis (ZMod 2) C.size).length) false)
        (pairWord (encodeGF2Basis ([] : PivotBasis (ZMod 2) C.size))
          (encodePairList (([] : List (Fin C.size → ZMod 2)).map encodeGF2Vec))) := rfl
  rw [hzero, hinit_eq]
  exact hcongr

private lemma evalNonAssocConstPart_len {F : Type} [CommSemiring F] {n : Nat}
    (cs : List F) (gs : List (NonAssocGate F n)) :
    (evalNonAssocConstPart cs gs).length = cs.length + gs.length := by
  induction gs generalizing cs with
  | nil => simp [evalNonAssocConstPart]
  | cons _ _ ih => simp only [evalNonAssocConstPart]; rw [ih]; simp [List.length_cons]; omega

private lemma layersBuildW_encode {n : Nat} (C : NonAssocArithCircuit (ZMod 2) n)
    (_hwf : C.WellFormed = true) (d : Nat) :
    let consts := evalNonAssocConstPart [] C.gates
    let layers := whiteBoxLayersGo C consts (d + 1) []
    layersBuildW (pairWord (List.replicate d true)
      (pairWord (encodePairList (C.gates.map encodeGF2Gate))
        (pairWord (consts.map gf2ToBool)
          (pairWord (List.replicate n true) (List.replicate C.size false))))) =
      encodePairList (layers.map fun st =>
        pairWord (encodeGF2Basis st.1) (encodePairList (st.2.map encodeGF2Vec))) := by
  intro consts layers
  dsimp only [layersBuildW]
  simp only [fstWord_pairWord, sndWord_pairWord]
  let encLayer : LayerBasis (ZMod 2) C.size → Word := fun st =>
    pairWord (encodeGF2Basis st.1) (encodePairList (st.2.map encodeGF2Vec))
  let cfg := pairWord (encodePairList (C.gates.map encodeGF2Gate))
    (pairWord (consts.map gf2ToBool) (List.replicate C.size false))
  let step : Word → Word := fun st =>
    let rem := fstWord st
    let degW := fstWord (sndWord st)
    let accLayers := sndWord (sndWord st)
    if rem.isEmpty then st
    else
      let newLayer :=
        if degW.isEmpty then pairWord [] []
        else if degW.tail.isEmpty then
          sndWord (leafLayerFoldW (pairWord cfg
            (pairWord (pairWord (List.replicate C.size false) (pairWord [] []))
              (rangeFromW [] (List.replicate n true)))))
        else
          sndWord (prodOuterDegFoldW (pairWord cfg
            (pairWord degW (pairWord accLayers (rangeFromW [true] degW.tail)))))
      pairWord rem.tail (pairWord (true :: degW) (pairListConcatW accLayers (pairWord newLayer [])))
  have hgen : ∀ (rem : Nat) (acc : List (LayerBasis (ZMod 2) C.size)),
      (List.replicate rem true).foldl (fun a _ => step a)
        (pairWord (List.replicate rem true)
          (pairWord (List.replicate acc.length true) (encodePairList (acc.map encLayer)))) =
      pairWord [] (pairWord (List.replicate (acc.length + rem) true)
        (encodePairList ((whiteBoxLayersGo C consts rem acc).map encLayer))) := by
    intro rem
    induction rem with
    | zero => intro acc; simp [whiteBoxLayersGo]
    | succ rem' ih =>
        intro acc
        simp only [List.replicate_succ, List.foldl_cons, whiteBoxLayersGo]
        have hstep_eq : step (pairWord (true :: List.replicate rem' true)
            (pairWord (List.replicate acc.length true) (encodePairList (acc.map encLayer)))) =
            pairWord (List.replicate rem' true)
              (pairWord (List.replicate (acc.length + 1) true)
                (encodePairList ((acc ++ [match acc.length with
                  | 0 => ([], [])
                  | 1 => (List.finRange n).foldl
                      (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], [])
                  | k + 2 => ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
                      let d₂ := acc.length - d₁
                      let vecs₁ := (acc.getD d₁ ([], [])).2
                      let vecs₂ := (acc.getD d₂ ([], [])).2
                      vecs₁.foldl (fun cur₁ vL =>
                        vecs₂.foldl (fun cur₂ vR =>
                          insertBasisVec cur₂ (evalProdGateVec C consts vL vR
                            (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur) ([], [])]).map encLayer))) := by
          dsimp only [step]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons]
          have hdeg_rep : true :: List.replicate acc.length true = List.replicate (acc.length + 1) true :=
            (List.replicate_succ (a := true) (n := acc.length)).symm
          rw [hdeg_rep]
          have hnewL :
              (if (List.replicate acc.length true).isEmpty then pairWord [] []
               else if (List.replicate acc.length true).tail.isEmpty then
                 sndWord (leafLayerFoldW (pairWord cfg
                   (pairWord (pairWord (List.replicate C.size false) (pairWord [] []))
                     (rangeFromW [] (List.replicate n true)))))
               else
                 sndWord (prodOuterDegFoldW (pairWord cfg
                   (pairWord (List.replicate acc.length true)
                     (pairWord (encodePairList (acc.map encLayer))
                       (rangeFromW [true] (List.replicate acc.length true).tail)))))) =
              encLayer (match acc.length with
                | 0 => ([], [])
                | 1 => (List.finRange n).foldl
                    (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], [])
                | k + 2 => ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
                    let d₂ := acc.length - d₁
                    let vecs₁ := (acc.getD d₁ ([], [])).2
                    let vecs₂ := (acc.getD d₂ ([], [])).2
                    vecs₁.foldl (fun cur₁ vL =>
                      vecs₂.foldl (fun cur₂ vR =>
                        insertBasisVec cur₂ (evalProdGateVec C consts vL vR
                          (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur) ([], [])) := by
            rcases ha : acc.length with _ | m
            · simp [encLayer, encodeGF2Basis, encodePairList]
            · rcases m with _ | k
              · rw [show List.replicate (0 + 1) true = [true] from rfl]
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
                  List.isEmpty_nil]
                rw [leafLayerFoldW_encode C, sndWord_pairWord]
              · rw [show (k + 1 + 1) = k + 2 from rfl]
                have he1 : (List.replicate (k + 2) true).isEmpty = false := rfl
                have he2 : (List.replicate (k + 2) true).tail.isEmpty = false := rfl
                have htl : (List.replicate (k + 2) true).tail = List.replicate (k + 1) true := rfl
                rw [he1, he2, htl]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [prodOuterDegFoldW_encode C k acc ha, sndWord_pairWord, ha]
          rw [hnewL, show pairWord (encLayer _) ([] : Word) = encodePairList [encLayer _] from rfl,
            pairListConcatW_encode, List.map_append, List.map_singleton]
        have hstep' : step (pairWord (true :: List.replicate rem' true)
            (pairWord (List.replicate acc.length true) (encodePairList (acc.map encLayer)))) = _ := hstep_eq
        rw [hstep']
        have hlen1 : (acc ++ [match acc.length with
            | 0 => ([], [])
            | 1 => (List.finRange n).foldl
                (fun cur i => insertBasisVec cur (evalLeafGateVec C consts i)) ([], [])
            | k + 2 => ((List.range (k + 1)).map (· + 1)).foldl (fun cur d₁ =>
                let d₂ := acc.length - d₁
                let vecs₁ := (acc.getD d₁ ([], [])).2
                let vecs₂ := (acc.getD d₂ ([], [])).2
                vecs₁.foldl (fun cur₁ vL =>
                  vecs₂.foldl (fun cur₂ vR =>
                    insertBasisVec cur₂ (evalProdGateVec C consts vL vR
                      (decide (d₁ = d₂) && decide (vL = vR)))) cur₁) cur) ([], [])]).length =
            acc.length + 1 := by simp
        rw [← hlen1, ih _]
        simp only [hlen1, show acc.length + 1 + rem' = acc.length + (rem' + 1) by omega]
        rfl
  have h0 := hgen (d + 1) []
  simp only [List.length_nil, List.replicate_zero, List.map_nil, Nat.zero_add] at h0
  dsimp only [step, cfg, encLayer] at h0
  dsimp only [layers]
  simp only [List.replicate_succ] at h0
  rw [show encodePairList [] = ([] : Word) from rfl] at h0
  have h1 := congrArg (fun w => sndWord (sndWord w)) h0
  rw [sndWord_pairWord, sndWord_pairWord] at h1
  exact h1

/-- Uniform `Type 0` clocked `GF(2)` white-box PIT decider for commutative nonassociative DAGs. -/
def mrs25GF2PITLang (u : Word) : Bool :=
  let nW := fstWord u
  let r₁ := sndWord u
  let dW := fstWord r₁
  let r₂ := sndWord r₁
  let outW := fstWord r₂
  let gatesW := sndWord r₂
  let constsW := evalConstsGF2W gatesW
  let zeroVecW := zerosOfGatesW gatesW
  let layersW := layersBuildW (pairWord dW (pairWord gatesW (pairWord constsW (pairWord nW zeroVecW))))
  !(dropPrefixU outW constsW).isEmpty &&
  !(getBitW outW constsW) &&
  pairListAllW (fun layer out' =>
    pairListAllW (fun row o => !(getBitW o (sndWord row))) (fstWord layer) out') layersW outW

/-- `mrs25GF2PITLang` lies in pure functional `CorePolyTimeFn`. -/
theorem mrs25GF2PITLang_corePolyTimeFn :
    CorePolyTimeFn (fun u => [mrs25GF2PITLang u]) := by
  let p_n := core_fst
  let p_r1 := core_snd
  let p_d := core_fst_of p_r1
  let p_r2 := core_snd_of p_r1
  let p_out := core_fst_of p_r2
  let p_gates := core_snd_of p_r2
  let p_consts := core_evalConstsGF2W_of p_gates
  let p_zero := core_zerosOfGatesW_of p_gates
  let p_layers := core_comp core_layersBuildW
    (core_pair p_d (core_pair p_gates (core_pair p_consts (core_pair p_n p_zero))))
  let rowPred : Word → Word → Bool := fun row o => !(getBitW o (sndWord row))
  let layerPred : Word → Word → Bool := fun layer out' => pairListAllW rowPred (fstWord layer) out'
  let hrow : CorePolyTimeFn (fun p => [rowPred (fstWord p) (sndWord p)]) :=
    core_notW (core_getBitW_of core_snd (core_snd_of core_fst))
  let hlayer : CorePolyTimeFn (fun p => [layerPred (fstWord p) (sndWord p)]) :=
    core_pairListAllW_of (pred := rowPred) (core_fst_of core_fst) core_snd hrow
  let hlayers_ok := core_pairListAllW_of (pred := layerPred) p_layers p_out hlayer
  let hout_lt := core_notW (core_isNil_of (core_dropPrefixU_of p_out p_consts))
  let hconst0 := core_notW (core_getBitW_of p_out p_consts)
  exact (core_andW (core_andW hout_lt hconst0) hlayers_ok).of_eq fun _ => rfl

/-- `mrs25GF2PITLang` lies in clocked `BinaryMachine` transducer `BMPolyTimeFn`. -/
theorem mrs25GF2PITLang_bmPolyTimeFn :
    BMPolyTimeFn (fun u => [mrs25GF2PITLang u]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp mrs25GF2PITLang_corePolyTimeFn

/-- `mrs25GF2PITLang` lies in `HeytingRefutationLattice.PolyTimeFn`. -/
theorem mrs25GF2PITLang_polyTimeFn :
    PolyTimeFn (fun u => [mrs25GF2PITLang u]) :=
  mrs25GF2PITLang_corePolyTimeFn.toPolyTimeFn

/-- `mrs25GF2PITLang` lies in `ClockedAlternationCore.InBM_P`. -/
theorem mrs25GF2PITLang_inBM_P :
    InBM_P mrs25GF2PITLang :=
  inBM_P_of_corePolyTimeFn mrs25GF2PITLang_corePolyTimeFn

/-- `mrs25GF2PITLang` is polynomial-time decidable on a clocked `BinaryMachine` (`BMDecidableInP`). -/
theorem mrs25GF2PITLang_bmDecidableInP :
    BMDecidableInP mrs25GF2PITLang := by
  obtain ⟨p, ct, kt, hp⟩ := mrs25GF2PITLang_inBM_P
  refine ⟨⟨p, ct * 2 ^ kt, kt, fun x => ?_⟩⟩
  rw [← bmEvaluate_eq_evaluate]
  have hpow : (x.length + 2) ^ kt ≤ 2 ^ kt * (x.length + 1) ^ kt := by
    calc (x.length + 2) ^ kt ≤ (2 * (x.length + 1)) ^ kt := Nat.pow_le_pow_left (by omega) kt
      _ = 2 ^ kt * (x.length + 1) ^ kt := mul_pow 2 (x.length + 1) kt
  have hle : ct * (x.length + 2) ^ kt ≤ ct * 2 ^ kt * (x.length + 1) ^ kt := by
    calc ct * (x.length + 2) ^ kt ≤ ct * (2 ^ kt * (x.length + 1) ^ kt) := Nat.mul_le_mul_left ct hpow
      _ = ct * 2 ^ kt * (x.length + 1) ^ kt := by ring
  exact bmEvaluate_mono_fuel hle (hp x)

/-- Exact semantic correctness of the `Type 0` clocked `GF(2)` decider `mrs25GF2PITLang`:
accepts `encodeGF2PITInst n d C` iff `C.evalComm = (0, 0)` (via `Theorem 3`). -/
theorem mrs25GF2PITLang_correct (n d : Nat) (C : NonAssocArithCircuit (ZMod 2) n)
    (hwf : C.WellFormed = true) (hdeg : C.evalComm.HasDegreeLe d) :
    mrs25GF2PITLang (encodeGF2PITInst n d C) = true ↔ C.evalComm = (0, 0) := by
  have hout : C.out < C.size := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hwf).2
  have hwb : mrs25GF2PITLang (encodeGF2PITInst n d C) = nonAssocWhiteBoxPIT C d := by
    dsimp only [mrs25GF2PITLang, encodeGF2PITInst, nonAssocWhiteBoxPIT]
    simp only [fstWord_pairWord, sndWord_pairWord, hout, ↓reduceDIte]
    rw [evalConstsGF2W_encode, zerosOfGatesW_encode, List.length_map,
      show C.gates.length = C.size from rfl, layersBuildW_encode C hwf d]
    have hdrop : (!(dropPrefixU (List.replicate C.out true)
        ((evalNonAssocConstPart [] C.gates).map gf2ToBool)).isEmpty) = true := by
      rw [dropPrefixU_eq_drop, List.length_replicate, Bool.not_eq_true', Bool.eq_false_iff]
      intro hmt
      have hlen := congrArg List.length (List.isEmpty_iff.mp hmt)
      rw [List.length_drop, List.length_map, evalNonAssocConstPart_len, List.length_nil, Nat.zero_add] at hlen
      simp only [List.length_nil] at hlen
      change C.size - C.out = 0 at hlen
      omega
    have hc_bit : (!(getBitW (List.replicate C.out true)
        ((evalNonAssocConstPart [] C.gates).map gf2ToBool))) =
        decide ((evalNonAssocConstPart [] C.gates).getD C.out 0 = 0) := by
      rw [getBitW_replicate_eq_list_getD]
      have hget : ((evalNonAssocConstPart [] C.gates).map gf2ToBool).getD C.out false =
          gf2ToBool ((evalNonAssocConstPart [] C.gates).getD C.out 0) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        let cs := evalNonAssocConstPart [] C.gates
        cases cs[C.out]? with
        | none => exact gf2ToBool_zero.symm
        | some _ => rfl
      rw [hget]
      rcases zmod2_cases ((evalNonAssocConstPart [] C.gates).getD C.out 0) with h0 | h0 <;>
        rw [h0] <;> decide
    have hlayers : pairListAllW (fun layer out' =>
          pairListAllW (fun row o => !(getBitW o (sndWord row))) (fstWord layer) out')
          (encodePairList ((whiteBoxLayersGo C (evalNonAssocConstPart [] C.gates) (d + 1) []).map fun st =>
            pairWord (encodeGF2Basis st.1) (encodePairList (st.2.map encodeGF2Vec))))
          (List.replicate C.out true) =
        (whiteBoxLayersGo C (evalNonAssocConstPart [] C.gates) (d + 1) []).all fun st =>
          st.1.all fun row => decide (row.2 ⟨C.out, hout⟩ = 0) := by
      rw [pairListAllW_encode, List.all_map]
      refine List.all_congr rfl fun st => ?_
      dsimp only [Function.comp_def, encodeGF2Basis]
      rw [fstWord_pairWord, pairListAllW_encode, List.all_map]
      refine List.all_congr rfl fun row => ?_
      dsimp only [Function.comp_def, encodeGF2PivotRow]
      rw [sndWord_pairWord, getBitW_encodeGF2Vec]
      simp only [vecGetD, hout, ↓reduceDIte]
      rcases zmod2_cases (row.2 ⟨C.out, hout⟩) with h0 | h0 <;> rw [h0] <;> decide
    rw [hdrop, hc_bit, hlayers, Bool.true_and]
  rw [hwb]
  exact theorem3_whitebox_nonassoc_pit C hwf d hdeg

end PNP.MRS25ClockedGF2PITCore
