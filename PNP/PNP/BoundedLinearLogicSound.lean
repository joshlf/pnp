/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BoundedLinearLogicTokens
import PNP.BoundedLinearLogicStrategy

/-!
# Soundness of Bounded Linear Logic for Polynomial Time (`PNP.BoundedLinearLogicSound`)

This module proves that every word function computable by a closed second-order Bounded Linear
Logic (`BLL2`) proof term is computable in deterministic polynomial time by a physical
`BinaryMachine` (`BLL2 ⊆ FP`), the soundness half of the Girard–Scedrov–Scott (1992, *Bounded
linear logic: a modular approach to polynomial-time computability*, Theoretical Computer Science
97(1), 1–66) characterization.

## Main Components

1. **Combined Strategy Soundness (`bllRawNextStep_sound`, `bllRawNextStep_none_isNormal`):**
   Every step taken by `bllRawNextStep` on a `HasBLLType`-typed term is a genuine `BLLStep`, and
   whenever `bllRawNextStep t = none`, the term `t` is in `BLLNormal` form.
2. **Word-Level Input Encoding (`bllEncInitTermW`, `core_bllEncInitTermW`, `bllEncInitTermW_enc`):**
   Builds the encoded preorder Polish token stream of `.app P (promoteWordSLL d_in w)` directly
   in `CorePolyTimeFn`.
3. **Bounded Iterated Normalization (`bllRawIter`, `bllStepTokW_iter_enc`):**
   Iterates `bllStepTokW` in `CorePolyTimeFn` inside `core_iter_env` for the polynomial budget
   `C * (|w| + 1) ^ D` guaranteed by `bll_reduct_size_poly_bound`, maintaining the polynomial
   token-stream length bound via `hasBLLType_maxRank_le_termSize` and `maxNat_le_of_closed`.
4. **Main Soundness Theorem (`bllComputable_implies_bmPolyTimeFn`):**
   Combines initialization, iterated token reduction, and `decodeWordTokW` via
   `corePolyTimeFn_iff_bmPolyTimeFn` to obtain `InBLLComputable F → BMPolyTimeFn F`.

Prior art and the exact formalized `BLL2` fragment are documented in
`PNP.BoundedLinearLogicCore`.
-/

set_option autoImplicit false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic
open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Soundness and Completeness of `bllRawNextStep` -/

/-- On any `BLL2`-typed term, if `bllRawNextStep` produces a next term, it witnesses a genuine
`BLLStep`. -/
theorem bllRawNextStep_sound {Γ : BLLCtx} {t t' : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (h : bllRawNextStep t = some t') : BLLStep t t' := by
  unfold bllRawNextStep at h
  cases hs : bllStructNext t with
  | some s =>
      simp only [hs, Option.some.injEq] at h
      subst h
      exact (bllStructNext_sound.1 t ht hs).toBLLStep
  | none =>
      simp only [hs] at h
      exact sllStep_toBLLStep (rawNextStep_sound_bll.1 t ht h)

/-- Whenever `bllRawNextStep t = none`, no `BLLStep` can leave `t`. -/
theorem bllRawNextStep_none_isNormal {t : BLLTerm} (h : bllRawNextStep t = none) : BLLNormal t := by
  intro t' hstep
  unfold bllRawNextStep at h
  cases hst : bllStructNext t with
  | some _ => simp [hst] at h
  | none =>
      simp only [hst] at h
      rcases BLLStep.soft_or_struct hstep with hsoft | hstruct
      · exact rawNextStep_none_isNormal.1 t t' hsoft.toSLLStep h
      · exact bllStructNext_ne_none hstruct hst

/-! ## Section 2: Deterministic Iterated Reducer and Termination Within Budget -/

/-- Bounded iteration of `bllRawNextStep`, remaining fixed once normal form is reached. -/
def bllRawIter (t : BLLTerm) : Nat → BLLTerm
  | 0 => t
  | n + 1 =>
      match bllRawNextStep t with
      | some t' => bllRawIter t' n
      | none => t

/-- Iterating `bllStepTokW` simulates `bllRawIter` on encoded preorder Polish token streams. -/
theorem bllStepTokW_iter_enc :
    ∀ (n : Nat) (t : BLLTerm),
      Nat.iterate bllStepTokW n (encTokList (toToks t)) = encTokList (toToks (bllRawIter t n))
  | 0, _ => rfl
  | n + 1, t => by
      rw [Function.iterate_succ_apply, bllStepTokW_enc, bllRawIter]
      cases h : bllRawNextStep t with
      | some t' =>
          exact bllStepTokW_iter_enc n t'
      | none =>
          have hfix : ∀ k : Nat,
              Nat.iterate bllStepTokW k (encTokList (toToks t)) = encTokList (toToks t) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
                rw [Function.iterate_succ_apply, bllStepTokW_enc, h]
                exact ih
          exact hfix n

/-- Under a uniform step-count bound `K` on all `BLLSteps` out of `t0`, running `bllRawIter` for
`rem ≥ K` steps reaches a `BLLNormal` reduct of `t0`. -/
private theorem bllRawIter_reaches_normal_of_bound
    {t0 : BLLTerm} {Γ : BLLCtx} {A : BLLTy} {w : ResPoly}
    (_ht0 : HasBLLType Γ t0 A w) (K : Nat)
    (hbound : ∀ m t', BLLSteps t0 m t' → m ≤ K) :
    ∀ (rem m : Nat) (t : BLLTerm) {wt : ResPoly},
      HasBLLType Γ t A wt → BLLSteps t0 m t → K ≤ m + rem →
      ∃ k : Nat, BLLSteps t0 k (bllRawIter t rem) ∧ BLLNormal (bllRawIter t rem)
  | 0, m, t, wt, ht, hsteps, hrem => by
      have _hm_le := hbound m t hsteps
      cases hstep : bllRawNextStep t with
      | none =>
          exact ⟨m, hsteps, bllRawNextStep_none_isNormal hstep⟩
      | some t' =>
          have hs := bllRawNextStep_sound ht hstep
          have hsteps' := bllSteps_trans hsteps (bllSteps_single hs)
          have hlt := hbound (m + 1) t' hsteps'
          omega
  | rem + 1, m, t, wt, ht, hsteps, hrem => by
      rw [bllRawIter]
      cases hstep : bllRawNextStep t with
      | none =>
          exact ⟨m, hsteps, bllRawNextStep_none_isNormal hstep⟩
      | some t' =>
          have hs := bllRawNextStep_sound ht hstep
          obtain ⟨wt', ht', _⟩ := bllStep_preserves_typing hs ht
          have hsteps' := bllSteps_trans hsteps (bllSteps_single hs)
          exact bllRawIter_reaches_normal_of_bound _ht0 K hbound rem (m + 1) t' ht' hsteps'
            (by omega)

/-! ## Section 3: Polytime Token-Stream Initialization -/

private theorem bllEncTokList_cons_eq (tok : SLLTok) (ts : List SLLTok) :
    encTokList (tok :: ts) = pairWord (encTok tok) (encTokList ts) :=
  rfl

private theorem bllEncTokList_append_eq (a b : List SLLTok) :
    appendListW (encTokList a) (encTokList b) = encTokList (a ++ b) := by
  simp only [encTokList, appendListW_encWordList, List.map_append]

private def bllCountBitStepW (target : Bool) (acc : SLLWord) : SLLWord :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc
  else pairWord rem.tail (if rem.headD false == target then true :: out else out)

private def bllCountBitW (target : Bool) (w : SLLWord) : SLLWord :=
  sndWord (Nat.iterate (bllCountBitStepW target) w.length (pairWord w []))

private theorem bllCountBitW_eq (target : Bool) (w : SLLWord) :
    bllCountBitW target w = encNat (w.count target) := by
  have hmain : ∀ (xs acc : SLLWord) (n : Nat), xs.length ≤ n →
      Nat.iterate (bllCountBitStepW target) n (pairWord xs acc) =
        pairWord [] (encNat (xs.count target) ++ acc) := by
    intro xs
    induction xs with
    | nil =>
        intro acc n _
        induction n with
        | zero => simp [encNat]
        | succ n ih =>
            rw [Function.iterate_succ_apply]
            simpa [bllCountBitStepW] using ih
    | cons b bs ih =>
        intro acc n hn
        cases n with
        | zero => simp at hn
        | succ n' =>
            rw [Function.iterate_succ_apply]
            simp only [bllCountBitStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih _ n' (by simp at hn; omega)]
            by_cases h : b = target
            · subst h
              simp [encNat, List.replicate_succ', List.append_assoc]
            · have hb : (b == target) = false := beq_false_of_ne h
              simp [hb, List.count_cons]
  simpa [bllCountBitW] using congrArg sndWord (hmain w [] w.length (Nat.le_refl _))

private theorem core_bllCountBitW (target : Bool) : CorePolyTimeFn (bllCountBitW target) := by
  have hrm := core_fst_of core_fst
  have hout := core_snd_of core_fst
  have hst : CorePolyTimeFn (fun p => bllCountBitStepW target (fstWord p)) :=
    (core_iteBool (core_isNil_of hrm) core_fst
      (core_pair (core_tailW_of hrm)
        (core_iteBool (core_eq (core_headD_bit hrm) (core_const [target]))
          (core_consBit_of hout true) hout))).of_eq fun p => by
            unfold bllCountBitStepW
            dsimp only [fstWord_pairWord, sndWord_pairWord]
            by_cases h1 : (fstWord (fstWord p)).isEmpty = true
            · simp [h1]
            · simp only [h1]
              cases h2 : (fstWord (fstWord p)).headD false <;> cases target <;> simp
  exact core_snd_of (core_iter_env (step := fun a _ => bllCountBitStepW target a) core_id
    (core_pair core_id (core_const [])) hst
    (fun u acc => ∃ rm out, acc = pairWord rm out ∧ rm.length + out.length ≤ u.length) 3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u acc ⟨rm, out, hacc, hle⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      unfold bllCountBitStepW
      dsimp only [fstWord_pairWord, sndWord_pairWord]
      cases rm with
      | nil => exact ⟨[], out, by simp, hle⟩
      | cons b bs =>
          refine ⟨bs, if b == target then true :: out else out, by simp, ?_⟩
          split_ifs <;> simp at hle ⊢ <;> omega))

private def bllWordChainStepW (acc c1 : SLLWord) : SLLWord :=
  let rem := fstWord acc
  let i0 := fstWord (sndWord acc)
  let i1 := fstWord (sndWord (sndWord acc))
  let revT := sndWord (sndWord (sndWord acc))
  if rem.isEmpty then acc
  else if rem.headD false then
    pairWord rem.tail (pairWord i0 (pairWord (true :: i1)
      (pairWord (encTag4 0 ++ i1) (pairWord (encTag4 4) revT))))
  else
    pairWord rem.tail (pairWord (true :: i0) (pairWord i1
      (pairWord (encTag4 0 ++ c1 ++ i0) (pairWord (encTag4 4) revT))))

private def bllWordChainLoopW (p : SLLWord) : SLLWord :=
  Nat.iterate (fun a => bllWordChainStepW a (sndWord p)) (fstWord p).length
    (pairWord (fstWord p) (pairWord [] (pairWord [] [])))

/-- Word-level builder for the encoded preorder Polish token stream of
`.app P (promoteWordSLL d_in w)` directly from the input binary word `w`. -/
def bllEncInitTermW (P : BLLTerm) (d_in : Nat) (w : SLLWord) : SLLWord :=
  let c0 := bllCountBitW false w
  let c1 := bllCountBitW true w
  let res := bllWordChainLoopW (pairWord w c1)
  let chain :=
    revAppendW (sndWord (sndWord (sndWord res))) (pairWord (encTag4 0 ++ c1 ++ c0) [])
  let header :=
    pairWord (encTag4 10) (pairWord (encTag4 3) (pairWord (encTag4 3) (pairWord (encTag4 3)
      (pairWord (encTag4 13 ++ c0) (pairWord (encTag4 0 ++ [true, true])
        (pairWord (encTag4 13 ++ c1) (pairWord (encTag4 0 ++ c0 ++ [true]) chain)))))))
  let promPref := encTokList (List.replicate d_in (.promote 0))
  pairWord (encTag4 4) (appendListW (encTokList (toToks P)) (appendListW promPref header))

private theorem core_bllWordChainLoopW : CorePolyTimeFn bllWordChainLoopW := by
  have hacc := core_fst
  have hc1 := core_snd
  have hrm := core_fst_of hacc
  have hi0 := core_fst_of (core_snd_of hacc)
  have hi1 := core_fst_of (core_snd_of (core_snd_of hacc))
  have hrt := core_snd_of (core_snd_of (core_snd_of hacc))
  have hstep : CorePolyTimeFn (fun p => bllWordChainStepW (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of hrm) hacc
      (core_iteBool (core_headD_bit hrm)
        (core_pair (core_tailW_of hrm) (core_pair hi0 (core_pair (core_consBit_of hi1 true)
          (core_pair (core_append (core_const (encTag4 0)) hi1)
            (core_pair (core_const (encTag4 4)) hrt)))))
        (core_pair (core_tailW_of hrm) (core_pair (core_consBit_of hi0 true) (core_pair hi1
          (core_pair (core_append (core_append (core_const (encTag4 0)) hc1) hi0)
            (core_pair (core_const (encTag4 4)) hrt))))))).of_eq fun _ => rfl
  exact core_iter_env (step := fun a u => bllWordChainStepW a (sndWord u)) core_fst
    (core_pair core_fst (core_pair (core_const []) (core_pair (core_const []) (core_const []))))
    ((core_comp hstep (core_pair core_fst (core_snd_of core_snd))).of_eq fun _ => by simp)
    (fun u acc => ∃ rm i0 i1 rt, acc = pairWord rm (pairWord i0 (pairWord i1 rt)) ∧
      rm.length + i0.length + i1.length = (fstWord u).length ∧
      rt.length ≤ (i0.length + i1.length) * (4 * u.length + 20))
    30 2
    (fun u => ⟨fstWord u, [], [], [], rfl, by simp, by simp⟩)
    (fun u acc ⟨rm, i0, i1, rt, hacc, hsum, hrt_le⟩ => by
      subst hacc
      have hfu := fstWord_length_le u
      have hsu := sndWord_length_le u
      refine ⟨by
        rw [pairWord_length, pairWord_length, pairWord_length, Nat.pow_succ, Nat.pow_one]
        nlinarith, ?_⟩
      unfold bllWordChainStepW
      cases rm with
      | nil => exact ⟨[], i0, i1, rt, by simp, hsum, hrt_le⟩
      | cons b bs =>
          cases b
          · refine ⟨bs, true :: i0, i1,
              pairWord (encTag4 0 ++ sndWord u ++ i0) (pairWord (encTag4 4) rt),
              by simp [List.append_assoc], by simp at hsum ⊢; omega, ?_⟩
            rw [pairWord_length, pairWord_length, List.length_append, List.length_append]
            have h0 : (encTag4 0).length = 4 := rfl
            have h4 : (encTag4 4).length = 4 := rfl
            simp only [List.length_cons] at hsum ⊢
            nlinarith
          · refine ⟨bs, i0, true :: i1,
              pairWord (encTag4 0 ++ i1) (pairWord (encTag4 4) rt),
              by simp, by simp at hsum ⊢; omega, ?_⟩
            rw [pairWord_length, pairWord_length, List.length_append]
            have h0 : (encTag4 0).length = 4 := rfl
            have h4 : (encTag4 4).length = 4 := rfl
            simp only [List.length_cons] at hsum ⊢
            nlinarith)

/-- `bllEncInitTermW P d_in` is in `CorePolyTimeFn`. -/
theorem core_bllEncInitTermW (P : BLLTerm) (d_in : Nat) :
    CorePolyTimeFn (bllEncInitTermW P d_in) := by
  have hc0W := core_bllCountBitW false
  have hc1W := core_bllCountBitW true
  have hres := core_comp core_bllWordChainLoopW (core_pair core_id hc1W)
  have hchain := core_revAppend (core_snd_of (core_snd_of (core_snd_of hres)))
    (core_pair (core_append (core_append (core_const (encTag4 0)) hc1W) hc0W) (core_const []))
  have hhdr := core_pair (core_const (encTag4 10)) (core_pair (core_const (encTag4 3))
    (core_pair (core_const (encTag4 3)) (core_pair (core_const (encTag4 3))
      (core_pair (core_append (core_const (encTag4 13)) hc0W)
        (core_pair (core_const (encTag4 0 ++ [true, true]))
          (core_pair (core_append (core_const (encTag4 13)) hc1W)
            (core_pair (core_append (core_append (core_const (encTag4 0)) hc0W)
              (core_const [true])) hchain)))))))
  exact (core_pair (core_const (encTag4 4))
    (core_appendList (core_const (encTokList (toToks P)))
      (core_appendList (core_const (encTokList (List.replicate d_in (.promote 0))))
        hhdr))).of_eq fun _ => rfl

/-- `bllEncInitTermW P d_in w` computes the exact encoded token stream of
`.app P (promoteWordSLL d_in w)`. -/
theorem bllEncInitTermW_enc (P : BLLTerm) (d_in : Nat) (w : SLLWord) :
    bllEncInitTermW P d_in w = encTokList (toToks (.app P (promoteWordSLL d_in w))) := by
  have hchain : ∀ (c0 c1 : Nat) (xs : SLLWord) (i0 i1 n : Nat) (rt : List SLLTok),
      xs.length ≤ n →
      revAppendW (sndWord (sndWord (sndWord
          (Nat.iterate (fun a => bllWordChainStepW a (encNat c1)) n
            (pairWord xs (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt))))))))
        (encTokList [.var (c1 + c0)]) =
        encTokList (rt.reverse ++ toToks (buildWordChain c0 c1 xs i0 i1)) := by
    intro c0 c1 xs
    induction xs with
    | nil =>
        intro i0 i1 n rt _
        have hstop : ∀ k : Nat,
            Nat.iterate (fun a => bllWordChainStepW a (encNat c1)) k
              (pairWord [] (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt)))) =
              pairWord [] (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt))) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
              rw [Function.iterate_succ_apply]
              simpa [bllWordChainStepW] using ih
        rw [hstop, sndWord_pairWord, sndWord_pairWord, sndWord_pairWord]
        simp only [encTokList, revAppendW_encWordList, List.map_append, List.map_reverse,
          buildWordChain, toToks]
    | cons b bs ih =>
        intro i0 i1 n rt hn
        cases n with
        | zero => simp at hn
        | succ n' =>
            rw [Function.iterate_succ_apply]
            cases b with
            | false =>
                have hst : bllWordChainStepW
                    (pairWord (false :: bs)
                      (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt)))) (encNat c1) =
                    pairWord bs (pairWord (encNat (i0 + 1)) (pairWord (encNat i1)
                      (encTokList (.var (c1 + i0) :: .app :: rt)))) := by
                  simp only [bllWordChainStepW, fstWord_pairWord, sndWord_pairWord,
                    List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
                    List.tail_cons, bllEncTokList_cons_eq, encTok, SLLTok.tag, SLLTok.payload,
                    encNat, List.replicate_succ, List.replicate_zero, List.append_assoc,
                    List.append_nil, ← List.replicate_add]
                rw [hst, ih (i0 + 1) i1 n' _ (by simp at hn; omega)]
                simp [buildWordChain, toToks, List.reverse_cons, List.append_assoc]
            | true =>
                have hst : bllWordChainStepW
                    (pairWord (true :: bs)
                      (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt)))) (encNat c1) =
                    pairWord bs (pairWord (encNat i0) (pairWord (encNat (i1 + 1))
                      (encTokList (.var i1 :: .app :: rt)))) := by
                  simp only [bllWordChainStepW, fstWord_pairWord, sndWord_pairWord,
                    List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
                    List.tail_cons, bllEncTokList_cons_eq, encTok, SLLTok.tag, SLLTok.payload,
                    encNat, List.replicate_succ, List.replicate_zero, List.append_nil]
                rw [hst, ih i0 (i1 + 1) n' _ (by simp at hn; omega)]
                simp [buildWordChain, toToks, List.reverse_cons, List.append_assoc]
  have hprom : ∀ j : Nat,
      toToks (promoteWordSLL j w) = List.replicate j (.promote 0) ++ toToks (churchWordRaw w) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [promoteWordSLL, toToks, toToksList, List.replicate_succ, ih]
  unfold bllEncInitTermW bllWordChainLoopW
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [bllCountBitW_eq false w, bllCountBitW_eq true w]
  have hch := hchain (w.count false) (w.count true) w 0 0 w.length [] (Nat.le_refl _)
  simp only [List.reverse_nil, List.nil_append] at hch
  have hvar : pairWord (encTag4 0 ++ encNat (w.count true) ++ encNat (w.count false)) [] =
      encTokList [.var (w.count true + w.count false)] := by
    simp [encTokList, encWordList, encTok, SLLTok.tag, SLLTok.payload, encNat, List.append_assoc]
  have h0 : pairWord [] (pairWord [] []) =
      pairWord (encNat 0) (pairWord (encNat 0) (encTokList [])) :=
    rfl
  rw [hvar, h0, hch]
  have hhdr : pairWord (encTag4 10) (pairWord (encTag4 3) (pairWord (encTag4 3) (pairWord (encTag4 3)
      (pairWord (encTag4 13 ++ encNat (w.count false)) (pairWord (encTag4 0 ++ [true, true])
        (pairWord (encTag4 13 ++ encNat (w.count true))
          (pairWord (encTag4 0 ++ encNat (w.count false) ++ [true])
            (encTokList (toToks (buildWordChain (w.count false) (w.count true) w 0 0)))))))))) =
      encTokList (toToks (churchWordRaw w)) := by
    simp only [churchWordRaw, toToks, List.cons_append, List.nil_append, bllEncTokList_cons_eq,
      encTok, SLLTok.tag, SLLTok.payload, encNat, List.replicate_succ', List.replicate_zero,
      List.append_assoc, List.append_nil]
  rw [hhdr, bllEncTokList_append_eq, ← hprom d_in, bllEncTokList_append_eq]
  rfl

/-! ## Section 4: Soundness of `BLL2` for `FP` -/

/-- Token-encoding length bound for any closed `BLL2` term of size `S ≤ C * n1 ^ D`. -/
private theorem bll_encTokList_poly_bound {Γ : BLLCtx} {t : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (hcl : closedAt 0 t = true) {C n1 D : Nat} (hn1 : 1 ≤ n1)
    (hsz : termSize t ≤ C * n1 ^ D) :
    (encTokList (toToks t)).length ≤ C * (9 + 2 * C * (C + 2)) * n1 ^ (3 * D) := by
  have hrk : maxRank t ≤ C * n1 ^ D := Nat.le_trans (hasBLLType_maxRank_le_termSize.1 ht) hsz
  have hmn : maxNat t ≤ C * (C + 2) * n1 ^ (2 * D) := by
    have h1 := maxNat_le_of_closed hcl
    have h1p : 1 ≤ n1 ^ D := Nat.one_le_pow _ _ hn1
    have h2 : maxRank t + 2 ≤ (C + 2) * n1 ^ D := by
      rw [Nat.add_mul]
      nlinarith
    have h3 := Nat.mul_le_mul hsz h2
    have heq : C * n1 ^ D * ((C + 2) * n1 ^ D) = C * (C + 2) * n1 ^ (2 * D) := by
      rw [show 2 * D = D + D by omega, Nat.pow_add]
      ac_rfl
    exact Nat.le_trans h1 (heq ▸ h3)
  have hlen := encTokList_toToks_length_le t
  have h2p : 1 ≤ n1 ^ (2 * D) := Nat.one_le_pow _ _ hn1
  have hmid : 9 + 2 * maxNat t ≤ (9 + 2 * C * (C + 2)) * n1 ^ (2 * D) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
    nlinarith
  have hmul := Nat.mul_le_mul hsz hmid
  have heq2 : C * n1 ^ D * ((9 + 2 * C * (C + 2)) * n1 ^ (2 * D)) =
      C * (9 + 2 * C * (C + 2)) * n1 ^ (3 * D) := by
    rw [show 3 * D = D + 2 * D by omega, Nat.pow_add]
    ac_rfl
  exact Nat.le_trans hlen (heq2 ▸ hmul)

/-- **Soundness of Bounded Linear Logic for Polynomial Time (`BLL2 ⊆ FP`):**
Every binary word function `F : SLLWord → SLLWord` computable by a generically resource-typed
closed `BLL2` proof term `P : !_c^{d_in} (WordBLL c) ⊸ WordBLLAt d_out q` is computable in
deterministic polynomial time by a physical `BinaryMachine` (`BMPolyTimeFn F`). -/
theorem bllComputable_implies_bmPolyTimeFn (F : SLLWord → SLLWord) (hF : InBLLComputable F) :
    BMPolyTimeFn F := by
  rcases hF with ⟨d_in, d_out, c, q, P, wP, hc₁, hcn, hP, hP_eval⟩
  obtain ⟨C, D, hC⟩ := bll_reduct_size_poly_bound hc₁ hcn hP
  let Bfn : SLLWord → SLLWord := fun w => List.replicate ((C + 1) * (w.length + 1) ^ D) true
  have hB : CorePolyTimeFn Bfn := core_polyBudget (C + 1) D
  let C_sz := C * (9 + 2 * C * (C + 2))
  have ht0 : ∀ w : SLLWord,
      HasBLLType [] (.app P (promoteWordSLL d_in w))
        (tyResSubst (lengthSubst w.length) (WordBLLAt d_out q))
        (wP.subst (lengthSubst w.length) +
          softWeight (c.subst (lengthSubst w.length)) (promoteWordSLL d_in w) + 1) :=
    fun w => bllProgram_app_hasType hc₁ hcn hP w
  have heval : CorePolyTimeFn (fun w =>
      Nat.iterate bllStepTokW (Bfn w).length (bllEncInitTermW P d_in w)) :=
    core_iter_env (step := fun a _ => bllStepTokW a) hB (core_bllEncInitTermW P d_in)
      (core_comp core_bllStepTokW core_fst)
      (fun w acc => ∃ (t : BLLTerm) (n : Nat),
        BLLSteps (.app P (promoteWordSLL d_in w)) n t ∧ acc = encTokList (toToks t))
      C_sz (3 * D)
      (fun w => ⟨.app P (promoteWordSLL d_in w), 0, .refl _, bllEncInitTermW_enc P d_in w⟩)
      (fun w acc ⟨t, n, hs, hacc⟩ => by
        subst hacc
        have hht := bllSteps_preserves_typing hs (ht0 w)
        have hcl : closedAt 0 t = true := (hasBLLType_occCount_and_closed.1 hht).2
        have hsz : termSize t ≤ C * (w.length + 1) ^ D := (hC w n t hs).2
        have hlen := bll_encTokList_poly_bound hht hcl (Nat.succ_pos w.length) hsz
        refine ⟨hlen, ?_⟩
        rw [bllStepTokW_enc]
        cases hstep : bllRawNextStep t with
        | some t' =>
            exact ⟨t', n + 1,
              bllSteps_trans hs (bllSteps_single (bllRawNextStep_sound hht hstep)), rfl⟩
        | none =>
            exact ⟨t, n, hs, rfl⟩)
  have hcoreF : CorePolyTimeFn F := by
    refine (core_comp core_decodeWordTokW heval).of_eq fun w => ?_
    simp only [Bfn, List.length_replicate, bllEncInitTermW_enc, bllStepTokW_iter_enc,
      decodeWordTokW_enc]
    let K := (C + 1) * (w.length + 1) ^ D
    have hK_bound : ∀ m t', BLLSteps (.app P (promoteWordSLL d_in w)) m t' → m ≤ K := by
      intro m t' hm
      have hle := (hC w m t' hm).1
      have hp : 1 ≤ (w.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [K]
      nlinarith
    obtain ⟨k, hsteps, hnf⟩ := bllRawIter_reaches_normal_of_bound (ht0 w) K hK_bound K 0
      (.app P (promoteWordSLL d_in w)) (ht0 w) (.refl _) (by omega)
    exact hP_eval w _ ⟨k, hsteps⟩ hnf
  exact (corePolyTimeFn_iff_bmPolyTimeFn F).mp hcoreF

end PNP.BoundedLinearLogic
