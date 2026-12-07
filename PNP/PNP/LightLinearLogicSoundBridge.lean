/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LightLinearLogicSoundStep

/-!
# Soundness Bridge of Second-Order Light Linear Logic (`LLL2 → FP`, Part 3)

This module constructs the `CorePolyTimeFn` input-term initializer `encInitTermLLLW`, proves linear
`termSize` and constant `boxDepth` bounds on `.app P (promoteWordLLL d_in w)`, and lifts
`normAtDepthTokCapW` + `decodeWordTokW` + Girard's `(2 * S) ^ (2 ^ (d + 1))` normalization theorem
via `HeytingFPBinaryBridge` to obtain `inLLLComputable_to_bmPolyTimeFn : InLLLComputable F →
BMPolyTimeFn F` (building on Girard 1998, Asperti–Roversi 2002, Olivier Laurent's Coq `Yalla`
style, and Yves Lafont 2004).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LightLinearLogic

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Primitive `CorePolyTimeFn` Word-Term Initializer -/

private theorem encTokList_cons_eq' (t : LLLTok) (ts : List LLLTok) :
    encTokList (t :: ts) = pairWord (encTok t) (encTokList ts) :=
  rfl

private theorem encTok_var_eq (i : Nat) : encTok (.var i) = encTag5 0 ++ encNat i := rfl

private theorem encTok_paraProm_eq (m : Nat) : encTok (.paraProm m) = encTag5 14 ++ encNat m := rfl

private theorem encNat_len (n : Nat) : (encNat n).length = n := List.length_replicate

private theorem encNat_add (a b : Nat) : encNat a ++ encNat b = encNat (a + b) := by
  rw [encNat, encNat, encNat, List.replicate_add]

private theorem encNat_succ_cons (n : Nat) : true :: encNat n = encNat (n + 1) := rfl

private def countBitsStepW (acc : Word) : Word :=
  let rm := fstWord acc
  let cs := sndWord acc
  let c0 := fstWord cs
  let c1 := sndWord cs
  if rm.isEmpty then acc
  else if rm.headD false then pairWord rm.tail (pairWord c0 (true :: c1))
  else pairWord rm.tail (pairWord (true :: c0) c1)

private def countBitsW (w : Word) : Word :=
  sndWord (Nat.iterate countBitsStepW w.length (pairWord w (pairWord [] [])))

private theorem core_countBitsW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => countBitsW (f x)) := by
  have hrm := core_fst
  have hcs := core_snd
  have hc0 := core_fst_of hcs
  have hc1 := core_snd_of hcs
  have hst : CorePolyTimeFn countBitsStepW :=
    (core_iteBool (core_isNil_of hrm) core_id
      (core_iteBool (core_headD_bit hrm)
        (core_pair (core_tailW_of hrm) (core_pair hc0 (core_consBit_of hc1 true)))
        (core_pair (core_tailW_of hrm) (core_pair (core_consBit_of hc0 true) hc1)))).of_eq
      fun _ => rfl
  have hbase : CorePolyTimeFn countBitsW :=
    core_snd_of (core_iter_env (step := fun a _ => countBitsStepW a)
      core_id (core_pair core_id (core_const (pairWord [] []))) (core_comp hst core_fst)
      (fun u acc => ∃ rm c0 c1, acc = pairWord rm (pairWord c0 c1) ∧
        rm.length + c0.length + c1.length ≤ u.length)
      7 1
      (fun u => ⟨u, [], [], rfl, by simp⟩)
      (fun u acc ⟨rm, c0, c1, hacc, hle⟩ => by
        subst hacc
        refine ⟨?_, ?_⟩
        · rw [pairWord_length, pairWord_length, Nat.pow_one]; omega
        · unfold countBitsStepW
          simp only [fstWord_pairWord, sndWord_pairWord]
          cases rm with
          | nil => exact ⟨[], c0, c1, rfl, hle⟩
          | cons b bs =>
              cases b <;> simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons, List.tail_cons]
              · exact ⟨bs, true :: c0, c1, rfl, by simp at hle ⊢; omega⟩
              · exact ⟨bs, c0, true :: c1, rfl, by simp at hle ⊢; omega⟩))
  exact core_comp hbase hf

private theorem countBitsW_eq (w : Word) :
    countBitsW w = pairWord (encNat (w.filter (!·)).length) (encNat (w.filter (·)).length) := by
  suffices ∀ (xs : Word) (n0 n1 : Nat),
      Nat.iterate countBitsStepW xs.length (pairWord xs (pairWord (encNat n0) (encNat n1))) =
        pairWord [] (pairWord (encNat (n0 + (xs.filter (!·)).length)) (encNat (n1 + (xs.filter (·)).length))) by
    unfold countBitsW
    simpa [encNat] using congrArg sndWord (this w 0 0)
  intro xs; induction xs with
  | nil => intro n0 n1; rfl
  | cons b bs ih =>
      intro n0 n1
      rw [List.length_cons, Function.iterate_succ_apply]
      cases b
      · have h1 : countBitsStepW (pairWord (false :: bs) (pairWord (encNat n0) (encNat n1))) =
            pairWord bs (pairWord (encNat (n0 + 1)) (encNat n1)) := by
          simp [countBitsStepW, encNat_succ_cons]
        rw [h1, ih (n0 + 1) n1]
        simp [List.filter, Nat.add_assoc, Nat.add_comm 1]
      · have h1 : countBitsStepW (pairWord (true :: bs) (pairWord (encNat n0) (encNat n1))) =
            pairWord bs (pairWord (encNat n0) (encNat (n1 + 1))) := by
          simp [countBitsStepW, encNat_succ_cons]
        rw [h1, ih n0 (n1 + 1)]
        simp [List.filter, Nat.add_assoc, Nat.add_comm 1]

private def expandVarsStepW (s acc : Word) : Word :=
  let j := fstWord acc
  let out := sndWord acc
  if j.isEmpty then acc
  else pairWord j.tail (pairWord (encTag5 0 ++ (true :: (j.tail ++ j.tail ++ s))) out)

private def encExpandVarsW (k s tail : Word) : Word :=
  if k.isEmpty then tail
  else
    let out := sndWord (Nat.iterate (expandVarsStepW s) k.tail.length (pairWord k.tail tail))
    pairWord (encTag5 0 ++ s) out

private theorem core_encExpandVarsW {fk fs ft : Word → Word}
    (hk : CorePolyTimeFn fk) (hs : CorePolyTimeFn fs) (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun x => encExpandVarsW (fk x) (fs x) (ft x)) := by
  have hs_u := core_fst_of core_snd
  have hacc := core_fst
  have hj := core_fst_of hacc
  have hout := core_snd_of hacc
  have hjt := core_tailW_of hj
  have hvar := core_append (core_const (encTag5 0))
    (core_consBit_of (core_append hjt (core_append hjt (core_fst_of (core_snd_of core_snd)))) true)
  have hst : CorePolyTimeFn (fun p => expandVarsStepW (fstWord (sndWord (sndWord p))) (fstWord p)) :=
    (core_iteBool (core_isNil_of hj) hacc (core_pair hjt (core_pair hvar hout))).of_eq fun _ => by
      simp [expandVarsStepW, List.append_assoc]
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ j out : Word, acc = pairWord j out ∧
      j.length ≤ (fstWord u).tail.length ∧
      out.length ≤ (sndWord (sndWord u)).length +
        ((fstWord u).tail.length - j.length) * (4 * (fstWord u).length + 2 * (fstWord (sndWord u)).length + 14)
  have hloop := core_iter_env (step := fun a u => expandVarsStepW (fstWord (sndWord u)) a)
    (core_tailW_of core_fst) (core_pair (core_tailW_of core_fst) (core_snd_of core_snd)) hst Inv 20 2
    (fun u => ⟨(fstWord u).tail, sndWord (sndWord u), rfl, Nat.le_refl _, by simp⟩)
    (fun u acc ⟨j, out, hacc', hj, hout⟩ => by
      subst hacc'
      have hu := pairWord_decomp_le u
      have hu2 := pairWord_decomp_le (sndWord u)
      have h1p : 1 ≤ (u.length + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hkt : (fstWord u).tail.length ≤ (fstWord u).length := by cases fstWord u <;> simp
      have hmul : ((fstWord u).tail.length - j.length) *
          (4 * (fstWord u).length + 2 * (fstWord (sndWord u)).length + 14) ≤
          (u.length + 1) * (14 * (u.length + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hmul' : (u.length + 1) * (14 * (u.length + 1)) = 14 * (u.length + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.mul_left_comm (u.length + 1) 14 (u.length + 1)]
      have hfu_sq : (fstWord u).length ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      refine ⟨?_, ?_⟩
      · rw [pairWord_length]
        have htl : (sndWord (sndWord u)).length ≤ (u.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        omega
      · unfold expandVarsStepW
        simp only [fstWord_pairWord, sndWord_pairWord]
        cases hjc : j with
        | nil => exact ⟨[], out, rfl, by simp, by simpa [hjc] using hout⟩
        | cons _ js =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            refine ⟨js, _, rfl, by rw [hjc] at hj; simp at hj ⊢; omega, ?_⟩
            rw [pairWord_length, List.length_append, List.length_cons, List.length_append,
              List.length_append]
            rw [hjc] at hj hout
            simp only [List.length_cons] at hj hout
            have hsub : (fstWord u).tail.length - js.length = ((fstWord u).tail.length - (js.length + 1)) + 1 := by
              omega
            rw [hsub, Nat.add_mul, Nat.one_mul]
            have htg5 : (encTag5 0).length = 5 := rfl
            rw [htg5]; omega)
  have hbase : CorePolyTimeFn (fun u => encExpandVarsW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) :=
    (core_iteBool (core_isNil_of core_fst) (core_snd_of core_snd)
      (core_pair (core_append (core_const (encTag5 0)) (core_fst_of core_snd))
        (core_snd_of hloop))).of_eq fun _ => rfl
  exact (core_comp hbase (core_pair hk (core_pair hs ht))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private theorem expandShift_eq_odd (m : Nat) : expandShift (m + 1) = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [expandShift, ih]; omega

private theorem encExpandVarsW_enc (k s : Nat) (ts : List LLLTok) :
    encExpandVarsW (encNat k) (encNat s) (encTokList ts) =
      encTokList (((expandVars k).map (fun x => LLLTok.var (x + s))) ++ ts) := by
  have htail : ∀ (m s : Nat) (ys : List LLLTok),
      ∃ mid : List LLLTok,
        sndWord (Nat.iterate (expandVarsStepW (encNat s)) m (pairWord (encNat m) (encTokList ys))) =
          encTokList (mid ++ ys) ∧
        (LLLTok.var s :: mid = (expandVars (m + 1)).map (fun x => LLLTok.var (x + s))) := by
    intro m; induction m with
    | zero =>
        intro s ys
        exact ⟨[], rfl, by simp [expandVars]⟩
    | succ m ih =>
        intro s ys
        rw [Nat.add_zero] at *
        have hstep : expandVarsStepW (encNat s) (pairWord (encNat (m + 1)) (encTokList ys)) =
            pairWord (encNat m) (encTokList (.var (expandShift (m + 1) + s) :: ys)) := by
          simp only [expandVarsStepW, fstWord_pairWord, sndWord_pairWord, encNat,
            List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
            encTokList_cons_eq']
          have htok : encTag5 0 ++ true :: (List.replicate m true ++ List.replicate m true ++ List.replicate s true) =
              encTok (.var (expandShift (m + 1) + s)) := by
            rw [encTok_var_eq]
            congr 1
            rw [expandShift_eq_odd, encNat, List.append_assoc,
              ← List.replicate_add, ← List.replicate_add, ← List.replicate_succ]
            congr 1; omega
          rw [htok]
        obtain ⟨mid, hrec, hmid⟩ := ih s (.var (expandShift (m + 1) + s) :: ys)
        refine ⟨mid ++ [.var (expandShift (m + 1) + s)], ?_, ?_⟩
        · rw [Function.iterate_succ_apply, hstep, hrec]
          simp [List.append_assoc]
        · rw [← List.cons_append, hmid]
          simp [expandVars, List.map_append]
  cases k with
  | zero => rfl
  | succ m =>
      obtain ⟨mid, hrec, hmid⟩ := htail m s ts
      unfold encExpandVarsW
      simp only [encNat, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons, List.length_replicate]
      change pairWord (encTag5 0 ++ encNat s)
        (sndWord (Nat.iterate (expandVarsStepW (encNat s)) m (pairWord (encNat m) (encTokList ts)))) = _
      rw [hrec, ← encTok_var_eq, ← encTokList_cons_eq', ← List.cons_append, hmid]

private def expandBangStepW (acc : Word) : Word :=
  let j := fstWord acc
  let out := sndWord acc
  if j.isEmpty then acc
  else pairWord j.tail (pairWord (encTok .contractBang) (pairWord (encTok (.var 0)) out))

private def encExpandBangTopW (k bodyToks : Word) : Word :=
  if k.isEmpty then pairWord (encTok .weakenBang) (pairWord (encTok (.var 0)) bodyToks)
  else sndWord (Nat.iterate expandBangStepW k.tail.length (pairWord k.tail bodyToks))

private theorem core_encExpandBangTopW {fk fb : Word → Word}
    (hk : CorePolyTimeFn fk) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => encExpandBangTopW (fk x) (fb x)) := by
  have hj := core_fst
  have ho := core_snd
  have hst : CorePolyTimeFn expandBangStepW :=
    (core_iteBool (core_isNil_of hj) core_id
      (core_pair (core_tailW_of hj) (core_pair (core_const (encTok .contractBang))
        (core_pair (core_const (encTok (.var 0))) ho)))).of_eq fun _ => rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ j out : Word, acc = pairWord j out ∧
      j.length ≤ (fstWord u).tail.length ∧
      out.length ≤ (sndWord u).length + 24 * ((fstWord u).tail.length - j.length)
  have hloop := core_iter_env (step := fun a _ => expandBangStepW a)
    (core_tailW_of core_fst) (core_pair (core_tailW_of core_fst) core_snd) (core_comp hst core_fst)
    Inv 30 1
    (fun u => ⟨(fstWord u).tail, sndWord u, rfl, Nat.le_refl _, by simp⟩)
    (fun u acc ⟨j, out, hacc, hj', hout⟩ => by
      subst hacc
      have hu := pairWord_decomp_le u
      have hkt : (fstWord u).tail.length ≤ (fstWord u).length := by cases fstWord u <;> simp
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, Nat.pow_one]; omega
      · unfold expandBangStepW; simp only [fstWord_pairWord, sndWord_pairWord]
        cases hjc : j with
        | nil => exact ⟨[], out, rfl, by simp, by simpa [hjc] using hout⟩
        | cons _ js =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            refine ⟨js, _, rfl, by rw [hjc] at hj'; simp at hj' ⊢; omega, ?_⟩
            have h1 : (encTok .contractBang).length = 5 := rfl
            have h2 : (encTok (.var 0)).length = 5 := rfl
            rw [pairWord_length, pairWord_length, h1, h2]
            rw [hjc] at hj' hout; simp only [List.length_cons] at hj' hout
            have hsub : (fstWord u).tail.length - js.length = ((fstWord u).tail.length - (js.length + 1)) + 1 := by
              omega
            rw [hsub, Nat.mul_add, Nat.mul_one]; omega)
  have hbase : CorePolyTimeFn (fun u => encExpandBangTopW (fstWord u) (sndWord u)) :=
    (core_iteBool (core_isNil_of core_fst)
      (core_pair (core_const (encTok .weakenBang)) (core_pair (core_const (encTok (.var 0))) core_snd))
      (core_snd_of hloop)).of_eq fun _ => rfl
  exact (core_comp hbase (core_pair hk hb)).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private theorem encExpandBangTopW_enc (k : Nat) (body : LLLTerm) :
    encExpandBangTopW (encNat k) (encTokList (toToks body)) =
      encTokList (toToks (expandBangTop k body)) := by
  have hiter : ∀ (m : Nat) (ts : List LLLTok),
      sndWord (Nat.iterate expandBangStepW m (pairWord (encNat m) (encTokList ts))) =
        encTokList ((List.replicate m [.contractBang, .var 0]).flatten ++ ts) := by
    intro m; induction m with
    | zero => intro ts; rfl
    | succ m ih =>
        intro ts
        rw [Function.iterate_succ_apply]
        have h1 : expandBangStepW (pairWord (encNat (m + 1)) (encTokList ts)) =
            pairWord (encNat m) (encTokList (.contractBang :: .var 0 :: ts)) := by
          simp [expandBangStepW, encNat, List.replicate_succ, encTokList_cons_eq']
        rw [h1, ih (.contractBang :: .var 0 :: ts)]
        simp [List.replicate_succ', List.append_assoc]
  have htok : ∀ (m : Nat) (b : LLLTerm),
      toToks (expandBangTop (m + 1) b) =
        (List.replicate m [.contractBang, .var 0]).flatten ++ toToks b := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro b
        simp only [expandBangTop, toToks, List.cons_append, List.nil_append, ih b,
          List.replicate_succ, List.flatten_cons, List.append_assoc]
  cases k with
  | zero => rfl
  | succ m =>
      unfold encExpandBangTopW
      simp only [encNat, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons, List.length_replicate]
      exact (hiter m (toToks body)).trans (congrArg encTokList (htok m body).symm)

private def wordChainStepW (acc : Word) : Word :=
  let rm := fstWord acc
  let s1 := sndWord acc
  let i0 := fstWord s1
  let s2 := sndWord s1
  let i1 := fstWord s2
  let out := sndWord s2
  if rm.isEmpty then acc
  else if rm.headD false then
    pairWord rm.tail (pairWord i0 (pairWord i1.tail
      (pairWord (encTok .app) (pairWord (encTag5 0 ++ i1) out))))
  else
    pairWord rm.tail (pairWord i0.tail (pairWord i1
      (pairWord (encTok .app) (pairWord (encTag5 0 ++ i0) out))))

private def encWordChainW (revW c0 c1 : Word) : Word :=
  sndWord (sndWord (sndWord (Nat.iterate wordChainStepW revW.length
    (pairWord revW (pairWord c0 (pairWord (c0 ++ c1) (pairWord (encTok (.var 0)) [])))))))

private theorem core_encWordChainW {fr fc0 fc1 : Word → Word}
    (hr : CorePolyTimeFn fr) (h0 : CorePolyTimeFn fc0) (h1 : CorePolyTimeFn fc1) :
    CorePolyTimeFn (fun x => encWordChainW (fr x) (fc0 x) (fc1 x)) := by
  have hrm := core_fst
  have hs1 := core_snd
  have hi0 := core_fst_of hs1
  have hs2 := core_snd_of hs1
  have hi1 := core_fst_of hs2
  have ho := core_snd_of hs2
  have hbt := core_pair (core_const (encTok .app)) (core_pair (core_append (core_const (encTag5 0)) hi1) ho)
  have hbf := core_pair (core_const (encTok .app)) (core_pair (core_append (core_const (encTag5 0)) hi0) ho)
  have hst : CorePolyTimeFn wordChainStepW :=
    (core_iteBool (core_isNil_of hrm) core_id
      (core_iteBool (core_headD_bit hrm)
        (core_pair (core_tailW_of hrm) (core_pair hi0 (core_pair (core_tailW_of hi1) hbt)))
        (core_pair (core_tailW_of hrm) (core_pair (core_tailW_of hi0) (core_pair hi1 hbf))))).of_eq
      fun _ => rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rm i0 i1 out : Word, acc = pairWord rm (pairWord i0 (pairWord i1 out)) ∧
      rm.length ≤ (fstWord u).length ∧
      i0.length ≤ (fstWord (sndWord u)).length ∧
      i1.length ≤ (fstWord (sndWord u)).length + (sndWord (sndWord u)).length ∧
      out.length ≤ 12 + ((fstWord u).length - rm.length) * (2 * u.length + 24)
  have hloop := core_iter_env (step := fun a _ => wordChainStepW a)
    core_fst
    (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_pair (core_append (core_fst_of core_snd) (core_snd_of core_snd))
        (core_const (pairWord (encTok (.var 0)) [])))))
    (core_comp hst core_fst) Inv 40 2
    (fun u => ⟨fstWord u, fstWord (sndWord u), fstWord (sndWord u) ++ sndWord (sndWord u),
      pairWord (encTok (.var 0)) [], rfl, Nat.le_refl _, Nat.le_refl _,
      by simp [List.length_append], by simp [pairWord_length]; decide⟩)
    (fun u acc ⟨rm, i0, i1, out, hacc, hrm', hi0', hi1', hout⟩ => by
      subst hacc
      have hu := pairWord_decomp_le u
      have hu2 := pairWord_decomp_le (sndWord u)
      have h1p : 1 ≤ (u.length + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hmul : ((fstWord u).length - rm.length) * (2 * u.length + 24) ≤ (u.length + 1) * (24 * (u.length + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hmul' : (u.length + 1) * (24 * (u.length + 1)) = 24 * (u.length + 1) ^ 2 := by
        rw [Nat.pow_two, Nat.mul_left_comm (u.length + 1) 24 (u.length + 1)]
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, pairWord_length]
        have hu1_le : u.length + 1 ≤ (u.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      · unfold wordChainStepW
        simp only [fstWord_pairWord, sndWord_pairWord]
        cases hrmc : rm with
        | nil => exact ⟨[], i0, i1, out, rfl, by simp, hi0', hi1', by simpa [hrmc] using hout⟩
        | cons b bs =>
            rw [hrmc] at hrm' hout
            simp only [List.length_cons] at hrm' hout
            have hsub : (fstWord u).length - bs.length = ((fstWord u).length - (bs.length + 1)) + 1 := by omega
            have ha : (encTok .app).length = 5 := rfl
            have ht5 : (encTag5 0).length = 5 := rfl
            cases b <;> simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              List.headD_cons, List.tail_cons]
            · refine ⟨bs, i0.tail, i1, _, rfl, by omega, by (cases i0 <;> simp at hi0' ⊢); omega, hi1', ?_⟩
              rw [pairWord_length, pairWord_length, List.length_append, ha, ht5, hsub, Nat.add_mul, Nat.one_mul]
              omega
            · refine ⟨bs, i0, i1.tail, _, rfl, by omega, hi0', by (cases i1 <;> simp at hi1' ⊢); omega, ?_⟩
              rw [pairWord_length, pairWord_length, List.length_append, ha, ht5, hsub, Nat.add_mul, Nat.one_mul]
              omega)
  have hbase : CorePolyTimeFn (fun u => encWordChainW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) :=
    (core_snd_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl
  exact (core_comp hbase (core_pair hr (core_pair h0 h1))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private theorem range_eq_range' : ∀ n : Nat, List.range n = List.range' 0 n
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, range_eq_range' n, show n + 1 = n + 1 from rfl, List.range'_concat]
      simp [Nat.one_mul]

private theorem wordChainStepW_step_false (suf : Word) (a0 a1 : Nat) (acc : Word) :
    wordChainStepW (pairWord (false :: suf) (pairWord (encNat (a0 + 1)) (pairWord (encNat a1) acc))) =
      pairWord suf (pairWord (encNat a0) (pairWord (encNat a1)
        (pairWord (encTok .app) (pairWord (encTok (.var (a0 + 1))) acc)))) := by
  simp [wordChainStepW, encNat, List.replicate_succ, encTok_var_eq]

private theorem wordChainStepW_step_true (suf : Word) (a0 a1 : Nat) (acc : Word) :
    wordChainStepW (pairWord (true :: suf) (pairWord (encNat a0) (pairWord (encNat (a1 + 1)) acc))) =
      pairWord suf (pairWord (encNat a0) (pairWord (encNat a1)
        (pairWord (encTok .app) (pairWord (encTok (.var (a1 + 1))) acc)))) := by
  simp [wordChainStepW, encNat, List.replicate_succ, encTok_var_eq]

private theorem encWordChainW_enc (w : LLLWord) :
    encWordChainW w.reverse (encNat (w.filter (!·)).length) (encNat (w.filter (·)).length) =
      encTokList (toToks (buildWordChain w
        (List.range (w.filter (!·)).length) (List.range' (w.filter (!·)).length (w.filter (·)).length))) := by
  have hgen : ∀ (xs : LLLWord) (a0 a1 : Nat) (suf : Word),
      Nat.iterate wordChainStepW xs.length
        (pairWord (xs.reverse ++ suf)
          (pairWord (encNat (a0 + (xs.filter (!·)).length))
            (pairWord (encNat (a1 + (xs.filter (·)).length)) (encTokList [.var 0])))) =
      pairWord suf
        (pairWord (encNat a0)
          (pairWord (encNat a1)
            (encTokList (toToks (buildWordChain xs
              (List.range' a0 (xs.filter (!·)).length)
              (List.range' a1 (xs.filter (·)).length)))))) := by
    intro xs; induction xs with
    | nil => intro a0 a1 suf; rfl
    | cons b bs ih =>
        intro a0 a1 suf
        rw [List.length_cons, Function.iterate_succ_apply', List.reverse_cons, List.append_assoc,
          List.singleton_append]
        cases b
        · have hflt0 : ((false :: bs).filter (!·)).length = (bs.filter (!·)).length + 1 := by
            simp [List.filter]
          have hflt1 : ((false :: bs).filter (·)).length = (bs.filter (·)).length := by
            simp [List.filter]
          rw [hflt0, hflt1, show a0 + ((bs.filter (!·)).length + 1) = (a0 + 1) + (bs.filter (!·)).length by omega]
          rw [ih (a0 + 1) a1 (false :: suf), wordChainStepW_step_false,
            ← encTokList_cons_eq', ← encTokList_cons_eq']
          simp [List.range', buildWordChain, toToks]
        · have hflt0 : ((true :: bs).filter (!·)).length = (bs.filter (!·)).length := by
            simp [List.filter]
          have hflt1 : ((true :: bs).filter (·)).length = (bs.filter (·)).length + 1 := by
            simp [List.filter]
          rw [hflt0, hflt1, show a1 + ((bs.filter (·)).length + 1) = (a1 + 1) + (bs.filter (·)).length by omega]
          rw [ih a0 (a1 + 1) (true :: suf), wordChainStepW_step_true,
            ← encTokList_cons_eq', ← encTokList_cons_eq']
          simp [List.range', buildWordChain, toToks]
  have h := congrArg (fun z => sndWord (sndWord (sndWord z)))
    (hgen w 0 (w.filter (!·)).length [])
  simp only [List.append_nil, Nat.zero_add, sndWord_pairWord] at h
  unfold encWordChainW
  rw [List.length_reverse, encNat_add, range_eq_range',
    show (pairWord (encTok (.var 0)) [] : Word) = encTokList [.var 0] from rfl]
  exact h

private def encInitWordParaW (w c0 c1 : Word) : Word :=
  let s1 := if c1.isEmpty then [true] else (c1.tail ++ c1.tail ++ [true])
  let vars0 := encExpandVarsW c0 s1 (encExpandVarsW c1 [] [])
  let chain := encWordChainW (revBitsW w) c0 c1
  let paraBody := appendListW vars0 (pairWord (encTok .lam) chain)
  pairWord (encTag5 14 ++ (c0 ++ c1)) paraBody

private theorem core_encInitWordParaW {fw fc0 fc1 : Word → Word}
    (hw : CorePolyTimeFn fw) (h0 : CorePolyTimeFn fc0) (h1 : CorePolyTimeFn fc1) :
    CorePolyTimeFn (fun x => encInitWordParaW (fw x) (fc0 x) (fc1 x)) := by
  have hc0 := core_fst_of core_snd
  have hc1 := core_snd_of core_snd
  have hs1' := core_iteBool (core_isNil_of hc1) (core_const [true])
    (core_append (core_tailW_of hc1) (core_append (core_tailW_of hc1) (core_const [true])))
  have hv1 := core_encExpandVarsW hc1 (core_const []) (core_const [])
  have hv0 := core_encExpandVarsW hc0 hs1' hv1
  have hch := core_encWordChainW (core_revBits core_fst) hc0 hc1
  have hpb := core_appendList hv0 (core_pair (core_const (encTok .lam)) hch)
  have hbase : CorePolyTimeFn (fun u => encInitWordParaW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) :=
    (core_pair (core_append (core_const (encTag5 14)) (core_append hc0 hc1)) hpb).of_eq fun _ => by
      simp [encInitWordParaW, List.append_assoc]
  exact (core_comp hbase (core_pair hw (core_pair h0 h1))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-- Word-level polynomial-time initializer computing `encTokList (toToks (.app P (promoteWordLLL d_in w)))`. -/
def encInitTermLLLW (P : LLLTerm) (d_in : Nat) (w : Word) : Word :=
  let cs := countBitsW w
  let c0 := fstWord cs
  let c1 := sndWord cs
  let body1 := encExpandBangTopW c1 (encInitWordParaW w c0 c1)
  let body0 := encExpandBangTopW c0 (pairWord (encTok .lam) body1)
  let encW := pairWord (encTok .tLam) (pairWord (encTok .lam) body0)
  let promW := pushCopiesW (encNat d_in) (encTok .lightProm0) encW
  pairWord (encTok .app) (appendListW (encTokList (toToks P)) promW)

/-- `encInitTermLLLW P d_in` belongs to `CorePolyTimeFn`. -/
theorem core_encInitTermLLLW (P : LLLTerm) (d_in : Nat) :
    CorePolyTimeFn (encInitTermLLLW P d_in) := by
  have hcs := core_countBitsW core_id
  have hc0 := core_fst_of hcs
  have hc1 := core_snd_of hcs
  have hinner := core_encInitWordParaW core_id hc0 hc1
  have hbody1 := core_encExpandBangTopW hc1 hinner
  have hbody0 := core_encExpandBangTopW hc0 (core_pair (core_const (encTok .lam)) hbody1)
  have hencW := core_pair (core_const (encTok .tLam)) (core_pair (core_const (encTok .lam)) hbody0)
  have hpromW := core_pushCopies (core_const (encNat d_in)) (core_const (encTok .lightProm0)) hencW
  exact (core_pair (core_const (encTok .app))
    (core_appendList (core_const (encTokList (toToks P))) hpromW)).of_eq fun _ => rfl

private theorem expandVars_len : ∀ k : Nat, (expandVars k).length = k
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by simp [expandVars, expandVars_len (m + 1)]

/-- Exact simulation of `encTokList (toToks (.app P (promoteWordLLL d_in w)))` by `encInitTermLLLW`. -/
theorem encInitTermLLLW_enc (P : LLLTerm) (d_in : Nat) (w : LLLWord) :
    encInitTermLLLW P d_in w = encTokList (toToks (.app P (promoteWordLLL d_in w))) := by
  let c0 := (w.filter (!·)).length
  let c1 := (w.filter (·)).length
  have hs1_all : ∀ k : Nat, (if (encNat k).isEmpty then [true] else (encNat k).tail ++ (encNat k).tail ++ [true]) =
      encNat (expandShift k) := fun k => by
    cases k with
    | zero => rfl
    | succ m =>
        simp only [encNat, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, expandShift_eq_odd]
        rw [List.append_assoc, show [true] = List.replicate 1 true from rfl,
          ← List.replicate_add, ← List.replicate_add,
          show true :: List.replicate (2 * m) true = List.replicate (2 * m + 1) true from rfl]
        congr 1; omega
  have hs1 := hs1_all c1
  have hvars1 : encExpandVarsW (encNat c1) [] [] =
      encTokList ((expandVars c1).map LLLTok.var) := by
    have h := encExpandVarsW_enc c1 0 []
    rw [show encNat 0 = [] from rfl, show encTokList [] = [] from rfl] at h
    simpa [Nat.add_zero] using h
  have hvars0 : encExpandVarsW (encNat c0) (encNat (expandShift c1))
      (encTokList ((expandVars c1).map LLLTok.var)) =
      encTokList (((expandVars c0).map (fun x => LLLTok.var (x + expandShift c1))) ++
        (expandVars c1).map LLLTok.var) :=
    encExpandVarsW_enc c0 (expandShift c1) ((expandVars c1).map LLLTok.var)
  have hvars_all : (((expandVars c0).map (fun x => LLLTok.var (x + expandShift c1))) ++
      (expandVars c1).map LLLTok.var) =
      toToksList (((expandVars c0).map (· + expandShift c1) ++ expandVars c1).map LLLTerm.var) := by
    have hmap : ∀ xs : List Nat, xs.map LLLTok.var = toToksList (xs.map LLLTerm.var) := fun xs => by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [toToksList, toToks, ih]
    rw [List.map_append, toToksList_append, ← hmap, ← hmap, List.map_map]
    rfl
  have hprom_tok : ∀ (d : Nat) (t : LLLTerm),
      pushCopiesW (encNat d) (encTok .lightProm0) (encTokList (toToks t)) =
        encTokList (toToks (promoteClosed d t)) := by
    intro d t
    change pushCopiesW (encNat d) (encTok .lightProm0) (encWordList ((toToks t).map encTok)) = _
    rw [pushCopiesW_encWordList]
    induction d with
    | zero => rfl
    | succ d ih =>
        rw [List.replicate_succ, List.cons_append]
        change pairWord (encTok .lightProm0)
          (encWordList (List.replicate d (encTok .lightProm0) ++ List.map encTok (toToks t))) = _
        rw [ih]
        rfl
  unfold encInitTermLLLW encInitWordParaW
  dsimp only
  rw [countBitsW_eq, fstWord_pairWord, sndWord_pairWord, hs1, hvars1, hvars0, hvars_all,
    revBitsW_eq, encWordChainW_enc]
  have hpara : appendListW
      (encTokList (toToksList (((expandVars c0).map (· + expandShift c1) ++ expandVars c1).map LLLTerm.var)))
      (pairWord (encTok .lam) (encTokList (toToks (buildWordChain w (List.range c0) (List.range' c0 c1))))) =
      encTokList (toToksList (((expandVars c0).map (· + expandShift c1) ++ expandVars c1).map LLLTerm.var) ++
        toToks (.lam (.tvar 0) (buildWordChain w (List.range c0) (List.range' c0 c1)))) := by
    rw [← encTokList_cons_eq', appendListW_encTokList]
    rfl
  rw [hpara]
  have hlen_args : c0 + c1 = (((expandVars c0).map (· + expandShift c1) ++ expandVars c1).map LLLTerm.var).length := by
    simp [expandVars_len]
  rw [encNat_add, hlen_args, ← encTok_paraProm_eq]
  let args := ((expandVars c0).map (· + expandShift c1) ++ expandVars c1).map LLLTerm.var
  let ch := buildWordChain w (List.range c0) (List.range' c0 c1)
  let p := LLLTerm.paraProm args (.lam (.tvar 0) ch)
  let l1 := LLLTerm.lam (.bang (.lolli (.tvar 0) (.tvar 0))) (expandBangTop c1 p)
  rw [show pairWord (encTok (.paraProm args.length)) (encTokList (toToksList args ++
      toToks (.lam (.tvar 0) ch))) = encTokList (toToks p) from rfl]
  rw [encExpandBangTopW_enc c1 p]
  rw [show pairWord (encTok .lam) (encTokList (toToks (expandBangTop c1 p))) =
      encTokList (toToks l1) from rfl]
  rw [encExpandBangTopW_enc c0 l1]
  rw [show pairWord (encTok .tLam) (pairWord (encTok .lam)
      (encTokList (toToks (expandBangTop c0 l1)))) = encTokList (toToks (encodeWordLLL w)) from rfl]
  rw [hprom_tok d_in (encodeWordLLL w), appendListW_encTokList, ← encTokList_cons_eq']
  rfl

/-! ## Section 2: `termSize` / `boxDepth` Bounds and `LLL2 → FP` Soundness -/

private theorem termSize_buildWordChain_le :
    ∀ (w : LLLWord) (vs0 vs1 : List Nat),
      termSize (buildWordChain w vs0 vs1) ≤ 2 * w.length + 1
  | [], _, _ => by simp [buildWordChain, termSize]
  | false :: w, [], vs1 =>
      Nat.le_trans (termSize_buildWordChain_le w [] vs1) (by simp)
  | false :: w, _ :: vs0, vs1 => by
      have ih := termSize_buildWordChain_le w vs0 vs1
      simp only [buildWordChain, termSize, List.length_cons]
      omega
  | true :: w, vs0, [] =>
      Nat.le_trans (termSize_buildWordChain_le w vs0 []) (by simp)
  | true :: w, vs0, _ :: vs1 => by
      have ih := termSize_buildWordChain_le w vs0 vs1
      simp only [buildWordChain, termSize, List.length_cons]
      omega

private theorem termSizeList_map_var (xs : List Nat) :
    termSizeList (xs.map LLLTerm.var) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [termSizeList, termSize, ih, Nat.add_comm]

private theorem termSize_expandBangTop_le :
    ∀ (k : Nat) (b : LLLTerm), termSize (expandBangTop k b) ≤ 2 * k + 2 + termSize b
  | 0, b => by simp [expandBangTop, termSize]
  | 1, b => by simp [expandBangTop, termSize]
  | m + 2, b => by
      have ih := termSize_expandBangTop_le (m + 1) b
      simp only [expandBangTop, termSize]
      omega

private theorem filter_counts_sum (w : LLLWord) :
    (w.filter (!·)).length + (w.filter (·)).length = w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [List.filter] <;> omega

private theorem termSize_encodeWordLLL_le (w : LLLWord) :
    termSize (encodeWordLLL w) ≤ 7 * w.length + 12 := by
  have hc := filter_counts_sum w
  let c0 := (w.filter (!·)).length
  let c1 := (w.filter (·)).length
  let args := ((expandVars c0).map (· + expandShift c1) ++ expandVars c1).map LLLTerm.var
  let ch := buildWordChain w (List.range c0) (List.range' c0 c1)
  have h1 := termSize_expandBangTop_le c0 (.lam (.bang (.lolli (.tvar 0) (.tvar 0)))
    (expandBangTop c1 (.paraProm args (.lam (.tvar 0) ch))))
  have h2 := termSize_expandBangTop_le c1 (.paraProm args (.lam (.tvar 0) ch))
  have h3 := termSize_buildWordChain_le w (List.range c0) (List.range' c0 c1)
  have h4 := termSizeList_map_var ((expandVars c0).map (· + expandShift c1) ++ expandVars c1)
  simp only [List.length_append, List.length_map, expandVars_len] at h4
  dsimp only [encodeWordLLL]
  change 1 + (1 + termSize (expandBangTop c0 (.lam (.bang (.lolli (.tvar 0) (.tvar 0)))
    (expandBangTop c1 (.paraProm args (.lam (.tvar 0) ch)))))) ≤ 7 * w.length + 12
  simp only [termSize] at h1 h2
  change termSizeList args = c0 + c1 at h4
  change termSize ch ≤ 2 * w.length + 1 at h3
  rw [h4] at h2
  omega

private theorem termSize_promoteClosed (d : Nat) (t : LLLTerm) :
    termSize (promoteClosed d t) = d + termSize t := by
  induction d with
  | zero => simp [promoteClosed]
  | succ d ih => simp [promoteClosed, termSize, termSizeOpt, ih]; omega

private theorem boxDepth_buildWordChain :
    ∀ (w : LLLWord) (vs0 vs1 : List Nat), boxDepth (buildWordChain w vs0 vs1) = 0
  | [], _, _ => rfl
  | false :: w, [], vs1 => boxDepth_buildWordChain w [] vs1
  | false :: w, _ :: vs0, vs1 => by simp [buildWordChain, boxDepth, boxDepth_buildWordChain w vs0 vs1]
  | true :: w, vs0, [] => boxDepth_buildWordChain w vs0 []
  | true :: w, vs0, _ :: vs1 => by simp [buildWordChain, boxDepth, boxDepth_buildWordChain w vs0 vs1]

private theorem boxDepthList_map_var : ∀ xs : List Nat, boxDepthList (xs.map LLLTerm.var) = 0
  | [] => rfl
  | _ :: xs => by simp [boxDepthList, boxDepth, boxDepthList_map_var xs]

private theorem boxDepth_expandBangTop :
    ∀ (k : Nat) (b : LLLTerm), boxDepth (expandBangTop k b) = boxDepth b
  | 0, b => by simp [expandBangTop, boxDepth]
  | 1, _ => rfl
  | m + 2, b => by simp [expandBangTop, boxDepth, boxDepth_expandBangTop (m + 1) b]

private theorem boxDepth_encodeWordLLL (w : LLLWord) : boxDepth (encodeWordLLL w) = 1 := by
  dsimp only [encodeWordLLL]
  simp only [boxDepth, boxDepth_expandBangTop, boxDepth_buildWordChain, boxDepthList_map_var,
    Nat.max_zero, Nat.zero_max]

private theorem boxDepth_promoteClosed (d : Nat) (t : LLLTerm) :
    boxDepth (promoteClosed d t) = boxDepth t + d := by
  induction d with
  | zero => simp [promoteClosed]
  | succ d ih => simp [promoteClosed, boxDepth, boxDepthOpt, ih]; omega

/-- **LLL2 Soundness (`LLL2 ⊆ FP`, CorePolyTimeFn):**
Every `LLL2`-computable binary word function `F : LLLWord → LLLWord` belongs to `CorePolyTimeFn`
via Girard's contraction-rank-independent `(2 * S) ^ (2 ^ (d + 1))` normalization bound,
`normAtDepthTokCapW`, and `decodeWordTokW`. -/
theorem inLLLComputable_to_corePolyTimeFn (F : LLLWord → LLLWord) (hF : InLLLComputable F) :
    CorePolyTimeFn F := by
  rcases hF with ⟨d_in, d_out, P, hP, hspec⟩
  let D := max (boxDepth P) (d_in + 1)
  let K := termSize P + d_in + 20
  let deg := 2 ^ (D + 1)
  let B₁ := (2 * K) ^ deg
  let B₂ := 42 * B₁ * B₁ + 77 * B₁ + 7
  have hB₁_pos : 1 ≤ B₁ := Nat.one_le_pow _ _ (by omega)
  let evalW : Word → Word := fun w =>
    decodeWordTokW (normAtDepthTokCapW (List.replicate (B₂ * (w.length + 1) ^ (2 * deg)) true)
      (List.replicate (B₁ * (w.length + 1) ^ deg) true) D (encInitTermLLLW P d_in w))
  have hcore : CorePolyTimeFn evalW :=
    core_decodeWordTokW (core_normAtDepthTokCap D
      (core_polyBudget B₂ (2 * deg)) (core_polyBudget B₁ deg) (core_encInitTermLLLW P d_in))
  refine hcore.of_eq fun w => ?_
  let t0 := LLLTerm.app P (promoteWordLLL d_in w)
  have ht0 : HasLLLType [] t0 (WordLLLAt d_out) :=
    .lolliE .nil hP (promoteWordLLL_hasType d_in w)
  have hbd : boxDepth t0 ≤ D := by
    simp [t0, boxDepth, promoteWordLLL, boxDepth_promoteClosed, boxDepth_encodeWordLLL, D]
    omega
  have hsz : termSize t0 ≤ K * (w.length + 1) := by
    have h1 := termSize_encodeWordLLL_le w
    have h2 := termSize_promoteClosed d_in (encodeWordLLL w)
    have hK : termSize t0 ≤ 7 * w.length + K := by
      simp only [t0, termSize, promoteWordLLL, K]
      omega
    have h7 : 7 * w.length ≤ K * w.length := Nat.mul_le_mul_right w.length (by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hgas : (2 * termSize t0) ^ (2 ^ (D + 1)) ≤ B₁ * (w.length + 1) ^ deg := by
    have h2s : 2 * termSize t0 ≤ (2 * K) * (w.length + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hsz
    calc (2 * termSize t0) ^ (2 ^ (D + 1))
        ≤ ((2 * K) * (w.length + 1)) ^ deg := Nat.pow_le_pow_left h2s deg
      _ = B₁ * (w.length + 1) ^ deg := by rw [Nat.mul_pow]
  have hC : 7 * ((2 * termSize t0) ^ (2 ^ (D + 1))) *
      (11 + 6 * ((2 * termSize t0) ^ (2 ^ (D + 1)))) + 7 ≤ B₂ * (w.length + 1) ^ (2 * deg) := by
    set g := B₁ * (w.length + 1) ^ deg
    have hp1 : 1 ≤ (w.length + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 : 7 * ((2 * termSize t0) ^ (2 ^ (D + 1))) *
        (11 + 6 * ((2 * termSize t0) ^ (2 ^ (D + 1)))) + 7 ≤ 7 * g * (11 + 6 * g) + 7 := by
      have hm1 : 7 * ((2 * termSize t0) ^ (2 ^ (D + 1))) ≤ 7 * g := Nat.mul_le_mul_left 7 hgas
      have hm2 : 11 + 6 * ((2 * termSize t0) ^ (2 ^ (D + 1))) ≤ 11 + 6 * g := by omega
      have hprod := Nat.mul_le_mul hm1 hm2
      omega
    have hsq : g * g = B₁ * B₁ * (w.length + 1) ^ (2 * deg) := by
      dsimp only [g]
      rw [Nat.two_mul, Nat.pow_add]
      ac_rfl
    have hpow2 : (w.length + 1) ^ deg ≤ (w.length + 1) ^ (2 * deg) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpow1 : 1 ≤ (w.length + 1) ^ (2 * deg) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hlin : 77 * g ≤ 77 * B₁ * (w.length + 1) ^ (2 * deg) := by
      calc 77 * g = 77 * B₁ * (w.length + 1) ^ deg := by dsimp only [g]; rw [Nat.mul_assoc]
        _ ≤ 77 * B₁ * (w.length + 1) ^ (2 * deg) := Nat.mul_le_mul_left (77 * B₁) hpow2
    have h11 : 7 * g * 11 = 77 * g := by omega
    have h6 : 7 * g * (6 * g) = 42 * (g * g) := by
      rw [Nat.mul_assoc 7 g, Nat.mul_left_comm g 6 g, ← Nat.mul_assoc 7 6]
    have h2 : 7 * g * (11 + 6 * g) + 7 = 77 * g + 42 * (g * g) + 7 := by
      rw [Nat.mul_add, h11, h6]
    have h3 : 77 * B₁ * (w.length + 1) ^ (2 * deg) + 42 * B₁ * B₁ * (w.length + 1) ^ (2 * deg) +
        7 * (w.length + 1) ^ (2 * deg) = B₂ * (w.length + 1) ^ (2 * deg) := by
      dsimp only [B₂]
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1; omega
    have h7p : 7 ≤ 7 * (w.length + 1) ^ (2 * deg) := Nat.le_mul_of_pos_right 7 hpow1
    have h42 : 42 * (g * g) = 42 * B₁ * B₁ * (w.length + 1) ^ (2 * deg) := by
      rw [hsq]; ac_rfl
    omega
  let gas := B₁ * (w.length + 1) ^ deg
  let C := B₂ * (w.length + 1) ^ (2 * deg)
  have hnorm_tok := normAtDepthTokCapW_enc ht0 (d := D) (C := C) (gas := gas) hbd hgas hC
  obtain ⟨n_norm, hred_norm, hnf_norm, _, _⟩ := normAtDepthOf_spec gas D ht0 hbd hgas
  obtain ⟨nf, k, hred_nf, hnf_nf, hdec_nf⟩ := hspec w
  have hnf_eq : normAtDepthOf gas D t0 = nf :=
    lllSteps_unique_nf hred_norm hnf_norm hred_nf hnf_nf
  change decodeWordTokW (normAtDepthTokCapW (encNat C) (encNat gas) D (encInitTermLLLW P d_in w)) = F w
  rw [encInitTermLLLW_enc, hnorm_tok, decodeWordTokW_enc, hnf_eq, hdec_nf]

/-- **LLL2 Soundness (`LLL2 ⊆ FP`, Physical `BinaryMachine`):**
Every `LLL2`-computable binary word function `F : LLLWord → LLLWord` is computable in deterministic
polynomial time by a physical clocked `BinaryMachine` (`BMPolyTimeFn F`). -/
theorem inLLLComputable_to_bmPolyTimeFn (F : LLLWord → LLLWord) (hF : InLLLComputable F) :
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn F :=
  (corePolyTimeFn_iff_bmPolyTimeFn F).mp (inLLLComputable_to_corePolyTimeFn F hF)

end PNP.LightLinearLogic
