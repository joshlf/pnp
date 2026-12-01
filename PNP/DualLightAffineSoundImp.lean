/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.DualLightAffineSoundMid

/-!
# Dual Light Affine Logic (`DLAL`): Intuitionistic Substitution Engine & Term Initializer

This module implements the `CorePolyTimeFn` capture-avoiding depth-`0` intuitionistic substitution
engine (`substImpTokW`, `substImp0TokW`, `encOptNat`) and closed input-term initializer
(`encInitTermDLALW`) on preorder `SkelTok` token streams, proving polynomial-time realizability
and exact semantic equivalence for consumption by `PNP.DualLightAffineSound`.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Paragraph Spine Value Vector & Capture-Avoiding Worklist Engine -/

local syntax "sdec" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| sdec $[$loc]?) => `(tactic| simp only [
      fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, List.isEmpty_cons, List.isEmpty_nil,
      Bool.false_eq_true, Bool.true_or, Bool.or_true, Bool.or_self, Bool.false_or, Bool.not_false,
      Bool.and_false, Bool.false_and, List.length_cons, List.length_nil, List.length_replicate,
      List.nil_append, List.append_nil, SkelTok.tag, ↓reduceIte, List.headD_cons, List.tail_cons] $[$loc]?)
  | `(tactic| sdec [$xs,*] $[$loc]?) => `(tactic| simp only [
      $xs,*, fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, List.isEmpty_cons, List.isEmpty_nil,
      Bool.false_eq_true, Bool.true_or, Bool.or_true, Bool.or_self, Bool.false_or, Bool.not_false,
      Bool.and_false, Bool.false_and, List.length_cons, List.length_nil, List.length_replicate,
      List.nil_append, List.append_nil, SkelTok.tag, ↓reduceIte, List.headD_cons, List.tail_cons] $[$loc]?)

/-- Predicate tracking whether a `para` argument item survives `substImpParaSkel`. -/
def substImpArgKeep (k : Nat) (impSrc : Option Nat) : Sum Nat DLALSkel → Bool
  | .inl j => !(decide (j = k) && impSrc.isNone)
  | .inr _ => true

/-- Count of surviving `para` argument items under `substImpParaSkel`. -/
def survCount (k : Nat) (impSrc : Option Nat) (as : List (Sum Nat DLALSkel)) : Nat :=
  (as.filter (substImpArgKeep k impSrc)).length

private theorem renLinSkel_add_succ (arg : DLALSkel) (sb : Nat) :
    renLinSkel Nat.succ (renLinSkel (· + sb) arg) = renLinSkel (· + (sb + 1)) arg := by
  rw [renLinSkel_comp_all.1]; rfl

/-- Specification of surviving spine length and body substitution map for `substImpParaSkel`. -/
theorem substImpParaSkel_spec (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (args : List (Sum Nat DLALSkel)) :
    let res := substImpParaSkel k impSrc arg args
    res.1.length = survCount k impSrc args ∧
    (∀ p (hp : p < args.length),
      let sb := survCount k impSrc (args.take p)
      res.2 p = match args[p] with
        | .inl j => if j = k then renLinSkel (· + sb) arg else .var sb
        | .inr _ => .var sb) ∧
    (∀ m, res.2 (args.length + m) = .var (survCount k impSrc args + m)) := by
  induction args with
  | nil =>
      refine ⟨rfl, fun p hp => absurd hp (Nat.not_lt_zero _), fun m => ?_⟩
      simp [substImpParaSkel, survCount]
  | cons x xs ih =>
      rcases ih with ⟨ihLen, ihLt, ihGe⟩
      have hz : (fun x : Nat => x) = id := rfl
      cases x with
      | inl j =>
          by_cases hjk : j = k
          · subst hjk
            cases impSrc with
            | none =>
                have hsk : substImpArgKeep j none (.inl j) = false := by simp [substImpArgKeep]
                have hsc : survCount j none (.inl j :: xs) = survCount j none xs := by
                  simp only [survCount, List.filter_cons, hsk, Bool.false_eq_true, ↓reduceIte]
                refine ⟨by simp only [substImpParaSkel, ↓reduceIte, hsc, ihLen], fun p hp => ?_, fun m => ?_⟩
                · cases p with
                  | zero => simp [substImpParaSkel, survCount, hz, renLinSkel_id_all.1]
                  | succ p' =>
                      have hp' : p' < xs.length := by simp only [List.length_cons] at hp; omega
                      have htk : survCount j none ((.inl j :: xs).take (p' + 1)) =
                          survCount j none (xs.take p') := by
                        simp only [survCount, List.take_succ_cons, List.filter_cons, hsk,
                          Bool.false_eq_true, ↓reduceIte]
                      rw [htk]
                      simpa only [substImpParaSkel, ↓reduceIte, List.getElem_cons_succ] using ihLt p' hp'
                · have ihg := ihGe m
                  simp only [substImpParaSkel, ↓reduceIte, hsc, List.length_cons] at ihg ⊢
                  rw [Nat.add_right_comm]; exact ihg
            | some dst =>
                have hsk : substImpArgKeep j (some dst) (.inl j) = true := by simp [substImpArgKeep]
                have hsc : survCount j (some dst) (.inl j :: xs) = survCount j (some dst) xs + 1 := by
                  simp only [survCount, List.filter_cons, hsk, ↓reduceIte, List.length_cons]
                refine ⟨by simp only [substImpParaSkel, ↓reduceIte, List.length_cons, hsc, ihLen], fun p hp => ?_,
                    fun m => ?_⟩
                · cases p with
                  | zero => simp [substImpParaSkel, survCount, hz, renLinSkel_id_all.1]
                  | succ p' =>
                      have hp' : p' < xs.length := by simp only [List.length_cons] at hp; omega
                      have htk : survCount j (some dst) ((.inl j :: xs).take (p' + 1)) =
                          survCount j (some dst) (xs.take p') + 1 := by
                        simp only [survCount, List.take_succ_cons, List.filter_cons, hsk, ↓reduceIte, List.length_cons]
                      rw [htk]; simp only [substImpParaSkel, ↓reduceIte, List.getElem_cons_succ, ihLt p' hp']
                      cases xs[p'] with
                      | inl m => by_cases hm : m = j <;> simp [hm, renLinSkel, renLinSkel_add_succ]
                      | inr _ => simp [renLinSkel]
                · simp only [List.length_cons, hsc]; rw [Nat.add_right_comm xs.length 1 m]
                  simp only [substImpParaSkel, ↓reduceIte, ihGe m, renLinSkel, Nat.succ_eq_add_one, Nat.add_right_comm]
          · have hsk : substImpArgKeep k impSrc (.inl j) = true := by
              simp only [substImpArgKeep, hjk, decide_false]; rfl
            have hsc : survCount k impSrc (.inl j :: xs) = survCount k impSrc xs + 1 := by
              simp only [survCount, List.filter_cons, hsk, ↓reduceIte, List.length_cons]
            refine ⟨by simp only [substImpParaSkel, hjk, ↓reduceIte, List.length_cons, hsc, ihLen], fun p hp => ?_,
                fun m => ?_⟩
            · cases p with
              | zero => simp [substImpParaSkel, hjk, survCount]
              | succ p' =>
                  have hp' : p' < xs.length := by simp only [List.length_cons] at hp; omega
                  have htk : survCount k impSrc ((.inl j :: xs).take (p' + 1)) =
                      survCount k impSrc (xs.take p') + 1 := by
                    simp only [survCount, List.take_succ_cons, List.filter_cons, hsk, ↓reduceIte, List.length_cons]
                  rw [htk]; simp only [substImpParaSkel, hjk, ↓reduceIte, List.getElem_cons_succ, ihLt p' hp']
                  cases xs[p'] with
                  | inl m => by_cases hm : m = k <;> simp [hm, renLinSkel, renLinSkel_add_succ]
                  | inr _ => simp [renLinSkel]
            · simp only [List.length_cons, hsc]; rw [Nat.add_right_comm xs.length 1 m]
              simp only [substImpParaSkel, hjk, ↓reduceIte, ihGe m, renLinSkel, Nat.succ_eq_add_one, Nat.add_right_comm]
      | inr u =>
          have hsk : substImpArgKeep k impSrc (.inr u) = true := rfl
          have hsc : survCount k impSrc (.inr u :: xs) = survCount k impSrc xs + 1 := by
            simp only [survCount, List.filter_cons, hsk, ↓reduceIte, List.length_cons]
          refine ⟨by simp only [substImpParaSkel, List.length_cons, hsc, ihLen], fun p hp => ?_, fun m => ?_⟩
          · cases p with
            | zero => simp [substImpParaSkel, survCount]
            | succ p' =>
                have hp' : p' < xs.length := by simp only [List.length_cons] at hp; omega
                have htk : survCount k impSrc ((.inr u :: xs).take (p' + 1)) =
                    survCount k impSrc (xs.take p') + 1 := by
                  simp only [survCount, List.take_succ_cons, List.filter_cons, hsk, ↓reduceIte, List.length_cons]
                rw [htk]; simp only [substImpParaSkel, List.getElem_cons_succ, ihLt p' hp']
                cases xs[p'] with
                | inl m => by_cases hm : m = k <;> simp [hm, renLinSkel, renLinSkel_add_succ]
                | inr _ => simp [renLinSkel]
          · simp only [List.length_cons, hsc]; rw [Nat.add_right_comm xs.length 1 m]
            simp only [substImpParaSkel, ihGe m, renLinSkel, Nat.succ_eq_add_one, Nat.add_right_comm]

private def substImpParaStepW (acc env : Word) : Word :=
  let rem := fstWord acc; let sb := fstWord (sndWord acc); let revVals := sndWord (sndWord acc)
  let k := fstWord env; let impSrc := fstWord (sndWord env); let arg := sndWord (sndWord env)
  if rem.isEmpty then acc
  else
    let item := fstWord rem; let tok0 := fstWord item; let rem' := sndWord rem
    if (take4W tok0 == encTag4 7) && (drop4W tok0 == k) then
      let val := shiftLinTokW [] sb arg
      let sb' := if impSrc.isEmpty then sb else true :: sb
      pairWord rem' (pairWord sb' (pairWord val revVals))
    else
      pairWord rem' (pairWord (true :: sb) (pairWord (pairWord (encTag4 0 ++ sb) []) revVals))

private def substImpParaValsW (k impSrc arg argItems : Word) : Word :=
  let res := Nat.iterate (fun a => substImpParaStepW a (pairWord k (pairWord impSrc arg))) argItems.length
    (pairWord argItems (pairWord [] []))
  pairWord (revListW (sndWord (sndWord res))) (fstWord (sndWord res))

private theorem core_substImpParaValsW {fk fsrc farg fitems : Word → Word}
    (hk : CorePolyTimeFn fk) (hsrc : CorePolyTimeFn fsrc)
    (harg : CorePolyTimeFn farg) (hitems : CorePolyTimeFn fitems) :
    CorePolyTimeFn (fun x => substImpParaValsW (fk x) (fsrc x) (farg x) (fitems x)) := by
  have hacc := core_fst; have henv := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hsb := core_fst_of (core_snd_of hacc)
  have hrv := core_snd_of (core_snd_of hacc)
  have hkW := core_fst_of henv; have hsrcW := core_fst_of (core_snd_of henv)
  have hargW := core_snd_of (core_snd_of henv)
  have htok0 := core_fst_of (core_fst_of hrem)
  have heq := core_andBool (core_tagEq htok0 7) (core_eq (core_drop4_of htok0) hkW)
  rcases core_shiftLinTokW (core_const []) core_fst core_snd with ⟨wval⟩
  have hstep : CorePolyTimeFn (fun p => substImpParaStepW (fstWord p) (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_iteBool heq
        (core_pair (core_snd_of hrem)
          (core_pair (core_iteBool (core_isNil_of hsrcW) hsb (core_consBit_of hsb true))
            (core_pair (core_shiftLinTokW (core_const []) hsb hargW) hrv)))
        (core_pair (core_snd_of hrem)
          (core_pair (core_consBit_of hsb true)
            (core_pair (core_pair (core_append (core_const (encTag4 0)) hsb) (core_const [])) hrv))))).of_eq
      fun p => by unfold substImpParaStepW; rfl
  let deg1 := Nat.max wval.deg 1
  let M_v := wval.coeff * (4 ^ wval.deg) + 12
  have hloop := core_iter_env (step := fun acc u => substImpParaStepW acc (fstWord u))
    (core_snd) (core_pair core_snd (core_pair (core_const []) (core_const []))) hstep
    (fun u acc => ∃ rem sb rv, acc = pairWord rem (pairWord sb rv) ∧ rem.length ≤ (sndWord u).length ∧
      sb.length ≤ (sndWord u).length - rem.length ∧
      rv.length ≤ ((sndWord u).length - rem.length) * (2 * (M_v * (u.length + 1) ^ deg1) + 1))
    (6 + 4 * M_v) (deg1 + 1)
    (fun u => ⟨sndWord u, [], [], rfl, Nat.le_refl _, by simp, by simp⟩)
    (fun u acc ⟨rem, sb, rv, hacc, hrm, hsb_le, hrv_le⟩ => by
      subst hacc
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hfu := fstWord_length_le u; have hsu := sndWord_length_le u
      have h1d : 1 ≤ (u.length + 1) ^ deg1 := Nat.one_le_pow _ _ hn
      have hd_le : wval.deg ≤ deg1 := Nat.le_max_left _ _
      have h1_le : 1 ≤ deg1 := Nat.le_max_right _ _
      refine ⟨?_, ?_⟩
      · have hpw : (u.length + 1) ^ deg1 ≤ (u.length + 1) ^ (deg1 + 1) :=
          Nat.pow_le_pow_right hn (by omega)
        have hlin : rv.length ≤ 2 * (M_v * (u.length + 1) ^ (deg1 + 1)) + u.length := by
          have h1 : ((sndWord u).length - rem.length) * (2 * (M_v * (u.length + 1) ^ deg1) + 1) =
              ((sndWord u).length - rem.length) * (2 * (M_v * (u.length + 1) ^ deg1)) +
                ((sndWord u).length - rem.length) := by
            rw [Nat.mul_add, Nat.mul_one]
          have h2 : ((sndWord u).length - rem.length) * (2 * (M_v * (u.length + 1) ^ deg1)) ≤
              2 * (M_v * (u.length + 1) ^ (deg1 + 1)) := by
            rw [← Nat.mul_assoc 2 M_v, ← Nat.mul_assoc 2 M_v]
            exact nat_mul_pow_succ_le' (by omega)
          omega
        rw [pairWord_length, pairWord_length] at *
        have h1p : 1 ≤ (u.length + 1) ^ (deg1 + 1) := Nat.one_le_pow _ _ hn
        have hup : u.length + 1 ≤ (u.length + 1) ^ (deg1 + 1) :=
          Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (Nat.le_add_left 1 deg1))
        rw [Nat.add_mul 6 (4 * M_v), Nat.mul_assoc 4 M_v]; omega
      · unfold substImpParaStepW; sdec
        cases hrm0 : rem with
        | nil => exact ⟨[], sb, rv, by sdec, Nat.zero_le _, by simpa [hrm0] using hsb_le,
            by simpa [hrm0] using hrv_le⟩
        | cons rb rbs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hrm0] at hrm hsb_le hrv_le ⊢
            have hlt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
            have hsnd_lt : (sndWord (rb :: rbs)).length + 1 ≤ (rb :: rbs).length := by omega
            have hinc : ((sndWord u).length - (rb :: rbs).length + 1) *
                (2 * (M_v * (u.length + 1) ^ deg1) + 1) ≤
                ((sndWord u).length - (sndWord (rb :: rbs)).length) *
                (2 * (M_v * (u.length + 1) ^ deg1) + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hinc
            have harg_w : (pairWord sb (sndWord (sndWord (fstWord u)))).length + 1 ≤ 4 * (u.length + 1) := by
              have ha1 := sndWord_length_le (sndWord (fstWord u))
              have ha2 := sndWord_length_le (fstWord u)
              rw [pairWord_length]; omega
            have hval_le : (shiftLinTokW [] sb (sndWord (sndWord (fstWord u)))).length ≤
                M_v * (u.length + 1) ^ deg1 := by
              have h1 := wval.len_le (pairWord sb (sndWord (sndWord (fstWord u))))
              rw [fstWord_pairWord, sndWord_pairWord] at h1
              have h3 := Nat.mul_le_mul_left wval.coeff (Nat.pow_le_pow_left harg_w wval.deg)
              rw [Nat.mul_pow, ← Nat.mul_assoc] at h3
              have h4 : (u.length + 1) ^ wval.deg ≤ (u.length + 1) ^ deg1 :=
                Nat.pow_le_pow_right hn hd_le
              have h5 : wval.coeff * 4 ^ wval.deg * (u.length + 1) ^ wval.deg ≤
                  wval.coeff * 4 ^ wval.deg * (u.length + 1) ^ deg1 :=
                Nat.mul_le_mul_left _ h4
              dsimp only [M_v]; rw [Nat.add_mul]; omega
            by_cases hheq : (take4W (fstWord (fstWord (rb :: rbs))) == encTag4 7 &&
                drop4W (fstWord (fstWord (rb :: rbs))) == fstWord (fstWord u)) = true
            · simp only [hheq, ↓reduceIte]
              have hsb' : (if (fstWord (sndWord (fstWord u))).isEmpty then sb
                  else true :: sb).length ≤ sb.length + 1 := by
                split_ifs
                · exact Nat.le_succ _
                · simp only [List.length_cons, Nat.le_refl]
              refine ⟨sndWord (rb :: rbs), _, _, rfl, by omega, by omega, ?_⟩
              rw [pairWord_length]; omega
            · simp only [hheq, Bool.false_eq_true, ↓reduceIte]
              refine ⟨sndWord (rb :: rbs), true :: sb, _, rfl, by omega, by simp; omega, ?_⟩
              have h4 : (encTag4 0).length = 4 := rfl
              rw [pairWord_length, pairWord_length, List.length_append, h4, List.length_nil]
              have hup1 : u.length + 1 ≤ (u.length + 1) ^ deg1 :=
                Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn h1_le)
              have h12 : 2 * (2 * (4 + sb.length) + 1) ≤ 2 * (M_v * (u.length + 1) ^ deg1) := by
                have hm := Nat.mul_le_mul_left 12 hup1
                have hmv : 12 ≤ M_v := by dsimp only [M_v]; omega
                have hmv2 := Nat.mul_le_mul_right ((u.length + 1) ^ deg1) hmv
                omega
              omega)
  exact (core_comp (core_pair (core_revList (core_snd_of (core_snd_of hloop))) (core_fst_of (core_snd_of hloop)))
    (core_pair (core_pair hk (core_pair hsrc harg)) hitems)).of_eq fun x => by
      unfold substImpParaValsW; sdec

private theorem encNat_beq_iff (a b : Nat) : (encNat a == encNat b) = decide (a = b) := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih => cases b with | zero => rfl | succ b => simpa [encNat, List.replicate_succ] using ih b

/-- Unary-tagged optional natural number encoding (`none => []`, `some k => true :: encNat k`). -/
def encOptNat : Option Nat → Word
  | none => []
  | some k => true :: encNat k

private def paraValSpecBuild (k : Nat) (impSrc : Option Nat) (arg : DLALSkel) :
    Nat → List (Sum Nat DLALSkel) → List (List SkelTok) × Nat
  | s, [] => ([], s)
  | s, x :: rest =>
      let fitem := match x with
        | .inl j => if j = k then renLinSkel (· + s) arg else .var s
        | .inr _ => .var s
      let s' := match x with
        | .inl j => if j = k && impSrc.isNone then s else s + 1
        | .inr _ => s + 1
      let rb := paraValSpecBuild k impSrc arg s' rest
      (toSkelToks fitem :: rb.1, rb.2)

private theorem encOptNat_isEmpty (o : Option Nat) : (encOptNat o).isEmpty = o.isNone := by
  cases o <;> rfl

private theorem substImpParaStepW_stop (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (m sb : Nat) (revVals : List (List SkelTok)) :
    Nat.iterate (fun a => substImpParaStepW a (pairWord (encNat k) (pairWord (encOptNat impSrc)
      (encTokList (toSkelToks arg))))) m (pairWord [] (pairWord (encNat sb) (encTokListList revVals))) =
      pairWord [] (pairWord (encNat sb) (encTokListList revVals)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h1 : substImpParaStepW (pairWord [] (pairWord (encNat sb) (encTokListList revVals)))
          (pairWord (encNat k) (pairWord (encOptNat impSrc) (encTokList (toSkelToks arg)))) =
          pairWord [] (pairWord (encNat sb) (encTokListList revVals)) := by
        unfold substImpParaStepW; sdec
      rw [Function.iterate_succ_apply, h1]; exact ih

private theorem substImpParaStepW_enc_inl (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (j : Nat) (tl : List (Sum Nat DLALSkel)) (sb : Nat) (revVals : List (List SkelTok)) :
    substImpParaStepW
      (pairWord (encTokListList ((Sum.inl j :: tl).map toSkelTokArg))
        (pairWord (encNat sb) (encTokListList revVals)))
      (pairWord (encNat k) (pairWord (encOptNat impSrc) (encTokList (toSkelToks arg)))) =
      if j = k then
        pairWord (encTokListList (tl.map toSkelTokArg))
          (pairWord (encNat (if impSrc.isNone then sb else sb + 1))
            (encTokListList (toSkelToks (renLinSkel (· + sb) arg) :: revVals)))
      else
        pairWord (encTokListList (tl.map toSkelTokArg))
          (pairWord (encNat (sb + 1)) (encTokListList (toSkelToks (.var sb) :: revVals))) := by
  have htok0 : fstWord (encTokList (toSkelTokArg (.inl j))) = encTok (.argInl j) := by
    simp only [toSkelTokArg, encTokList, List.map_singleton, encWordList_cons_eq, fstWord_pairWord]
  have hsh' : shiftLinTokW [] (encNat sb) (encTokList (toSkelToks arg)) =
      encTokList (toSkelToks (renLinSkel (· + sb) arg)) := by
    have hsh := shiftLinTokW_enc 0 sb arg
    have hl0 : liftRen 0 (· + sb) = (· + sb) := funext fun _ => rfl
    have h0 : encNat 0 = [] := rfl
    rw [hl0, h0] at hsh
    exact hsh
  unfold substImpParaStepW
  simp only [fstWord_pairWord, sndWord_pairWord, encTokListList, List.map_cons, encWordList_cons_eq,
    pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte, htok0, take4W_encTok, drop4W_encTok,
    SkelTok.tag, SkelTok.payload, show (encTag4 7 == encTag4 7) = true from rfl, Bool.true_and,
    encNat_beq_iff]
  by_cases hjk : j = k
  · simp only [hjk, decide_true, ↓reduceIte, hsh', encOptNat_isEmpty]
    cases impSrc <;> simp only [Option.isNone_none, Option.isNone_some, ↓reduceIte,
      Bool.false_eq_true, encNat, List.replicate_succ]
  · simp only [hjk, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hvar : pairWord (encTag4 0 ++ encNat sb) [] = encTokList (toSkelToks (.var sb)) := by
      simp only [toSkelToks, encTokList, List.map_singleton, encWordList, encTok, SkelTok.tag, SkelTok.payload]
    rw [hvar]
    simp only [encNat, List.replicate_succ]

private theorem substImpParaStepW_enc_inr (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (u : DLALSkel) (tl : List (Sum Nat DLALSkel)) (sb : Nat) (revVals : List (List SkelTok)) :
    substImpParaStepW
      (pairWord (encTokListList ((Sum.inr u :: tl).map toSkelTokArg))
        (pairWord (encNat sb) (encTokListList revVals)))
      (pairWord (encNat k) (pairWord (encOptNat impSrc) (encTokList (toSkelToks arg)))) =
      pairWord (encTokListList (tl.map toSkelTokArg))
        (pairWord (encNat (sb + 1)) (encTokListList (toSkelToks (.var sb) :: revVals))) := by
  have htok0 : fstWord (encTokList (toSkelTokArg (.inr u))) = encTok .argInr := by
    simp only [toSkelTokArg, encTokList, List.map_cons, encWordList_cons_eq, fstWord_pairWord]
  have hvar : pairWord (encTag4 0 ++ encNat sb) [] = encTokList (toSkelToks (.var sb)) := by
    simp only [toSkelToks, encTokList, List.map_singleton, encWordList, encTok, SkelTok.tag, SkelTok.payload]
  unfold substImpParaStepW
  simp only [fstWord_pairWord, sndWord_pairWord, encTokListList, List.map_cons, encWordList_cons_eq,
    pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte, htok0, take4W_encTok, SkelTok.tag,
    show (encTag4 8 == encTag4 7) = false by decide, Bool.false_and]
  rw [hvar]
  simp only [encNat, List.replicate_succ]

private theorem substImpParaValsW_run_enc (k : Nat) (impSrc : Option Nat) (arg : DLALSkel) :
    ∀ (xs : List (Sum Nat DLALSkel)) (m sb : Nat) (revVals : List (List SkelTok)),
      (encTokListList (xs.map toSkelTokArg)).length ≤ m →
      Nat.iterate (fun a => substImpParaStepW a (pairWord (encNat k) (pairWord (encOptNat impSrc)
        (encTokList (toSkelToks arg))))) m
        (pairWord (encTokListList (xs.map toSkelTokArg)) (pairWord (encNat sb) (encTokListList revVals))) =
        pairWord [] (pairWord (encNat (paraValSpecBuild k impSrc arg sb xs).2)
          (encTokListList ((paraValSpecBuild k impSrc arg sb xs).1.reverse ++ revVals)))
  | [], m, sb, revVals, _ => by
      simp only [List.map_nil, encTokListList, encWordList, paraValSpecBuild, List.reverse_nil, List.nil_append]
      exact substImpParaStepW_stop k impSrc arg m sb revVals
  | x :: tl, m, sb, revVals, hm => by
      have hlen_gt : (encTokListList (tl.map toSkelTokArg)).length + 1 ≤
          (encTokListList ((x :: tl).map toSkelTokArg)).length := by
        simp only [encTokListList, List.map_cons, encWordList_cons_eq, pairWord_length]; omega
      cases m with
      | zero => omega
      | succ m' =>
          rw [Function.iterate_succ_apply]
          cases x with
          | inl j =>
              rw [substImpParaStepW_enc_inl]
              by_cases hjk : j = k
              · simp only [hjk, ↓reduceIte]
                rw [substImpParaValsW_run_enc k impSrc arg tl m' (if impSrc.isNone then sb else sb + 1) _ (by omega)]
                simp only [paraValSpecBuild, decide_true, Bool.true_and, ↓reduceIte, List.reverse_cons,
                  List.append_assoc, List.singleton_append]
              · simp only [hjk, ↓reduceIte]
                rw [substImpParaValsW_run_enc k impSrc arg tl m' (sb + 1) _ (by omega)]
                simp only [paraValSpecBuild, hjk, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  List.reverse_cons, List.append_assoc, List.singleton_append]
          | inr u =>
              rw [substImpParaStepW_enc_inr]
              rw [substImpParaValsW_run_enc k impSrc arg tl m' (sb + 1) _ (by omega)]
              simp only [paraValSpecBuild, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `substImpParaValsW` computes the `substImpParaSkel` value vector and surviving item count. -/
theorem substImpParaValsW_enc (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (args : List (Sum Nat DLALSkel)) :
    let res := substImpParaSkel k impSrc arg args
    let vals : List DLALSkel := (List.range args.length).map fun p => res.2 p
    substImpParaValsW (encNat k) (encOptNat impSrc) (encTokList (toSkelToks arg))
        (encTokListList (args.map toSkelTokArg)) =
      pairWord (encTokListList (vals.map toSkelToks)) (encNat (survCount k impSrc args)) := by
  let recBuild := paraValSpecBuild k impSrc arg
  have hspec : ∀ (xs : List (Sum Nat DLALSkel)) (sb : Nat),
      (recBuild sb xs).2 = sb + survCount k impSrc xs ∧
      (recBuild sb xs).1.length = xs.length ∧
      ∀ p (hp : p < xs.length), (recBuild sb xs).1[p]? = some (toSkelToks (
        match xs[p] with
        | .inl j => if j = k then renLinSkel (· + (sb + survCount k impSrc (xs.take p))) arg
            else .var (sb + survCount k impSrc (xs.take p))
        | .inr _ => .var (sb + survCount k impSrc (xs.take p)))) := by
    intro xs; induction xs with
    | nil =>
        intro sb
        refine ⟨by simp [recBuild, paraValSpecBuild, survCount], rfl, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩
    | cons x xs ih =>
        intro sb
        let s' := match x with
          | .inl j => if j = k && impSrc.isNone then sb else sb + 1
          | .inr _ => sb + 1
        have hstepS : sb + survCount k impSrc (x :: xs) = s' + survCount k impSrc xs := by
          cases x with
          | inl j =>
              by_cases hjk : j = k <;> cases impSrc <;>
                simp [s', survCount, substImpArgKeep, hjk] <;> omega
          | inr _ => simp [s', survCount, substImpArgKeep, List.filter_cons]; omega
        obtain ⟨ih2, ihL, ihAt⟩ := ih s'
        refine ⟨by dsimp only [recBuild, paraValSpecBuild]; rw [ih2]; exact hstepS.symm,
          by dsimp only [recBuild, paraValSpecBuild]; rw [List.length_cons, ihL]; rfl, fun p hp => ?_⟩
        cases p with
        | zero =>
            simp only [recBuild, paraValSpecBuild, List.getElem?_cons_zero, List.getElem_cons_zero, List.take_zero,
              survCount, List.filter_nil, List.length_nil, Nat.add_zero]
        | succ p' =>
            have hp' : p' < xs.length := by simp at hp; omega
            have htk : sb + survCount k impSrc ((x :: xs).take (p' + 1)) =
                s' + survCount k impSrc (xs.take p') := by
              cases x with
              | inl j =>
                  by_cases hjk : j = k <;> cases impSrc <;>
                    simp [s', survCount, substImpArgKeep, List.take_succ_cons, hjk] <;> omega
              | inr _ => simp [s', survCount, substImpArgKeep, List.take_succ_cons, List.filter_cons]; omega
            simp only [recBuild, paraValSpecBuild, List.getElem?_cons_succ, List.getElem_cons_succ, htk]
            exact ihAt p' hp'
  unfold substImpParaValsW
  have hr0 : Nat.iterate (fun a => substImpParaStepW a (pairWord (encNat k) (pairWord (encOptNat impSrc)
      (encTokList (toSkelToks arg))))) (encTokListList (args.map toSkelTokArg)).length
      (pairWord (encTokListList (args.map toSkelTokArg)) (pairWord [] [])) =
      pairWord [] (pairWord (encNat (paraValSpecBuild k impSrc arg 0 args).2)
        (encTokListList ((paraValSpecBuild k impSrc arg 0 args).1.reverse ++ []))) :=
    substImpParaValsW_run_enc k impSrc arg args (encTokListList (args.map toSkelTokArg)).length 0 []
      (Nat.le_refl _)
  rw [hr0]; sdec [encTokListList, List.append_nil, revListW_encWordList]
  obtain ⟨hs2, hsL, hsAt⟩ := hspec args 0
  rw [hs2, Nat.zero_add]
  have hlist : (recBuild 0 args).1 = ((List.range args.length).map fun p =>
      (substImpParaSkel k impSrc arg args).2 p).map toSkelToks := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < args.length
    · rw [hsAt i hi, List.getElem?_map, List.getElem?_map, List.getElem?_range hi]
      simp only [Option.map_some, Nat.zero_add, Option.some.injEq]
      congr 1; exact ((substImpParaSkel_spec k impSrc arg args).2.1 i hi).symm
    · rw [List.getElem?_eq_none (by rw [hsL]; omega), List.getElem?_eq_none (by simp; omega)]
  rw [hlist, ← List.map_reverse, List.reverse_reverse]

private def paraImpBodyW (p : Word) : Word :=
  let fr := fstWord p
  let rem := fstWord (sndWord p)
  let arg := sndWord (sndWord p)
  let k := fstWord (sndWord fr); let impSrc := sndWord (sndWord fr)
  let tok := fstWord rem; let rem' := sndWord rem
  let spArgs := splitManySubtreesW (drop4W tok) rem'
  let spB := splitSubtreeW (sndWord spArgs)
  let pv := substImpParaValsW k impSrc arg (fstWord spArgs)
  let n' := sndWord pv
  let b' := substLinWinTokW [] (fstWord pv) (drop4W tok) n' (fstWord spB)
  pairWord n' b'

private theorem core_paraImpBodyW : CorePolyTimeFn paraImpBodyW := by
  have hfr := core_fst; have hrem := core_fst_of core_snd; have harg := core_snd_of core_snd
  have hk := core_fst_of (core_snd_of hfr); have hsrc := core_snd_of (core_snd_of hfr)
  have htok := core_fst_of hrem; have hrem' := core_snd_of hrem
  have hspA := core_splitManySubtrees (core_drop4_of htok) hrem'
  have hspB := core_splitSubtree (core_snd_of hspA)
  have hpv := core_substImpParaValsW hk hsrc harg (core_fst_of hspA)
  have hn' := core_snd_of hpv
  have hb' := core_substLinWinTokW (core_const []) (core_fst_of hpv) (core_drop4_of htok) hn' (core_fst_of hspB)
  exact (core_pair hn' hb').of_eq fun _ => rfl

private inductive SubstImpFrame : Type where
  | active (k : Nat) (impSrc : Option Nat)
  | copy
  | subLin0
  | replace (b' : List SkelTok)

private def encSubstImpFrame : SubstImpFrame → Word
  | .active k impSrc => pairWord [false, false] (pairWord (encNat k) (encOptNat impSrc))
  | .copy => pairWord [true, false] []
  | .subLin0 => pairWord [false, true] []
  | .replace b' => pairWord [true, true] (encTokList b')

private def substImpSteps : DLALSkel → Nat
  | .var _ => 1
  | .lamLin b => 1 + substImpSteps b
  | .appLin f a => 1 + substImpSteps f + substImpSteps a
  | .lamImp b => 1 + substImpSteps b
  | .appImp f _ _ => 1 + substImpSteps f + 1
  | .para args _ => 1 + substImpStepsArgs args + 1
  | .tLam b => 1 + substImpSteps b
  | .tApp f => 1 + substImpSteps f
where
  substImpStepsArgs : List (Sum Nat DLALSkel) → Nat
    | [] => 0
    | .inl _ :: as => 1 + substImpStepsArgs as
    | .inr u :: as => 1 + substImpSteps u + substImpStepsArgs as

private theorem substImpSteps_le_length_all :
    (∀ s : DLALSkel, substImpSteps s ≤ (toSkelToks s).length) ∧
    (∀ as : List (Sum Nat DLALSkel), substImpSteps.substImpStepsArgs as ≤ (toSkelToksArgs as).length) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [substImpSteps, toSkelToks]
  · intro b ih; simp [substImpSteps, toSkelToks]; omega
  · intro f a ihf iha; simp [substImpSteps, toSkelToks]; omega
  · intro b ih; simp [substImpSteps, toSkelToks]; omega
  · intro f s a ihf _
    have ha := toSkelToks_length_all.1 a
    have hap := skelSize_pos a
    cases s <;> simp [substImpSteps, toSkelToks] <;> omega
  · intro args b ihas _
    have hb := toSkelToks_length_all.1 b
    have hbp := skelSize_pos b
    simp [substImpSteps, toSkelToks]; omega
  · intro b ih; simp [substImpSteps, toSkelToks]; omega
  · intro f ih; simp [substImpSteps, toSkelToks]; omega
  · simp [substImpSteps.substImpStepsArgs, toSkelToksArgs]
  · intro k as ihas; simp [substImpSteps.substImpStepsArgs, toSkelToksArgs]; omega
  · intro u as ihu ihas; simp [substImpSteps.substImpStepsArgs, toSkelToksArgs]; omega

private def substImpStepW (acc arg : Word) : Word :=
  let stk := fstWord acc; let revAcc := fstWord (sndWord acc); let rem := sndWord (sndWord acc)
  if stk.isEmpty || rem.isEmpty then acc
  else
    let fr := fstWord stk; let stk' := sndWord stk
    let tg := fstWord fr
    let b0 := tg.headD false; let b1 := tg.tail.headD false
    if !b0 && !b1 then
      let k := fstWord (sndWord fr); let impSrc := sndWord (sndWord fr)
      let tok := fstWord rem; let rem' := sndWord rem
      let t4 := take4W tok
      if t4 == encTag4 1 || t4 == encTag4 2 || t4 == encTag4 4 ||
          t4 == encTag4 8 || t4 == encTag4 9 || t4 == encTag4 10 then
        let stkNew :=
          if t4 == encTag4 2 then pairWord fr (pairWord fr stk')
          else if t4 == encTag4 4 then pairWord fr (pairWord (pairWord [true, false] []) stk')
          else pairWord fr stk'
        pairWord stkNew (pairWord (pairWord tok revAcc) rem')
      else if t4 == encTag4 0 then
        pairWord stk' (pairWord (pairWord tok revAcc) rem')
      else if t4 == encTag4 3 then
        let impSrc' := if impSrc.isEmpty then [] else true :: impSrc
        let fr' := pairWord [false, false] (pairWord (true :: k) impSrc')
        pairWord (pairWord fr' stk') (pairWord (pairWord tok revAcc) rem')
      else if t4 == encTag4 5 then
        let j := drop4W tok
        if j == k then
          let outTok := if impSrc.isEmpty then encTag4 4 else encTag4 5 ++ impSrc.tail
          pairWord (pairWord fr (pairWord (pairWord [false, true] []) stk'))
            (pairWord (pairWord outTok revAcc) rem')
        else
          let j' := if ltNatW j k then j else subNatW j [true]
          pairWord (pairWord fr (pairWord (pairWord [true, false] []) stk'))
            (pairWord (pairWord (encTag4 5 ++ j') revAcc) rem')
      else if t4 == encTag4 7 then
        let j := drop4W tok
        if j == k then
          let outRev := if impSrc.isEmpty then revAcc else pairWord (encTag4 7 ++ impSrc.tail) revAcc
          pairWord stk' (pairWord outRev rem')
        else
          let j' := if ltNatW j k then j else subNatW j [true]
          pairWord stk' (pairWord (pairWord (encTag4 7 ++ j') revAcc) rem')
      else
        let pb := paraImpBodyW (pairWord fr (pairWord rem arg))
        let n' := fstWord pb; let b' := sndWord pb
        let stkNew := pushCopiesW (drop4W tok) fr (pairWord (pairWord [true, true] b') stk')
        pairWord stkNew (pairWord (pairWord (encTag4 6 ++ n') revAcc) rem')
    else
      let sp := splitSubtreeW rem; let sub := fstWord sp; let rem' := sndWord sp
      if b0 && !b1 then pairWord stk' (pairWord (revAppendW sub revAcc) rem')
      else if !b0 && b1 then pairWord stk' (pairWord (revAppendW (substLin0TokW arg sub) revAcc) rem')
      else pairWord stk' (pairWord (revAppendW (sndWord fr) revAcc) rem')

/-- Word-level capture-avoiding intuitionistic substitution `substImpSkel`. -/
def substImpTokW (k impSrc arg ts : Word) : Word :=
  let fr0 := pairWord [false, false] (pairWord k impSrc)
  revListW (fstWord (sndWord (Nat.iterate (fun a => substImpStepW a arg) ts.length
    (pairWord (pairWord fr0 []) (pairWord [] ts)))))

/-- Word-level top-level intuitionistic substitution `substImp0Skel`. -/
def substImp0TokW (impSrc arg body : Word) : Word :=
  substImpTokW [] impSrc arg body

private def ValidImpStk (maxCnt maxAct maxElem : Nat) (stk : Word) : Prop :=
  ∃ ds : List Word, stk = encWordList ds ∧ ds.length ≤ maxCnt ∧
    ∀ x ∈ ds, x.length ≤ maxElem ∧
      ((!((fstWord x).headD false) && !((fstWord x).tail.headD false)) = true → x.length ≤ maxAct)

private theorem validImpStk_pushCopies {m : Word} {maxCnt maxAct maxElem : Nat} {el : Word} {ds : List Word}
    (hm : m.length + ds.length ≤ maxCnt)
    (hds : ∀ x ∈ ds, x.length ≤ maxElem ∧
      ((!((fstWord x).headD false) && !((fstWord x).tail.headD false)) = true → x.length ≤ maxAct))
    (hel : el.length ≤ maxElem ∧
      ((!((fstWord el).headD false) && !((fstWord el).tail.headD false)) = true → el.length ≤ maxAct)) :
    ValidImpStk maxCnt maxAct maxElem (pushCopiesW m el (encWordList ds)) := by
  rw [pushCopiesW_eq]
  refine ⟨List.replicate m.length el ++ ds, rfl,
    by simp only [List.length_append, List.length_replicate]; exact hm, fun x hx => ?_⟩
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ⟨_, rfl⟩ | hx
  · exact hel
  · exact hds x hx

private theorem validImpStk_mono {c1 c2 a1 a2 e : Nat} {stk : Word}
    (hc : c1 ≤ c2) (ha : a1 ≤ a2) (hv : ValidImpStk c1 a1 e stk) : ValidImpStk c2 a2 e stk :=
  let ⟨ds, heq, hl, hm⟩ := hv
  ⟨ds, heq, Nat.le_trans hl hc, fun x hx => ⟨(hm x hx).1, fun h => Nat.le_trans ((hm x hx).2 h) ha⟩⟩

private theorem validImpStk_step {maxCnt maxAct maxElem : Nat} {el : Word} {ds : List Word}
    (hl : ds.length + 1 ≤ maxCnt)
    (hds : ∀ x ∈ ds, x.length ≤ maxElem ∧
      ((!((fstWord x).headD false) && !((fstWord x).tail.headD false)) = true → x.length ≤ maxAct))
    (hel : el.length ≤ maxElem ∧
      ((!((fstWord el).headD false) && !((fstWord el).tail.headD false)) = true → el.length ≤ maxAct)) :
    ValidImpStk maxCnt maxAct maxElem (pairWord el (encWordList ds)) :=
  ⟨el :: ds, rfl, hl, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx <;> [exact hel; exact hds x hx]⟩

private theorem step_ra_pair {tokLen raLen prevLen newLen stepBound : Nat}
    (hra : raLen ≤ prevLen * (2 * stepBound + 2))
    (hinc : prevLen + 1 ≤ newLen) (htok : tokLen ≤ stepBound) :
    2 * tokLen + raLen + 1 ≤ newLen * (2 * stepBound + 2) := by
  have hm := Nat.mul_le_mul_right (2 * stepBound + 2) hinc
  rw [Nat.add_mul, Nat.one_mul] at hm; omega

private theorem step_ra_rev {subLen raLen prevLen newLen stepBound : Nat}
    (hra : raLen ≤ prevLen * (2 * stepBound + 2))
    (hinc : prevLen + 1 ≤ newLen) (hsub : subLen ≤ stepBound) :
    subLen + raLen ≤ newLen * (2 * stepBound + 2) := by
  have hm := Nat.mul_le_mul_right (2 * stepBound + 2) hinc
  rw [Nat.add_mul, Nat.one_mul] at hm; omega

/-- `substImpTokW` combinator in `CorePolyTimeFn`. -/
theorem core_substImpTokW {fk fsrc farg fts : Word → Word}
    (hk : CorePolyTimeFn fk) (hsrc : CorePolyTimeFn fsrc)
    (harg : CorePolyTimeFn farg) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => substImpTokW (fk x) (fsrc x) (farg x) (fts x)) := by
  have hacc := core_fst; have hargW := core_fst_of core_snd
  have hstk := core_fst_of hacc; have hra := core_fst_of (core_snd_of hacc); have hrm := core_snd_of (core_snd_of hacc)
  have hfr := core_fst_of hstk; have hstk' := core_snd_of hstk
  have htg := core_fst_of hfr
  have hb0 := core_headD_bit htg; have hb1 := core_headD_bit (core_tailW_of htg)
  have hnb0 := core_notBool (core_headD_bit htg); have hnb1 := core_notBool (core_headD_bit (core_tailW_of htg))
  have hkF := core_fst_of (core_snd_of hfr); have hsrcF := core_snd_of (core_snd_of hfr)
  have htok := core_fst_of hrm; have hrm' := core_snd_of hrm
  have hj := core_drop4_of htok
  have hjeq := core_eq hj hkF
  have hjdec := core_iteBool (core_ltNat hj hkF) hj (core_subNat hj (core_const [true]))
  have htPass := core_orBool (core_tagEq htok 1) (core_orBool (core_tagEq htok 2)
    (core_orBool (core_tagEq htok 4) (core_orBool (core_tagEq htok 8)
      (core_orBool (core_tagEq htok 9) (core_tagEq htok 10)))))
  have hsp := core_splitSubtree hrm
  have hsub := core_fst_of hsp; have hrmSp := core_snd_of hsp
  have hpb := core_comp core_paraImpBodyW (core_pair hfr (core_pair hrm hargW))
  have hsub0 := core_substLin0TokW hargW hsub
  have hstep : CorePolyTimeFn (fun p => substImpStepW (fstWord p) (fstWord (sndWord p))) :=
    (core_iteBool (core_orBool (core_isNil_of hstk) (core_isNil_of hrm)) hacc
      (core_iteBool (core_andBool hnb0 hnb1)
        (core_iteBool htPass
          (core_pair (core_iteBool (core_tagEq htok 2) (core_pair hfr (core_pair hfr hstk'))
            (core_iteBool (core_tagEq htok 4) (core_pair hfr (core_pair (core_const (pairWord [true, false] [])) hstk'))
              (core_pair hfr hstk'))) (core_pair (core_pair htok hra) hrm'))
          (core_iteBool (core_tagEq htok 0) (core_pair hstk' (core_pair (core_pair htok hra) hrm'))
            (core_iteBool (core_tagEq htok 3)
              (core_pair (core_pair (core_pair (core_const [false, false])
                (core_pair (core_consBit_of hkF true)
                  (core_iteBool (core_isNil_of hsrcF) (core_const []) (core_consBit_of hsrcF true)))) hstk')
                (core_pair (core_pair htok hra) hrm'))
              (core_iteBool (core_tagEq htok 5)
                (core_iteBool hjeq
                  (core_pair (core_pair hfr (core_pair (core_const (pairWord [false, true] [])) hstk'))
                    (core_pair (core_pair (core_iteBool (core_isNil_of hsrcF) (core_const (encTag4 4))
                      (core_append (core_const (encTag4 5)) (core_tailW_of hsrcF))) hra) hrm'))
                  (core_pair (core_pair hfr (core_pair (core_const (pairWord [true, false] [])) hstk'))
                    (core_pair (core_pair (core_append (core_const (encTag4 5)) hjdec) hra) hrm')))
                (core_iteBool (core_tagEq htok 7)
                  (core_iteBool hjeq
                    (core_pair hstk' (core_pair (core_iteBool (core_isNil_of hsrcF) hra
                      (core_pair (core_append (core_const (encTag4 7)) (core_tailW_of hsrcF)) hra)) hrm'))
                    (core_pair hstk' (core_pair (core_pair (core_append (core_const (encTag4 7)) hjdec) hra) hrm')))
                  (core_pair (core_pushCopies hj hfr (core_pair (core_pair (core_const [true, true])
                    (core_snd_of hpb)) hstk'))
                    (core_pair (core_pair (core_append (core_const (encTag4 6)) (core_fst_of hpb)) hra) hrm')))))))
        (core_iteBool (core_andBool hb0 hnb1) (core_pair hstk' (core_pair (core_revAppend hsub hra) hrmSp))
          (core_iteBool (core_andBool hnb0 hb1) (core_pair hstk' (core_pair (core_revAppend hsub0 hra) hrmSp))
            (core_pair hstk' (core_pair (core_revAppend (core_snd_of hfr) hra) hrmSp)))))).of_eq fun p => by
        unfold substImpStepW; simp only [Bool.or_assoc]
  rcases core_substLin0TokW core_fst core_snd with ⟨wlin0⟩
  rcases core_paraImpBodyW with ⟨wpara⟩
  let deg := max wlin0.deg wpara.deg + 1
  let M_b := (wlin0.coeff + wpara.coeff) * (25 ^ deg) + 20
  have hbase : CorePolyTimeFn (fun u => revListW (fstWord (sndWord
      (Nat.iterate (fun a => substImpStepW a (fstWord u)) (sndWord (sndWord u)).length
        (pairWord (pairWord (pairWord [false, false] (fstWord (sndWord u))) [])
          (pairWord [] (sndWord (sndWord u)))))))) := by
    have hloop := core_iter_env (step := fun acc u => substImpStepW acc (fstWord u))
      (core_snd_of core_snd)
      (core_pair (core_pair (core_pair (core_const [false, false]) (core_fst_of core_snd)) (core_const []))
        (core_pair (core_const []) (core_snd_of core_snd)))
      hstep
      (fun u acc =>
        let ts := sndWord (sndWord u)
        ∃ stk ra rm, acc = pairWord stk (pairWord ra rm) ∧ rm.length ≤ ts.length ∧
          ValidImpStk (1 + (ts.length - rm.length))
            ((fstWord (sndWord u)).length + 5 + 9 * (ts.length - rm.length))
            (M_b * (u.length + 1) ^ deg) stk ∧
          ra.length ≤ (ts.length - rm.length) * (2 * M_b * (u.length + 1) ^ deg + 2))
      (64 + 16 * M_b) (deg + 2)
      (fun u => by
        have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
        have hfu := fstWord_length_le (sndWord u); have hsu := sndWord_length_le u
        have hup : u.length + 1 ≤ (u.length + 1) ^ deg :=
          Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by dsimp only [deg]; omega))
        have hm0 : (pairWord [false, false] (fstWord (sndWord u))).length ≤ M_b * (u.length + 1) ^ deg := by
          rw [pairWord_length]; simp only [List.length_cons, List.length_nil]
          have hmb : 20 ≤ M_b := by dsimp only [M_b]; omega
          have hmul := Nat.mul_le_mul hmb hup; omega
        refine ⟨pairWord (pairWord [false, false] (fstWord (sndWord u))) [], [], sndWord (sndWord u),
          rfl, Nat.le_refl _, ⟨[pairWord [false, false] (fstWord (sndWord u))], rfl, by simp, fun x hx => by
            rw [List.mem_singleton.mp hx]
            refine ⟨hm0, fun _ => ?_⟩
            rw [pairWord_length]; simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.mul_zero,
              Nat.add_zero]; omega⟩, by simp⟩)
      (fun u acc ⟨stk, ra, rm, hacc, hrm_le, hvs, hra_le⟩ => by
        subst hacc
        have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
        have hargu := fstWord_length_le u; have hsu := sndWord_length_le u
        have hfsu := Nat.le_trans (fstWord_length_le (sndWord u)) hsu
        have htsu := Nat.le_trans (sndWord_length_le (sndWord u)) hsu
        have h1d : 1 ≤ (u.length + 1) ^ deg := Nat.one_le_pow _ _ hn
        have hup : u.length + 1 ≤ (u.length + 1) ^ deg :=
          Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by dsimp only [deg]; omega))
        have hmb : 20 ≤ M_b := by dsimp only [M_b]; omega
        refine ⟨?_, ?_⟩
        · have hvs' : ValidDepthStk (1 + ((sndWord (sndWord u)).length - rm.length))
              (M_b * (u.length + 1) ^ deg) stk := by
            rcases hvs with ⟨ds, hds, hdl, hdm⟩; exact ⟨ds, hds, hdl, fun x hx => (hdm x hx).1⟩
          have hsl := validDepthStk_len_le hvs'
          have hstk_le : stk.length ≤ (2 * M_b + 3) * (u.length + 1) ^ (deg + 1) := by
            have h1 : 1 + ((sndWord (sndWord u)).length - rm.length) ≤ u.length + 1 := by omega
            have h2 := Nat.mul_le_mul h1 (show 2 * (M_b * (u.length + 1) ^ deg) + 3 ≤
                (2 * M_b + 3) * (u.length + 1) ^ deg by
              rw [Nat.add_mul (2 * M_b) 3, Nat.mul_assoc 2 M_b]; have := Nat.mul_le_mul_left 3 h1d; omega)
            rw [Nat.mul_left_comm (u.length + 1) (2 * M_b + 3), ← Nat.pow_succ'] at h2
            exact Nat.le_trans hsl h2
          have hlin : ra.length ≤ (2 * M_b + 2) * (u.length + 1) ^ (deg + 1) := by
            have h1 : ((sndWord (sndWord u)).length - rm.length) * (2 * M_b * (u.length + 1) ^ deg + 2) ≤
                (u.length + 1) * ((2 * M_b + 2) * (u.length + 1) ^ deg) := by
              refine Nat.mul_le_mul (by omega) ?_
              rw [Nat.add_mul (2 * M_b) 2, Nat.mul_assoc 2 M_b]; omega
            rw [Nat.mul_left_comm (u.length + 1) (2 * M_b + 2), ← Nat.pow_succ'] at h1
            exact Nat.le_trans hra_le h1
          have hpw : (u.length + 1) ^ (deg + 1) ≤ (u.length + 1) ^ (deg + 2) :=
            Nat.pow_le_pow_right hn (by omega)
          have hrm_p : rm.length ≤ (u.length + 1) ^ (deg + 2) :=
            Nat.le_trans (by omega) (Nat.le_trans hup (Nat.pow_le_pow_right hn (by omega)))
          have h1p : 1 ≤ (u.length + 1) ^ (deg + 2) := Nat.one_le_pow _ _ hn
          have hst1 := Nat.le_trans hstk_le (Nat.mul_le_mul_left _ hpw)
          have hra1 := Nat.le_trans hlin (Nat.mul_le_mul_left _ hpw)
          rw [Nat.add_mul (2 * M_b) 3, Nat.mul_assoc 2 M_b] at hst1
          rw [Nat.add_mul (2 * M_b) 2, Nat.mul_assoc 2 M_b] at hra1
          rw [pairWord_length, pairWord_length, Nat.add_mul 64 (16 * M_b), Nat.mul_assoc 16 M_b]
          omega
        · unfold substImpStepW; sdec
          cases hstk0 : stk with
          | nil => exact ⟨[], ra, rm, by sdec, hrm_le, by simpa only [hstk0] using hvs, hra_le⟩
          | cons sb sbs =>
              cases hrm0 : rm with
              | nil =>
                  exact ⟨sb :: sbs, ra, [], by sdec, Nat.zero_le _,
                    by simpa only [hstk0, hrm0] using hvs, by simpa only [hrm0] using hra_le⟩
              | cons rb rbs =>
                  rcases hvs with ⟨ds, hds_eq, hds_len, hds_max⟩
                  cases ds with
                  | nil => rw [hstk0] at hds_eq; simp [encWordList] at hds_eq
                  | cons fr ds' =>
                      have hpop : fstWord (sb :: sbs) = fr ∧ sndWord (sb :: sbs) = encWordList ds' := by
                        rw [hstk0] at hds_eq; rw [hds_eq, encWordList]
                        exact ⟨fstWord_pairWord _ _, sndWord_pairWord _ _⟩
                      simp only [List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hpop.1, hpop.2]
                      rw [hrm0] at hrm_le hds_len hds_max hra_le
                      have hds'_len : ds'.length ≤ (sndWord (sndWord u)).length - (rb :: rbs).length := by
                        rw [List.length_cons] at hds_len; omega
                      have hfr_gen := hds_max fr List.mem_cons_self
                      have hds'_max : ∀ x ∈ ds', x.length ≤ M_b * (u.length + 1) ^ deg ∧
                          ((!((fstWord x).headD false) && !((fstWord x).tail.headD false)) = true →
                            x.length ≤ (fstWord (sndWord u)).length + 5 +
                              9 * ((sndWord (sndWord u)).length - (rb :: rbs).length)) :=
                        fun x hx => hds_max x (List.mem_cons_of_mem _ hx)
                      let tok := fstWord (rb :: rbs); let rm' := sndWord (rb :: rbs)
                      have hrm_lt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
                      have htok_le : tok.length ≤ u.length := by dsimp only [tok]; omega
                      have hd4 := drop4W_length_le tok
                      have huE : 20 * (u.length + 1) ≤ M_b * (u.length + 1) ^ deg :=
                        Nat.mul_le_mul hmb hup
                      have hlin0_le : (substLin0TokW (fstWord u) (fstWord (splitSubtreeW (rb :: rbs)))).length ≤
                          M_b * (u.length + 1) ^ deg := by
                        have hsp_l := splitSubtreeW_len_le (rb :: rbs)
                        have harg_w : (pairWord (fstWord u) (fstWord (splitSubtreeW (rb :: rbs)))).length + 1 ≤
                            25 * (u.length + 1) := by rw [pairWord_length]; omega
                        have hw := wlin0.len_le (pairWord (fstWord u) (fstWord (splitSubtreeW (rb :: rbs))))
                        rw [fstWord_pairWord, sndWord_pairWord] at hw
                        have h3 := Nat.mul_le_mul_left wlin0.coeff (Nat.pow_le_pow_left harg_w wlin0.deg)
                        rw [Nat.mul_pow, ← Nat.mul_assoc] at h3
                        have hpow_d : 25 ^ wlin0.deg ≤ 25 ^ deg :=
                          Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega)
                        have hpow_u : (u.length + 1) ^ wlin0.deg ≤ (u.length + 1) ^ deg :=
                          Nat.pow_le_pow_right hn (by dsimp only [deg]; omega)
                        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left wlin0.coeff hpow_d) hpow_u
                        have hc : (wlin0.coeff * 25 ^ deg) * (u.length + 1) ^ deg ≤ M_b * (u.length + 1) ^ deg := by
                          refine Nat.mul_le_mul_right _ ?_
                          dsimp only [M_b]; rw [Nat.add_mul]; omega
                        exact Nat.le_trans hw (Nat.le_trans h3 (Nat.le_trans hmul hc))
                      by_cases hact : (!((fstWord fr).headD false) && !((fstWord fr).tail.headD false)) = true
                      · have hfr_act : fr.length ≤ (fstWord (sndWord u)).length + 5 +
                            9 * ((sndWord (sndWord u)).length - (rb :: rbs).length) := hfr_gen.2 hact
                        have hfr_u : fr.length ≤ 10 * (u.length + 1) := by omega
                        have hdp_fr := pairWord_decomp_le fr
                        have hdp_sfr := pairWord_decomp_le (sndWord fr)
                        have hpb_le : (paraImpBodyW (pairWord fr (pairWord (rb :: rbs) (fstWord u)))).length ≤
                            M_b * (u.length + 1) ^ deg - 10 := by
                          have harg_w : (pairWord fr (pairWord (rb :: rbs) (fstWord u))).length + 1 ≤
                              25 * (u.length + 1) := by rw [pairWord_length, pairWord_length]; omega
                          have hw := wpara.len_le (pairWord fr (pairWord (rb :: rbs) (fstWord u)))
                          have h3 := Nat.mul_le_mul_left wpara.coeff (Nat.pow_le_pow_left harg_w wpara.deg)
                          rw [Nat.mul_pow, ← Nat.mul_assoc] at h3
                          have hpow_d : 25 ^ wpara.deg ≤ 25 ^ deg :=
                            Nat.pow_le_pow_right (by omega) (by dsimp only [deg]; omega)
                          have hpow_u : (u.length + 1) ^ wpara.deg ≤ (u.length + 1) ^ deg :=
                            Nat.pow_le_pow_right hn (by dsimp only [deg]; omega)
                          have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left wpara.coeff hpow_d) hpow_u
                          have hc : (wpara.coeff * 25 ^ deg) * (u.length + 1) ^ deg + 10 ≤
                              M_b * (u.length + 1) ^ deg := by
                            have h10 : 10 ≤ 20 * (u.length + 1) ^ deg := by
                              have := Nat.mul_le_mul_left 20 h1d; omega
                            dsimp only [M_b]
                            rw [Nat.add_mul _ 20, Nat.add_mul wlin0.coeff wpara.coeff (25 ^ deg),
                              Nat.add_mul (wlin0.coeff * 25 ^ deg)]
                            omega
                          have hle := Nat.le_trans hw (Nat.le_trans h3 (Nat.le_trans hmul (Nat.le_sub_of_add_le hc)))
                          exact hle
                        have hsub_inc : (sndWord (sndWord u)).length - rm'.length ≥
                            ((sndWord (sndWord u)).length - (rb :: rbs).length) + 1 := by dsimp only [rm']; omega
                        have hds'_m : ∀ x ∈ ds', x.length ≤ M_b * (u.length + 1) ^ deg ∧
                            ((!((fstWord x).headD false) && !((fstWord x).tail.headD false)) = true →
                              x.length ≤ (fstWord (sndWord u)).length + 5 +
                                9 * ((sndWord (sndWord u)).length - rm'.length)) :=
                          fun x hx => ⟨(hds'_max x hx).1, fun ha => Nat.le_trans ((hds'_max x hx).2 ha) (by omega)⟩
                        have hfr_m : fr.length ≤ M_b * (u.length + 1) ^ deg ∧
                            ((!((fstWord fr).headD false) && !((fstWord fr).tail.headD false)) = true →
                              fr.length ≤ (fstWord (sndWord u)).length + 5 +
                                9 * ((sndWord (sndWord u)).length - rm'.length)) :=
                          ⟨hfr_gen.1, fun _ => Nat.le_trans hfr_act (by omega)⟩
                        have htf_m : (pairWord [true, false] []).length ≤ M_b * (u.length + 1) ^ deg ∧
                            ((!((fstWord (pairWord [true, false] [])).headD false) &&
                              !((fstWord (pairWord [true, false] [])).tail.headD false)) = true →
                              (pairWord [true, false] []).length ≤
                                (fstWord (sndWord u)).length + 5 + 9 * ((sndWord (sndWord u)).length - rm'.length)) :=
                          ⟨by rw [pairWord_length]; simp only [List.length_cons, List.length_nil]; omega,
                            fun h => False.elim (by revert h; sdec; decide)⟩
                        have hft_m : (pairWord [false, true] []).length ≤ M_b * (u.length + 1) ^ deg ∧
                            ((!((fstWord (pairWord [false, true] [])).headD false) &&
                              !((fstWord (pairWord [false, true] [])).tail.headD false)) = true →
                              (pairWord [false, true] []).length ≤
                                (fstWord (sndWord u)).length + 5 + 9 * ((sndWord (sndWord u)).length - rm'.length)) :=
                          ⟨by rw [pairWord_length]; simp only [List.length_cons, List.length_nil]; omega,
                            fun h => False.elim (by revert h; sdec; decide)⟩
                        have hds'_v : ValidImpStk (1 + ((sndWord (sndWord u)).length - rm'.length))
                            ((fstWord (sndWord u)).length + 5 + 9 * ((sndWord (sndWord u)).length - rm'.length))
                            (M_b * (u.length + 1) ^ deg) (encWordList ds') :=
                          ⟨ds', rfl, by omega, hds'_m⟩
                        have hra_p : ∀ tokOut : Word, tokOut.length ≤ M_b * (u.length + 1) ^ deg →
                            (pairWord tokOut ra).length ≤ ((sndWord (sndWord u)).length - rm'.length) *
                              (2 * M_b * (u.length + 1) ^ deg + 2) := by
                          intro tokOut hto
                          rw [pairWord_length]; rw [Nat.mul_assoc 2 M_b] at hra_le ⊢
                          exact step_ra_pair hra_le hsub_inc hto
                        simp only [hact, ↓reduceIte]
                        by_cases hp1 : (take4W tok == encTag4 1 || take4W tok == encTag4 2 ||
                            take4W tok == encTag4 4 || take4W tok == encTag4 8 ||
                            take4W tok == encTag4 9 || take4W tok == encTag4 10) = true
                        · rw [ite_eq_left hp1]
                          refine ⟨_, _, rm', rfl, by dsimp only [rm']; omega, ?_, hra_p tok (by omega)⟩
                          by_cases h2 : (take4W tok == encTag4 2) = true
                          · rw [ite_eq_left h2, ← encWordList_cons_eq fr ds']
                            exact validImpStk_step (by simp only [List.length_cons]; omega)
                              (fun x hx => by
                                rcases List.mem_cons.mp hx with rfl | hx <;> [exact hfr_m; exact hds'_m x hx]) hfr_m
                          · rw [ite_eq_right h2]; by_cases h4 : (take4W tok == encTag4 4) = true
                            · rw [ite_eq_left h4, ← encWordList_cons_eq (pairWord [true, false] []) ds']
                              exact validImpStk_step (by simp only [List.length_cons]; omega)
                                (fun x hx => by
                                  rcases List.mem_cons.mp hx with rfl | hx <;> [exact htf_m; exact hds'_m x hx]) hfr_m
                            · rw [ite_eq_right h4]
                              exact validImpStk_step (by omega) hds'_m hfr_m
                        · rw [ite_eq_right hp1]; by_cases hp0 : (take4W tok == encTag4 0) = true
                          · rw [ite_eq_left hp0]
                            exact ⟨_, _, rm', rfl, by dsimp only [rm']; omega, hds'_v, hra_p tok (by omega)⟩
                          · rw [ite_eq_right hp0]; by_cases hp3 : (take4W tok == encTag4 3) = true
                            · rw [ite_eq_left hp3]
                              let impSrc' := if (sndWord (sndWord fr)).isEmpty then [] else true :: sndWord (sndWord fr)
                              let fr' := pairWord [false, false] (pairWord (true :: fstWord (sndWord fr)) impSrc')
                              have hfr'_m : fr'.length ≤ M_b * (u.length + 1) ^ deg ∧
                                  ((!((fstWord fr').headD false) && !((fstWord fr').tail.headD false)) = true →
                                    fr'.length ≤ (fstWord (sndWord u)).length + 5 +
                                      9 * ((sndWord (sndWord u)).length - rm'.length)) := by
                                have hfr'_l : fr'.length ≤ fr.length + 9 := by
                                  dsimp only [fr', impSrc']; rw [pairWord_length, pairWord_length]
                                  split_ifs <;> simp only [List.length_nil, List.length_cons] <;> omega
                                exact ⟨by omega, fun _ => by omega⟩
                              exact ⟨_, _, rm', rfl, by dsimp only [rm']; omega,
                                validImpStk_step (by omega) hds'_m hfr'_m,
                                hra_p tok (by omega)⟩
                            · rw [ite_eq_right hp3]; by_cases hp5 : (take4W tok == encTag4 5) = true
                              · rw [ite_eq_left hp5]; by_cases hje : (drop4W tok == fstWord (sndWord fr)) = true
                                · rw [ite_eq_left hje, ← encWordList_cons_eq (pairWord [false, true] []) ds']
                                  have hot : (if (sndWord (sndWord fr)).isEmpty then encTag4 4
                                      else encTag4 5 ++ (sndWord (sndWord fr)).tail).length ≤
                                        M_b * (u.length + 1) ^ deg := by
                                    have h4 : (encTag4 4).length = 4 := rfl; have h5 : (encTag4 5).length = 4 := rfl
                                    split_ifs <;> simp only [List.length_append, List.length_tail, h4, h5] <;> omega
                                  exact ⟨_, _, rm', rfl, by dsimp only [rm']; omega,
                                    validImpStk_step (by simp only [List.length_cons]; omega)
                                      (fun x hx => by
                                        rcases List.mem_cons.mp hx with rfl | hx <;> [exact hft_m; exact hds'_m x hx])
                                      hfr_m,
                                    hra_p _ hot⟩
                                · rw [ite_eq_right hje, ← encWordList_cons_eq (pairWord [true, false] []) ds']
                                  have hot : (encTag4 5 ++ (if ltNatW (drop4W tok) (fstWord (sndWord fr))
                                      then drop4W tok else subNatW (drop4W tok) [true])).length ≤
                                        M_b * (u.length + 1) ^ deg := by
                                    have h5 : (encTag4 5).length = 4 := rfl
                                    rw [List.length_append, h5]
                                    split_ifs
                                    · omega
                                    · simp only [subNatW, List.length_singleton, Function.iterate_one, List.length_tail]
                                      omega
                                  exact ⟨_, _, rm', rfl, by dsimp only [rm']; omega,
                                    validImpStk_step (by simp only [List.length_cons]; omega)
                                      (fun x hx => by
                                        rcases List.mem_cons.mp hx with rfl | hx <;> [exact htf_m; exact hds'_m x hx])
                                      hfr_m,
                                    hra_p _ hot⟩
                              · rw [ite_eq_right hp5]
                                by_cases hp7 : (take4W tok == encTag4 7) = true
                                · rw [ite_eq_left hp7]
                                  by_cases hje : (drop4W tok == fstWord (sndWord fr)) = true
                                  · rw [ite_eq_left hje]
                                    refine ⟨_, _, rm', rfl, by dsimp only [rm']; omega, hds'_v, ?_⟩
                                    split_ifs
                                    · rw [Nat.mul_assoc 2 M_b] at hra_le ⊢
                                      exact Nat.le_trans hra_le (Nat.mul_le_mul_right _ (by omega))
                                    · have h7' : (encTag4 7).length = 4 := rfl
                                      exact hra_p _ (by simp only [List.length_append, List.length_tail, h7']; omega)
                                  · rw [ite_eq_right hje]
                                    have hot : (encTag4 7 ++ (if ltNatW (drop4W tok) (fstWord (sndWord fr))
                                        then drop4W tok else subNatW (drop4W tok) [true])).length ≤
                                          M_b * (u.length + 1) ^ deg := by
                                      have h7' : (encTag4 7).length = 4 := rfl
                                      rw [List.length_append, h7']
                                      split_ifs
                                      · omega
                                      · simp only [subNatW, List.length_singleton, Function.iterate_one,
                                          List.length_tail]
                                        omega
                                    exact ⟨_, _, rm', rfl, by dsimp only [rm']; omega, hds'_v, hra_p _ hot⟩
                                · rw [ite_eq_right hp7]
                                  let pb := paraImpBodyW (pairWord fr (pairWord (rb :: rbs) (fstWord u)))
                                  let rep := pairWord [true, true] (sndWord pb)
                                  have hn'_le : (fstWord pb).length ≤ M_b * (u.length + 1) ^ deg - 10 :=
                                    Nat.le_trans (fstWord_length_le _) hpb_le
                                  have hb'_le : (sndWord pb).length ≤ M_b * (u.length + 1) ^ deg - 10 :=
                                    Nat.le_trans (sndWord_length_le _) hpb_le
                                  have hrep_m : rep.length ≤ M_b * (u.length + 1) ^ deg ∧
                                      ((!((fstWord rep).headD false) && !((fstWord rep).tail.headD false)) = true →
                                        rep.length ≤ (fstWord (sndWord u)).length + 5 +
                                          9 * ((sndWord (sndWord u)).length - rm'.length)) :=
                                    ⟨by
                                      dsimp only [rep]; rw [pairWord_length]
                                      simp only [List.length_cons, List.length_nil]; omega,
                                      fun h => False.elim (by revert h; dsimp only [rep]; sdec; decide)⟩
                                  have hcnt_para : (drop4W tok).length + (rep :: ds').length ≤
                                      1 + ((sndWord (sndWord u)).length - rm'.length) := by
                                    simp only [List.length_cons]; dsimp only [tok, rm'] at hrm_lt hd4 ⊢; omega
                                  have hstk := validImpStk_pushCopies hcnt_para
                                    (fun x hx => by
                                      rcases List.mem_cons.mp hx with rfl | hx <;> [exact hrep_m; exact hds'_m x hx])
                                    hfr_m
                                  rw [encWordList_cons_eq rep ds'] at hstk
                                  have h6 : (encTag4 6).length = 4 := rfl
                                  have htok6 : (encTag4 6 ++ fstWord pb).length ≤ M_b * (u.length + 1) ^ deg := by
                                    rw [List.length_append, h6]; omega
                                  exact ⟨_, _, rm', rfl, by dsimp only [rm']; omega, hstk, hra_p _ htok6⟩
                      · have hsp_l := splitSubtreeW_len_le (rb :: rbs)
                        have hsp_lt := splitSubtreeW_snd_lt (u := rb :: rbs) (List.cons_ne_nil _ _)
                        let rmSp := sndWord (splitSubtreeW (rb :: rbs))
                        have hsub_inc : (sndWord (sndWord u)).length - rmSp.length ≥
                            ((sndWord (sndWord u)).length - (rb :: rbs).length) + 1 := by dsimp only [rmSp]; omega
                        have hv' : ValidImpStk (1 + ((sndWord (sndWord u)).length - rmSp.length))
                            ((fstWord (sndWord u)).length + 5 + 9 * ((sndWord (sndWord u)).length - rmSp.length))
                            (M_b * (u.length + 1) ^ deg) (encWordList ds') :=
                          ⟨ds', rfl, by omega, fun x hx =>
                            ⟨(hds'_max x hx).1, fun ha => Nat.le_trans ((hds'_max x hx).2 ha) (by omega)⟩⟩
                        have hra_rv : ∀ w : Word, w.length ≤ M_b * (u.length + 1) ^ deg →
                            (revAppendW w ra).length ≤ ((sndWord (sndWord u)).length - rmSp.length) *
                              (2 * M_b * (u.length + 1) ^ deg + 2) := by
                          intro w hw
                          rw [Nat.mul_assoc 2 M_b] at hra_le ⊢
                          exact Nat.le_trans (revAppendW_len_le w ra) (step_ra_rev hra_le hsub_inc hw)
                        simp only [hact, Bool.false_eq_true, ↓reduceIte]
                        split_ifs
                        · exact ⟨_, _, rmSp, rfl, by dsimp only [rmSp]; omega, hv', hra_rv _ (by omega)⟩
                        · exact ⟨_, _, rmSp, rfl, by dsimp only [rmSp]; omega, hv', hra_rv _ hlin0_le⟩
                        · exact ⟨_, _, rmSp, rfl, by dsimp only [rmSp]; omega, hv',
                            hra_rv _ (Nat.le_trans (sndWord_length_le _) hfr_gen.1)⟩)
    exact (core_revList (core_fst_of (core_snd_of hloop))).of_eq fun _ => rfl
  exact (core_comp hbase (core_pair harg (core_pair (core_pair hk hsrc) hts))).of_eq fun _ => by
    unfold substImpTokW; sdec

private theorem substImpStepW_stop (arg : Word) (n : Nat) (ra : Word) :
    Nat.iterate (fun a => substImpStepW a arg) n (pairWord [] (pairWord ra [])) = pairWord [] (pairWord ra []) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; unfold substImpStepW; sdec; exact ih

private theorem paraImpBodyW_enc (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (args : List (Sum Nat DLALSkel)) (b : DLALSkel) (suf : List SkelTok) :
    let res := substImpParaSkel k impSrc arg args
    paraImpBodyW (pairWord (encSubstImpFrame (.active k impSrc))
      (pairWord (encTokList (toSkelToks (.para args b) ++ suf)) (encTokList (toSkelToks arg)))) =
      pairWord (encNat (survCount k impSrc args)) (encTokList (toSkelToks (substLinSkel res.2 b))) := by
  intro res
  dsimp only [paraImpBodyW, encSubstImpFrame, toSkelToks, List.cons_append]
  sdec [encTokList_cons_eq, drop4W_encTok, SkelTok.payload, List.append_assoc, splitManySubtreesW_args_enc,
    splitSubtreeW_enc, substImpParaValsW_enc]
  have hval : ((List.range args.length).map fun p => res.2 p).length = args.length := by simp
  have hlin := substLinWinTokW_enc 0 ((List.range args.length).map fun p => res.2 p) (survCount k impSrc args) b
  have h0 : encNat 0 = [] := rfl
  rw [h0, hval] at hlin
  rw [hlin]
  refine congrArg (fun t => pairWord (encNat (survCount k impSrc args)) (encTokList (toSkelToks t)))
    (substLinSkel_congr_all.1 b _ res.2 fun i => ?_)
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  by_cases hi : i < args.length
  · simp only [hi, ↓reduceIte, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  · simp only [hi, ↓reduceIte]
    have hge := (substImpParaSkel_spec k impSrc arg args).2.2 (i - args.length)
    rw [Nat.add_sub_cancel' (by omega)] at hge; exact hge.symm

private def encImpStk (stk : List SubstImpFrame) : Word := encWordList (stk.map encSubstImpFrame)

private theorem encImpStk_cons (f : SubstImpFrame) (stk : List SubstImpFrame) :
    encImpStk (f :: stk) = pairWord (encSubstImpFrame f) (encImpStk stk) := rfl

private theorem encTokList_append_nonempty (a : DLALSkel) (suf : List SkelTok) :
    (encTokList (toSkelToks a ++ suf)).isEmpty = false := by
  have hpos : 0 < (toSkelToks a ++ suf).length := by
    rw [List.length_append, toSkelToks_length_all.1]; exact Nat.lt_of_lt_of_le (skelSize_pos _) (Nat.le_add_right _ _)
  cases ht : toSkelToks a ++ suf with
  | nil => rw [ht] at hpos; cases hpos
  | cons _ _ => simp [encTokList_cons_eq, pairWord_isEmpty_eq_false]

private theorem substImpStepW_copy (arg : DLALSkel) (stk : List SubstImpFrame) (revAcc : List SkelTok)
    (a : DLALSkel) (suf : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.copy :: stk))
      (pairWord (encTokList revAcc) (encTokList (toSkelToks a ++ suf)))) (encTokList (toSkelToks arg)) =
      pairWord (encImpStk stk) (pairWord (encTokList ((toSkelToks a).reverse ++ revAcc)) (encTokList suf)) := by
  unfold substImpStepW; rw [encImpStk_cons]; dsimp only [encSubstImpFrame]
  simp only [fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, encTokList_append_nonempty,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, Bool.not_true,
    Bool.false_and, Bool.true_and, Bool.not_false, splitSubtreeW_enc, revAppendW_encTokList]

private theorem substImpStepW_subLin0 (arg : DLALSkel) (stk : List SubstImpFrame) (revAcc : List SkelTok)
    (a : DLALSkel) (suf : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.subLin0 :: stk))
      (pairWord (encTokList revAcc) (encTokList (toSkelToks a ++ suf)))) (encTokList (toSkelToks arg)) =
      pairWord (encImpStk stk)
        (pairWord (encTokList ((toSkelToks (substLin0Skel arg a)).reverse ++ revAcc)) (encTokList suf)) := by
  unfold substImpStepW; rw [encImpStk_cons]; dsimp only [encSubstImpFrame]
  simp only [fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, encTokList_append_nonempty,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, Bool.not_true, Bool.not_false,
    Bool.and_true, Bool.true_and, Bool.false_and, splitSubtreeW_enc, substLin0TokW_enc, revAppendW_encTokList]

private theorem substImpStepW_replace (arg : DLALSkel) (b' : List SkelTok) (stk : List SubstImpFrame)
    (revAcc : List SkelTok) (b : DLALSkel) (suf : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.replace b' :: stk))
      (pairWord (encTokList revAcc) (encTokList (toSkelToks b ++ suf)))) (encTokList (toSkelToks arg)) =
      pairWord (encImpStk stk) (pairWord (encTokList (b'.reverse ++ revAcc)) (encTokList suf)) := by
  unfold substImpStepW; rw [encImpStk_cons]; dsimp only [encSubstImpFrame]
  simp only [fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, encTokList_append_nonempty,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, Bool.not_true,
    Bool.and_false, Bool.false_and, splitSubtreeW_enc, revAppendW_encTokList]

private theorem substImpStepW_act_head (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (stk : List SubstImpFrame) (revAcc : List SkelTok) (tk : SkelTok) (rem : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.active k impSrc :: stk))
      (pairWord (encTokList revAcc) (encTokList (tk :: rem)))) (encTokList (toSkelToks arg)) =
      (let kW := encNat k; let srcW := encOptNat impSrc
       let fr := encSubstImpFrame (.active k impSrc); let stkW := encImpStk stk
       let t4 := take4W (encTok tk); let ra := encTokList revAcc; let rm := encTokList rem
       if t4 == encTag4 1 || t4 == encTag4 2 || t4 == encTag4 4 ||
           t4 == encTag4 8 || t4 == encTag4 9 || t4 == encTag4 10 then
         let stkNew := if t4 == encTag4 2 then pairWord fr (pairWord fr stkW)
           else if t4 == encTag4 4 then pairWord fr (pairWord (encSubstImpFrame .copy) stkW)
           else pairWord fr stkW
         pairWord stkNew (pairWord (encTokList (tk :: revAcc)) rm)
       else if t4 == encTag4 0 then pairWord stkW (pairWord (encTokList (tk :: revAcc)) rm)
       else if t4 == encTag4 3 then
         pairWord (encImpStk (.active (k + 1) (impSrc.map Nat.succ) :: stk))
           (pairWord (encTokList (tk :: revAcc)) rm)
       else if t4 == encTag4 5 then
         let j := encNat tk.payload
         if j == kW then
           let outTok := if impSrc.isNone then encTag4 4 else encTag4 5 ++ srcW.tail
           pairWord (encImpStk (.active k impSrc :: .subLin0 :: stk)) (pairWord (pairWord outTok ra) rm)
         else
           let j' := if ltNatW j kW then j else subNatW j [true]
           pairWord (encImpStk (.active k impSrc :: .copy :: stk))
             (pairWord (pairWord (encTag4 5 ++ j') ra) rm)
       else if t4 == encTag4 7 then
         let j := encNat tk.payload
         if j == kW then
           let outRev := if impSrc.isNone then ra else pairWord (encTag4 7 ++ srcW.tail) ra
           pairWord stkW (pairWord outRev rm)
         else
           let j' := if ltNatW j kW then j else subNatW j [true]
           pairWord stkW (pairWord (pairWord (encTag4 7 ++ j') ra) rm)
       else
         let pb := paraImpBodyW (pairWord fr (pairWord (encTokList (tk :: rem)) (encTokList (toSkelToks arg))))
         let stkNew := pushCopiesW (encNat tk.payload) fr (pairWord (pairWord [true, true] (sndWord pb)) stkW)
         pairWord stkNew (pairWord (pairWord (encTag4 6 ++ fstWord pb) ra) rm)) := by
  unfold substImpStepW
  rw [encImpStk_cons]; dsimp only [encSubstImpFrame]
  simp only [encTokList_cons_eq, pairWord_isEmpty_eq_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.tail_cons, Bool.not_false,
    Bool.and_true, drop4W_encTok, encOptNat_isEmpty]
  have hfr3 : (pairWord [false, false] (pairWord (true :: encNat k) (if impSrc.isNone = true then []
      else true :: encOptNat impSrc))) = encSubstImpFrame (.active (k + 1) (impSrc.map Nat.succ)) := by
    cases impSrc <;> rfl
  simp only [hfr3]
  rfl

private theorem substImpStepW_act_pass (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (stk : List SubstImpFrame) (revAcc : List SkelTok) (tk : SkelTok) (rem : List SkelTok)
    (hp : tk = .lamLin ∨ tk = .appLin ∨ tk = .appImpNone ∨ tk = .argInr ∨ tk = .tLam ∨ tk = .tApp) :
    substImpStepW (pairWord (encImpStk (.active k impSrc :: stk))
      (pairWord (encTokList revAcc) (encTokList (tk :: rem)))) (encTokList (toSkelToks arg)) =
      pairWord (match tk with
        | .appLin => encImpStk (.active k impSrc :: .active k impSrc :: stk)
        | .appImpNone => encImpStk (.active k impSrc :: .copy :: stk)
        | _ => encImpStk (.active k impSrc :: stk))
        (pairWord (encTokList (tk :: revAcc)) (encTokList rem)) := by
  rw [substImpStepW_act_head]
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [take4W_encTok, SkelTok.tag, encTag4, tok_beq_simps, Bool.and_true, Bool.and_false,
      Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, encImpStk_cons]

private theorem substImpStepW_act_var (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (stk : List SubstImpFrame) (revAcc : List SkelTok) (i : Nat) (rem : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.active k impSrc :: stk))
      (pairWord (encTokList revAcc) (encTokList (.var i :: rem)))) (encTokList (toSkelToks arg)) =
      pairWord (encImpStk stk) (pairWord (encTokList (.var i :: revAcc)) (encTokList rem)) := by
  rw [substImpStepW_act_head, take4W_encTok]
  simp only [SkelTok.tag,
    show (encTag4 0 == encTag4 1 || encTag4 0 == encTag4 2 || encTag4 0 == encTag4 4 ||
      encTag4 0 == encTag4 8 || encTag4 0 == encTag4 9 || encTag4 0 == encTag4 10) = false from rfl,
    show (encTag4 0 == encTag4 0) = true from rfl, Bool.false_eq_true, ↓reduceIte]

private theorem substImpStepW_act_lamImp (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (stk : List SubstImpFrame) (revAcc : List SkelTok) (rem : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.active k impSrc :: stk))
      (pairWord (encTokList revAcc) (encTokList (.lamImp :: rem)))) (encTokList (toSkelToks arg)) =
      pairWord (encImpStk (.active (k + 1) (impSrc.map Nat.succ) :: stk))
        (pairWord (encTokList (.lamImp :: revAcc)) (encTokList rem)) := by
  rw [substImpStepW_act_head, take4W_encTok]
  simp only [SkelTok.tag,
    show (encTag4 3 == encTag4 1 || encTag4 3 == encTag4 2 || encTag4 3 == encTag4 4 ||
      encTag4 3 == encTag4 8 || encTag4 3 == encTag4 9 || encTag4 3 == encTag4 10) = false from rfl,
    show (encTag4 3 == encTag4 0) = false from rfl, show (encTag4 3 == encTag4 3) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]

private theorem substImpStepW_act_appImpSome (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (stk : List SubstImpFrame) (revAcc : List SkelTok) (j : Nat) (rem : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.active k impSrc :: stk))
      (pairWord (encTokList revAcc) (encTokList (.appImpSome j :: rem)))) (encTokList (toSkelToks arg)) =
      if j = k then
        pairWord (encImpStk (.active k impSrc :: .subLin0 :: stk))
          (pairWord (encTokList ((match impSrc with | none => .appImpNone | some d => .appImpSome d) :: revAcc))
            (encTokList rem))
      else
        pairWord (encImpStk (.active k impSrc :: .copy :: stk))
          (pairWord (encTokList (.appImpSome (if j < k then j else j - 1) :: revAcc)) (encTokList rem)) := by
  rw [substImpStepW_act_head, take4W_encTok]
  simp only [SkelTok.tag, SkelTok.payload, encNat_beq_iff,
    show (encTag4 5 == encTag4 1 || encTag4 5 == encTag4 2 || encTag4 5 == encTag4 4 ||
      encTag4 5 == encTag4 8 || encTag4 5 == encTag4 9 || encTag4 5 == encTag4 10) = false from rfl,
    show (encTag4 5 == encTag4 0) = false from rfl, show (encTag4 5 == encTag4 3) = false from rfl,
    show (encTag4 5 == encTag4 5) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  by_cases hjk : j = k
  · simp only [hjk, decide_true, ↓reduceIte]; cases impSrc <;> rfl
  · simp only [hjk, decide_false, Bool.false_eq_true, ↓reduceIte, ltNatW_encNat]
    by_cases hlt : j < k
    · simp only [hlt, decide_true, ↓reduceIte, encTokList_cons_eq, encTok, SkelTok.tag, SkelTok.payload]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show ([true] : Word) = encNat 1 from rfl, subNatW_encNat]
      simp only [encTokList_cons_eq, encTok, SkelTok.tag, SkelTok.payload]

private theorem substImpStepW_act_argInl (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (stk : List SubstImpFrame) (revAcc : List SkelTok) (j : Nat) (rem : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.active k impSrc :: stk))
      (pairWord (encTokList revAcc) (encTokList (.argInl j :: rem)))) (encTokList (toSkelToks arg)) =
      if j = k then
        pairWord (encImpStk stk)
          (pairWord (encTokList (match impSrc with | none => revAcc | some d => .argInl d :: revAcc))
            (encTokList rem))
      else
        pairWord (encImpStk stk)
          (pairWord (encTokList (.argInl (if j < k then j else j - 1) :: revAcc)) (encTokList rem)) := by
  rw [substImpStepW_act_head, take4W_encTok]
  simp only [SkelTok.tag, SkelTok.payload, encNat_beq_iff,
    show (encTag4 7 == encTag4 1 || encTag4 7 == encTag4 2 || encTag4 7 == encTag4 4 ||
      encTag4 7 == encTag4 8 || encTag4 7 == encTag4 9 || encTag4 7 == encTag4 10) = false from rfl,
    show (encTag4 7 == encTag4 0) = false from rfl, show (encTag4 7 == encTag4 3) = false from rfl,
    show (encTag4 7 == encTag4 5) = false from rfl, show (encTag4 7 == encTag4 7) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hjk : j = k
  · simp only [hjk, decide_true, ↓reduceIte]; cases impSrc <;> rfl
  · simp only [hjk, decide_false, Bool.false_eq_true, ↓reduceIte, ltNatW_encNat]
    by_cases hlt : j < k
    · simp only [hlt, decide_true, ↓reduceIte, encTokList_cons_eq, encTok, SkelTok.tag, SkelTok.payload]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show ([true] : Word) = encNat 1 from rfl, subNatW_encNat]
      simp only [encTokList_cons_eq, encTok, SkelTok.tag, SkelTok.payload]

private theorem substImpStepW_act_para (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
    (stk : List SubstImpFrame) (revAcc : List SkelTok) (n : Nat) (rem : List SkelTok) :
    substImpStepW (pairWord (encImpStk (.active k impSrc :: stk))
      (pairWord (encTokList revAcc) (encTokList (.para n :: rem)))) (encTokList (toSkelToks arg)) =
      (let pb := paraImpBodyW (pairWord (encSubstImpFrame (.active k impSrc))
        (pairWord (encTokList (.para n :: rem)) (encTokList (toSkelToks arg))))
       let stkNew := pushCopiesW (encNat n) (encSubstImpFrame (.active k impSrc))
         (pairWord (pairWord [true, true] (sndWord pb)) (encImpStk stk))
       pairWord stkNew (pairWord (pairWord (encTag4 6 ++ fstWord pb) (encTokList revAcc)) (encTokList rem))) := by
  rw [substImpStepW_act_head, take4W_encTok]
  simp only [SkelTok.tag, SkelTok.payload,
    show (encTag4 6 == encTag4 1 || encTag4 6 == encTag4 2 || encTag4 6 == encTag4 4 ||
      encTag4 6 == encTag4 8 || encTag4 6 == encTag4 9 || encTag4 6 == encTag4 10) = false from rfl,
    show (encTag4 6 == encTag4 0) = false from rfl, show (encTag4 6 == encTag4 3) = false from rfl,
    show (encTag4 6 == encTag4 5) = false from rfl, show (encTag4 6 == encTag4 7) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]

private theorem substImpTokW_enc_all :
    (∀ (s : DLALSkel) (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
        (stk : List SubstImpFrame) (revAcc suf : List SkelTok),
      Nat.iterate (fun a => substImpStepW a (encTokList (toSkelToks arg))) (substImpSteps s)
        (pairWord (encImpStk (.active k impSrc :: stk))
          (pairWord (encTokList revAcc) (encTokList (toSkelToks s ++ suf)))) =
        pairWord (encImpStk stk)
          (pairWord (encTokList ((toSkelToks (substImpSkel k impSrc arg s)).reverse ++ revAcc)) (encTokList suf))) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (k : Nat) (impSrc : Option Nat) (arg : DLALSkel)
        (stk : List SubstImpFrame) (revAcc suf : List SkelTok),
      Nat.iterate (fun a => substImpStepW a (encTokList (toSkelToks arg))) (substImpSteps.substImpStepsArgs as)
        (pairWord (encImpStk (List.replicate as.length (.active k impSrc : SubstImpFrame) ++ stk))
          (pairWord (encTokList revAcc) (encTokList (toSkelToksArgs as ++ suf)))) =
        pairWord (encImpStk stk)
          (pairWord (encTokList ((toSkelToksArgs (substImpParaSkel k impSrc arg as).1).reverse ++ revAcc))
            (encTokList suf))) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k impSrc arg stk revAcc suf
    simp only [substImpSteps, Function.iterate_one, toSkelToks, List.singleton_append, substImpSkel]
    exact substImpStepW_act_var k impSrc arg stk revAcc i suf
  · intro b ih k impSrc arg stk revAcc suf
    simp only [substImpSteps, toSkelToks, List.cons_append, substImpSkel, Nat.add_comm 1 (substImpSteps b),
      Function.iterate_add_apply, Function.iterate_one]
    rw [substImpStepW_act_pass _ _ _ _ _ _ _ (Or.inl rfl), ih]; simp [List.reverse_cons, List.append_assoc]
  · intro f a ihf iha k impSrc arg stk revAcc suf
    simp only [substImpSteps, toSkelToks, List.cons_append, substImpSkel]
    rw [Nat.add_assoc 1 (substImpSteps f), Nat.add_comm 1 _, Function.iterate_add_apply, Function.iterate_one,
      substImpStepW_act_pass _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)), List.append_assoc (toSkelToks f),
      Nat.add_comm (substImpSteps f), Function.iterate_add_apply, ihf, iha]
    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
  · intro b ih k impSrc arg stk revAcc suf
    simp only [substImpSteps, toSkelToks, List.cons_append, substImpSkel, Nat.add_comm 1 (substImpSteps b),
      Function.iterate_add_apply, Function.iterate_one]
    rw [substImpStepW_act_lamImp, ih]; simp [List.reverse_cons, List.append_assoc]
  · intro f src a ihf _ k impSrc arg stk revAcc suf
    have hsteps : substImpSteps (.appImp f src a) = 1 + (substImpSteps f + 1) := by
      cases src <;> simp [substImpSteps, Nat.add_assoc]
    rw [hsteps, Nat.add_comm 1, Function.iterate_add_apply, Function.iterate_one,
      Nat.add_comm (substImpSteps f) 1, Function.iterate_add_apply, Function.iterate_one]
    cases src with
    | none =>
        simp only [toSkelToks, List.cons_append, substImpSkel]
        rw [substImpStepW_act_pass _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))),
          List.append_assoc (toSkelToks f), ihf, substImpStepW_copy]
        simp [List.reverse_cons, List.reverse_append, List.append_assoc]
    | some j =>
        simp only [toSkelToks, List.cons_append, substImpSkel]
        rw [substImpStepW_act_appImpSome, List.append_assoc (toSkelToks f)]
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte, ihf, substImpStepW_subLin0]
          cases impSrc <;> simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
        · simp only [hjk, ↓reduceIte, ihf, substImpStepW_copy]
          simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
  · intro args b ihas _ k impSrc arg stk revAcc suf
    have hsteps : substImpSteps (.para args b) = 1 + (substImpSteps.substImpStepsArgs args + 1) := by
      simp [substImpSteps, Nat.add_assoc]
    rw [hsteps, Nat.add_comm 1, Function.iterate_add_apply, Function.iterate_one,
      Nat.add_comm (substImpSteps.substImpStepsArgs args) 1, Function.iterate_add_apply, Function.iterate_one]
    let res := substImpParaSkel k impSrc arg args
    let b' := toSkelToks (substLinSkel res.2 b)
    have hpb := paraImpBodyW_enc k impSrc arg args b suf
    dsimp only at hpb
    rw [show toSkelToks (.para args b) ++ suf = .para args.length :: (toSkelToksArgs args ++ (toSkelToks b ++ suf))
      from by simp [toSkelToks, List.append_assoc]]
    rw [substImpStepW_act_para, show .para args.length :: (toSkelToksArgs args ++ (toSkelToks b ++ suf)) =
      toSkelToks (.para args b) ++ suf from by simp [toSkelToks, List.append_assoc], hpb]
    dsimp only
    rw [fstWord_pairWord, sndWord_pairWord]
    rw [show pushCopiesW (encNat args.length) (encSubstImpFrame (.active k impSrc))
        (pairWord (pairWord [true, true] (encTokList b')) (encImpStk stk)) =
        encImpStk (List.replicate args.length (.active k impSrc : SubstImpFrame) ++ .replace b' :: stk) from by
      change pushCopiesW (encNat args.length) (encSubstImpFrame (.active k impSrc))
          (encWordList ((.replace b' :: stk).map encSubstImpFrame)) = _
      rw [pushCopiesW_encWordList, encImpStk, List.map_append, List.map_replicate]]
    rw [show pairWord (encTag4 6 ++ encNat (survCount k impSrc args)) (encTokList revAcc) =
        encTokList (.para (survCount k impSrc args) :: revAcc) from rfl, ihas, substImpStepW_replace]
    simp only [substImpSkel, toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc,
      List.singleton_append, (substImpParaSkel_spec k impSrc arg args).1, res, b']
  · intro b ih k impSrc arg stk revAcc suf
    simp only [substImpSteps, toSkelToks, List.cons_append, substImpSkel, Nat.add_comm 1 (substImpSteps b),
      Function.iterate_add_apply, Function.iterate_one]
    rw [substImpStepW_act_pass _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ih]
    simp [List.reverse_cons, List.append_assoc]
  · intro f ih k impSrc arg stk revAcc suf
    simp only [substImpSteps, toSkelToks, List.cons_append, substImpSkel, Nat.add_comm 1 (substImpSteps f),
      Function.iterate_add_apply, Function.iterate_one]
    rw [substImpStepW_act_pass _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), ih]
    simp [List.reverse_cons, List.append_assoc]
  · intro k impSrc arg stk revAcc suf; rfl
  · intro j as ihas k impSrc arg stk revAcc suf
    simp only [substImpSteps.substImpStepsArgs, toSkelToksArgs, List.cons_append, List.length_cons,
      List.replicate_succ]
    rw [Nat.add_comm 1 (substImpSteps.substImpStepsArgs as), Function.iterate_add_apply, Function.iterate_one,
      encImpStk_cons]; dsimp only [encSubstImpFrame]; rw [← encSubstImpFrame.eq_1, ← encImpStk_cons,
      substImpStepW_act_argInl]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, ihas]
      cases impSrc <;> simp [substImpParaSkel, toSkelTokArg]
    · simp only [hjk, ↓reduceIte, ihas]
      simp [substImpParaSkel, toSkelTokArg, hjk]
  · intro u as ihu ihas k impSrc arg stk revAcc suf
    simp only [substImpSteps.substImpStepsArgs, toSkelToksArgs, List.cons_append, List.length_cons,
      List.replicate_succ, Nat.add_assoc 1 (substImpSteps u)]
    rw [Nat.add_comm 1 (substImpSteps u + substImpSteps.substImpStepsArgs as), Function.iterate_add_apply,
      Function.iterate_one, encImpStk_cons]; dsimp only [encSubstImpFrame]; rw [← encSubstImpFrame.eq_1,
      ← encImpStk_cons, substImpStepW_act_pass _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      List.append_assoc (toSkelToks u), Nat.add_comm (substImpSteps u), Function.iterate_add_apply, ihu, ihas]
    simp [substImpParaSkel, toSkelTokArg]

/-- `substImpTokW` realizes `substImpSkel` on encoded terms. -/
theorem substImpTokW_enc (k : Nat) (impSrc : Option Nat) (arg body : DLALSkel) :
    substImpTokW (encNat k) (encOptNat impSrc) (encTokList (toSkelToks arg)) (encTokList (toSkelToks body)) =
      encTokList (toSkelToks (substImpSkel k impSrc arg body)) := by
  have hall := substImpTokW_enc_all.1 body k impSrc arg [] [] []
  have hnilStk : encImpStk [] = [] := rfl
  simp only [List.append_nil, hnilStk] at hall
  have hge1 := substImpSteps_le_length_all.1 body
  have hge2 : (toSkelToks body).length ≤ (encTokList (toSkelToks body)).length := by
    simpa only [encTokList, List.length_map] using encWordList_length_ge ((toSkelToks body).map encTok)
  have hsplit : (encTokList (toSkelToks body)).length =
      ((encTokList (toSkelToks body)).length - substImpSteps body) + substImpSteps body := by omega
  unfold substImpTokW
  change revListW (fstWord (sndWord (Nat.iterate (fun a => substImpStepW a (encTokList (toSkelToks arg)))
    (encTokList (toSkelToks body)).length
    (pairWord (encImpStk [.active k impSrc]) (pairWord (encTokList []) (encTokList (toSkelToks body))))))) = _
  rw [hsplit, Function.iterate_add_apply, hall, show encTokList [] = [] from rfl, substImpStepW_stop]
  sdec [encTokList, revListW_encWordList, ← List.map_reverse, List.reverse_reverse]

/-- `substImp0TokW` combinator in `CorePolyTimeFn`. -/
theorem core_substImp0TokW {fsrc farg fbody : Word → Word}
    (hsrc : CorePolyTimeFn fsrc) (harg : CorePolyTimeFn farg) (hbody : CorePolyTimeFn fbody) :
    CorePolyTimeFn (fun x => substImp0TokW (fsrc x) (farg x) (fbody x)) :=
  (core_substImpTokW (core_const []) hsrc harg hbody).of_eq fun _ => rfl

/-- `substImp0TokW` realizes `substImp0Skel` on encoded terms. -/
theorem substImp0TokW_enc (impSrc : Option Nat) (arg body : DLALSkel) :
    substImp0TokW (encOptNat impSrc) (encTokList (toSkelToks arg)) (encTokList (toSkelToks body)) =
      encTokList (toSkelToks (substImp0Skel impSrc arg body)) := by
  simpa only [substImp0TokW, substImp0Skel, encNat, List.replicate_zero] using substImpTokW_enc 0 impSrc arg body

/-! ## Section 2: Polynomial-Time Input Term Initializer (`encInitTermDLALW`) -/

private theorem encTok_length_imp (tk : SkelTok) : (encTok tk).length = 4 + tk.payload := by
  have h4 : (encTag4 tk.tag).length = 4 := by
    match tk.tag with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => rfl
  simp only [encTok, encNat, List.length_append, h4, List.length_replicate]

private def wordInitStepW (acc : Word) : Word :=
  let rem := fstWord acc
  let revArgs := fstWord (sndWord acc)
  let idx := fstWord (sndWord (sndWord acc))
  let revChain := sndWord (sndWord (sndWord acc))
  if rem.isEmpty then acc
  else
    let argTok := if rem.headD false then encTag4 7 else encTag4 7 ++ [true]
    pairWord rem.tail (pairWord (pairWord argTok revArgs)
      (pairWord (true :: idx) (pairWord (encTag4 0 ++ idx) (pairWord (encTag4 2) revChain))))

private def wordInitLoopW (w : Word) : Word :=
  Nat.iterate wordInitStepW w.length (pairWord w (pairWord [] (pairWord [true] [])))

private theorem core_wordInitLoopW : CorePolyTimeFn wordInitLoopW := by
  have hacc := core_fst
  have hrm := core_fst_of hacc
  have hra := core_fst_of (core_snd_of hacc)
  have hidx := core_fst_of (core_snd_of (core_snd_of hacc))
  have hrc := core_snd_of (core_snd_of (core_snd_of hacc))
  have harg := core_iteBool (core_headD_bit hrm) (core_const (encTag4 7)) (core_const (encTag4 7 ++ [true]))
  have hstep : CorePolyTimeFn (fun p => wordInitStepW (fstWord p)) :=
    (core_iteBool (core_isNil_of hrm) hacc
      (core_pair (core_tailW_of hrm)
        (core_pair (core_pair harg hra)
          (core_pair (core_consBit_of hidx true)
            (core_pair (core_append (core_const (encTag4 0)) hidx)
              (core_pair (core_const (encTag4 2)) hrc)))))).of_eq fun _ => rfl
  exact core_iter_env (step := fun a _ => wordInitStepW a) core_id
    (core_pair core_id (core_pair (core_const []) (core_pair (core_const [true]) (core_const []))))
    hstep
    (fun u acc => ∃ rm ra idx rc, acc = pairWord rm (pairWord ra (pairWord idx rc)) ∧
      rm.length + (idx.length - 1) = u.length ∧ 1 ≤ idx.length ∧
      ra.length ≤ 13 * (idx.length - 1) ∧
      rc.length ≤ (idx.length - 1) * (2 * u.length + 22))
    60 2
    (fun u => ⟨u, [], [true], [], rfl, by simp, Nat.le_refl _, by simp, by simp⟩)
    (fun u acc ⟨rm, ra, idx, rc, hacc, hsum, hidx1, hra_le, hrc_le⟩ => by
      subst hacc
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hu_sq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hn
      have hmul : (idx.length - 1) * (2 * u.length + 22) ≤ 22 * (u.length + 1) ^ 2 := by
        have h1 : idx.length - 1 ≤ u.length + 1 := by omega
        have h2 : 2 * u.length + 22 ≤ 22 * (u.length + 1) := by omega
        have hmul' := Nat.mul_le_mul h1 h2
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul'
        exact hmul'
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, pairWord_length]; omega
      · unfold wordInitStepW; cases rm with
        | nil => exact ⟨[], ra, idx, rc, by sdec, hsum, hidx1, hra_le, hrc_le⟩
        | cons b bs =>
            have h4 : (encTag4 0).length = 4 := rfl; have h2 : (encTag4 2).length = 4 := rfl
            have h7a : (encTag4 7).length = 4 := rfl; have h7b : (encTag4 7 ++ [true]).length = 5 := rfl
            sdec
            refine ⟨bs, _, true :: idx, _, rfl,
              by simp only [List.length_cons] at hsum ⊢; omega, by simp, ?_, ?_⟩
            · cases b <;> rw [pairWord_length] <;>
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, h7a, h7b] <;> omega
            · have hidx_succ : idx.length = (idx.length - 1) + 1 := by omega
              have hmul' := Nat.mul_le_mul_right (2 * u.length + 22) (Nat.le_of_eq hidx_succ.symm)
              rw [Nat.add_mul, Nat.one_mul] at hmul'
              rw [pairWord_length, pairWord_length, List.length_append, h4, h2]
              simp only [List.length_cons, Nat.add_sub_cancel] at hsum hrc_le ⊢
              omega)

/-- Encode the closed initial application `.appImp P none (encodeDLALWord w)` directly as a token stream. -/
def encInitTermDLALW (P : DLALTerm) (w : Word) : Word :=
  let res := wordInitLoopW w
  let revArgs := fstWord (sndWord res)
  let wLen := (fstWord (sndWord (sndWord res))).tail
  let revChain := sndWord (sndWord (sndWord res))
  let argsToks := revListW revArgs
  let chainToks := revAppendW revChain (pairWord (encTag4 0) [])
  let body := appendListW argsToks (pairWord (encTag4 1) chainToks)
  let wordToks := pairWord (encTag4 9) (pairWord (encTag4 3) (pairWord (encTag4 3)
    (pairWord (encTag4 6 ++ wLen) body)))
  pairWord (encTag4 4) (appendListW (encTokList (toSkelToks (eraseTy P))) wordToks)

/-- `encInitTermDLALW P` is in `CorePolyTimeFn` for every fixed `P`. -/
theorem core_encInitTermDLALW (P : DLALTerm) :
    CorePolyTimeFn (encInitTermDLALW P) := by
  have hres := core_wordInitLoopW
  have hra := core_fst_of (core_snd_of hres)
  have hwlen := core_tailW_of (core_fst_of (core_snd_of (core_snd_of hres)))
  have hrc := core_snd_of (core_snd_of (core_snd_of hres))
  have hbody := core_appendList (core_revList hra)
    (core_pair (core_const (encTag4 1)) (core_revAppend hrc (core_const (pairWord (encTag4 0) []))))
  have hword := core_pair (core_const (encTag4 9)) (core_pair (core_const (encTag4 3))
    (core_pair (core_const (encTag4 3)) (core_pair (core_append (core_const (encTag4 6)) hwlen) hbody)))
  exact (core_pair (core_const (encTag4 4))
    (core_appendList (core_const (encTokList (toSkelToks (eraseTy P)))) hword)).of_eq fun _ => rfl

/-- `encInitTermDLALW P w` realizes `toSkelToks (eraseTy (.appImp P none (encodeDLALWord w)))`. -/
theorem encInitTermDLALW_enc (P : DLALTerm) (w : Word) :
    encInitTermDLALW P w = encTokList (toSkelToks (eraseTy (.appImp P none (encodeDLALWord w)))) := by
  have hloop : ∀ (xs : Word) (i : Nat) (revArgs revChain : List SkelTok) (n : Nat),
      xs.length ≤ n →
      ∃ rc : List SkelTok,
        Nat.iterate wordInitStepW n (pairWord xs (pairWord (encTokList revArgs)
          (pairWord (encNat (i + 1)) (encTokList revChain)))) =
          pairWord [] (pairWord
            (encTokList ((xs.map (fun b => if b then SkelTok.argInl 0 else .argInl 1)).reverse ++ revArgs))
            (pairWord (encNat (i + xs.length + 1)) (encTokList rc))) ∧
        revAppendW (encTokList rc) (encTokList [.var 0]) =
          encTokList (revChain.reverse ++ toSkelToks (eraseTy (buildWordChainDLAL i xs.length))) := by
    intro xs; induction xs with
    | nil =>
        intro i revArgs revChain n _
        have hidle : ∀ m, Nat.iterate wordInitStepW m (pairWord [] (pairWord (encTokList revArgs)
            (pairWord (encNat (i + 1)) (encTokList revChain)))) =
            pairWord [] (pairWord (encTokList revArgs)
              (pairWord (encNat (i + 1)) (encTokList revChain))) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply]; simpa only [wordInitStepW, fstWord_pairWord,
              List.isEmpty_nil, ↓reduceIte] using ih
        refine ⟨revChain, ?_, ?_⟩
        · simpa only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] using hidle n
        · rw [revAppendW_encTokList]; rfl
    | cons b bs ih =>
        intro i revArgs revChain n hn; cases n with
        | zero => simp at hn
        | succ n' =>
            rw [Function.iterate_succ_apply]
            let argTk := if b then SkelTok.argInl 0 else .argInl 1
            have harg_eq : (if b then encTag4 7 else encTag4 7 ++ [true]) = encTok argTk := by cases b <;> rfl
            have hvar_eq : encTag4 0 ++ encNat (i + 1) = encTok (.var (i + 1)) := by
              simp [encTok, SkelTok.tag, SkelTok.payload]
            have h2_eq : encTag4 2 = encTok .appLin := rfl
            have hstep : wordInitStepW (pairWord (b :: bs) (pairWord (encTokList revArgs)
                (pairWord (encNat (i + 1)) (encTokList revChain)))) =
                pairWord bs (pairWord (encTokList (argTk :: revArgs))
                  (pairWord (encNat (i + 1 + 1)) (encTokList (.var (i + 1) :: .appLin :: revChain)))) := by
              sdec [wordInitStepW, harg_eq, hvar_eq, h2_eq, encTokList_cons_eq, encNat, List.replicate_succ]
              cases b <;> rfl
            obtain ⟨rc, hres, hrev⟩ := ih (i + 1) (argTk :: revArgs) (.var (i + 1) :: .appLin :: revChain) n'
              (by simp at hn; omega)
            refine ⟨rc, ?_, ?_⟩
            · rw [hstep, hres]
              have hlen_eq : i + 1 + bs.length + 1 = i + (bs.length + 1) + 1 := by omega
              dsimp only [argTk]
              simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
                List.length_cons, hlen_eq]
            · rw [hrev]
              simp only [List.length_cons, buildWordChainDLAL, eraseTy, toSkelToks,
                List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨rc, hres, hrev⟩ := hloop w 0 [] [] w.length (Nat.le_refl _)
  have h0 : ([] : Word) = encTokList [] := rfl
  have h1 : ([true] : Word) = encNat (0 + 1) := rfl
  have h2 : pairWord (encTag4 0) [] = encTokList [.var 0] := rfl
  have hargs_eq : toSkelToksArgs (eraseTyArgs (w.map fun b => if b then Sum.inl 0 else Sum.inl 1)) =
      w.map fun b => if b then SkelTok.argInl 0 else .argInl 1 := by
    have hgo : ∀ xs : Word, toSkelToksArgs (eraseTyArgs (xs.map fun b => if b then Sum.inl 0 else Sum.inl 1)) =
        xs.map fun b => if b then SkelTok.argInl 0 else .argInl 1 := by
      intro xs; induction xs with
      | nil => rfl
      | cons b _ ih =>
          cases b
          · change .argInl 1 :: toSkelToksArgs _ = .argInl 1 :: _; rw [ih]
          · change .argInl 0 :: toSkelToksArgs _ = .argInl 0 :: _; rw [ih]
    exact hgo w
  have hres' : Nat.iterate wordInitStepW w.length (pairWord w (pairWord [] (pairWord [true] []))) =
      pairWord [] (pairWord
        (encTokList ((w.map (fun b => if b then SkelTok.argInl 0 else .argInl 1)).reverse ++ []))
        (pairWord (encNat (0 + w.length + 1)) (encTokList rc))) := by simpa only [← h0, ← h1] using hres
  have hrevL : revListW (encTokList ((w.map fun b => if b then SkelTok.argInl 0 else .argInl 1).reverse ++ [])) =
      encTokList (toSkelToksArgs (eraseTyArgs (w.map fun b => if b then Sum.inl 0 else Sum.inl 1))) := by
    simp only [revListW, List.append_nil]
    rw [show ([] : Word) = encTokList [] from rfl, revAppendW_encTokList, List.reverse_reverse,
      List.append_nil, hargs_eq]
  have htail : (encNat (0 + w.length + 1)).tail = encNat w.length := by simp [encNat, List.replicate_succ]
  unfold encInitTermDLALW wordInitLoopW
  rw [hres']; dsimp only; simp only [fstWord_pairWord, sndWord_pairWord]
  rw [hrevL, htail, h2, hrev, List.reverse_nil, List.nil_append]
  have hvar6 : encTag4 6 ++ encNat w.length = encTok (.para w.length) := by simp [encTok, SkelTok.tag, SkelTok.payload]
  have hpara_len : (eraseTyArgs (w.map fun b => if b then Sum.inl 0 else Sum.inl 1)).length = w.length := by
    rw [eraseTyArgs_length, List.length_map]
  rw [show encTag4 1 = encTok .lamLin from rfl, ← encTokList_cons_eq, appendListW_encTokList, hvar6,
    ← encTokList_cons_eq, show encTag4 3 = encTok .lamImp from rfl, ← encTokList_cons_eq, ← encTokList_cons_eq,
    show encTag4 9 = encTok .tLam from rfl, ← encTokList_cons_eq]
  have hword_eq : encTokList (.tLam :: .lamImp :: .lamImp :: .para w.length ::
      (toSkelToksArgs (eraseTyArgs (w.map fun b => if b then Sum.inl 0 else Sum.inl 1)) ++
        .lamLin :: toSkelToks (eraseTy (buildWordChainDLAL 0 w.length)))) =
      encTokList (toSkelToks (eraseTy (encodeDLALWord w))) := by
    simp only [encodeDLALWord, eraseTy, toSkelToks, hpara_len]
  rw [hword_eq, appendListW_encTokList,
    show encTag4 4 = encTok .appImpNone from rfl, ← encTokList_cons_eq]; rfl

end PNP.DualLightAffineLogic
