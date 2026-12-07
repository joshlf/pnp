/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LightLinearLogicSound

/-!
# Soundness Step & Stratified Normalizer of `LLL2` (`LLL2 → FP`, Part 2)

This module proves `contractHead0TokW_enc` and constructs the `CorePolyTimeFn` word-level
depth-`0` single-step reducer (`step0TokW`), depth-`1` modal-box mapper (`mapDepth1BoxesTokCapW`),
capped depth-`0` normalizer (`normDepth0TokCapW`), and stratified depth-`d` normalizer
(`normAtDepthTokCapW d`) realizing `normAtDepthOf` under polynomial bit-length caps (building on
Girard 1998, Asperti–Roversi 2002, Olivier Laurent's Coq `Yalla` style, and Yves Lafont 2004).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LightLinearLogic

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Exactness of `contractHead0TokW` -/

private def activePairTag (g0 g1 : Nat) : Bool :=
  (g0 == 2 && (g1 == 1 || g1 == 15 || g1 == 16)) ||
  (g0 == 4 && (g1 == 3 || g1 == 15 || g1 == 16)) ||
  (g0 == 6 && (g1 == 5 || g1 == 15 || g1 == 16)) ||
  (g0 == 9 && (g1 == 7 || g1 == 8 || g1 == 15 || g1 == 16)) ||
  (g0 == 11 && (g1 == 10 || g1 == 15 || g1 == 16)) ||
  (g0 == 13 && (g1 == 12 || g1 == 13)) ||
  ((g0 == 15 || g0 == 16) && (g1 == 12 || g1 == 13 || g1 == 15 || g1 == 16)) ||
  g0 == 14

private theorem toToks_head_eq (t : LLLTerm) : ∃ hd rs, toToks t = hd :: rs := by
  cases t with
  | var i => exact ⟨.var i, [], rfl⟩
  | unitVal => exact ⟨.unitVal, [], rfl⟩
  | letUnit s b => exact ⟨.letUnit, toToks s ++ toToks b, rfl⟩
  | lam _ b => exact ⟨.lam, toToks b, rfl⟩
  | app f a => exact ⟨.app, toToks f ++ toToks a, rfl⟩
  | pair a b => exact ⟨.pair, toToks a ++ toToks b, rfl⟩
  | letPair s b => exact ⟨.letPair, toToks s ++ toToks b, rfl⟩
  | inl _ v => exact ⟨.inl, toToks v, rfl⟩
  | inr _ v => exact ⟨.inr, toToks v, rfl⟩
  | caseSum env s u1 u2 => exact ⟨.caseSum env.length, toToks s ++ toToksList env ++ toToks u1 ++ toToks u2, rfl⟩
  | tLam b => exact ⟨.tLam, toToks b, rfl⟩
  | tApp f _ => exact ⟨.tApp, toToks f, rfl⟩
  | lightProm arg? b =>
      cases arg? with
      | none => exact ⟨.lightProm0, toToks b, rfl⟩
      | some s => exact ⟨.lightProm1, toToks s ++ toToks b, rfl⟩
  | paraProm args b => exact ⟨.paraProm args.length, toToksList args ++ toToks b, rfl⟩
  | weakenBang s b => exact ⟨.weakenBang, toToks s ++ toToks b, rfl⟩
  | contractBang s b => exact ⟨.contractBang, toToks s ++ toToks b, rfl⟩

private def headTagOf : LLLTerm → Nat
  | .var _ => 0 | .unitVal => 1 | .letUnit _ _ => 2
  | .lam _ _ => 3 | .app _ _ => 4 | .pair _ _ => 5
  | .letPair _ _ => 6 | .inl _ _ => 7 | .inr _ _ => 8
  | .caseSum _ _ _ _ => 9 | .tLam _ => 10 | .tApp _ _ => 11
  | .lightProm none _ => 12 | .lightProm (some _) _ => 13
  | .paraProm _ _ => 14 | .weakenBang _ _ => 15
  | .contractBang _ _ => 16

private theorem toToks_head_tag_eq (t : LLLTerm) :
    ∃ hd rs, toToks t = hd :: rs ∧ hd.tag = headTagOf t := by
  rcases toToks_head_eq t with ⟨hd, rs, hrs⟩
  refine ⟨hd, rs, hrs, ?_⟩
  cases t with
  | lightProm arg? _ => cases arg? <;> simp [toToks] at hrs <;> obtain ⟨rfl, _⟩ := hrs <;> rfl
  | var _ | unitVal | letUnit _ _ | lam _ _ | app _ _ | pair _ _ | letPair _ _
  | inl _ _ | inr _ _ | caseSum _ _ _ _ | tLam _ | tApp _ _ | paraProm _ _
  | weakenBang _ _ | contractBang _ _ =>
      simp [toToks] at hrs; obtain ⟨rfl, _⟩ := hrs; rfl

private theorem encTag5_beq_nat {a b : Nat} (ha : a ≤ 16) (hb : b ≤ 16) :
    (encTag5 a == encTag5 b) = (a == b) := by
  rw [encTag5_beq_decide ha hb]
  by_cases h : a = b
  · subst h; simp
  · simp [h, beq_false_of_ne h]

private theorem contractHead0_mismatch_pair (hasA hasB : Bool) (tk0 tk1 : LLLTok) (rest : List LLLTok)
    (hbad : activePairTag tk0.tag tk1.tag = false) :
    contractHead0TokW hasA hasB (encTokList (tk0 :: tk1 :: rest)) = [] := by
  have ht0 := lllTok_tag_le tk0
  have ht1 := lllTok_tag_le tk1
  have hne_rem : (pairWord (encTok tk0) (pairWord (encTok tk1) (encWordList (rest.map encTok)))).isEmpty = false :=
    pairWord_isEmpty_eq_false _ _
  have hne_tail : (pairWord (encTok tk1) (encWordList (rest.map encTok))).isEmpty = false :=
    pairWord_isEmpty_eq_false _ _
  have hne14 : tk0.tag ≠ 14 := fun h => by simp [activePairTag, h] at hbad
  have hb14 : (encTag5 tk0.tag == encTag5 14) = false := encTag5_beq_false ht0 (by decide) hne14
  have hne_if : ∀ {g : Nat} (k : Nat), g ≤ 16 → k ≤ 16 →
      (g = k → activePairTag tk0.tag tk1.tag = true) → (g == k) = false := by
    intro g k _ _ himp
    by_cases h : g = k
    · have := himp h; rw [this] at hbad; cases hbad
    · exact beq_false_of_ne h
  have hpb_nil : contractPhaseBW hasB (encTok tk0) (encTok tk1) (encTag5 tk0.tag) (encTag5 tk1.tag)
      (encTokList rest) = [] := by
    unfold contractPhaseBW
    simp (discharger := first | exact ht0 | exact ht1 | decide) only [encTag5_beq_nat]
    by_cases e13 : tk0.tag = 13
    · have c12 := hne_if 12 ht1 (by decide) fun h => by simp [activePairTag, e13, h]
      have c13 := hne_if 13 ht1 (by decide) fun h => by simp [activePairTag, e13, h]
      simp [e13, c12, c13]
    · by_cases e15 : tk0.tag = 15
      · have k12 := hne_if 12 ht1 (by decide) fun h => by simp [activePairTag, e15, h]
        have k13 := hne_if 13 ht1 (by decide) fun h => by simp [activePairTag, e15, h]
        have k15 := hne_if 15 ht1 (by decide) fun h => by simp [activePairTag, e15, h]
        have k16 := hne_if 16 ht1 (by decide) fun h => by simp [activePairTag, e15, h]
        simp [e13, e15, k12, k13, k15, k16]
      · by_cases e16 : tk0.tag = 16
        · have k12 := hne_if 12 ht1 (by decide) fun h => by simp [activePairTag, e16, h]
          have k13 := hne_if 13 ht1 (by decide) fun h => by simp [activePairTag, e16, h]
          have k15 := hne_if 15 ht1 (by decide) fun h => by simp [activePairTag, e16, h]
          have k16 := hne_if 16 ht1 (by decide) fun h => by simp [activePairTag, e16, h]
          simp [e13, e15, e16, k12, k13, k15, k16]
        · simp [e13, e15, e16]
  have hpa1_nil : contractUnitAppPairW (encTok tk0) (encTok tk1) (encTag5 tk0.tag) (encTag5 tk1.tag)
      (encTokList rest) = [] := by
    unfold contractUnitAppPairW
    simp (discharger := first | exact ht0 | exact ht1 | decide) only [encTag5_beq_nat]
    by_cases e2 : tk0.tag = 2
    · have k1 := hne_if 1 ht1 (by decide) fun h => by simp [activePairTag, e2, h]
      have k15 := hne_if 15 ht1 (by decide) fun h => by simp [activePairTag, e2, h]
      have k16 := hne_if 16 ht1 (by decide) fun h => by simp [activePairTag, e2, h]
      simp [e2, k1, k15, k16]
    · by_cases e4 : tk0.tag = 4
      · have k3 := hne_if 3 ht1 (by decide) fun h => by simp [activePairTag, e4, h]
        have k15 := hne_if 15 ht1 (by decide) fun h => by simp [activePairTag, e4, h]
        have k16 := hne_if 16 ht1 (by decide) fun h => by simp [activePairTag, e4, h]
        simp [e2, e4, k3, k15, k16]
      · by_cases e6 : tk0.tag = 6
        · have k5 := hne_if 5 ht1 (by decide) fun h => by simp [activePairTag, e6, h]
          have k15 := hne_if 15 ht1 (by decide) fun h => by simp [activePairTag, e6, h]
          have k16 := hne_if 16 ht1 (by decide) fun h => by simp [activePairTag, e6, h]
          simp [e2, e4, e6, k5, k15, k16]
        · simp [e2, e4, e6]
  have hpa2_nil : contractCaseTAppW (encTok tk0) (encTok tk1) (encTag5 tk0.tag) (encTag5 tk1.tag)
      (encTokList rest) = [] := by
    unfold contractCaseTAppW
    simp (discharger := first | exact ht0 | exact ht1 | decide) only [encTag5_beq_nat]
    by_cases e9 : tk0.tag = 9
    · have k7 := hne_if 7 ht1 (by decide) fun h => by simp [activePairTag, e9, h]
      have k8 := hne_if 8 ht1 (by decide) fun h => by simp [activePairTag, e9, h]
      have k15 := hne_if 15 ht1 (by decide) fun h => by simp [activePairTag, e9, h]
      have k16 := hne_if 16 ht1 (by decide) fun h => by simp [activePairTag, e9, h]
      simp [e9, k7, k8, k15, k16]
    · by_cases e11 : tk0.tag = 11
      · have k10 := hne_if 10 ht1 (by decide) fun h => by simp [activePairTag, e11, h]
        have k15 := hne_if 15 ht1 (by decide) fun h => by simp [activePairTag, e11, h]
        have k16 := hne_if 16 ht1 (by decide) fun h => by simp [activePairTag, e11, h]
        simp [e9, e11, k10, k15, k16]
      · simp [e9, e11]
  simp only [contractHead0TokW, encTokList, List.map_cons, encWordList, fstWord_pairWord, sndWord_pairWord,
    hne_rem, hne_tail, Bool.false_eq_true, ↓reduceIte, take5W_encTok, hb14]
  rw [show encWordList (List.map encTok rest) = encTokList rest from rfl, hpb_nil, hpa1_nil, hpa2_nil]
  cases hasA <;> simp

private theorem contractHead0TokW_pair_other_all (hasA hasB : Bool) (tk0 : LLLTok)
    (hother : ∀ g1, activePairTag tk0.tag g1 = false) :
    ∀ ts : List LLLTok, contractHead0TokW hasA hasB (encTokList (tk0 :: ts)) = []
  | [] => by
      have ht0 := lllTok_tag_le tk0
      have h14 : tk0.tag ≠ 14 := fun h => by have := hother 0; simp [activePairTag, h] at this
      have hne14 := encTag5_beq_false ht0 (by decide) h14
      simp [contractHead0TokW, encTokList, encWordList, pairWord_isEmpty_eq_false, take5W_encTok, hne14]
  | tk1 :: rest => contractHead0_mismatch_pair hasA hasB tk0 tk1 rest (hother tk1.tag)

private theorem contractHead0_mismatch_sub (hasA hasB : Bool) (tk0 : LLLTok) (s : LLLTerm)
    (tailSuf : List LLLTok) (hbad : activePairTag tk0.tag (headTagOf s) = false) :
    contractHead0TokW hasA hasB (encTokList (tk0 :: (toToks s ++ tailSuf))) = [] := by
  rcases toToks_head_tag_eq s with ⟨hd, rs, hrs, htg⟩
  rw [hrs, List.cons_append]
  exact contractHead0_mismatch_pair hasA hasB tk0 hd (rs ++ tailSuf) (htg ▸ hbad)

private theorem contractHead0_mismatch_goal (hasA hasB : Bool) (tk0 : LLLTok)
    (u s : LLLTerm) (tailSuf suf : List LLLTok)
    (htoks : toToks u = tk0 :: (toToks s ++ tailSuf))
    (hraw : rawContractRoot0? hasA hasB u = none)
    (hbad : activePairTag tk0.tag (headTagOf s) = false) :
    contractHead0TokW hasA hasB (encTokList (toToks u ++ suf)) =
      encOptWord ((contractHead0Toks hasA hasB (toToks u ++ suf)).map encTokList) := by
  rw [contractHead0Toks_toToks hasA hasB u suf, hraw, htoks, List.cons_append, List.append_assoc]
  exact contractHead0_mismatch_sub hasA hasB tk0 s (tailSuf ++ suf) hbad

private theorem contractHead0_step_eval (hasA hasB : Bool) (tk0 tk1 : LLLTok) (rest : List LLLTok) :
    contractHead0TokW hasA hasB (encTokList (tk0 :: tk1 :: rest)) =
      if tk0.tag = 14 then
        let sp1 := splitManySubtreesW (encNat tk0.payload) (encTokList (tk1 :: rest))
        let sp2 := splitSubtreeW (sndWord sp1)
        let opt := findParaBoxTokW (fstWord sp2) (fstWord sp1)
        if opt.isEmpty then [] else encOptWord (some (appendListW (sndWord opt) (sndWord sp2)))
      else
        let pb := contractPhaseBW hasB (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
          (encTag5 tk1.tag) (encTokList rest)
        if !pb.isEmpty then pb
        else if hasA then
          let pa1 := contractUnitAppPairW (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
            (encTag5 tk1.tag) (encTokList rest)
          if !pa1.isEmpty then pa1
          else contractCaseTAppW (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
            (encTag5 tk1.tag) (encTokList rest)
        else [] := by
  have hne1 : (pairWord (encTok tk0) (pairWord (encTok tk1) (encWordList (rest.map encTok)))).isEmpty = false :=
    pairWord_isEmpty_eq_false _ _
  have hne2 : (pairWord (encTok tk1) (encWordList (rest.map encTok))).isEmpty = false :=
    pairWord_isEmpty_eq_false _ _
  simp only [contractHead0TokW, encTokList, List.map_cons, encWordList, fstWord_pairWord,
    sndWord_pairWord, hne1, hne2, Bool.false_eq_true, ↓reduceIte, take5W_encTok, drop5W_encTok]
  by_cases h14 : tk0.tag = 14
  · simp [h14, encTokList, encWordList]
  · have hb14 : (encTag5 tk0.tag == encTag5 14) = false :=
      encTag5_beq_false (lllTok_tag_le tk0) (by decide) h14
    simp [h14, hb14, encTokList, encWordList]

private theorem contractHead0_unit_eval (hasA hasB : Bool) (tk0 tk1 : LLLTok) (rest : List LLLTok)
    (h0 : tk0.tag = 2 ∨ tk0.tag = 4 ∨ tk0.tag = 6) :
    contractHead0TokW hasA hasB (encTokList (tk0 :: tk1 :: rest)) =
      if hasA then
        let pa1 := contractUnitAppPairW (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
          (encTag5 tk1.tag) (encTokList rest)
        if !pa1.isEmpty then pa1 else []
      else [] := by
  rw [contractHead0_step_eval]
  have ht0 := lllTok_tag_le tk0
  have h14 : tk0.tag ≠ 14 := by omega
  have hpb : contractPhaseBW hasB (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
      (encTag5 tk1.tag) (encTokList rest) = [] := by
    unfold contractPhaseBW
    simp [encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 13),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 15),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 16)]
  have hpa2 : contractCaseTAppW (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
      (encTag5 tk1.tag) (encTokList rest) = [] := by
    unfold contractCaseTAppW
    simp [encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 9),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 11)]
  simp only [h14, ↓reduceIte, hpb, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, hpa2]

private theorem contractHead0_case_eval (hasA hasB : Bool) (tk0 tk1 : LLLTok) (rest : List LLLTok)
    (h0 : tk0.tag = 9 ∨ tk0.tag = 11) :
    contractHead0TokW hasA hasB (encTokList (tk0 :: tk1 :: rest)) =
      if hasA then contractCaseTAppW (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
        (encTag5 tk1.tag) (encTokList rest)
      else [] := by
  rw [contractHead0_step_eval]
  have ht0 := lllTok_tag_le tk0
  have h14 : tk0.tag ≠ 14 := by omega
  have hpb : contractPhaseBW hasB (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
      (encTag5 tk1.tag) (encTokList rest) = [] := by
    unfold contractPhaseBW
    simp [encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 13),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 15),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 16)]
  have hpa1 : contractUnitAppPairW (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
      (encTag5 tk1.tag) (encTokList rest) = [] := by
    unfold contractUnitAppPairW
    simp [encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 2),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 4),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 6)]
  simp only [h14, ↓reduceIte, hpb, hpa1, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]

private theorem contractHead0_phaseB_eval (hasA hasB : Bool) (tk0 tk1 : LLLTok) (rest : List LLLTok)
    (h0 : tk0.tag = 13 ∨ tk0.tag = 15 ∨ tk0.tag = 16) :
    contractHead0TokW hasA hasB (encTokList (tk0 :: tk1 :: rest)) =
      contractPhaseBW hasB (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
        (encTag5 tk1.tag) (encTokList rest) := by
  rw [contractHead0_step_eval]
  have ht0 := lllTok_tag_le tk0
  have h14 : tk0.tag ≠ 14 := by omega
  have hpa1 : contractUnitAppPairW (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
      (encTag5 tk1.tag) (encTokList rest) = [] := by
    unfold contractUnitAppPairW
    simp [encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 2),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 4),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 6)]
  have hpa2 : contractCaseTAppW (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
      (encTag5 tk1.tag) (encTokList rest) = [] := by
    unfold contractCaseTAppW
    simp [encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 9),
      encTag5_beq_false ht0 (by decide) (by omega : tk0.tag ≠ 11)]
  simp only [h14, ↓reduceIte, hpa1, hpa2, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true]
  cases contractPhaseBW hasB (encTok tk0) (encTok tk1) (encTag5 tk0.tag)
      (encTag5 tk1.tag) (encTokList rest) with
  | nil => cases hasA <;> rfl
  | cons _ _ => rfl

private theorem contractHead0_opt_subst_eq (vs : List LLLTerm) (drop shiftOut : Nat)
    (u : LLLTerm) (suf : List LLLTok) :
    encOptWord (some (appendListW (substGenTokW (encTokListList (vs.map toToks))
        (encNat drop) (encNat shiftOut) (encTokList (toToks u))) (encTokList suf))) =
      encOptWord (some (encTokList (substGenToks (vs.map toToks) drop shiftOut (toToks u) ++ suf))) := by
  rw [substGenTokW_enc, appendListW_encTokList]

private theorem contractHead0_wrap_subst_eq (tk : LLLTok) (vs : List LLLTerm) (drop shiftOut : Nat)
    (s0 u : LLLTerm) (suf : List LLLTok) :
    encOptWord (some (pairWord (encTok tk) (appendListW (appendListW (encTokList (toToks s0))
        (substGenTokW (encTokListList (vs.map toToks)) (encNat drop) (encNat shiftOut)
          (encTokList (toToks u)))) (encTokList suf)))) =
      encOptWord (some (encTokList (tk :: (toToks s0 ++ substGenToks (vs.map toToks) drop shiftOut
        (toToks u)) ++ suf))) := by
  rw [substGenTokW_enc]
  simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc]

private theorem contractHead0_shift_perm_eq (tk0 tk1 : LLLTok) (sc a : List LLLTok)
    (d0 off : Nat) (b : LLLTerm) (suf : List LLLTok) :
    encOptWord (some (pairWord (encTok tk1) (appendListW (encTokList sc) (pairWord (encTok tk0)
        (appendListW (encTokList a) (appendListW (shiftTokW (encNat d0) (encNat off)
          (encTokList (toToks b))) (encTokList suf))))))) =
      encOptWord (some (encTokList (tk1 :: (sc ++ (tk0 :: (a ++ shiftToks d0 off (toToks b)))) ++ suf))) := by
  rw [shiftTokW_enc]
  simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc]

private theorem contractHead0_tApp_perm (tk0 tk1 : LLLTok) (sc fn suf : List LLLTok) :
    encOptWord (some (pairWord (encTok tk1) (appendListW (encTokList sc)
      (pairWord (encTok tk0) (appendListW (encTokList fn) (encTokList suf)))))) =
    encOptWord (some (encTokList (tk1 :: (sc ++ (tk0 :: fn)) ++ suf))) := by
  simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc]

private theorem contractHead0_caseSum_mismatch (hasA hasB : Bool)
    (env : List LLLTerm) (s u1 u2 : LLLTerm) (suf : List LLLTok)
    (hraw : rawContractRoot0? hasA hasB (.caseSum env s u1 u2) = none)
    (hbad : activePairTag 9 (headTagOf s) = false) :
    contractHead0TokW hasA hasB (encTokList (toToks (.caseSum env s u1 u2) ++ suf)) =
      encOptWord ((contractHead0Toks hasA hasB (toToks (.caseSum env s u1 u2) ++ suf)).map encTokList) :=
  contractHead0_mismatch_goal hasA hasB (.caseSum env.length) (.caseSum env s u1 u2) s
    (toToksList env ++ toToks u1 ++ toToks u2) suf (by simp [toToks, List.append_assoc]) hraw hbad

private theorem contractHead0_tApp_mismatch (hasA hasB : Bool)
    (f : LLLTerm) (ty : LLLTy) (suf : List LLLTok)
    (hraw : rawContractRoot0? hasA hasB (.tApp f ty) = none)
    (hbad : activePairTag 11 (headTagOf f) = false) :
    contractHead0TokW hasA hasB (encTokList (toToks (.tApp f ty) ++ suf)) =
      encOptWord ((contractHead0Toks hasA hasB (toToks (.tApp f ty) ++ suf)).map encTokList) :=
  contractHead0_mismatch_goal hasA hasB .tApp (.tApp f ty) f [] suf (by simp [toToks]) hraw hbad

/-- `contractHead0TokW` realizes `contractHead0Toks` on any serialized term plus suffix. -/
theorem contractHead0TokW_enc (hasA hasB : Bool) (t : LLLTerm) (suf : List LLLTok) :
    contractHead0TokW hasA hasB (encTokList (toToks t ++ suf)) =
      encOptWord ((contractHead0Toks hasA hasB (toToks t ++ suf)).map encTokList) := by
  have hn_rhs : ∀ (u : LLLTerm), rawContractRoot0? hasA hasB u = none →
      [] = encOptWord ((contractHead0Toks hasA hasB (toToks u ++ suf)).map encTokList) := by
    intro u hu
    rw [contractHead0Toks_toToks hasA hasB u suf, hu]; rfl
  have hn_other : ∀ (u : LLLTerm) (tk0 : LLLTok) (ts : List LLLTok),
      toToks u = tk0 :: ts →
      (∀ g1, activePairTag tk0.tag g1 = false) →
      rawContractRoot0? hasA hasB u = none →
      contractHead0TokW hasA hasB (encTokList (toToks u ++ suf)) =
        encOptWord ((contractHead0Toks hasA hasB (toToks u ++ suf)).map encTokList) := by
    intro u tk0 ts htk hoth hraw
    rw [← hn_rhs u hraw, htk, List.cons_append]
    exact contractHead0TokW_pair_other_all hasA hasB tk0 hoth _
  cases t with
  | var _ | unitVal | lam _ _ | pair _ _ | inl _ _ | inr _ _ | tLam _ =>
      exact hn_other _ _ _ rfl (fun g1 => by simp [activePairTag, LLLTok.tag]) rfl
  | paraProm args b =>
      simp only [toToks, List.cons_append, List.append_assoc]
      have hne : (encTokList (.paraProm args.length :: (toToksList args ++ (toToks b ++ suf)))).isEmpty = false := by
        simp [encTokList, encWordList, pairWord_isEmpty_eq_false]
      have h14 : (encTag5 (LLLTok.paraProm args.length).tag == encTag5 14) = true := rfl
      simp only [contractHead0TokW, encTokList_cons_eq, fstWord_pairWord, sndWord_pairWord, hne,
        Bool.false_eq_true, ↓reduceIte, take5W_encTok, h14, drop5W_encTok, LLLTok.payload]
      have hsp1 := splitManySubtreesW_enc args (toToks b ++ suf)
      rw [hsp1, sndWord_pairWord, fstWord_pairWord, splitSubtreeW_enc b suf,
        sndWord_pairWord, fstWord_pairWord, ← flatten_map_toToks_sound, findParaBoxTokW_enc,
        flatten_map_toToks_sound]
      simp only [contractHead0Toks, splitManySubtrees_toToksList, splitSubtree_toToks]
      cases findParaBoxToks (toToks b) [] (args.map toToks) with
      | none => simp [encOptWord]
      | some res => simp [encOptWord, sndWord_pairWord, pairWord_isEmpty_eq_false, appendListW_encTokList]
  | letUnit s b =>
      cases s with
      | unitVal =>
          simp only [toToks, List.cons_append, List.nil_append]
          rw [contractHead0_unit_eval hasA hasB .letUnit .unitVal (toToks b ++ suf) (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, Option.map_some]
      | weakenBang sc a =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_unit_eval hasA hasB .letUnit .weakenBang _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, ← List.append_assoc, split3W_toToks]
            exact wrapBangPerm0 .letUnit .weakenBang (toToks sc) (toToks a) (toToks b) suf
      | contractBang sc a =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_unit_eval hasA hasB .letUnit .contractBang _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, ← List.append_assoc, split3W_toToks]
            simpa [encNat] using
              contractHead0_shift_perm_eq .letUnit .contractBang (toToks sc) (toToks a) 0 2 b suf
      | lightProm o b0 =>
          cases o with
          | none =>
              refine contractHead0_mismatch_goal hasA hasB .letUnit (.letUnit (.lightProm none b0) b)
                (.lightProm none b0) (toToks b) suf rfl rfl ?_
              dsimp [headTagOf, LLLTok.tag]
              decide
          | some s0 =>
              refine contractHead0_mismatch_goal hasA hasB .letUnit (.letUnit (.lightProm (some s0) b0) b)
                (.lightProm (some s0) b0) (toToks b) suf rfl rfl ?_
              dsimp [headTagOf, LLLTok.tag]
              decide
      | _ =>
          all_goals
            refine contractHead0_mismatch_goal hasA hasB .letUnit _ _ (toToks b) suf rfl rfl ?_
            dsimp [headTagOf, LLLTok.tag]
            decide
  | app f a =>
      cases f with
      | lam ty b =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_unit_eval hasA hasB .app .lam _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, split2W_toToks b a suf]
            simpa [encTokListList, encWordList, encNat] using contractHead0_opt_subst_eq [a] 1 0 b suf
      | weakenBang sc fn =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_unit_eval hasA hasB .app .weakenBang _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, ← List.append_assoc, split3W_toToks]
            exact wrapBangPerm0 .app .weakenBang (toToks sc) (toToks fn) (toToks a) suf
      | contractBang sc fn =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_unit_eval hasA hasB .app .contractBang _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, ← List.append_assoc, split3W_toToks]
            simpa [encNat] using
              contractHead0_shift_perm_eq .app .contractBang (toToks sc) (toToks fn) 0 2 a suf
      | lightProm o b0 =>
          cases o with
          | none =>
              refine contractHead0_mismatch_goal hasA hasB .app (.app (.lightProm none b0) a)
                (.lightProm none b0) (toToks a) suf rfl rfl ?_
              dsimp [headTagOf, LLLTok.tag]
              decide
          | some s0 =>
              refine contractHead0_mismatch_goal hasA hasB .app (.app (.lightProm (some s0) b0) a)
                (.lightProm (some s0) b0) (toToks a) suf rfl rfl ?_
              dsimp [headTagOf, LLLTok.tag]
              decide
      | _ =>
          all_goals
            refine contractHead0_mismatch_goal hasA hasB .app _ _ (toToks a) suf rfl rfl ?_
            dsimp [headTagOf, LLLTok.tag]
            decide
  | letPair s b =>
      cases s with
      | pair x y =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_unit_eval hasA hasB .letPair .pair _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, ← List.append_assoc, split3W_toToks]
            simpa [encTokListList, encWordList, encNat] using contractHead0_opt_subst_eq [x, y] 2 0 b suf
      | weakenBang sc p =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_unit_eval hasA hasB .letPair .weakenBang _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, ← List.append_assoc, split3W_toToks]
            exact wrapBangPerm0 .letPair .weakenBang (toToks sc) (toToks p) (toToks b) suf
      | contractBang sc p =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_unit_eval hasA hasB .letPair .contractBang _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractUnitAppPairW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, encOptWord_isEmpty_some,
              Bool.not_false, contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, ← List.append_assoc, split3W_toToks]
            simpa [encNat] using
              contractHead0_shift_perm_eq .letPair .contractBang (toToks sc) (toToks p) 2 2 b suf
      | lightProm o b0 =>
          cases o with
          | none =>
              refine contractHead0_mismatch_goal hasA hasB .letPair (.letPair (.lightProm none b0) b)
                (.lightProm none b0) (toToks b) suf rfl rfl ?_
              dsimp [headTagOf, LLLTok.tag]
              decide
          | some s0 =>
              refine contractHead0_mismatch_goal hasA hasB .letPair (.letPair (.lightProm (some s0) b0) b)
                (.lightProm (some s0) b0) (toToks b) suf rfl rfl ?_
              dsimp [headTagOf, LLLTok.tag]
              decide
      | _ =>
          all_goals
            refine contractHead0_mismatch_goal hasA hasB .letPair _ _ (toToks b) suf rfl rfl ?_
            dsimp [headTagOf, LLLTok.tag]
            decide
  | caseSum env s u1 u2 =>
      cases s with
      | inl _ v =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_case_eval hasA hasB (.caseSum env.length) .inl _ (Or.inl rfl)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractCaseTAppW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, drop5W_encTok, LLLTok.payload,
              contractHead0Toks, splitSubtree_toToks, splitManySubtrees_toToksList, Option.map_some]
            rw [splitSubtreeW_enc v, sndWord_pairWord, fstWord_pairWord,
              splitManySubtreesW_enc env (toToks u1 ++ (toToks u2 ++ suf)),
              sndWord_pairWord, fstWord_pairWord, ← List.append_assoc, split2W_toToks u1 u2 suf]
            simpa [encTokListList, encWordList, encNat, List.replicate_succ] using
              contractHead0_opt_subst_eq (v :: env) (env.length + 1) 0 u1 suf
      | inr _ v =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_case_eval hasA hasB (.caseSum env.length) .inr _ (Or.inl rfl)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractCaseTAppW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, drop5W_encTok, LLLTok.payload,
              contractHead0Toks, splitSubtree_toToks, splitManySubtrees_toToksList, Option.map_some]
            rw [splitSubtreeW_enc v, sndWord_pairWord, fstWord_pairWord,
              splitManySubtreesW_enc env (toToks u1 ++ (toToks u2 ++ suf)),
              sndWord_pairWord, fstWord_pairWord, ← List.append_assoc, split2W_toToks u1 u2 suf]
            simpa [encTokListList, encWordList, encNat, List.replicate_succ] using
              contractHead0_opt_subst_eq (v :: env) (env.length + 1) 0 u2 suf
      | weakenBang sc scr =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_case_eval hasA hasB (.caseSum env.length) .weakenBang _ (Or.inl rfl)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractCaseTAppW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, drop5W_encTok, LLLTok.payload,
              contractHead0Toks, splitSubtree_toToks, splitManySubtrees_toToksList, Option.map_some]
            rw [← List.append_assoc (toToks sc), split2W_toToks sc scr]
            dsimp only
            rw [splitManySubtreesW_enc env (toToks u1 ++ (toToks u2 ++ suf)),
              sndWord_pairWord, fstWord_pairWord, flattenW_encTokListList,
              ← List.append_assoc (toToks u1), split2W_toToks u1 u2 suf]
            simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc]
      | contractBang sc scr =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_case_eval hasA hasB (.caseSum env.length) .contractBang _ (Or.inl rfl)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractCaseTAppW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, drop5W_encTok, LLLTok.payload,
              contractHead0Toks, splitSubtree_toToks, splitManySubtrees_toToksList, Option.map_some]
            rw [← List.append_assoc (toToks sc), split2W_toToks sc scr]
            dsimp only
            rw [splitManySubtreesW_enc env (toToks u1 ++ (toToks u2 ++ suf)),
              sndWord_pairWord, fstWord_pairWord, mapShift02W_enc, flattenW_encTokListList,
              ← List.append_assoc (toToks u1), split2W_toToks u1 u2 suf]
            simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc,
              List.map_map]
      | lightProm o b0 =>
          cases o with
          | none =>
              refine contractHead0_caseSum_mismatch hasA hasB env (.lightProm none b0) u1 u2 suf rfl ?_
              dsimp [headTagOf]
              decide
          | some s0 =>
              refine contractHead0_caseSum_mismatch hasA hasB env (.lightProm (some s0) b0) u1 u2 suf rfl ?_
              dsimp [headTagOf]
              decide
      | _ =>
          all_goals
            refine contractHead0_caseSum_mismatch hasA hasB env _ u1 u2 suf rfl ?_
            dsimp [headTagOf]
            decide
  | tApp f ty =>
      cases f with
      | tLam b =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_case_eval hasA hasB .tApp .tLam _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractCaseTAppW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, contractHead0Toks, Option.map_some]
      | weakenBang sc fn =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_case_eval hasA hasB .tApp .weakenBang _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractCaseTAppW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or,
              contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, split2W_toToks sc fn suf]
            exact contractHead0_tApp_perm .tApp .weakenBang (toToks sc) (toToks fn) suf
      | contractBang sc fn =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_case_eval hasA hasB .tApp .contractBang _ (by decide)]
          cases hasA
          · simp [contractHead0Toks, encOptWord]
          · simp (discharger := decide) only [contractCaseTAppW, LLLTok.tag, encTag5_beq_decide,
              decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.false_or,
              contractHead0Toks, splitSubtree_toToks, Option.map_some]
            rw [← List.append_assoc, split2W_toToks sc fn suf]
            exact contractHead0_tApp_perm .tApp .contractBang (toToks sc) (toToks fn) suf
      | lightProm o b0 =>
          cases o with
          | none =>
              refine contractHead0_tApp_mismatch hasA hasB (.lightProm none b0) ty suf rfl ?_
              dsimp [headTagOf]
              decide
          | some s0 =>
              refine contractHead0_tApp_mismatch hasA hasB (.lightProm (some s0) b0) ty suf rfl ?_
              dsimp [headTagOf]
              decide
      | _ =>
          all_goals
            refine contractHead0_tApp_mismatch hasA hasB _ ty suf rfl ?_
            dsimp [headTagOf]
            decide
  | lightProm arg? b =>
      cases arg? with
      | none => exact hn_other _ _ _ rfl (fun g1 => by simp [activePairTag, LLLTok.tag]) rfl
      | some s =>
          cases s with
          | lightProm o0 b0 =>
              cases o0 with
              | none =>
                  simp only [toToks, List.cons_append, List.append_assoc]
                  rw [contractHead0_phaseB_eval hasA hasB .lightProm1 .lightProm0 _ (by decide)]
                  simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
                    decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, contractHead0Toks,
                    splitSubtree_toToks, Option.map_some]
                  rw [← List.append_assoc, split2W_toToks b0 b suf]
                  have hs := substGenTokW_enc [b0] 1 0 b
                  simp only [encTokListList, encWordList, List.map_cons, List.map_nil, encNat,
                    List.replicate_one, List.replicate_zero] at hs
                  rw [hs, appendListW_encTokList, encTokList_cons, List.cons_append]
              | some s0 =>
                  simp only [toToks, List.cons_append, List.append_assoc]
                  rw [contractHead0_phaseB_eval hasA hasB .lightProm1 .lightProm1 _ (by decide)]
                  simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
                    decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, contractHead0Toks,
                    splitSubtree_toToks, Option.map_some]
                  rw [← List.append_assoc, ← List.append_assoc, split3W_toToks s0 b0 b suf]
                  simpa [encTokListList, encWordList, encNat] using
                    contractHead0_wrap_subst_eq .lightProm1 [b0] 1 0 s0 b suf
          | _ =>
              all_goals
                refine contractHead0_mismatch_goal hasA hasB .lightProm1 _ _ (toToks b) suf rfl rfl ?_
                dsimp [headTagOf, LLLTok.tag]
                decide
  | weakenBang s b =>
      cases s with
      | lightProm o0 b0 =>
          cases o0 with
          | none =>
              simp only [toToks, List.cons_append, List.append_assoc]
              rw [contractHead0_phaseB_eval hasA hasB .weakenBang .lightProm0 _ (by decide)]
              simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
                decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, contractHead0Toks,
                splitSubtree_toToks, Option.map_some, splitSubtreeW_enc b0 (toToks b ++ suf),
                sndWord_pairWord]
          | some s0 =>
              simp only [toToks, List.cons_append, List.append_assoc]
              rw [contractHead0_phaseB_eval hasA hasB .weakenBang .lightProm1 _ (by decide)]
              simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
                decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, contractHead0Toks,
                splitSubtree_toToks, Option.map_some]
              rw [← List.append_assoc, split2W_toToks s0 b0 (toToks b ++ suf)]
              simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc]
      | weakenBang sc s1 =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_phaseB_eval hasA hasB .weakenBang .weakenBang _ (by decide)]
          simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
            decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, contractHead0Toks,
            splitSubtree_toToks, Option.map_some]
          rw [← List.append_assoc, ← List.append_assoc, split3W_toToks sc s1 b suf]
          simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc]
      | contractBang sc s1 =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_phaseB_eval hasA hasB .weakenBang .contractBang _ (by decide)]
          simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
            decide_eq_true, decide_eq_false, Bool.false_eq_true, ↓reduceIte, contractHead0Toks,
            splitSubtree_toToks, Option.map_some]
          rw [← List.append_assoc, ← List.append_assoc, split3W_toToks sc s1 b suf]
          simpa [encNat] using
            contractHead0_shift_perm_eq .weakenBang .contractBang (toToks sc) (toToks s1) 0 2 b suf
      | _ =>
          all_goals
            refine contractHead0_mismatch_goal hasA hasB .weakenBang _ _ (toToks b) suf rfl rfl ?_
            dsimp [headTagOf, LLLTok.tag]
            decide
  | contractBang s b =>
      cases s with
      | lightProm o0 b0 =>
          cases o0 with
          | none =>
              simp only [toToks, List.cons_append, List.append_assoc]
              rw [contractHead0_phaseB_eval hasA hasB .contractBang .lightProm0 _ (by decide)]
              cases hasB
              · simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
                  decide_eq_true, decide_eq_false, Bool.false_eq_true, Bool.false_and, Bool.and_false,
                  ↓reduceIte, contractHead0Toks, Option.map_none, encOptWord]
              · simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
                  decide_eq_true, decide_eq_false, Bool.false_eq_true, Bool.true_and, Bool.and_false,
                  ↓reduceIte, contractHead0Toks, splitSubtree_toToks, Option.map_some]
                rw [← List.append_assoc, split2W_toToks b0 b suf]
                simpa [encTokListList, encWordList, encTokList, toToks, encNat] using
                  contractHead0_opt_subst_eq [.lightProm none b0, .lightProm none b0] 2 0 b suf
          | some s0 =>
              simp only [toToks, List.cons_append, List.append_assoc]
              rw [contractHead0_phaseB_eval hasA hasB .contractBang .lightProm1 _ (by decide)]
              cases hasB
              · simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
                  decide_eq_true, decide_eq_false, Bool.false_eq_true, Bool.false_and, Bool.and_false,
                  ↓reduceIte, contractHead0Toks, Option.map_none, encOptWord]
              · simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
                  decide_eq_true, decide_eq_false, Bool.false_eq_true, Bool.true_and, Bool.and_false,
                  ↓reduceIte, contractHead0Toks, splitSubtree_toToks, Option.map_some]
                rw [← List.append_assoc, ← List.append_assoc, split3W_toToks s0 b0 b suf]
                have hv0 : pairWord (encTok .lightProm1) (pairWord (encTag5 0) (encTokList (toToks b0))) =
                    encTokList (toToks (.lightProm (some (.var 0)) b0)) := rfl
                have hv1 : pairWord (encTok .lightProm1) (pairWord (encTag5 0 ++ [true])
                    (encTokList (toToks b0))) =
                    encTokList (toToks (.lightProm (some (.var 1)) b0)) := rfl
                rw [hv0, hv1]
                simpa [encTokListList, encWordList, toToks, encNat] using
                  contractHead0_wrap_subst_eq .contractBang
                    [.lightProm (some (.var 0)) b0, .lightProm (some (.var 1)) b0] 2 2 s0 b suf
      | weakenBang sc s1 =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_phaseB_eval hasA hasB .contractBang .weakenBang _ (by decide)]
          simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
            decide_eq_true, decide_eq_false, Bool.false_eq_true, Bool.and_false, ↓reduceIte,
            contractHead0Toks, splitSubtree_toToks, Option.map_some]
          rw [← List.append_assoc, ← List.append_assoc, split3W_toToks sc s1 b suf]
          simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc]
      | contractBang sc s1 =>
          simp only [toToks, List.cons_append, List.append_assoc]
          rw [contractHead0_phaseB_eval hasA hasB .contractBang .contractBang _ (by decide)]
          simp (discharger := decide) only [contractPhaseBW, LLLTok.tag, encTag5_beq_decide,
            decide_eq_true, decide_eq_false, Bool.false_eq_true, Bool.and_false, ↓reduceIte,
            contractHead0Toks, splitSubtree_toToks, Option.map_some]
          rw [← List.append_assoc, ← List.append_assoc, split3W_toToks sc s1 b suf]
          simpa [encNat] using
            contractHead0_shift_perm_eq .contractBang .contractBang (toToks sc) (toToks s1) 2 2 b suf
      | _ =>
          all_goals
            refine contractHead0_mismatch_goal hasA hasB .contractBang _ _ (toToks b) suf rfl rfl ?_
            dsimp [headTagOf, LLLTok.tag]
            decide

/-! ## Section 2: `step0TokW`, `mapDepth1BoxesTokCapW`, and `normAtDepthTokCapW` -/

/-- Word-level `pushDepth1Flags` updating the depth-`0`/`1` traversal stack `stk : Word`. -/
def pushDepth1FlagsW (tok stk : Word) : Word :=
  let tg := take5W tok
  if tg == encTag5 0 || tg == encTag5 1 then stk
  else if tg == encTag5 3 || tg == encTag5 7 || tg == encTag5 8 ||
      tg == encTag5 10 || tg == encTag5 11 then false :: stk
  else if tg == encTag5 2 || tg == encTag5 4 || tg == encTag5 5 ||
      tg == encTag5 6 || tg == encTag5 15 || tg == encTag5 16 then false :: false :: stk
  else if tg == encTag5 9 then pushFalseW (true :: true :: true :: drop5W tok) stk
  else if tg == encTag5 12 then true :: stk
  else if tg == encTag5 13 then false :: true :: stk
  else if tg == encTag5 14 then pushFalseW (drop5W tok) (true :: stk)
  else stk

/-- `pushDepth1FlagsW` realizes `pushDepth1Flags` on encoded tokens. -/
theorem pushDepth1FlagsW_enc (tok : LLLTok) (stk : List Bool) :
    pushDepth1FlagsW (encTok tok) stk = pushDepth1Flags tok stk := by
  cases tok with
  | caseSum m =>
      have h9 : pushDepth1FlagsW (encTok (.caseSum m)) stk =
          pushFalseW (encNat (m + 3)) stk := by
        unfold pushDepth1FlagsW
        simp (discharger := decide) only [take5W_encTok, drop5W_encTok, LLLTok.tag, LLLTok.payload,
          encTag5_beq_decide, decide_false, decide_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        simp [encNat, List.replicate_succ]
      rw [h9, pushFalseW_enc]; rfl
  | paraProm m =>
      have h14 : pushDepth1FlagsW (encTok (.paraProm m)) stk =
          pushFalseW (encNat m) (true :: stk) := by
        unfold pushDepth1FlagsW
        simp (discharger := decide) only [take5W_encTok, drop5W_encTok, LLLTok.tag, LLLTok.payload,
          encTag5_beq_decide, decide_false, decide_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [h14, pushFalseW_enc]; rfl
  | var _ | unitVal | letUnit | lam | app | pair | letPair | inl | inr
  | tLam | tApp | lightProm0 | lightProm1 | weakenBang | contractBang =>
      simp [pushDepth1FlagsW, pushDepth1Flags, take5W_encTok, LLLTok.tag, encTag5]

/-- `pushDepth1FlagsW` combinator in `CorePolyTimeFn`. -/
theorem core_pushDepth1Flags {ftok fstk : Word → Word}
    (htok : CorePolyTimeFn ftok) (hstk : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushDepth1FlagsW (ftok x) (fstk x)) := by
  have t01 := core_orBool (core_tagEq htok 0) (core_tagEq htok 1)
  have t1 := core_orBool (core_tagEq htok 3) (core_orBool (core_tagEq htok 7)
    (core_orBool (core_tagEq htok 8) (core_orBool (core_tagEq htok 10) (core_tagEq htok 11))))
  have t2 := core_orBool (core_tagEq htok 2) (core_orBool (core_tagEq htok 4)
    (core_orBool (core_tagEq htok 5) (core_orBool (core_tagEq htok 6)
      (core_orBool (core_tagEq htok 15) (core_tagEq htok 16)))))
  exact (core_iteBool t01 hstk
    (core_iteBool t1 (core_consBit_of hstk false)
      (core_iteBool t2 (core_consBit_of (core_consBit_of hstk false) false)
        (core_iteBool (core_tagEq htok 9)
          (core_pushFalse (core_consBit_of (core_consBit_of (core_consBit_of
            (core_drop5_of htok) true) true) true) hstk)
          (core_iteBool (core_tagEq htok 12) (core_consBit_of hstk true)
            (core_iteBool (core_tagEq htok 13) (core_consBit_of (core_consBit_of hstk true) false)
              (core_iteBool (core_tagEq htok 14)
                (core_pushFalse (core_drop5_of htok) (core_consBit_of hstk true)) hstk))))))).of_eq
    fun x => by unfold pushDepth1FlagsW; simp only [Bool.or_assoc]

private theorem pushDepth1FlagsW_len_le (tok stk : Word) :
    (pushDepth1FlagsW tok stk).length ≤ stk.length + tok.length + 3 := by
  have hd5 := drop5W_len_le tok
  have hp1 := pushFalseW_len_le (true :: true :: true :: drop5W tok) stk
  have hp2 := pushFalseW_len_le (drop5W tok) (true :: stk)
  unfold pushDepth1FlagsW; dsimp only
  split_ifs <;> simp only [List.length_cons] at hp1 hp2 ⊢ <;> omega

private def scanTok0StepW (hasA hasB : Bool) (acc : Word) : Word :=
  let skip := fstWord acc
  let s1 := sndWord acc
  let dn := fstWord s1
  let s2 := sndWord s1
  let stk := fstWord s2
  let s3 := sndWord s2
  let revPref := fstWord s3
  let rem := sndWord s3
  if !skip.isEmpty then
    pairWord skip.tail s1
  else if dn.headD false then acc
  else if stk.isEmpty then
    pairWord [] (pairWord [true] (pairWord [] (pairWord revPref rem)))
  else if stk.headD false then
    let sp := splitSubtreeW rem
    let box := fstWord sp
    let suf := sndWord sp
    pairWord (listLenW box).tail (pairWord [false] (pairWord stk.tail (pairWord (revAppendW box revPref) suf)))
  else
    let ctr := contractHead0TokW hasA hasB rem
    if !ctr.isEmpty then
      pairWord [] (pairWord [true] (pairWord [] (pairWord revPref (sndWord ctr))))
    else if rem.isEmpty then
      pairWord [] (pairWord [true] (pairWord [] (pairWord revPref [])))
    else
      let tok := fstWord rem
      let rest := sndWord rem
      pairWord [] (pairWord [false] (pairWord (pushDepth1FlagsW tok stk.tail)
        (pairWord (pairWord tok revPref) rest)))

/-- Word-level depth-`0` single-step reducer realizing `step0Toks hasA hasB`. -/
def step0TokW (hasA hasB : Bool) (ts : Word) : Word :=
  let res := Nat.iterate (scanTok0StepW hasA hasB) (listLenW ts).length
    (pairWord [] (pairWord [false] (pairWord [false] (pairWord [] ts))))
  let s3 := sndWord (sndWord (sndWord res))
  appendListW (revListW (fstWord s3)) (sndWord s3)

/-- `step0TokW hasA hasB` combinator in `CorePolyTimeFn`. -/
theorem core_step0Tok (hasA hasB : Bool) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => step0TokW hasA hasB (f x)) := by
  rcases core_contractHead0Tok hasA hasB core_id with ⟨wch⟩
  have hacc := core_fst
  have hskip := core_fst_of hacc
  have hs1 := core_snd_of hacc
  have hdn := core_fst_of hs1
  have hs2 := core_snd_of hs1
  have hstk := core_fst_of hs2
  have hs3 := core_snd_of hs2
  have hrp := core_fst_of hs3
  have hrm := core_snd_of hs3
  have hsp := core_splitSubtree hrm
  have hbox := core_fst_of hsp
  have hsuf := core_snd_of hsp
  have hctr := core_comp ⟨wch⟩ hrm
  have hboxBranch :=
    core_pair (core_tailW_of (core_listLen hbox))
      (core_pair (core_const [false])
        (core_pair (core_tailW_of hstk) (core_pair (core_revAppend hbox hrp) hsuf)))
  have hstepBranch :=
    core_iteBool (core_isNonEmpty hctr)
      (core_pair (core_const [])
        (core_pair (core_const [true]) (core_pair (core_const []) (core_pair hrp (core_snd_of hctr)))))
      (core_iteBool (core_isNil_of hrm)
        (core_pair (core_const []) (core_pair (core_const [true])
          (core_pair (core_const []) (core_pair hrp (core_const [])))))
        (core_pair (core_const [])
          (core_pair (core_const [false])
            (core_pair (core_pushDepth1Flags (core_fst_of hrm) (core_tailW_of hstk))
              (core_pair (core_pair (core_fst_of hrm) hrp) (core_snd_of hrm))))))
  have hstep : CorePolyTimeFn (fun p => scanTok0StepW hasA hasB (fstWord p)) :=
    (core_iteBool (core_isNonEmpty hskip) (core_pair (core_tailW_of hskip) hs1)
      (core_iteBool (core_headD_bit hdn) hacc
        (core_iteBool (core_isNil_of hstk)
          (core_pair (core_const []) (core_pair (core_const [true]) (core_pair (core_const []) (core_pair hrp hrm))))
          (core_iteBool (core_headD_bit hstk) hboxBranch hstepBranch)))).of_eq fun _ => rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ (sk : Word) (dn : Bool) (st rp rm : Word),
      acc = pairWord sk (pairWord [dn] (pairWord st (pairWord rp rm))) ∧
      sk.length ≤ u.length ∧ st.length ≤ 3 * u.length + 1 ∧ rp.length ≤ u.length ∧
      (dn = false → st.length + 3 * rm.length ≤ 3 * u.length + 1 ∧ rp.length + rm.length ≤ u.length) ∧
      (dn = true → rm.length ≤ (wch.coeff + 1) * (u.length + 1) ^ Nat.max 1 wch.deg)
  have hloop := core_iter_env (step := fun a _ => scanTok0StepW hasA hasB a)
    (core_listLen core_id)
    (core_pair (core_const []) (core_pair (core_const [false])
      (core_pair (core_const [false]) (core_pair (core_const []) core_id))))
    hstep Inv (100 + 2 * (wch.coeff + 1)) (Nat.max 1 wch.deg)
    (fun u => ⟨[], false, [false], [], u, rfl, by simp, by simp, by simp,
      fun _ => ⟨by simp only [List.length_singleton]; omega, by simp⟩, fun h => by cases h⟩)
    (fun u acc ⟨sk, dn, st, rp, rm, hacc, hsk, hst, hrp, hdnf, hdnt⟩ => by
      subst hacc
      have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1deg : 1 ≤ (u.length + 1) ^ Nat.max 1 wch.deg := Nat.one_le_pow _ _ hn1
      have hu1 : u.length + 1 ≤ (u.length + 1) ^ Nat.max 1 wch.deg := by
        calc u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (u.length + 1) ^ Nat.max 1 wch.deg := Nat.pow_le_pow_right hn1 (Nat.le_max_left _ _)
      have hpow_deg : (u.length + 1) ^ wch.deg ≤ (u.length + 1) ^ Nat.max 1 wch.deg :=
        Nat.pow_le_pow_right hn1 (Nat.le_max_right _ _)
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length]
        simp only [List.length_singleton]
        cases dn
        · have hrm_le : rm.length ≤ u.length := by have := (hdnf rfl).2; omega
          rw [Nat.add_mul]
          nlinarith
        · have hrm_le := hdnt rfl
          rw [Nat.add_mul]
          nlinarith
      · dsimp only [scanTok0StepW]; simp only [fstWord_pairWord, sndWord_pairWord]
        cases hsk0 : sk with
        | cons b bs =>
            rw [hsk0] at hsk
            simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.tail_cons,
              List.length_cons] at hsk ⊢
            exact ⟨bs, dn, st, rp, rm, rfl, by omega, hst, hrp, hdnf, hdnt⟩
        | nil =>
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
            cases dn
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hdnf' := hdnf rfl
              cases hst0 : st with
              | nil =>
                  simp only [List.isEmpty_nil, ↓reduceIte]
                  refine ⟨[], true, [], rp, rm, rfl, by simp, by simp, hrp, (fun h => by cases h), fun _ => ?_⟩
                  have h1 : rm.length ≤ u.length := by have := hdnf'.2; omega
                  have h2 : u.length ≤ (wch.coeff + 1) * (u.length + 1) ^ Nat.max 1 wch.deg :=
                    Nat.le_trans (by omega : u.length ≤ u.length + 1)
                      (Nat.le_trans hu1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
                  exact Nat.le_trans h1 h2
              | cons c cs =>
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
                  cases c
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hctr_ne : !(contractHead0TokW hasA hasB rm).isEmpty
                    · cases hrm0 : rm with
                      | nil =>
                          simp only [hctr_ne, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
                          exact ⟨[], true, [], rp, [], rfl, by simp, by simp, hrp, (fun h => by cases h), by simp⟩
                      | cons r0 rs0 =>
                          simp only [hctr_ne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                          have hlt := pairWord_decomp_lt (z := r0 :: rs0) (by simp)
                          have hpf := pushDepth1FlagsW_len_le (fstWord (r0 :: rs0)) cs
                          rw [hrm0] at hdnf'
                          rw [hst0] at hdnf' hst
                          simp only [List.length_cons] at hdnf' hst hlt ⊢
                          have hsum1 : (pushDepth1FlagsW (fstWord (r0 :: rs0)) cs).length +
                              3 * (sndWord (r0 :: rs0)).length ≤ 3 * u.length + 1 := by omega
                          have hsum2 : (pairWord (fstWord (r0 :: rs0)) rp).length +
                              (sndWord (r0 :: rs0)).length ≤ u.length := by
                            rw [pairWord_length]; omega
                          exact ⟨[], false, pushDepth1FlagsW (fstWord (r0 :: rs0)) cs,
                            pairWord (fstWord (r0 :: rs0)) rp, sndWord (r0 :: rs0), rfl,
                            by simp, by omega, by omega, (fun _ => ⟨hsum1, hsum2⟩), fun h => by cases h⟩
                    · simp only [hctr_ne, ↓reduceIte]
                      refine ⟨[], true, [], rp, sndWord (contractHead0TokW hasA hasB rm), rfl,
                        by simp, by simp, hrp, (fun h => by cases h), fun _ => ?_⟩
                      have h1 := Nat.le_trans (sndWord_length_le _) (wch.len_le rm)
                      have h2 : rm.length + 1 ≤ u.length + 1 := by omega
                      have h3 := Nat.mul_le_mul_left wch.coeff (Nat.pow_le_pow_left h2 wch.deg)
                      have h4 : wch.coeff * (u.length + 1) ^ wch.deg ≤
                          (wch.coeff + 1) * (u.length + 1) ^ Nat.max 1 wch.deg :=
                        Nat.mul_le_mul (Nat.le_succ _) hpow_deg
                      omega
                  · simp only [↓reduceIte]
                    have hsp := splitSubtreeW_len_le rm
                    have hll := listLenW_len_le (fstWord (splitSubtreeW rm))
                    have htl : (listLenW (fstWord (splitSubtreeW rm))).tail.length ≤
                        (listLenW (fstWord (splitSubtreeW rm))).length := by
                      cases listLenW (fstWord (splitSubtreeW rm)) <;> simp
                    have hra := revAppendW_len_le (fstWord (splitSubtreeW rm)) rp
                    rw [hst0] at hdnf' hst
                    simp only [List.length_cons] at hdnf' hst ⊢
                    exact ⟨(listLenW (fstWord (splitSubtreeW rm))).tail, false, cs,
                      revAppendW (fstWord (splitSubtreeW rm)) rp, sndWord (splitSubtreeW rm), rfl,
                      by omega, by omega, by omega, (fun _ => ⟨by omega, by omega⟩), fun h => by cases h⟩
            · simp only [↓reduceIte]
              exact ⟨[], true, st, rp, rm, rfl, by simp, hst, hrp, (fun h => by cases h), hdnt⟩)
  have hs3_res := core_snd_of (core_snd_of (core_snd_of hloop))
  have hbase : CorePolyTimeFn (step0TokW hasA hasB) :=
    (core_appendList (core_revList (core_fst_of hs3_res)) (core_snd_of hs3_res)).of_eq fun _ => rfl
  exact core_comp hbase hf

private def encSt0 (st : Nat × Bool × List Bool × List LLLTok × List LLLTok) : Word :=
  pairWord (encNat st.1) (pairWord [st.2.1] (pairWord st.2.2.1
    (pairWord (encTokList st.2.2.2.1) (encTokList st.2.2.2.2))))

private theorem scanTok0StepW_skip (hasA hasB : Bool) (d : Bool) (stk : List Bool)
    (rp rm : List LLLTok) :
    ∀ n : Nat, Nat.iterate (scanTok0StepW hasA hasB) n (encSt0 (n, d, stk, rp, rm)) =
      encSt0 (0, d, stk, rp, rm)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      have h1 : scanTok0StepW hasA hasB (encSt0 (n + 1, d, stk, rp, rm)) =
          encSt0 (n, d, stk, rp, rm) := by
        simp [encSt0, scanTok0StepW, encNat, List.replicate_succ]
      rw [h1]
      exact scanTok0StepW_skip hasA hasB d stk rp rm n

private theorem scanTok0StepW_done (hasA hasB : Bool) (stk : List Bool) (rp rm : List LLLTok) :
    ∀ n : Nat, Nat.iterate (scanTok0StepW hasA hasB) n (encSt0 (0, true, stk, rp, rm)) =
      encSt0 (0, true, stk, rp, rm)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      have h1 : scanTok0StepW hasA hasB (encSt0 (0, true, stk, rp, rm)) =
          encSt0 (0, true, stk, rp, rm) := by
        simp [encSt0, scanTok0StepW, encNat]
      rw [h1]
      exact scanTok0StepW_done hasA hasB stk rp rm n

private theorem pushDepth1Flags_caseSum_local (m : Nat) (stk : List Bool) :
    pushDepth1Flags (.caseSum m) stk =
      false :: (List.replicate m false ++ (false :: false :: stk)) := by
  dsimp only [pushDepth1Flags]
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [show (k + 1) + 3 = (k + 3) + 1 from Nat.succ_add k 3, List.replicate_succ,
        List.cons_append, ih]
      rfl

private theorem scanTok0StepW_enc_all (hasA hasB : Bool) :
    (∀ t : LLLTerm, ∀ stk rp suf,
      Nat.iterate (scanTok0StepW hasA hasB) (toToks t).length
        (encSt0 (0, false, false :: stk, rp, toToks t ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks t).length
        (0, false, false :: stk, rp, toToks t ++ suf))) ∧
    (∀ o : Option LLLTerm, ∀ s, o = some s → ∀ stk rp suf,
      Nat.iterate (scanTok0StepW hasA hasB) (toToks s).length
        (encSt0 (0, false, false :: stk, rp, toToks s ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks s).length
        (0, false, false :: stk, rp, toToks s ++ suf))) ∧
    (∀ ts : List LLLTerm, ∀ stk rp suf,
      Nat.iterate (scanTok0StepW hasA hasB) (toToksList ts).length
        (encSt0 (0, false, List.replicate ts.length false ++ stk, rp, toToksList ts ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToksList ts).length
        (0, false, List.replicate ts.length false ++ stk, rp, toToksList ts ++ suf))) := by
  have hdone : ∀ {n : Nat} {st : Nat × Bool × List Bool × List LLLTok × List LLLTok},
      st.1 = 0 → st.2.1 = true →
      Nat.iterate (scanTok0StepW hasA hasB) n (encSt0 st) = encSt0 st ∧
      Nat.iterate (scanTok0Step hasA hasB) n st = st := by
    intro n st h1 h2
    rcases st with ⟨sk, d, stk, rp, rm⟩
    simp only at h1 h2; subst h1; subst h2
    refine ⟨scanTok0StepW_done hasA hasB stk rp rm n, ?_⟩
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact ih
  have hiter_add : ∀ (f : Word → Word) a b st,
      Nat.iterate f (a + b) st = Nat.iterate f b (Nat.iterate f a st) := fun f a b st => by
    rw [Nat.add_comm a b, Function.iterate_add_apply]
  have hiter_addT : ∀ (f : Nat × Bool × List Bool × List LLLTok × List LLLTok →
      Nat × Bool × List Bool × List LLLTok × List LLLTok) a b st,
      Nat.iterate f (a + b) st = Nat.iterate f b (Nat.iterate f a st) := fun f a b st => by
    rw [Nat.add_comm a b, Function.iterate_add_apply]
  have hskip_box : ∀ (b : LLLTerm) (stk : List Bool) (rp suf : List LLLTok),
      Nat.iterate (scanTok0StepW hasA hasB) (toToks b).length
        (encSt0 (0, false, true :: stk, rp, toToks b ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks b).length
        (0, false, true :: stk, rp, toToks b ++ suf)) := by
    intro b stk rp suf
    have hpos : 1 ≤ (toToks b).length := by rw [toToks_length_all.1]; exact termSize_pos b
    have hlen : (toToks b).length = ((toToks b).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have htail : (encNat (toToks b).length).tail = encNat ((toToks b).length - 1) := by
      rw [hlen]; rfl
    have hw1 : scanTok0StepW hasA hasB (encSt0 (0, false, true :: stk, rp, toToks b ++ suf)) =
        encSt0 ((toToks b).length - 1, false, stk, (toToks b).reverse ++ rp, suf) := by
      dsimp only [encSt0, scanTok0StepW]
      have he0 : encNat 0 = [] := rfl
      rw [he0]
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.isEmpty_cons, List.tail_cons]
      rw [splitSubtreeW_enc, fstWord_pairWord, sndWord_pairWord]
      simp only [encTokList, listLenW_encWordList, List.length_map, htail,
        revAppendW_encWordList, ← List.map_reverse, ← List.map_append]
    have ht1 : scanTok0Step hasA hasB (0, false, true :: stk, rp, toToks b ++ suf) =
        ((toToks b).length - 1, false, stk, (toToks b).reverse ++ rp, suf) := by
      simp [scanTok0Step, splitSubtree_toToks]
    rw [hlen, Function.iterate_add_apply, Function.iterate_one,
      Function.iterate_add_apply, Function.iterate_one, hw1, ht1, scanTok0StepW_skip]
    clear hw1 ht1 htail hlen hpos
    induction ((toToks b).length - 1) with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact ih
  have hstep_head : ∀ (u : LLLTerm) (tok : LLLTok) (body : List LLLTok)
      (stk : List Bool) (rp suf : List LLLTok),
      toToks u = tok :: body →
      ((rawContractRoot0? hasA hasB u = none →
        Nat.iterate (scanTok0StepW hasA hasB) body.length
          (encSt0 (0, false, pushDepth1Flags tok stk, tok :: rp, body ++ suf)) =
        encSt0 (Nat.iterate (scanTok0Step hasA hasB) body.length
          (0, false, pushDepth1Flags tok stk, tok :: rp, body ++ suf))) →
      Nat.iterate (scanTok0StepW hasA hasB) (toToks u).length
        (encSt0 (0, false, false :: stk, rp, toToks u ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks u).length
        (0, false, false :: stk, rp, toToks u ++ suf))) := by
    intro u tok body stk rp suf htoks hcont
    have hlen : (toToks u).length = body.length + 1 := by rw [htoks, List.length_cons]
    have hch := contractHead0TokW_enc hasA hasB u suf
    have hch_t := contractHead0Toks_toToks hasA hasB u suf
    cases hraw : rawContractRoot0? hasA hasB u with
    | some out =>
        rw [hraw] at hch_t
        simp only [Option.map_some] at hch_t
        rw [hch_t] at hch
        simp only [Option.map_some] at hch
        have hw1 : scanTok0StepW hasA hasB (encSt0 (0, false, false :: stk, rp, toToks u ++ suf)) =
            encSt0 (0, true, [], rp, toToks out ++ suf) := by
          dsimp only [encSt0, scanTok0StepW]
          have he0 : encNat 0 = [] := rfl
          rw [he0]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.isEmpty_cons]
          rw [hch, encOptWord_isEmpty_some]
          simp only [Bool.not_false, ↓reduceIte, encOptWord, sndWord_pairWord]
        have ht1 : scanTok0Step hasA hasB (0, false, false :: stk, rp, toToks u ++ suf) =
            (0, true, [], rp, toToks out ++ suf) := by
          simp [scanTok0Step, hch_t]
        rw [hlen, Function.iterate_add_apply, Function.iterate_one,
          Function.iterate_add_apply, Function.iterate_one, hw1, ht1,
          (hdone rfl rfl).1, (hdone rfl rfl).2]
    | none =>
        rw [hraw] at hch_t
        simp only [Option.map_none] at hch_t
        rw [hch_t] at hch
        simp only [Option.map_none, encOptWord] at hch
        have hw1 : scanTok0StepW hasA hasB (encSt0 (0, false, false :: stk, rp, toToks u ++ suf)) =
            encSt0 (0, false, pushDepth1Flags tok stk, tok :: rp, body ++ suf) := by
          dsimp only [encSt0, scanTok0StepW]
          have he0 : encNat 0 = [] := rfl
          rw [he0]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.isEmpty_cons, List.tail_cons]
          rw [hch]
          simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [htoks, List.cons_append, encTokList_cons_eq]
          simp only [pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte,
            fstWord_pairWord, sndWord_pairWord, pushDepth1FlagsW_enc, encTokList_cons_eq]
        have ht1 : scanTok0Step hasA hasB (0, false, false :: stk, rp, toToks u ++ suf) =
            (0, false, pushDepth1Flags tok stk, tok :: rp, body ++ suf) := by
          dsimp only [scanTok0Step]
          rw [hch_t, htoks, List.cons_append]
        rw [hlen, Function.iterate_add_apply, Function.iterate_one,
          Function.iterate_add_apply, Function.iterate_one, hw1, ht1]
        exact hcont hraw
  have hcat_un : ∀ (a : LLLTerm) (stk : List Bool) (rp suf : List LLLTok),
      (∀ stk' rp' sf',
        Nat.iterate (scanTok0StepW hasA hasB) (toToks a).length
          (encSt0 (0, false, false :: stk', rp', toToks a ++ sf')) =
        encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks a).length
          (0, false, false :: stk', rp', toToks a ++ sf'))) →
      Nat.iterate (scanTok0StepW hasA hasB) (toToks a).length
        (encSt0 (0, false, false :: stk, rp, toToks a ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks a).length
        (0, false, false :: stk, rp, toToks a ++ suf)) := fun a stk rp suf iha => iha stk rp suf
  have hcat_bin : ∀ (a b : LLLTerm) (stk : List Bool) (rp suf : List LLLTok),
      (∀ stk' rp' sf',
        Nat.iterate (scanTok0StepW hasA hasB) (toToks a).length
          (encSt0 (0, false, false :: stk', rp', toToks a ++ sf')) =
        encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks a).length
          (0, false, false :: stk', rp', toToks a ++ sf'))) →
      (∀ stk' rp' sf',
        Nat.iterate (scanTok0StepW hasA hasB) (toToks b).length
          (encSt0 (0, false, false :: stk', rp', toToks b ++ sf')) =
        encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks b).length
          (0, false, false :: stk', rp', toToks b ++ sf'))) →
      Nat.iterate (scanTok0StepW hasA hasB) (toToks a ++ toToks b).length
        (encSt0 (0, false, false :: false :: stk, rp, (toToks a ++ toToks b) ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks a ++ toToks b).length
        (0, false, false :: false :: stk, rp, (toToks a ++ toToks b) ++ suf)) := by
    intro a b stk rp suf iha ihb
    rw [List.length_append, hiter_add, hiter_addT, List.append_assoc,
      iha (false :: stk) rp (toToks b ++ suf)]
    have ha := (scanTok0Step_toToks_all hasA hasB).1 a (false :: stk) rp (toToks b ++ suf)
    cases hfa : rawFindStep0? hasA hasB a with
    | some a' =>
        simp only [hfa] at ha
        rw [(hdone ha.1 ha.2.1).1, (hdone ha.1 ha.2.1).2]
    | none =>
        simp only [hfa] at ha
        rw [ha]
        exact ihb stk ((toToks a).reverse ++ rp) suf
  refine lllTerm_inductWithList
    (P := fun t => ∀ stk rp suf,
      Nat.iterate (scanTok0StepW hasA hasB) (toToks t).length
        (encSt0 (0, false, false :: stk, rp, toToks t ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks t).length
        (0, false, false :: stk, rp, toToks t ++ suf)))
    (Popt := fun o => ∀ s, o = some s → ∀ stk rp suf,
      Nat.iterate (scanTok0StepW hasA hasB) (toToks s).length
        (encSt0 (0, false, false :: stk, rp, toToks s ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToks s).length
        (0, false, false :: stk, rp, toToks s ++ suf)))
    (Plist := fun ts => ∀ stk rp suf,
      Nat.iterate (scanTok0StepW hasA hasB) (toToksList ts).length
        (encSt0 (0, false, List.replicate ts.length false ++ stk, rp, toToksList ts ++ suf)) =
      encSt0 (Nat.iterate (scanTok0Step hasA hasB) (toToksList ts).length
        (0, false, List.replicate ts.length false ++ stk, rp, toToksList ts ++ suf)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i stk rp suf; exact hstep_head (.var i) (.var i) [] stk rp suf rfl (fun _ => rfl)
  · intro stk rp suf; exact hstep_head .unitVal .unitVal [] stk rp suf rfl (fun _ => rfl)
  · intro s b ihs ihb stk rp suf
    exact hstep_head (.letUnit s b) .letUnit (toToks s ++ toToks b) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_bin s b stk (.letUnit :: rp) suf ihs ihb)
  · intro ty b ihb stk rp suf
    exact hstep_head (.lam ty b) .lam (toToks b) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_un b stk (.lam :: rp) suf ihb)
  · intro f a ihf iha stk rp suf
    exact hstep_head (.app f a) .app (toToks f ++ toToks a) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_bin f a stk (.app :: rp) suf ihf iha)
  · intro a b iha ihb stk rp suf
    exact hstep_head (.pair a b) .pair (toToks a ++ toToks b) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_bin a b stk (.pair :: rp) suf iha ihb)
  · intro s b ihs ihb stk rp suf
    exact hstep_head (.letPair s b) .letPair (toToks s ++ toToks b) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_bin s b stk (.letPair :: rp) suf ihs ihb)
  · intro ty v ihv stk rp suf
    exact hstep_head (.inl ty v) .inl (toToks v) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_un v stk (.inl :: rp) suf ihv)
  · intro ty v ihv stk rp suf
    exact hstep_head (.inr ty v) .inr (toToks v) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_un v stk (.inr :: rp) suf ihv)
  · intro env s u1 u2 ihe ihs ih1 ih2 stk rp suf
    refine hstep_head (.caseSum env s u1 u2) (.caseSum env.length)
      (toToks s ++ toToksList env ++ toToks u1 ++ toToks u2) stk rp suf
      (by simp [toToks, List.append_assoc]) fun _ => ?_
    rw [pushDepth1Flags_caseSum_local]
    simp only [List.length_append, Nat.add_assoc, List.append_assoc]
    rw [hiter_add _ (toToks s).length, hiter_addT _ (toToks s).length,
      ihs (List.replicate env.length false ++ (false :: false :: stk)) (.caseSum env.length :: rp)
        (toToksList env ++ (toToks u1 ++ (toToks u2 ++ suf)))]
    have hs := (scanTok0Step_toToks_all hasA hasB).1 s
      (List.replicate env.length false ++ (false :: false :: stk)) (.caseSum env.length :: rp)
      (toToksList env ++ (toToks u1 ++ (toToks u2 ++ suf)))
    cases hfs : rawFindStep0? hasA hasB s with
    | some s' =>
        simp only [hfs] at hs
        rw [(hdone hs.1 hs.2.1).1, (hdone hs.1 hs.2.1).2]
    | none =>
        simp only [hfs] at hs
        rw [hs, hiter_add _ (toToksList env).length, hiter_addT _ (toToksList env).length,
          ihe (false :: false :: stk) ((toToks s).reverse ++ .caseSum env.length :: rp)
            (toToks u1 ++ (toToks u2 ++ suf))]
        have he := (scanTok0Step_toToks_all hasA hasB).2.2 env (false :: false :: stk)
          ((toToks s).reverse ++ .caseSum env.length :: rp) (toToks u1 ++ (toToks u2 ++ suf))
        cases hfe : rawFindStep0List? hasA hasB env with
        | some env' =>
            simp only [hfe] at he
            rw [(hdone he.1 he.2.1).1, (hdone he.1 he.2.1).2]
        | none =>
            simp only [hfe] at he
            rw [he]
            simpa [List.length_append, List.append_assoc] using
              hcat_bin u1 u2 stk
                ((toToksList env).reverse ++ ((toToks s).reverse ++ .caseSum env.length :: rp)) suf ih1 ih2
  · intro b ihb stk rp suf
    exact hstep_head (.tLam b) .tLam (toToks b) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_un b stk (.tLam :: rp) suf ihb)
  · intro f ty ihf stk rp suf
    exact hstep_head (.tApp f ty) .tApp (toToks f) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_un f stk (.tApp :: rp) suf ihf)
  · intro arg? b iha _ stk rp suf
    cases arg? with
    | none =>
        refine hstep_head (.lightProm none b) .lightProm0 (toToks b) stk rp suf rfl fun _ => ?_
        dsimp only [pushDepth1Flags]
        exact hskip_box b stk (.lightProm0 :: rp) suf
    | some s =>
        refine hstep_head (.lightProm (some s) b) .lightProm1 (toToks s ++ toToks b) stk rp suf rfl fun _ => ?_
        dsimp only [pushDepth1Flags]
        rw [List.length_append, hiter_add, hiter_addT, List.append_assoc,
          iha s rfl (true :: stk) (.lightProm1 :: rp) (toToks b ++ suf)]
        have hs := (scanTok0Step_toToks_all hasA hasB).1 s (true :: stk) (.lightProm1 :: rp) (toToks b ++ suf)
        cases hfs : rawFindStep0? hasA hasB s with
        | some s' =>
            simp only [hfs] at hs
            rw [(hdone hs.1 hs.2.1).1, (hdone hs.1 hs.2.1).2]
        | none =>
            simp only [hfs] at hs
            rw [hs]
            exact hskip_box b stk ((toToks s).reverse ++ .lightProm1 :: rp) suf
  · intro args b iha _ stk rp suf
    refine hstep_head (.paraProm args b) (.paraProm args.length) (toToksList args ++ toToks b) stk rp suf
      rfl fun _ => ?_
    dsimp only [pushDepth1Flags]
    rw [List.length_append, hiter_add, hiter_addT, List.append_assoc,
      iha (true :: stk) (.paraProm args.length :: rp) (toToks b ++ suf)]
    have ha := (scanTok0Step_toToks_all hasA hasB).2.2 args (true :: stk) (.paraProm args.length :: rp)
      (toToks b ++ suf)
    cases hfa : rawFindStep0List? hasA hasB args with
    | some args' =>
        simp only [hfa] at ha
        rw [(hdone ha.1 ha.2.1).1, (hdone ha.1 ha.2.1).2]
    | none =>
        simp only [hfa] at ha
        rw [ha]
        exact hskip_box b stk ((toToksList args).reverse ++ .paraProm args.length :: rp) suf
  · intro s b ihs ihb stk rp suf
    exact hstep_head (.weakenBang s b) .weakenBang (toToks s ++ toToks b) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_bin s b stk (.weakenBang :: rp) suf ihs ihb)
  · intro s b ihs ihb stk rp suf
    exact hstep_head (.contractBang s b) .contractBang (toToks s ++ toToks b) stk rp suf rfl
      (fun _ => by dsimp only [pushDepth1Flags]; exact hcat_bin s b stk (.contractBang :: rp) suf ihs ihb)
  · intro s hs; cases hs
  · intro t iht s he; cases he; exact iht
  · intro stk rp suf; rfl
  · intro t ts iht ihts stk rp suf
    rw [toToksList, List.length_append, hiter_add, hiter_addT]
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.append_assoc]
    rw [iht (List.replicate ts.length false ++ stk) rp (toToksList ts ++ suf)]
    have ht := (scanTok0Step_toToks_all hasA hasB).1 t (List.replicate ts.length false ++ stk) rp
      (toToksList ts ++ suf)
    cases hft : rawFindStep0? hasA hasB t with
    | some t' =>
        simp only [hft] at ht
        rw [(hdone ht.1 ht.2.1).1, (hdone ht.1 ht.2.1).2]
    | none =>
        simp only [hft] at ht
        rw [ht]
        exact ihts stk ((toToks t).reverse ++ rp) suf

/-- `step0TokW hasA hasB` realizes `step0Toks hasA hasB` on serialized terms. -/
theorem step0TokW_enc (hasA hasB : Bool) (t : LLLTerm) :
    step0TokW hasA hasB (encTokList (toToks t)) = encTokList (step0Toks hasA hasB (toToks t)) := by
  unfold step0TokW step0Toks
  have hlen : (listLenW (encTokList (toToks t))).length = (toToks t).length := by
    simp [encTokList, listLenW_encWordList, encNat]
  rw [hlen]
  have h0 : pairWord [] (pairWord [false] (pairWord [false] (pairWord [] (encTokList (toToks t))))) =
      encSt0 (0, false, [false], [], toToks t) := rfl
  rw [h0]
  have hsim := (scanTok0StepW_enc_all hasA hasB).1 t [] [] []
  simp only [List.append_nil] at hsim
  rw [hsim]
  simp only [encSt0, fstWord_pairWord, sndWord_pairWord, encTokList, revListW_encWordList,
    appendListW_encWordList, ← List.map_reverse, ← List.map_append]

/-! ## Section 2: Capped `mapDepth1BoxesTokCapW`, `normDepth0TokCapW`, and `normAtDepthTokCapW` -/

private theorem encWordList_append_len (xs ys : List Word) :
    (encWordList (xs ++ ys)).length = (encWordList xs).length + (encWordList ys).length := by
  induction xs with
  | nil => simp [encWordList]
  | cons w ws ih => simp [encWordList, pairWord_length, ih]; omega

private theorem encWordList_reverse_len (xs : List Word) :
    (encWordList xs.reverse).length = (encWordList xs).length := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.reverse_cons, encWordList_append_len, ih, encWordList, pairWord_length,
        List.length_nil]
      omega

private theorem encTokList_append_len (xs ys : List LLLTok) :
    (encTokList (xs ++ ys)).length = (encTokList xs).length + (encTokList ys).length := by
  simp only [encTokList, List.map_append, encWordList_append_len]

private theorem encTokList_reverse_len (xs : List LLLTok) :
    (encTokList xs.reverse).length = (encTokList xs).length := by
  simp only [encTokList, List.map_reverse, encWordList_reverse_len]

private def mapDepth1StepEnvW (fBox : Word → Word → Word) (env acc : Word) : Word :=
  let skip := fstWord acc
  let s1 := sndWord acc
  let stk := fstWord s1
  let s2 := sndWord s1
  let revPref := fstWord s2
  let rem := sndWord s2
  if !skip.isEmpty then
    pairWord skip.tail s1
  else if stk.isEmpty then
    acc
  else if stk.headD false then
    let sp := splitSubtreeW rem
    let box := fstWord sp
    let suf := sndWord sp
    let box' := fBox env box
    pairWord (listLenW box).tail (pairWord stk.tail (pairWord (revAppendW box' revPref) suf))
  else if rem.isEmpty then
    pairWord [] (pairWord [] (pairWord revPref []))
  else
    let tok := fstWord rem
    let rest := sndWord rem
    pairWord [] (pairWord (pushDepth1FlagsW tok stk.tail) (pairWord (pairWord tok revPref) rest))

/-- Capped word-level depth-`1` modal-box mapper with parameter environment `env` and cap `capBits`. -/
def mapDepth1BoxesTokCapEnvW (capBits env : Word) (fBox : Word → Word → Word) (ts : Word) : Word :=
  let res := Nat.iterate (fun a => capGuardW capBits (mapDepth1StepEnvW fBox env a) a)
    (listLenW ts).length (pairWord [] (pairWord [false] (pairWord [] ts)))
  revListW (fstWord (sndWord (sndWord res)))

/-- Capped word-level depth-`1` modal-box mapper realizing `mapDepth1BoxesToks`. -/
def mapDepth1BoxesTokCapW (capBits : Word) (fTokW : Word → Word) (ts : Word) : Word :=
  mapDepth1BoxesTokCapEnvW capBits [] (fun _ box => fTokW box) ts

private theorem core_mapDepth1StepEnvW {fBox : Word → Word → Word}
    (hf : CorePolyTimeFn (fun p => fBox (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun p => mapDepth1StepEnvW fBox (fstWord p) (sndWord p)) := by
  have henv := core_fst
  have hacc := core_snd
  have hskip := core_fst_of hacc
  have hs1 := core_snd_of hacc
  have hstk := core_fst_of hs1
  have hs2 := core_snd_of hs1
  have hrp := core_fst_of hs2
  have hrm := core_snd_of hs2
  have hsp := core_splitSubtree hrm
  have hbox := core_fst_of hsp
  have hsuf := core_snd_of hsp
  have hbox' : CorePolyTimeFn (fun x =>
      fBox (fstWord x) (fstWord (splitSubtreeW (sndWord (sndWord (sndWord (sndWord x))))))) :=
    (core_comp hf (core_pair henv hbox)).of_eq fun x => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hboxBranch :=
    core_pair (core_tailW_of (core_listLen hbox))
      (core_pair (core_tailW_of hstk) (core_pair (core_revAppend hbox' hrp) hsuf))
  have hfalseBranch :=
    core_iteBool (core_isNil_of hrm)
      (core_pair (core_const []) (core_pair (core_const []) (core_pair hrp (core_const []))))
      (core_pair (core_const [])
        (core_pair (core_pushDepth1Flags (core_fst_of hrm) (core_tailW_of hstk))
          (core_pair (core_pair (core_fst_of hrm) hrp) (core_snd_of hrm))))
  exact (core_iteBool (core_isNonEmpty hskip) (core_pair (core_tailW_of hskip) hs1)
    (core_iteBool (core_isNil_of hstk) hacc
      (core_iteBool (core_headD_bit hstk) hboxBranch hfalseBranch))).of_eq fun _ => rfl

/-- `mapDepth1BoxesTokCapEnvW` combinator in `CorePolyTimeFn`. -/
theorem core_mapDepth1BoxesTokCapEnvW {fcap fenv fts : Word → Word} {fBox : Word → Word → Word}
    (hcap : CorePolyTimeFn fcap) (henv : CorePolyTimeFn fenv)
    (hf : CorePolyTimeFn (fun p => fBox (fstWord p) (sndWord p))) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => mapDepth1BoxesTokCapEnvW (fcap x) (fenv x) fBox (fts x)) := by
  have hst0 := core_mapDepth1StepEnvW hf
  have hst0_p : CorePolyTimeFn (fun p =>
      mapDepth1StepEnvW fBox (fstWord (sndWord (sndWord p))) (fstWord p)) :=
    (core_comp hst0 (core_pair (core_fst_of (core_snd_of core_snd)) core_fst)).of_eq
      fun p => by simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun p =>
      capGuardW (fstWord (sndWord p))
        (mapDepth1StepEnvW fBox (fstWord (sndWord (sndWord p))) (fstWord p)) (fstWord p)) :=
    core_capGuard (core_fst_of core_snd) hst0_p core_fst
  have hloop := core_iter_env
    (xsFn := fun u => listLenW (sndWord (sndWord u)))
    (initFn := fun u => pairWord [] (pairWord [false] (pairWord [] (sndWord (sndWord u)))))
    (step := fun a u => capGuardW (fstWord u) (mapDepth1StepEnvW fBox (fstWord (sndWord u)) a) a)
    (core_listLen (core_snd_of core_snd))
    (core_pair (core_const []) (core_pair (core_const [false]) (core_pair (core_const []) (core_snd_of core_snd))))
    hstep (fun u acc => acc.length ≤ (fstWord u).length + (sndWord (sndWord u)).length + 5) 5 1
    (fun u => by simp only [pairWord_length, List.length_nil, List.length_singleton]; omega)
    (fun u acc h => by
      have hu := pairWord_decomp_le u
      have hu2 := pairWord_decomp_le (sndWord u)
      refine ⟨by rw [Nat.pow_one]; omega, ?_⟩
      have hc := capGuardW_len_le (fstWord u) (mapDepth1StepEnvW fBox (fstWord (sndWord u)) acc) acc
      exact Nat.le_trans hc (Nat.max_le.mpr ⟨by omega, h⟩))
  have hbase : CorePolyTimeFn (fun u =>
      mapDepth1BoxesTokCapEnvW (fstWord u) (fstWord (sndWord u)) fBox (sndWord (sndWord u))) :=
    (core_revList (core_fst_of (core_snd_of (core_snd_of hloop)))).of_eq fun _ => rfl
  exact (core_comp hbase (core_pair hcap (core_pair henv hts))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-- `mapDepth1BoxesTokCapW` combinator in `CorePolyTimeFn`. -/
theorem core_mapDepth1BoxesTokCapW {fcap fts : Word → Word} {fTokW : Word → Word}
    (hcap : CorePolyTimeFn fcap) (hf : CorePolyTimeFn fTokW) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => mapDepth1BoxesTokCapW (fcap x) fTokW (fts x)) :=
  (core_mapDepth1BoxesTokCapEnvW hcap (core_const []) (core_comp hf core_snd) hts).of_eq
    fun _ => rfl

private def encM1St (st : Nat × List Bool × List LLLTok × List LLLTok) : Word :=
  pairWord (encNat st.1) (pairWord st.2.1 (pairWord (encTokList st.2.2.1) (encTokList st.2.2.2)))

private theorem encM1St_length (st : Nat × List Bool × List LLLTok × List LLLTok) :
    (encM1St st).length = 2 * st.1 + 2 * st.2.1.length +
      2 * (encTokList st.2.2.1).length + (encTokList st.2.2.2).length + 3 := by
  simp only [encM1St, pairWord_length, encNat, List.length_replicate]; omega

private theorem encM1St_cap_step_skip (C : Nat) (env : Word) (fBox : Word → Word → Word)
    (stk : List Bool) (rp rm : List LLLTok) :
    ∀ n : Nat,
      2 * n + 2 * stk.length + 2 * (encTokList rp).length + (encTokList rm).length + 3 ≤ C →
      Nat.iterate (fun a => capGuardW (encNat C) (mapDepth1StepEnvW fBox env a) a) n
        (encM1St (n, stk, rp, rm)) = encM1St (0, stk, rp, rm)
  | 0, _ => rfl
  | n + 1, hle => by
      rw [Function.iterate_succ_apply]
      have hnxt : mapDepth1StepEnvW fBox env (encM1St (n + 1, stk, rp, rm)) =
          encM1St (n, stk, rp, rm) := by
        simp only [encM1St, mapDepth1StepEnvW, encNat, List.replicate_succ, fstWord_pairWord,
          sndWord_pairWord, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.tail_cons]
      have hnl : (encM1St (n, stk, rp, rm)).length ≤ (encNat C).length := by
        simp only [encM1St_length, encNat, List.length_replicate]; omega
      have hcap : capGuardW (encNat C) (mapDepth1StepEnvW fBox env (encM1St (n + 1, stk, rp, rm)))
          (encM1St (n + 1, stk, rp, rm)) = encM1St (n, stk, rp, rm) := by
        rw [hnxt]; exact capGuardW_of_le hnl
      rw [hcap]
      exact encM1St_cap_step_skip C env fBox stk rp rm n (by omega)

mutual
  /-- Predicate asserting `Pbox` on every immediate depth-`1` box body in an `LLLTerm`. -/
  def AllDepth1Boxes (Pbox : LLLTerm → Prop) : LLLTerm → Prop
    | .var _ | .unitVal => True
    | .letUnit s b | .app s b | .pair s b | .letPair s b | .weakenBang s b | .contractBang s b =>
        AllDepth1Boxes Pbox s ∧ AllDepth1Boxes Pbox b
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ => AllDepth1Boxes Pbox b
    | .caseSum env s u1 u2 =>
        AllDepth1BoxesList Pbox env ∧ AllDepth1Boxes Pbox s ∧
          AllDepth1Boxes Pbox u1 ∧ AllDepth1Boxes Pbox u2
    | .lightProm arg? b => AllDepth1BoxesOpt Pbox arg? ∧ Pbox b
    | .paraProm args b => AllDepth1BoxesList Pbox args ∧ Pbox b

  /-- Optional subterm version of `AllDepth1Boxes`. -/
  def AllDepth1BoxesOpt (Pbox : LLLTerm → Prop) : Option LLLTerm → Prop
    | none => True
    | some t => AllDepth1Boxes Pbox t

  /-- List version of `AllDepth1Boxes`. -/
  def AllDepth1BoxesList (Pbox : LLLTerm → Prop) : List LLLTerm → Prop
    | [] => True
    | t :: ts => AllDepth1Boxes Pbox t ∧ AllDepth1BoxesList Pbox ts
end

private theorem allDepth1Boxes_of_hasLLLType :
    (∀ {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}, HasLLLType Γ t A →
      ∀ S D, termSize t ≤ S → boxDepth t ≤ D →
      AllDepth1Boxes (fun b => ∃ Γb Bb, HasLLLType Γb b Bb ∧ Γb.length ≤ S ∧
        termSize b ≤ S ∧ boxDepth b + 1 ≤ D) t) ∧
    (∀ {Γ : LinCtx} {ts : List LLLTerm} {As : List LLLTy}, HasLLLTypeList Γ ts As →
      ∀ S D, termSizeList ts ≤ S → boxDepthList ts ≤ D →
      AllDepth1BoxesList (fun b => ∃ Γb Bb, HasLLLType Γb b Bb ∧ Γb.length ≤ S ∧
        termSize b ≤ S ∧ boxDepth b + 1 ≤ D) ts) := by
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _; trivial
  · intro _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _ _ _ ihs ihb S D hS hD
    simp only [termSize, boxDepth, Nat.max_le] at hS hD
    exact ⟨ihs S D (by omega) hD.1, ihb S D (by omega) hD.2⟩
  · intro _ _ _ _ _ ihb S D hS hD
    simp only [termSize, boxDepth] at hS hD
    exact ihb S D (by omega) hD
  · intro _ _ _ _ _ _ _ _ _ _ ihf iha S D hS hD
    simp only [termSize, boxDepth, Nat.max_le] at hS hD
    exact ⟨ihf S D (by omega) hD.1, iha S D (by omega) hD.2⟩
  · intro _ _ _ _ _ _ _ _ _ _ iha ihb S D hS hD
    simp only [termSize, boxDepth, Nat.max_le] at hS hD
    exact ⟨iha S D (by omega) hD.1, ihb S D (by omega) hD.2⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ ihs ihb S D hS hD
    simp only [termSize, boxDepth, Nat.max_le] at hS hD
    exact ⟨ihs S D (by omega) hD.1, ihb S D (by omega) hD.2⟩
  · intro _ _ _ _ _ ihv S D hS hD
    simp only [termSize, boxDepth] at hS hD
    exact ihv S D (by omega) hD
  · intro _ _ _ _ _ ihv S D hS hD
    simp only [termSize, boxDepth] at hS hD
    exact ihv S D (by omega) hD
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihe ihs ih1 ih2 S D hS hD
    simp only [termSize, boxDepth, Nat.max_le] at hS hD
    exact ⟨ihe S D (by omega) hD.1.1, ihs S D (by omega) hD.1.2,
      ih1 S D (by omega) hD.2.1, ih2 S D (by omega) hD.2.2⟩
  · intro _ _ _ _ ihb S D hS hD
    simp only [termSize, boxDepth] at hS hD
    exact ihb S D (by omega) hD
  · intro _ _ _ _ _ ihf S D hS hD
    simp only [termSize, boxDepth] at hS hD
    exact ihf S D (by omega) hD
  · intro _ _ b hb _ S D hS hD
    simp only [termSize, termSizeOpt, boxDepth, boxDepthOpt] at hS hD
    exact ⟨trivial, ⟨[], _, hb, by simp, by omega, by omega⟩⟩
  · intro _ _ _ s b hs hb ihs _ S D hS hD
    simp only [termSize, termSizeOpt, boxDepth, boxDepthOpt, Nat.max_le] at hS hD
    exact ⟨ihs S D (by omega) hD.1, ⟨[some _], _, hb, by simp; have := termSize_pos s; omega,
      by omega, by omega⟩⟩
  · intro _ Bs C args b hargs hb iha _ S D hS hD
    have hlen : args.length = Bs.length := by simpa [List.length_map] using hargs.length_eq
    have hla_all : ∀ xs : List LLLTerm, xs.length ≤ termSizeList xs := fun xs => by
      induction xs with
      | nil => exact Nat.le_refl _
      | cons hd _ ih => have := termSize_pos hd; simp [termSizeList]; omega
    have hla := hla_all args
    simp only [termSize, boxDepth, Nat.max_le] at hS hD
    exact ⟨iha S D (by omega) hD.1, ⟨Bs.map (fun p => some p.2), C, hb,
      by simp [← hlen]; omega, by omega, by omega⟩⟩
  · intro _ _ _ _ _ _ _ _ _ _ ihs ihb S D hS hD
    simp only [termSize, boxDepth, Nat.max_le] at hS hD
    exact ⟨ihs S D (by omega) hD.1, ihb S D (by omega) hD.2⟩
  · intro _ _ _ _ _ _ _ _ _ _ ihs ihb S D hS hD
    simp only [termSize, boxDepth, Nat.max_le] at hS hD
    exact ⟨ihs S D (by omega) hD.1, ihb S D (by omega) hD.2⟩
  · intro _ _ _ _ _; trivial
  · intro _ _ _ _ _ _ _ _ _ _ iht ihts S D hS hD
    simp only [termSizeList, boxDepthList, Nat.max_le] at hS hD
    exact ⟨iht S D (by omega) hD.1, ihts S D (by omega) hD.2⟩

private theorem mapDepth1BoxesTokCapEnvW_enc_all (C : Nat) (env : Word) (fBox : Word → Word → Word)
    (f : LLLTerm → LLLTerm) (Pbox : LLLTerm → Prop)
    (hf : ∀ b, Pbox b → fBox env (encTokList (toToks b)) = encTokList (toToks (f b)))
    (M_stk M_out M_in : Nat)
    (hC : 3 * M_in + 2 * M_stk + 2 * M_out + 3 ≤ C) :
    let stepW := fun a => capGuardW (encNat C) (mapDepth1StepEnvW fBox env a) a
    (∀ u : LLLTerm, AllDepth1Boxes Pbox u → ∀ stk rp suf,
      stk.length + (toToks u).length ≤ M_stk →
      (encTokList rp).length + (encTokList (toToks (mapDepth1Boxes f u))).length ≤ M_out →
      (encTokList (toToks u)).length + (encTokList suf).length ≤ M_in →
      Nat.iterate stepW (toToks u).length (encM1St (0, false :: stk, rp, toToks u ++ suf)) =
        encM1St (0, stk, (toToks (mapDepth1Boxes f u)).reverse ++ rp, suf)) ∧
    (∀ o : Option LLLTerm, ∀ s, o = some s → AllDepth1BoxesOpt Pbox o → ∀ stk rp suf,
      stk.length + (toToks s).length ≤ M_stk →
      (encTokList rp).length + (encTokList (toToks (mapDepth1Boxes f s))).length ≤ M_out →
      (encTokList (toToks s)).length + (encTokList suf).length ≤ M_in →
      Nat.iterate stepW (toToks s).length (encM1St (0, false :: stk, rp, toToks s ++ suf)) =
        encM1St (0, stk, (toToks (mapDepth1Boxes f s)).reverse ++ rp, suf)) ∧
    (∀ ts : List LLLTerm, AllDepth1BoxesList Pbox ts → ∀ stk rp suf,
      stk.length + (toToksList ts).length ≤ M_stk →
      (encTokList rp).length + (encTokList (toToksList (mapDepth1BoxesList f ts))).length ≤ M_out →
      (encTokList (toToksList ts)).length + (encTokList suf).length ≤ M_in →
      Nat.iterate stepW (toToksList ts).length
        (encM1St (0, List.replicate ts.length false ++ stk, rp, toToksList ts ++ suf)) =
        encM1St (0, stk, (toToksList (mapDepth1BoxesList f ts)).reverse ++ rp, suf)) := by
  intro stepW
  have hiter_add : ∀ a b st,
      Nat.iterate stepW (a + b) st = Nat.iterate stepW b (Nat.iterate stepW a st) := fun a b st => by
    rw [Nat.add_comm a b, Function.iterate_add_apply]
  have hbox : ∀ (b : LLLTerm), Pbox b → ∀ (stk : List Bool) (rp suf : List LLLTok),
      stk.length + 1 ≤ M_stk →
      (encTokList rp).length + (encTokList (toToks (f b))).length ≤ M_out →
      (encTokList (toToks b)).length + (encTokList suf).length ≤ M_in →
      Nat.iterate stepW (toToks b).length (encM1St (0, true :: stk, rp, toToks b ++ suf)) =
        encM1St (0, stk, (toToks (f b)).reverse ++ rp, suf) := by
    intro b hpb stk rp suf hms hmo hmi
    have hpos : 1 ≤ (toToks b).length := by rw [toToks_length_all.1]; exact termSize_pos b
    have hlen : (toToks b).length = ((toToks b).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have htail : (encNat (toToks b).length).tail = encNat ((toToks b).length - 1) := by
      rw [hlen]; rfl
    have hbin_le : (toToks b).length ≤ (encTokList (toToks b)).length := toToks_len_le_encTokList _
    have hnext : mapDepth1StepEnvW fBox env (encM1St (0, true :: stk, rp, toToks b ++ suf)) =
        encM1St ((toToks b).length - 1, stk, (toToks (f b)).reverse ++ rp, suf) := by
      dsimp only [encM1St, mapDepth1StepEnvW]
      have he0 : encNat 0 = [] := rfl
      rw [he0]
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons, List.tail_cons]
      rw [splitSubtreeW_enc, fstWord_pairWord, sndWord_pairWord, hf b hpb]
      simp only [encTokList, listLenW_encWordList, List.length_map, htail,
        revAppendW_encWordList, ← List.map_reverse, ← List.map_append]
    have hlen_next : (encM1St ((toToks b).length - 1, stk, (toToks (f b)).reverse ++ rp, suf)).length ≤
        C := by
      simp only [encM1St_length, encTokList_append_len, encTokList_reverse_len]
      omega
    have hst1 : stepW (encM1St (0, true :: stk, rp, toToks b ++ suf)) =
        encM1St ((toToks b).length - 1, stk, (toToks (f b)).reverse ++ rp, suf) := by
      dsimp only [stepW]; rw [hnext]; exact capGuardW_of_le (by rw [encNat, List.length_replicate]; exact hlen_next)
    rw [hlen, Function.iterate_add_apply, Function.iterate_one, hst1]
    exact encM1St_cap_step_skip C env fBox stk ((toToks (f b)).reverse ++ rp) suf
      ((toToks b).length - 1) (by rw [encM1St_length] at hlen_next; exact hlen_next)
  have hhead : ∀ (u : LLLTerm) (tok : LLLTok) (body outBody : List LLLTok)
      (stk : List Bool) (rp suf : List LLLTok),
      toToks u = tok :: body →
      toToks (mapDepth1Boxes f u) = tok :: outBody →
      stk.length + (toToks u).length ≤ M_stk →
      (encTokList rp).length + (encTokList (toToks (mapDepth1Boxes f u))).length ≤ M_out →
      (encTokList (toToks u)).length + (encTokList suf).length ≤ M_in →
      (pushDepth1Flags tok stk).length ≤ M_stk →
      Nat.iterate stepW body.length
        (encM1St (0, pushDepth1Flags tok stk, tok :: rp, body ++ suf)) =
        encM1St (0, stk, outBody.reverse ++ (tok :: rp), suf) →
      Nat.iterate stepW (toToks u).length (encM1St (0, false :: stk, rp, toToks u ++ suf)) =
        encM1St (0, stk, (toToks (mapDepth1Boxes f u)).reverse ++ rp, suf) := by
    intro u tok body outBody stk rp suf htoks hout hms hmo hmi hpf hcont
    have hlen : (toToks u).length = body.length + 1 := by rw [htoks, List.length_cons]
    have hnext : mapDepth1StepEnvW fBox env (encM1St (0, false :: stk, rp, toToks u ++ suf)) =
        encM1St (0, pushDepth1Flags tok stk, tok :: rp, body ++ suf) := by
      dsimp only [encM1St, mapDepth1StepEnvW]
      have he0 : encNat 0 = [] := rfl
      rw [he0, htoks, List.cons_append, encTokList_cons_eq]
      simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.headD_cons,
        pairWord_isEmpty_eq_false, List.tail_cons, pushDepth1FlagsW_enc, encTokList_cons_eq]
    have hlen_in : (encTokList (body ++ suf)).length ≤ M_in := by
      rw [← encTokList_append_len, htoks, List.cons_append, encTokList_cons_eq, pairWord_length] at hmi
      omega
    have hlen_out : (encTokList (tok :: rp)).length ≤ M_out := by
      rw [hout, encTokList_cons_eq, pairWord_length] at hmo
      rw [encTokList_cons_eq, pairWord_length]
      omega
    have hlen_next : (encM1St (0, pushDepth1Flags tok stk, tok :: rp, body ++ suf)).length ≤ C := by
      simp only [encM1St_length]; omega
    have hst1 : stepW (encM1St (0, false :: stk, rp, toToks u ++ suf)) =
        encM1St (0, pushDepth1Flags tok stk, tok :: rp, body ++ suf) := by
      dsimp only [stepW]; rw [hnext]; exact capGuardW_of_le (by rw [encNat, List.length_replicate]; exact hlen_next)
    rw [hlen, Function.iterate_add_apply, Function.iterate_one, hst1, hcont, hout, List.reverse_cons,
      List.append_assoc, List.singleton_append]
  have hlen_pos : ∀ x : LLLTerm, 1 ≤ (toToks x).length := fun x => by
    rw [toToks_length_all.1]; exact termSize_pos x
  have hlen_list_ge : ∀ xs : List LLLTerm, xs.length ≤ (toToksList xs).length := by
    intro xs; induction xs with
    | nil => exact Nat.le_refl _
    | cons a as ih => have := hlen_pos a; simp [toToksList]; omega
  refine lllTerm_inductWithList
    (P := fun u => AllDepth1Boxes Pbox u → ∀ stk rp suf,
      stk.length + (toToks u).length ≤ M_stk →
      (encTokList rp).length + (encTokList (toToks (mapDepth1Boxes f u))).length ≤ M_out →
      (encTokList (toToks u)).length + (encTokList suf).length ≤ M_in →
      Nat.iterate stepW (toToks u).length (encM1St (0, false :: stk, rp, toToks u ++ suf)) =
        encM1St (0, stk, (toToks (mapDepth1Boxes f u)).reverse ++ rp, suf))
    (Popt := fun o => ∀ s, o = some s → AllDepth1BoxesOpt Pbox o → ∀ stk rp suf,
      stk.length + (toToks s).length ≤ M_stk →
      (encTokList rp).length + (encTokList (toToks (mapDepth1Boxes f s))).length ≤ M_out →
      (encTokList (toToks s)).length + (encTokList suf).length ≤ M_in →
      Nat.iterate stepW (toToks s).length (encM1St (0, false :: stk, rp, toToks s ++ suf)) =
        encM1St (0, stk, (toToks (mapDepth1Boxes f s)).reverse ++ rp, suf))
    (Plist := fun ts => AllDepth1BoxesList Pbox ts → ∀ stk rp suf,
      stk.length + (toToksList ts).length ≤ M_stk →
      (encTokList rp).length + (encTokList (toToksList (mapDepth1BoxesList f ts))).length ≤ M_out →
      (encTokList (toToksList ts)).length + (encTokList suf).length ≤ M_in →
      Nat.iterate stepW (toToksList ts).length
        (encM1St (0, List.replicate ts.length false ++ stk, rp, toToksList ts ++ suf)) =
        encM1St (0, stk, (toToksList (mapDepth1BoxesList f ts)).reverse ++ rp, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _ stk rp suf hms hmo hmi
    exact hhead (.var i) (.var i) [] [] stk rp suf rfl rfl hms hmo hmi (by simp [pushDepth1Flags]; omega) rfl
  · intro _ stk rp suf hms hmo hmi
    exact hhead .unitVal .unitVal [] [] stk rp suf rfl rfl hms hmo hmi (by simp [pushDepth1Flags]; omega) rfl
  · intro s b ihs ihb ⟨hs, hb⟩ stk rp suf hms hmo hmi
    have hsb := hlen_pos s; have hbb := hlen_pos b
    refine hhead (.letUnit s b) .letUnit (toToks s ++ toToks b)
      (toToks (mapDepth1Boxes f s) ++ toToks (mapDepth1Boxes f b)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    rw [List.length_append, hiter_add, List.append_assoc,
      ihs hs (false :: stk) (.letUnit :: rp) (toToks b ++ suf)
        (by simp [toToks, List.length_cons] at hms ⊢; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      ihb hb stk ((toToks (mapDepth1Boxes f s)).reverse ++ .letUnit :: rp) suf
        (by simp [toToks] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
    simp [List.reverse_append, List.append_assoc]
  · intro ty b ihb hb stk rp suf hms hmo hmi
    refine hhead (.lam ty b) .lam (toToks b) (toToks (mapDepth1Boxes f b)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    exact ihb hb stk (.lam :: rp) suf (by simp [toToks] at hms; omega)
      (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, pairWord_length] at hmo ⊢; omega)
      (by simp only [toToks, encTokList_cons_eq, pairWord_length] at hmi ⊢; omega)
  · intro fn a ihf iha ⟨hf', ha⟩ stk rp suf hms hmo hmi
    have hfb := hlen_pos fn; have hab := hlen_pos a
    refine hhead (.app fn a) .app (toToks fn ++ toToks a)
      (toToks (mapDepth1Boxes f fn) ++ toToks (mapDepth1Boxes f a)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    rw [List.length_append, hiter_add, List.append_assoc,
      ihf hf' (false :: stk) (.app :: rp) (toToks a ++ suf)
        (by simp [toToks, List.length_cons] at hms ⊢; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      iha ha stk ((toToks (mapDepth1Boxes f fn)).reverse ++ .app :: rp) suf
        (by simp [toToks] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
    simp [List.reverse_append, List.append_assoc]
  · intro a b iha ihb ⟨ha, hb⟩ stk rp suf hms hmo hmi
    have hab := hlen_pos a; have hbb := hlen_pos b
    refine hhead (.pair a b) .pair (toToks a ++ toToks b)
      (toToks (mapDepth1Boxes f a) ++ toToks (mapDepth1Boxes f b)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    rw [List.length_append, hiter_add, List.append_assoc,
      iha ha (false :: stk) (.pair :: rp) (toToks b ++ suf)
        (by simp [toToks, List.length_cons] at hms ⊢; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      ihb hb stk ((toToks (mapDepth1Boxes f a)).reverse ++ .pair :: rp) suf
        (by simp [toToks] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
    simp [List.reverse_append, List.append_assoc]
  · intro s b ihs ihb ⟨hs, hb⟩ stk rp suf hms hmo hmi
    have hsb := hlen_pos s; have hbb := hlen_pos b
    refine hhead (.letPair s b) .letPair (toToks s ++ toToks b)
      (toToks (mapDepth1Boxes f s) ++ toToks (mapDepth1Boxes f b)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    rw [List.length_append, hiter_add, List.append_assoc,
      ihs hs (false :: stk) (.letPair :: rp) (toToks b ++ suf)
        (by simp [toToks, List.length_cons] at hms ⊢; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      ihb hb stk ((toToks (mapDepth1Boxes f s)).reverse ++ .letPair :: rp) suf
        (by simp [toToks] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
    simp [List.reverse_append, List.append_assoc]
  · intro ty v ihv hv stk rp suf hms hmo hmi
    refine hhead (.inl ty v) .inl (toToks v) (toToks (mapDepth1Boxes f v)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    exact ihv hv stk (.inl :: rp) suf (by simp [toToks] at hms; omega)
      (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, pairWord_length] at hmo ⊢; omega)
      (by simp only [toToks, encTokList_cons_eq, pairWord_length] at hmi ⊢; omega)
  · intro ty v ihv hv stk rp suf hms hmo hmi
    refine hhead (.inr ty v) .inr (toToks v) (toToks (mapDepth1Boxes f v)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    exact ihv hv stk (.inr :: rp) suf (by simp [toToks] at hms; omega)
      (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, pairWord_length] at hmo ⊢; omega)
      (by simp only [toToks, encTokList_cons_eq, pairWord_length] at hmi ⊢; omega)
  · intro env s u1 u2 ihe ihs ih1 ih2 ⟨he, hs, h1, h2⟩ stk rp suf hms hmo hmi
    have henvl : env.length ≤ (toToksList env).length := hlen_list_ge env
    have hsp := hlen_pos s; have h1p := hlen_pos u1; have h2p := hlen_pos u2
    have hml_eq : (mapDepth1BoxesList f env).length = env.length := by
      clear * -; induction env with | nil => rfl | cons _ _ ih => simp [mapDepth1BoxesList, ih]
    refine hhead (.caseSum env s u1 u2) (.caseSum env.length)
      (toToks s ++ toToksList env ++ toToks u1 ++ toToks u2)
      (toToks (mapDepth1Boxes f s) ++ toToksList (mapDepth1BoxesList f env) ++
        toToks (mapDepth1Boxes f u1) ++ toToks (mapDepth1Boxes f u2))
      stk rp suf (by simp [toToks, List.append_assoc])
      (by simp [mapDepth1Boxes, toToks, hml_eq, List.append_assoc]) hms hmo hmi
      (by simp only [pushDepth1Flags, List.length_append, List.length_replicate]
          simp only [toToks, List.length_cons, List.length_append] at hms; omega) ?_
    rw [pushDepth1Flags_caseSum_local]
    simp only [List.length_append, Nat.add_assoc, List.append_assoc]
    rw [hiter_add (toToks s).length,
      ihs hs (List.replicate env.length false ++ (false :: false :: stk)) (.caseSum env.length :: rp)
        (toToksList env ++ (toToks u1 ++ (toToks u2 ++ suf)))
        (by simp only [List.length_append, List.length_replicate, List.length_cons]
            simp only [toToks, List.length_cons, List.length_append] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, hml_eq, encTokList_cons_eq, encTokList_append_len,
              pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      hiter_add (toToksList env).length,
      ihe he (false :: false :: stk) ((toToks (mapDepth1Boxes f s)).reverse ++ .caseSum env.length :: rp)
        (toToks u1 ++ (toToks u2 ++ suf))
        (by simp only [List.length_cons]; simp only [toToks, List.length_cons, List.length_append] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, hml_eq, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      hiter_add (toToks u1).length,
      ih1 h1 (false :: stk) ((toToksList (mapDepth1BoxesList f env)).reverse ++
          ((toToks (mapDepth1Boxes f s)).reverse ++ .caseSum env.length :: rp)) (toToks u2 ++ suf)
        (by simp only [List.length_cons]; simp only [toToks, List.length_cons, List.length_append] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, hml_eq, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      ih2 h2 stk ((toToks (mapDepth1Boxes f u1)).reverse ++
          ((toToksList (mapDepth1BoxesList f env)).reverse ++
          ((toToks (mapDepth1Boxes f s)).reverse ++ .caseSum env.length :: rp))) suf
        (by simp only [toToks, List.length_cons, List.length_append] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, hml_eq, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
    simp [List.reverse_append, List.append_assoc]
  · intro b ihb hb stk rp suf hms hmo hmi
    refine hhead (.tLam b) .tLam (toToks b) (toToks (mapDepth1Boxes f b)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    exact ihb hb stk (.tLam :: rp) suf (by simp [toToks] at hms; omega)
      (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, pairWord_length] at hmo ⊢; omega)
      (by simp only [toToks, encTokList_cons_eq, pairWord_length] at hmi ⊢; omega)
  · intro fn ty ihf hf' stk rp suf hms hmo hmi
    refine hhead (.tApp fn ty) .tApp (toToks fn) (toToks (mapDepth1Boxes f fn)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    exact ihf hf' stk (.tApp :: rp) suf (by simp [toToks] at hms; omega)
      (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, pairWord_length] at hmo ⊢; omega)
      (by simp only [toToks, encTokList_cons_eq, pairWord_length] at hmi ⊢; omega)
  · intro arg? b iha _ ⟨ha, hb⟩ stk rp suf hms hmo hmi
    cases arg? with
    | none =>
        refine hhead (.lightProm none b) .lightProm0 (toToks b) (toToks (f b)) stk rp suf rfl rfl
          hms hmo hmi (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
        dsimp only [pushDepth1Flags]
        exact hbox b hb stk (.lightProm0 :: rp) suf
          (by simp [toToks] at hms; omega)
          (by
            simp only [mapDepth1Boxes, mapDepth1BoxesOpt, toToks, encTokList_cons_eq,
              pairWord_length] at hmo ⊢
            omega)
          (by simp only [toToks, encTokList_cons_eq, pairWord_length] at hmi ⊢; omega)
    | some s =>
        have hbp := hlen_pos b
        refine hhead (.lightProm (some s) b) .lightProm1 (toToks s ++ toToks b)
          (toToks (mapDepth1Boxes f s) ++ toToks (f b)) stk rp suf rfl rfl hms hmo hmi
          (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
        dsimp only [pushDepth1Flags]
        rw [List.length_append, hiter_add, List.append_assoc,
          iha s rfl ha (true :: stk) (.lightProm1 :: rp) (toToks b ++ suf)
            (by simp [toToks, List.length_cons] at hms ⊢; omega)
            (by simp only [mapDepth1Boxes, mapDepth1BoxesOpt, toToks, encTokList_cons_eq,
                  encTokList_append_len, pairWord_length] at hmo ⊢; omega)
            (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
          hbox b hb stk ((toToks (mapDepth1Boxes f s)).reverse ++ .lightProm1 :: rp) suf
            (by simp [toToks] at hms; omega)
            (by simp only [mapDepth1Boxes, mapDepth1BoxesOpt, toToks, encTokList_cons_eq,
                  encTokList_append_len, encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
            (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
        simp [List.reverse_append, List.append_assoc]
  · intro args b iha _ ⟨ha, hb⟩ stk rp suf hms hmo hmi
    have hbp := hlen_pos b
    have hargsl := hlen_list_ge args
    have hml_eq : (mapDepth1BoxesList f args).length = args.length := by
      clear * -; induction args with | nil => rfl | cons _ _ ih => simp [mapDepth1BoxesList, ih]
    refine hhead (.paraProm args b) (.paraProm args.length) (toToksList args ++ toToks b)
      (toToksList (mapDepth1BoxesList f args) ++ toToks (f b)) stk rp suf rfl
      (by simp [mapDepth1Boxes, toToks, hml_eq]) hms hmo hmi
      (by simp only [pushDepth1Flags, List.length_append, List.length_replicate, List.length_cons]
          simp only [toToks, List.length_cons, List.length_append] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    rw [List.length_append, hiter_add, List.append_assoc,
      iha ha (true :: stk) (.paraProm args.length :: rp) (toToks b ++ suf)
        (by simp only [List.length_cons]; simp only [toToks, List.length_cons, List.length_append] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, hml_eq, encTokList_cons_eq, encTokList_append_len,
              pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      hbox b hb stk ((toToksList (mapDepth1BoxesList f args)).reverse ++ .paraProm args.length :: rp) suf
        (by simp only [toToks, List.length_cons, List.length_append] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, hml_eq, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
    simp [List.reverse_append, List.append_assoc]
  · intro s b ihs ihb ⟨hs, hb⟩ stk rp suf hms hmo hmi
    have hsb := hlen_pos s; have hbb := hlen_pos b
    refine hhead (.weakenBang s b) .weakenBang (toToks s ++ toToks b)
      (toToks (mapDepth1Boxes f s) ++ toToks (mapDepth1Boxes f b)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    rw [List.length_append, hiter_add, List.append_assoc,
      ihs hs (false :: stk) (.weakenBang :: rp) (toToks b ++ suf)
        (by simp [toToks, List.length_cons] at hms ⊢; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      ihb hb stk ((toToks (mapDepth1Boxes f s)).reverse ++ .weakenBang :: rp) suf
        (by simp [toToks] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
    simp [List.reverse_append, List.append_assoc]
  · intro s b ihs ihb ⟨hs, hb⟩ stk rp suf hms hmo hmi
    have hsb := hlen_pos s; have hbb := hlen_pos b
    refine hhead (.contractBang s b) .contractBang (toToks s ++ toToks b)
      (toToks (mapDepth1Boxes f s) ++ toToks (mapDepth1Boxes f b)) stk rp suf rfl rfl hms hmo hmi
      (by simp [pushDepth1Flags]; simp [toToks] at hms; omega) ?_
    dsimp only [pushDepth1Flags]
    rw [List.length_append, hiter_add, List.append_assoc,
      ihs hs (false :: stk) (.contractBang :: rp) (toToks b ++ suf)
        (by simp [toToks, List.length_cons] at hms ⊢; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega),
      ihb hb stk ((toToks (mapDepth1Boxes f s)).reverse ++ .contractBang :: rp) suf
        (by simp [toToks] at hms; omega)
        (by simp only [mapDepth1Boxes, toToks, encTokList_cons_eq, encTokList_append_len,
              encTokList_reverse_len, pairWord_length] at hmo ⊢; omega)
        (by simp only [toToks, encTokList_cons_eq, encTokList_append_len, pairWord_length] at hmi ⊢; omega)]
    simp [List.reverse_append, List.append_assoc]
  · intro s hs; cases hs
  · intro t iht s he ht; cases he; exact iht ht
  · intro _ stk rp suf _ _ _; rfl
  · intro t ts iht ihts ⟨ht, hts⟩ stk rp suf hms hmo hmi
    rw [toToksList, List.length_append, hiter_add]
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.append_assoc]
    have htsl := hlen_list_ge ts; have htp := hlen_pos t
    rw [iht ht (List.replicate ts.length false ++ stk) rp (toToksList ts ++ suf)
        (by simp only [List.length_append, List.length_replicate, toToksList, List.length_append] at hms ⊢; omega)
        (by simp only [mapDepth1BoxesList, toToksList, encTokList_append_len] at hmo ⊢; omega)
        (by simp only [toToksList, encTokList_append_len] at hmi ⊢; omega),
      ihts hts stk ((toToks (mapDepth1Boxes f t)).reverse ++ rp) suf
        (by simp only [toToksList, List.length_append] at hms ⊢; omega)
        (by simp only [mapDepth1BoxesList, toToksList, encTokList_append_len,
              encTokList_reverse_len] at hmo ⊢; omega)
        (by simp only [toToksList, encTokList_append_len] at hmi ⊢; omega)]
    simp [mapDepth1BoxesList, toToksList, List.reverse_append, List.append_assoc]

private theorem mapDepth1BoxesTokCapEnvW_enc (C : Nat) (env : Word) (fBox : Word → Word → Word)
    (f : LLLTerm → LLLTerm) (Pbox : LLLTerm → Prop)
    (hf : ∀ b, Pbox b → fBox env (encTokList (toToks b)) = encTokList (toToks (f b)))
    {t : LLLTerm} (hp : AllDepth1Boxes Pbox t)
    (hC : 5 * (encTokList (toToks t)).length +
      2 * (encTokList (toToks (mapDepth1Boxes f t))).length + 7 ≤ C) :
    mapDepth1BoxesTokCapEnvW (encNat C) env fBox (encTokList (toToks t)) =
      encTokList (toToks (mapDepth1Boxes f t)) := by
  have hle : (toToks t).length ≤ (encTokList (toToks t)).length := toToks_len_le_encTokList _
  have hsim := (mapDepth1BoxesTokCapEnvW_enc_all C env fBox f Pbox hf
    (1 + (encTokList (toToks t)).length)
    (encTokList (toToks (mapDepth1Boxes f t))).length
    (encTokList (toToks t)).length (by omega)).1
    t hp [] [] [] (by simp only [List.length_nil]; omega)
    (by simp [encTokList, encWordList]) (by simp [encTokList, encWordList])
  unfold mapDepth1BoxesTokCapEnvW
  have hlen : (listLenW (encTokList (toToks t))).length = (toToks t).length := by
    simp [encTokList, listLenW_encWordList, encNat]
  rw [hlen]
  have h0 : pairWord [] (pairWord [false] (pairWord [] (encTokList (toToks t)))) =
      encM1St (0, [false], [], toToks t) := rfl
  rw [h0]
  have hsim' : Nat.iterate (fun a => capGuardW (encNat C) (mapDepth1StepEnvW fBox env a) a)
      (toToks t).length (encM1St (0, [false], [], toToks t)) =
      encM1St (0, [], (toToks (mapDepth1Boxes f t)).reverse, []) := by
    simpa [List.append_nil] using hsim
  rw [hsim']
  simp only [encM1St, fstWord_pairWord, sndWord_pairWord, encTokList, revListW_encWordList,
    ← List.map_reverse, List.reverse_reverse]

/-- Capped word-level depth-`0` normalizer (`Phase 0a` followed by `Phase 0b`). -/
def normDepth0TokCapW (capBits gas ts : Word) : Word :=
  let stepA := fun a => capGuardW capBits (step0TokW true false a) a
  let stepB := fun a => capGuardW capBits (step0TokW false true a) a
  Nat.iterate stepB gas.length (Nat.iterate stepA gas.length ts)

/-- `normDepth0TokCapW` combinator in `CorePolyTimeFn`. -/
theorem core_normDepth0TokCap {fcap fgas fts : Word → Word}
    (hcap : CorePolyTimeFn fcap) (hgas : CorePolyTimeFn fgas) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => normDepth0TokCapW (fcap x) (fgas x) (fts x)) := by
  have makePhase : ∀ hasA hasB, CorePolyTimeFn (fun u =>
      Nat.iterate (fun a => capGuardW (fstWord u) (step0TokW hasA hasB a) a)
        (fstWord (sndWord u)).length (sndWord (sndWord u))) := fun hasA hasB => by
    have hstep := core_capGuard (core_fst_of core_snd) (core_step0Tok hasA hasB core_fst) core_fst
    exact core_iter_env (xsFn := fun u => fstWord (sndWord u)) (initFn := fun u => sndWord (sndWord u))
      (step := fun a u => capGuardW (fstWord u) (step0TokW hasA hasB a) a)
      (core_fst_of core_snd) (core_snd_of core_snd) hstep
      (fun u acc => acc.length ≤ (fstWord u).length + (sndWord (sndWord u)).length) 2 1
      (fun u => Nat.le_add_left _ _)
      (fun u acc h => by
        have hu := pairWord_decomp_le u
        have hu2 := pairWord_decomp_le (sndWord u)
        refine ⟨by rw [Nat.pow_one]; omega, ?_⟩
        exact Nat.le_trans (capGuardW_len_le _ _ _) (Nat.max_le.mpr ⟨by omega, h⟩))
  have hA := makePhase true false
  have hB := makePhase false true
  have hAB : CorePolyTimeFn (fun u =>
      normDepth0TokCapW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) :=
    (core_comp hB (core_pair core_fst (core_pair (core_fst_of core_snd) hA))).of_eq fun u => by
      simp only [normDepth0TokCapW, fstWord_pairWord, sndWord_pairWord]
  exact (core_comp hAB (core_pair hcap (core_pair hgas hts))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private theorem iter_rawStep0a_all :
    ∀ (k : Nat) {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}, HasLLLType Γ t A →
      let u := Nat.iterate (rawStep0 true false) k t
      HasLLLType Γ u A ∧ termSize u ≤ termSize t ∧ boxDepth u ≤ boxDepth t
  | 0, _, t, _, ht => ⟨ht, Nat.le_refl _, Nat.le_refl _⟩
  | k + 1, Γ, t, A, ht => by
      rw [Function.iterate_succ_apply']
      obtain ⟨hu, hsz, hbd⟩ := iter_rawStep0a_all k ht
      rw [show rawStep0 true false (Nat.iterate (rawStep0 true false) k t) =
        (rawFindStep0? true false (Nat.iterate (rawStep0 true false) k t)).getD
          (Nat.iterate (rawStep0 true false) k t) from rfl]
      cases hf : rawFindStep0? true false (Nat.iterate (rawStep0 true false) k t) with
      | none => exact ⟨hu, hsz, hbd⟩
      | some v =>
          have hs0 : Step0a (Nat.iterate (rawStep0 true false) k t) v := rawFindStep0_sound.1 _ hu hf
          have hls := step0_to_lllStep hs0
          exact ⟨lllSteps_preserves_typing (.step hls (.refl v)) hu,
            Nat.le_trans (step0a_preserves_termSize hs0) hsz,
            Nat.le_trans (lllStep_preserves_boxDepth hls) hbd⟩

private theorem iter_rawStep0a_noBeta :
    ∀ (n : Nat) {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}, HasLLLType Γ t A → meas0a t ≤ n →
      NoBetaMulAndElimComm0 (Nat.iterate (rawStep0 true false) n t)
  | 0, _, t, _, _, hn => by have hm := (size0_bounds t).1; simp [meas0a] at hn; omega
  | n + 1, Γ, t, A, ht, hn => by
      rw [Function.iterate_succ_apply, show rawStep0 true false t = (rawFindStep0? true false t).getD t from rfl]
      cases hf : rawFindStep0? true false t with
      | none =>
          have hnf : NormalForm Step0a t := fun _ hs => rawFindStep0_none hs hf
          have hid : ∀ m, Nat.iterate (rawStep0 true false) m t = t := fun m => by
            induction m with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply, rawStep0, hf, Option.getD_none, ih]
          rw [Option.getD_none, hid n]
          exact step0a_normal_to_noBetaMul hnf
      | some v =>
          have hs0 : Step0a t v := rawFindStep0_sound.1 t ht hf
          have hls := step0_to_lllStep hs0
          have hv := lllSteps_preserves_typing (.step hls (.refl v)) ht
          have hdec := (step0a_decreases_meas0a hs0).2.2.2
          rw [Option.getD_some]
          exact iter_rawStep0a_noBeta n hv (by omega)

private theorem iter_rawStep0b_all :
    ∀ (k : Nat) {Γ : LinCtx} {t : LLLTerm} {A : LLLTy},
      HasLLLType Γ t A → NoBetaMulAndElimComm0 t →
      let u := Nat.iterate (rawStep0 false true) k t
      HasLLLType Γ u A ∧ termSize u + spineWeight 0 u ≤ termSize t + spineWeight 0 t ∧
        NoBetaMulAndElimComm0 u ∧ boxDepth u ≤ boxDepth t
  | 0, _, t, _, ht, hno => ⟨ht, Nat.le_refl _, hno, Nat.le_refl _⟩
  | k + 1, Γ, t, A, ht, hno => by
      rw [Function.iterate_succ_apply']
      obtain ⟨hu, hsw, hno', hbd⟩ := iter_rawStep0b_all k ht hno
      rw [show rawStep0 false true (Nat.iterate (rawStep0 false true) k t) =
        (rawFindStep0? false true (Nat.iterate (rawStep0 false true) k t)).getD
          (Nat.iterate (rawStep0 false true) k t) from rfl]
      cases hf : rawFindStep0? false true (Nat.iterate (rawStep0 false true) k t) with
      | none => exact ⟨hu, hsw, hno', hbd⟩
      | some v =>
          have hs0 : Step0b (Nat.iterate (rawStep0 false true) k t) v := rawFindStep0_sound.1 _ hu hf
          have hls := step0_to_lllStep hs0
          have hdec := (step0b_decreases_meas0b hs0).2
          exact ⟨lllSteps_preserves_typing (.step hls (.refl v)) hu, Nat.le_trans hdec hsw,
            step0b_preserves_noBetaMul hs0 hno', Nat.le_trans (lllStep_preserves_boxDepth hls) hbd⟩

private theorem normDepth0_bounds {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType Γ t A) {gas : Nat} (hgas : (2 * termSize t) * (2 * termSize t) ≤ gas) :
    (∀ k, HasLLLType Γ (Nat.iterate (rawStep0 true false) k t) A ∧
      termSize (Nat.iterate (rawStep0 true false) k t) ≤ termSize t) ∧
    (∀ k, HasLLLType Γ (Nat.iterate (rawStep0 false true) k (Nat.iterate (rawStep0 true false) gas t)) A ∧
      termSize (Nat.iterate (rawStep0 false true) k (Nat.iterate (rawStep0 true false) gas t)) ≤
        (2 * termSize t) * (2 * termSize t) ∧
      (2 ≤ termSize t →
        termSize (Nat.iterate (rawStep0 false true) k (Nat.iterate (rawStep0 true false) gas t)) ≤
          2 * (termSize t * termSize t))) := by
  have hm0a := meas0a_le_quad t
  have h2S : (2 * termSize t) * (2 * termSize t) = 4 * (termSize t * termSize t) := by
    rw [Nat.mul_assoc 2, Nat.mul_left_comm (termSize t) 2, ← Nat.mul_assoc]
  have hmg : meas0a t ≤ gas := by
    rcases Nat.lt_or_ge (termSize t) 2 with hlt | hge
    · have ht1 : termSize t = 1 := by have := termSize_pos t; omega
      rw [ht1] at hm0a hgas; omega
    · have := Nat.mul_le_mul_right (termSize t) hge; omega
  have hr1_all := iter_rawStep0a_all gas ht
  have hr1_no := iter_rawStep0a_noBeta gas ht hmg
  have hsp := spineWeight_zero_bounds (Nat.iterate (rawStep0 true false) gas t)
  have hsq : (3 * termSize (Nat.iterate (rawStep0 true false) gas t) + 2) *
      (3 * termSize (Nat.iterate (rawStep0 true false) gas t) + 2) =
      9 * (termSize (Nat.iterate (rawStep0 true false) gas t) *
        termSize (Nat.iterate (rawStep0 true false) gas t)) +
      12 * termSize (Nat.iterate (rawStep0 true false) gas t) + 4 := by
    nlinarith
  have hsp2 : 16 * spineWeight 0 (Nat.iterate (rawStep0 true false) gas t) ≤
      9 * (termSize t * termSize t) + 12 * termSize t + 4 := by
    have hs1 := hr1_all.2.1
    have hmul : termSize (Nat.iterate (rawStep0 true false) gas t) *
        termSize (Nat.iterate (rawStep0 true false) gas t) ≤ termSize t * termSize t :=
      Nat.mul_le_mul hs1 hs1
    have := hsp.2
    rw [hsq] at this
    omega
  refine ⟨fun k => ⟨(iter_rawStep0a_all k ht).1, (iter_rawStep0a_all k ht).2.1⟩, fun k => ?_⟩
  obtain ⟨hu, hsw, _, _⟩ := iter_rawStep0b_all k hr1_all.1 hr1_no
  refine ⟨hu, ?_, fun hS => ?_⟩
  · rcases Nat.lt_or_ge (termSize t) 2 with hlt | hge
    · have ht1 : termSize t = 1 := by have := termSize_pos t; omega
      have hs1 := hr1_all.2.1
      rw [ht1] at h2S hsp2 hs1 ⊢; omega
    · have := Nat.mul_le_mul_right (termSize t) hge
      have hs1 := hr1_all.2.1
      rw [h2S]; omega
  · have := Nat.mul_le_mul_right (termSize t) hS
    have h4 : 4 ≤ termSize t * termSize t := Nat.mul_le_mul hS hS
    have hs1 := hr1_all.2.1
    omega

private theorem normDepth0TokCapW_enc {C gas : Nat} {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType Γ t A) (hgas : (2 * termSize t) * (2 * termSize t) ≤ gas)
    (hC : ∀ {v : LLLTerm} {B : LLLTy}, HasLLLType Γ v B → termSize v ≤ (2 * termSize t) * (2 * termSize t) →
      (encTokList (toToks v)).length ≤ C) :
    normDepth0TokCapW (encNat C) (encNat gas) (encTokList (toToks t)) =
      encTokList (toToks (normDepth0Of gas t)) := by
  have hb := normDepth0_bounds ht hgas
  have hiterA : ∀ n, Nat.iterate (fun a => capGuardW (encNat C) (step0TokW true false a) a) n
      (encTokList (toToks t)) = encTokList (toToks (Nat.iterate (rawStep0 true false) n t)) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step0TokW_enc, step0Toks_toToks]
        have hk := hb.1 (k + 1)
        rw [Function.iterate_succ_apply'] at hk
        have htpos : 1 ≤ (2 * termSize t) := by have := termSize_pos t; omega
        have hsz : termSize (rawStep0 true false (Nat.iterate (rawStep0 true false) k t)) ≤
            (2 * termSize t) * (2 * termSize t) := by
          have := hk.2; nlinarith
        exact capGuardW_of_le (by rw [encNat, List.length_replicate]; exact hC hk.1 hsz)
  have hiterB : ∀ n, Nat.iterate (fun a => capGuardW (encNat C) (step0TokW false true a) a) n
      (encTokList (toToks (Nat.iterate (rawStep0 true false) gas t))) =
      encTokList (toToks (Nat.iterate (rawStep0 false true) n (Nat.iterate (rawStep0 true false) gas t))) := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step0TokW_enc, step0Toks_toToks]
        have hk := hb.2 (k + 1)
        rw [Function.iterate_succ_apply'] at hk
        exact capGuardW_of_le (by rw [encNat, List.length_replicate]; exact hC hk.1 hk.2.1)
  unfold normDepth0TokCapW normDepth0Of
  dsimp only
  rw [show (encNat gas).length = gas from List.length_replicate, hiterA gas, hiterB gas]

/-- Capped word-level stratified normalizer at fixed box depth `d` realizing `normAtDepthOf`. -/
def normAtDepthTokCapW (capBits gas : Word) : Nat → Word → Word
  | 0, ts => normDepth0TokCapW capBits gas ts
  | d + 1, ts => mapDepth1BoxesTokCapEnvW capBits (pairWord capBits gas)
      (fun cg box => normAtDepthTokCapW (fstWord cg) (sndWord cg) d box)
      (normDepth0TokCapW capBits gas ts)

/-- `normAtDepthTokCapW` combinator in `CorePolyTimeFn` for every fixed box depth `d`. -/
theorem core_normAtDepthTokCap : ∀ (d : Nat) {fcap fgas fts : Word → Word},
    CorePolyTimeFn fcap → CorePolyTimeFn fgas → CorePolyTimeFn fts →
    CorePolyTimeFn (fun x => normAtDepthTokCapW (fcap x) (fgas x) d (fts x))
  | 0, _, _, _, hcap, hgas, hts => core_normDepth0TokCap hcap hgas hts
  | d + 1, _, _, _, hcap, hgas, hts => by
      have ih := core_normAtDepthTokCap d (core_fst_of core_fst) (core_snd_of core_fst) core_snd
      exact core_mapDepth1BoxesTokCapEnvW hcap (core_pair hcap hgas)
        (by simpa only [fstWord_pairWord, sndWord_pairWord] using ih)
        (core_normDepth0TokCap hcap hgas hts)

private theorem normAtDepthTokCapW_enc_aux (S d C gas : Nat) :
    let T := (2 * S) ^ (2 ^ (d + 1))
    ∀ d' : Nat, d' ≤ d → ∀ {Γ : LinCtx} {u : LLLTerm} {A : LLLTy},
      HasLLLType Γ u A → boxDepth u ≤ d' → Γ.length ≤ T →
      2 * termSize u ≤ (2 * S) ^ (2 ^ (d - d')) →
      T ≤ gas → 7 * T * (11 + 6 * T) + 7 ≤ C → 1 ≤ S →
      normAtDepthTokCapW (encNat C) (encNat gas) d' (encTokList (toToks u)) =
        encTokList (toToks (normAtDepthOf gas d' u)) := by
  intro T d'
  induction d' with
  | zero =>
      intro hd' Γ u A hu hbu hΓ huS hgas hC hS1
      have h2S_pos : 1 ≤ 2 * S := by omega
      have hpow_le : (2 * S) ^ (2 ^ (d - 0)) ≤ (2 * S) ^ (2 ^ d) :=
        Nat.pow_le_pow_right h2S_pos (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 0))
      have hsq_le_T : (2 * termSize u) * (2 * termSize u) ≤ T := by
        have h1 : (2 * termSize u) * (2 * termSize u) = (2 * termSize u) ^ 2 := (Nat.pow_two _).symm
        have h2 : (2 * termSize u) ^ 2 ≤ ((2 * S) ^ (2 ^ d)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_trans huS hpow_le) 2
        have h3 : ((2 * S) ^ (2 ^ d)) ^ 2 = T := by
          dsimp only [T]; rw [← Nat.pow_mul, ← Nat.pow_succ]
        exact h1 ▸ (h3 ▸ h2)
      have henc : ∀ {v : LLLTerm} {B : LLLTy},
          HasLLLType Γ v B → termSize v ≤ (2 * termSize u) * (2 * termSize u) →
          (encTokList (toToks v)).length ≤ C := fun {v B} hv hvs => by
        have hmn := maxNat_le_of_hasLLLType.1 hv
        have hlen := encTokList_toToks_length_le v
        have hvT : termSize v ≤ T := Nat.le_trans hvs hsq_le_T
        have hmx : maxNat v ≤ 3 * T := by omega
        have h1 : (encTokList (toToks v)).length ≤ T * (11 + 6 * T) :=
          Nat.le_trans hlen (Nat.mul_le_mul hvT (by omega))
        have h7 : T * (11 + 6 * T) ≤ 7 * T * (11 + 6 * T) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      simpa [normAtDepthTokCapW, normAtDepthOf] using
        normDepth0TokCapW_enc hu (Nat.le_trans hsq_le_T hgas) henc
  | succ m ih =>
      intro hm Γ u A hu hbu hΓ huS hgas hC hS1
      have h2S_pos : 1 ≤ 2 * S := by omega
      have hexp_d : 2 ^ (d - (m + 1)) * 2 = 2 ^ (d - m) := by
        have hsub : d - m = (d - (m + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ]
      have hsq_le_next : (2 * termSize u) ^ 2 ≤ (2 * S) ^ (2 ^ (d - m)) := by
        calc (2 * termSize u) ^ 2 ≤ ((2 * S) ^ (2 ^ (d - (m + 1)))) ^ 2 :=
              Nat.pow_le_pow_left huS 2
          _ = (2 * S) ^ (2 ^ (d - (m + 1)) * 2) := (Nat.pow_mul _ _ _).symm
          _ = (2 * S) ^ (2 ^ (d - m)) := by rw [hexp_d]
      have hnext_le_T : (2 * S) ^ (2 ^ (d - m)) ≤ T := by
        dsimp only [T]
        exact Nat.pow_le_pow_right h2S_pos (Nat.pow_le_pow_right (by decide) (by omega))
      have hsq_le_T : (2 * termSize u) * (2 * termSize u) ≤ T := by
        rw [← Nat.pow_two]; exact Nat.le_trans hsq_le_next hnext_le_T
      have henc0 : ∀ {v : LLLTerm} {B : LLLTy},
          HasLLLType Γ v B → termSize v ≤ (2 * termSize u) * (2 * termSize u) →
          (encTokList (toToks v)).length ≤ C := fun {v B} hv hvs => by
        have hmn := maxNat_le_of_hasLLLType.1 hv
        have hlen := encTokList_toToks_length_le v
        have hvT : termSize v ≤ T := Nat.le_trans hvs hsq_le_T
        have hmx : maxNat v ≤ 3 * T := by omega
        have h1 : (encTokList (toToks v)).length ≤ T * (11 + 6 * T) :=
          Nat.le_trans hlen (Nat.mul_le_mul hvT (by omega))
        have h7 : T * (11 + 6 * T) ≤ 7 * T * (11 + 6 * T) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hn0 := normDepth0TokCapW_enc hu (Nat.le_trans hsq_le_T hgas) henc0
      let u2 := normDepth0Of gas u
      have hbnd0 := normDepth0_bounds hu (Nat.le_trans hsq_le_T hgas)
      have hu2_ty : HasLLLType Γ u2 A := (hbnd0.2 gas).1
      have hu2_sz : termSize u2 ≤ (2 * termSize u) * (2 * termSize u) := (hbnd0.2 gas).2.1
      have hbd1 : boxDepth (Nat.iterate (rawStep0 true false) gas u) ≤ boxDepth u :=
        (iter_rawStep0a_all gas hu).2.2
      have hu2_bd : boxDepth u2 ≤ m + 1 :=
        Nat.le_trans (iter_rawStep0b_all gas (iter_rawStep0a_all gas hu).1
          (iter_rawStep0a_noBeta gas hu (by
            have hm0 := meas0a_le_quad u
            rcases Nat.lt_or_ge (termSize u) 2 with hlt | hge
            · have hu1 : termSize u = 1 := by have := termSize_pos u; omega
              rw [hu1] at hm0
              have h4 : 4 ≤ T := by
                have hq := hsq_le_T; rw [hu1] at hq; exact hq
              exact Nat.le_trans (by omega) hgas
            · have := Nat.mul_le_mul_right (termSize u) hge
              have h2S' : (2 * termSize u) * (2 * termSize u) = 4 * (termSize u * termSize u) := by
                rw [Nat.mul_assoc 2, Nat.mul_left_comm (termSize u) 2, ← Nat.mul_assoc]
              exact Nat.le_trans (by omega) (Nat.le_trans hsq_le_T hgas)))).2.2.2 (Nat.le_trans hbd1 hbu)
      have hraw1 : ∀ (v : LLLTerm), termSize v = 1 → ∀ hasA hasB, rawStep0 hasA hasB v = v := by
        intro v hv hasA hasB
        cases v with
        | var _ => rfl
        | unitVal => rfl
        | letUnit s _ => have := termSize_pos s; simp [termSize] at hv; omega
        | lam _ b => have := termSize_pos b; simp [termSize] at hv; omega
        | app f _ => have := termSize_pos f; simp [termSize] at hv; omega
        | pair a _ => have := termSize_pos a; simp [termSize] at hv; omega
        | letPair s _ => have := termSize_pos s; simp [termSize] at hv; omega
        | inl _ v0 => have := termSize_pos v0; simp [termSize] at hv; omega
        | inr _ v0 => have := termSize_pos v0; simp [termSize] at hv; omega
        | caseSum _ s _ _ => have := termSize_pos s; simp [termSize] at hv; omega
        | tLam b => have := termSize_pos b; simp [termSize] at hv; omega
        | tApp f _ => have := termSize_pos f; simp [termSize] at hv; omega
        | lightProm o b =>
            have := termSize_pos b
            cases o <;> simp [termSize, termSizeOpt] at hv <;> omega
        | paraProm _ b => have := termSize_pos b; simp [termSize] at hv; omega
        | weakenBang s _ => have := termSize_pos s; simp [termSize] at hv; omega
        | contractBang s _ => have := termSize_pos s; simp [termSize] at hv; omega
      have hchild_sz : ∀ {b : LLLTerm}, termSize b ≤ termSize u2 →
          2 * termSize b ≤ (2 * S) ^ (2 ^ (d - m)) := fun {b} hb => by
        rcases Nat.lt_or_ge (termSize u) 2 with hlt | hge
        · have hu1 : termSize u = 1 := by have := termSize_pos u; omega
          have hid : ∀ hasA hasB n, Nat.iterate (rawStep0 hasA hasB) n u = u := by
            intro hasA hasB n; induction n with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply, hraw1 u hu1 hasA hasB, ihk]
          have hu2_eq : u2 = u := by dsimp [u2, normDepth0Of]; rw [hid true false gas, hid false true gas]
          have h1p : 2 ≤ (2 * S) ^ (2 ^ (d - m)) := by
            have h1 : 1 ≤ 2 ^ (d - m) := Nat.one_le_two_pow
            calc 2 = (2 * 1) ^ 1 := by simp
              _ ≤ (2 * S) ^ 1 := Nat.pow_le_pow_left (by omega) 1
              _ ≤ (2 * S) ^ (2 ^ (d - m)) := Nat.pow_le_pow_right h2S_pos h1
          rw [hu2_eq, hu1] at hb; omega
        · have hu2_2 := (hbnd0.2 gas).2.2 hge
          change termSize u2 ≤ 2 * (termSize u * termSize u) at hu2_2
          have h4 : 2 * termSize b ≤ (2 * termSize u) ^ 2 := by
            have h2sq : (2 * termSize u) ^ 2 = 4 * (termSize u * termSize u) := by
              rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (termSize u) 2, ← Nat.mul_assoc]
            rw [h2sq]; omega
          exact Nat.le_trans h4 hsq_le_next
      have hu_T : (2 * termSize u) ^ (2 ^ (m + 2)) ≤ T := by
        have h1 : (2 * termSize u) ^ (2 ^ (m + 2)) ≤ ((2 * S) ^ (2 ^ (d - (m + 1)))) ^ (2 ^ (m + 2)) :=
          Nat.pow_le_pow_left huS _
        have hexp : 2 ^ (d - (m + 1)) * 2 ^ (m + 2) = 2 ^ (d + 1) := by
          rw [← Nat.pow_add, show d - (m + 1) + (m + 2) = d + 1 by omega]
        rw [← Nat.pow_mul, hexp] at h1
        exact h1
      obtain ⟨_, hred_fin, _, _, hsz_fin⟩ := normAtDepthOf_spec gas (m + 1) hu hbu (Nat.le_trans hu_T hgas)
      have hout_ty : HasLLLType Γ (normAtDepthOf gas (m + 1) u) A := lllSteps_preserves_typing hred_fin hu
      have hout_sz : termSize (normAtDepthOf gas (m + 1) u) ≤ T := Nat.le_trans hsz_fin hu_T
      have hlen_u2 : (encTokList (toToks u2)).length ≤ T * (11 + 6 * T) := by
        have hmn := maxNat_le_of_hasLLLType.1 hu2_ty
        have hlen := encTokList_toToks_length_le u2
        have hu2_T : termSize u2 ≤ T := Nat.le_trans hu2_sz hsq_le_T
        have hmx : maxNat u2 ≤ 3 * T := by omega
        exact Nat.le_trans hlen (Nat.mul_le_mul hu2_T (by omega))
      have hlen_out : (encTokList (toToks (normAtDepthOf gas (m + 1) u))).length ≤ T * (11 + 6 * T) := by
        have hmn := maxNat_le_of_hasLLLType.1 hout_ty
        have hlen := encTokList_toToks_length_le (normAtDepthOf gas (m + 1) u)
        have hmx : maxNat (normAtDepthOf gas (m + 1) u) ≤ 3 * T := by omega
        exact Nat.le_trans hlen (Nat.mul_le_mul hout_sz (by omega))
      let Pbox := fun b => ∃ Γb Bb, HasLLLType Γb b Bb ∧ Γb.length ≤ termSize u2 ∧
        termSize b ≤ termSize u2 ∧ boxDepth b + 1 ≤ m + 1
      have hp_u2 : AllDepth1Boxes Pbox u2 :=
        allDepth1Boxes_of_hasLLLType.1 hu2_ty (termSize u2) (m + 1) (Nat.le_refl _) hu2_bd
      have hbound_C : 5 * (encTokList (toToks u2)).length +
          2 * (encTokList (toToks (mapDepth1Boxes (normAtDepthOf gas m) u2))).length + 7 ≤ C := by
        change 5 * (encTokList (toToks u2)).length +
          2 * (encTokList (toToks (normAtDepthOf gas (m + 1) u))).length + 7 ≤ C
        have h7mul : 5 * (T * (11 + 6 * T)) + 2 * (T * (11 + 6 * T)) = 7 * T * (11 + 6 * T) := by
          rw [← Nat.add_mul, Nat.mul_assoc]
        omega
      have hmap := mapDepth1BoxesTokCapEnvW_enc C (pairWord (encNat C) (encNat gas))
        (fun cg box => normAtDepthTokCapW (fstWord cg) (sndWord cg) m box)
        (normAtDepthOf gas m) Pbox
        (fun b ⟨Γb, Bb, hb, hΓb, hbs, hbd⟩ => by
          simp only [fstWord_pairWord, sndWord_pairWord]
          have hΓb_T : Γb.length ≤ T := Nat.le_trans hΓb (Nat.le_trans hu2_sz hsq_le_T)
          exact ih (by omega) hb (by omega) hΓb_T (hchild_sz hbs) hgas hC hS1)
        hp_u2 hbound_C
      unfold normAtDepthTokCapW normAtDepthOf
      rw [hn0]
      exact hmap

/-- Exact simulation of `normAtDepthOf` by `normAtDepthTokCapW` for any closed well-typed `LLLTerm`
at depth `d` under Girard's `(2 * S) ^ (2 ^ (d + 1))` gas and bit-length budget. -/
theorem normAtDepthTokCapW_enc {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A)
    {d C gas : Nat} (hd : boxDepth t ≤ d)
    (hgas : (2 * termSize t) ^ (2 ^ (d + 1)) ≤ gas)
    (hC : 7 * ((2 * termSize t) ^ (2 ^ (d + 1))) * (11 + 6 * ((2 * termSize t) ^ (2 ^ (d + 1)))) + 7 ≤ C) :
    normAtDepthTokCapW (encNat C) (encNat gas) d (encTokList (toToks t)) =
      encTokList (toToks (normAtDepthOf gas d t)) := by
  have hS1 : 1 ≤ termSize t := termSize_pos t
  have hsub : d - d = 0 := Nat.sub_self d
  have h2S : 2 * termSize t ≤ (2 * termSize t) ^ (2 ^ (d - d)) := by rw [hsub, Nat.pow_zero, Nat.pow_one]
  exact normAtDepthTokCapW_enc_aux (termSize t) d C gas d (Nat.le_refl d) ht hd (Nat.zero_le _)
    h2S hgas hC hS1

/-! ## Section 3: Token Decoder `decodeWordTokW`, Initializer `encInitTermLLL_W`, and `LLL2 → FP` -/

private def normOptBoolW (w : Word) : Word :=
  if w.isEmpty then [] else [w.headD false]

private theorem normOptBoolW_enc : ∀ o : Option Bool, normOptBoolW (encOptBool o) = encOptBool o
  | none => rfl
  | some false => rfl
  | some true => rfl

private theorem normOptBoolW_len_le (w : Word) : (normOptBoolW w).length ≤ 1 := by
  unfold normOptBoolW; split_ifs <;> simp

private theorem core_normOptBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => normOptBoolW (f x)) :=
  (core_iteBool (core_isNil_of hf) (core_const [])
    (core_consBit_of (core_const []) false |> fun _ =>
      core_iteBool (core_headD_bit hf) (core_const [true]) (core_const [false]))).of_eq fun x => by
    unfold normOptBoolW
    by_cases h : (f x).isEmpty
    · simp [h]
    · simp only [h, ↓reduceIte]; cases (f x).headD false <;> rfl

private theorem nthListW_encOptBool :
    ∀ (i : Nat) (tags : List (Option Bool)),
      nthListW (encNat i) (encWordList (tags.map encOptBool)) = encOptBool (tags[i]?).join := by
  intro i tags
  rw [nthListW_encWordList]
  cases h : tags[i]? with
  | none =>
      have hge : tags.length ≤ i := by
        by_contra hlt
        rw [List.getElem?_eq_getElem (Nat.lt_of_not_le hlt)] at h
        cases h
      have hge' : (tags.map encOptBool).length ≤ i := by simpa using hge
      rw [List.getElem?_eq_none hge']
      rfl
  | some o =>
      have hlt : i < tags.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
        cases h
      have hget : tags[i] = o := by
        have := List.getElem?_eq_getElem hlt
        rw [this] at h
        cases h; rfl
      rw [List.getElem?_map, h, Option.map_some, Option.getD_some, Option.join_some]

private def mapVarTagStepW (tags acc : Word) : Word :=
  let rem := fstWord acc
  let revOut := sndWord acc
  if rem.isEmpty then acc
  else
    let a := fstWord rem
    let rest := sndWord rem
    let tg :=
      if !a.isEmpty && (sndWord a).isEmpty && (take5W (fstWord a) == encTag5 0) then
        normOptBoolW (nthListW (drop5W (fstWord a)) tags)
      else []
    pairWord rest (pairWord tg revOut)

/-- Word-level mapping extracting `tags[j]?.join` for single-variable `[.var j]` box arguments. -/
def mapVarTagsW (args tags : Word) : Word :=
  revListW (sndWord (Nat.iterate (mapVarTagStepW tags) (listLenW args).length (pairWord args [])))

private theorem core_mapVarTags {fa ft : Word → Word}
    (ha : CorePolyTimeFn fa) (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun x => mapVarTagsW (fa x) (ft x)) := by
  have htags := core_fst
  have hacc := core_snd
  have hrem := core_fst_of hacc
  have hrvo := core_snd_of hacc
  have ha0 := core_fst_of hrem
  have hrest := core_snd_of hrem
  have hcond := core_andBool (core_andBool (core_isNonEmpty ha0) (core_isNil_of (core_snd_of ha0)))
    (core_tagEq (core_fst_of ha0) 0)
  have htg := core_iteBool hcond
    (core_normOptBool (core_nthList (core_drop5_of (core_fst_of ha0)) htags))
    (core_const [])
  have hst : CorePolyTimeFn (fun p => mapVarTagStepW (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair hrest (core_pair htg hrvo))).of_eq fun _ => rfl
  have hloop := core_iter_env (xsFn := fun u => listLenW (fstWord u)) (initFn := fun u => pairWord (fstWord u) [])
    (step := fun a u => mapVarTagStepW (sndWord u) a)
    (core_listLen core_fst) (core_pair core_fst (core_const []))
    ((core_comp hst (core_pair (core_snd_of core_snd) core_fst)).of_eq fun _ => by
      simp only [fstWord_pairWord, sndWord_pairWord])
    (fun u acc => ∃ rem rvo, acc = pairWord rem rvo ∧ rvo.length + 4 * rem.length ≤ 4 * (fstWord u).length)
    10 1
    (fun u => ⟨fstWord u, [], rfl, by simp⟩)
    (fun u acc ⟨rem, rvo, hacc', hle⟩ => by
      subst hacc'
      have hu := pairWord_decomp_le u
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      unfold mapVarTagStepW; simp only [fstWord_pairWord, sndWord_pairWord]
      cases hrm : rem with
      | nil => exact ⟨[], rvo, by simp, by simpa [hrm] using hle⟩
      | cons r0 rs0 =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hlt := pairWord_decomp_lt (z := r0 :: rs0) (by simp)
          have hnb : (if !(fstWord (r0 :: rs0)).isEmpty && (sndWord (fstWord (r0 :: rs0))).isEmpty &&
              (take5W (fstWord (fstWord (r0 :: rs0))) == encTag5 0) then
              normOptBoolW (nthListW (drop5W (fstWord (fstWord (r0 :: rs0)))) (sndWord u)) else []).length ≤ 1 := by
            split_ifs
            · exact normOptBoolW_len_le _
            · exact Nat.zero_le _
          refine ⟨sndWord (r0 :: rs0), _, rfl, ?_⟩
          rw [pairWord_length]; rw [hrm] at hle; simp only [List.length_cons] at hle hlt ⊢
          omega)
  have hbase : CorePolyTimeFn (fun u => mapVarTagsW (fstWord u) (sndWord u)) :=
    (core_revList (core_snd_of hloop)).of_eq fun _ => rfl
  exact (core_comp hbase (core_pair ha ht)).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private theorem mapVarTagsW_len_le (args tags : Word) :
    (mapVarTagsW args tags).length ≤ 4 * args.length := by
  have hinv : ∀ n a,
      (∃ rem rvo, a = pairWord rem rvo ∧ rvo.length + 4 * rem.length ≤ 4 * args.length) →
      (∃ rem rvo, Nat.iterate (mapVarTagStepW tags) n a = pairWord rem rvo ∧
        rvo.length + 4 * rem.length ≤ 4 * args.length) := by
    intro n; induction n with
    | zero => intro _ h; exact h
    | succ n ih =>
        intro a ha
        rw [Function.iterate_succ_apply']
        rcases ih a ha with ⟨rem, rvo, heq, hle⟩
        rw [heq]; unfold mapVarTagStepW; simp only [fstWord_pairWord, sndWord_pairWord]
        cases hrm : rem with
        | nil => exact ⟨[], rvo, by simp, by simpa [hrm] using hle⟩
        | cons r0 rs0 =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have hlt := pairWord_decomp_lt (z := r0 :: rs0) (by simp)
            have hnb : (if !(fstWord (r0 :: rs0)).isEmpty && (sndWord (fstWord (r0 :: rs0))).isEmpty &&
                (take5W (fstWord (fstWord (r0 :: rs0))) == encTag5 0) then
                normOptBoolW (nthListW (drop5W (fstWord (fstWord (r0 :: rs0)))) tags) else []).length ≤ 1 := by
              split_ifs
              · exact normOptBoolW_len_le _
              · exact Nat.zero_le _
            refine ⟨sndWord (r0 :: rs0), _, rfl, ?_⟩
            rw [pairWord_length]; rw [hrm] at hle; simp only [List.length_cons] at hle hlt ⊢
            omega
  rcases hinv (listLenW args).length (pairWord args []) ⟨args, [], rfl, by simp⟩ with
    ⟨rem, rvo, heq, hle⟩
  unfold mapVarTagsW; rw [heq, sndWord_pairWord]
  exact Nat.le_trans (revListW_len_le rvo) (by omega)

private theorem mapVarTagsW_enc (args : List LLLTerm) (tags : List (Option Bool)) :
    mapVarTagsW (encTokListList (args.map toToks)) (encWordList (tags.map encOptBool)) =
      encWordList ((args.map fun a =>
        match toToks a with | [.var j] => (tags[j]?).join | _ => none).map encOptBool) := by
  let fn : LLLTerm → Option Bool := fun a => match toToks a with | [.var j] => (tags[j]?).join | _ => none
  have hstep : ∀ a : LLLTerm,
      (if !(encTokList (toToks a)).isEmpty && (sndWord (encTokList (toToks a))).isEmpty &&
          (take5W (fstWord (encTokList (toToks a))) == encTag5 0) then
        normOptBoolW (nthListW (drop5W (fstWord (encTokList (toToks a)))) (encWordList (tags.map encOptBool)))
      else []) = encOptBool (fn a) := by
    intro a
    dsimp only [fn]
    rcases toToks_head_tag_eq a with ⟨hd, rs, hrs, _⟩
    rw [hrs, encTokList_cons_eq, pairWord_isEmpty_eq_false, sndWord_pairWord, fstWord_pairWord]
    simp only [Bool.not_false, Bool.true_and]
    cases rs with
    | nil =>
        have hem : (encTokList ([] : List LLLTok)).isEmpty = true := rfl
        rw [hem, Bool.true_and, take5W_encTok, drop5W_encTok]
        cases hd with
        | var j =>
            simp only [LLLTok.tag, LLLTok.payload, beq_self_eq_true, ↓reduceIte,
              nthListW_encOptBool, normOptBoolW_enc]
        | unitVal | letUnit | lam | app | pair | letPair | inl | inr | caseSum _ | tLam | tApp
        | lightProm0 | lightProm1 | paraProm _ | weakenBang | contractBang =>
            simp only [LLLTok.tag, encTag5]; rfl
    | cons r1 rs1 =>
        rw [encTokList_cons_eq, pairWord_isEmpty_eq_false]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hd <;> rfl
  suffices ∀ (xs : List LLLTerm) (revOut : List Word),
      Nat.iterate (mapVarTagStepW (encWordList (tags.map encOptBool))) xs.length
        (pairWord (encTokListList (xs.map toToks)) (encWordList revOut)) =
      pairWord [] (encWordList ((xs.map (fun a => encOptBool (fn a))).reverse ++ revOut)) by
    unfold mapVarTagsW
    have hlen : (listLenW (encTokListList (args.map toToks))).length = args.length := by
      simp [encTokListList, listLenW_encWordList, encNat]
    rw [hlen]
    have h := this args []
    simp only [List.append_nil] at h
    change revListW (sndWord (Nat.iterate (mapVarTagStepW (encWordList (tags.map encOptBool))) args.length
      (pairWord (encTokListList (args.map toToks)) (encWordList [])))) = _
    rw [h, sndWord_pairWord, revListW_encWordList, List.reverse_reverse, List.map_map]
    rfl
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons a tl ih =>
      intro revOut
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : mapVarTagStepW (encWordList (tags.map encOptBool))
          (pairWord (encTokListList ((a :: tl).map toToks)) (encWordList revOut)) =
          pairWord (encTokListList (tl.map toToks)) (encWordList (encOptBool (fn a) :: revOut)) := by
        simp only [mapVarTagStepW, List.map_cons, encTokListList, encWordList,
          fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hstep a]
      rw [h1, ih (encOptBool (fn a) :: revOut)]
      simp [List.reverse_cons, List.append_assoc]

private def encDecSt (st : Nat × Bool × Bool × List (Option Bool) × LLLWord × List LLLTok) : Word :=
  pairWord (encNat st.1) (pairWord [st.2.1] (pairWord [st.2.2.1]
    (pairWord (encWordList (st.2.2.2.1.map encOptBool)) (pairWord st.2.2.2.2.1 (encTokList st.2.2.2.2.2)))))

private theorem encTokList_nil : encTokList [] = [] := rfl

private theorem listLenW_encTokList (ts : List LLLTok) :
    listLenW (encTokList ts) = encNat ts.length := by
  simp [encTokList, listLenW_encWordList]

private def decMkSt (sk dn ib tg rv rm : Word) : Word :=
  pairWord sk (pairWord dn (pairWord ib (pairWord tg (pairWord rv rm))))

private theorem core_decMkSt {fs fd fi ft fr frm : Word → Word}
    (hs : CorePolyTimeFn fs) (hd : CorePolyTimeFn fd) (hi : CorePolyTimeFn fi)
    (ht : CorePolyTimeFn ft) (hr : CorePolyTimeFn fr) (hrm : CorePolyTimeFn frm) :
    CorePolyTimeFn (fun x => decMkSt (fs x) (fd x) (fi x) (ft x) (fr x) (frm x)) :=
  core_pair hs (core_pair hd (core_pair hi (core_pair ht (core_pair hr hrm))))

private def decodeParaBranchW (tags rv rem rest pl0 : Word) : Word :=
  let sp := splitManySubtreesW pl0 rest
  let args := fstWord sp
  let b := capGuardW rem (sndWord sp) []
  let tags' := mapVarTagsW args tags
  decMkSt (listLenW (flattenW args)) [false] [true] tags' rv b

private theorem core_decodeParaBranchW {ftags frv frem frest fpl0 : Word → Word}
    (ht : CorePolyTimeFn ftags) (hrv : CorePolyTimeFn frv) (hrem : CorePolyTimeFn frem)
    (hrest : CorePolyTimeFn frest) (hpl0 : CorePolyTimeFn fpl0) :
    CorePolyTimeFn (fun x => decodeParaBranchW (ftags x) (frv x) (frem x) (frest x) (fpl0 x)) :=
  let hsp := core_splitManySubtrees hpl0 hrest
  let hargs := core_fst_of hsp
  core_decMkSt (core_listLen (core_flattenW hargs)) (core_const [false]) (core_const [true])
    (core_mapVarTags hargs ht) hrv (core_capGuard hrem (core_snd_of hsp) (core_const []))

private def decodeLam1BranchW (tags rv rest tg0 : Word) : Word :=
  if tg0 == encTag5 15 then
    let sp := splitSubtreeW rest
    decMkSt (listLenW (fstWord sp)) [false] [false] tags rv (sndWord sp)
  else if (tg0 == encTag5 16) && (!rest.isEmpty) && (take5W (fstWord rest) == encTag5 0) then
    let tg := normOptBoolW (nthListW (drop5W (fstWord rest)) tags)
    decMkSt [true] [false] [false] (pairWord tg (pairWord tg tags)) rv (sndWord rest)
  else if tg0 == encTag5 3 then
    decMkSt [] [false] [true] (pairWord [true] tags) rv rest
  else
    decMkSt [] [true] [false] tags rv []

private theorem core_decodeLam1BranchW {ftags frv frest ftg0 : Word → Word}
    (ht : CorePolyTimeFn ftags) (hrv : CorePolyTimeFn frv)
    (hrest : CorePolyTimeFn frest) (htg0 : CorePolyTimeFn ftg0) :
    CorePolyTimeFn (fun x => decodeLam1BranchW (ftags x) (frv x) (frest x) (ftg0 x)) := by
  have hsp := core_splitSubtree hrest
  have hwk := core_decMkSt (core_listLen (core_fst_of hsp)) (core_const [false]) (core_const [false])
    ht hrv (core_snd_of hsp)
  have htg := core_normOptBool (core_nthList (core_drop5_of (core_fst_of hrest)) ht)
  have hct := core_decMkSt (core_const [true]) (core_const [false]) (core_const [false])
    (core_pair htg (core_pair htg ht)) hrv (core_snd_of hrest)
  have hlam := core_decMkSt (core_const []) (core_const [false]) (core_const [true])
    (core_pair (core_const [true]) ht) hrv hrest
  have hhalt := core_decMkSt (core_const []) (core_const [true]) (core_const [false]) ht hrv (core_const [])
  have hcondCt := core_andBool (core_andBool (core_eq htg0 (core_const (encTag5 16))) (core_isNonEmpty hrest))
    (core_tagEq (core_fst_of hrest) 0)
  exact (core_iteBool (core_eq htg0 (core_const (encTag5 15))) hwk
    (core_iteBool hcondCt hct
      (core_iteBool (core_eq htg0 (core_const (encTag5 3))) hlam hhalt))).of_eq fun _ => rfl

private def decodeBodyBranchW (tags rv rem rest tg0 pl0 : Word) : Word :=
  if (tg0 == encTag5 4) && (!rest.isEmpty) && (take5W (fstWord rest) == encTag5 0) then
    let tg := normOptBoolW (nthListW (drop5W (fstWord rest)) tags)
    if !tg.isEmpty then
      decMkSt [true] [false] [true] tags (if tg.headD false then true :: rv else false :: rv) (sndWord rest)
    else
      decMkSt [] [true] [true] tags rv []
  else if tg0 == encTag5 3 then
    decMkSt [] [false] [true] (pairWord [] tags) rv rest
  else if tg0 == encTag5 15 then
    let sp := splitSubtreeW rest
    decMkSt (listLenW (fstWord sp)) [false] [true] tags rv (sndWord sp)
  else if (tg0 == encTag5 16) && (!rest.isEmpty) && (take5W (fstWord rest) == encTag5 0) then
    let tg := normOptBoolW (nthListW (drop5W (fstWord rest)) tags)
    decMkSt [true] [false] [true] (pairWord tg (pairWord tg tags)) rv (sndWord rest)
  else if tg0 == encTag5 14 then
    decodeParaBranchW tags rv rem rest pl0
  else
    decMkSt [] [true] [true] tags rv []

private theorem core_decodeBodyBranchW {ftags frv frem frest ftg0 fpl0 : Word → Word}
    (ht : CorePolyTimeFn ftags) (hrv : CorePolyTimeFn frv) (hrem : CorePolyTimeFn frem)
    (hrest : CorePolyTimeFn frest) (htg0 : CorePolyTimeFn ftg0) (hpl0 : CorePolyTimeFn fpl0) :
    CorePolyTimeFn (fun x => decodeBodyBranchW (ftags x) (frv x) (frem x) (frest x) (ftg0 x) (fpl0 x)) := by
  have htg := core_normOptBool (core_nthList (core_drop5_of (core_fst_of hrest)) ht)
  have hhalt := core_decMkSt (core_const []) (core_const [true]) (core_const [true]) ht hrv (core_const [])
  have happ := core_iteBool (core_isNonEmpty htg)
    (core_decMkSt (core_const [true]) (core_const [false]) (core_const [true]) ht
      (core_iteBool (core_headD_bit htg) (core_consBit_of hrv true) (core_consBit_of hrv false))
      (core_snd_of hrest))
    hhalt
  have hlam := core_decMkSt (core_const []) (core_const [false]) (core_const [true])
    (core_pair (core_const []) ht) hrv hrest
  have hsp := core_splitSubtree hrest
  have hwk := core_decMkSt (core_listLen (core_fst_of hsp)) (core_const [false]) (core_const [true])
    ht hrv (core_snd_of hsp)
  have hct := core_decMkSt (core_const [true]) (core_const [false]) (core_const [true])
    (core_pair htg (core_pair htg ht)) hrv (core_snd_of hrest)
  have hpara := core_decodeParaBranchW ht hrv hrem hrest hpl0
  have hcondApp := core_andBool (core_andBool (core_eq htg0 (core_const (encTag5 4))) (core_isNonEmpty hrest))
    (core_tagEq (core_fst_of hrest) 0)
  have hcondCt := core_andBool (core_andBool (core_eq htg0 (core_const (encTag5 16))) (core_isNonEmpty hrest))
    (core_tagEq (core_fst_of hrest) 0)
  exact (core_iteBool hcondApp happ
    (core_iteBool (core_eq htg0 (core_const (encTag5 3))) hlam
      (core_iteBool (core_eq htg0 (core_const (encTag5 15))) hwk
        (core_iteBool hcondCt hct
          (core_iteBool (core_eq htg0 (core_const (encTag5 14))) hpara hhalt))))).of_eq fun _ => rfl

private def decodeTokStepW (acc : Word) : Word :=
  let skip := fstWord acc
  let s1 := sndWord acc
  let dn := fstWord s1
  let s2 := sndWord s1
  let inBody := fstWord s2
  let s3 := sndWord s2
  let tags := fstWord s3
  let s4 := sndWord s3
  let revOut := fstWord s4
  let rem := sndWord s4
  if !skip.isEmpty then pairWord skip.tail s1
  else if dn.headD false then acc
  else if rem.isEmpty then
    decMkSt [] [true] inBody tags revOut []
  else
    let t0 := fstWord rem
    let rest := sndWord rem
    let tg0 := take5W t0
    let pl0 := drop5W t0
    if !(inBody.headD false) then
      decodeLam1BranchW tags revOut rest tg0
    else
      decodeBodyBranchW tags revOut rem rest tg0 pl0

/-- Word-level word decoder realizing `decodeWordToks` (`decodeWordLLL`). -/
def decodeWordTokW (ts : Word) : Word :=
  if !ts.isEmpty && !(sndWord ts).isEmpty &&
      (fstWord ts == encTok .tLam) && (fstWord (sndWord ts) == encTok .lam) then
    let rem := sndWord (sndWord ts)
    let st0 := pairWord [] (pairWord [false] (pairWord [false] (pairWord (pairWord [false] []) (pairWord [] rem))))
    let res := Nat.iterate decodeTokStepW (listLenW rem).length st0
    revBitsW (fstWord (sndWord (sndWord (sndWord (sndWord res)))))
  else []

private theorem core_decodeTokStepW : CorePolyTimeFn decodeTokStepW := by
  have hacc := core_id
  have hskip := core_fst_of hacc
  have hs1 := core_snd_of hacc
  have hdn := core_fst_of hs1
  have hs2 := core_snd_of hs1
  have hib := core_fst_of hs2
  have hs3 := core_snd_of hs2
  have htags := core_fst_of hs3
  have hs4 := core_snd_of hs3
  have hrvo := core_fst_of hs4
  have hrm := core_snd_of hs4
  have ht0 := core_fst_of hrm
  have hrest := core_snd_of hrm
  have htg0 := core_take5_of ht0
  have hpl0 := core_drop5_of ht0
  have hfalseBranch := core_decodeLam1BranchW htags hrvo hrest htg0
  have htrueBranch := core_decodeBodyBranchW htags hrvo hrm hrest htg0 hpl0
  exact (core_iteBool (core_isNonEmpty hskip) (core_pair (core_tailW_of hskip) hs1)
    (core_iteBool (core_headD_bit hdn) hacc
      (core_iteBool (core_isNil_of hrm)
        (core_decMkSt (core_const []) (core_const [true]) hib htags hrvo (core_const []))
        (core_iteBool (core_notBool (core_headD_bit hib)) hfalseBranch htrueBranch)))).of_eq
    fun _ => rfl

private theorem decodeLam1BranchW_inv (u : Word) (tg rv : Word) (r0 : Bool) (rs0 : Word)
    (hrm' : (r0 :: rs0).length ≤ u.length)
    (htg' : tg.length + 4 * (r0 :: rs0).length ≤ 8 * u.length + 4)
    (hrv' : rv.length + (r0 :: rs0).length ≤ u.length) :
    ∃ (sk' : Word) (dn' ib' : Bool) (tg' rv' rm' : Word),
      decodeLam1BranchW tg rv (sndWord (r0 :: rs0)) (take5W (fstWord (r0 :: rs0))) =
        pairWord sk' (pairWord [dn'] (pairWord [ib'] (pairWord tg' (pairWord rv' rm')))) ∧
      sk'.length ≤ 2 * u.length + 1 ∧ rm'.length ≤ u.length ∧
      tg'.length + 4 * rm'.length ≤ 8 * u.length + 4 ∧ rv'.length + rm'.length ≤ u.length := by
  have hlt := pairWord_decomp_lt (z := r0 :: rs0) (by simp)
  have h1len : ([true] : Word).length = 1 := rfl
  have h0len : ([] : Word).length = 0 := rfl
  dsimp only [decodeLam1BranchW, decMkSt]
  split_ifs with h1 h2 h3
  · have hsp := splitSubtreeW_len_le (sndWord (r0 :: rs0))
    have hll := listLenW_len_le (fstWord (splitSubtreeW (sndWord (r0 :: rs0))))
    exact ⟨_, false, false, tg, rv, sndWord (splitSubtreeW (sndWord (r0 :: rs0))), rfl,
      by simp only [List.length_cons] at hlt hsp hll hrm' ⊢; omega,
      by simp only [List.length_cons] at hlt hsp hrm' ⊢; omega,
      by simp only [List.length_cons] at hlt hsp hrm' htg' ⊢; omega,
      by simp only [List.length_cons] at hlt hsp hrm' hrv' ⊢; omega⟩
  · have hne_rest : sndWord (r0 :: rs0) ≠ [] := by intro he; simp [he] at h2
    have hlt2 := pairWord_decomp_lt hne_rest
    have hnb := normOptBoolW_len_le (nthListW (drop5W (fstWord (sndWord (r0 :: rs0)))) tg)
    refine ⟨[true], false, false, _, rv, sndWord (sndWord (r0 :: rs0)), rfl,
      by rw [h1len]; simp only [List.length_cons] at hrm'; omega,
      by simp only [List.length_cons] at hlt hlt2 hrm' ⊢; omega, ?_, ?_⟩
    · simp only [pairWord_length, h1len]
      simp only [List.length_cons] at hlt hlt2 hrm' htg'
      omega
    · simp only [List.length_cons] at hlt hlt2 hrm' hrv'
      omega
  · refine ⟨[], false, true, pairWord [true] tg, rv, sndWord (r0 :: rs0), rfl,
      by rw [h0len]; simp only [List.length_cons] at hrm'; omega,
      by simp only [List.length_cons] at hlt hrm' ⊢; omega, ?_, ?_⟩
    · rw [pairWord_length, h1len]
      simp only [List.length_cons] at hlt hrm' htg'
      omega
    · simp only [List.length_cons] at hlt hrm' hrv'
      omega
  · exact ⟨[], true, false, tg, rv, [], rfl, by simp, by simp,
      by simp only [h0len, Nat.mul_zero, Nat.add_zero, List.length_cons] at hrm' htg' ⊢; omega,
      by simp only [h0len, Nat.add_zero, List.length_cons] at hrm' hrv' ⊢; omega⟩

private theorem decodeParaBranchW_inv (u tg rv : Word) (r0 : Bool) (rs0 : Word)
    (hrm' : (r0 :: rs0).length ≤ u.length)
    (_htg' : tg.length + 4 * (r0 :: rs0).length ≤ 8 * u.length + 4)
    (hrv' : rv.length + (r0 :: rs0).length ≤ u.length) :
    ∃ (sk' : Word) (dn' ib' : Bool) (tg' rv' rm' : Word),
      decodeParaBranchW tg rv (r0 :: rs0) (sndWord (r0 :: rs0)) (drop5W (fstWord (r0 :: rs0))) =
        pairWord sk' (pairWord [dn'] (pairWord [ib'] (pairWord tg' (pairWord rv' rm')))) ∧
      sk'.length ≤ 2 * u.length + 1 ∧ rm'.length ≤ u.length ∧
      tg'.length + 4 * rm'.length ≤ 8 * u.length + 4 ∧ rv'.length + rm'.length ≤ u.length := by
  have hlt := pairWord_decomp_lt (z := r0 :: rs0) (by simp)
  have hdp := drop5W_len_le (fstWord (r0 :: rs0))
  have hsm := splitManySubtreesW_len_le (drop5W (fstWord (r0 :: rs0))) (sndWord (r0 :: rs0))
  have hfl := flattenW_len_le (fstWord (splitManySubtreesW (drop5W (fstWord (r0 :: rs0)))
    (sndWord (r0 :: rs0))))
  have hll := listLenW_len_le (flattenW (fstWord (splitManySubtreesW
    (drop5W (fstWord (r0 :: rs0))) (sndWord (r0 :: rs0)))))
  have hmv := mapVarTagsW_len_le (fstWord (splitManySubtreesW
    (drop5W (fstWord (r0 :: rs0))) (sndWord (r0 :: rs0)))) tg
  have hcg := capGuardW_len_le (r0 :: rs0) (sndWord (splitManySubtreesW
    (drop5W (fstWord (r0 :: rs0))) (sndWord (r0 :: rs0)))) []
  have hcg_val : (capGuardW (r0 :: rs0) (sndWord (splitManySubtreesW (drop5W (fstWord (r0 :: rs0)))
      (sndWord (r0 :: rs0)))) []).length ≤
      (sndWord (splitManySubtreesW (drop5W (fstWord (r0 :: rs0))) (sndWord (r0 :: rs0)))).length := by
    unfold capGuardW; split_ifs <;> simp
  dsimp only [decodeParaBranchW, decMkSt]
  refine ⟨_, false, true, _, rv, _, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons] at hsm hfl hll hlt hdp hrm' ⊢; omega
  · simp only [List.length_nil, Nat.max_zero, List.length_cons] at hcg hrm' ⊢; omega
  · simp only [List.length_nil, Nat.max_zero, List.length_cons] at hcg_val hmv hsm hlt hdp hrm' ⊢
    omega
  · simp only [List.length_nil, Nat.max_zero, List.length_cons] at hcg hrv' ⊢; omega

private theorem decodeBodyBranchW_inv (u : Word) (tg rv : Word) (r0 : Bool) (rs0 : Word)
    (hrm' : (r0 :: rs0).length ≤ u.length)
    (htg' : tg.length + 4 * (r0 :: rs0).length ≤ 8 * u.length + 4)
    (hrv' : rv.length + (r0 :: rs0).length ≤ u.length) :
    ∃ (sk' : Word) (dn' ib' : Bool) (tg' rv' rm' : Word),
      decodeBodyBranchW tg rv (r0 :: rs0) (sndWord (r0 :: rs0)) (take5W (fstWord (r0 :: rs0)))
        (drop5W (fstWord (r0 :: rs0))) =
        pairWord sk' (pairWord [dn'] (pairWord [ib'] (pairWord tg' (pairWord rv' rm')))) ∧
      sk'.length ≤ 2 * u.length + 1 ∧ rm'.length ≤ u.length ∧
      tg'.length + 4 * rm'.length ≤ 8 * u.length + 4 ∧ rv'.length + rm'.length ≤ u.length := by
  have hlt := pairWord_decomp_lt (z := r0 :: rs0) (by simp)
  have h1len : ([true] : Word).length = 1 := rfl
  have h0len : ([] : Word).length = 0 := rfl
  dsimp only [decodeBodyBranchW]
  by_cases h1 : (take5W (fstWord (r0 :: rs0)) == encTag5 4 && !(sndWord (r0 :: rs0)).isEmpty &&
      take5W (fstWord (sndWord (r0 :: rs0))) == encTag5 0) = true
  · simp only [h1, ↓reduceIte]
    have hne_rest : sndWord (r0 :: rs0) ≠ [] := by intro he; simp [he] at h1
    have hlt2 := pairWord_decomp_lt hne_rest
    by_cases h2 : (!(normOptBoolW (nthListW (drop5W (fstWord (sndWord (r0 :: rs0)))) tg)).isEmpty) = true
    · simp only [h2, ↓reduceIte, decMkSt]
      refine ⟨[true], false, true, tg, _, sndWord (sndWord (r0 :: rs0)), rfl,
        by rw [h1len]; simp only [List.length_cons] at hrm'; omega,
        by simp only [List.length_cons] at hlt hlt2 hrm' ⊢; omega, ?_, ?_⟩
      · simp only [List.length_cons] at hlt hlt2 hrm' htg'; omega
      · split_ifs <;> (simp only [List.length_cons] at hlt hlt2 hrm' hrv' ⊢; omega)
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte, decMkSt]
      exact ⟨[], true, true, tg, rv, [], rfl, by simp, by simp,
        by simp only [h0len, Nat.mul_zero, Nat.add_zero, List.length_cons] at hrm' htg' ⊢; omega,
        by simp only [h0len, Nat.add_zero, List.length_cons] at hrm' hrv' ⊢; omega⟩
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : (take5W (fstWord (r0 :: rs0)) == encTag5 3) = true
    · simp only [h3, ↓reduceIte, decMkSt]
      refine ⟨[], false, true, pairWord [] tg, rv, sndWord (r0 :: rs0), rfl,
        by simp, by simp only [List.length_cons] at hlt hrm' ⊢; omega, ?_, ?_⟩
      · rw [pairWord_length, h0len]
        simp only [List.length_cons] at hlt hrm' htg'
        omega
      · simp only [List.length_cons] at hlt hrm' hrv'
        omega
    · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (take5W (fstWord (r0 :: rs0)) == encTag5 15) = true
      · simp only [h4, ↓reduceIte, decMkSt]
        have hsp := splitSubtreeW_len_le (sndWord (r0 :: rs0))
        have hll := listLenW_len_le (fstWord (splitSubtreeW (sndWord (r0 :: rs0))))
        exact ⟨_, false, true, tg, rv, sndWord (splitSubtreeW (sndWord (r0 :: rs0))), rfl,
          by simp only [List.length_cons] at hlt hsp hll hrm' ⊢; omega,
          by simp only [List.length_cons] at hlt hsp hrm' ⊢; omega,
          by simp only [List.length_cons] at hlt hsp hrm' htg' ⊢; omega,
          by simp only [List.length_cons] at hlt hsp hrm' hrv' ⊢; omega⟩
      · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : (take5W (fstWord (r0 :: rs0)) == encTag5 16 && !(sndWord (r0 :: rs0)).isEmpty &&
            take5W (fstWord (sndWord (r0 :: rs0))) == encTag5 0) = true
        · simp only [h5, ↓reduceIte, decMkSt]
          have hne_rest : sndWord (r0 :: rs0) ≠ [] := by intro he; simp [he] at h5
          have hlt2 := pairWord_decomp_lt hne_rest
          have hnb := normOptBoolW_len_le (nthListW (drop5W (fstWord (sndWord (r0 :: rs0)))) tg)
          refine ⟨[true], false, true, _, rv, sndWord (sndWord (r0 :: rs0)), rfl,
            by rw [h1len]; simp only [List.length_cons] at hrm'; omega,
            by simp only [List.length_cons] at hlt hlt2 hrm' ⊢; omega, ?_, ?_⟩
          · simp only [pairWord_length, h1len]
            simp only [List.length_cons] at hlt hlt2 hrm' htg'
            omega
          · simp only [List.length_cons] at hlt hlt2 hrm' hrv'
            omega
        · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]
          by_cases h6 : (take5W (fstWord (r0 :: rs0)) == encTag5 14) = true
          · simp only [h6, ↓reduceIte]
            exact decodeParaBranchW_inv u tg rv r0 rs0 hrm' htg' hrv'
          · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte, decMkSt]
            exact ⟨[], true, true, tg, rv, [], rfl, by simp, by simp,
              by simp only [h0len, Nat.mul_zero, Nat.add_zero, List.length_cons] at hrm' htg' ⊢; omega,
              by simp only [h0len, Nat.add_zero, List.length_cons] at hrm' hrv' ⊢; omega⟩

/-- `decodeWordTokW` combinator in `CorePolyTimeFn`. -/
theorem core_decodeWordTokW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => decodeWordTokW (f x)) := by
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ (sk : Word) (dn ib : Bool) (tg rv rm : Word),
      acc = pairWord sk (pairWord [dn] (pairWord [ib] (pairWord tg (pairWord rv rm)))) ∧
      sk.length ≤ 2 * u.length + 1 ∧ rm.length ≤ u.length ∧
      tg.length + 4 * rm.length ≤ 8 * u.length + 4 ∧ rv.length + rm.length ≤ u.length
  have hloop := core_iter_env (step := fun a _ => decodeTokStepW a)
    (core_listLen core_id)
    (core_pair (core_const []) (core_pair (core_const [false]) (core_pair (core_const [false])
      (core_pair (core_const (pairWord [false] [])) (core_pair (core_const []) core_id)))))
    (core_comp core_decodeTokStepW core_fst) Inv 30 1
    (fun u => ⟨[], false, false, pairWord [false] [], [], u, rfl, by simp, Nat.le_refl _,
      by simp [pairWord_length]; omega, by simp⟩)
    (fun u acc ⟨sk, dn, ib, tg, rv, rm, hacc', hsk, hrm', htg', hrv'⟩ => by
      subst hacc'
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, pairWord_length]
        simp only [List.length_singleton, Nat.pow_one]
        omega
      · dsimp only [decodeTokStepW, decMkSt]
        simp only [fstWord_pairWord, sndWord_pairWord]
        cases hsk0 : sk with
        | cons _ bs =>
            rw [hsk0] at hsk
            simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.tail_cons,
              List.length_cons] at hsk ⊢
            exact ⟨bs, dn, ib, tg, rv, rm, rfl, by omega, hrm', htg', hrv'⟩
        | nil =>
            simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
            cases dn
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hrm0 : rm with
              | nil =>
                  simp only [List.isEmpty_nil, ↓reduceIte]
                  exact ⟨[], true, ib, tg, rv, [], rfl, by simp, by simp,
                    by simpa [hrm0] using htg', by simp; omega⟩
              | cons r0 rs0 =>
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                  rw [hrm0] at hrm' htg' hrv'
                  cases ib
                  · simp only [Bool.not_false, ↓reduceIte]
                    exact decodeLam1BranchW_inv u tg rv r0 rs0 hrm' htg' hrv'
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    exact decodeBodyBranchW_inv u tg rv r0 rs0 hrm' htg' hrv'
            · simp only [↓reduceIte]
              exact ⟨[], true, ib, tg, rv, rm, rfl, by simp, hrm', htg', hrv'⟩)
  have hrem0 := core_snd_of (core_snd_of core_id)
  have hinit0 := core_revBits (core_fst_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of
    (core_comp hloop hrem0))))))
  have hcond := core_andBool (core_andBool (core_andBool (core_isNonEmpty core_id)
      (core_isNonEmpty core_snd)) (core_eq core_fst (core_const (encTok .tLam))))
    (core_eq (core_fst_of core_snd) (core_const (encTok .lam)))
  have hbase : CorePolyTimeFn decodeWordTokW :=
    (core_iteBool hcond hinit0 (core_const [])).of_eq fun _ => rfl
  exact core_comp hbase hf

private theorem decodeTokStepW_skip (d ib : Bool) (tags : List (Option Bool))
    (rv : LLLWord) (rm : List LLLTok) :
    ∀ n : Nat, Nat.iterate decodeTokStepW n (encDecSt (n, d, ib, tags, rv, rm)) =
      encDecSt (0, d, ib, tags, rv, rm)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      have h1 : decodeTokStepW (encDecSt (n + 1, d, ib, tags, rv, rm)) =
          encDecSt (n, d, ib, tags, rv, rm) := by
        simp [encDecSt, decodeTokStepW, encNat, List.replicate_succ]
      rw [h1]; exact decodeTokStepW_skip d ib tags rv rm n

private theorem decodeTokStepW_done (ib : Bool) (tags : List (Option Bool))
    (rv : LLLWord) (rm : List LLLTok) :
    ∀ n : Nat, Nat.iterate decodeTokStepW n (encDecSt (0, true, ib, tags, rv, rm)) =
      encDecSt (0, true, ib, tags, rv, rm)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      have h1 : decodeTokStepW (encDecSt (0, true, ib, tags, rv, rm)) =
          encDecSt (0, true, ib, tags, rv, rm) := by
        simp [encDecSt, decodeTokStepW, encNat]
      rw [h1]; exact decodeTokStepW_done ib tags rv rm n

private def isBodyStepTermW : LLLTerm → Bool
  | .var _ | .lam _ _ | .weakenBang _ _ | .paraProm _ _ => true
  | .app (.var _) _ | .contractBang (.var _) _ => true
  | _ => false

private theorem decodeWordBody_of_not_stepW (tags : List (Option Bool)) :
    ∀ u : LLLTerm, isBodyStepTermW u = false → decodeWordBody tags u = []
  | .app f _, h => by
      cases f with
      | var _ => simp [isBodyStepTermW] at h
      | _ => rfl
  | .contractBang s _, h => by
      cases s with
      | var _ => simp [isBodyStepTermW] at h
      | _ => rfl
  | .unitVal, _ | .letUnit _ _, _ | .pair _ _, _ | .letPair _ _, _
  | .inl _ _, _ | .inr _ _, _ | .caseSum _ _ _ _, _ | .tLam _, _
  | .tApp _ _, _ | .lightProm _ _, _ => rfl

private theorem decodeTokStepW_body_halt_step (tags : List (Option Bool)) (revOut : LLLWord) :
    ∀ u : LLLTerm, isBodyStepTermW u = false →
      decodeTokStepW (encDecSt (0, false, true, tags, revOut, toToks u)) =
        encDecSt (0, true, true, tags, revOut, [])
  | .app f rest, h => by
      cases f with
      | var _ => simp [isBodyStepTermW] at h
      | lightProm o _ =>
          cases o <;>
            simp [encDecSt, decodeTokStepW, decodeBodyBranchW, decMkSt, encNat, toToks,
              encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
              sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]
      | _ =>
          simp [encDecSt, decodeTokStepW, decodeBodyBranchW, decMkSt, encNat, toToks,
            encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
            sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]
  | .contractBang s rest, h => by
      cases s with
      | var _ => simp [isBodyStepTermW] at h
      | lightProm o _ =>
          cases o <;>
            simp [encDecSt, decodeTokStepW, decodeBodyBranchW, decMkSt, encNat, toToks,
              encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
              sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]
      | _ =>
          simp [encDecSt, decodeTokStepW, decodeBodyBranchW, decMkSt, encNat, toToks,
            encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
            sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]
  | .lightProm o _, _ => by
      cases o <;>
        simp [encDecSt, decodeTokStepW, decodeBodyBranchW, decMkSt, encNat, toToks,
          encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
          sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]
  | .unitVal, _ | .letUnit _ _, _ | .pair _ _, _ | .letPair _ _, _
  | .inl _ _, _ | .inr _ _, _ | .caseSum _ _ _ _, _ | .tLam _, _
  | .tApp _ _, _ => by
      simp [encDecSt, decodeTokStepW, decodeBodyBranchW, decMkSt, encNat, toToks,
        encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
        sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]

private theorem decodeTokStepW_body_halt {u : LLLTerm} (hu : isBodyStepTermW u = false)
    (tags : List (Option Bool)) (revOut : LLLWord) :
    Nat.iterate decodeTokStepW (toToks u).length
        (encDecSt (0, false, true, tags, revOut, toToks u)) =
      encDecSt (0, true, true, tags, (decodeWordBody tags u).reverse ++ revOut, []) := by
  have hpos : 1 ≤ (toToks u).length := by rw [toToks_length_all.1]; exact termSize_pos u
  have hlen : (toToks u).length = ((toToks u).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  rw [hlen, Function.iterate_add_apply, Function.iterate_one,
    decodeTokStepW_body_halt_step tags revOut u hu, decodeTokStepW_done,
    decodeWordBody_of_not_stepW tags u hu]
  rfl

private theorem encWordList_cons_eq (w : Word) (ws : List Word) :
    encWordList (w :: ws) = pairWord w (encWordList ws) := rfl

private theorem decodeTokStepW_body_contract_step (i : Nat) (b : LLLTerm)
    (tags : List (Option Bool)) (revOut : LLLWord) :
    decodeTokStepW (encDecSt (0, false, true, tags, revOut, .contractBang :: .var i :: toToks b)) =
      encDecSt (1, false, true, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) := by
  have htg_eq : normOptBoolW (nthListW (drop5W (encTok (.var i)))
      (encWordList (tags.map encOptBool))) = encOptBool (tags[i]?).join := by
    rw [drop5W_encTok, LLLTok.payload, nthListW_encOptBool, normOptBoolW_enc]
  unfold decodeTokStepW decodeBodyBranchW
  simp only [encDecSt, decMkSt, encNat, encTokList_cons_eq, pairWord_isEmpty_eq_false,
    fstWord_pairWord, sndWord_pairWord, take5W_encTok, LLLTok.tag, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons, Bool.not_false,
    Bool.true_and, beq_self_eq_true, htg_eq, List.map_cons, encWordList_cons_eq]
  simp (discharger := decide) only [encTag5_beq_nat]
  rfl

private theorem decodeTokStepW_skip_succ (n : Nat) (d ib : Bool) (tags : List (Option Bool))
    (rv : LLLWord) (rm : List LLLTok) :
    decodeTokStepW (encDecSt (n + 1, d, ib, tags, rv, rm)) = encDecSt (n, d, ib, tags, rv, rm) := by
  unfold decodeTokStepW
  simp [encDecSt, encNat, List.replicate_succ, fstWord_pairWord, sndWord_pairWord]

private theorem decodeTokStepW_done_one (ib : Bool) (tags : List (Option Bool))
    (rv : LLLWord) (rm : List LLLTok) :
    decodeTokStepW (encDecSt (0, true, ib, tags, rv, rm)) = encDecSt (0, true, ib, tags, rv, rm) := by
  unfold decodeTokStepW
  simp [encDecSt, encNat, fstWord_pairWord, sndWord_pairWord]

private theorem decodeTokStepW_body_var_step (i : Nat) (tags : List (Option Bool)) (revOut : LLLWord) :
    decodeTokStepW (encDecSt (0, false, true, tags, revOut, [.var i])) =
      encDecSt (0, true, true, tags, revOut, []) := by
  unfold decodeTokStepW decodeBodyBranchW
  simp [encDecSt, decMkSt, encNat, encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false,
    fstWord_pairWord, sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]

private theorem decodeTokStepW_body_app_none_step (i : Nat) (rest : LLLTerm)
    (tags : List (Option Bool)) (revOut : LLLWord) (htg : (tags[i]?).join = none) :
    decodeTokStepW (encDecSt (0, false, true, tags, revOut, .app :: .var i :: toToks rest)) =
      encDecSt (0, true, true, tags, revOut, []) := by
  have htg_nil : normOptBoolW (nthListW (drop5W (encTok (.var i)))
      (encWordList (tags.map encOptBool))) = [] := by
    rw [drop5W_encTok, LLLTok.payload, nthListW_encOptBool, htg]; rfl
  unfold decodeTokStepW decodeBodyBranchW
  simp [encDecSt, decMkSt, encNat, encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false,
    fstWord_pairWord, sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5, htg_nil]

private theorem decodeTokStepW_body_app_some_step (i : Nat) (b : Bool) (rest : LLLTerm)
    (tags : List (Option Bool)) (revOut : LLLWord) (htg : (tags[i]?).join = some b) :
    decodeTokStepW (encDecSt (0, false, true, tags, revOut, .app :: .var i :: toToks rest)) =
      encDecSt (1, false, true, tags, b :: revOut, toToks rest) := by
  have htg_b : normOptBoolW (nthListW (drop5W (encTok (.var i)))
      (encWordList (tags.map encOptBool))) = [b] := by
    rw [drop5W_encTok, LLLTok.payload, nthListW_encOptBool, htg, normOptBoolW_enc]; rfl
  unfold decodeTokStepW decodeBodyBranchW
  simp only [encDecSt, decMkSt, encNat, encTokList_cons_eq, pairWord_isEmpty_eq_false,
    fstWord_pairWord, sndWord_pairWord, take5W_encTok, LLLTok.tag, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.headD_cons, Bool.not_false,
    Bool.true_and, beq_self_eq_true, htg_b, List.isEmpty_cons]
  cases b <;> rfl

private theorem decodeTokStepW_body_lam_step (_ty : LLLTy) (b : LLLTerm)
    (tags : List (Option Bool)) (revOut : LLLWord) :
    decodeTokStepW (encDecSt (0, false, true, tags, revOut, .lam :: toToks b)) =
      encDecSt (0, false, true, none :: tags, revOut, toToks b) := by
  unfold decodeTokStepW decodeBodyBranchW
  simp [encDecSt, decMkSt, encNat, encTokList_cons_eq, pairWord_isEmpty_eq_false,
    fstWord_pairWord, sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5, encOptBool,
    encWordList_cons_eq]

private theorem decodeTokStepW_body_weaken_step (s b : LLLTerm)
    (tags : List (Option Bool)) (revOut : LLLWord) :
    decodeTokStepW (encDecSt (0, false, true, tags, revOut, .weakenBang :: (toToks s ++ toToks b))) =
      encDecSt ((toToks s).length, false, true, tags, revOut, toToks b) := by
  unfold decodeTokStepW decodeBodyBranchW
  simp [encDecSt, decMkSt, encNat, encTokList_cons_eq, pairWord_isEmpty_eq_false,
    fstWord_pairWord, sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5,
    splitSubtreeW_enc, listLenW_encTokList]

private theorem decodeTokStepW_body_para_step (args : List LLLTerm) (b : LLLTerm)
    (tags : List (Option Bool)) (revOut : LLLWord) :
    decodeTokStepW (encDecSt (0, false, true, tags, revOut,
        .paraProm args.length :: (toToksList args ++ toToks b))) =
      encDecSt ((toToksList args).length, false, true,
        args.map (fun a => match a with | .var j => (tags[j]?).join | _ => none),
        revOut, toToks b) := by
  have htags : List.map (fun a => match toToks a with | [.var j] => (tags[j]?).join | _ => none) args =
      List.map (fun a => match a with | .var j => (tags[j]?).join | _ => none) args := by
    congr 1; funext a; cases a with
    | var j => simp [toToks]
    | lightProm o _ => cases o <;> simp [toToks]
    | _ => simp [toToks]
  have hcap_b : capGuardW (encTokList (.paraProm args.length :: (toToksList args ++ toToks b)))
      (encTokList (toToks b)) [] = encTokList (toToks b) := by
    refine capGuardW_of_le ?_
    rw [encTokList_cons_eq, pairWord_length, encTokList_append_len]
    omega
  unfold decodeTokStepW decodeBodyBranchW
  simp only [encDecSt, decodeParaBranchW, decMkSt, show encNat 0 = [] from rfl, encTokList_cons_eq,
    pairWord_isEmpty_eq_false, fstWord_pairWord, sndWord_pairWord, take5W_encTok, drop5W_encTok,
    LLLTok.tag, LLLTok.payload, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.headD_cons, Bool.not_false, Bool.true_and]
  simp (discharger := decide) only [encTag5_beq_nat]
  simp only [show (14 == 4) = false by decide, show (14 == 3) = false by decide,
    show (14 == 15) = false by decide, show (14 == 16) = false by decide,
    show (14 == 14) = true by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [encTokList_cons_eq] at hcap_b
  rw [splitManySubtreesW_enc args (toToks b), fstWord_pairWord, sndWord_pairWord,
    hcap_b, mapVarTagsW_enc, flattenW_encTokListList, flatten_map_toToks_sound,
    listLenW_encTokList, htags]

private theorem encDecSt_revOut (sk : Nat) (dn ib : Bool) (tg : List (Option Bool))
    (rv : LLLWord) (rm : List LLLTok) :
    fstWord (sndWord (sndWord (sndWord (sndWord (encDecSt (sk, dn, ib, tg, rv, rm)))))) = rv := by
  simp [encDecSt, fstWord_pairWord, sndWord_pairWord]

private theorem decodeTokStepW_body_toToks :
    ∀ (u : LLLTerm) (tags : List (Option Bool)) (revOut : LLLWord),
      fstWord (sndWord (sndWord (sndWord (sndWord
        (Nat.iterate decodeTokStepW (toToks u).length
          (encDecSt (0, false, true, tags, revOut, toToks u))))))) =
        (decodeWordBody tags u).reverse ++ revOut
  | .var i, tags, revOut => by
      change fstWord (sndWord (sndWord (sndWord (sndWord
        (decodeTokStepW (encDecSt (0, false, true, tags, revOut, [.var i]))))))) = revOut
      rw [decodeTokStepW_body_var_step, encDecSt_revOut]
  | .app f rest, tags, revOut => by
      cases f with
      | var i =>
          simp only [toToks, List.cons_append, List.nil_append, List.length_cons, decodeWordBody]
          rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
          cases htg : (tags[i]?).join with
          | none =>
              rw [decodeTokStepW_body_app_none_step i rest tags revOut htg,
                decodeTokStepW_done_one, decodeTokStepW_done, encDecSt_revOut]
              simp [htg]
          | some b =>
              rw [decodeTokStepW_body_app_some_step i b rest tags revOut htg,
                decodeTokStepW_skip_succ, decodeTokStepW_body_toToks rest tags (b :: revOut)]
              simp [htg, List.append_assoc]
      | _ =>
          rw [decodeTokStepW_body_halt rfl tags revOut, encDecSt_revOut]
  | .lam ty b, tags, revOut => by
      simp only [toToks, List.length_cons, decodeWordBody]
      rw [Function.iterate_add_apply, Function.iterate_one,
        decodeTokStepW_body_lam_step ty b tags revOut]
      exact decodeTokStepW_body_toToks b (none :: tags) revOut
  | .weakenBang s b, tags, revOut => by
      simp only [toToks, List.length_cons, List.length_append, decodeWordBody]
      rw [Function.iterate_add_apply, Nat.add_comm (toToks s).length, Function.iterate_add_apply,
        Function.iterate_one, decodeTokStepW_body_weaken_step s b tags revOut, decodeTokStepW_skip]
      exact decodeTokStepW_body_toToks b tags revOut
  | .contractBang s b, tags, revOut => by
      cases s with
      | var i =>
          simp only [toToks, List.cons_append, List.nil_append, List.length_cons, decodeWordBody]
          rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
            decodeTokStepW_body_contract_step i b tags revOut, decodeTokStepW_skip_succ]
          exact decodeTokStepW_body_toToks b ((tags[i]?).join :: (tags[i]?).join :: tags) revOut
      | _ =>
          rw [decodeTokStepW_body_halt rfl tags revOut, encDecSt_revOut]
  | .paraProm args b, tags, revOut => by
      simp only [toToks, List.length_cons, List.length_append, decodeWordBody]
      rw [Function.iterate_add_apply, Nat.add_comm (toToksList args).length,
        Function.iterate_add_apply, Function.iterate_one,
        decodeTokStepW_body_para_step args b tags revOut, decodeTokStepW_skip]
      exact decodeTokStepW_body_toToks b _ revOut
  | .unitVal, tags, revOut | .letUnit _ _, tags, revOut | .pair _ _, tags, revOut
  | .letPair _ _, tags, revOut | .inl _ _, tags, revOut | .inr _ _, tags, revOut
  | .caseSum _ _ _ _, tags, revOut | .tLam _, tags, revOut | .tApp _ _, tags, revOut
  | .lightProm _ _, tags, revOut => by
      rw [decodeTokStepW_body_halt rfl tags revOut, encDecSt_revOut]

private def isLam1StepTermW : LLLTerm → Bool
  | .weakenBang _ _ | .lam _ _ => true
  | .contractBang (.var _) _ => true
  | _ => false

private theorem decodeWordLam1_of_not_stepW (tags : List (Option Bool)) :
    ∀ u : LLLTerm, isLam1StepTermW u = false → decodeWordLam1 tags u = []
  | .contractBang s _, h => by cases s with | var _ => simp [isLam1StepTermW] at h | _ => rfl
  | .var _, _ | .unitVal, _ | .letUnit _ _, _ | .app _ _, _ | .pair _ _, _
  | .letPair _ _, _ | .inl _ _, _ | .inr _ _, _ | .caseSum _ _ _ _, _ | .tLam _, _
  | .tApp _ _, _ | .lightProm _ _, _ | .paraProm _ _, _ => rfl

private theorem decodeTokStepW_lam1_halt_step (tags : List (Option Bool)) (revOut : LLLWord) :
    ∀ u : LLLTerm, isLam1StepTermW u = false →
      decodeTokStepW (encDecSt (0, false, false, tags, revOut, toToks u)) =
        encDecSt (0, true, false, tags, revOut, [])
  | .contractBang s _, h => by
      cases s with
      | var _ => simp [isLam1StepTermW] at h
      | lightProm o _ =>
          cases o <;>
            simp [encDecSt, decodeTokStepW, decodeLam1BranchW, decMkSt, encNat, toToks,
              encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
              sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]
      | _ =>
          simp [encDecSt, decodeTokStepW, decodeLam1BranchW, decMkSt, encNat, toToks,
            encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
            sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]
  | .lightProm o _, _ => by
      cases o <;>
        simp [encDecSt, decodeTokStepW, decodeLam1BranchW, decMkSt, encNat, toToks,
          encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
          sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]
  | .var _, _ | .unitVal, _ | .letUnit _ _, _ | .app _ _, _ | .pair _ _, _
  | .letPair _ _, _ | .inl _ _, _ | .inr _ _, _ | .caseSum _ _ _ _, _ | .tLam _, _
  | .tApp _ _, _ | .paraProm _ _, _ => by
      simp [encDecSt, decodeTokStepW, decodeLam1BranchW, decMkSt, encNat, toToks,
        encTokList_nil, encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord,
        sndWord_pairWord, take5W_encTok, LLLTok.tag, encTag5]

private theorem decodeTokStepW_lam1_halt {u : LLLTerm} (hu : isLam1StepTermW u = false)
    (tags : List (Option Bool)) (revOut : LLLWord) :
    Nat.iterate decodeTokStepW (toToks u).length
        (encDecSt (0, false, false, tags, revOut, toToks u)) =
      encDecSt (0, true, false, tags, (decodeWordLam1 tags u).reverse ++ revOut, []) := by
  have hpos : 1 ≤ (toToks u).length := by rw [toToks_length_all.1]; exact termSize_pos u
  have hlen : (toToks u).length = ((toToks u).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  rw [hlen, Function.iterate_add_apply, Function.iterate_one,
    decodeTokStepW_lam1_halt_step tags revOut u hu, decodeTokStepW_done,
    decodeWordLam1_of_not_stepW tags u hu]
  rfl

private theorem decodeTokStepW_lam1_toToks :
    ∀ (u : LLLTerm) (tags : List (Option Bool)) (revOut : LLLWord),
      fstWord (sndWord (sndWord (sndWord (sndWord
        (Nat.iterate decodeTokStepW (toToks u).length
          (encDecSt (0, false, false, tags, revOut, toToks u))))))) =
        (decodeWordLam1 tags u).reverse ++ revOut
  | .weakenBang s b, tags, revOut => by
      simp only [toToks, List.length_cons, List.length_append, decodeWordLam1]
      rw [Function.iterate_add_apply, Nat.add_comm (toToks s).length, Function.iterate_add_apply,
        Function.iterate_one]
      have h1 : decodeTokStepW (encDecSt (0, false, false, tags, revOut,
          .weakenBang :: (toToks s ++ toToks b))) =
          encDecSt ((toToks s).length, false, false, tags, revOut, toToks b) := by
        simp [encDecSt, decodeTokStepW, decodeLam1BranchW, decMkSt, encNat, encTokList_cons_eq,
          pairWord_isEmpty_eq_false, fstWord_pairWord, sndWord_pairWord, take5W_encTok,
          LLLTok.tag, encTag5, splitSubtreeW_enc, listLenW_encTokList]
      rw [h1, decodeTokStepW_skip]
      exact decodeTokStepW_lam1_toToks b tags revOut
  | .contractBang s b, tags, revOut => by
      cases s with
      | var i =>
          simp only [toToks, List.cons_append, List.length_cons, decodeWordLam1]
          rw [Function.iterate_add_apply, Function.iterate_add_apply]
          change fstWord (sndWord (sndWord (sndWord (sndWord
            (Nat.iterate decodeTokStepW (toToks b).length
              (decodeTokStepW (decodeTokStepW (encDecSt (0, false, false, tags, revOut,
                .contractBang :: .var i :: toToks b))))))))) = _
          have h1 : decodeTokStepW (encDecSt (0, false, false, tags, revOut,
              .contractBang :: .var i :: toToks b)) =
              encDecSt (1, false, false, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) := by
            have htg_eq : normOptBoolW (nthListW (drop5W (encTok (.var i)))
                (encWordList (tags.map encOptBool))) = encOptBool (tags[i]?).join := by
              rw [drop5W_encTok, LLLTok.payload, nthListW_encOptBool, normOptBoolW_enc]
            simp only [encDecSt, decodeTokStepW, decodeLam1BranchW, decMkSt, encNat,
              encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord, sndWord_pairWord,
              take5W_encTok, LLLTok.tag, encTag5, List.isEmpty_nil, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, List.headD_cons, Bool.not_false, Bool.true_and,
              beq_self_eq_true, htg_eq, List.map_cons, encWordList]
            rfl
          have h2 : decodeTokStepW (encDecSt (1, false, false,
              (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b)) =
              encDecSt (0, false, false, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) := by
            simp [encDecSt, decodeTokStepW, encNat]
          rw [h1, h2]
          exact decodeTokStepW_lam1_toToks b ((tags[i]?).join :: (tags[i]?).join :: tags) revOut
      | _ =>
          rw [decodeTokStepW_lam1_halt rfl tags revOut]
          simp [encDecSt, fstWord_pairWord, sndWord_pairWord]
  | .lam _ b, tags, revOut => by
      simp only [toToks, List.length_cons, decodeWordLam1]
      rw [Function.iterate_add_apply, Function.iterate_one]
      have h1 : decodeTokStepW (encDecSt (0, false, false, tags, revOut, .lam :: toToks b)) =
          encDecSt (0, false, true, some true :: tags, revOut, toToks b) := by
        simp [encDecSt, decodeTokStepW, decodeLam1BranchW, decMkSt, encNat, encTokList_cons_eq,
          pairWord_isEmpty_eq_false, fstWord_pairWord, sndWord_pairWord, take5W_encTok,
          LLLTok.tag, encTag5, encOptBool, encWordList]
      rw [h1]
      exact decodeTokStepW_body_toToks b (some true :: tags) revOut
  | .var _, tags, revOut | .unitVal, tags, revOut | .letUnit _ _, tags, revOut
  | .app _ _, tags, revOut | .pair _ _, tags, revOut | .letPair _ _, tags, revOut
  | .inl _ _, tags, revOut | .inr _ _, tags, revOut | .caseSum _ _ _ _, tags, revOut
  | .tLam _, tags, revOut | .tApp _ _, tags, revOut | .lightProm _ _, tags, revOut
  | .paraProm _ _, tags, revOut => by
      rw [decodeTokStepW_lam1_halt rfl tags revOut]
      simp [encDecSt, fstWord_pairWord, sndWord_pairWord]

private theorem decodeWordTokW_of_ne_head (hd : LLLTok) (rs : List LLLTok)
    (hne : hd.tag ≠ 10) : decodeWordTokW (encTokList (hd :: rs)) = [] := by
  have heq_f : (encTok hd == encTok .tLam) = false := by
    refine beq_false_of_ne fun h => ?_
    have h1 := congrArg take5W h
    rw [take5W_encTok, take5W_encTok] at h1
    have h2 : (encTag5 hd.tag == encTag5 10) = true := beq_iff_eq.mpr h1
    rw [encTag5_beq_false (lllTok_tag_le hd) (by decide) hne] at h2
    cases h2
  unfold decodeWordTokW
  rw [encTokList_cons_eq, pairWord_isEmpty_eq_false, fstWord_pairWord, heq_f]
  simp

private theorem decodeWordTokW_of_ne_second (hd : LLLTok) (rs : List LLLTok)
    (hne : hd.tag ≠ 3) : decodeWordTokW (encTokList (.tLam :: hd :: rs)) = [] := by
  have heq_f : (encTok hd == encTok .lam) = false := by
    refine beq_false_of_ne fun h => ?_
    have h1 := congrArg take5W h
    rw [take5W_encTok, take5W_encTok] at h1
    have h2 : (encTag5 hd.tag == encTag5 3) = true := beq_iff_eq.mpr h1
    rw [encTag5_beq_false (lllTok_tag_le hd) (by decide) hne] at h2
    cases h2
  unfold decodeWordTokW
  rw [encTokList_cons_eq, encTokList_cons_eq, pairWord_isEmpty_eq_false, sndWord_pairWord,
    pairWord_isEmpty_eq_false, fstWord_pairWord, fstWord_pairWord, heq_f]
  simp

private theorem decMkSt_init_tok (tags : List (Option Bool)) (rm : List LLLTok) :
    pairWord [] (pairWord [false] (pairWord [false] (pairWord (encWordList (tags.map encOptBool))
      (pairWord [] (encTokList rm))))) = encDecSt (0, false, false, tags, [], rm) :=
  rfl

private theorem decodeWordTokW_tLam_ne {b : LLLTerm} (hb : headTagOf b ≠ 3)
    (hdl : decodeWordLLL (.tLam b) = []) :
    decodeWordTokW (encTokList (toToks (.tLam b))) = decodeWordLLL (.tLam b) := by
  rcases toToks_head_tag_eq b with ⟨hd, rs, hrs, htg⟩
  rw [hdl, show toToks (.tLam b) = .tLam :: toToks b from rfl, hrs]
  exact decodeWordTokW_of_ne_second hd rs (by rw [htg]; exact hb)

private theorem decodeWordTokW_head_ne {t : LLLTerm} (ht : headTagOf t ≠ 10)
    (hdl : decodeWordLLL t = []) :
    decodeWordTokW (encTokList (toToks t)) = decodeWordLLL t := by
  rcases toToks_head_tag_eq t with ⟨hd, rs, hrs, htg⟩
  rw [hdl, hrs]
  exact decodeWordTokW_of_ne_head hd rs (by rw [htg]; exact ht)

/-- Exact simulation of `decodeWordLLL` by `decodeWordTokW` on serialized `LLL2` terms. -/
theorem decodeWordTokW_enc (t : LLLTerm) :
    decodeWordTokW (encTokList (toToks t)) = decodeWordLLL t := by
  cases t with
  | tLam b =>
      cases b with
      | lam _ body =>
          unfold decodeWordTokW decodeWordLLL
          rw [show toToks (.tLam (.lam _ body)) = .tLam :: .lam :: toToks body from rfl,
            encTokList_cons_eq, encTokList_cons_eq]
          simp only [pairWord_isEmpty_eq_false, Bool.not_false, sndWord_pairWord,
            fstWord_pairWord, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            listLenW_encTokList, encNat, List.length_replicate]
          rw [show (pairWord [false] [] : Word) = encWordList ([some false].map encOptBool) from rfl,
            decMkSt_init_tok, decodeTokStepW_lam1_toToks body [some false] [], List.append_nil,
            revBitsW_eq, List.reverse_reverse]
      | lightProm o _ =>
          cases o
          · exact decodeWordTokW_tLam_ne (by simp [headTagOf]) rfl
          · exact decodeWordTokW_tLam_ne (by simp [headTagOf]) rfl
      | var _ | unitVal | letUnit _ _ | app _ _ | pair _ _ | letPair _ _ | inl _ _ | inr _ _
      | caseSum _ _ _ _ | tLam _ | tApp _ _ | paraProm _ _ | weakenBang _ _ | contractBang _ _ =>
          exact decodeWordTokW_tLam_ne (by simp [headTagOf]) rfl
  | lightProm o _ =>
      cases o
      · exact decodeWordTokW_head_ne (by simp [headTagOf]) rfl
      · exact decodeWordTokW_head_ne (by simp [headTagOf]) rfl
  | var _ | unitVal | letUnit _ _ | lam _ _ | app _ _ | pair _ _ | letPair _ _ | inl _ _ | inr _ _
  | caseSum _ _ _ _ | tApp _ _ | paraProm _ _ | weakenBang _ _ | contractBang _ _ =>
      exact decodeWordTokW_head_ne (by simp [headTagOf]) rfl

end PNP.LightLinearLogic

