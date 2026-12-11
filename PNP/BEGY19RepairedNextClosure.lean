/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextClosureCore

/-!
# Repaired `Next'` Closure: Case-1 & Case-2b Impossibility (`BEGY '19` §4)

Closes the two impossibility branches underlying `Theorem 4.7` for repaired `alg1RepNext`
(`[BEGY-E5]` and `[BEGY-E5b]`):

1. **`case1_rep_impossible` (`w* ≤ 2 * m`):** Connects live repaired executions to
   `arith_case1_repaired`.
2. **`case2b_rep_impossible` (`2 * m < w*`):** Connects live repaired executions to
   `arith_case2b_repaired`.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextClosure

open PNP.BEGY19BlockchainFeedbackCodingCore
open PNP.BEGY19RepairedNextEpochsCore
open PNP.BEGY19RepairedNextFarkas
open PNP.BEGY19RepairedNextFarkasCase2
open PNP.BEGY19RepairedNextEpochs
open PNP.BEGY19RepairedNextClosureCore

private theorem uncOf_eq_trace_local {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (who : Party) (r : Nat) :
    uncOf π₀ x y hist who r =
      (partyTraceAux π₀ who (ownNextOf π₀ x y who) hist hist.length).1 r := by
  cases who <;> rfl

private theorem prevSameParty_eq_of_speaker_local {n : Nat} (hist : List (Alg1Entry n))
    (who : Party) (r : Nat) (hr : 0 < r) (hsp : speakerAt? hist r = some who) :
    prevSameParty hist who r = r := by
  have hre : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hre]
  dsimp only [prevSameParty]
  rw [← hre, hsp]
  simp

private theorem uncOf_speaker {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (hist : List (Alg1Entry n)) (who : Party) {r : Nat}
    (hu : uncOf π₀ x y hist who r = true) :
    0 < r ∧ r ≤ hist.length ∧ speakerAt? hist r = some who := by
  rw [uncOf_eq_trace_local] at hu
  have hs := (partyTraceAux_spec π₀ who (ownNextOf π₀ x y who) hist hist.length).1 r hu
  exact ⟨hs.1, hs.2.1, hs.2.2⟩

private theorem epPrimaryRound_bounds {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (who : Party) {ep : Alg1RepEpoch} (hsp : RepEpochStepSpec m hist ep) :
    ep.startRound ≤ epPrimaryRound who ep ∧ epPrimaryRound who ep ≤ ep.endRound ∧
      speakerAt? hist (epPrimaryRound who ep) = some who := by
  rcases hsp with ⟨h1 | h2, hspA, hspB, _⟩ <;> cases who <;>
    simp [epPrimaryRound, hspA, hspB] <;> omega

private theorem filter_length_le_of_imp {α : Type} (L : List α) (P Q : α → Bool)
    (himp : ∀ a ∈ L, P a = true → Q a = true) :
    (L.filter P).length ≤ (L.filter Q).length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      have ih0 := ih (fun x hx => himp x (List.mem_cons_of_mem _ hx))
      simp only [List.filter_cons]
      cases hP : P a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hQ : Q a = true
        · simp [hQ, List.length_cons]; omega
        · simp [hQ]; exact ih0
      · have hQ := himp a List.mem_cons_self hP
        simp only [hQ, ↓reduceIte, List.length_cons]; omega

private theorem countPredBetween_speaker_unc_eq {n : Nat} {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (x : X) (y : Y) (hist : List (Alg1Entry n))
    (who : Party) (a b : Nat) :
    countPredBetween (fun r => decide (speakerAt? hist r = some who) && uncOf π₀ x y hist who r)
      a b = countPredBetween (uncOf π₀ x y hist who) a b := by
  dsimp only [countPredBetween]
  have hc : ∀ lim, countPredUp
      (fun r => decide (speakerAt? hist r = some who) && uncOf π₀ x y hist who r) lim =
      countPredUp (uncOf π₀ x y hist who) lim := fun lim => by
    apply countPredUp_congr; intro r _ _
    cases hu : uncOf π₀ x y hist who r
    · simp
    · simp [(uncOf_speaker π₀ x y hist who hu).2.2]
  rw [hc a, hc b]

private theorem countPredUp_unc_add_cor {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (who : Party) {lim : Nat}
    (hlim : lim ≤ hist.length) :
    countPredUp (uncOf π₀ x y hist who) lim + countPredUp (corOf π₀ x y hist who) lim =
      countParty who (hist.take lim) := by
  rw [← countPredUp_speaker_eq_countParty who hist lim hlim]
  have hsp := countPredBetween_split_pred (fun r => decide (speakerAt? hist r = some who))
    (uncOf π₀ x y hist who) (Nat.zero_le lim)
  have hz : ∀ Q : Nat → Bool, countPredUp Q 0 = 0 := fun _ => rfl
  dsimp only [countPredBetween] at hsp
  simp only [hz, Nat.sub_zero] at hsp
  have h1 : countPredUp (fun r => decide (speakerAt? hist r = some who) &&
      uncOf π₀ x y hist who r) lim = countPredUp (uncOf π₀ x y hist who) lim := by
    apply countPredUp_congr; intro r _ _
    cases hu : uncOf π₀ x y hist who r
    · simp
    · simp [(uncOf_speaker π₀ x y hist who hu).2.2]
  have h2 : countPredUp (fun r => decide (speakerAt? hist r = some who) &&
      !uncOf π₀ x y hist who r) lim = countPredUp (corOf π₀ x y hist who) lim := rfl
  omega

private theorem countEpP_eq_zero_local (eps : List Alg1RepEpoch) (P : Alg1RepEpoch → Bool)
    (h : ∀ ep ∈ eps, P ep = false) : countEpP eps P = 0 := by
  induction eps with
  | nil => rfl
  | cons ep rest ih =>
      have ht : countEpP rest P = 0 := ih (fun e he => h e (List.mem_cons_of_mem ep he))
      rw [countEpP, List.countP_cons, h ep List.mem_cons_self]
      change countEpP rest P + 0 = 0
      omega

private theorem pairwise_append_right {α : Type} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : (l₁ ++ l₂).Pairwise R) : l₂.Pairwise R := by
  induction l₁ with
  | nil => exact h
  | cons _ _ ih => exact ih (List.pairwise_cons.mp h).2

private theorem countEpP_split_roles (who : Party) (p : Alg1RepEpoch → Bool)
    (eps : List Alg1RepEpoch) :
    countEpP eps p =
      countEpP eps (fun ep => epIsSkipMain who ep && p ep) +
      countEpP eps (fun ep => epIsBothFF ep && p ep) +
      countEpP eps (fun ep => epIsExParty who ep && p ep) := by
  induction eps with
  | nil => simp [countEpP]
  | cons hd tl ih =>
      simp only [countEpP, List.countP_cons] at ih ⊢
      cases who <;> cases ha : hd.aSkipped <;> cases hb : hd.bSkipped <;> cases hp : p hd <;>
        simp [epIsSkipMain, epIsBothTT, epIsBothFF, epIsExParty, Party.other, ha, hb, hp]
          at ih ⊢ <;> omega

private theorem phiBonus_to_L_ineq {A B k L : Nat} (pB : Bool) (hk : k < L)
    (h : 2 * A + phiBonus k pB ≤ 2 * B + k) :
    (L % 2 = 0 → 2 * A + 2 ≤ 2 * B + L) ∧
    (L % 2 = 1 → 2 * A + 1 ≤ 2 * B + L) := by
  dsimp only [phiBonus] at h
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1 <;> cases pB
  · simp [hk0] at h; exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp [hk0] at h; exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp [hk1] at h; exact ⟨fun _ => by omega, fun _ => by omega⟩
  · simp [hk1] at h; exact ⟨fun _ => by omega, fun _ => by omega⟩

private theorem countRepBoth_eq_tt_add_ff (eps : List Alg1RepEpoch) :
    countRepBoth eps = countEpP eps epIsBothTT + countEpP eps epIsBothFF := by
  induction eps with
  | nil => rfl
  | cons hd tl ih =>
      simp only [countRepBoth, countEpP, List.countP_cons, epIsBothTT, epIsBothFF] at ih ⊢
      rcases Bool.dichotomy hd.aSkipped with ha | ha <;>
        rcases Bool.dichotomy hd.bSkipped with hb | hb <;>
        simp [ha, hb] at ih ⊢ <;> omega

private theorem countRepExtra_eq_countEpP (who : Party) (eps : List Alg1RepEpoch) :
    (if who = .alice then countRepExtraA eps else countRepExtraB eps) =
      countEpP eps (epIsExParty who) := by
  induction eps with
  | nil => cases who <;> rfl
  | cons hd tl ih =>
      cases who <;>
        simp only [↓reduceIte, reduceCtorEq, countRepExtraA, countRepExtraB,
          countEpP, List.countP_cons, epIsExParty] at ih ⊢ <;>
        rcases Bool.dichotomy hd.aSkipped with ha | ha <;>
        rcases Bool.dichotomy hd.bSkipped with hb | hb <;>
        simp [ha, hb] at ih ⊢ <;> omega

private theorem filter_split_le_lt (rEnd : Nat) (P : List Nat) :
    P.length = (P.filter (fun q => decide (q ≤ rEnd))).length +
      (P.filter (fun q => decide (rEnd < q))).length := by
  simp only [← List.countP_eq_length_filter]
  induction P with
  | nil => rfl
  | cons a t ih =>
      simp only [List.countP_cons, List.length_cons]
      have hpt : (if decide (a ≤ rEnd) = true then 1 else 0) +
          (if decide (rEnd < a) = true then 1 else 0) = 1 := by
        split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega
      omega

private theorem repPartyCounts_le_of_eq {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (who : Party)
    (eps₁ eps₂ allEps : List Alg1RepEpoch) (happ : eps₁ ++ eps₂ = allEps) :
    let s1 := repPartyCounts π₀ x y hist who eps₁
    let sa := repPartyCounts π₀ x y hist who allEps
    s1.e_uu ≤ sa.e_uu ∧ s1.e_uc ≤ sa.e_uc ∧ s1.e_cu ≤ sa.e_cu ∧ s1.e_cc ≤ sa.e_cc ∧
    s1.m_1 ≤ sa.m_1 ∧ s1.u_fb_u ≤ sa.u_fb_u ∧ s1.u_fb_c ≤ sa.u_fb_c ∧ s1.c_1 ≤ sa.c_1 ∧
    s1.c_fb_c ≤ sa.c_fb_c ∧ s1.c_fb_u ≤ sa.c_fb_u ∧
    s1.c_ns_ff ≤ sa.c_ns_ff ∧ s1.u_ns_ff ≤ sa.u_ns_ff := by
  subst happ
  simp only [repPartyCounts, countEpP_append]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private theorem repPartyCounts_predBetween_eq {n : Nat} {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n))
    (who : Party) (rEnd remA remB : Nat) (pTail : Option Party)
    (hr2m : 2 * m ≤ rEnd) (hrb : remB ≤ remA) (hra : remA ≤ 1)
    (eps : List Alg1RepEpoch)
    (htil : RepEpochTiling (2 * m + 1) none eps (rEnd + 1 - remA - remB) pTail)
    (hspec : ∀ ep ∈ eps, RepEpochStepSpec m hist ep)
    (htr1 : remA = 1 → remB = 0 → speakerAt? hist rEnd = some .alice)
    (htr2 : remA = 1 → remB = 1 →
      speakerAt? hist (rEnd - 1) = some .alice ∧ speakerAt? hist rEnd = some .bob) :
    let st := repPartyCounts π₀ x y hist who eps
    let unc := uncOf π₀ x y hist who
    let cor := corOf π₀ x y hist who
    let remW := if who = .alice then remA else remB
    let rTr := rEnd - if who = .alice ∧ remB = 1 then 1 else 0
    countPredBetween unc (2 * m) rEnd =
      st.m_1 + st.u_fb_u + st.u_fb_c + st.u_ns_ff + 2 * st.e_uu + st.e_uc + st.e_cu +
      (if remW = 1 ∧ unc rTr then 1 else 0) ∧
    countPredBetween cor (2 * m) rEnd =
      st.c_1 + st.c_fb_c + st.c_fb_u + st.c_ns_ff + st.e_cu + 2 * st.e_cc + st.e_uc +
      (if remW = 1 ∧ !unc rTr then 1 else 0) ∧
    countEpP eps (fun ep => !unc (epPrimaryRound who ep)) =
      st.c_1 + st.c_fb_c + st.c_fb_u + st.c_ns_ff + st.e_cu + st.e_cc ∧
    countEpP eps (fun ep => epIsExParty who ep &&
        (unc (epPrimaryRound who ep) || unc ep.endRound)) =
      st.e_uu + st.e_uc + st.e_cu := by
  intro st unc cor remW rTr
  have hheps : ∀ ep ∈ eps, ep.startRound ≤ ep.endRound ∧
      (ep.endRound - ep.startRound = 1 ∨ ep.endRound - ep.startRound = 2) ∧
      speakerAt? hist ep.startRound = some .alice ∧
      speakerAt? hist (ep.startRound + 1) = some .bob ∧
      (ep.endRound = ep.startRound + 2 →
        ep.aSkipped ≠ ep.bSkipped ∧ speakerAt? hist ep.endRound = ep.extraSpeaker ∧
        (ep.extraSpeaker = some .bob ↔ ep.aSkipped = true ∧ ep.bSkipped = false) ∧
        (ep.extraSpeaker = some .alice ↔ ep.bSkipped = true ∧ ep.aSkipped = false)) ∧
      (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none) := by
    intro ep hep
    rcases hspec ep hep with ⟨hl, h1, h2, _, _, _, _, h3, h4⟩
    exact ⟨by omega, hl, h1, h2, h3, h4⟩
  have htu := tiling_predBetween_eq hist who unc eps (2 * m + 1) rEnd remA remB none pTail
    (by omega) (by omega) hrb hra htil hheps htr1 htr2
  have htc := tiling_predBetween_eq hist who (fun r => !unc r) eps (2 * m + 1) rEnd remA remB
    none pTail (by omega) (by omega) hrb hra htil hheps htr1 htr2
  rw [show (2 * m + 1) - 1 = 2 * m by omega] at htu htc
  have hu_eq : countPredBetween (fun r => decide (speakerAt? hist r = some who) && unc r)
      (2 * m) rEnd = countPredBetween unc (2 * m) rEnd := by
    dsimp only [unc]; exact countPredBetween_speaker_unc_eq π₀ x y hist who (2 * m) rEnd
  have hc_eq : countPredBetween (fun r => decide (speakerAt? hist r = some who) && !unc r)
      (2 * m) rEnd = countPredBetween cor (2 * m) rEnd := rfl
  have hsp_pr_u : countEpP eps (fun ep => unc (epPrimaryRound who ep)) =
      st.m_1 + st.u_fb_u + st.u_fb_c + st.u_ns_ff + st.e_uu + st.e_uc := by
    have hsplit_sk := countEpP_split_roles who (fun ep => unc (epPrimaryRound who ep)) eps
    have h1 := countEpP_split eps (fun ep => epIsSkipMain who ep && unc (epPrimaryRound who ep))
      (epRawOf who)
    have ha1 : countEpP eps (fun ep => epIsSkipMain who ep && unc (epPrimaryRound who ep) &&
        epRawOf who ep) = st.m_1 := by
      dsimp only [st, repPartyCounts, unc]; apply countEpP_congr; intro ep _
      cases epIsSkipMain who ep <;> cases epRawOf who ep <;>
        cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;> rfl
    have ha2 : countEpP eps (fun ep => epIsSkipMain who ep && unc (epPrimaryRound who ep) &&
        !epRawOf who ep) = st.u_fb_u + st.u_fb_c := by
      have hsp := countEpP_split eps
        (fun ep => epIsSkipMain who ep && !epRawOf who ep && unc (epPrimaryRound who ep))
        (fun ep => unc (ep.startRound - 1))
      dsimp only [st, repPartyCounts, unc] at hsp ⊢
      have hb0 : countEpP eps (fun ep => epIsSkipMain who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) && !epRawOf who ep) =
          countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
        apply countEpP_congr; intro ep _
        cases epIsSkipMain who ep <;> cases epRawOf who ep <;>
          cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;> rfl
      rw [hb0, hsp]
    have h2 : countEpP eps (fun ep => epIsBothFF ep && unc (epPrimaryRound who ep)) =
        st.u_ns_ff := rfl
    have h3 : countEpP eps (fun ep => epIsExParty who ep && unc (epPrimaryRound who ep)) =
        st.e_uu + st.e_uc :=
      countEpP_split eps (fun ep => epIsExParty who ep && unc (epPrimaryRound who ep))
        (fun ep => unc ep.endRound)
    dsimp only [unc] at hsplit_sk h1 ha1 ha2 h2 h3 ⊢
    omega
  have hsp_pr_c : countEpP eps (fun ep => !unc (epPrimaryRound who ep)) =
      st.c_1 + st.c_fb_c + st.c_fb_u + st.c_ns_ff + st.e_cu + st.e_cc := by
    have hsplit_sk := countEpP_split_roles who (fun ep => !unc (epPrimaryRound who ep)) eps
    have h1 := countEpP_split eps (fun ep => epIsSkipMain who ep && !unc (epPrimaryRound who ep))
      (epRawOf who)
    have ha1 : countEpP eps (fun ep => epIsSkipMain who ep && !unc (epPrimaryRound who ep) &&
        epRawOf who ep) = st.c_1 := by
      dsimp only [st, repPartyCounts, unc]; apply countEpP_congr; intro ep _
      cases epIsSkipMain who ep <;> cases epRawOf who ep <;>
        cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;> rfl
    have ha2 : countEpP eps (fun ep => epIsSkipMain who ep && !unc (epPrimaryRound who ep) &&
        !epRawOf who ep) = st.c_fb_c + st.c_fb_u := by
      have hsp := countEpP_split eps
        (fun ep => epIsSkipMain who ep && !epRawOf who ep && !unc (epPrimaryRound who ep))
        (fun ep => unc (ep.startRound - 1))
      dsimp only [st, repPartyCounts, unc] at hsp ⊢
      have hb0 : countEpP eps (fun ep => epIsSkipMain who ep &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep) && !epRawOf who ep) =
          countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            !uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
        apply countEpP_congr; intro ep _
        cases epIsSkipMain who ep <;> cases epRawOf who ep <;>
          cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;> rfl
      have hsp' : countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            !uncOf π₀ x y hist who (epPrimaryRound who ep)) =
          countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            !uncOf π₀ x y hist who (epPrimaryRound who ep) &&
            !uncOf π₀ x y hist who (ep.startRound - 1)) +
          countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            !uncOf π₀ x y hist who (epPrimaryRound who ep) &&
            uncOf π₀ x y hist who (ep.startRound - 1)) := by
        clear * - hsp; rw [hsp]; omega
      exact hb0.trans hsp'
    have h2 : countEpP eps (fun ep => epIsBothFF ep && !unc (epPrimaryRound who ep)) =
        st.c_ns_ff := rfl
    have h3 : countEpP eps (fun ep => epIsExParty who ep && !unc (epPrimaryRound who ep)) =
        st.e_cu + st.e_cc :=
      countEpP_split eps (fun ep => epIsExParty who ep && !unc (epPrimaryRound who ep))
        (fun ep => unc ep.endRound)
    dsimp only [unc] at hsplit_sk h1 ha1 ha2 h2 h3 ⊢
    omega
  have hex_u : countEpP eps (fun ep => epIsExParty who ep && unc ep.endRound) =
      st.e_uu + st.e_cu := by
    have hsp := countEpP_split eps (fun ep => epIsExParty who ep && unc ep.endRound)
      (fun ep => unc (epPrimaryRound who ep))
    dsimp only [st, repPartyCounts, unc] at hsp ⊢
    have ha1 : countEpP eps (fun ep => epIsExParty who ep && uncOf π₀ x y hist who ep.endRound &&
        uncOf π₀ x y hist who (epPrimaryRound who ep)) =
        countEpP eps (fun ep => epIsExParty who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) &&
          uncOf π₀ x y hist who ep.endRound) := by
      apply countEpP_congr; intro ep _
      cases epIsExParty who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
        cases uncOf π₀ x y hist who ep.endRound <;> rfl
    have ha2 : countEpP eps (fun ep => epIsExParty who ep && uncOf π₀ x y hist who ep.endRound &&
        !uncOf π₀ x y hist who (epPrimaryRound who ep)) =
        countEpP eps (fun ep => epIsExParty who ep &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep) &&
          uncOf π₀ x y hist who ep.endRound) := by
      apply countEpP_congr; intro ep _
      cases epIsExParty who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
        cases uncOf π₀ x y hist who ep.endRound <;> rfl
    rw [hsp, ha1, ha2]
  have hex_c : countEpP eps (fun ep => epIsExParty who ep && !unc ep.endRound) =
      st.e_uc + st.e_cc := by
    have hsp := countEpP_split eps (fun ep => epIsExParty who ep && !unc ep.endRound)
      (fun ep => unc (epPrimaryRound who ep))
    dsimp only [st, repPartyCounts, unc] at hsp ⊢
    have ha1 : countEpP eps (fun ep => epIsExParty who ep &&
          !uncOf π₀ x y hist who ep.endRound &&
          uncOf π₀ x y hist who (epPrimaryRound who ep)) =
        countEpP eps (fun ep => epIsExParty who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) &&
          !uncOf π₀ x y hist who ep.endRound) := by
      apply countEpP_congr; intro ep _
      cases epIsExParty who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
        cases uncOf π₀ x y hist who ep.endRound <;> rfl
    have ha2 : countEpP eps (fun ep => epIsExParty who ep &&
          !uncOf π₀ x y hist who ep.endRound &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep)) =
        countEpP eps (fun ep => epIsExParty who ep &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep) &&
          !uncOf π₀ x y hist who ep.endRound) := by
      apply countEpP_congr; intro ep _
      cases epIsExParty who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
        cases uncOf π₀ x y hist who ep.endRound <;> rfl
    rw [hsp, ha1, ha2]
  have hex_or : countEpP eps (fun ep => epIsExParty who ep &&
      (unc (epPrimaryRound who ep) || unc ep.endRound)) =
      st.e_uu + st.e_uc + st.e_cu := by
    dsimp only [st, repPartyCounts, unc]
    clear * -
    induction eps with
    | nil => rfl
    | cons hd tl ih =>
        simp only [countEpP, List.countP_cons] at ih ⊢
        cases hx : epIsExParty who hd <;>
          cases hp : uncOf π₀ x y hist who (epPrimaryRound who hd) <;>
          cases he : uncOf π₀ x y hist who hd.endRound <;>
          simp [hx, hp, he] at ih ⊢ <;> omega
  have htr_u : (if (if who = .alice then remA else remB) = 1 then
      if unc (rEnd - if who = .alice ∧ remB = 1 then 1 else 0) then 1 else 0 else 0) =
      (if remW = 1 ∧ unc rTr then 1 else 0) := by
    dsimp only [remW, rTr]
    by_cases h1 : (if who = .alice then remA else remB) = 1 <;>
      cases h2 : unc (rEnd - if who = .alice ∧ remB = 1 then 1 else 0) <;> simp [h1, h2]
  have htr_c : (if (if who = .alice then remA else remB) = 1 then
      if !unc (rEnd - if who = .alice ∧ remB = 1 then 1 else 0) then 1 else 0 else 0) =
      (if remW = 1 ∧ !unc rTr then 1 else 0) := by
    dsimp only [remW, rTr]
    by_cases h1 : (if who = .alice then remA else remB) = 1 <;>
      cases h2 : unc (rEnd - if who = .alice ∧ remB = 1 then 1 else 0) <;> simp [h1, h2]
  refine ⟨by dsimp only [unc, st] at hu_eq htu hsp_pr_u hex_u htr_u ⊢
             clear * - hu_eq htu hsp_pr_u hex_u htr_u; omega,
    by dsimp only [cor, unc, st] at hc_eq htc hsp_pr_c hex_c htr_c ⊢
       clear * - hc_eq htc hsp_pr_c hex_c htr_c; omega,
    hsp_pr_c, hex_or⟩

private theorem parseChain_case1_hd_leM_sum {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (S : Party) (uncS : Nat → Bool) (uS0 : Nat) (huS0 : uS0 ≤ 2 * m)
    (P_S : List Nat) (hP_eq : P_S = parseChain S hist (bestPrefixIndex S hist))
    (hP_pw : P_S.Pairwise (· > ·))
    (hu_eq : countPredUp uncS uS0 = (P_S.filter (fun q => decide (q ≤ uS0))).length)
    (hle_2m : countPredUp uncS uS0 +
      (P_S.filter (fun q => decide (uS0 < q ∧ q ≤ 2 * m))).length ≤ m) :
    let u1l := countPredUp uncS uS0
    let d1 := (P_S.filter (fun q => decide (uS0 < q ∧ q ≤ 2 * m))).length
    let d2leM := (P_S.filter (fun q =>
      decide (2 * m < q ∧ (parseChain S hist q).length ≤ m))).length
    u1l + d1 + d2leM ≤ m := by
  intro u1l d1 d2leM
  let L := P_S.filter (fun q => decide (2 * m < q ∧ (parseChain S hist q).length ≤ m))
  cases hL : L with
  | nil =>
      have hd0 : d2leM = 0 := by dsimp only [d2leM]; change L.length = 0; rw [hL]; rfl
      omega
  | cons q_star _ =>
      have hq_mem : q_star ∈ L := by rw [hL]; exact List.mem_cons_self
      rcases List.mem_filter.mp hq_mem with ⟨hqP, hq_cond⟩
      simp only [decide_eq_true_eq] at hq_cond
      have hqP' : q_star ∈ parseChain S hist (bestPrefixIndex S hist) := hP_eq ▸ hqP
      have hsub_q := parseFrom_subset_le S hist (prevSameParty hist S (bestPrefixIndex S hist)) q_star hqP'
      have hpq : prevSameParty hist S q_star = q_star :=
        prevSameParty_eq_of_speaker_local hist S q_star hsub_q.1 hsub_q.2.2.2
      have hpw_q : (parseChain S hist q_star).reverse.Pairwise (· < ·) := by
        rw [List.pairwise_reverse]; exact (parseFrom_strictly_decreasing S hist _).imp (fun h => h)
      have hL_pw : L.Pairwise (· > ·) := hP_pw.filter _
      have hq_max : ∀ q ∈ L, q ≤ q_star := by
        intro q hqm
        have hqm' : q ∈ q_star :: _ := hL ▸ hqm
        rcases List.mem_cons.mp hqm' with rfl | htl
        · exact le_rfl
        · rw [hL, List.pairwise_cons] at hL_pw
          exact Nat.le_of_lt (hL_pw.1 q htl)
      let P_le_q := P_S.filter (fun q => decide (q ≤ q_star))
      have hrev_pq : P_le_q.reverse.Pairwise (· < ·) := by
        rw [List.pairwise_reverse]; exact (hP_pw.filter _).imp (fun h => h)
      have hiff := parseFrom_mem_le_iff S hist (prevSameParty hist S (bestPrefixIndex S hist)) q_star hqP'
      have hsub_in : ∀ r ∈ P_le_q.reverse, r ∈ (parseChain S hist q_star).reverse := by
        intro r hr
        rw [List.mem_reverse] at hr ⊢
        rcases List.mem_filter.mp hr with ⟨hrP, hrl⟩
        have hrl' := decide_eq_true_eq.mp hrl
        have hrP' : r ∈ parseChain S hist (bestPrefixIndex S hist) := hP_eq ▸ hrP
        dsimp only [parseChain]
        rw [hpq]
        exact (hiff r hrl').mp hrP'
      have hl := pairwise_lt_sub_length_le _ _ hrev_pq hpw_q hsub_in
      simp only [List.length_reverse] at hl
      have himp : ∀ P : List Nat,
          (P.filter (fun q => decide (q ≤ uS0))).length +
          (P.filter (fun q => decide (uS0 < q ∧ q ≤ 2 * m))).length +
          (P.filter (fun q => decide (2 * m < q ∧ q ≤ q_star))).length ≤
          (P.filter (fun q => decide (q ≤ q_star))).length := by
        intro P
        simp only [← List.countP_eq_length_filter]
        clear * - huS0 hq_cond
        induction P with
        | nil => simp
        | cons a t ih =>
            simp only [List.countP_cons]
            have hpt : (if decide (a ≤ uS0) = true then 1 else 0) +
                (if decide (uS0 < a ∧ a ≤ 2 * m) = true then 1 else 0) +
                (if decide (2 * m < a ∧ a ≤ q_star) = true then 1 else 0) ≤
                (if decide (a ≤ q_star) = true then 1 else 0) := by
              split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega
            omega
      have hL_le : L.length ≤ (P_S.filter (fun q => decide (2 * m < q ∧ q ≤ q_star))).length := by
        dsimp only [L]
        exact filter_length_le_of_imp P_S _ _ (fun q hqP' hcond => by
          have hqM : q ∈ L := List.mem_filter.mpr ⟨hqP', hcond⟩
          have hqm := hq_max q hqM
          simp only [decide_eq_true_eq] at hcond ⊢
          exact ⟨hcond.1, hqm⟩)
      have hpart := himp P_S
      have hL_eq : L.length = d2leM := rfl
      dsimp only [u1l, d1, d2leM, P_le_q, L] at *
      omega

/-- **Repaired `Case 1` (`w* ≤ 2 * m`) Impossibility (`[BEGY-E5]` / `[BEGY-E5b]`):**
When `min u0 v0 ≤ 2 * m` and corruptions per party are at most `m - π₀.len` (`1 ≤ π₀.len`),
`|(impliedTranscript π₀ x y hist (min u0 v0)).length| < π₀.len` is impossible under repaired `Next'`. -/
theorem case1_rep_impossible {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n))
    (hn : hist.length ≤ n) (hm5 : hist.length = 5 * m)
    (hfol : HistFollowsRepNext m hist) (hL : 1 ≤ π₀.len)
    (hbA : countPredUp (corOf π₀ x y hist .alice) (5 * m) + π₀.len ≤ m)
    (hbB : countPredUp (corOf π₀ x y hist .bob) (5 * m) + π₀.len ≤ m)
    (hw_2m : min (largestUnc (uncOf π₀ x y hist .alice)
              (parseChain .alice hist (bestPrefixIndex .alice hist)))
           (largestUnc (uncOf π₀ x y hist .bob)
              (parseChain .bob hist (bestPrefixIndex .bob hist))) ≤ 2 * m)
    (hfail : ¬ π₀.len ≤ (impliedTranscript π₀ x y hist
      (min (largestUnc (uncOf π₀ x y hist .alice)
              (parseChain .alice hist (bestPrefixIndex .alice hist)))
           (largestUnc (uncOf π₀ x y hist .bob)
              (parseChain .bob hist (bestPrefixIndex .bob hist))))).length) :
    False := by
  let uncA := uncOf π₀ x y hist .alice
  let uncB := uncOf π₀ x y hist .bob
  let corA := corOf π₀ x y hist .alice
  let corB := corOf π₀ x y hist .bob
  let P_A := parseChain .alice hist (bestPrefixIndex .alice hist)
  let P_B := parseChain .bob hist (bestPrefixIndex .bob hist)
  let u0 := largestUnc uncA P_A
  let v0 := largestUnc uncB P_B
  let w_star := min u0 v0
  have hsp_A := parseChain_best_split π₀ .alice (π₀.aliceBit x) hist hn
  have hsp_B := parseChain_best_split π₀ .bob (π₀.bobBit y) hist hn
  change u0 ≤ bestPrefixIndex .alice hist ∧ bestPrefixIndex .alice hist ≤ hist.length ∧
      (u0 = 0 ∨ (0 < u0 ∧ uncA u0 = true ∧ speakerAt? hist u0 = some .alice)) ∧
      (∀ r ≤ u0, decide (r ∈ P_A) = uncA r) ∧
      (∀ r ∈ P_A, u0 < r → corA r = true) ∧
      P_A.length = countPredUp uncA u0 + (P_A.filter fun r => decide (u0 < r)).length ∧
      countPredUp uncA hist.length ≤ P_A.length ∧
      (P_A.filter fun r => decide (u0 < r)).length ≤ countPredBetween corA u0 hist.length at hsp_A
  change v0 ≤ bestPrefixIndex .bob hist ∧ bestPrefixIndex .bob hist ≤ hist.length ∧
      (v0 = 0 ∨ (0 < v0 ∧ uncB v0 = true ∧ speakerAt? hist v0 = some .bob)) ∧
      (∀ r ≤ v0, decide (r ∈ P_B) = uncB r) ∧
      (∀ r ∈ P_B, v0 < r → corB r = true) ∧
      P_B.length = countPredUp uncB v0 + (P_B.filter fun r => decide (v0 < r)).length ∧
      countPredUp uncB hist.length ≤ P_B.length ∧
      (P_B.filter fun r => decide (v0 < r)).length ≤ countPredBetween corB v0 hist.length at hsp_B
  have hm2 : 2 * m ≤ hist.length := by omega
  have hpref46 := begy_lemma_4_6_rep_prefix m hist hfol hm2
  rcases hpref46 with ⟨halt, hcA2m, hcB2m, _, halign2m, _⟩
  let sufRes := extractRepEpochsAux m hist (5 * m) (2 * m + 1) none
  let eps := sufRes.1
  let remA := sufRes.2.2.2.1
  let remB := sufRes.2.2.2.2.1
  let pTail := sufRes.2.2.2.2.2
  have hpart := extractRepEpochsAux_partition_from m hist hfol (5 * m + 1 - (2 * m + 1))
    (5 * m) (2 * m + 1) none (by omega) le_rfl (by omega) (by omega)
    (fun k hk1 hk2 sA sB => halign2m k (by omega) hk2 sA sB)
  rcases hpart with ⟨hpw, hlen_ep, _, _, _, _, hround_sum, hrem_le, hremA1, _, htil, heps⟩
  have htr_sp := extractRepEpochsAux_trailing_speakers m hist hfol (5 * m + 1 - (2 * m + 1))
    (5 * m) (2 * m + 1) none le_rfl (by omega) (by omega) (by omega)
    (fun k hk1 hk2 sA sB => halign2m k (by omega) hk2 sA sB)
  have hbd : ∀ ep ∈ eps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ 5 * m := fun ep hep =>
    ⟨(heps ep hep).1, (heps ep hep).2.1⟩
  have hspec : ∀ ep ∈ eps, RepEpochStepSpec m hist ep := fun ep hep => (heps ep hep).2.2
  have hbot_eq : countRepBoth eps = countEpP eps epIsBothTT + countEpP eps epIsBothFF :=
    countRepBoth_eq_tt_add_ff eps
  have hboth_5m : 2 * countEpP eps epIsBothTT + 2 * countEpP eps epIsBothFF +
      3 * countRepExtraA eps + 3 * countRepExtraB eps + remA + remB = 3 * m := by
    change 2 * countRepBoth eps + 3 * countRepExtraA eps + 3 * countRepExtraB eps +
      (remA + remB) = 5 * m + 1 - (2 * m + 1) at hround_sum
    clear * - hround_sum hbot_eq
    omega
  have hcore : ∀ (isAlice : Bool) (S O : Party), S ≠ O → (isAlice = true ↔ S = .alice) →
      let uncS := uncOf π₀ x y hist S
      let corS := corOf π₀ x y hist S
      let uncO := uncOf π₀ x y hist O
      let corO := corOf π₀ x y hist O
      let P_S := parseChain S hist (bestPrefixIndex S hist)
      let uS0 := largestUnc uncS P_S
      let rem1 := if S = .alice then remA else remB
      let rem2 := if S = .alice then remB else remA
      let exSame := countEpP eps (epIsExParty S)
      let exOpp := countEpP eps (epIsExParty O)
      (isAlice = true ∧ rem2 ≤ rem1 ∧ rem1 ≤ 1) ∨
        (isAlice = false ∧ rem1 ≤ rem2 ∧ rem2 ≤ 1) →
      uS0 ≤ 2 * m →
      (uS0 = 0 ∨ (0 < uS0 ∧ uncS uS0 = true ∧ speakerAt? hist uS0 = some S)) →
      (∀ r ≤ uS0, decide (r ∈ P_S) = uncS r) →
      (∀ r ∈ P_S, uS0 < r → corS r = true) →
      P_S.length = countPredUp uncS uS0 + (P_S.filter fun r => decide (uS0 < r)).length →
      countPredUp uncS (5 * m) ≤ P_S.length →
      uS0 ≤ 5 * m →
      P_S.Pairwise (· > ·) →
      (∀ r ∈ P_S, 0 < r ∧ r ≤ 5 * m) →
      countParty S (hist.take (2 * m)) = m →
      countParty O (hist.take (2 * m)) = m →
      countPredUp corS (5 * m) + π₀.len ≤ m →
      countPredUp corO (5 * m) + π₀.len ≤ m →
      (impliedTranscript π₀ x y hist uS0).length < π₀.len →
      False := by
    intro isAlice S O hSO hisA uncS corS uncO corO P_S uS0 rem1 rem2 exSame exOpp hrem_d
      huS0_2m huS0_pos hvS_below hP_cor hP_len huS_le huS0_5m hP_pw hP_sub hcntS hcntO
      hbS hbO hk_lt
    let L := π₀.len
    let u1l := countPredUp uncS uS0
    let c1l := countPredUp corS uS0
    let u1g := countPredBetween uncS uS0 (2 * m)
    let c1g := countPredBetween corS uS0 (2 * m)
    let u2 := countPredBetween uncS (2 * m) (5 * m)
    let c2 := countPredBetween corS (2 * m) (5 * m)
    let uOl := countPredUp uncO uS0
    let cOl := countPredUp corO uS0
    let uOg := countPredBetween uncO uS0 (2 * m)
    let cOg := countPredBetween corO uS0 (2 * m)
    let uO2 := countPredBetween uncO (2 * m) (5 * m)
    let cO2 := countPredBetween corO (2 * m) (5 * m)
    let d1 := (P_S.filter (fun q => decide (uS0 < q ∧ q ≤ 2 * m))).length
    let d2 := (P_S.filter (fun q => decide (2 * m < q))).length
    let d2leM := (P_S.filter (fun q => decide (2 * m < q ∧ (parseChain S hist q).length ≤ m))).length
    let bothTT := countEpP eps epIsBothTT
    let bothFF := countEpP eps epIsBothFF
    let stS := repPartyCounts π₀ x y hist S eps
    let stO := repPartyCounts π₀ x y hist O eps
    let cS_rS := stS.c_1 + stS.c_fb_c + stS.c_fb_u + stS.c_ns_ff + stS.e_cu + stS.e_cc
    let cO_rO := stO.c_1 + stO.c_fb_c + stO.c_fb_u + stO.c_ns_ff + stO.e_cu + stO.e_cc
    have hexA_eq := countRepExtra_eq_countEpP .alice eps
    have hexB_eq := countRepExtra_eq_countEpP .bob eps
    have hexSO : exSame + exOpp = countRepExtraA eps + countRepExtraB eps := by
      dsimp only [exSame, exOpp]
      cases S <;> cases O
      · exact absurd rfl hSO
      · rw [← hexA_eq, ← hexB_eq]; simp
      · rw [← hexA_eq, ← hexB_eq]; simp; omega
      · exact absurd rfl hSO
    have hpot := repPrefix_2m_potentials π₀ x y m hist hn hfol hm2 uS0 huS0_2m hk_lt
    rcases hpot with ⟨hA_tot, hB_tot, hphi_b, hphi_ev, hphi_od⟩
    have hm1_sum : u1l + c1l + u1g + c1g = m := by
      have hmS := countPredUp_unc_add_cor π₀ x y hist S (by omega : 2 * m ≤ hist.length)
      have hmS1 := countPredUp_eq_add_between uncS huS0_2m
      have hmS2 := countPredUp_eq_add_between corS huS0_2m
      dsimp only [u1l, c1l, u1g, c1g, uncS, corS] at hmS1 hmS2 ⊢
      rw [hmS1, hmS2] at hmS
      clear * - hmS hcntS; omega
    have hmO_sum : uOl + cOl + uOg + cOg = m := by
      have hmO := countPredUp_unc_add_cor π₀ x y hist O (by omega : 2 * m ≤ hist.length)
      have hmO1 := countPredUp_eq_add_between uncO huS0_2m
      have hmO2 := countPredUp_eq_add_between corO huS0_2m
      dsimp only [uOl, cOl, uOg, cOg, uncO, corO] at hmO1 hmO2 ⊢
      rw [hmO1, hmO2] at hmO
      clear * - hmO hcntO; omega
    have hphi_disj : (isAlice = true ∧ u1l + c1l = uOl + cOl + 1 ∧
        ((2 ≤ L ∧ 2 * u1l ≤ 2 * cOl + L) ∨ (L = 1 ∧ u1l ≤ cOl))) ∨
        (u1l + c1l = uOl + cOl ∧ 2 * u1l + 1 ≤ 2 * cOl + L) := by
      cases hS : S with
      | alice =>
          have hOb : O = .bob := by
            cases O
            · exact absurd hS hSO
            · rfl
          have his : isAlice = true := hisA.mpr hS
          rcases huS0_pos with hu0 | ⟨hu_p, _, hsp_u⟩
          · right
            have h1 : u1l = 0 := by dsimp only [u1l]; rw [hu0]; rfl
            have h2 : c1l = 0 := by dsimp only [c1l]; rw [hu0]; rfl
            have h3 : uOl = 0 := by dsimp only [uOl]; rw [hu0]; rfl
            have h4 : cOl = 0 := by dsimp only [cOl]; rw [hu0]; rfl
            refine ⟨by clear * - h1 h2 h3 h4; omega, by clear * - h1 h4 hL; omega⟩
          · left
            have hmod : uS0 % 2 = 1 := by
              have hs := halt uS0 hu_p huS0_2m
              rw [hS] at hsp_u
              rw [hsp_u] at hs
              by_cases hp : uS0 % 2 = 1
              · exact hp
              · exfalso; simp [hp] at hs
            have hk_st : u1l + c1l = uOl + cOl + 1 := by
              dsimp only [u1l, c1l, uOl, cOl, uncS, corS, uncO, corO]
              rw [hS, hOb]
              clear * - hA_tot hB_tot hmod; omega
            have hod := hphi_od hmod
            rcases Nat.eq_or_lt_of_le hL with hL1 | hL2
            · refine ⟨his, hk_st, Or.inr ⟨hL1.symm, ?_⟩⟩
              dsimp only [u1l, cOl, uncS, corO]
              rw [hS, hOb]
              have hk0 : (impliedTranscript π₀ x y hist uS0).length = 0 := by
                clear * - hk_lt hL1; omega
              clear * - hod hk0; omega
            · refine ⟨his, hk_st, Or.inl ⟨hL2, ?_⟩⟩
              dsimp only [u1l, cOl, uncS, corO]
              rw [hS, hOb]
              clear * - hod hk_lt; omega
      | bob =>
          right
          have hOa : O = .alice := by
            cases O
            · rfl
            · exact absurd hS hSO
          have hev : uS0 % 2 = 0 := by
            rcases huS0_pos with hu0 | ⟨hu_p, _, hsp_u⟩
            · rw [hu0]
            · have hs := halt uS0 hu_p huS0_2m
              rw [hS] at hsp_u
              rw [hsp_u] at hs
              by_cases hp : uS0 % 2 = 1
              · exfalso; simp [hp] at hs
              · omega
          have hk_ns : u1l + c1l = uOl + cOl := by
            dsimp only [u1l, c1l, uOl, cOl, uncS, corS, uncO, corO]
            rw [hS, hOa]
            clear * - hA_tot hB_tot hev; omega
          have hpL := phiBonus_to_L_ineq _ hk_lt hphi_b
          refine ⟨hk_ns, ?_⟩
          dsimp only [u1l, cOl, uncS, corO]
          rw [hS, hOa]
          rcases Nat.mod_two_eq_zero_or_one L with hm0 | hm1
          · have h := hpL.1 hm0; omega
          · have h := hpL.2 hm1; omega
    have hd1_le : d1 ≤ c1g := by
      have hrev_pw : (P_S.filter (fun q => decide (uS0 < q ∧ q ≤ 2 * m))).reverse.Pairwise (· < ·) := by
        rw [List.pairwise_reverse]; exact (hP_pw.filter _).imp (fun h => h)
      have hl := pairwise_lt_length_le_countPredBetween corS huS0_2m
        (P_S.filter (fun q => decide (uS0 < q ∧ q ≤ 2 * m))).reverse hrev_pw (fun q hq => by
          rw [List.mem_reverse] at hq
          rcases List.mem_filter.mp hq with ⟨hqP, hqb⟩
          simp only [decide_eq_true_eq] at hqb
          exact ⟨hqb.1, hqb.2, hP_cor q hqP hqb.1⟩)
      simpa [d1] using hl
    have hd2_le : d2 ≤ c2 := by
      have hrev_pw : (P_S.filter (fun q => decide (2 * m < q))).reverse.Pairwise (· < ·) := by
        rw [List.pairwise_reverse]; exact (hP_pw.filter _).imp (fun h => h)
      have hl := pairwise_lt_length_le_countPredBetween corS (by omega : 2 * m ≤ 5 * m)
        (P_S.filter (fun q => decide (2 * m < q))).reverse hrev_pw (fun q hq => by
          rw [List.mem_reverse] at hq
          rcases List.mem_filter.mp hq with ⟨hqP, hqb⟩
          simp only [decide_eq_true_eq] at hqb
          exact ⟨hqb, (hP_sub q hqP).2, hP_cor q hqP (by omega)⟩)
      simpa [d2] using hl
    have hpS_part : (P_S.filter (fun q => decide (uS0 < q))).length = d1 + d2 ∧
        countPredUp uncS uS0 = (P_S.filter (fun q => decide (q ≤ uS0))).length := by
      have hsp1 : ∀ P : List Nat,
          (P.filter (fun q => decide (uS0 < q))).length =
            (P.filter (fun q => decide (uS0 < q ∧ q ≤ 2 * m))).length +
            (P.filter (fun q => decide (2 * m < q))).length := by
        intro P
        simp only [← List.countP_eq_length_filter]
        clear * - huS0_2m
        induction P with
        | nil => rfl
        | cons a t ih =>
            simp only [List.countP_cons]
            have hpt : (if decide (uS0 < a) = true then 1 else 0) =
                (if decide (uS0 < a ∧ a ≤ 2 * m) = true then 1 else 0) +
                (if decide (2 * m < a) = true then 1 else 0) := by
              split_ifs <;> simp only [decide_eq_true_eq] at * <;> omega
            omega
      have hle_eq : countPredUp uncS uS0 = (P_S.filter (fun q => decide (q ≤ uS0))).length := by
        have hpw_le : (P_S.filter (fun q => decide (q ≤ uS0))).Pairwise (· > ·) := hP_pw.filter _
        refine (pairwise_gt_length_eq_countPredUp uS0 uncS _ hpw_le ?_ ?_).symm
        · intro q hq
          rcases List.mem_filter.mp hq with ⟨hqP, hql⟩
          exact ⟨(hP_sub q hqP).1, decide_eq_true_eq.mp hql⟩
        · intro q _ hq2
          rw [List.mem_filter, decide_eq_true_iff, ← hvS_below q hq2]
          simp [hq2]
      exact ⟨hsp1 P_S, hle_eq⟩
    have hu_split : countPredUp uncS (5 * m) = u1l + u1g + u2 := by
      have h1 := countPredUp_eq_add_between uncS huS0_2m
      have h2 := countPredUp_eq_add_between uncS (by omega : 2 * m ≤ 5 * m)
      clear * - h1 h2; omega
    have hpS_ge : u1g + u2 ≤ d1 + d2 := by
      clear * - hu_split huS_le hP_len hpS_part; omega
    have hd2leM_bd : d2leM ≤ d2 := filter_length_le_of_imp P_S _ _ (fun q _ h => by
      simp only [decide_eq_true_eq] at h ⊢; exact h.1)
    have hd2leM_m : u1l + d1 + d2leM ≤ m := parseChain_case1_hd_leM_sum m hist S uncS uS0 huS0_2m
      P_S rfl hP_pw hpS_part.2 (by clear * - hm1_sum hpS_ge hd1_le; omega)
    have hcS_pred := repPartyCounts_predBetween_eq π₀ x y m hist S (5 * m) remA remB pTail
      (by omega) hrem_le hremA1 eps htil hspec htr_sp.1 htr_sp.2
    have hcO_pred := repPartyCounts_predBetween_eq π₀ x y m hist O (5 * m) remA remB pTail
      (by omega) hrem_le hremA1 eps htil hspec htr_sp.1 htr_sp.2
    rcases hcS_pred with ⟨huS_eq, hcS_eq, _, _⟩
    rcases hcO_pred with ⟨huO_eq, hcO_eq, _, _⟩
    have hsum_S := repPartyCounts_sums π₀ x y hist S eps
    have hsum_O := repPartyCounts_sums π₀ x y hist O eps
    have hrc_S : u2 + c2 = bothTT + bothFF + 2 * exSame + exOpp + rem1 := by
      have hrem_eq : (if S = .alice then remA else remB) = rem1 := rfl
      have htr_sum : (if rem1 = 1 ∧ uncS (5 * m - if S = .alice ∧ remB = 1 then 1 else 0)
            then 1 else 0) +
          (if rem1 = 1 ∧ !uncS (5 * m - if S = .alice ∧ remB = 1 then 1 else 0)
            then 1 else 0) = rem1 := by
        by_cases hr1 : rem1 = 1
        · cases uncS (5 * m - if S = .alice ∧ remB = 1 then 1 else 0) <;> simp [hr1]
        · have hr0 : rem1 = 0 := by
            dsimp only [rem1] at hr1 ⊢
            dsimp only [rem1, rem2] at hrem_d
            rcases hrem_d with ⟨hA, h21, h1⟩ | ⟨hB, h12, h2⟩ <;> cases hS : S
            · simp only [hS, ↓reduceIte] at hr1 h21 h1 ⊢
              clear * - hr1 h21 h1; omega
            · have : isAlice = false := Bool.eq_false_of_not_eq_true (fun h => by
                have h' := hisA.mp h; rw [hS] at h'; cases h')
              rw [hA] at this; cases this
            · have : isAlice = true := hisA.mpr hS
              rw [hB] at this; cases this
            · simp only [hS, reduceCtorEq, ↓reduceIte] at hr1 h12 h2 ⊢
              clear * - hr1 h12 h2; omega
          simp [hr0]
      have hOo : exOpp = countEpP eps (epIsExParty S.other) := by
        have hs : S.other = O := by cases S <;> cases O <;> first | exact absurd rfl hSO | rfl
        rw [hs]
      rw [hrem_eq] at huS_eq hcS_eq
      dsimp only [u2, c2, uncS, corS, bothTT, bothFF, exSame, stS] at huS_eq hcS_eq hsum_S htr_sum ⊢
      clear * - huS_eq hcS_eq hsum_S htr_sum hOo; omega
    have hrc_O : uO2 + cO2 = bothTT + bothFF + exSame + 2 * exOpp + rem2 := by
      have hrem2_eq : rem2 = if O = .alice then remA else remB := by
        dsimp only [rem2]; cases S <;> cases O <;> first | exact absurd rfl hSO | rfl
      have htr_sum : (if (if O = .alice then remA else remB) = 1 ∧
            uncO (5 * m - if O = .alice ∧ remB = 1 then 1 else 0) then 1 else 0) +
          (if (if O = .alice then remA else remB) = 1 ∧
            !uncO (5 * m - if O = .alice ∧ remB = 1 then 1 else 0) then 1 else 0) = rem2 := by
        rw [← hrem2_eq]
        by_cases hr1 : rem2 = 1
        · cases uncO (5 * m - if O = .alice ∧ remB = 1 then 1 else 0) <;> simp [hr1]
        · have hr0 : rem2 = 0 := by
            dsimp only [rem2] at hr1 ⊢
            dsimp only [rem1, rem2] at hrem_d
            rcases hrem_d with ⟨hA, h21, h1⟩ | ⟨hB, h12, h2⟩ <;> cases hS : S
            · simp only [hS, ↓reduceIte] at hr1 h21 h1 ⊢
              clear * - hr1 h21 h1; omega
            · have : isAlice = false := Bool.eq_false_of_not_eq_true (fun h => by
                have h' := hisA.mp h; rw [hS] at h'; cases h')
              rw [hA] at this; cases this
            · have : isAlice = true := hisA.mpr hS
              rw [hB] at this; cases this
            · simp only [hS, reduceCtorEq, ↓reduceIte] at hr1 h12 h2 ⊢
              clear * - hr1 h12 h2; omega
          simp [hr0]
      have hOo : exSame = countEpP eps (epIsExParty O.other) := by
        have hs : O.other = S := by cases S <;> cases O <;> first | exact absurd rfl hSO | rfl
        rw [hs]
      dsimp only [uO2, cO2, uncO, corO, bothTT, bothFF, exOpp, stO] at huO_eq hcO_eq hsum_O htr_sum ⊢
      clear * - huO_eq hcO_eq hsum_O htr_sum hOo; omega
    have hep_eq : 2 * bothTT + 2 * bothFF + 3 * exSame + 3 * exOpp + rem1 + rem2 = 3 * m := by
      have hrr : rem1 + rem2 = remA + remB := by
        dsimp only [rem1, rem2]
        cases S <;> simp [Nat.add_comm]
      clear * - hboth_5m hexSO hrr; omega
    have hfb_S := rep_exParty_unc_end_fb π₀ x y m hist hn eps (2 * m + 1)
      (5 * m + 1 - remA - remB) none pTail (by omega) hpw htil S (by simp)
      (fun ep hep => ⟨(heps ep hep).1, by have := (heps ep hep).2.1; omega, (heps ep hep).2.2⟩)
    have hfb_O := rep_exParty_unc_end_fb π₀ x y m hist hn eps (2 * m + 1)
      (5 * m + 1 - remA - remB) none pTail (by omega) hpw htil O (by simp)
      (fun ep hep => ⟨(heps ep hep).1, by have := (heps ep hep).2.1; omega, (heps ep hep).2.2⟩)
    have hm1_S := rep_m1_le_c2m π₀ x y m hist hn S hm2 hcntS eps (5 * m + 1 - remA - remB) pTail
      hpw htil (fun ep hep => ⟨(heps ep hep).1, by have := (heps ep hep).2.1; omega, (heps ep hep).2.2⟩)
    have hm1_O := rep_m1_le_c2m π₀ x y m hist hn O hm2 hcntO eps (5 * m + 1 - remA - remB) pTail
      hpw htil (fun ep hep => ⟨(heps ep hep).1, by have := (heps ep hep).2.1; omega, (heps ep hep).2.2⟩)
    have hf_S := rep_first_not_raw_impl π₀ x y m hist hn S hm2 hcntS (5 * m) remA remB pTail
      (by omega) hm5.symm.le hrem_le hremA1 eps hpw htil heps htr_sp.1 htr_sp.2
    have hf_O := rep_first_not_raw_impl π₀ x y m hist hn O hm2 hcntO (5 * m) remA remB pTail
      (by omega) hm5.symm.le hrem_le hremA1 eps hpw htil heps htr_sp.1 htr_sp.2
    have hcS_d2eff : stS.c_1 + stS.u_fb_c + stS.c_fb_c + d2 ≤ c2 + d2leM := by
      have hpred := rep_tiling_fb_pred m hist eps (2 * m + 1) (5 * m + 1 - remA - remB) none pTail
        htil S (by simp) (fun ep hep => ⟨(heps ep hep).1, by have := (heps ep hep).2.1; omega,
          (heps ep hep).2.2⟩)
      have hd2_bd := rep_d2_effective_bound π₀ x y m hist S uS0 (2 * m) huS0_2m (by omega)
        eps (2 * m + 1) remA remB none pTail hpw htil hbd hspec
        (fun ep hep _ _ _ => by
          have hb1 := (hbd ep hep).1
          have hpr := (epPrimaryRound_bounds m hist S (hspec ep hep)).1
          omega)
        (fun ep hep hsk hnr => by
          rcases hpred ep hep hsk hnr with ⟨epP, hpM, hpe, _, _, _, hspE, hlenP⟩
          have hbe := (hbd epP hpM)
          exact ⟨by omega, by omega, by rw [← hpe, Nat.add_sub_cancel]; exact hspE,
            by rw [← hpe, Nat.add_sub_cancel]; exact hlenP⟩)
        (fun ep hep hsk hnr _ _ => by
          rcases hpred ep hep hsk hnr with ⟨epP, hpM, hpe, _, _, _, _, _⟩
          have hb1 := (hbd epP hpM).1
          have hl1 := (hspec epP hpM).1
          omega)
        hP_sub hP_cor
      have hstr0 : countEpP eps (fun ep => decide (ep.startRound ≤ 2 * m) &&
          epIsSkipMain S ep && !epRawOf S ep && !uncOf π₀ x y hist S (ep.startRound - 1)) = 0 :=
        countEpP_eq_zero_local eps _ (fun ep hep => by
          have h1 := (hbd ep hep).1
          have hnf : decide (ep.startRound ≤ 2 * m) = false := decide_eq_false (by omega)
          simp [hnf])
      have h0 := hd2_bd.2
      rw [hstr0, Nat.zero_add] at h0
      exact h0
    have hO_raw := rep_o_raw_disj π₀ x y m hist hn hm5.symm.le O hcntO uS0 huS0_2m eps remA remB
      pTail hrem_le hremA1 hpw htil hbd hspec htr_sp.1 htr_sp.2
    have hO_raw' : (bothFF + exOpp + stO.u_fb_u + stO.u_fb_c + stO.c_fb_c + stO.c_fb_u = 0) ∨
        uOg ≤ stO.c_1 ∨ cOl ≤ stO.c_1 ∨ cOl + cOg ≤ stO.m_1 + stO.c_1 := by
      have hex_sym : exSame = countEpP eps (epIsExParty O.other) := by
        have hOo : O.other = S := by cases S <;> cases O <;> first | exact absurd rfl hSO | rfl
        rw [hOo]
      rcases hO_raw with h | h | h | h
      · exact Or.inl (by dsimp only [bothFF, exOpp, stO] at h ⊢; clear * - h; omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have hcS_tot : c1l + c1g + c2 + L ≤ m := by
      have h1 := countPredUp_eq_add_between corS huS0_2m
      have h2 := countPredUp_eq_add_between corS (by omega : 2 * m ≤ 5 * m)
      dsimp only [c1l, c1g, c2, corS, L] at h1 h2 hbS ⊢
      clear * - h1 h2 hbS; omega
    have hcO_tot : cOl + cOg + cO2 + L ≤ m := by
      have h1 := countPredUp_eq_add_between corO huS0_2m
      have h2 := countPredUp_eq_add_between corO (by omega : 2 * m ≤ 5 * m)
      dsimp only [cOl, cOg, cO2, corO, L] at h1 h2 hbO ⊢
      clear * - h1 h2 hbO; omega
    have hcS_2m_eq : countPredUp corS (2 * m) = c1l + c1g := countPredUp_eq_add_between corS huS0_2m
    have hcO_2m_eq : countPredUp corO (2 * m) = cOl + cOg := countPredUp_eq_add_between corO huS0_2m
    rw [hcS_2m_eq] at hm1_S hf_S
    rw [hcO_2m_eq] at hm1_O hf_O
    have hS_opp_sk : bothTT + exOpp = stS.m_1 + stS.u_fb_u + stS.u_fb_c + stS.c_1 + stS.c_fb_c +
        stS.c_fb_u := by
      have hOo : S.other = O := by cases S <;> cases O <;> first | exact absurd rfl hSO | rfl
      dsimp only [bothTT, exOpp, stS]
      rw [← hOo]; exact hsum_S.1
    have hO_opp_sk : bothTT + exSame = stO.m_1 + stO.u_fb_u + stO.u_fb_c + stO.c_1 + stO.c_fb_c +
        stO.c_fb_u := by
      have hOo : O.other = S := by cases S <;> cases O <;> first | exact absurd rfl hSO | rfl
      dsimp only [bothTT, exSame, stO]
      rw [← hOo]; exact hsum_O.1
    have huS_lb : stS.m_1 + stS.u_fb_u + stS.u_fb_c + stS.u_ns_ff + 2 * stS.e_uu +
        stS.e_uc + stS.e_cu ≤ u2 := by
      dsimp only [u2, uncS, stS] at huS_eq ⊢
      clear * - huS_eq; omega
    have hcS_part : cS_rS + stS.e_uc + stS.e_cc ≤ c2 := by
      dsimp only [c2, corS, cS_rS, stS] at hcS_eq ⊢
      clear * - hcS_eq; omega
    have huO_lb : stO.m_1 + stO.u_fb_u + stO.u_fb_c + stO.u_ns_ff + 2 * stO.e_uu +
        stO.e_uc + stO.e_cu ≤ uO2 := by
      dsimp only [uO2, uncO, stO] at huO_eq ⊢
      clear * - huO_eq; omega
    have hcO_part : cO_rO + stO.e_uc + stO.e_cc ≤ cO2 := by
      dsimp only [cO2, corO, cO_rO, stO] at hcO_eq ⊢
      clear * - hcO_eq; omega
    exact arith_case1_repaired isAlice L m u1l c1l u1g c1g u2 c2 uOl cOl uOg cOg uO2 cO2
      d1 d2 d2leM bothTT bothFF exSame exOpp rem1 rem2
      stS.m_1 stS.u_fb_u stS.u_fb_c stS.c_1 stS.c_fb_c stS.c_fb_u stS.u_ns_ff stS.c_ns_ff
      stS.e_uu stS.e_uc stS.e_cu stS.e_cc
      stO.m_1 stO.u_fb_u stO.u_fb_c stO.c_1 stO.c_fb_c stO.c_fb_u stO.u_ns_ff stO.c_ns_ff
      stO.e_uu stO.e_uc stO.e_cu stO.e_cc cS_rS cO_rO
      hL hphi_disj hm1_sum hmO_sum hep_eq hrc_S hrc_O hcS_tot hcO_tot hrem_d
      hd1_le hd2_le hpS_ge hd2leM_bd hd2leM_m hcS_d2eff
      hS_opp_sk hsum_S.2.1 hsum_S.2.2 huS_lb rfl hcS_part
      hfb_S.1 hfb_S.2.1 hfb_S.2.2 hm1_S hf_S
      hO_opp_sk hsum_O.2.1 hsum_O.2.2 huO_lb rfl hcO_part
      hfb_O.1 hfb_O.2.1 hfb_O.2.2 hm1_O hf_O hO_raw'
  by_cases huv : u0 ≤ v0
  · have hwa : w_star = u0 := Nat.min_eq_left huv
    have hw_2m' : u0 ≤ 2 * m := hwa ▸ hw_2m
    have hP_subA : ∀ r ∈ P_A, 0 < r ∧ r ≤ 5 * m := fun r hr => by
      have h1 := parseFrom_subset_le .alice hist (prevSameParty hist .alice (bestPrefixIndex .alice hist)) r hr
      have hp := prevSameParty_lt hist .alice (bestPrefixIndex .alice hist)
      exact ⟨h1.1, by clear * - h1 hp hm5 hsp_A; omega⟩
    have hlt_u0 : (impliedTranscript π₀ x y hist u0).length < π₀.len := by
      rw [← hwa]; exact Nat.lt_of_not_ge hfail
    exact hcore true .alice .bob (by decide) (by decide : (true = true ↔ Party.alice = .alice))
      (Or.inl ⟨rfl, hrem_le, hremA1⟩) hw_2m' hsp_A.2.2.1 hsp_A.2.2.2.1 hsp_A.2.2.2.2.1
      hsp_A.2.2.2.2.2.1 (hm5 ▸ hsp_A.2.2.2.2.2.2.1)
      (by dsimp only [u0, uncA, P_A] at hsp_A ⊢; clear * - hsp_A hm5; omega)
      (parseFrom_strictly_decreasing .alice hist _) hP_subA hcA2m hcB2m hbA hbB hlt_u0
  · have hwv : w_star = v0 := Nat.min_eq_right (by omega)
    have hw_2m' : v0 ≤ 2 * m := hwv ▸ hw_2m
    have hP_subB : ∀ r ∈ P_B, 0 < r ∧ r ≤ 5 * m := fun r hr => by
      have h1 := parseFrom_subset_le .bob hist (prevSameParty hist .bob (bestPrefixIndex .bob hist)) r hr
      have hp := prevSameParty_lt hist .bob (bestPrefixIndex .bob hist)
      exact ⟨h1.1, by clear * - h1 hp hm5 hsp_B; omega⟩
    have hlt_v0 : (impliedTranscript π₀ x y hist v0).length < π₀.len := by
      rw [← hwv]; exact Nat.lt_of_not_ge hfail
    exact hcore false .bob .alice (by decide) (by decide : (false = true ↔ Party.bob = .alice))
      (Or.inr ⟨rfl, hrem_le, hremA1⟩) hw_2m' hsp_B.2.2.1 hsp_B.2.2.2.1 hsp_B.2.2.2.2.1
      hsp_B.2.2.2.2.2.1 (hm5 ▸ hsp_B.2.2.2.2.2.2.1)
      (by dsimp only [v0, uncB, P_B] at hsp_B ⊢; clear * - hsp_B hm5; omega)
      (parseFrom_strictly_decreasing .bob hist _) hP_subB hcB2m hcA2m hbB hbA hlt_v0

private theorem case2b_rep_strad_disj {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hm5 : hist.length = 5 * m)
    (u0 v0 remA remB remA_all remB_all : Nat) (pTail pAll : Option Party)
    (inEps allEps outEps : List Alg1RepEpoch)
    (hrb_in' : remB ≤ remA) (hra_in' : remA ≤ 1)
    (heps_app'' : allEps = inEps ++ outEps)
    (htil_all : RepEpochTiling (2 * m + 1) none allEps (5 * m + 1 - remA_all - remB_all) pAll)
    (heps_all : ∀ ep ∈ allEps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ 5 * m ∧
      RepEpochStepSpec m hist ep)
    (htil_out : RepEpochTiling (min u0 v0 + 1 - remA - remB) pTail outEps
      (5 * m + 1 - remA_all - remB_all) pAll)
    (hpw_out : outEps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (hbd_out : ∀ ep ∈ outEps, min u0 v0 + 1 - remA - remB ≤ ep.startRound ∧ ep.endRound ≤ 5 * m)
    (hspec_out : ∀ ep ∈ outEps, RepEpochStepSpec m hist ep)
    (htr_in : (remA = 1 → remB = 0 → speakerAt? hist (min u0 v0) = some .alice) ∧
      (remA = 1 → remB = 1 →
        speakerAt? hist (min u0 v0 - 1) = some .alice ∧
        speakerAt? hist (min u0 v0) = some .bob))
    (hrEnd_S : speakerAt? hist (min u0 v0) = some (if u0 ≤ v0 then .alice else .bob) ∧
      uncOf π₀ x y hist (if u0 ≤ v0 then .alice else .bob) (min u0 v0) = true) :
    let rEnd := min u0 v0
    let S : Party := if u0 ≤ v0 then .alice else .bob
    let isAlice : Bool := decide (u0 ≤ v0)
    let strad : Bool := !decide (remA = 0 ∧ remB = 0)
    let strad_fb := countEpP outEps (fun ep => decide (ep.startRound ≤ rEnd) &&
      epIsSkipMain S ep && !epRawOf S ep && !uncOf π₀ x y hist S (ep.startRound - 1))
    let inStA := repPartyCounts π₀ x y hist .alice inEps
    let inStB := repPartyCounts π₀ x y hist .bob inEps
    (strad = false ∧ remA = 0 ∧ remB = 0 ∧ strad_fb = 0) ∨
      (isAlice = true ∧ strad = true ∧ remA = 1 ∧ remB = 0 ∧ strad_fb ≤ 1 ∧
        strad_fb ≤ inStA.e_uc + inStA.e_cc) ∨
      (isAlice = false ∧ strad = true ∧ remA = 1 ∧ remB = 1 ∧ strad_fb ≤ 1 ∧
        strad_fb ≤ inStB.e_uc + inStB.e_cc) := by
  intro rEnd S isAlice strad strad_fb inStA inStB
  let jOut := rEnd + 1 - remA - remB
  have hstrad_iff : strad = false ↔ remA = 0 ∧ remB = 0 := by simp [strad]
  by_cases hs0 : strad = false
  · obtain ⟨ha0, hb0⟩ := hstrad_iff.mp hs0
    have hsf0 : strad_fb = 0 := countEpP_eq_zero_local outEps _ (fun ep hep => by
      have h1 := (hbd_out ep hep).1
      have hnf : decide (ep.startRound ≤ rEnd) = false := decide_eq_false (by
        dsimp only [rEnd] at h1 ⊢; clear * - h1 ha0 hb0; omega)
      simp [hnf])
    exact Or.inl ⟨hs0, ha0, hb0, hsf0⟩
  · have hs1 : strad = true := Bool.eq_true_of_not_eq_false hs0
    have ha1 : remA = 1 := by
      by_contra h0
      have ha0 : remA = 0 := by clear * - h0 hra_in'; omega
      have hb0 : remB = 0 := by clear * - ha0 hrb_in'; omega
      exact hs0 (hstrad_iff.mpr ⟨ha0, hb0⟩)
    have hsf_spec : strad_fb ≤ 1 ∧
        (strad_fb = 1 → 1 ≤ (if S = .alice then inStA.e_uc + inStA.e_cc
          else inStB.e_uc + inStB.e_cc)) := by
      cases ho : outEps with
      | nil =>
          have hsf0 : strad_fb = 0 := by dsimp only [strad_fb]; rw [ho]; rfl
          exact ⟨by clear * - hsf0; omega, fun h => by clear * - hsf0 h; omega⟩
      | cons hd tl =>
          have htil' : RepEpochTiling jOut pTail (hd :: tl) (5 * m + 1 - remA_all - remB_all)
              pAll := ho ▸ htil_out
          have hbd' := fun ep hep => hbd_out ep (ho ▸ hep)
          have hpw' : (hd :: tl).Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) :=
            ho ▸ hpw_out
          have htl0 : countEpP tl (fun ep => decide (ep.startRound ≤ rEnd) &&
              epIsSkipMain S ep && !epRawOf S ep && !uncOf π₀ x y hist S (ep.startRound - 1)) =
              0 := countEpP_eq_zero_local tl _ (fun ep hep => by
            rw [List.pairwise_cons] at hpw'
            have hlt := hpw'.1 ep hep
            have h1 := (hbd' hd List.mem_cons_self).1
            have hsp1 := (hspec_out hd (ho ▸ List.mem_cons_self)).1
            have hnf : decide (ep.startRound ≤ rEnd) = false := decide_eq_false (by
              dsimp only [rEnd] at h1 ⊢; clear * - hlt h1 hsp1 ha1 hrb_in' hra_in'; omega)
            simp [hnf])
          have hle1 : strad_fb ≤ 1 := by
            dsimp only [strad_fb]; rw [ho, countEpP, List.countP_cons]
            change countEpP tl _ + (if _ then 1 else 0) ≤ 1
            rw [htl0, Nat.zero_add]; split_ifs <;> (clear * - ; omega)
          refine ⟨hle1, fun hf1 => ?_⟩
          have hhd_t : (decide (hd.startRound ≤ rEnd) && epIsSkipMain S hd && !epRawOf S hd &&
              !uncOf π₀ x y hist S (hd.startRound - 1)) = true := by
            by_contra hnt
            have hf : (decide (hd.startRound ≤ rEnd) && epIsSkipMain S hd && !epRawOf S hd &&
                !uncOf π₀ x y hist S (hd.startRound - 1)) = false :=
              Bool.eq_false_of_not_eq_true hnt
            dsimp only [strad_fb] at hf1
            rw [ho, countEpP, List.countP_cons] at hf1
            change countEpP tl _ + (if _ then 1 else 0) = 1 at hf1
            rw [htl0, Nat.zero_add, hf] at hf1
            simp at hf1
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hhd_t
          have hpred_all := rep_tiling_fb_pred m hist allEps (2 * m + 1)
            (5 * m + 1 - remA_all - remB_all) none pAll htil_all S (by simp)
            (fun ep hep => ⟨(heps_all ep hep).1,
              by have h2 := (heps_all ep hep).2.1; clear * - h2 hm5; omega,
              (heps_all ep hep).2.2⟩)
          have hhd_all : hd ∈ allEps := by
            rw [heps_app'']; exact List.mem_append_right inEps (ho ▸ List.mem_cons_self)
          rcases hpred_all hd hhd_all hhd_t.1.1.2 hhd_t.1.2 with
            ⟨epP, hpAll, hpe, _, hexP, _, _, _⟩
          have hpIn : epP ∈ inEps := by
            rw [heps_app''] at hpAll
            rcases List.mem_append.mp hpAll with h | h
            · exact h
            · exfalso
              have hge := (hbd_out epP h).1
              have h1 := htil'.1
              have hl := (hspec_out epP h).1
              dsimp only [jOut, rEnd] at h1
              clear * - hge h1 hpe hl; omega
          have hnu_e : (!uncOf π₀ x y hist S epP.endRound) = true := by
            have hpe' : epP.endRound = hd.startRound - 1 := by clear * - hpe; omega
            rw [hpe']; simp [hhd_t.2]
          have hsp_e := countEpP_split inEps (fun ep => epIsExParty S ep &&
              !uncOf π₀ x y hist S ep.endRound)
            (fun ep => uncOf π₀ x y hist S (epPrimaryRound S ep))
          have hge1 : 1 ≤ countEpP inEps (fun ep => epIsExParty S ep &&
              !uncOf π₀ x y hist S ep.endRound) := by
            rw [countEpP, List.countP_eq_length_filter]
            exact Nat.pos_of_ne_zero fun hzero => by
              have hnil := List.length_eq_zero_iff.mp hzero
              have hm : epP ∈ inEps.filter (fun ep => epIsExParty S ep &&
                  !uncOf π₀ x y hist S ep.endRound) :=
                List.mem_filter.mpr ⟨hpIn, by simp [hexP, hnu_e]⟩
              rw [hnil] at hm; simp at hm
          cases hS' : S with
          | alice =>
              rw [hS'] at hsp_e hge1
              have ha1' : countEpP inEps (fun ep => epIsExParty .alice ep &&
                  !uncOf π₀ x y hist .alice ep.endRound &&
                  uncOf π₀ x y hist .alice (epPrimaryRound .alice ep)) = inStA.e_uc := by
                dsimp only [inStA, repPartyCounts]; apply countEpP_congr; intro ep _
                cases epIsExParty .alice ep <;> cases uncOf π₀ x y hist .alice ep.endRound <;>
                  cases uncOf π₀ x y hist .alice (epPrimaryRound .alice ep) <;> rfl
              have ha2' : countEpP inEps (fun ep => epIsExParty .alice ep &&
                  !uncOf π₀ x y hist .alice ep.endRound &&
                  !uncOf π₀ x y hist .alice (epPrimaryRound .alice ep)) = inStA.e_cc := by
                dsimp only [inStA, repPartyCounts]; apply countEpP_congr; intro ep _
                cases epIsExParty .alice ep <;> cases uncOf π₀ x y hist .alice ep.endRound <;>
                  cases uncOf π₀ x y hist .alice (epPrimaryRound .alice ep) <;> rfl
              simp only [↓reduceIte, reduceCtorEq]
              clear * - hsp_e hge1 ha1' ha2'; omega
          | bob =>
              rw [hS'] at hsp_e hge1
              have ha1' : countEpP inEps (fun ep => epIsExParty .bob ep &&
                  !uncOf π₀ x y hist .bob ep.endRound &&
                  uncOf π₀ x y hist .bob (epPrimaryRound .bob ep)) = inStB.e_uc := by
                dsimp only [inStB, repPartyCounts]; apply countEpP_congr; intro ep _
                cases epIsExParty .bob ep <;> cases uncOf π₀ x y hist .bob ep.endRound <;>
                  cases uncOf π₀ x y hist .bob (epPrimaryRound .bob ep) <;> rfl
              have ha2' : countEpP inEps (fun ep => epIsExParty .bob ep &&
                  !uncOf π₀ x y hist .bob ep.endRound &&
                  !uncOf π₀ x y hist .bob (epPrimaryRound .bob ep)) = inStB.e_cc := by
                dsimp only [inStB, repPartyCounts]; apply countEpP_congr; intro ep _
                cases epIsExParty .bob ep <;> cases uncOf π₀ x y hist .bob ep.endRound <;>
                  cases uncOf π₀ x y hist .bob (epPrimaryRound .bob ep) <;> rfl
              simp only [↓reduceIte, reduceCtorEq]
              clear * - hsp_e hge1 ha1' ha2'; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by clear * - hrb_in' hra_in'; omega : remB ≤ 1)
        with hb0 | hb1
    · have hsp_r := htr_in.1 ha1 hb0
      have hSa : S = .alice := Option.some.inj (hrEnd_S.1.symm.trans hsp_r)
      have his : isAlice = true := by
        by_contra hf
        have huv : ¬ u0 ≤ v0 := fun h => hf (by simp [isAlice, h])
        have hSb : S = .bob := by dsimp only [S]; simp [huv]
        rw [hSa] at hSb; cases hSb
      have hbd2 : strad_fb ≤ inStA.e_uc + inStA.e_cc := by
        rcases Nat.eq_zero_or_pos strad_fb with h0 | hpos
        · rw [h0]; exact Nat.zero_le _
        · have hf1 : strad_fb = 1 := by clear * - hpos hsf_spec; omega
          have hs2 := hsf_spec.2 hf1
          rw [hSa] at hs2; simp only [↓reduceIte] at hs2
          rw [hf1]; exact hs2
      exact Or.inr (Or.inl ⟨his, hs1, ha1, hb0, hsf_spec.1, hbd2⟩)
    · have hsp_r := (htr_in.2 ha1 hb1).2
      have hSb : S = .bob := Option.some.inj (hrEnd_S.1.symm.trans hsp_r)
      have his : isAlice = false := by
        by_contra hf
        have hdt : decide (u0 ≤ v0) = true := Bool.eq_true_of_not_eq_false hf
        have huv : u0 ≤ v0 := decide_eq_true_eq.mp hdt
        have hSa : S = .alice := by dsimp only [S]; simp [huv]
        rw [hSa] at hSb; cases hSb
      have hbd2 : strad_fb ≤ inStB.e_uc + inStB.e_cc := by
        rcases Nat.eq_zero_or_pos strad_fb with h0 | hpos
        · rw [h0]; exact Nat.zero_le _
        · have hf1 : strad_fb = 1 := by clear * - hpos hsf_spec; omega
          have hs2 := hsf_spec.2 hf1
          rw [hSb] at hs2; simp only [reduceCtorEq, ↓reduceIte] at hs2
          rw [hf1]; exact hs2
      exact Or.inr (Or.inr ⟨his, hs1, ha1, hb1, hsf_spec.1, hbd2⟩)

private theorem case2b_rep_in_ep_eqs {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (rEnd remA remB : Nat)
    (pTail : Option Party) (inEps : List Alg1RepEpoch)
    (hr2m : 2 * m < rEnd) (hrb_in : remB ≤ remA) (hra_in : remA ≤ 1)
    (htil_in : RepEpochTiling (2 * m + 1) none inEps (rEnd + 1 - remA - remB) pTail)
    (hspec_in : ∀ ep ∈ inEps, RepEpochStepSpec m hist ep)
    (htr_in : (remA = 1 → remB = 0 → speakerAt? hist rEnd = some .alice) ∧
      (remA = 1 → remB = 1 →
        speakerAt? hist (rEnd - 1) = some .alice ∧ speakerAt? hist rEnd = some .bob)) :
    let uncA := uncOf π₀ x y hist .alice
    let uncB := uncOf π₀ x y hist .bob
    let inStA := repPartyCounts π₀ x y hist .alice inEps
    let inStB := repPartyCounts π₀ x y hist .bob inEps
    countPredBetween uncB (2 * m) rEnd =
      (countEpP inEps (fun ep => if epIsExParty .bob ep then uncB ep.endRound
        else uncB (ep.startRound + 1)) + (if remB = 1 ∧ uncB rEnd then 1 else 0)) +
      inStB.e_uu + inStB.e_uc ∧
    countPredBetween uncA (2 * m) rEnd =
      (countEpP inEps (fun ep => uncA ep.startRound) +
        (if remA = 1 ∧ remB = 1 ∧ uncA (rEnd - 1) then 1 else 0)) +
      (if remA = 1 ∧ remB = 0 ∧ uncA rEnd then 1 else 0) +
      inStA.e_uu + inStA.e_cu := by
  intro uncA uncB inStA inStB
  refine ⟨?_, ?_⟩
  · have heq_diff : countEpP inEps (fun ep => uncB (ep.startRound + 1)) +
        countEpP inEps (fun ep => epIsExParty .bob ep && uncB ep.endRound) =
        countEpP inEps (fun ep => if epIsExParty .bob ep then uncB ep.endRound
          else uncB (ep.startRound + 1)) + (inStB.e_uu + inStB.e_uc) := by
      have hsp := countEpP_split inEps (fun ep => epIsExParty .bob ep && uncB (ep.startRound + 1))
        (fun ep => uncB ep.endRound)
      have hpr_B : ∀ ep, epPrimaryRound .bob ep = ep.startRound + 1 := fun _ => rfl
      dsimp only [inStB, repPartyCounts, uncB] at hsp ⊢
      simp only [hpr_B]
      clear * - hsp
      induction inEps with
      | nil => simp [countEpP]
      | cons hd tl ih =>
          simp only [countEpP, List.countP_cons] at ih hsp ⊢
          rcases Bool.dichotomy (epIsExParty .bob hd) with hb | hb <;>
            rcases Bool.dichotomy (uncOf π₀ x y hist .bob (hd.startRound + 1)) with hs | hs <;>
            rcases Bool.dichotomy (uncOf π₀ x y hist .bob hd.endRound) with he | he <;>
            simp [hb, hs, he] at ih hsp ⊢ <;> omega
    have htu := tiling_predBetween_eq hist .bob uncB inEps (2 * m + 1) rEnd remA remB none pTail
      (by clear * - ; omega) (by clear * - hr2m; omega) hrb_in hra_in htil_in
      (fun ep hep => by
        rcases hspec_in ep hep with ⟨hl, h1, h2, _, _, _, _, h3, h4⟩
        exact ⟨by clear * - hl; omega, hl, h1, h2, h3, h4⟩)
      htr_in.1 htr_in.2
    rw [show (2 * m + 1) - 1 = 2 * m by clear * - ; omega,
      show countPredBetween (fun r => decide (speakerAt? hist r = some .bob) && uncB r)
        (2 * m) rEnd = countPredBetween uncB (2 * m) rEnd from
        countPredBetween_speaker_unc_eq π₀ x y hist .bob (2 * m) rEnd] at htu
    have hpr_B : ∀ ep, epPrimaryRound .bob ep = ep.startRound + 1 := fun _ => rfl
    simp only [hpr_B] at htu
    have htr_eq : (if (if Party.bob = .alice then remA else remB) = 1 then
        if uncB (rEnd - if Party.bob = .alice ∧ remB = 1 then 1 else 0) then 1 else 0 else 0) =
        (if remB = 1 ∧ uncB rEnd then 1 else 0) := by
      by_cases hb1 : remB = 1 <;> cases h : uncB rEnd <;> simp [hb1, h]
    clear * - heq_diff htu htr_eq; omega
  · have htu := tiling_predBetween_eq hist .alice uncA inEps (2 * m + 1) rEnd remA remB none pTail
      (by clear * - ; omega) (by clear * - hr2m; omega) hrb_in hra_in htil_in
      (fun ep hep => by
        rcases hspec_in ep hep with ⟨hl, h1, h2, _, _, _, _, h3, h4⟩
        exact ⟨by clear * - hl; omega, hl, h1, h2, h3, h4⟩)
      htr_in.1 htr_in.2
    rw [show (2 * m + 1) - 1 = 2 * m by clear * - ; omega,
      show countPredBetween (fun r => decide (speakerAt? hist r = some .alice) && uncA r)
        (2 * m) rEnd = countPredBetween uncA (2 * m) rEnd from
        countPredBetween_speaker_unc_eq π₀ x y hist .alice (2 * m) rEnd] at htu
    have hpr_A : ∀ ep, epPrimaryRound .alice ep = ep.startRound := fun _ => rfl
    simp only [hpr_A] at htu
    have hex_u : countEpP inEps (fun ep => epIsExParty .alice ep && uncA ep.endRound) =
        inStA.e_uu + inStA.e_cu := by
      have hsp := countEpP_split inEps (fun ep => epIsExParty .alice ep && uncA ep.endRound)
        (fun ep => uncA (epPrimaryRound .alice ep))
      dsimp only [inStA, repPartyCounts, uncA] at hsp ⊢
      have ha1 : countEpP inEps (fun ep => epIsExParty .alice ep &&
            uncOf π₀ x y hist .alice ep.endRound &&
            uncOf π₀ x y hist .alice (epPrimaryRound .alice ep)) =
          countEpP inEps (fun ep => epIsExParty .alice ep &&
            uncOf π₀ x y hist .alice (epPrimaryRound .alice ep) &&
            uncOf π₀ x y hist .alice ep.endRound) := by
        apply countEpP_congr; intro ep _
        cases epIsExParty .alice ep <;> cases uncOf π₀ x y hist .alice ep.endRound <;>
          cases uncOf π₀ x y hist .alice (epPrimaryRound .alice ep) <;> rfl
      have ha2 : countEpP inEps (fun ep => epIsExParty .alice ep &&
            uncOf π₀ x y hist .alice ep.endRound &&
            !uncOf π₀ x y hist .alice (epPrimaryRound .alice ep)) =
          countEpP inEps (fun ep => epIsExParty .alice ep &&
            !uncOf π₀ x y hist .alice (epPrimaryRound .alice ep) &&
            uncOf π₀ x y hist .alice ep.endRound) := by
        apply countEpP_congr; intro ep _
        cases epIsExParty .alice ep <;> cases uncOf π₀ x y hist .alice ep.endRound <;>
          cases uncOf π₀ x y hist .alice (epPrimaryRound .alice ep) <;> rfl
      rw [hsp, ha1, ha2]
    have htr_split : (if (if Party.alice = .alice then remA else remB) = 1 then
        if uncA (rEnd - if Party.alice = .alice ∧ remB = 1 then 1 else 0) then 1 else 0 else 0) =
        (if remA = 1 ∧ remB = 1 ∧ uncA (rEnd - 1) then 1 else 0) +
        (if remA = 1 ∧ remB = 0 ∧ uncA rEnd then 1 else 0) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hra_in with ha0 | ha1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by clear * - hrb_in hra_in; omega : remB ≤ 1)
          with hb0 | hb1 <;>
        cases h1 : uncA (rEnd - 1) <;> cases h0 : uncA rEnd <;>
        simp [*]
    simp only [↓reduceIte, Bool.true_and] at htu htr_split
    clear * - htu hex_u htr_split; omega

private theorem case2b_rep_L1_eA {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (hm5 : hist.length = 5 * m) (hfol : HistFollowsRepNext m hist) (hm2 : 2 * m ≤ hist.length)
    (rEnd : Nat) (hr2m : 2 * m < rEnd) (hrEnd : rEnd ≤ 5 * m) (hL : 1 ≤ π₀.len)
    (hk_lt : (impliedTranscript π₀ x y hist rEnd).length < π₀.len) :
    let inEps := (extractRepEpochsAux m hist rEnd (2 * m + 1) none).1
    let inStA := repPartyCounts π₀ x y hist .alice inEps
    π₀.len = 1 → inStA.e_uu + inStA.e_cu ≤ countPredBetween (corOf π₀ x y hist .bob) (2 * m) rEnd := by
  intro inEps inStA hL1
  have hk0 : (impliedTranscript π₀ x y hist rEnd).length = 0 := by
    clear * - hk_lt hL1; omega
  have hl1 := hL1_eA_bound π₀ x y m hist hn hfol hm2 rEnd
    (by clear * - hr2m; omega) (by clear * - hrEnd hm5; omega) hL hk0
  have hex_u : countEpP inEps (fun ep => epIsExParty .alice ep && uncOf π₀ x y hist .alice ep.endRound) =
      inStA.e_uu + inStA.e_cu := by
    have hsp := countEpP_split inEps
      (fun ep => epIsExParty .alice ep && uncOf π₀ x y hist .alice ep.endRound)
      (fun ep => uncOf π₀ x y hist .alice (epPrimaryRound .alice ep))
    dsimp only [inStA, repPartyCounts] at hsp ⊢
    have ha1 : countEpP inEps (fun ep => epIsExParty .alice ep &&
          uncOf π₀ x y hist .alice ep.endRound &&
          uncOf π₀ x y hist .alice (epPrimaryRound .alice ep)) =
        countEpP inEps (fun ep => epIsExParty .alice ep &&
          uncOf π₀ x y hist .alice (epPrimaryRound .alice ep) &&
          uncOf π₀ x y hist .alice ep.endRound) := by
      apply countEpP_congr; intro ep _
      rcases Bool.dichotomy (epIsExParty .alice ep) with h1 | h1 <;>
        rcases Bool.dichotomy (uncOf π₀ x y hist .alice ep.endRound) with h2 | h2 <;>
        rcases Bool.dichotomy (uncOf π₀ x y hist .alice (epPrimaryRound .alice ep)) with h3 | h3 <;>
        simp [h1, h2, h3]
    have ha2 : countEpP inEps (fun ep => epIsExParty .alice ep &&
          uncOf π₀ x y hist .alice ep.endRound &&
          !uncOf π₀ x y hist .alice (epPrimaryRound .alice ep)) =
        countEpP inEps (fun ep => epIsExParty .alice ep &&
          !uncOf π₀ x y hist .alice (epPrimaryRound .alice ep) &&
          uncOf π₀ x y hist .alice ep.endRound) := by
      apply countEpP_congr; intro ep _
      rcases Bool.dichotomy (epIsExParty .alice ep) with h1 | h1 <;>
        rcases Bool.dichotomy (uncOf π₀ x y hist .alice ep.endRound) with h2 | h2 <;>
        rcases Bool.dichotomy (uncOf π₀ x y hist .alice (epPrimaryRound .alice ep)) with h3 | h3 <;>
        simp [h1, h2, h3]
    rw [hsp, ha1, ha2]
  have hcb_eq := countPredUp_eq_add_between (corOf π₀ x y hist .bob)
    (by clear * - hr2m; omega : 2 * m ≤ rEnd)
  dsimp only [inEps] at hex_u
  clear * - hl1 hex_u hcb_eq; omega

private theorem case2b_rep_tail_d2_raw {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hm5 : hist.length = 5 * m)
    (rEnd remA remB remA_all remB_all : Nat) (pTail pAll : Option Party)
    (inEps allEps outEps : List Alg1RepEpoch) (S : Party)
    (hr2m : 2 * m < rEnd) (hrEnd : rEnd ≤ 5 * m)
    (hrb_in' : remB ≤ remA) (hra_in' : remA ≤ 1)
    (heps_app'' : allEps = inEps ++ outEps)
    (hpw_out : outEps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil_out : RepEpochTiling (rEnd + 1 - remA - remB) pTail outEps
      (5 * m + 1 - remA_all - remB_all) pAll)
    (htil_all : RepEpochTiling (2 * m + 1) none allEps (5 * m + 1 - remA_all - remB_all) pAll)
    (hbd_out : ∀ ep ∈ outEps, rEnd + 1 - remA - remB ≤ ep.startRound ∧ ep.endRound ≤ 5 * m)
    (hspec_out : ∀ ep ∈ outEps, RepEpochStepSpec m hist ep)
    (heps_all : ∀ ep ∈ allEps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ 5 * m ∧
      RepEpochStepSpec m hist ep)
    (htr_in : (remA = 1 → remB = 0 → speakerAt? hist rEnd = some .alice) ∧
      (remA = 1 → remB = 1 → speakerAt? hist (rEnd - 1) = some .alice ∧ speakerAt? hist rEnd = some .bob))
    (hrEnd_S : speakerAt? hist rEnd = some S ∧ uncOf π₀ x y hist S rEnd = true)
    (hP_sub_S : ∀ r ∈ parseChain S hist (bestPrefixIndex S hist), 0 < r ∧ r ≤ 5 * m)
    (hP_cor_S : ∀ q ∈ parseChain S hist (bestPrefixIndex S hist), rEnd < q →
      corOf π₀ x y hist S q = true) :
    let P_S := parseChain S hist (bestPrefixIndex S hist)
    let strad_fb := countEpP outEps (fun ep => decide (ep.startRound ≤ rEnd) &&
      epIsSkipMain S ep && !epRawOf S ep && !uncOf π₀ x y hist S (ep.startRound - 1))
    let d_out := (P_S.filter (fun q => decide (rEnd < q))).length
    let d_out_leM := (P_S.filter (fun q =>
      decide (rEnd < q ∧ (parseChain S hist q).length ≤ m))).length
    (repPartyCounts π₀ x y hist S outEps).c_1 +
      (repPartyCounts π₀ x y hist S outEps).u_fb_c +
      (repPartyCounts π₀ x y hist S outEps).c_fb_c + d_out ≤
      strad_fb + countPredBetween (corOf π₀ x y hist S) rEnd (5 * m) + d_out_leM := by
  let jOut := rEnd + 1 - remA - remB
  have hpred_all := rep_tiling_fb_pred m hist allEps (2 * m + 1)
    (5 * m + 1 - remA_all - remB_all) none pAll htil_all S (by simp)
    (fun ep hep => ⟨(heps_all ep hep).1,
      by have h2 := (heps_all ep hep).2.1; clear * - h2 hm5; omega,
      (heps_all ep hep).2.2⟩)
  have hr_sp_check : ∀ ep ∈ outEps, rEnd < ep.startRound ∨
      (remA = 1 ∧ remB = 0 ∧ S = .alice ∧ ep.startRound = rEnd) ∨
      (remA = 1 ∧ remB = 1 ∧ S = .bob ∧ ep.startRound = rEnd - 1) := by
    intro ep hep
    have hge := (hbd_out ep hep).1
    by_cases hgt : rEnd < ep.startRound
    · exact Or.inl hgt
    · have ha1 : remA = 1 := by
        clear * - hge hgt hrb_in' hra_in'; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by clear * - hrb_in' hra_in'; omega : remB ≤ 1)
          with hb0 | hb1
      · have hsp_r := htr_in.1 ha1 hb0
        have hSa : S = .alice := Option.some.inj (hrEnd_S.1.symm.trans hsp_r)
        exact Or.inr (Or.inl ⟨ha1, hb0, hSa,
          by clear * - hge hgt ha1 hb0; omega⟩)
      · have hsp_r := (htr_in.2 ha1 hb1).2
        have hSb : S = .bob := Option.some.inj (hrEnd_S.1.symm.trans hsp_r)
        have hne : ep.startRound ≠ rEnd := fun heq => by
          have hsp1 := (hspec_out ep hep).2.1
          have hsp2 := hrEnd_S.1
          rw [heq] at hsp1
          rw [hSb] at hsp2
          rw [hsp1] at hsp2; cases hsp2
        exact Or.inr (Or.inr ⟨ha1, hb1, hSb,
          by clear * - hge hgt ha1 hb1 hne; omega⟩)
  exact (rep_d2_effective_bound π₀ x y m hist S rEnd rEnd le_rfl hrEnd outEps jOut
    remA_all remB_all pTail pAll hpw_out htil_out hbd_out hspec_out
    (fun ep hep _ _ hnu => by
      rcases hr_sp_check ep hep with hgt | ⟨_, _, hSa, hs⟩ | ⟨_, _, hSb, hs⟩
      · have hpr := (epPrimaryRound_bounds m hist S (hspec_out ep hep)).1
        clear * - hpr hgt; omega
      · have hpr : epPrimaryRound S ep = rEnd := by rw [hSa]; simp [epPrimaryRound, hs]
        rw [hpr] at hnu; have h2 := hrEnd_S.2; simp [h2] at hnu
      · have hpr : epPrimaryRound S ep = rEnd := by
          rw [hSb]; simp [epPrimaryRound, hs]; clear * - hr2m; omega
        rw [hpr] at hnu; have h2 := hrEnd_S.2; simp [h2] at hnu)
    (fun ep hep hsk hnr => by
      have hep_all : ep ∈ allEps := by rw [heps_app'']; exact List.mem_append_right inEps hep
      rcases hpred_all ep hep_all hsk hnr with ⟨epP, hpAll, hpe, _, _, _, hspE, hlenP⟩
      have hbe := (heps_all epP hpAll).2.1
      exact ⟨by omega, by clear * - hbe hpe; omega,
        by rw [← hpe, Nat.add_sub_cancel]; exact hspE,
        by rw [← hpe, Nat.add_sub_cancel]; exact hlenP⟩)
    (fun ep hep _ _ hnu hgt => by
      by_contra hle
      have heq : ep.startRound - 1 = rEnd := by clear * - hgt hle; omega
      rw [heq] at hnu; have h2 := hrEnd_S.2; simp [h2] at hnu)
    hP_sub_S hP_cor_S).2

private theorem case2b_rep_phiD_and_skA {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n))
    (_m rEnd remA remB uA1 cB1 uA_in cB_in strad_fb : Nat)
    (inEps : List Alg1RepEpoch) (isAlice strad : Bool)
    (hL : 1 ≤ π₀.len)
    (hk_lt : (impliedTranscript π₀ x y hist rEnd).length < π₀.len)
    (hphi_A_tr' : remA = 1 ∧ remB = 0 →
      2 * (uA1 + (countEpP inEps (fun ep => uncOf π₀ x y hist .alice ep.startRound) +
          (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0))) +
        phiBonus (impliedTranscript π₀ x y hist (rEnd - 1)).length
          (lastPartyUnc π₀ x y hist .bob (rEnd - 1)) ≤
        2 * (cB1 + cB_in) + (impliedTranscript π₀ x y hist (rEnd - 1)).length ∧
      2 * (uA1 + (countEpP inEps (fun ep => uncOf π₀ x y hist .alice ep.startRound) +
          (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0)) +
          (if remA = 1 ∧ remB = 0 ∧ uncOf π₀ x y hist .alice rEnd then 1 else 0)) ≤
        2 * (cB1 + cB_in) + (impliedTranscript π₀ x y hist rEnd).length + 1)
    (hphi_A_nt' : ¬ (remA = 1 ∧ remB = 0) →
      2 * (uA1 + (countEpP inEps (fun ep => uncOf π₀ x y hist .alice ep.startRound) +
          (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0))) +
        phiBonus (impliedTranscript π₀ x y hist rEnd).length (lastPartyUnc π₀ x y hist .bob rEnd) ≤
        2 * (cB1 + cB_in) + (impliedTranscript π₀ x y hist rEnd).length)
    (hrb_in' : remB ≤ remA)
    (hstrad_disj : (strad = false ∧ remA = 0 ∧ remB = 0 ∧ strad_fb = 0) ∨
      (isAlice = true ∧ strad = true ∧ remA = 1 ∧ remB = 0 ∧ strad_fb ≤ 1 ∧
        strad_fb ≤ (repPartyCounts π₀ x y hist .alice inEps).e_uc +
          (repPartyCounts π₀ x y hist .alice inEps).e_cc) ∨
      (isAlice = false ∧ strad = true ∧ remA = 1 ∧ remB = 1 ∧ strad_fb ≤ 1 ∧
        strad_fb ≤ (repPartyCounts π₀ x y hist .bob inEps).e_uc +
          (repPartyCounts π₀ x y hist .bob inEps).e_cc))
    (huA_ep_eq : uA_in =
      (countEpP inEps (fun ep => uncOf π₀ x y hist .alice ep.startRound) +
        (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0)) +
      (if remA = 1 ∧ remB = 0 ∧ uncOf π₀ x y hist .alice rEnd then 1 else 0) +
      (repPartyCounts π₀ x y hist .alice inEps).e_uu +
      (repPartyCounts π₀ x y hist .alice inEps).e_cu)
    (ha1_eq : uA_in = (repPartyCounts π₀ x y hist .alice inEps).m_1 +
      (repPartyCounts π₀ x y hist .alice inEps).u_fb_u +
      (repPartyCounts π₀ x y hist .alice inEps).u_fb_c +
      (repPartyCounts π₀ x y hist .alice inEps).u_ns_ff +
      2 * (repPartyCounts π₀ x y hist .alice inEps).e_uu +
      (repPartyCounts π₀ x y hist .alice inEps).e_uc +
      (repPartyCounts π₀ x y hist .alice inEps).e_cu +
      (if (if Party.alice = .alice then remA else remB) = 1 ∧
        uncOf π₀ x y hist .alice (rEnd - if Party.alice = .alice ∧ remB = 1 then 1 else 0) = true
        then 1 else 0)) :
    let L := π₀.len
    let inStA := repPartyCounts π₀ x y hist .alice inEps
    (((isAlice = false ∨ strad = false) →
        (L % 2 = 0 → 2 * uA1 + 2 * uA_in + 2 ≤ 2 * inStA.e_uu + 2 * inStA.e_cu + 2 * cB1 +
          2 * cB_in + L) ∧
        (L % 2 = 1 → 2 * uA1 + 2 * uA_in + 1 ≤ 2 * inStA.e_uu + 2 * inStA.e_cu + 2 * cB1 +
          2 * cB_in + L)) ∧
      (isAlice = true → strad = true →
        (2 ≤ L ∧ 2 * uA1 + 2 * uA_in ≤ 2 * inStA.e_uu + 2 * inStA.e_cu + 2 * cB1 + 2 * cB_in + L) ∨
        (L = 1 ∧ uA1 + uA_in ≤ inStA.e_uu + inStA.e_cu + cB1 + cB_in))) ∧
    ((L % 2 = 0 → 2 * uA1 + 2 * inStA.m_1 + 2 * inStA.u_fb_u +
        2 * inStA.u_fb_c + 2 * inStA.e_uu + 2 ≤ 2 * cB1 + 2 * cB_in + L) ∧
      (L % 2 = 1 → 2 * uA1 + 2 * inStA.m_1 + 2 * inStA.u_fb_u +
        2 * inStA.u_fb_c + 2 * inStA.e_uu + 1 ≤ 2 * cB1 + 2 * cB_in + L)) := by
  intro L inStA
  refine ⟨⟨fun h => ?_, fun hA hS1 => ?_⟩, ?_⟩
  · have hnot : ¬ (remA = 1 ∧ remB = 0) := by
      rcases hstrad_disj with ⟨hs0, ha0, _, _⟩ | ⟨hisA, _, ha1, hb0, _⟩ | ⟨hisB, _, _, hb1, _⟩
      · clear * - ha0; omega
      · rcases h with hAf | hSf
        · rw [hisA] at hAf; cases hAf
        · rw [‹strad = true›] at hSf; cases hSf
      · clear * - hb1; omega
    have htr0 : (if remA = 1 ∧ remB = 0 ∧ uncOf π₀ x y hist .alice rEnd then 1 else 0) = 0 := by
      split_ifs with hc; exact absurd ⟨hc.1, hc.2.1⟩ hnot; rfl
    have hu_eq' : uA_in = (countEpP inEps (fun ep => uncOf π₀ x y hist .alice ep.startRound) +
          (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0)) +
        inStA.e_uu + inStA.e_cu := by rw [huA_ep_eq, htr0, Nat.add_zero]
    have hp := phiBonus_to_L_ineq _ hk_lt (show 2 * (uA1 + uA_in - (inStA.e_uu + inStA.e_cu)) +
        phiBonus (impliedTranscript π₀ x y hist rEnd).length (lastPartyUnc π₀ x y hist .bob rEnd) ≤
        2 * (cB1 + cB_in) + (impliedTranscript π₀ x y hist rEnd).length by
      have hnt := hphi_A_nt' hnot
      clear * - hnt hu_eq'; omega)
    dsimp only [L]
    exact ⟨fun hev => by have hp1 := hp.1 hev; clear * - hp1; omega,
      fun hod => by have hp2 := hp.2 hod; clear * - hp2; omega⟩
  · rcases hstrad_disj with ⟨hs0, _, _, _⟩ | ⟨_, _, ha1, hb0, _⟩ | ⟨hisB, _, _, _, _⟩
    · rw [hs0] at hS1; cases hS1
    · have hp := (hphi_A_tr' ⟨ha1, hb0⟩).2
      rcases Nat.eq_or_lt_of_le hL with hL1 | hL2
      · refine Or.inr ⟨hL1.symm, ?_⟩
        have hk0 : (impliedTranscript π₀ x y hist rEnd).length = 0 := by
          clear * - hk_lt hL1; omega
        dsimp only [inStA]
        clear * - hp huA_ep_eq hk0; omega
      · refine Or.inl ⟨hL2, ?_⟩
        dsimp only [L, inStA]
        clear * - hp huA_ep_eq hk_lt; omega
    · rw [hisB] at hA; cases hA
  · by_cases hnot : remA = 1 ∧ remB = 0
    · have hk1 : (impliedTranscript π₀ x y hist (rEnd - 1)).length < L :=
        lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by clear * -; omega)) hk_lt
      have hp := phiBonus_to_L_ineq _ hk1 (hphi_A_tr' hnot).1
      have hsub : inStA.m_1 + inStA.u_fb_u + inStA.u_fb_c + inStA.e_uu ≤
          countEpP inEps (fun ep => uncOf π₀ x y hist .alice ep.startRound) +
            (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0) := by
        have ht1 : (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0) =
            0 := by
          simp [hnot.2]
        have ht2 : (if remA = 1 ∧ remB = 0 ∧ uncOf π₀ x y hist .alice rEnd then 1 else 0) =
            (if remA = 1 ∧ uncOf π₀ x y hist .alice (rEnd - if remB = 1 then 1 else 0)
              then 1 else 0) := by
          simp [hnot.1, hnot.2]
        simp only [↓reduceIte, true_and, Bool.true_and] at ha1_eq
        dsimp only [inStA] at huA_ep_eq ha1_eq ht1 ht2 ⊢
        clear * - huA_ep_eq ha1_eq ht1 ht2; omega
      dsimp only [L]
      exact ⟨fun h => by have hp1 := hp.1 h; clear * - hp1 hsub; omega,
        fun h => by have hp2 := hp.2 h; clear * - hp2 hsub; omega⟩
    · have hp := phiBonus_to_L_ineq _ hk_lt (hphi_A_nt' hnot)
      have hsub : inStA.m_1 + inStA.u_fb_u + inStA.u_fb_c + inStA.e_uu ≤
          countEpP inEps (fun ep => uncOf π₀ x y hist .alice ep.startRound) +
            (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0) := by
        have ht1 : (if remA = 1 ∧ remB = 0 ∧ uncOf π₀ x y hist .alice rEnd then 1 else 0) =
            0 := by
          split_ifs with h; exact absurd ⟨h.1, h.2.1⟩ hnot; rfl
        have ht2 : (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0) =
            (if remA = 1 ∧ uncOf π₀ x y hist .alice (rEnd - if remB = 1 then 1 else 0)
              then 1 else 0) := by
          by_cases ha1 : remA = 1 <;> by_cases hb1 : remB = 1
          · simp [ha1, hb1]
          · exfalso; exact hnot ⟨ha1, by clear * - hb1 hrb_in' ha1; omega⟩
          · simp [ha1, hb1]
          · simp [ha1, hb1]
        simp only [↓reduceIte, true_and, Bool.true_and] at ha1_eq
        dsimp only [inStA] at huA_ep_eq ha1_eq ht1 ht2 ⊢
        clear * - huA_ep_eq ha1_eq ht1 ht2; omega
      dsimp only [L]
      exact ⟨fun h => by have hp1 := hp.1 h; clear * - hp1 hsub; omega,
        fun h => by have hp2 := hp.2 h; clear * - hp2 hsub; omega⟩

/-- **Repaired `Case 2b` (`2 * m < w*`) Impossibility (`[BEGY-E5b]`):**
When `2 * m < min u0 v0` and corruptions per party are at most `m - π₀.len` (`1 ≤ π₀.len`),
`|(impliedTranscript π₀ x y hist (min u0 v0)).length| < π₀.len` is impossible under repaired `Next'`. -/
theorem case2b_rep_impossible {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n))
    (hn : hist.length ≤ n) (hm5 : hist.length = 5 * m)
    (hfol : HistFollowsRepNext m hist) (hL : 1 ≤ π₀.len)
    (hbA : countPredUp (corOf π₀ x y hist .alice) (5 * m) + π₀.len ≤ m)
    (hbB : countPredUp (corOf π₀ x y hist .bob) (5 * m) + π₀.len ≤ m)
    (hgt_2m : 2 * m < min (largestUnc (uncOf π₀ x y hist .alice)
              (parseChain .alice hist (bestPrefixIndex .alice hist)))
           (largestUnc (uncOf π₀ x y hist .bob)
              (parseChain .bob hist (bestPrefixIndex .bob hist))))
    (hfail : ¬ π₀.len ≤ (impliedTranscript π₀ x y hist
      (min (largestUnc (uncOf π₀ x y hist .alice)
              (parseChain .alice hist (bestPrefixIndex .alice hist)))
           (largestUnc (uncOf π₀ x y hist .bob)
              (parseChain .bob hist (bestPrefixIndex .bob hist))))).length) :
    False := by
  let uncA := uncOf π₀ x y hist .alice
  let uncB := uncOf π₀ x y hist .bob
  let corA := corOf π₀ x y hist .alice
  let corB := corOf π₀ x y hist .bob
  let P_A := parseChain .alice hist (bestPrefixIndex .alice hist)
  let P_B := parseChain .bob hist (bestPrefixIndex .bob hist)
  let u0 := largestUnc uncA P_A
  let v0 := largestUnc uncB P_B
  let rEnd := min u0 v0
  have hsp_A := parseChain_best_split π₀ .alice (π₀.aliceBit x) hist hn
  have hsp_B := parseChain_best_split π₀ .bob (π₀.bobBit y) hist hn
  change u0 ≤ bestPrefixIndex .alice hist ∧ bestPrefixIndex .alice hist ≤ hist.length ∧
      (u0 = 0 ∨ (0 < u0 ∧ uncA u0 = true ∧ speakerAt? hist u0 = some .alice)) ∧
      (∀ r ≤ u0, decide (r ∈ P_A) = uncA r) ∧
      (∀ r ∈ P_A, u0 < r → corA r = true) ∧
      P_A.length = countPredUp uncA u0 + (P_A.filter fun r => decide (u0 < r)).length ∧
      countPredUp uncA hist.length ≤ P_A.length ∧
      (P_A.filter fun r => decide (u0 < r)).length ≤ countPredBetween corA u0 hist.length at hsp_A
  change v0 ≤ bestPrefixIndex .bob hist ∧ bestPrefixIndex .bob hist ≤ hist.length ∧
      (v0 = 0 ∨ (0 < v0 ∧ uncB v0 = true ∧ speakerAt? hist v0 = some .bob)) ∧
      (∀ r ≤ v0, decide (r ∈ P_B) = uncB r) ∧
      (∀ r ∈ P_B, v0 < r → corB r = true) ∧
      P_B.length = countPredUp uncB v0 + (P_B.filter fun r => decide (v0 < r)).length ∧
      countPredUp uncB hist.length ≤ P_B.length ∧
      (P_B.filter fun r => decide (v0 < r)).length ≤ countPredBetween corB v0 hist.length at hsp_B
  have hr2m : 2 * m < rEnd := hgt_2m
  have hrEnd : rEnd ≤ 5 * m := by
    have h1 := hsp_A.1; have h2 := hsp_A.2.1
    dsimp only [rEnd]; clear * - h1 h2 hm5; omega
  have hm2 : 2 * m ≤ hist.length := by clear * - hm5; omega
  have hk_lt : (impliedTranscript π₀ x y hist rEnd).length < π₀.len := Nat.lt_of_not_ge hfail
  have hpref46 := begy_lemma_4_6_rep_prefix m hist hfol hm2
  rcases hpref46 with ⟨_, hcA2m, hcB2m, _, halign2m, _⟩
  let inRes := extractRepEpochsAux m hist rEnd (2 * m + 1) none
  let allRes := extractRepEpochsAux m hist (5 * m) (2 * m + 1) none
  let inEps := inRes.1
  let remA := inRes.2.2.2.1
  let remB := inRes.2.2.2.2.1
  let pTail := inRes.2.2.2.2.2
  let jOut := rEnd + 1 - remA - remB
  let outRes := extractRepEpochsAux m hist (5 * m) jOut pTail
  let outEps := outRes.1
  let allEps := allRes.1
  let remA_all := allRes.2.2.2.1
  let remB_all := allRes.2.2.2.2.1
  let pAll := allRes.2.2.2.2.2
  have hpart_in := extractRepEpochsAux_partition_from m hist hfol (rEnd + 1 - (2 * m + 1))
    rEnd (2 * m + 1) none (by clear * - hrEnd hm5; omega) le_rfl
    (by clear * - ; omega) (by clear * - hr2m; omega)
    (fun k hk1 hk2 sA sB => halign2m k (by clear * - hk1 hrEnd hm5; omega) hk2 sA sB)
  rcases hpart_in with ⟨hpw_in, _, _, _, _, _, hsum_in, hrb_in, hra_in, _, htil_in, heps_in⟩
  have hrb_in' : remB ≤ remA := hrb_in
  have hra_in' : remA ≤ 1 := hra_in
  have hsum_in' : 2 * countRepBoth inEps + 3 * countRepExtraA inEps + 3 * countRepExtraB inEps +
      (remA + remB) = rEnd + 1 - (2 * m + 1) := hsum_in
  have htr_in := extractRepEpochsAux_trailing_speakers m hist hfol (rEnd + 1 - (2 * m + 1))
    rEnd (2 * m + 1) none le_rfl (by clear * - ; omega) (by clear * - hr2m; omega)
    (by clear * - hrEnd hm5; omega)
    (fun k hk1 hk2 sA sB => halign2m k (by clear * - hk1 hrEnd hm5; omega) hk2 sA sB)
  have hpart_all := extractRepEpochsAux_partition_from m hist hfol (5 * m + 1 - (2 * m + 1))
    (5 * m) (2 * m + 1) none (by clear * - hm5; omega) le_rfl
    (by clear * - ; omega) (by clear * - ; omega)
    (fun k hk1 hk2 sA sB => halign2m k (by clear * - hk1 hm5; omega) hk2 sA sB)
  rcases hpart_all with ⟨hpw_all, _, _, _, _, _, hsum_all, hrb_all, hra_all, _, htil_all, heps_all⟩
  have hrb_all' : remB_all ≤ remA_all := hrb_all
  have hra_all' : remA_all ≤ 1 := hra_all
  have hsum_all' : 2 * countRepBoth allEps + 3 * countRepExtraA allEps + 3 * countRepExtraB allEps +
      (remA_all + remB_all) = 5 * m + 1 - (2 * m + 1) := hsum_all
  have htr_all := extractRepEpochsAux_trailing_speakers m hist hfol (5 * m + 1 - (2 * m + 1))
    (5 * m) (2 * m + 1) none le_rfl (by clear * - ; omega) (by clear * - ; omega)
    (by clear * - hm5; omega)
    (fun k hk1 hk2 sA sB => halign2m k (by clear * - hk1 hm5; omega) hk2 sA sB)
  have happ_split := extractRepEpochsAux_prefix_append m hist (rEnd + 1 - (2 * m + 1))
    rEnd (5 * m) (2 * m + 1) none hrEnd le_rfl (by clear * - hr2m; omega)
  rcases happ_split with ⟨heps_app, _, _, hrem_all⟩
  have heps_app'' : allEps = inEps ++ outEps := heps_app
  have hjOut_ge : 2 * m + 1 ≤ jOut := by
    dsimp only [jOut]
    clear * - hsum_in' hr2m; omega
  have hjOut_pos : 1 ≤ jOut := by clear * - hjOut_ge; omega
  have hjOut_le : jOut ≤ 5 * m + 1 := by dsimp only [jOut]; clear * - hrEnd; omega
  have hst_out := extractRepEpochsAux_struct m hist (5 * m + 1 - jOut) (5 * m) jOut pTail
    le_rfl hjOut_pos
  have htil_out : RepEpochTiling jOut pTail outEps (5 * m + 1 - remA_all - remB_all) pAll := by
    have ht := hst_out.2.2.2.2.2.2 hjOut_le
    have hrA' : remA_all = outRes.2.2.2.1 := congrArg (fun x => x.1) hrem_all
    have hrB' : remB_all = outRes.2.2.2.2.1 := congrArg (fun x => x.2.1) hrem_all
    have hp' : pAll = outRes.2.2.2.2.2 := congrArg (fun x => x.2.2) hrem_all
    rw [hrA', hrB', hp']
    exact ht
  have hpw_out : outEps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) := by
    change allEps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) at hpw_all
    rw [heps_app''] at hpw_all
    exact pairwise_append_right hpw_all
  have hspec_in : ∀ ep ∈ inEps, RepEpochStepSpec m hist ep := fun ep hep => (heps_in ep hep).2.2
  have hspec_all : ∀ ep ∈ allEps, RepEpochStepSpec m hist ep := fun ep hep => (heps_all ep hep).2.2
  have hspec_out : ∀ ep ∈ outEps, RepEpochStepSpec m hist ep := fun ep hep =>
    hspec_all ep (by rw [heps_app'']; exact List.mem_append_right inEps hep)
  have hbd_in : ∀ ep ∈ inEps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ rEnd := fun ep hep =>
    ⟨(heps_in ep hep).1, (heps_in ep hep).2.1⟩
  have hbd_all : ∀ ep ∈ allEps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ 5 * m := fun ep hep =>
    ⟨(heps_all ep hep).1, (heps_all ep hep).2.1⟩
  have hbd_out : ∀ ep ∈ outEps, jOut ≤ ep.startRound ∧ ep.endRound ≤ 5 * m := by
    have hmb := repEpochTiling_mem_bounds htil_out (fun ep hep => by
      have h1 := (hspec_out ep hep).1; clear * - h1; omega)
    intro ep hep
    have h2 := (hmb.2 ep hep).2
    exact ⟨(hmb.2 ep hep).1, by clear * - h2; omega⟩
  let S : Party := if u0 ≤ v0 then .alice else .bob
  let isAlice : Bool := decide (u0 ≤ v0)
  let strad : Bool := !decide (remA = 0 ∧ remB = 0)
  have hstrad_iff : strad = false ↔ remA = 0 ∧ remB = 0 := by simp [strad]
  have hrEnd_S : speakerAt? hist rEnd = some S ∧ uncOf π₀ x y hist S rEnd = true := by
    by_cases huv : u0 ≤ v0
    · have hS : S = .alice := by dsimp only [S]; simp [huv]
      have hr : rEnd = u0 := Nat.min_eq_left huv
      rcases hsp_A.2.2.1 with h0 | ⟨_, huc, hsp⟩
      · exfalso; clear * - hr hr2m h0; omega
      · rw [hS, hr]; exact ⟨hsp, huc⟩
    · have hS : S = .bob := by dsimp only [S]; simp [huv]
      have hr : rEnd = v0 := Nat.min_eq_right (by clear * - huv; omega)
      rcases hsp_B.2.2.1 with h0 | ⟨_, huc, hsp⟩
      · exfalso; clear * - hr hr2m h0; omega
      · rw [hS, hr]; exact ⟨hsp, huc⟩
  let strad_fb := countEpP outEps (fun ep => decide (ep.startRound ≤ rEnd) &&
    epIsSkipMain S ep && !epRawOf S ep && !uncOf π₀ x y hist S (ep.startRound - 1))
  let L := π₀.len
  let uA1 := countPredUp uncA (2 * m)
  let cA1 := countPredUp corA (2 * m)
  let uB1 := countPredUp uncB (2 * m)
  let cB1 := countPredUp corB (2 * m)
  let uA_in := countPredBetween uncA (2 * m) rEnd
  let cA_in := countPredBetween corA (2 * m) rEnd
  let uB_in := countPredBetween uncB (2 * m) rEnd
  let cB_in := countPredBetween corB (2 * m) rEnd
  let uA_out := countPredBetween uncA rEnd (5 * m)
  let cA_out := countPredBetween corA rEnd (5 * m)
  let uB_out := countPredBetween uncB rEnd (5 * m)
  let cB_out := countPredBetween corB rEnd (5 * m)
  let P_S := parseChain S hist (bestPrefixIndex S hist)
  let d_out := (P_S.filter (fun q => decide (rEnd < q))).length
  let d_out_leM := (P_S.filter (fun q =>
    decide (rEnd < q ∧ (parseChain S hist q).length ≤ m))).length
  let bothTT := countEpP inEps epIsBothTT
  let bothFF := countEpP inEps epIsBothFF
  let exA := countEpP inEps (epIsExParty .alice)
  let exB := countEpP inEps (epIsExParty .bob)
  let TT_all := countEpP allEps epIsBothTT
  let FF_all := countEpP allEps epIsBothFF
  let exA_all := countEpP allEps (epIsExParty .alice)
  let exB_all := countEpP allEps (epIsExParty .bob)
  let inStA := repPartyCounts π₀ x y hist .alice inEps
  let inStB := repPartyCounts π₀ x y hist .bob inEps
  let allStA := repPartyCounts π₀ x y hist .alice allEps
  let allStB := repPartyCounts π₀ x y hist .bob allEps
  let cA_rA := inStA.c_1 + inStA.c_fb_c + inStA.c_fb_u + inStA.c_ns_ff + inStA.e_cu + inStA.e_cc
  let cB_rB := inStB.c_1 + inStB.c_fb_c + inStB.c_fb_u + inStB.c_ns_ff + inStB.e_cu + inStB.e_cc
  let cA_notA2 := countEpP inEps (fun ep => !uncA ep.startRound) +
    (if remA = 1 ∧ !uncA (rEnd - if remB = 1 then 1 else 0) then 1 else 0)
  have hmA : uA1 + cA1 = m := by
    have h := countPredUp_unc_add_cor π₀ x y hist .alice (by clear * - hm2; omega : 2 * m ≤ hist.length)
    dsimp only [uA1, cA1, uncA, corA]
    clear * - h hcA2m; omega
  have hmB : uB1 + cB1 = m := by
    have h := countPredUp_unc_add_cor π₀ x y hist .bob (by clear * - hm2; omega : 2 * m ≤ hist.length)
    dsimp only [uB1, cB1, uncB, corB]
    clear * - h hcB2m; omega
  have hbA' : cA1 + cA_in + cA_out + L ≤ m := by
    have h1 := countPredUp_eq_add_between corA (by clear * - hr2m; omega : 2 * m ≤ rEnd)
    have h2 := countPredUp_eq_add_between corA hrEnd
    dsimp only [corA, cA1, cA_in, cA_out, L] at h1 h2 hbA ⊢
    clear * - h1 h2 hbA; omega
  have hbB' : cB1 + cB_in + cB_out + L ≤ m := by
    have h1 := countPredUp_eq_add_between corB (by clear * - hr2m; omega : 2 * m ≤ rEnd)
    have h2 := countPredUp_eq_add_between corB hrEnd
    dsimp only [corB, cB1, cB_in, cB_out, L] at h1 h2 hbB ⊢
    clear * - h1 h2 hbB; omega
  have h2m_pot := repPrefix_2m_potentials π₀ x y m hist hn hfol hm2 (2 * m) le_rfl
    (lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by clear * - hr2m; omega)) hk_lt)
  have hPhi2m := phiBonus_to_L_ineq _ (lt_of_le_of_lt
    (impliedTranscript_length_mono π₀ x y hist (by clear * - hr2m; omega)) hk_lt) h2m_pot.2.2.1
  have hPhiD2m := phiBonus_to_L_ineq _ (lt_of_le_of_lt
    (impliedTranscript_length_mono π₀ x y hist (by clear * - hr2m; omega)) hk_lt)
    (h2m_pot.2.2.2.1 (by clear * - hr2m; omega)).1
  have hpot_suf := repEpoch_potentials π₀ x y m hist hn hfol hm2 rEnd
    (by clear * - hr2m; omega) (by clear * - hrEnd hm5; omega) hk_lt
  rcases hpot_suf with ⟨hphi_B, hphi_A_tr, hphi_A_nt, hkg_A, hkg_B⟩
  have hphi_B' : 2 * (uB1 + (countEpP inEps (fun ep =>
        if epIsExParty .bob ep then uncB ep.endRound else uncB (ep.startRound + 1)) +
        (if remB = 1 ∧ uncB rEnd then 1 else 0))) +
      phiBonus (impliedTranscript π₀ x y hist rEnd).length (lastPartyUnc π₀ x y hist .bob rEnd) ≤
      2 * (cA1 + cA_notA2) + (impliedTranscript π₀ x y hist rEnd).length := hphi_B
  have hphi_A_tr' : remA = 1 ∧ remB = 0 →
      2 * (uA1 + (countEpP inEps (fun ep => uncA ep.startRound) +
          (if remA = 1 ∧ remB = 1 ∧ uncA (rEnd - 1) then 1 else 0))) +
        phiBonus (impliedTranscript π₀ x y hist (rEnd - 1)).length
          (lastPartyUnc π₀ x y hist .bob (rEnd - 1)) ≤
        2 * (cB1 + cB_in) + (impliedTranscript π₀ x y hist (rEnd - 1)).length ∧
      2 * (uA1 + (countEpP inEps (fun ep => uncA ep.startRound) +
          (if remA = 1 ∧ remB = 1 ∧ uncA (rEnd - 1) then 1 else 0)) +
          (if remA = 1 ∧ remB = 0 ∧ uncA rEnd then 1 else 0)) ≤
        2 * (cB1 + cB_in) + (impliedTranscript π₀ x y hist rEnd).length + 1 := hphi_A_tr
  have hphi_A_nt' : ¬ (remA = 1 ∧ remB = 0) →
      2 * (uA1 + (countEpP inEps (fun ep => uncA ep.startRound) +
          (if remA = 1 ∧ remB = 1 ∧ uncA (rEnd - 1) then 1 else 0))) +
        phiBonus (impliedTranscript π₀ x y hist rEnd).length (lastPartyUnc π₀ x y hist .bob rEnd) ≤
        2 * (cB1 + cB_in) + (impliedTranscript π₀ x y hist rEnd).length := hphi_A_nt
  have hkg_A' : uA1 + countEpP inEps (fun ep => epIsExParty .alice ep &&
        (uncA ep.startRound || uncA ep.endRound)) +
      countEpP inEps (fun ep => epIsExParty .bob ep &&
        (uncB (ep.startRound + 1) || uncB ep.endRound)) +
      kGlobBonus (impliedTranscript π₀ x y hist rEnd).length (lastPartyUnc π₀ x y hist .bob rEnd) ≤
      cB1 + cB_in + cA_in + (impliedTranscript π₀ x y hist rEnd).length := hkg_A
  have hkg_B' : uB1 + countEpP inEps (fun ep => epIsExParty .alice ep &&
        (uncA ep.startRound || uncA ep.endRound)) +
      countEpP inEps (fun ep => epIsExParty .bob ep &&
        (uncB (ep.startRound + 1) || uncB ep.endRound)) +
      kGlobBonus (impliedTranscript π₀ x y hist rEnd).length (lastPartyUnc π₀ x y hist .bob rEnd) ≤
      cA1 + cA_in + cB_in + (impliedTranscript π₀ x y hist rEnd).length := hkg_B
  have hpredA_in := repPartyCounts_predBetween_eq π₀ x y m hist .alice rEnd remA remB pTail
    (by clear * - hr2m; omega) hrb_in hra_in inEps htil_in hspec_in htr_in.1 htr_in.2
  have hpredB_in := repPartyCounts_predBetween_eq π₀ x y m hist .bob rEnd remA remB pTail
    (by clear * - hr2m; omega) hrb_in hra_in inEps htil_in hspec_in htr_in.1 htr_in.2
  have hpredA_all := repPartyCounts_predBetween_eq π₀ x y m hist .alice (5 * m) remA_all remB_all
    pAll (by clear * -; omega) hrb_all hra_all allEps htil_all hspec_all htr_all.1 htr_all.2
  have hpredB_all := repPartyCounts_predBetween_eq π₀ x y m hist .bob (5 * m) remA_all remB_all
    pAll (by clear * -; omega) hrb_all hra_all allEps htil_all hspec_all htr_all.1 htr_all.2
  have hcBrB_in : cB_in = cB_rB + inStB.e_uc + inStB.e_cc := by
    have htr0 : (if (if Party.bob = .alice then remA else remB) = 1 ∧
        !uncOf π₀ x y hist .bob (rEnd - if Party.bob = .alice ∧ remB = 1 then 1 else 0)
        then 1 else 0) = 0 := by
      by_cases hb1 : remB = 1
      · have ha1 : remA = 1 := by clear * - hb1 hrb_in' hra_in'; omega
        have hspB_r := (htr_in.2 ha1 hb1).2
        have hS_b : S = .bob := Option.some.inj (hrEnd_S.1.symm.trans hspB_r)
        have huncB_r : uncOf π₀ x y hist .bob rEnd = true := by rw [← hS_b]; exact hrEnd_S.2
        simp [hb1, huncB_r]
      · simp [hb1]
    have hcb := hpredB_in.2.1
    dsimp only [cB_in, corB, cB_rB, inStB] at hcb htr0 ⊢
    rw [htr0, Nat.add_zero] at hcb
    clear * - hcb; omega
  have hcAna2_in : cA_in = cA_notA2 + inStA.e_uc + inStA.e_cc := by
    have hca := hpredA_in.2.1
    have hca_r := hpredA_in.2.2.1
    have hpr_A : ∀ ep, epPrimaryRound .alice ep = ep.startRound := fun _ => rfl
    simp only [hpr_A] at hca_r
    simp only [↓reduceIte, Bool.true_and, true_and] at hca
    dsimp only [cA_in, corA, cA_notA2, uncA, inStA] at hca hca_r ⊢
    clear * - hca hca_r; omega
  have hcAna2_disj : ((isAlice = true ∨ strad = false) → cA_notA2 = cA_rA) ∧
      (isAlice = false → strad = true → cA_notA2 ≤ cA_rA + 1 ∧ cA_rA ≤ cA_notA2) := by
    have hca_r := hpredA_in.2.2.1
    have hpr_A : ∀ ep, epPrimaryRound .alice ep = ep.startRound := fun _ => rfl
    simp only [hpr_A] at hca_r
    dsimp only [cA_notA2, cA_rA, inStA, uncA] at hca_r ⊢
    refine ⟨fun h => ?_, fun _ _ => by split_ifs <;> (clear * - hca_r; omega)⟩
    rcases h with hA | hS0
    · have huv : u0 ≤ v0 := by simpa [isAlice] using hA
      have hSa : S = .alice := by dsimp only [S]; simp [huv]
      have huA : uncOf π₀ x y hist .alice rEnd = true := by rw [← hSa]; exact hrEnd_S.2
      by_cases ha1 : remA = 1
      · by_cases hb1 : remB = 1
        · exfalso; have hspB := (htr_in.2 ha1 hb1).2
          rw [hrEnd_S.1, hSa] at hspB; cases hspB
        · have hb0 : remB = 0 := by clear * - hb1 hrb_in' ha1; omega
          simp [ha1, hb0, huA, hca_r]
      · simp [ha1, hca_r]
    · obtain ⟨ha0, _⟩ := hstrad_iff.mp hS0
      simp [ha0, hca_r]
  have h_in_ep := case2b_rep_in_ep_eqs π₀ x y m hist rEnd remA remB pTail inEps
    hr2m hrb_in' hra_in' htil_in hspec_in htr_in
  have huB_ep_eq : countPredBetween uncB (2 * m) rEnd =
      (countEpP inEps (fun ep => if epIsExParty .bob ep then uncB ep.endRound
        else uncB (ep.startRound + 1)) + (if remB = 1 ∧ uncB rEnd then 1 else 0)) +
      inStB.e_uu + inStB.e_uc := h_in_ep.1
  have huA_ep_eq : uA_in =
      (countEpP inEps (fun ep => uncA ep.startRound) +
        (if remA = 1 ∧ remB = 1 ∧ uncA (rEnd - 1) then 1 else 0)) +
      (if remA = 1 ∧ remB = 0 ∧ uncA rEnd then 1 else 0) +
      inStA.e_uu + inStA.e_cu := h_in_ep.2
  have hPhi : (L % 2 = 0 → 2 * uB1 + 2 * uB_in + 2 ≤ 2 * inStB.e_uu + 2 * inStB.e_uc +
        2 * cA1 + 2 * cA_notA2 + L) ∧
      (L % 2 = 1 → 2 * uB1 + 2 * uB_in + 1 ≤ 2 * inStB.e_uu + 2 * inStB.e_uc + 2 * cA1 +
        2 * cA_notA2 + L) := by
    have hp := phiBonus_to_L_ineq _ hk_lt (show 2 * (uB1 + uB_in - (inStB.e_uu + inStB.e_uc)) +
        phiBonus (impliedTranscript π₀ x y hist rEnd).length (lastPartyUnc π₀ x y hist .bob rEnd) ≤
        2 * (cA1 + cA_notA2) + (impliedTranscript π₀ x y hist rEnd).length by
      clear * - hphi_B' huB_ep_eq; omega)
    dsimp only [L]
    exact ⟨fun h => by have hp1 := hp.1 h; clear * - hp1; omega,
      fun h => by have hp2 := hp.2 h; clear * - hp2; omega⟩
  have hstrad_disj : (strad = false ∧ remA = 0 ∧ remB = 0 ∧ strad_fb = 0) ∨
      (isAlice = true ∧ strad = true ∧ remA = 1 ∧ remB = 0 ∧ strad_fb ≤ 1 ∧
        strad_fb ≤ inStA.e_uc + inStA.e_cc) ∨
      (isAlice = false ∧ strad = true ∧ remA = 1 ∧ remB = 1 ∧ strad_fb ≤ 1 ∧
        strad_fb ≤ inStB.e_uc + inStB.e_cc) :=
    case2b_rep_strad_disj π₀ x y m hist hm5 u0 v0 remA remB remA_all remB_all pTail pAll
      inEps allEps outEps hrb_in' hra_in' heps_app'' htil_all heps_all htil_out hpw_out
      hbd_out hspec_out htr_in hrEnd_S
  have hphi_skA := case2b_rep_phiD_and_skA π₀ x y hist m rEnd remA remB uA1 cB1 uA_in cB_in strad_fb
    inEps isAlice strad hL hk_lt hphi_A_tr' hphi_A_nt' hrb_in' hstrad_disj huA_ep_eq hpredA_in.1
  have hPhiD_disj : ((isAlice = false ∨ strad = false) →
        (L % 2 = 0 → 2 * uA1 + 2 * uA_in + 2 ≤ 2 * inStA.e_uu + 2 * inStA.e_cu + 2 * cB1 +
          2 * cB_in + L) ∧
        (L % 2 = 1 → 2 * uA1 + 2 * uA_in + 1 ≤ 2 * inStA.e_uu + 2 * inStA.e_cu + 2 * cB1 +
          2 * cB_in + L)) ∧
      (isAlice = true → strad = true →
        (2 ≤ L ∧ 2 * uA1 + 2 * uA_in ≤ 2 * inStA.e_uu + 2 * inStA.e_cu + 2 * cB1 + 2 * cB_in + L) ∨
        (L = 1 ∧ uA1 + uA_in ≤ inStA.e_uu + inStA.e_cu + cB1 + cB_in)) := hphi_skA.1
  have hk_globA : uA1 + inStA.e_uu + inStA.e_uc + inStA.e_cu +
      inStB.e_uu + inStB.e_uc + inStB.e_cu + 1 ≤ cB1 + cB_in + cA_in + L := by
    have h1 := hpredA_in.2.2.2
    have h2 := hpredB_in.2.2.2
    have hprA : ∀ ep, epPrimaryRound .alice ep = ep.startRound := fun _ => rfl
    have hprB : ∀ ep, epPrimaryRound .bob ep = ep.startRound + 1 := fun _ => rfl
    simp only [hprA] at h1
    simp only [hprB] at h2
    dsimp only [uncA, uncB, inStA, inStB, L] at hkg_A' h1 h2 ⊢
    clear * - hkg_A' h1 h2 hk_lt; omega
  have hk_globB : uB1 + inStA.e_uu + inStA.e_uc + inStA.e_cu +
      inStB.e_uu + inStB.e_uc + inStB.e_cu + 1 ≤ cA1 + cA_in + cB_in + L := by
    have h1 := hpredA_in.2.2.2
    have h2 := hpredB_in.2.2.2
    have hprA : ∀ ep, epPrimaryRound .alice ep = ep.startRound := fun _ => rfl
    have hprB : ∀ ep, epPrimaryRound .bob ep = ep.startRound + 1 := fun _ => rfl
    simp only [hprA] at h1
    simp only [hprB] at h2
    dsimp only [uncA, uncB, inStA, inStB, L] at hkg_B' h1 h2 ⊢
    clear * - hkg_B' h1 h2 hk_lt; omega
  have hL1_eA : L = 1 → inStA.e_uu + inStA.e_cu ≤ cB_in :=
    case2b_rep_L1_eA π₀ x y m hist hn hm5 hfol hm2 rEnd hr2m hrEnd hL hk_lt
  have hskA_uu : (L % 2 = 0 → 2 * uA1 + 2 * inStA.m_1 + 2 * inStA.u_fb_u +
        2 * inStA.u_fb_c + 2 * inStA.e_uu + 2 ≤ 2 * cB1 + 2 * cB_in + L) ∧
      (L % 2 = 1 → 2 * uA1 + 2 * inStA.m_1 + 2 * inStA.u_fb_u +
        2 * inStA.u_fb_c + 2 * inStA.e_uu + 1 ≤ 2 * cB1 + 2 * cB_in + L) := hphi_skA.2
  have hskB_uu : (L % 2 = 0 → 2 * uB1 + 2 * inStB.m_1 + 2 * inStB.u_fb_u +
        2 * inStB.u_fb_c + 2 * inStB.e_uu + 2 ≤ 2 * cA1 + 2 * cA_in + L) ∧
      (L % 2 = 1 → 2 * uB1 + 2 * inStB.m_1 + 2 * inStB.u_fb_u +
        2 * inStB.u_fb_c + 2 * inStB.e_uu + 1 ≤ 2 * cA1 + 2 * cA_in + L) := by
    have hp := phiBonus_to_L_ineq _ hk_lt hphi_B'
    have hb1_eq := hpredB_in.1
    have hsub : inStB.m_1 + inStB.u_fb_u + inStB.u_fb_c + inStB.e_uu ≤
        countEpP inEps (fun ep => if epIsExParty .bob ep then uncB ep.endRound
          else uncB (ep.startRound + 1)) + (if remB = 1 ∧ uncB rEnd then 1 else 0) := by
      have ht : (if (if Party.bob = .alice then remA else remB) = 1 ∧
          uncB (rEnd - if Party.bob = .alice ∧ remB = 1 then 1 else 0) then 1 else 0) =
          (if remB = 1 ∧ uncB rEnd then 1 else 0) := by simp
      dsimp only [inStB, uncB] at huB_ep_eq hb1_eq ⊢
      clear * - huB_ep_eq hb1_eq ht; omega
    dsimp only [L]
    exact ⟨fun h => by have hp1 := hp.1 h; clear * - hp1 hsub hcAna2_in; omega,
      fun h => by have hp2 := hp.2 h; clear * - hp2 hsub hcAna2_in; omega⟩
  have hsumA_in := repPartyCounts_sums π₀ x y hist .alice inEps
  have hsumB_in := repPartyCounts_sums π₀ x y hist .bob inEps
  have hsumA_all := repPartyCounts_sums π₀ x y hist .alice allEps
  have hsumB_all := repPartyCounts_sums π₀ x y hist .bob allEps
  have hsymA : Party.alice.other = Party.bob := rfl
  have hsymB : Party.bob.other = Party.alice := rfl
  have hrcA_in : uA_in + cA_in = bothTT + bothFF + 2 * exA + exB + remA := by
    have htr : (if (if Party.alice = .alice then remA else remB) = 1 ∧
          uncA (rEnd - if Party.alice = .alice ∧ remB = 1 then 1 else 0) then 1 else 0) +
        (if (if Party.alice = .alice then remA else remB) = 1 ∧
          !uncA (rEnd - if Party.alice = .alice ∧ remB = 1 then 1 else 0) then 1 else 0) = remA := by
      by_cases ha1 : remA = 1
      · cases uncA (rEnd - if Party.alice = .alice ∧ remB = 1 then 1 else 0) <;> simp [ha1]
      · have hr0 : remA = 0 := by clear * - ha1 hra_in'; omega
        simp [hr0]
    have h1 := hpredA_in.1
    have h2 := hpredA_in.2.1
    rw [hsymA] at hsumA_in
    dsimp only [uA_in, cA_in, uncA, corA, bothTT, bothFF, exA, exB, inStA] at h1 h2 hsumA_in htr ⊢
    clear * - h1 h2 hsumA_in htr; omega
  have hrcB_in : uB_in + cB_in = bothTT + bothFF + exA + 2 * exB + remB := by
    have htr : (if (if Party.bob = .alice then remA else remB) = 1 ∧
          uncB (rEnd - if Party.bob = .alice ∧ remB = 1 then 1 else 0) then 1 else 0) +
        (if (if Party.bob = .alice then remA else remB) = 1 ∧
          !uncB (rEnd - if Party.bob = .alice ∧ remB = 1 then 1 else 0) then 1 else 0) = remB := by
      by_cases hb1 : remB = 1
      · cases uncB (rEnd - if Party.bob = .alice ∧ remB = 1 then 1 else 0) <;> simp [hb1]
      · have hr0 : remB = 0 := by clear * - hb1 hrb_in' hra_in'; omega
        simp [hr0]
    have h1 := hpredB_in.1
    have h2 := hpredB_in.2.1
    rw [hsymB] at hsumB_in
    dsimp only [uB_in, cB_in, uncB, corB, bothTT, bothFF, exA, exB, inStB] at h1 h2 hsumB_in htr ⊢
    clear * - h1 h2 hsumB_in htr; omega
  let n_out := 5 * m - rEnd
  have hw_tot : n_out + 2 * bothTT + 2 * bothFF + 3 * exA + 3 * exB + remA + remB = 3 * m := by
    have h1 := countRepBoth_eq_tt_add_ff inEps
    have h2 := countRepExtra_eq_countEpP .alice inEps
    have h3 := countRepExtra_eq_countEpP .bob inEps
    simp only [↓reduceIte, reduceCtorEq] at h2 h3
    dsimp only [n_out, bothTT, bothFF, exA, exB] at h1 h2 h3 ⊢
    clear * - hsum_in' h1 h2 h3 hr2m hrEnd; omega
  have hw_gt2m : 1 ≤ 2 * bothTT + 2 * bothFF + 3 * exA + 3 * exB + remA + remB := by
    clear * - hw_tot hr2m hrEnd; omega
  have hep_all : 2 * TT_all + 2 * FF_all + 3 * exA_all + 3 * exB_all +
      remA_all + remB_all = 3 * m := by
    have h1 := countRepBoth_eq_tt_add_ff allEps
    have h2 := countRepExtra_eq_countEpP .alice allEps
    have h3 := countRepExtra_eq_countEpP .bob allEps
    simp only [↓reduceIte, reduceCtorEq] at h2 h3
    dsimp only [TT_all, FF_all, exA_all, exB_all] at h1 h2 h3 ⊢
    clear * - hsum_all' h1 h2 h3; omega
  have hsp_uA := countPredBetween_split uncA (by clear * - hr2m; omega : 2 * m ≤ rEnd) hrEnd
  have hsp_cA := countPredBetween_split corA (by clear * - hr2m; omega : 2 * m ≤ rEnd) hrEnd
  have hsp_uB := countPredBetween_split uncB (by clear * - hr2m; omega : 2 * m ≤ rEnd) hrEnd
  have hsp_cB := countPredBetween_split corB (by clear * - hr2m; omega : 2 * m ≤ rEnd) hrEnd
  have hrcA_all : uA_in + cA_in + uA_out + cA_out =
      TT_all + FF_all + 2 * exA_all + exB_all + remA_all := by
    have htr : (if (if Party.alice = .alice then remA_all else remB_all) = 1 ∧
          uncA (5 * m - if Party.alice = .alice ∧ remB_all = 1 then 1 else 0) then 1 else 0) +
        (if (if Party.alice = .alice then remA_all else remB_all) = 1 ∧
          !uncA (5 * m - if Party.alice = .alice ∧ remB_all = 1 then 1 else 0) then 1 else 0) =
        remA_all := by
      by_cases ha1 : remA_all = 1
      · cases uncA (5 * m - if Party.alice = .alice ∧ remB_all = 1 then 1 else 0) <;> simp [ha1]
      · have hr0 : remA_all = 0 := by clear * - ha1 hra_all'; omega
        simp [hr0]
    have h1 := hpredA_all.1
    have h2 := hpredA_all.2.1
    rw [hsymA] at hsumA_all
    dsimp only [uA_in, cA_in, uA_out, cA_out, uncA, corA, TT_all, FF_all, exA_all, exB_all,
      allStA] at hsp_uA hsp_cA h1 h2 hsumA_all htr ⊢
    clear * - hsp_uA hsp_cA h1 h2 hsumA_all htr; omega
  have hrcB_all : uB_in + cB_in + uB_out + cB_out =
      TT_all + FF_all + exA_all + 2 * exB_all + remB_all := by
    have htr : (if (if Party.bob = .alice then remA_all else remB_all) = 1 ∧
          uncB (5 * m - if Party.bob = .alice ∧ remB_all = 1 then 1 else 0) then 1 else 0) +
        (if (if Party.bob = .alice then remA_all else remB_all) = 1 ∧
          !uncB (5 * m - if Party.bob = .alice ∧ remB_all = 1 then 1 else 0) then 1 else 0) =
        remB_all := by
      by_cases hb1 : remB_all = 1
      · cases uncB (5 * m - if Party.bob = .alice ∧ remB_all = 1 then 1 else 0) <;> simp [hb1]
      · have hr0 : remB_all = 0 := by clear * - hb1 hrb_all' hra_all'; omega
        simp [hr0]
    have h1 := hpredB_all.1
    have h2 := hpredB_all.2.1
    rw [hsymB] at hsumB_all
    dsimp only [uB_in, cB_in, uB_out, cB_out, uncB, corB, TT_all, FF_all, exA_all, exB_all,
      allStB] at hsp_uB hsp_cB h1 h2 hsumB_all htr ⊢
    clear * - hsp_uB hsp_cB h1 h2 hsumB_all htr; omega
  have hm_sub : bothTT ≤ TT_all ∧ bothFF ≤ FF_all ∧ exA ≤ exA_all ∧ exB ≤ exB_all := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [bothTT, TT_all]; rw [heps_app'', countEpP_append]; clear * - ; omega
    · dsimp only [bothFF, FF_all]; rw [heps_app'', countEpP_append]; clear * - ; omega
    · dsimp only [exA, exA_all]; rw [heps_app'', countEpP_append]; clear * - ; omega
    · dsimp only [exB, exB_all]; rw [heps_app'', countEpP_append]; clear * - ; omega
  have hP_sub_S : ∀ r ∈ P_S, 0 < r ∧ r ≤ 5 * m := fun r hr => by
    by_cases huv : u0 ≤ v0
    · have hS : S = .alice := by dsimp only [S]; simp [huv]
      have hr' : r ∈ P_A := by dsimp only [P_S] at hr; rw [hS] at hr; exact hr
      have h1 := parseFrom_subset_le .alice hist (prevSameParty hist .alice (bestPrefixIndex .alice hist)) r hr'
      have hp := prevSameParty_lt hist .alice (bestPrefixIndex .alice hist)
      exact ⟨h1.1, by clear * - h1 hp hm5 hsp_A; omega⟩
    · have hS : S = .bob := by dsimp only [S]; simp [huv]
      have hr' : r ∈ P_B := by dsimp only [P_S] at hr; rw [hS] at hr; exact hr
      have h1 := parseFrom_subset_le .bob hist (prevSameParty hist .bob (bestPrefixIndex .bob hist)) r hr'
      have hp := prevSameParty_lt hist .bob (bestPrefixIndex .bob hist)
      exact ⟨h1.1, by clear * - h1 hp hm5 hsp_B; omega⟩
  have hP_pw_S : P_S.Pairwise (· > ·) := parseFrom_strictly_decreasing S hist _
  have hv_below_S : ∀ q ≤ rEnd, decide (q ∈ P_S) = uncOf π₀ x y hist S q := fun q hq => by
    by_cases huv : u0 ≤ v0
    · have hS : S = .alice := by dsimp only [S]; simp [huv]
      have hr : rEnd = u0 := Nat.min_eq_left huv
      simp only [P_S, hS]; rw [hr] at hq; exact hsp_A.2.2.2.1 q hq
    · have hS : S = .bob := by dsimp only [S]; simp [huv]
      have hr : rEnd = v0 := Nat.min_eq_right (by clear * - huv; omega)
      simp only [P_S, hS]; rw [hr] at hq; exact hsp_B.2.2.2.1 q hq
  have hP_cor_S : ∀ q ∈ P_S, rEnd < q → corOf π₀ x y hist S q = true := fun q hq hqgt => by
    by_cases huv : u0 ≤ v0
    · have hS : S = .alice := by dsimp only [S]; simp [huv]
      have hr : rEnd = u0 := Nat.min_eq_left huv
      dsimp only [P_S] at hq; rw [hS] at hq ⊢; exact hsp_A.2.2.2.2.1 q hq (hr ▸ hqgt)
    · have hS : S = .bob := by dsimp only [S]; simp [huv]
      have hr : rEnd = v0 := Nat.min_eq_right (by clear * - huv; omega)
      dsimp only [P_S] at hq; rw [hS] at hq ⊢; exact hsp_B.2.2.2.2.1 q hq (hr ▸ hqgt)
  have hP_filter_eq : (P_S.filter (fun q => decide (q ≤ rEnd))).length =
      countPredUp (uncOf π₀ x y hist S) rEnd := by
    refine pairwise_gt_length_eq_countPredUp rEnd (uncOf π₀ x y hist S) _ (hP_pw_S.filter _) ?_ ?_
    · intro q hq; rcases List.mem_filter.mp hq with ⟨hqP, hql⟩
      exact ⟨(hP_sub_S q hqP).1, decide_eq_true_eq.mp hql⟩
    · intro q _ hql; rw [List.mem_filter, decide_eq_true_iff, ← hv_below_S q hql]; simp [hql]
  have hP_split : P_S.length = (P_S.filter (fun q => decide (q ≤ rEnd))).length + d_out :=
    filter_split_le_lt rEnd P_S
  have hpS_u : (isAlice = true → uA_out ≤ d_out) ∧ (isAlice = false → uB_out ≤ d_out) := by
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · have huv : u0 ≤ v0 := by simpa [isAlice] using hA
      have hS : S = .alice := by dsimp only [S]; simp [huv]
      have hu5 : countPredUp uncA (5 * m) ≤ P_S.length := by
        dsimp only [P_S]; rw [hS]; exact hm5 ▸ hsp_A.2.2.2.2.2.2.1
      have hu_eq : countPredUp (uncOf π₀ x y hist S) rEnd = uA1 + uA_in := by
        rw [hS]; exact countPredUp_eq_add_between uncA (by clear * - hr2m; omega : 2 * m ≤ rEnd)
      have hu5_eq : countPredUp uncA (5 * m) = uA1 + uA_in + uA_out := by
        have h1 := countPredUp_eq_add_between uncA (by clear * - hr2m; omega : 2 * m ≤ rEnd)
        have h2 := countPredUp_eq_add_between uncA hrEnd
        dsimp only [uA1, uA_in, uA_out]
        clear * - h1 h2; omega
      dsimp only [uncA, P_S, d_out] at hu5 hu_eq hu5_eq hP_filter_eq hP_split ⊢
      rw [hS] at hu5 hu_eq hP_filter_eq hP_split ⊢
      clear * - hu5 hu_eq hu5_eq hP_filter_eq hP_split; omega
    · have huv : ¬ u0 ≤ v0 := fun h => by simp [isAlice, h] at hB
      have hS : S = .bob := by dsimp only [S]; simp [huv]
      have hu5 : countPredUp uncB (5 * m) ≤ P_S.length := by
        dsimp only [P_S]; rw [hS]; exact hm5 ▸ hsp_B.2.2.2.2.2.2.1
      have hu_eq : countPredUp (uncOf π₀ x y hist S) rEnd = uB1 + uB_in := by
        rw [hS]; exact countPredUp_eq_add_between uncB (by clear * - hr2m; omega : 2 * m ≤ rEnd)
      have hu5_eq : countPredUp uncB (5 * m) = uB1 + uB_in + uB_out := by
        have h1 := countPredUp_eq_add_between uncB (by clear * - hr2m; omega : 2 * m ≤ rEnd)
        have h2 := countPredUp_eq_add_between uncB hrEnd
        dsimp only [uB1, uB_in, uB_out]
        clear * - h1 h2; omega
      dsimp only [uncB, P_S, d_out] at hu5 hu_eq hu5_eq hP_filter_eq hP_split ⊢
      rw [hS] at hu5 hu_eq hP_filter_eq hP_split ⊢
      clear * - hu5 hu_eq hu5_eq hP_filter_eq hP_split; omega
  have hpS_d : (isAlice = true → d_out ≤ cA_out) ∧ (isAlice = false → d_out ≤ cB_out) := by
    have hrev_pw : (P_S.filter (fun q => decide (rEnd < q))).reverse.Pairwise (· < ·) := by
      rw [List.pairwise_reverse]; exact hP_pw_S.filter _
    have hl := pairwise_lt_length_le_countPredBetween (corOf π₀ x y hist S) hrEnd
      (P_S.filter (fun q => decide (rEnd < q))).reverse hrev_pw (fun q hq => by
        rw [List.mem_reverse] at hq
        rcases List.mem_filter.mp hq with ⟨hqP, hqb⟩
        exact ⟨decide_eq_true_eq.mp hqb, (hP_sub_S q hqP).2, hP_cor_S q hqP (decide_eq_true_eq.mp hqb)⟩)
    simp only [List.length_reverse] at hl
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · have huv : u0 ≤ v0 := by simpa [isAlice] using hA
      have hS : S = .alice := by dsimp only [S]; simp [huv]
      dsimp only [cA_out, d_out]; rwa [hS] at hl
    · have huv : ¬ u0 ≤ v0 := fun h => by simp [isAlice, h] at hB
      have hS : S = .bob := by dsimp only [S]; simp [huv]
      dsimp only [cB_out, d_out]; rwa [hS] at hl
  have hhd := rep_case2b_hd_disj m hist S (uncOf π₀ x y hist S) rEnd P_S rfl hP_pw_S
    hv_below_S hP_filter_eq.symm
  have hd_disj : (isAlice = true → (m + 1 ≤ uA1 + uA_in → d_out_leM = 0) ∧
        (uA1 + uA_in ≤ m → uA1 + uA_in + d_out_leM ≤ m ∧
          (d_out_leM = d_out ∨ uA1 + uA_in + d_out_leM = m))) ∧
      (isAlice = false → (m + 1 ≤ uB1 + uB_in → d_out_leM = 0) ∧
        (uB1 + uB_in ≤ m → uB1 + uB_in + d_out_leM ≤ m ∧
          (d_out_leM = d_out ∨ uB1 + uB_in + d_out_leM = m))) := by
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · have huv : u0 ≤ v0 := by simpa [isAlice] using hA
      have hS : S = .alice := by dsimp only [S]; simp [huv]
      have hu_eq : countPredUp (uncOf π₀ x y hist S) rEnd = uA1 + uA_in := by
        rw [hS]; exact countPredUp_eq_add_between uncA (by clear * - hr2m; omega : 2 * m ≤ rEnd)
      have h2 := hhd.2; rw [hu_eq] at h2; exact h2
    · have huv : ¬ u0 ≤ v0 := fun h => by simp [isAlice, h] at hB
      have hS : S = .bob := by dsimp only [S]; simp [huv]
      have hu_eq : countPredUp (uncOf π₀ x y hist S) rEnd = uB1 + uB_in := by
        rw [hS]; exact countPredUp_eq_add_between uncB (by clear * - hr2m; omega : 2 * m ≤ rEnd)
      have h2 := hhd.2; rw [hu_eq] at h2; exact h2
  have hd2_eff_out : (repPartyCounts π₀ x y hist S outEps).c_1 +
      (repPartyCounts π₀ x y hist S outEps).u_fb_c +
      (repPartyCounts π₀ x y hist S outEps).c_fb_c + d_out ≤
      strad_fb + countPredBetween (corOf π₀ x y hist S) rEnd (5 * m) + d_out_leM :=
    case2b_rep_tail_d2_raw π₀ x y m hist hm5 rEnd remA remB remA_all remB_all pTail pAll
      inEps allEps outEps S hr2m hrEnd hrb_in' hra_in' heps_app'' hpw_out htil_out
      htil_all hbd_out hspec_out heps_all htr_in hrEnd_S hP_sub_S hP_cor_S
  have happA := repPartyCounts_append π₀ x y hist .alice inEps outEps
  have happB := repPartyCounts_append π₀ x y hist .bob inEps outEps
  have heps_app' : inEps ++ outEps = allEps := heps_app.symm
  have hSd2_a : isAlice = true → allStA.c_1 + allStA.u_fb_c + allStA.c_fb_c + d_out ≤
      inStA.c_1 + inStA.u_fb_c + inStA.c_fb_c + cA_out + d_out_leM + strad_fb := fun hA => by
    have huv : u0 ≤ v0 := by simpa [isAlice] using hA
    have hS : S = .alice := by dsimp only [S]; simp [huv]
    rw [heps_app'] at happA
    dsimp only [allStA, inStA, cA_out, corA, d_out, d_out_leM, P_S, strad_fb] at hd2_eff_out ⊢
    rw [hS] at hd2_eff_out ⊢
    clear * - hd2_eff_out happA; omega
  have hSd2_b : isAlice = false → allStB.c_1 + allStB.u_fb_c + allStB.c_fb_c + d_out ≤
      inStB.c_1 + inStB.u_fb_c + inStB.c_fb_c + cB_out + d_out_leM + strad_fb := fun hB => by
    have huv : ¬ u0 ≤ v0 := fun h => by simp [isAlice, h] at hB
    have hS : S = .bob := by dsimp only [S]; simp [huv]
    rw [heps_app'] at happB
    dsimp only [allStB, inStB, cB_out, corB, d_out, d_out_leM, P_S, strad_fb] at hd2_eff_out ⊢
    rw [hS] at hd2_eff_out ⊢
    clear * - hd2_eff_out happB; omega
  have hfbA_in := rep_exParty_unc_end_fb π₀ x y m hist hn inEps (2 * m + 1)
    (rEnd + 1 - remA - remB) none pTail (by clear * - ; omega) hpw_in htil_in .alice (by simp)
    (fun ep hep => ⟨(heps_in ep hep).1,
      by have h2 := (heps_in ep hep).2.1; clear * - h2 hrEnd hm5; omega, (heps_in ep hep).2.2⟩)
  have hfbB_in := rep_exParty_unc_end_fb π₀ x y m hist hn inEps (2 * m + 1)
    (rEnd + 1 - remA - remB) none pTail (by clear * - ; omega) hpw_in htil_in .bob (by simp)
    (fun ep hep => ⟨(heps_in ep hep).1,
      by have h2 := (heps_in ep hep).2.1; clear * - h2 hrEnd hm5; omega, (heps_in ep hep).2.2⟩)
  have hfbA_all := rep_exParty_unc_end_fb π₀ x y m hist hn allEps (2 * m + 1)
    (5 * m + 1 - remA_all - remB_all) none pAll (by clear * - ; omega) hpw_all htil_all
    .alice (by simp)
    (fun ep hep => ⟨(heps_all ep hep).1,
      by have h2 := (heps_all ep hep).2.1; clear * - h2 hm5; omega, (heps_all ep hep).2.2⟩)
  have hfbB_all := rep_exParty_unc_end_fb π₀ x y m hist hn allEps (2 * m + 1)
    (5 * m + 1 - remA_all - remB_all) none pAll (by clear * - ; omega) hpw_all htil_all
    .bob (by simp)
    (fun ep hep => ⟨(heps_all ep hep).1,
      by have h2 := (heps_all ep hep).2.1; clear * - h2 hm5; omega, (heps_all ep hep).2.2⟩)
  have hm1A_in := rep_m1_le_c2m π₀ x y m hist hn .alice hm2 hcA2m inEps
    (rEnd + 1 - remA - remB) pTail hpw_in htil_in
    (fun ep hep => ⟨(heps_in ep hep).1,
      by have h2 := (heps_in ep hep).2.1; clear * - h2 hrEnd hm5; omega, (heps_in ep hep).2.2⟩)
  have hm1B_in := rep_m1_le_c2m π₀ x y m hist hn .bob hm2 hcB2m inEps
    (rEnd + 1 - remA - remB) pTail hpw_in htil_in
    (fun ep hep => ⟨(heps_in ep hep).1,
      by have h2 := (heps_in ep hep).2.1; clear * - h2 hrEnd hm5; omega, (heps_in ep hep).2.2⟩)
  have hm1A_all := rep_m1_le_c2m π₀ x y m hist hn .alice hm2 hcA2m allEps
    (5 * m + 1 - remA_all - remB_all) pAll hpw_all htil_all
    (fun ep hep => ⟨(heps_all ep hep).1,
      by have h2 := (heps_all ep hep).2.1; clear * - h2 hm5; omega, (heps_all ep hep).2.2⟩)
  have hm1B_all := rep_m1_le_c2m π₀ x y m hist hn .bob hm2 hcB2m allEps
    (5 * m + 1 - remA_all - remB_all) pAll hpw_all htil_all
    (fun ep hep => ⟨(heps_all ep hep).1,
      by have h2 := (heps_all ep hep).2.1; clear * - h2 hm5; omega, (heps_all ep hep).2.2⟩)
  have hfnA_in := rep_first_not_raw_impl π₀ x y m hist hn .alice hm2 hcA2m rEnd remA remB pTail
    (by clear * - hr2m; omega) (by clear * - hrEnd hm5; omega) hrb_in hra_in inEps hpw_in
    htil_in heps_in htr_in.1 htr_in.2
  have hfnB_in := rep_first_not_raw_impl π₀ x y m hist hn .bob hm2 hcB2m rEnd remA remB pTail
    (by clear * - hr2m; omega) (by clear * - hrEnd hm5; omega) hrb_in hra_in inEps hpw_in
    htil_in heps_in htr_in.1 htr_in.2
  have hfnA_all := rep_first_not_raw_impl π₀ x y m hist hn .alice hm2 hcA2m (5 * m)
    remA_all remB_all pAll (by clear * - ; omega) (by clear * - hm5; omega) hrb_all hra_all
    allEps hpw_all htil_all heps_all htr_all.1 htr_all.2
  have hfnB_all := rep_first_not_raw_impl π₀ x y m hist hn .bob hm2 hcB2m (5 * m)
    remA_all remB_all pAll (by clear * - ; omega) (by clear * - hm5; omega) hrb_all hra_all
    allEps hpw_all htil_all heps_all htr_all.1 htr_all.2
  have htailA := rep_case2b_tail_fb_bounds π₀ x y m hist hn hm5.symm.le rEnd
    hrEnd .alice jOut (5 * m + 1 - remA_all - remB_all) hjOut_pos pTail pAll inEps outEps
    hpw_out htil_out hbd_out hspec_out
  have htailB := rep_case2b_tail_fb_bounds π₀ x y m hist hn hm5.symm.le rEnd
    hrEnd .bob jOut (5 * m + 1 - remA_all - remB_all) hjOut_pos pTail pAll inEps outEps
    hpw_out htil_out hbd_out hspec_out
  have hefbA := rep_case2b_ex_fb_bounds π₀ x y m hist hn rEnd (by clear * - hrEnd hm5; omega)
    (by clear * - hr2m; omega) .alice inEps (rEnd + 1 - remA - remB) pTail hpw_in htil_in
    hbd_in hspec_in
  have hefbB := rep_case2b_ex_fb_bounds π₀ x y m hist hn rEnd (by clear * - hrEnd hm5; omega)
    (by clear * - hr2m; omega) .bob inEps (rEnd + 1 - remA - remB) pTail hpw_in htil_in
    hbd_in hspec_in
  have hgtA := rep_case2b_gt_eff π₀ x y m hist hn hm5.symm.le rEnd
    (by clear * - hr2m; omega) hrEnd .alice strad remA remB remA_all remB_all pTail pAll inEps
    outEps hrb_in hra_in hstrad_iff hpw_out htil_out hbd_out hspec_out htr_in.1 htr_in.2
  have hgtB := rep_case2b_gt_eff π₀ x y m hist hn hm5.symm.le rEnd
    (by clear * - hr2m; omega) hrEnd .bob strad remA remB remA_all remB_all pTail pAll inEps
    outEps hrb_in hra_in hstrad_iff hpw_out htil_out hbd_out hspec_out htr_in.1 htr_in.2
  have huA_tot_eq : countPredUp (uncOf π₀ x y hist .alice) rEnd = uA1 + uA_in :=
    countPredUp_eq_add_between uncA (by clear * - hr2m; omega : 2 * m ≤ rEnd)
  have huB_tot_eq : countPredUp (uncOf π₀ x y hist .bob) rEnd = uB1 + uB_in :=
    countPredUp_eq_add_between uncB (by clear * - hr2m; omega : 2 * m ≤ rEnd)
  rw [huA_tot_eq] at hefbA hgtA
  rw [huB_tot_eq] at hefbB hgtB
  rw [heps_app'] at htailA htailB hgtA hgtB
  rw [hsymA] at hsumA_in hsumA_all hefbA
  rw [hsymB] at hsumB_in hsumB_all hefbB
  have huA_in_lb : inStA.m_1 + inStA.u_fb_u + inStA.u_fb_c + inStA.u_ns_ff +
      2 * inStA.e_uu + inStA.e_uc + inStA.e_cu ≤ uA_in := by
    have h1 := hpredA_in.1
    dsimp only [uA_in, uncA, inStA] at h1 ⊢
    clear * - h1; omega
  have huB_in_lb : inStB.m_1 + inStB.u_fb_u + inStB.u_fb_c + inStB.u_ns_ff +
      2 * inStB.e_uu + inStB.e_uc + inStB.e_cu ≤ uB_in := by
    have h1 := hpredB_in.1
    dsimp only [uB_in, uncB, inStB] at h1 ⊢
    clear * - h1; omega
  have hAa_c : allStA.c_1 + allStA.c_fb_c + allStA.c_fb_u + allStA.c_ns_ff + allStA.e_cu +
      2 * allStA.e_cc + allStA.e_uc ≤ cA_in + cA_out := by
    have h1 := hpredA_all.2.1
    dsimp only [cA_in, cA_out, corA, allStA] at hsp_cA h1 ⊢
    clear * - hsp_cA h1; omega
  have hBa_c : allStB.c_1 + allStB.c_fb_c + allStB.c_fb_u + allStB.c_ns_ff + allStB.e_cu +
      2 * allStB.e_cc + allStB.e_uc ≤ cB_in + cB_out := by
    have h1 := hpredB_all.2.1
    dsimp only [cB_in, cB_out, corB, allStB] at hsp_cB h1 ⊢
    clear * - hsp_cB h1; omega
  have hAa_u : allStA.m_1 + allStA.u_fb_u + allStA.u_fb_c + allStA.u_ns_ff + 2 * allStA.e_uu +
      allStA.e_uc + allStA.e_cu ≤ uA_in + uA_out := by
    have h1 := hpredA_all.1
    dsimp only [uA_in, uA_out, uncA, allStA] at hsp_uA h1 ⊢
    clear * - hsp_uA h1; omega
  have hBa_u : allStB.m_1 + allStB.u_fb_u + allStB.u_fb_c + allStB.u_ns_ff + 2 * allStB.e_uu +
      allStB.e_uc + allStB.e_cu ≤ uB_in + uB_out := by
    have h1 := hpredB_all.1
    dsimp only [uB_in, uB_out, uncB, allStB] at hsp_uB h1 ⊢
    clear * - hsp_uB h1; omega
  have hLeA := repPartyCounts_le_of_eq π₀ x y hist .alice inEps outEps allEps heps_app'
  have hLeB := repPartyCounts_le_of_eq π₀ x y hist .bob inEps outEps allEps heps_app'
  exact arith_case2b_repaired isAlice strad L m uA1 cA1 uB1 cB1 uA_in uB_in uA_out cA_out
    uB_out cB_out d_out d_out_leM strad_fb bothTT remA remB
    inStA.e_uu inStA.e_uc inStA.e_cu inStA.e_cc
    inStB.e_uu inStB.e_uc inStB.e_cu inStB.e_cc
    cA_notA2 inStA.c_ns_ff inStA.m_1 inStA.u_fb_u inStA.u_fb_c inStA.c_1 inStA.c_fb_c
    inStA.c_fb_u inStA.u_ns_ff
    inStB.c_ns_ff inStB.m_1 inStB.u_fb_u inStB.u_fb_c inStB.c_1 inStB.c_fb_c
    inStB.c_fb_u inStB.u_ns_ff
    n_out TT_all remA_all remB_all
    allStA.e_uu allStA.e_uc allStA.e_cu allStA.e_cc
    allStB.e_uu allStB.e_uc allStB.e_cu allStB.e_cc
    allStA.c_ns_ff allStA.m_1 allStA.u_fb_u allStA.u_fb_c allStA.c_1 allStA.c_fb_c
    allStA.c_fb_u allStA.u_ns_ff
    allStB.c_ns_ff allStB.m_1 allStB.u_fb_u allStB.u_fb_c allStB.c_1 allStB.c_fb_c
    allStB.c_fb_u allStB.u_ns_ff
    bothFF exA exB exA_all exB_all FF_all cA_rA cB_rB cB_in cA_in
    hL hmA hmB hbA' hbB' hPhi2m hPhiD2m hk_globA hk_globB hL1_eA hskA_uu hskB_uu
    hsumA_in.2.2 hsumB_in.2.2 hsumA_all.2.2 hsumB_all.2.2 hsumA_in.2.1 hsumA_all.2.1
    rfl rfl hcBrB_in hcAna2_in hrcA_in hrcB_in hw_tot hw_gt2m hep_all hrcA_all hrcB_all
    hrb_all hra_all hm_sub.1 hm_sub.2.1 hm_sub.2.2.1 hm_sub.2.2.2 hstrad_disj
    hpS_u hpS_d hhd.1 hd_disj hSd2_a hSd2_b
    hsumA_in.1 hsumB_in.1 hsumB_in.2.1 hcAna2_disj
    hfbA_in.1 hfbB_in.1 hfbA_in.2.1 hfbA_in.2.2 hfbB_in.2.1 hfbB_in.2.2
    huA_in_lb huB_in_lb hPhi hPhiD_disj hm1A_in hm1B_in
    htailA.1 htailA.2 htailB.1 htailB.2
    hefbA.2 hefbA.1 hgtA hefbB.2 hefbB.1 hgtB
    hfnA_in hfnB_in hsumA_all.1 hsumB_all.1 hsumB_all.2.1
    hfbA_all.1 hfbB_all.1 hfbA_all.2.1 hfbA_all.2.2 hfbB_all.2.1 hfbB_all.2.2
    hAa_c hBa_c hAa_u hBa_u hm1A_all hm1B_all hfnA_all hfnB_all
    hLeA.1 hLeA.2.1 hLeA.2.2.1 hLeA.2.2.2.1
    hLeB.1 hLeB.2.1 hLeB.2.2.1 hLeB.2.2.2.1
    hLeA.2.2.2.2.1 hLeA.2.2.2.2.2.1 hLeA.2.2.2.2.2.2.1 hLeA.2.2.2.2.2.2.2.1
    hLeA.2.2.2.2.2.2.2.2.1 hLeA.2.2.2.2.2.2.2.2.2.1
    hLeA.2.2.2.2.2.2.2.2.2.2.1 hLeA.2.2.2.2.2.2.2.2.2.2.2
    hLeB.2.2.2.2.1 hLeB.2.2.2.2.2.1 hLeB.2.2.2.2.2.2.1 hLeB.2.2.2.2.2.2.2.1
    hLeB.2.2.2.2.2.2.2.2.1 hLeB.2.2.2.2.2.2.2.2.2.1
    hLeB.2.2.2.2.2.2.2.2.2.2.1 hLeB.2.2.2.2.2.2.2.2.2.2.2

end PNP.BEGY19RepairedNextClosure
