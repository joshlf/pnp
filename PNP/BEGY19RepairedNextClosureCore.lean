/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextEpochs

/-!
# Repaired `Next'` Closure Core: Collisions, Early-Raw & Suffix Bounds (`BEGY '19` §4)

Provides `RepEpochStepSpec`, `rep_d2_effective_bound`, `rep_o_raw_disj`,
`rep_case2b_ex_fb_bounds`, `rep_case2b_gt_eff`, `rep_case2b_tail_fb_bounds`, and
`rep_case2b_hd_disj` for `BEGY19RepairedNextClosure`.

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextClosureCore

open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore
open PNP.BEGY19RepairedNextEpochsCore
open PNP.BEGY19RepairedNextFarkas
open PNP.BEGY19RepairedNextFarkasCase2
open PNP.BEGY19RepairedNextEpochs

/-! ## Section 1: Epoch Well-Formedness, Chain Collisions, Early-Raw & Suffix Bounds -/

/-- Well-formedness of an epoch produced by `extractRepEpochsAux` relative to `hist`. -/
def RepEpochStepSpec {n : Nat} (m : Nat) (hist : List (Alg1Entry n)) (ep : Alg1RepEpoch) : Prop :=
  (ep.endRound - ep.startRound = 1 ∨ ep.endRound - ep.startRound = 2) ∧
  speakerAt? hist ep.startRound = some .alice ∧
  speakerAt? hist (ep.startRound + 1) = some .bob ∧
  (ep.aRaw = true ↔ (parseChain .alice hist (ep.startRound + 1)).length ≤ m) ∧
  (ep.bRaw = true ↔ (parseChain .bob hist (ep.startRound + 1)).length ≤ m) ∧
  (ep.aSkipped = true ↔
    ep.aRaw = true ∨ (ep.prevEx = some .alice ∧
      (parseChain .alice hist (ep.startRound - 1)).length ≤ m)) ∧
  (ep.bSkipped = true ↔
    ep.bRaw = true ∨ (ep.prevEx = some .bob ∧
      (parseChain .bob hist (ep.startRound - 1)).length ≤ m)) ∧
  (ep.endRound = ep.startRound + 2 →
    ep.aSkipped ≠ ep.bSkipped ∧ speakerAt? hist ep.endRound = ep.extraSpeaker ∧
    (ep.extraSpeaker = some .bob ↔ ep.aSkipped = true ∧ ep.bSkipped = false) ∧
    (ep.extraSpeaker = some .alice ↔ ep.bSkipped = true ∧ ep.aSkipped = false)) ∧
  (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none)

private theorem repEpochStepSpec_mem_heps {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    {eps : List Alg1RepEpoch} {j0 rEnd : Nat}
    (hbd : ∀ ep ∈ eps, j0 ≤ ep.startRound ∧ ep.endRound ≤ rEnd)
    (hspec : ∀ ep ∈ eps, RepEpochStepSpec m hist ep) :
    ∀ ep ∈ eps, j0 ≤ ep.startRound ∧ ep.endRound ≤ rEnd ∧
      (ep.endRound - ep.startRound = 1 ∨ ep.endRound - ep.startRound = 2) ∧
      speakerAt? hist ep.startRound = some .alice ∧
      speakerAt? hist (ep.startRound + 1) = some .bob ∧
      (ep.aRaw = true ↔ (parseChain .alice hist (ep.startRound + 1)).length ≤ m) ∧
      (ep.bRaw = true ↔ (parseChain .bob hist (ep.startRound + 1)).length ≤ m) ∧
      (ep.aSkipped = true ↔
        ep.aRaw = true ∨ (ep.prevEx = some .alice ∧
          (parseChain .alice hist (ep.startRound - 1)).length ≤ m)) ∧
      (ep.bSkipped = true ↔
        ep.bRaw = true ∨ (ep.prevEx = some .bob ∧
          (parseChain .bob hist (ep.startRound - 1)).length ≤ m)) ∧
      (ep.endRound = ep.startRound + 2 →
        ep.aSkipped ≠ ep.bSkipped ∧ speakerAt? hist ep.endRound = ep.extraSpeaker ∧
        (ep.extraSpeaker = some .bob ↔ ep.aSkipped = true ∧ ep.bSkipped = false) ∧
        (ep.extraSpeaker = some .alice ↔ ep.bSkipped = true ∧ ep.aSkipped = false)) ∧
      (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none) :=
  fun ep hep => ⟨(hbd ep hep).1, (hbd ep hep).2, hspec ep hep⟩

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

private theorem epRawOf_false_implies_gt {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (who : Party) {ep : Alg1RepEpoch} (hs : 1 ≤ ep.startRound) (hsp : RepEpochStepSpec m hist ep)
    (hnr : epRawOf who ep = false) :
    m < (parseChain who hist (epPrimaryRound who ep)).length := by
  rcases hsp with ⟨_, hspA, hspB, har, hbr, _⟩
  rw [← parseChain_epPrimaryRound_len hist who ep hs hspA hspB]
  cases who
  · simp only [epRawOf, ↓reduceIte] at hnr
    by_contra hle; exact absurd (har.mpr (by omega)) (by rw [hnr]; simp)
  · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hnr
    by_contra hle; exact absurd (hbr.mpr (by omega)) (by rw [hnr]; simp)

private theorem epRawOf_true_implies_skip {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (who : Party) {ep : Alg1RepEpoch} (hsp : RepEpochStepSpec m hist ep)
    (hr : epRawOf who ep = true) : epIsSkipMain who ep = true := by
  rw [epIsSkipMain_eq_epSkOf]
  rcases hsp with ⟨_, _, _, _, _, has, hbs, _⟩
  cases who
  · simp only [epRawOf, ↓reduceIte] at hr
    simp only [epSkOf, ↓reduceIte]; exact has.mpr (Or.inl hr)
  · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hr
    simp only [epSkOf, reduceCtorEq, ↓reduceIte]; exact hbs.mpr (Or.inl hr)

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

private theorem bang_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp at h ⊢

private theorem list_filter_filter_length {α : Type} (L : List α) (p r : α → Bool) :
    ((L.filter p).filter r).length = (L.filter (fun q => p q && r q)).length := by
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro q _
  exact Bool.and_comm (r q) (p q)

private theorem countPredUp_pred_step (P : Nat → Bool) {r : Nat} (hr : 1 ≤ r) :
    countPredUp P r = countPredUp P (r - 1) + (if P r then 1 else 0) := by
  have hr1 : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hr1]
  dsimp only [countPredUp]
  simp only [← hr1]

private theorem countEpP_eq_zero_local (eps : List Alg1RepEpoch) (P : Alg1RepEpoch → Bool)
    (h : ∀ ep ∈ eps, P ep = false) : countEpP eps P = 0 := by
  induction eps with
  | nil => rfl
  | cons ep rest ih =>
      have ht : countEpP rest P = 0 := ih (fun e he => h e (List.mem_cons_of_mem ep he))
      rw [countEpP, List.countP_cons, h ep List.mem_cons_self]
      change countEpP rest P + 0 = 0
      omega

private theorem epIsExParty_ne_epIsSkipMain (who : Party) (ep : Alg1RepEpoch) :
    epIsExParty who ep = true → epIsSkipMain who ep = false := by
  cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
    simp [epIsExParty, epIsSkipMain, epIsBothTT, Party.other, ha, hb]

private theorem epIsSkipMain_ne_epIsBothFF (who : Party) (ep : Alg1RepEpoch) :
    epIsSkipMain who ep = true → epIsBothFF ep = false := by
  cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
    simp [epIsSkipMain, epIsBothTT, epIsExParty, epIsBothFF, Party.other, ha, hb]

private theorem largestUnc_spec_local {unc : Nat → Bool} {P : List Nat} (hpw : P.Pairwise (· > ·)) :
    (largestUnc unc P = 0 ∧ ∀ q ∈ P, unc q = false) ∨
    (largestUnc unc P ∈ P ∧ unc (largestUnc unc P) = true ∧
      ∀ q ∈ P, unc q = true → q ≤ largestUnc unc P) := by
  have hfpw : (P.filter unc).Pairwise (· > ·) := hpw.filter unc
  dsimp only [largestUnc]
  cases hf : P.filter unc with
  | nil =>
      refine Or.inl ⟨rfl, fun q hq => ?_⟩
      by_contra hnt
      have ht : unc q = true := Bool.eq_true_of_not_eq_false hnt
      have hm : q ∈ P.filter unc := List.mem_filter.mpr ⟨hq, ht⟩
      rw [hf] at hm; simp at hm
  | cons u rest =>
      refine Or.inr ?_
      have hu : u ∈ P.filter unc := by rw [hf]; exact List.mem_cons_self
      have hm := List.mem_filter.mp hu
      refine ⟨hm.1, hm.2, fun q hq hqu => ?_⟩
      have hqf : q ∈ P.filter unc := List.mem_filter.mpr ⟨hq, hqu⟩
      rw [hf] at hqf
      rcases List.mem_cons.mp hqf with rfl | hqr
      · exact le_rfl
      · rw [hf, List.pairwise_cons] at hfpw
        exact Nat.le_of_lt (hfpw.1 q hqr)

private theorem pairwise_gt_mem_filter_lt_length (L : List Nat) (x : Nat)
    (hpw : L.Pairwise (· > ·)) (hx : x ∈ L) (hmax : ∀ q ∈ L, q ≤ x) :
    1 + (L.filter (fun q => decide (q < x))).length = L.length := by
  cases L with
  | nil => cases hx
  | cons a t =>
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hx with rfl | ht
      · have hf : t.filter (fun q => decide (q < x)) = t :=
          List.filter_eq_self.mpr (fun q hq => decide_eq_true (hpw.1 q hq))
        have hnf : ¬ x < x := Nat.lt_irrefl x
        simp [List.filter_cons, hnf, hf]; omega
      · exfalso
        have hax := hmax a List.mem_cons_self
        have hxa := hpw.1 x ht
        omega

private theorem countEpP_le_one_of_unique (eps : List Alg1RepEpoch) (P : Alg1RepEpoch → Bool)
    (ep_star : Alg1RepEpoch)
    (hpw : eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (hbd : ∀ ep ∈ eps, ep.startRound ≤ ep.endRound)
    (huniq : ∀ ep ∈ eps, P ep = true → ep = ep_star) :
    countEpP eps P ≤ 1 := by
  induction eps with
  | nil => simp [countEpP]
  | cons hd tl ih =>
      rw [List.pairwise_cons] at hpw
      simp only [countEpP, List.countP_cons]
      cases hP : P hd
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hpw.2 (fun e he => hbd e (List.mem_cons_of_mem _ he))
          (fun e he hPe => huniq e (List.mem_cons_of_mem _ he) hPe)
      · have heq := huniq hd List.mem_cons_self hP
        subst heq
        have htl0 : List.countP P tl = 0 := List.countP_eq_zero.mpr (fun ep hep hnt => by
          have heq2 := huniq ep (List.mem_cons_of_mem _ hep) hnt
          have hlt := hpw.1 ep hep
          have hs := hbd hd List.mem_cons_self
          rw [heq2] at hlt
          omega)
        simp [htl0]

/-- Unified effective skip-corruption collision bound for `d_out` and `d_out_leM` covering both
Case 1 (`rCut = 2 * m, strad_fb = 0`) and Case 2b (`rCut = rEnd > 2 * m`). -/
theorem rep_d2_effective_bound {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (m : Nat) (hist : List (Alg1Entry n))
    (S : Party) (uS0 rCut : Nat) (hu_le : uS0 ≤ rCut) (hr_le : rCut ≤ 5 * m)
    (eps : List Alg1RepEpoch) (j0 remA remB : Nat) (p0 pTail : Option Party)
    (hpw : eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil : RepEpochTiling j0 p0 eps (5 * m + 1 - remA - remB) pTail)
    (hbd : ∀ ep ∈ eps, j0 ≤ ep.startRound ∧ ep.endRound ≤ 5 * m)
    (hspec : ∀ ep ∈ eps, RepEpochStepSpec m hist ep)
    (hno_le_c1 : ∀ ep ∈ eps, epIsSkipMain S ep = true → epRawOf S ep = true →
      (!uncOf π₀ x y hist S (epPrimaryRound S ep)) = true → rCut < epPrimaryRound S ep)
    (hfb_prev : ∀ ep ∈ eps, epIsSkipMain S ep = true → epRawOf S ep = false →
      1 ≤ ep.startRound - 1 ∧ ep.startRound - 1 ≤ 5 * m ∧
      speakerAt? hist (ep.startRound - 1) = some S ∧
      (parseChain S hist (ep.startRound - 1)).length ≤ m)
    (hfb_gt : ∀ ep ∈ eps, epIsSkipMain S ep = true → epRawOf S ep = false →
      (!uncOf π₀ x y hist S (ep.startRound - 1)) = true →
      rCut < ep.startRound → rCut < ep.startRound - 1)
    (hP_sub : ∀ q ∈ parseChain S hist (bestPrefixIndex S hist), 0 < q ∧ q ≤ 5 * m)
    (hP_cor : ∀ q ∈ parseChain S hist (bestPrefixIndex S hist),
      uS0 < q → corOf π₀ x y hist S q = true) :
    let st := repPartyCounts π₀ x y hist S eps
    let strad_fb := countEpP eps (fun ep => decide (ep.startRound ≤ rCut) &&
      epIsSkipMain S ep && !epRawOf S ep && !uncOf π₀ x y hist S (ep.startRound - 1))
    let P_S := parseChain S hist (bestPrefixIndex S hist)
    let d_out := (P_S.filter (fun q => decide (rCut < q))).length
    let d_out_leM := (P_S.filter (fun q =>
      decide (rCut < q ∧ (parseChain S hist q).length ≤ m))).length
    d_out_leM ≤ d_out ∧
    st.c_1 + st.u_fb_c + st.c_fb_c + d_out ≤
      strad_fb + countPredBetween (corOf π₀ x y hist S) rCut (5 * m) + d_out_leM := by
  intro st strad_fb P_S d_out d_out_leM
  have hle_bd : d_out_leM ≤ d_out := by
    dsimp only [d_out_leM, d_out]
    exact filter_length_le_of_imp P_S _ _ (fun q _ h => by
      simp only [decide_eq_true_eq] at h ⊢; exact h.1)
  let Q₁ : Alg1RepEpoch → Bool := fun ep => epIsSkipMain S ep && epRawOf S ep &&
    !uncOf π₀ x y hist S (epPrimaryRound S ep)
  let Q₂ : Alg1RepEpoch → Bool := fun ep => epIsSkipMain S ep && !epRawOf S ep &&
    !uncOf π₀ x y hist S (ep.startRound - 1) && decide (rCut < ep.startRound)
  have hQ₁_eq : st.c_1 = countEpP eps Q₁ := rfl
  have hQ₂_eq : st.u_fb_c + st.c_fb_c = strad_fb + countEpP eps Q₂ := by
    let Qfb : Alg1RepEpoch → Bool := fun ep => epIsSkipMain S ep && !epRawOf S ep &&
      !uncOf π₀ x y hist S (ep.startRound - 1)
    have hsp1 := countEpP_split eps Qfb (fun ep => uncOf π₀ x y hist S (epPrimaryRound S ep))
    have hsp2 := countEpP_split eps Qfb (fun ep => decide (ep.startRound ≤ rCut))
    have ha1 : countEpP eps (fun ep => Qfb ep && uncOf π₀ x y hist S (epPrimaryRound S ep)) =
        st.u_fb_c := by
      dsimp only [st, repPartyCounts]; apply countEpP_congr; intro ep _; simp only [Qfb]
      cases epIsSkipMain S ep <;> cases epRawOf S ep <;>
        cases uncOf π₀ x y hist S (epPrimaryRound S ep) <;>
        cases uncOf π₀ x y hist S (ep.startRound - 1) <;> rfl
    have ha2 : countEpP eps (fun ep => Qfb ep && !uncOf π₀ x y hist S (epPrimaryRound S ep)) =
        st.c_fb_c := by
      dsimp only [st, repPartyCounts]; apply countEpP_congr; intro ep _; simp only [Qfb]
      cases epIsSkipMain S ep <;> cases epRawOf S ep <;>
        cases uncOf π₀ x y hist S (epPrimaryRound S ep) <;>
        cases uncOf π₀ x y hist S (ep.startRound - 1) <;> rfl
    have ha3 : countEpP eps (fun ep => Qfb ep && decide (ep.startRound ≤ rCut)) = strad_fb := by
      apply countEpP_congr; intro ep _; simp only [Qfb]
      cases epIsSkipMain S ep <;> cases epRawOf S ep <;>
        cases uncOf π₀ x y hist S (ep.startRound - 1) <;> cases decide (ep.startRound ≤ rCut) <;> rfl
    have ha4 : countEpP eps (fun ep => Qfb ep && !decide (ep.startRound ≤ rCut)) =
        countEpP eps Q₂ := by
      apply countEpP_congr; intro ep _; simp only [Qfb, Q₂]
      by_cases hs : ep.startRound ≤ rCut
      · have hgt : ¬ rCut < ep.startRound := by omega
        simp [hs, hgt]
      · have hgt : rCut < ep.startRound := by omega
        simp [hs, hgt]
    omega
  let L₁ := (eps.filter Q₁).map (epPrimaryRound S)
  let L₂ := (eps.filter Q₂).map (fun ep => ep.startRound - 1)
  have hL₁_pw : L₁.Pairwise (· < ·) := ep_filter_map_pairwise_lt eps Q₁ (epPrimaryRound S) hpw
    (fun ep hep _ => by
      have hp := epPrimaryRound_bounds m hist S (hspec ep hep)
      exact ⟨hp.1, hp.2.1⟩)
  have hL₂_pw : L₂.Pairwise (· < ·) := by
    have hf := hpw.filter Q₂
    rw [List.pairwise_map]
    refine hf.imp_of_mem ?_
    intro e₁ e₂ he₁ _ hlt
    have he₁' := (List.mem_filter.mp he₁).1
    have h1 := (hspec e₁ he₁').1
    have hs1 := (hbd e₁ he₁').1
    have hfb := hfb_prev e₁ he₁'
    have hQ := (List.mem_filter.mp he₁).2
    simp only [Q₂, Bool.and_eq_true, Bool.not_eq_true'] at hQ
    have h1' := (hfb hQ.1.1.1 hQ.1.1.2).1
    omega
  have hL₁_spec : ∀ r ∈ L₁, rCut < r ∧ r ≤ 5 * m ∧ corOf π₀ x y hist S r = true ∧
      (parseChain S hist r).length ≤ m := by
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨ep, hep, rfl⟩
    rcases List.mem_filter.mp hep with ⟨hep', hQ1⟩
    simp only [Q₁, Bool.and_eq_true] at hQ1
    rcases hbd ep hep' with ⟨hs, he⟩
    have hpb := epPrimaryRound_bounds m hist S (hspec ep hep')
    rcases hspec ep hep' with ⟨_, hspA, hspB, har, hbr, _⟩
    have hgt := hno_le_c1 ep hep' hQ1.1.1 hQ1.1.2 hQ1.2
    have hlen : (parseChain S hist (epPrimaryRound S ep)).length ≤ m := by
      rw [← parseChain_epPrimaryRound_len hist S ep (by
        by_contra hz
        have he0 : ep.startRound = 0 := by omega
        have hpa := hspA
        rw [he0, speakerAt?] at hpa; simp at hpa) hspA hspB]
      cases S
      · exact har.mp hQ1.1.2
      · exact hbr.mp hQ1.1.2
    exact ⟨hgt, by omega, by simp [corOf, hpb.2.2, hQ1.2], hlen⟩
  have hL₂_spec : ∀ r ∈ L₂, rCut < r ∧ r ≤ 5 * m ∧ corOf π₀ x y hist S r = true ∧
      (parseChain S hist r).length ≤ m := by
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨ep, hep, rfl⟩
    rcases List.mem_filter.mp hep with ⟨hep', hQ2⟩
    simp only [Q₂, Bool.and_eq_true, decide_eq_true_eq] at hQ2
    rcases hfb_prev ep hep' hQ2.1.1.1 (bang_eq_true hQ2.1.1.2) with ⟨_, hle, hsp, hlen⟩
    have hgt := hfb_gt ep hep' hQ2.1.1.1 (bang_eq_true hQ2.1.1.2) hQ2.1.2 hQ2.2
    exact ⟨hgt, hle, by simp [corOf, hsp, hQ2.1.2], hlen⟩
  have hdisj_12 : ∀ r ∈ L₁, r ∉ L₂ := by
    intro r hr1 hr2
    rw [List.mem_map] at hr1 hr2
    rcases hr1 with ⟨e₁, he₁, hre1⟩
    rcases hr2 with ⟨e₂, he₂, hre2⟩
    rcases List.mem_filter.mp he₁ with ⟨he₁', hQ1⟩
    rcases List.mem_filter.mp he₂ with ⟨he₂', hQ2⟩
    by_cases heq : e₁ = e₂
    · subst heq
      simp only [Q₁, Q₂, Bool.and_eq_true] at hQ1 hQ2
      rw [hQ1.1.2] at hQ2; cases hQ2.1.1.2
    · rcases rep_pairwise_trichotomy hpw he₁' he₂' heq with hlt | hgt
      · have hm1 := (hspec e₁ he₁').1
        have hpr1 := epPrimaryRound_bounds m hist S (hspec e₁ he₁')
        by_cases heq_end : e₁.endRound = e₂.startRound - 1
        · rcases repEpochTiling_prev_extra htil e₂ he₂' with ⟨hs2, _⟩ | ⟨ep', hpM, _, hpx'⟩
          · have hs1 := (hbd e₁ he₁').1; omega
          · have he1_eq : e₁ = ep' := by
              by_contra hne
              rcases rep_pairwise_trichotomy hpw he₁' hpM hne with h1 | h2
              · have := (hspec ep' hpM).1; omega
              · omega
            rw [← he1_eq] at hpx'
            have hprevS : e₂.prevEx = some S := by
              simp only [Q₂, Bool.and_eq_true] at hQ2
              have hsk := hQ2.1.1.1
              rw [epIsSkipMain_eq_epSkOf] at hsk
              rcases hspec e₂ he₂' with ⟨_, _, _, _, _, has, hbs, _⟩
              cases S
              · simp only [epSkOf, ↓reduceIte] at hsk
                rcases has.mp hsk with hraw | ⟨hp, _⟩
                · simp [epRawOf, hraw] at hQ2
                · exact hp
              · simp only [epSkOf, reduceCtorEq, ↓reduceIte] at hsk
                rcases hbs.mp hsk with hraw | ⟨hp, _⟩
                · simp [epRawOf, hraw] at hQ2
                · exact hp
            have hexS : e₁.extraSpeaker = some S := hpx'.symm.trans hprevS
            rcases (hspec e₁ he₁').1 with hlen1 | hlen2
            · have h1 := ((hspec e₁ he₁').2.2.2.2.2.2.2.2 (by omega)).2
              rw [hexS] at h1; cases h1
            · cases S <;> simp only [epPrimaryRound_alice, epPrimaryRound_bob] at hre1 <;> omega
        · omega
      · have hfb2 := hfb_prev e₂ he₂'
        have hm2 := (hspec e₂ he₂').1
        simp only [Q₂, Bool.and_eq_true, Bool.not_eq_true'] at hQ2
        have hs2 := (hfb2 hQ2.1.1.1 hQ2.1.1.2).1
        have hpr1 := epPrimaryRound_bounds m hist S (hspec e₁ he₁')
        omega
  let corS := corOf π₀ x y hist S
  have hspA := countPredBetween_split_pred corS (fun r => decide (r ∈ L₁)) hr_le
  have hspB := countPredBetween_split_pred (fun r => corS r && !decide (r ∈ L₁))
    (fun r => decide (r ∈ L₂)) hr_le
  have hL₁_le : L₁.length ≤ countPredBetween (fun r => corS r && decide (r ∈ L₁)) rCut (5 * m) :=
    pairwise_lt_length_le_countPredBetween _ hr_le L₁ hL₁_pw (fun r hr => by
      rcases hL₁_spec r hr with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, by simp [corS, h3, hr]⟩)
  have hL₂_le : L₂.length ≤ countPredBetween (fun r => (corS r && !decide (r ∈ L₁)) &&
      decide (r ∈ L₂)) rCut (5 * m) :=
    pairwise_lt_length_le_countPredBetween _ hr_le L₂ hL₂_pw (fun r hr => by
      rcases hL₂_spec r hr with ⟨h1, h2, h3, _⟩
      have hnot1 : r ∉ L₁ := fun hm => hdisj_12 r hm hr
      exact ⟨h1, h2, by simp [corS, h3, hr, hnot1]⟩)
  let P_out := P_S.filter (fun q => decide (rCut < q))
  let L_in := P_out.filter (fun q => decide (q ∈ L₁) || decide (q ∈ L₂))
  let L_rem := P_out.filter (fun q => !(decide (q ∈ L₁) || decide (q ∈ L₂)))
  have hP_out_split : P_out.length = L_in.length + L_rem.length := by
    dsimp only [L_in, L_rem]
    clear * -
    induction P_out with
    | nil => rfl
    | cons a t ih =>
        simp only [List.filter_cons, Bool.not_or]
        by_cases hc : (decide (a ∈ L₁) || decide (a ∈ L₂)) = true
        · have hnot : (!decide (a ∈ L₁) && !decide (a ∈ L₂)) = false := by
            simp only [Bool.or_eq_true] at hc; rcases hc with h | h <;> simp [h]
          simp only [hc, hnot, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          have ih' : (List.filter (fun q => decide (q ∈ L₁) || decide (q ∈ L₂)) t).length +
              (List.filter (fun q => !decide (q ∈ L₁) && !decide (q ∈ L₂)) t).length = t.length := by
            simpa only [Bool.not_or] using ih.symm
          omega
        · have hnot : (!decide (a ∈ L₁) && !decide (a ∈ L₂)) = true := by
            simp only [Bool.or_eq_true, not_or] at hc; simp [hc.1, hc.2]
          simp only [hc, hnot, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          have ih' : (List.filter (fun q => decide (q ∈ L₁) || decide (q ∈ L₂)) t).length +
              (List.filter (fun q => !decide (q ∈ L₁) && !decide (q ∈ L₂)) t).length = t.length := by
            simpa only [Bool.not_or] using ih.symm
          omega
  have hL_in_le : L_in.length ≤ d_out_leM := by
    dsimp only [L_in, P_out, d_out_leM]
    rw [list_filter_filter_length]
    refine filter_length_le_of_imp P_S _ _ (fun q _ hq => ?_)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hq ⊢
    rcases hq with ⟨hgt, hmem1 | hmem2⟩
    · exact ⟨hgt, (hL₁_spec q hmem1).2.2.2⟩
    · exact ⟨hgt, (hL₂_spec q hmem2).2.2.2⟩
  have hL_rem_le : L_rem.length ≤ countPredBetween (fun r => (corS r && !decide (r ∈ L₁)) &&
      !decide (r ∈ L₂)) rCut (5 * m) := by
    have hrev_pw : L_rem.reverse.Pairwise (· < ·) := by
      rw [List.pairwise_reverse]
      exact ((parseFrom_strictly_decreasing S hist (prevSameParty hist S (bestPrefixIndex S hist))).filter
        _).filter _
    have hl := pairwise_lt_length_le_countPredBetween (fun r => (corS r && !decide (r ∈ L₁)) &&
      !decide (r ∈ L₂)) hr_le L_rem.reverse hrev_pw (fun r hr => by
        rw [List.mem_reverse] at hr
        rcases List.mem_filter.mp hr with ⟨hrP, hnot⟩
        rcases List.mem_filter.mp hrP with ⟨hrP_S, hr_gt⟩
        simp only [decide_eq_true_eq] at hr_gt
        have hcor_r : corS r = true := hP_cor r hrP_S (by omega)
        have hbd_r := (hP_sub r hrP_S).2
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnot
        exact ⟨hr_gt, hbd_r, by simp [hcor_r, hnot.1, hnot.2]⟩)
    simpa [List.length_reverse] using hl
  have hL1_len : L₁.length = st.c_1 := by
    simp [L₁, hQ₁_eq, countEpP, List.countP_eq_length_filter]
  have hL2_len : L₂.length = countEpP eps Q₂ := by
    simp [L₂, countEpP, List.countP_eq_length_filter]
  dsimp only [corS] at hspA hspB hL₁_le hL₂_le hL_rem_le
  have hP_len : P_out.length = d_out := rfl
  omega

/-- Opposite-party early-raw trichotomy (`hO_raw_disj`) for Case 1 (`BEGY-E5`). -/
theorem rep_o_raw_disj {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) (hm5 : 5 * m ≤ hist.length)
    (O : Party) (hcnt2m : countParty O (hist.take (2 * m)) = m) (rS : Nat) (hrS : rS ≤ 2 * m)
    (eps : List Alg1RepEpoch) (remA remB : Nat) (pTail : Option Party)
    (hrb : remB ≤ remA) (hra : remA ≤ 1)
    (hpw : eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil : RepEpochTiling (2 * m + 1) none eps (5 * m + 1 - remA - remB) pTail)
    (hbd : ∀ ep ∈ eps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ 5 * m)
    (hspec : ∀ ep ∈ eps, RepEpochStepSpec m hist ep)
    (htr1 : remA = 1 → remB = 0 → speakerAt? hist (5 * m) = some .alice)
    (htr2 : remA = 1 → remB = 1 →
      speakerAt? hist (5 * m - 1) = some .alice ∧ speakerAt? hist (5 * m) = some .bob) :
    let stO := repPartyCounts π₀ x y hist O eps
    let cOl := countPredUp (corOf π₀ x y hist O) rS
    let uOg := countPredBetween (uncOf π₀ x y hist O) rS (2 * m)
    let cOg := countPredBetween (corOf π₀ x y hist O) rS (2 * m)
    let bothFF := countEpP eps epIsBothFF
    let exOpp := countEpP eps (epIsExParty O)
    (bothFF + exOpp + stO.u_fb_u + stO.u_fb_c + stO.c_fb_c + stO.c_fb_u = 0) ∨
      uOg ≤ stO.c_1 ∨ cOl ≤ stO.c_1 ∨ cOl + cOg ≤ stO.m_1 + stO.c_1 := by
  intro stO cOl uOg cOg bothFF exOpp
  by_cases hex : ∃ ep ∈ eps, epRawOf O ep = false
  · right
    let uOl := countPredUp (uncOf π₀ x y hist O) rS
    have heps_bd : ∀ ep ∈ eps, ep.startRound ≤ ep.endRound := fun ep hep => by
      have := (hspec ep hep).1; omega
    have hfirst : ∀ (l : List Alg1RepEpoch), l.Pairwise (fun a b => a.endRound < b.startRound) →
        (∀ ep ∈ l, ep.startRound ≤ ep.endRound) → (∃ ep ∈ l, epRawOf O ep = false) →
        ∃ ep_star ∈ l, epRawOf O ep_star = false ∧
          ∀ ep ∈ l, ep.endRound < ep_star.startRound → epRawOf O ep = true := by
      intro l hlp hlbd hex0
      induction l with
      | nil => rcases hex0 with ⟨_, hm, _⟩; cases hm
      | cons hd tl ih =>
          rw [List.pairwise_cons] at hlp
          cases hhd : epRawOf O hd with
          | false =>
              refine ⟨hd, List.mem_cons_self, hhd, fun ep hep hlt => ?_⟩
              have hhd_bd := hlbd hd List.mem_cons_self
              have hep_bd := hlbd ep hep
              rcases List.mem_cons.mp hep with rfl | htl
              · omega
              · have := hlp.1 ep htl; omega
          | true =>
              have hex_tl : ∃ ep ∈ tl, epRawOf O ep = false := by
                rcases hex0 with ⟨e0, he0, hTe0⟩
                rcases List.mem_cons.mp he0 with rfl | htl
                · rw [hhd] at hTe0; cases hTe0
                · exact ⟨e0, htl, hTe0⟩
              rcases ih hlp.2 (fun e he => hlbd e (List.mem_cons_of_mem hd he)) hex_tl with
                ⟨ep_star, hep_star, hT_star, hmin_star⟩
              refine ⟨ep_star, List.mem_cons_of_mem hd hep_star, hT_star, fun ep hep hlt => ?_⟩
              rcases List.mem_cons.mp hep with rfl | htl
              · exact hhd
              · exact hmin_star ep htl hlt
    rcases hfirst eps hpw heps_bd hex with ⟨ep_star, hep_star, hraw_star, hmin_star⟩
    have hgt_star := epRawOf_false_implies_gt m hist O (by have := (hbd ep_star hep_star).1; omega)
      (hspec ep_star hep_star) hraw_star
    let pr_star := epPrimaryRound O ep_star
    let P_star := parseChain O hist pr_star
    have hpr_bd_star := epPrimaryRound_bounds m hist O (hspec ep_star hep_star)
    have hpr_le_len : pr_star ≤ hist.length := by
      have := (hbd ep_star hep_star).2; omega
    have hpr_prev : prevSameParty hist O pr_star = pr_star :=
      prevSameParty_eq_of_speaker_local hist O pr_star (by
        have := (hbd ep_star hep_star).1; omega) hpr_bd_star.2.2
    have hP_pw : P_star.Pairwise (· > ·) :=
      parseFrom_strictly_decreasing O hist (prevSameParty hist O pr_star)
    have hP_sub : ∀ q ∈ P_star, 0 < q ∧ q ≤ pr_star ∧ speakerAt? hist q = some O := fun q hq => by
      have h1 := parseFrom_subset_le O hist (prevSameParty hist O pr_star) q hq
      rw [hpr_prev] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2.2⟩
    have hpr_mem : pr_star ∈ P_star := by
      have hne0 : P_star ≠ [] := by
        intro heq; change m < P_star.length at hgt_star; rw [heq] at hgt_star; simp at hgt_star
      have hsp_star : speakerAt? hist pr_star = some O := hpr_bd_star.2.2
      dsimp only [P_star, parseChain] at hne0 ⊢
      rw [hpr_prev, parseFrom] at hne0 ⊢
      have hcond : 0 < pr_star ∧ pr_star ≤ hist.length :=
        ⟨by have := (hbd ep_star hep_star).1; omega, hpr_le_len⟩
      simp only [hcond, and_self, ↓reduceIte, hsp_star] at hne0 ⊢
      cases hm : msgAt? hist pr_star with
      | none => simp [hm] at hne0
      | some msg =>
          cases msg with
          | erased => simp [hm] at hne0
          | valid link pay =>
              simp only [hm]
              split_ifs <;> exact List.mem_cons_self
    let P_lt := P_star.filter (fun q => decide (q < pr_star))
    have hP_lt_len : m ≤ P_lt.length := by
      have hsplit_top : 1 + P_lt.length = P_star.length :=
        pairwise_gt_mem_filter_lt_length P_star pr_star hP_pw hpr_mem
          (fun q hq => (hP_sub q hq).2.1)
      change m < P_star.length at hgt_star
      omega
    let uncO := uncOf π₀ x y hist O
    let corO := corOf π₀ x y hist O
    let v_star := largestUnc uncO P_star
    have hv_spec := largestUnc_spec_local (unc := uncO) hP_pw
    have hv_below : ∀ q ≤ v_star, decide (q ∈ P_star) = uncO q := by
      rcases hv_spec with ⟨h0, hall⟩ | ⟨hm, hu, _⟩
      · intro q hq
        have hq0 : q = 0 := by omega
        subst hq0
        have hn0 : 0 ∉ P_star := fun h => by have := (hP_sub 0 h).1; omega
        have huf : uncO 0 = false := by
          cases h : uncO 0
          · rfl
          · exfalso
            have := (uncOf_speaker π₀ x y hist O h).1
            omega
        simp [hn0, huf]
      · exact parseFrom_unc_prefix_eq π₀ x y hist hn O hpr_le_len hm hu
    have hv_above_cor : ∀ q ∈ P_star, v_star < q → corO q = true := by
      intro q hq hvq
      have hsp := (hP_sub q hq).2.2
      have hnu : uncO q = false := by
        cases h : uncO q
        · rfl
        · exfalso
          rcases hv_spec with ⟨_, hall⟩ | ⟨_, _, hmax⟩
          · rw [hall q hq] at h; cases h
          · have := hmax q hq h; omega
      · dsimp only [uncO] at hnu
        simp [corO, corOf, hsp, hnu]
    have h2m_split : uOl + cOl + uOg + cOg = m := by
      have hsp_sp : countPredBetween (fun r => decide (speakerAt? hist r = some O)) 0 (2 * m) =
          m := by
        dsimp only [countPredBetween]
        have hz : countPredUp (fun r => decide (speakerAt? hist r = some O)) 0 = 0 := rfl
        rw [hz, Nat.sub_zero, countPredUp_speaker_eq_countParty O hist (2 * m) (by omega), hcnt2m]
      have hsp_pt := countPredBetween_split (fun r => decide (speakerAt? hist r = some O))
        (Nat.zero_le rS) hrS
      have hsp1 := countPredBetween_split_pred (fun r => decide (speakerAt? hist r = some O))
        uncO (Nat.zero_le rS)
      have hsp2 := countPredBetween_split_pred (fun r => decide (speakerAt? hist r = some O))
        uncO hrS
      have hu1 : uOl = countPredBetween (fun r => decide (speakerAt? hist r = some O) && uncO r)
          0 rS := by
        dsimp only [uOl]
        exact (countPredBetween_speaker_unc_eq π₀ x y hist O 0 rS).symm
      have hu2 : uOg = countPredBetween (fun r => decide (speakerAt? hist r = some O) && uncO r)
          rS (2 * m) := by
        dsimp only [uOg]
        exact (countPredBetween_speaker_unc_eq π₀ x y hist O rS (2 * m)).symm
      have hc1 : cOl = countPredBetween (fun r => decide (speakerAt? hist r = some O) && !uncO r)
          0 rS := rfl
      have hc2 : cOg = countPredBetween (fun r => decide (speakerAt? hist r = some O) && !uncO r)
          rS (2 * m) := rfl
      omega
    have hmb := (repEpochTiling_mem_bounds htil heps_bd).2 ep_star hep_star
    have htil_lt : ∀ Q : Nat → Bool,
        countPredBetween (fun r => decide (speakerAt? hist r = some O) && (Q r && decide (r < pr_star)))
          (2 * m) (5 * m) =
        countEpP eps (fun ep => Q (epPrimaryRound O ep) && decide (epPrimaryRound O ep < pr_star)) +
        countEpP eps (fun ep => epIsExParty O ep && (Q ep.endRound && decide (ep.endRound < pr_star))) := by
      intro Q
      have ht := tiling_predBetween_eq hist O (fun r => Q r && decide (r < pr_star)) eps (2 * m + 1)
        (5 * m) remA remB none pTail (by omega) (by omega) hrb hra htil
        (fun ep hep => by
          rcases repEpochStepSpec_mem_heps m hist hbd hspec ep hep with
            ⟨_, _, h3, h4, h5, _, _, _, _, h6, h7⟩
          exact ⟨by omega, h3, h4, h5, h6, h7⟩) htr1 htr2
      rw [show (2 * m + 1) - 1 = 2 * m by omega] at ht
      have htr0 : (if (if O = .alice then remA else remB) = 1 then
          if (Q (5 * m - if O = .alice ∧ remB = 1 then 1 else 0) &&
            decide ((5 * m - if O = .alice ∧ remB = 1 then 1 else 0) < pr_star)) then 1 else 0
          else 0) = 0 := by
        by_cases hw : (if O = .alice then remA else remB) = 1
        · simp only [hw, ↓reduceIte]
          have hge : pr_star ≤ 5 * m - if O = .alice ∧ remB = 1 then 1 else 0 := by
            dsimp only [pr_star]
            by_cases hb1 : remB = 1 <;> cases O <;>
              simp only [epPrimaryRound, hb1, false_and, true_and, and_true, and_false,
                reduceCtorEq, ↓reduceIte] at hw hpr_bd_star ⊢ <;> omega
          have hnf : ¬ ((5 * m - if O = .alice ∧ remB = 1 then 1 else 0) < pr_star) := by omega
          simp [hnf]
        · simp [hw]
      rw [ht, htr0, Nat.add_zero]
    have hlt_unc_le : countPredBetween (fun r => uncO r && decide (r < pr_star)) (2 * m) (5 * m) ≤
        stO.m_1 := by
      have ht := htil_lt uncO
      have heq_in : countPredBetween (fun r => uncO r && decide (r < pr_star)) (2 * m) (5 * m) =
          countPredBetween (fun r => decide (speakerAt? hist r = some O) &&
            (uncO r && decide (r < pr_star))) (2 * m) (5 * m) := by
        dsimp only [countPredBetween]
        have hc : ∀ lim, countPredUp (fun r => uncO r && decide (r < pr_star)) lim =
            countPredUp (fun r => decide (speakerAt? hist r = some O) &&
              (uncO r && decide (r < pr_star))) lim := fun lim => by
          apply countPredUp_congr; intro r _ _
          cases hu : uncO r
          · simp
          · simp [(uncOf_speaker π₀ x y hist O hu).2.2]
        rw [hc (2 * m), hc (5 * m)]
      have hm1 : countEpP eps (fun ep => uncO (epPrimaryRound O ep) &&
          decide (epPrimaryRound O ep < pr_star)) ≤ stO.m_1 := by
        dsimp only [stO, repPartyCounts, uncO]
        apply countEpP_le_of_imp; intro ep hep hQ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
        have hlt_ep : ep.endRound < ep_star.startRound := by
          by_cases heq : ep = ep_star
          · subst heq; omega
          · rcases rep_pairwise_trichotomy hpw hep hep_star heq with h1 | h2
            · exact h1
            · have := (epPrimaryRound_bounds m hist O (hspec ep hep)).1; omega
        have hraw := hmin_star ep hep hlt_ep
        have hsk := epRawOf_true_implies_skip m hist O (hspec ep hep) hraw
        simp [hsk, hraw, hQ.1]
      have hex0 : countEpP eps (fun ep => epIsExParty O ep && (uncO ep.endRound &&
          decide (ep.endRound < pr_star))) = 0 := by
        refine countEpP_eq_zero_local eps _ (fun ep hep => ?_)
        by_contra hnt
        have hQ := Bool.eq_true_of_not_eq_false hnt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
        have hlt_ep : ep.endRound < ep_star.startRound := by
          by_cases heq : ep = ep_star
          · subst heq; omega
          · rcases rep_pairwise_trichotomy hpw hep hep_star heq with h1 | h2
            · exact h1
            · have := (hspec ep hep).1; omega
        have hraw := hmin_star ep hep hlt_ep
        have hsk := epRawOf_true_implies_skip m hist O (hspec ep hep) hraw
        rw [epIsExParty_ne_epIsSkipMain O ep hQ.1] at hsk; cases hsk
      omega
    have hlt_cor_le : countPredBetween (fun r => corO r && decide (r < pr_star)) (2 * m) (5 * m) ≤
        stO.c_1 := by
      have ht := htil_lt (fun r => !uncO r)
      have heq_in : countPredBetween (fun r => corO r && decide (r < pr_star)) (2 * m) (5 * m) =
          countPredBetween (fun r => decide (speakerAt? hist r = some O) &&
            (!uncO r && decide (r < pr_star))) (2 * m) (5 * m) := by
        dsimp only [countPredBetween, corO, corOf, uncO]
        congr 1 <;> apply countPredUp_congr <;> intro r _ _ <;> simp [Bool.and_assoc]
      have hc1 : countEpP eps (fun ep => (!uncO (epPrimaryRound O ep)) &&
          decide (epPrimaryRound O ep < pr_star)) ≤ stO.c_1 := by
        dsimp only [stO, repPartyCounts, uncO]
        apply countEpP_le_of_imp; intro ep hep hQ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
        have hlt_ep : ep.endRound < ep_star.startRound := by
          by_cases heq : ep = ep_star
          · subst heq; omega
          · rcases rep_pairwise_trichotomy hpw hep hep_star heq with h1 | h2
            · exact h1
            · have := (epPrimaryRound_bounds m hist O (hspec ep hep)).1; omega
        have hraw := hmin_star ep hep hlt_ep
        have hsk := epRawOf_true_implies_skip m hist O (hspec ep hep) hraw
        simp [hsk, hraw, hQ.1]
      have hex0 : countEpP eps (fun ep => epIsExParty O ep && ((!uncO ep.endRound) &&
          decide (ep.endRound < pr_star))) = 0 := by
        refine countEpP_eq_zero_local eps _ (fun ep hep => ?_)
        by_contra hnt
        have hQ := Bool.eq_true_of_not_eq_false hnt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
        have hlt_ep : ep.endRound < ep_star.startRound := by
          by_cases heq : ep = ep_star
          · subst heq; omega
          · rcases rep_pairwise_trichotomy hpw hep hep_star heq with h1 | h2
            · exact h1
            · have := (hspec ep hep).1; omega
        have hraw := hmin_star ep hep hlt_ep
        have hsk := epRawOf_true_implies_skip m hist O (hspec ep hep) hraw
        rw [epIsExParty_ne_epIsSkipMain O ep hQ.1] at hsk; cases hsk
      omega
    let L_lo := (P_lt.filter (fun q => decide (q ≤ rS))).reverse
    let L_md := (P_lt.filter (fun q => decide (rS < q) && decide (q ≤ 2 * m))).reverse
    let L_hi := (P_lt.filter (fun q => decide (2 * m < q))).reverse
    have hsum_parts : P_lt.length = L_lo.length + L_md.length + L_hi.length := by
      dsimp only [L_lo, L_md, L_hi]
      simp only [List.length_reverse]
      clear * - hrS
      induction P_lt with
      | nil => rfl
      | cons a t ih =>
          simp only [List.filter_cons]
          by_cases h1 : a ≤ rS <;> by_cases h2 : a ≤ 2 * m
          · have hr : ¬ rS < a := by omega
            have hm : ¬ 2 * m < a := by omega
            simp only [decide_eq_true h1, decide_eq_false hr, decide_eq_false hm,
              Bool.false_and, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · exfalso; omega
          · have hr : rS < a := by omega
            have hm : ¬ 2 * m < a := by omega
            simp only [decide_eq_false h1, decide_eq_true hr, decide_eq_true h2,
              decide_eq_false hm, Bool.and_self, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · have hr : rS < a := by omega
            have hm : 2 * m < a := by omega
            simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_true hr,
              decide_eq_true hm, Bool.and_false, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
    have hlo_pw : L_lo.Pairwise (· < ·) := by
      rw [List.pairwise_reverse]; exact ((hP_pw.filter _).filter _).imp (fun h => h)
    have hmd_pw : L_md.Pairwise (· < ·) := by
      rw [List.pairwise_reverse]; exact ((hP_pw.filter _).filter _).imp (fun h => h)
    have hhi_pw : L_hi.Pairwise (· < ·) := by
      rw [List.pairwise_reverse]; exact ((hP_pw.filter _).filter _).imp (fun h => h)
    have hlo_tot : L_lo.length ≤ uOl + cOl := by
      have h1 := pairwise_lt_length_le_countPredBetween (fun r => uncO r || corO r) (Nat.zero_le rS)
        L_lo hlo_pw (fun q hq => by
          rw [List.mem_reverse] at hq
          rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
          rcases List.mem_filter.mp hq1 with ⟨hqP, _⟩
          have hs := hP_sub q hqP
          simp only [decide_eq_true_eq] at hq2
          refine ⟨hs.1, hq2, ?_⟩
          cases hu : uncO q
          · have hu' : uncOf π₀ x y hist O q = false := hu
            simp [corO, corOf, hs.2.2, hu']
          · simp)
      have h2 : countPredBetween (fun r => uncO r || corO r) 0 rS = uOl + cOl := by
        dsimp only [uOl, cOl, countPredBetween, uncO, corO]
        have hz : ∀ Q : Nat → Bool, countPredUp Q 0 = 0 := fun _ => rfl
        simp only [hz, Nat.sub_zero]
        exact countPredUp_disjoint_add _ _ _ rS
          (fun _ _ _ => ⟨fun h => Bool.or_eq_true_iff.mp h, fun h => Bool.or_eq_true_iff.mpr h⟩)
          (fun _ _ _ h => by
            rcases h with ⟨h1, h2⟩
            simp only [uncO, corO, corOf] at h1 h2
            simp [h1] at h2)
      omega
    have hmd_tot : L_md.length ≤ uOg + cOg := by
      have h1 := pairwise_lt_length_le_countPredBetween (fun r => uncO r || corO r) hrS L_md hmd_pw
        (fun q hq => by
          rw [List.mem_reverse] at hq
          rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
          rcases List.mem_filter.mp hq1 with ⟨hqP, _⟩
          have hs := hP_sub q hqP
          simp only [decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true] at hq2
          refine ⟨hq2.1, hq2.2, ?_⟩
          cases hu : uncO q
          · have hu' : uncOf π₀ x y hist O q = false := hu
            simp [corO, corOf, hs.2.2, hu']
          · simp)
      have h2 : countPredBetween (fun r => uncO r || corO r) rS (2 * m) = uOg + cOg := by
        dsimp only [uOg, cOg, countPredBetween, uncO, corO]
        have hcov : ∀ lim, countPredUp (fun r => uncOf π₀ x y hist O r || corOf π₀ x y hist O r) lim =
            countPredUp (uncOf π₀ x y hist O) lim + countPredUp (corOf π₀ x y hist O) lim := fun lim =>
          countPredUp_disjoint_add _ _ _ lim
            (fun _ _ _ => ⟨fun h => Bool.or_eq_true_iff.mp h, fun h => Bool.or_eq_true_iff.mpr h⟩)
            (fun _ _ _ h => by
              rcases h with ⟨h1, h2⟩
              simp [corOf, h1] at h2)
        have hm1 := countPredUp_mono (uncOf π₀ x y hist O) hrS
        have hm2 := countPredUp_mono (corOf π₀ x y hist O) hrS
        rw [hcov (2 * m), hcov rS]; omega
      omega
    by_cases hv1 : v_star < rS
    · left
      have hmd_cor : L_md.length ≤ cOg := pairwise_lt_length_le_countPredBetween corO hrS L_md hmd_pw
        (fun q hq => by
          rw [List.mem_reverse] at hq
          rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
          rcases List.mem_filter.mp hq1 with ⟨hqP, _⟩
          simp only [decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true] at hq2
          exact ⟨hq2.1, hq2.2, hv_above_cor q hqP (by omega)⟩)
      have hhi_cor : L_hi.length ≤ stO.c_1 := by
        refine le_trans (pairwise_lt_length_le_countPredBetween (fun r => corO r && decide (r < pr_star))
          (by omega : 2 * m ≤ 5 * m) L_hi hhi_pw (fun q hq => ?_)) hlt_cor_le
        rw [List.mem_reverse] at hq
        rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
        rcases List.mem_filter.mp hq1 with ⟨hqP, hq_lt⟩
        simp only [decide_eq_true_eq] at hq2 hq_lt
        exact ⟨hq2, by have := (hP_sub q hqP).2.1; omega,
          by simp [hv_above_cor q hqP (by omega), hq_lt]⟩
      omega
    · by_cases hv2 : v_star ≤ 2 * m
      · right; left
        have hlo_unc : L_lo.length ≤ uOl := pairwise_lt_length_le_countPredBetween uncO (Nat.zero_le rS)
          L_lo hlo_pw (fun q hq => by
            rw [List.mem_reverse] at hq
            rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
            rcases List.mem_filter.mp hq1 with ⟨hqP, _⟩
            simp only [decide_eq_true_eq] at hq2
            have hu : uncOf π₀ x y hist O q = true := by
              have hu' := hv_below q (by omega)
              simp only [hqP, decide_true] at hu'
              exact hu'.symm
            exact ⟨(hP_sub q hqP).1, hq2, hu⟩)
        have hhi_cor : L_hi.length ≤ stO.c_1 := by
          refine le_trans (pairwise_lt_length_le_countPredBetween (fun r => corO r && decide (r < pr_star))
            (by omega : 2 * m ≤ 5 * m) L_hi hhi_pw (fun q hq => ?_)) hlt_cor_le
          rw [List.mem_reverse] at hq
          rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
          rcases List.mem_filter.mp hq1 with ⟨hqP, hq_lt⟩
          simp only [decide_eq_true_eq] at hq2 hq_lt
          exact ⟨hq2, by have := (hP_sub q hqP).2.1; omega,
            by simp [hv_above_cor q hqP (by omega), hq_lt]⟩
        omega
      · right; right
        have hlo_unc : L_lo.length ≤ uOl := pairwise_lt_length_le_countPredBetween uncO (Nat.zero_le rS)
          L_lo hlo_pw (fun q hq => by
            rw [List.mem_reverse] at hq
            rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
            rcases List.mem_filter.mp hq1 with ⟨hqP, _⟩
            simp only [decide_eq_true_eq] at hq2
            have hu : uncOf π₀ x y hist O q = true := by
              have hu' := hv_below q (by omega)
              simp only [hqP, decide_true] at hu'
              exact hu'.symm
            exact ⟨(hP_sub q hqP).1, hq2, hu⟩)
        have hmd_unc : L_md.length ≤ uOg := pairwise_lt_length_le_countPredBetween uncO hrS L_md hmd_pw
          (fun q hq => by
            rw [List.mem_reverse] at hq
            rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
            rcases List.mem_filter.mp hq1 with ⟨hqP, _⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
            have hu : uncOf π₀ x y hist O q = true := by
              have hu' := hv_below q (by omega)
              simp only [hqP, decide_true] at hu'
              exact hu'.symm
            exact ⟨hq2.1, hq2.2, hu⟩)
        have hhi_tot : L_hi.length ≤ stO.m_1 + stO.c_1 := by
          have h1 := pairwise_lt_length_le_countPredBetween
            (fun r => (uncO r || corO r) && decide (r < pr_star))
            (by omega : 2 * m ≤ 5 * m) L_hi hhi_pw (fun q hq => by
              rw [List.mem_reverse] at hq
              rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
              rcases List.mem_filter.mp hq1 with ⟨hqP, hq_lt⟩
              simp only [decide_eq_true_eq] at hq2 hq_lt
              have huc : uncO q = true ∨ corO q = true := by
                cases hu : uncO q
                · have hu' : uncOf π₀ x y hist O q = false := hu
                  exact Or.inr (by simp [corO, corOf, (hP_sub q hqP).2.2, hu'])
                · exact Or.inl rfl
              exact ⟨hq2, by have := (hP_sub q hqP).2.1; omega, by
                rcases huc with h1 | h2
                · simp [uncO, h1, hq_lt]
                · simp [corO, h2, hq_lt]⟩)
          have h2 : countPredBetween (fun r => (uncO r || corO r) && decide (r < pr_star))
              (2 * m) (5 * m) =
              countPredBetween (fun r => uncO r && decide (r < pr_star)) (2 * m) (5 * m) +
              countPredBetween (fun r => corO r && decide (r < pr_star)) (2 * m) (5 * m) := by
            dsimp only [countPredBetween]
            have hc : ∀ lim, countPredUp (fun r => (uncO r || corO r) && decide (r < pr_star)) lim =
                countPredUp (fun r => uncO r && decide (r < pr_star)) lim +
                countPredUp (fun r => corO r && decide (r < pr_star)) lim := fun lim =>
              countPredUp_disjoint_add _ _ _ lim
                (fun r _ _ => ⟨fun h => by
                  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
                  rcases h with ⟨h1 | h2, h3⟩
                  · exact Or.inl (by simp [h1, h3])
                  · exact Or.inr (by simp [h2, h3]),
                  fun h => by
                    rcases h with h1 | h2
                    · rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hb⟩
                      simp [uncO, ha, hb]
                    · rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
                      simp [corO, ha, hb]⟩)
                (fun r _ _ h => by
                  rcases h with ⟨h1, h2⟩
                  rcases Bool.and_eq_true_iff.mp h1 with ⟨h1a, _⟩
                  rcases Bool.and_eq_true_iff.mp h2 with ⟨h2a, _⟩
                  have h1' : uncOf π₀ x y hist O r = true := h1a
                  simp [corO, corOf, h1'] at h2a)
            have hm1 := countPredUp_mono (fun r => uncO r && decide (r < pr_star))
              (by omega : 2 * m ≤ 5 * m)
            have hm2 := countPredUp_mono (fun r => corO r && decide (r < pr_star))
              (by omega : 2 * m ≤ 5 * m)
            rw [hc (5 * m), hc (2 * m)]; omega
          omega
        omega
  · left
    have hall : ∀ ep ∈ eps, epRawOf O ep = true := fun ep hep =>
      Bool.eq_true_of_not_eq_false (fun hf => hex ⟨ep, hep, hf⟩)
    have hz : ∀ P : Alg1RepEpoch → Bool, (∀ ep ∈ eps, P ep = false) → countEpP eps P = 0 :=
      fun P hP => countEpP_eq_zero_local eps P hP
    have hff : bothFF = 0 := hz _ (fun ep hep =>
      epIsSkipMain_ne_epIsBothFF O ep (epRawOf_true_implies_skip m hist O (hspec ep hep) (hall ep hep)))
    have hex0 : exOpp = 0 := hz _ (fun ep hep => by
      have hsk := epRawOf_true_implies_skip m hist O (hspec ep hep) (hall ep hep)
      cases h : epIsExParty O ep
      · rfl
      · exfalso; rw [epIsExParty_ne_epIsSkipMain O ep h] at hsk; cases hsk)
    have h1 : stO.u_fb_u = 0 := by
      dsimp only [stO, repPartyCounts]; exact hz _ (fun ep hep => by simp [hall ep hep])
    have h2 : stO.u_fb_c = 0 := by
      dsimp only [stO, repPartyCounts]; exact hz _ (fun ep hep => by simp [hall ep hep])
    have h3 : stO.c_fb_c = 0 := by
      dsimp only [stO, repPartyCounts]; exact hz _ (fun ep hep => by simp [hall ep hep])
    have h4 : stO.c_fb_u = 0 := by
      dsimp only [stO, repPartyCounts]; exact hz _ (fun ep hep => by simp [hall ep hep])
    omega

private theorem countEpP_exShort_le_skip {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (who : Party) :
    ∀ k : Nat, ∀ (l : List Alg1RepEpoch) (j0 jE : Nat) (p0 pE : Option Party),
      l.length ≤ k →
      RepEpochTiling j0 p0 l jE pE →
      (∀ ep ∈ l, RepEpochStepSpec m hist ep) →
      countEpP l (fun ep => epIsExParty who ep &&
        decide ((parseChain who hist ep.endRound).length ≤ m)) ≤
      countEpP l (epIsSkipMain who) + 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro l j0 jE p0 pE hlen htil hspec
      match l with
      | [] => simp [countEpP]
      | [ep] =>
          simp only [countEpP, List.countP_cons, List.countP_nil, Nat.zero_add]
          split_ifs <;> omega
      | ep₁ :: ep₂ :: rest =>
          rcases htil with ⟨rfl, rfl, hs2, hpx2, htil2⟩
          have hsp1 := hspec ep₁ List.mem_cons_self
          have hsp2 := hspec ep₂ (List.mem_cons_of_mem ep₁ List.mem_cons_self)
          by_cases hex1 : epIsExParty who ep₁ = true ∧
              (parseChain who hist ep₁.endRound).length ≤ m
          · have hhex : ep₁.endRound = ep₁.startRound + 2 ∧ ep₁.extraSpeaker = some who := by
              rcases hsp1 with ⟨h1 | h2, _, _, _, _, _, _, h2f, h1f⟩
              · exfalso
                have ha := (h1f (by omega)).1
                cases who <;> cases hA : ep₁.aSkipped <;> cases hB : ep₁.bSkipped <;>
                  simp [epIsExParty, ha, hA, hB] at hex1
              · refine ⟨by omega, ?_⟩
                rcases h2f (by omega) with ⟨_, _, hexB, hexA⟩
                cases who <;> cases hA : ep₁.aSkipped <;> cases hB : ep₁.bSkipped <;>
                  simp [epIsExParty, hA, hB] at hex1 hexA hexB <;> simp [*]
            have hsk2 : epIsSkipMain who ep₂ = true := by
              rw [epIsSkipMain_eq_epSkOf]
              rcases hsp2 with ⟨_, _, _, _, _, has, hbs, _⟩
              rw [hs2, Nat.add_sub_cancel, hpx2, hhex.2] at has hbs
              cases who
              · simp only [epSkOf, ↓reduceIte]; exact has.mpr (Or.inr ⟨rfl, hex1.2⟩)
              · simp only [epSkOf, reduceCtorEq, ↓reduceIte]; exact hbs.mpr (Or.inr ⟨rfl, hex1.2⟩)
            have hns1 : epIsSkipMain who ep₁ = false := epIsExParty_ne_epIsSkipMain who ep₁ hex1.1
            have hnx2 : epIsExParty who ep₂ = false := by
              cases h : epIsExParty who ep₂
              · rfl
              · exfalso; rw [epIsExParty_ne_epIsSkipMain who ep₂ h] at hsk2; cases hsk2
            have hsub := ih (k - 2) (by
              simp only [List.length_cons] at hlen; omega)
              rest (ep₂.endRound + 1) jE ep₂.extraSpeaker pE
              (by simp only [List.length_cons] at hlen; omega) htil2
              (fun ep hep => hspec ep (List.mem_cons_of_mem ep₁ (List.mem_cons_of_mem ep₂ hep)))
            simp only [countEpP, List.countP_cons] at hsub ⊢
            simp only [hex1.1, hex1.2, decide_true, Bool.and_self, ↓reduceIte,
              hnx2, Bool.false_and, Bool.false_eq_true, hns1, hsk2]
            omega
          · have hsub := ih (k - 1) (by
              simp only [List.length_cons] at hlen; omega)
              (ep₂ :: rest) (ep₁.endRound + 1) jE ep₁.extraSpeaker pE
              (by simp only [List.length_cons] at hlen ⊢; omega) ⟨hs2, hpx2, htil2⟩
              (fun ep hep => hspec ep (List.mem_cons_of_mem ep₁ hep))
            have hf1 : (epIsExParty who ep₁ &&
                decide ((parseChain who hist ep₁.endRound).length ≤ m)) = false := by
              cases h1 : epIsExParty who ep₁ <;> cases h2 : decide ((parseChain who hist ep₁.endRound).length ≤ m)
              · simp
              · simp
              · simp
              · exact absurd ⟨h1, decide_eq_true_eq.mp h2⟩ hex1
            dsimp only [countEpP] at hsub ⊢
            have hle_rhs : List.countP (epIsSkipMain who) (ep₂ :: rest) ≤
                List.countP (epIsSkipMain who) (ep₁ :: ep₂ :: rest) := by
              conv_rhs => rw [List.countP_cons]
              omega
            rw [List.countP_cons, hf1]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            clear * - hsub hle_rhs; omega

/-- Case-2b in-prefix extra-round vs uncorrupted-round threshold bounds (`heS'_fb_le` and
`heS'_fb_gt`). -/
theorem rep_case2b_ex_fb_bounds {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) (rEnd : Nat)
    (hrEnd : rEnd ≤ hist.length) (_hr2m : 2 * m ≤ rEnd) (who : Party)
    (eps : List Alg1RepEpoch) (jE : Nat) (pE : Option Party)
    (hpw : eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil : RepEpochTiling (2 * m + 1) none eps jE pE)
    (hbd : ∀ ep ∈ eps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ rEnd)
    (hspec : ∀ ep ∈ eps, RepEpochStepSpec m hist ep) :
    let st := repPartyCounts π₀ x y hist who eps
    let uTot := countPredUp (uncOf π₀ x y hist who) rEnd
    let bothTT := countEpP eps epIsBothTT
    let exOpp := countEpP eps (epIsExParty who.other)
    (uTot ≤ m → st.e_uu + st.e_cu ≤ bothTT + exOpp + 1) ∧
    (m + 1 ≤ uTot → st.e_uu + st.e_cu + m ≤ uTot + bothTT + exOpp + 1) := by
  intro st uTot bothTT exOpp
  let P_ex : Alg1RepEpoch → Bool := fun ep => epIsExParty who ep && uncOf π₀ x y hist who ep.endRound
  let P_A : Alg1RepEpoch → Bool := fun ep => P_ex ep &&
    decide ((parseChain who hist ep.endRound).length ≤ m)
  let P_B : Alg1RepEpoch → Bool := fun ep => P_ex ep &&
    !decide ((parseChain who hist ep.endRound).length ≤ m)
  have hsum_e : st.e_uu + st.e_cu = countEpP eps P_ex := by
    have hsp := countEpP_split eps P_ex (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
    dsimp only [st, repPartyCounts]
    have ha1 : countEpP eps (fun ep => epIsExParty who ep &&
        uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who ep.endRound) =
        countEpP eps (fun ep => P_ex ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
      apply countEpP_congr; intro ep _; simp only [P_ex]
      cases epIsExParty who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
        cases uncOf π₀ x y hist who ep.endRound <;> rfl
    have ha2 : countEpP eps (fun ep => epIsExParty who ep &&
        !uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who ep.endRound) =
        countEpP eps (fun ep => P_ex ep && !uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
      apply countEpP_congr; intro ep _; simp only [P_ex]
      cases epIsExParty who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
        cases uncOf π₀ x y hist who ep.endRound <;> rfl
    omega
  have hsplit_AB : countEpP eps P_ex = countEpP eps P_A + countEpP eps P_B :=
    countEpP_split eps P_ex (fun ep => decide ((parseChain who hist ep.endRound).length ≤ m))
  have hsk_eq : bothTT + exOpp = countEpP eps (epIsSkipMain who) := by
    rw [countEpP_split eps (epIsSkipMain who) epIsBothTT]
    congr 1 <;> apply countEpP_congr <;> intro ep _ <;>
      cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
      simp [epIsSkipMain, epIsBothTT, epIsExParty, Party.other, ha, hb]
  have hNA_le : countEpP eps P_A ≤ bothTT + exOpp + 1 := by
    rw [hsk_eq]
    refine le_trans (countEpP_le_of_imp
      (Q := fun ep => epIsExParty who ep && decide ((parseChain who hist ep.endRound).length ≤ m))
      (fun ep _ h => by
        simp only [P_A, P_ex, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.2⟩)) ?_
    exact countEpP_exShort_le_skip m hist who eps.length eps (2 * m + 1) jE none pE le_rfl htil hspec
  have hex_end_sp : ∀ ep ∈ eps, epIsExParty who ep = true →
      ep.endRound = ep.startRound + 2 ∧ speakerAt? hist ep.endRound = some who := by
    intro ep hep hex
    rcases hspec ep hep with ⟨h1 | h2, _, _, _, _, _, _, h2f, h1f⟩
    · exfalso
      have ha := (h1f (by omega)).1
      cases who <;> cases hA : ep.aSkipped <;> cases hB : ep.bSkipped <;>
        simp [epIsExParty, ha, hA, hB] at hex
    · rcases h2f (by omega) with ⟨_, hspE, hexB, hexA⟩
      refine ⟨by omega, ?_⟩
      rw [hspE]
      cases who <;> cases hA : ep.aSkipped <;> cases hB : ep.bSkipped <;>
        simp [epIsExParty, hA, hB] at hex hexA hexB <;> simp [*]
  have hB_spec : ∀ ep ∈ eps, P_B ep = true →
      m + 1 ≤ countPredUp (uncOf π₀ x y hist who) ep.endRound := by
    intro ep hep hB
    simp only [P_B, P_ex, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hB
    have hspE := (hex_end_sp ep hep hB.1.1).2
    have he_le : ep.endRound ≤ hist.length := Nat.le_trans (hbd ep hep).2 hrEnd
    rw [← uncOf_parseChain_len π₀ x y hist hn who he_le hspE hB.1.2]
    omega
  by_cases hBex : ∃ ep ∈ eps, P_B ep = true
  · have heps_bd : ∀ ep ∈ eps, ep.startRound ≤ ep.endRound := fun ep hep => by
      have := (hspec ep hep).1; omega
    have hfirst : ∀ (l : List Alg1RepEpoch), l.Pairwise (fun a b => a.endRound < b.startRound) →
        (∀ ep ∈ l, ep.startRound ≤ ep.endRound) → (∃ ep ∈ l, P_B ep = true) →
        ∃ ep_star ∈ l, P_B ep_star = true ∧
          ∀ ep ∈ l, ep.endRound < ep_star.startRound → P_B ep = false := by
      intro l hlp hlbd hex0
      induction l with
      | nil => rcases hex0 with ⟨_, hm, _⟩; cases hm
      | cons hd tl ih =>
          rw [List.pairwise_cons] at hlp
          cases hhd : P_B hd with
          | true =>
              refine ⟨hd, List.mem_cons_self, hhd, fun ep hep hlt => ?_⟩
              have := hlbd hd List.mem_cons_self
              have := hlbd ep hep
              rcases List.mem_cons.mp hep with rfl | htl
              · omega
              · have := hlp.1 ep htl; omega
          | false =>
              have hex_tl : ∃ ep ∈ tl, P_B ep = true := by
                rcases hex0 with ⟨e0, he0, hTe0⟩
                rcases List.mem_cons.mp he0 with rfl | htl
                · rw [hhd] at hTe0; cases hTe0
                · exact ⟨e0, htl, hTe0⟩
              rcases ih hlp.2 (fun e he => hlbd e (List.mem_cons_of_mem hd he)) hex_tl with
                ⟨ep_star, hep_star, hT_star, hmin_star⟩
              refine ⟨ep_star, List.mem_cons_of_mem hd hep_star, hT_star, fun ep hep hlt => ?_⟩
              rcases List.mem_cons.mp hep with rfl | htl
              · exact hhd
              · exact hmin_star ep htl hlt
    rcases hfirst eps hpw heps_bd hBex with ⟨ep_star, hep_star, hPB_star, hmin_star⟩
    have hm1_star := hB_spec ep_star hep_star hPB_star
    have hu_ge : m + 1 ≤ uTot := le_trans hm1_star
      (countPredUp_mono _ (hbd ep_star hep_star).2)
    have hrest_pw : ((eps.filter (fun ep => P_B ep && decide (ep_star.endRound < ep.endRound))).map
        (fun ep => ep.endRound)).Pairwise (· < ·) :=
      ep_filter_map_pairwise_lt eps _ (fun ep => ep.endRound) hpw
        (fun ep hep _ => ⟨heps_bd ep hep, le_rfl⟩)
    have hrest_le : countEpP eps (fun ep => P_B ep && decide (ep_star.endRound < ep.endRound)) ≤
        countPredBetween (uncOf π₀ x y hist who) ep_star.endRound rEnd := by
      have h1 := pairwise_lt_length_le_countPredBetween (uncOf π₀ x y hist who)
        (hbd ep_star hep_star).2
        ((eps.filter (fun ep => P_B ep && decide (ep_star.endRound < ep.endRound))).map
          (fun ep => ep.endRound))
        hrest_pw (fun r hr => by
          rw [List.mem_map] at hr
          rcases hr with ⟨ep, hep, rfl⟩
          rcases List.mem_filter.mp hep with ⟨hep', hQ⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, P_B, P_ex] at hQ
          exact ⟨hQ.2, (hbd ep hep').2, hQ.1.1.2⟩)
      have h2 : ((eps.filter (fun ep => P_B ep && decide (ep_star.endRound < ep.endRound))).map
          (fun ep => ep.endRound)).length =
          countEpP eps (fun ep => P_B ep && decide (ep_star.endRound < ep.endRound)) := by
        simp [countEpP, List.countP_eq_length_filter]
      omega
    have hPB_split : countEpP eps P_B ≤
        1 + countEpP eps (fun ep => P_B ep && decide (ep_star.endRound < ep.endRound)) := by
      have hsp := countEpP_split eps P_B (fun ep => decide (ep_star.endRound < ep.endRound))
      have hle1 : countEpP eps (fun ep => P_B ep && !decide (ep_star.endRound < ep.endRound)) ≤ 1 := by
        refine countEpP_le_one_of_unique eps _ ep_star hpw heps_bd (fun ep hep hQ => ?_)
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hQ
        by_contra hne
        rcases rep_pairwise_trichotomy hpw hep hep_star hne with h1 | h2
        · have hf := hmin_star ep hep h1
          rw [hQ.1] at hf; cases hf
        · have hbd' := heps_bd ep hep
          omega
      omega
    dsimp only [countPredBetween] at hrest_le
    refine ⟨fun hle => by omega, fun _ => by omega⟩
  · have hB0 : countEpP eps P_B = 0 := countEpP_eq_zero_local eps P_B (fun ep hep =>
      Bool.eq_false_of_not_eq_true (fun ht => hBex ⟨ep, hep, ht⟩))
    refine ⟨fun _ => by omega, fun hgt => by omega⟩

private theorem parseChain_bob_eq_prev {n : Nat} (hist : List (Alg1Entry n)) (r : Nat)
    (hr : 1 ≤ r) (hsp : speakerAt? hist r = some .bob) :
    parseChain .alice hist r = parseChain .alice hist (r - 1) := by
  dsimp only [parseChain]
  have hre : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hre]
  dsimp only [prevSameParty]
  rw [← hre, hsp]
  simp

private theorem out_epoch_after_rEnd_kills {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (rEnd : Nat) (_hrEnd : rEnd ≤ hist.length) (who : Party)
    (hgt : m + 1 ≤ countPredUp (uncOf π₀ x y hist who) rEnd)
    {ep : Alg1RepEpoch} (hep_le : ep.endRound ≤ hist.length)
    (hsp : RepEpochStepSpec m hist ep) (hs_gt : rEnd + 1 ≤ ep.startRound) :
    (epRawOf who ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) = false ∧
    (epIsSkipMain who ep && !epRawOf who ep &&
      uncOf π₀ x y hist who (ep.startRound - 1)) = false := by
  have hpr_bd := epPrimaryRound_bounds m hist who hsp
  have h1 : (epRawOf who ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) = false := by
    by_contra hnt
    have htr : (epRawOf who ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) = true :=
      Bool.eq_true_of_not_eq_false hnt
    rcases Bool.and_eq_true_iff.mp htr with ⟨hraw, hu⟩
    rcases hsp with ⟨_, hspA, hspB, har, hbr, _⟩
    have hplen : (parseChain who hist (epPrimaryRound who ep)).length ≤ m := by
      rw [← parseChain_epPrimaryRound_len hist who ep (by omega) hspA hspB]
      cases who
      · exact har.mp (by simpa [epRawOf] using hraw)
      · exact hbr.mp (by simpa [epRawOf] using hraw)
    have hu_len := uncOf_parseChain_len π₀ x y hist hn who (by omega) hpr_bd.2.2 hu
    have hmono := countPredUp_mono (uncOf π₀ x y hist who) (by omega : rEnd ≤ epPrimaryRound who ep)
    omega
  have h2 : (epIsSkipMain who ep && !epRawOf who ep &&
      uncOf π₀ x y hist who (ep.startRound - 1)) = false := by
    by_contra hnt
    have htr : (epIsSkipMain who ep && !epRawOf who ep &&
        uncOf π₀ x y hist who (ep.startRound - 1)) = true := Bool.eq_true_of_not_eq_false hnt
    rcases Bool.and_eq_true_iff.mp htr with ⟨hsk_nr, hu⟩
    rcases Bool.and_eq_true_iff.mp hsk_nr with ⟨hsk, hnr⟩
    have hnr' : epRawOf who ep = false := bang_eq_true hnr
    rw [epIsSkipMain_eq_epSkOf] at hsk
    have hprev_le : (parseChain who hist (ep.startRound - 1)).length ≤ m := by
      rcases hsp with ⟨_, _, _, _, _, has, hbs, _⟩
      cases who
      · simp only [epSkOf, ↓reduceIte] at hsk
        simp only [epRawOf, ↓reduceIte] at hnr'
        rcases has.mp hsk with hr | ⟨_, hl⟩
        · rw [hr] at hnr'; cases hnr'
        · exact hl
      · simp only [epSkOf, reduceCtorEq, ↓reduceIte] at hsk
        simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hnr'
        rcases hbs.mp hsk with hr | ⟨_, hl⟩
        · rw [hr] at hnr'; cases hnr'
        · exact hl
    have hus := uncOf_speaker π₀ x y hist who hu
    have hu_len := uncOf_parseChain_len π₀ x y hist hn who hus.2.1 hus.2.2 hu
    have hmono := countPredUp_mono (uncOf π₀ x y hist who) (by omega : rEnd ≤ ep.startRound - 1)
    omega
  exact ⟨h1, h2⟩

/-- Case-2b post-cutoff monotonicity bounds (`huA_gt_eff` and `huB_gt_eff`). -/
theorem rep_case2b_gt_eff {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (hm5 : 5 * m ≤ hist.length) (rEnd : Nat) (hr2m : 2 * m ≤ rEnd) (hrEnd : rEnd ≤ 5 * m)
    (who : Party) (strad : Bool) (remA remB remA_all remB_all : Nat)
    (pTail pAll : Option Party) (inEps outEps : List Alg1RepEpoch)
    (hrb : remB ≤ remA) (hra : remA ≤ 1)
    (hstrad_iff : strad = false ↔ remA = 0 ∧ remB = 0)
    (hpw_out : outEps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil_out : RepEpochTiling (rEnd + 1 - remA - remB) pTail outEps
      (5 * m + 1 - remA_all - remB_all) pAll)
    (hbd_out : ∀ ep ∈ outEps, rEnd + 1 - remA - remB ≤ ep.startRound ∧ ep.endRound ≤ 5 * m)
    (hspec_out : ∀ ep ∈ outEps, RepEpochStepSpec m hist ep)
    (htr1 : remA = 1 → remB = 0 → speakerAt? hist rEnd = some .alice)
    (htr2 : remA = 1 → remB = 1 →
      speakerAt? hist (rEnd - 1) = some .alice ∧ speakerAt? hist rEnd = some .bob)
    (hgt : m + 1 ≤ countPredUp (uncOf π₀ x y hist who) rEnd) :
    let inSt := repPartyCounts π₀ x y hist who inEps
    let allSt := repPartyCounts π₀ x y hist who (inEps ++ outEps)
    allSt.m_1 = inSt.m_1 ∧ allSt.c_fb_u = inSt.c_fb_u ∧
    ((strad = false ∧ allSt.u_fb_u = inSt.u_fb_u) ∨
     (strad = true ∧ allSt.u_fb_u ≤ inSt.u_fb_u + 1)) := by
  intro inSt allSt
  have hrEnd_pos : 1 ≤ rEnd := by
    by_contra h0
    have hr0 : rEnd = 0 := by omega
    subst hr0
    simp [countPredUp] at hgt
  have hhd_spec : ∀ hd : Alg1RepEpoch, hd ∈ outEps → hd.startRound = rEnd + 1 - remA - remB →
      RepEpochStepSpec m hist hd → hd.endRound ≤ hist.length →
      (epRawOf who hd && uncOf π₀ x y hist who (epPrimaryRound who hd)) = false ∧
      (epIsSkipMain who hd && !epRawOf who hd && !uncOf π₀ x y hist who (epPrimaryRound who hd) &&
        uncOf π₀ x y hist who (hd.startRound - 1)) = false := by
    intro hd _ hhs hsp hhe
    by_cases hgt_hd : rEnd + 1 ≤ hd.startRound
    · have hk := out_epoch_after_rEnd_kills π₀ x y m hist hn rEnd (by omega) who hgt hhe hsp hgt_hd
      refine ⟨hk.1, ?_⟩
      by_contra hnt
      have ht := Bool.eq_true_of_not_eq_false hnt
      rcases Bool.and_eq_true_iff.mp ht with ⟨h1, hu⟩
      rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
      rcases Bool.and_eq_true_iff.mp h2 with ⟨hsk, hnr⟩
      have hf : (epIsSkipMain who hd && !epRawOf who hd &&
          uncOf π₀ x y hist who (hd.startRound - 1)) = true := by simp [hsk, hnr, hu]
      rw [hk.2] at hf; cases hf
    · have ha1 : remA = 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : remB ≤ 1) with hb0 | hb1
      · have hs_eq : hd.startRound = rEnd := by omega
        have hspR := htr1 ha1 hb0
        have hm1 : (epRawOf who hd && uncOf π₀ x y hist who (epPrimaryRound who hd)) = false := by
          by_contra hnt
          rcases Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hnt) with ⟨hraw, hu⟩
          have hpr_bd := epPrimaryRound_bounds m hist who hsp
          rcases hsp with ⟨_, hspA, hspB, har, hbr, _⟩
          have hplen : (parseChain who hist (epPrimaryRound who hd)).length ≤ m := by
            rw [← parseChain_epPrimaryRound_len hist who hd (by omega) hspA hspB]
            cases who
            · exact har.mp (by simpa [epRawOf] using hraw)
            · exact hbr.mp (by simpa [epRawOf] using hraw)
          have hulen := uncOf_parseChain_len π₀ x y hist hn who (by omega) hpr_bd.2.2 hu
          have hge : rEnd ≤ epPrimaryRound who hd := by omega
          have hmono := countPredUp_mono (uncOf π₀ x y hist who) hge
          clear * - hgt hplen hulen hmono; omega
        have hcf : (epIsSkipMain who hd && !epRawOf who hd &&
            !uncOf π₀ x y hist who (epPrimaryRound who hd) &&
            uncOf π₀ x y hist who (hd.startRound - 1)) = false := by
          by_contra hnt
          rcases Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hnt) with ⟨h1, hu_p⟩
          rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, hnu_pr⟩
          rcases Bool.and_eq_true_iff.mp h2 with ⟨hsk, hnr⟩
          have hnr' : epRawOf who hd = false := bang_eq_true hnr
          rw [epIsSkipMain_eq_epSkOf] at hsk
          have hprev_le : (parseChain who hist (hd.startRound - 1)).length ≤ m := by
            rcases hsp with ⟨_, _, _, _, _, has, hbs, _⟩
            cases who
            · simp only [epSkOf, ↓reduceIte] at hsk; simp only [epRawOf, ↓reduceIte] at hnr'
              rcases has.mp hsk with hr | ⟨_, hl⟩
              · rw [hr] at hnr'; cases hnr'
              · exact hl
            · simp only [epSkOf, reduceCtorEq, ↓reduceIte] at hsk
              simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hnr'
              rcases hbs.mp hsk with hr | ⟨_, hl⟩
              · rw [hr] at hnr'; cases hnr'
              · exact hl
          have hus := uncOf_speaker π₀ x y hist who hu_p
          have hu_len := uncOf_parseChain_len π₀ x y hist hn who hus.2.1 hus.2.2 hu_p
          have hstep : countPredUp (uncOf π₀ x y hist who) rEnd =
              countPredUp (uncOf π₀ x y hist who) (rEnd - 1) +
              (if uncOf π₀ x y hist who rEnd then 1 else 0) :=
            countPredUp_pred_step _ hrEnd_pos
          rw [hs_eq] at hu_len hprev_le
          cases who
          · have hpr : epPrimaryRound .alice hd = hd.startRound := rfl
            rw [hpr, hs_eq] at hnu_pr
            have hnu_f : uncOf π₀ x y hist .alice rEnd = false := bang_eq_true hnu_pr
            simp [hnu_f] at hstep; clear * - hgt hu_len hprev_le hstep; omega
          · have huf : uncOf π₀ x y hist .bob rEnd = false := by
              cases h : uncOf π₀ x y hist .bob rEnd
              · rfl
              · have := (uncOf_speaker π₀ x y hist .bob h).2.2
                rw [hspR] at this; cases this
            simp [huf] at hstep; clear * - hgt hu_len hprev_le hstep; omega
        exact ⟨hm1, hcf⟩
      · have hs_eq : hd.startRound = rEnd - 1 := by omega
        rcases htr2 ha1 hb1 with ⟨hspA_r1, hspB_r⟩
        have hrEnd_ge2 : 2 ≤ rEnd := by
          by_contra hlt
          have h0 : rEnd - 1 = 0 := by omega
          rw [h0, speakerAt?] at hspA_r1; simp at hspA_r1
        have hm1 : (epRawOf who hd && uncOf π₀ x y hist who (epPrimaryRound who hd)) = false := by
          by_contra hnt
          rcases Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hnt) with ⟨hraw, hu⟩
          have hpr_bd := epPrimaryRound_bounds m hist who hsp
          rcases hsp with ⟨_, hspA, hspB, har, hbr, _⟩
          have hulen := uncOf_parseChain_len π₀ x y hist hn who (by omega) hpr_bd.2.2 hu
          cases who
          · have hpr : epPrimaryRound .alice hd = rEnd - 1 := by simp [epPrimaryRound, hs_eq]
            have hplen : (parseChain .alice hist rEnd).length ≤ m := by
              have hlen1 : hd.startRound + 1 = rEnd := by omega
              rw [← hlen1]; exact har.mp (by simpa [epRawOf] using hraw)
            rw [parseChain_bob_eq_prev hist rEnd hrEnd_pos hspB_r] at hplen
            have huf : uncOf π₀ x y hist .alice rEnd = false := by
              cases h : uncOf π₀ x y hist .alice rEnd
              · rfl
              · have := (uncOf_speaker π₀ x y hist .alice h).2.2
                rw [hspB_r] at this; cases this
            have hstep : countPredUp (uncOf π₀ x y hist .alice) rEnd =
                countPredUp (uncOf π₀ x y hist .alice) (rEnd - 1) := by
              have hc := countPredUp_pred_step (uncOf π₀ x y hist .alice) hrEnd_pos
              simp [huf] at hc; exact hc
            rw [hpr] at hulen; clear * - hgt hulen hplen hstep; omega
          · have hpr : epPrimaryRound .bob hd = rEnd := by
              dsimp only [epPrimaryRound]
              simp only [reduceCtorEq, ↓reduceIte, hs_eq]
              exact Nat.sub_add_cancel hrEnd_pos
            have hplen : (parseChain .bob hist rEnd).length ≤ m := by
              have hlen1 : hd.startRound + 1 = rEnd := by omega
              rw [← hlen1]; exact hbr.mp (by simpa [epRawOf] using hraw)
            rw [hpr] at hulen; clear * - hgt hulen hplen; omega
        have hcf : (epIsSkipMain who hd && !epRawOf who hd &&
            !uncOf π₀ x y hist who (epPrimaryRound who hd) &&
            uncOf π₀ x y hist who (hd.startRound - 1)) = false := by
          by_contra hnt
          rcases Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hnt) with ⟨h1, hu_p⟩
          rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, hnu_pr⟩
          rcases Bool.and_eq_true_iff.mp h2 with ⟨hsk, hnr⟩
          have hnr' : epRawOf who hd = false := bang_eq_true hnr
          rw [epIsSkipMain_eq_epSkOf] at hsk
          have hprev_le : (parseChain who hist (hd.startRound - 1)).length ≤ m := by
            rcases hsp with ⟨_, _, _, _, _, has, hbs, _⟩
            cases who
            · simp only [epSkOf, ↓reduceIte] at hsk; simp only [epRawOf, ↓reduceIte] at hnr'
              rcases has.mp hsk with hr | ⟨_, hl⟩
              · rw [hr] at hnr'; cases hnr'
              · exact hl
            · simp only [epSkOf, reduceCtorEq, ↓reduceIte] at hsk
              simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hnr'
              rcases hbs.mp hsk with hr | ⟨_, hl⟩
              · rw [hr] at hnr'; cases hnr'
              · exact hl
          have hus := uncOf_speaker π₀ x y hist who hu_p
          have hu_len := uncOf_parseChain_len π₀ x y hist hn who hus.2.1 hus.2.2 hu_p
          have hst1 : countPredUp (uncOf π₀ x y hist who) (rEnd - 1) =
              countPredUp (uncOf π₀ x y hist who) (rEnd - 2) +
              (if uncOf π₀ x y hist who (rEnd - 1) then 1 else 0) :=
            countPredUp_pred_step _ (by omega)
          have hst2 : countPredUp (uncOf π₀ x y hist who) rEnd =
              countPredUp (uncOf π₀ x y hist who) (rEnd - 1) +
              (if uncOf π₀ x y hist who rEnd then 1 else 0) :=
            countPredUp_pred_step _ hrEnd_pos
          have hs_sub : hd.startRound - 1 = rEnd - 2 := by omega
          rw [hs_sub] at hu_len hprev_le
          cases who
          · have hpr : epPrimaryRound .alice hd = rEnd - 1 := by simp [epPrimaryRound, hs_eq]
            rw [hpr] at hnu_pr
            have hnu_f : uncOf π₀ x y hist .alice (rEnd - 1) = false := bang_eq_true hnu_pr
            have huf : uncOf π₀ x y hist .alice rEnd = false := by
              cases h : uncOf π₀ x y hist .alice rEnd
              · rfl
              · have := (uncOf_speaker π₀ x y hist .alice h).2.2
                rw [hspB_r] at this; cases this
            simp [hnu_f, huf] at hst1 hst2; clear * - hgt hu_len hprev_le hst1 hst2; omega
          · have hpr : epPrimaryRound .bob hd = rEnd := by
              dsimp only [epPrimaryRound]
              simp only [reduceCtorEq, ↓reduceIte, hs_eq]
              exact Nat.sub_add_cancel hrEnd_pos
            rw [hpr] at hnu_pr
            have hnu_f : uncOf π₀ x y hist .bob rEnd = false := bang_eq_true hnu_pr
            have huf : uncOf π₀ x y hist .bob (rEnd - 1) = false := by
              cases h : uncOf π₀ x y hist .bob (rEnd - 1)
              · rfl
              · have := (uncOf_speaker π₀ x y hist .bob h).2.2
                rw [hspA_r1] at this; cases this
            simp [hnu_f, huf] at hst1 hst2; clear * - hgt hu_len hprev_le hst1 hst2; omega
        exact ⟨hm1, hcf⟩
  have happ := repPartyCounts_append π₀ x y hist who inEps outEps
  set outSt := repPartyCounts π₀ x y hist who outEps
  dsimp only [inSt, allSt, outSt] at happ ⊢
  cases outEps with
  | nil =>
      have hm0 : outSt.m_1 = 0 := rfl
      have hc0 : outSt.c_fb_u = 0 := rfl
      have hu0 : outSt.u_fb_u = 0 := rfl
      dsimp only [outSt] at hm0 hc0 hu0
      refine ⟨by clear * - happ hm0; omega, by clear * - happ hc0; omega, ?_⟩
      cases hs : strad
      · exact Or.inl ⟨rfl, by clear * - happ hu0; omega⟩
      · exact Or.inr ⟨rfl, by clear * - happ hu0; omega⟩
  | cons hd tl =>
      rcases htil_out with ⟨hhs, _, htil_tl⟩
      rw [List.pairwise_cons] at hpw_out
      have htl_gt : ∀ ep ∈ tl, rEnd + 1 ≤ ep.startRound := by
        intro ep hep
        have := hpw_out.1 ep hep
        have := (hspec_out hd List.mem_cons_self).1
        omega
      have hm1_hd := (hhd_spec hd List.mem_cons_self hhs (hspec_out hd List.mem_cons_self)
        (by have := (hbd_out hd List.mem_cons_self).2; omega))
      have hm1_tl : ∀ ep ∈ tl, (epIsSkipMain who ep && epRawOf who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep)) = false := fun ep hep => by
        have hk := out_epoch_after_rEnd_kills π₀ x y m hist hn rEnd (by omega) who hgt
          (by have := (hbd_out ep (List.mem_cons_of_mem hd hep)).2; omega)
          (hspec_out ep (List.mem_cons_of_mem hd hep)) (htl_gt ep hep)
        rw [Bool.and_assoc, hk.1, Bool.and_false]
      have hcf_tl : ∀ ep ∈ tl, (epIsSkipMain who ep && !epRawOf who ep &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep) &&
          uncOf π₀ x y hist who (ep.startRound - 1)) = false := fun ep hep => by
        have hk := out_epoch_after_rEnd_kills π₀ x y m hist hn rEnd (by omega) who hgt
          (by have := (hbd_out ep (List.mem_cons_of_mem hd hep)).2; omega)
          (hspec_out ep (List.mem_cons_of_mem hd hep)) (htl_gt ep hep)
        by_contra hnt
        rcases Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hnt) with ⟨h1, hu⟩
        rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
        rcases Bool.and_eq_true_iff.mp h2 with ⟨hsk, hnr⟩
        have hf : (epIsSkipMain who ep && !epRawOf who ep &&
            uncOf π₀ x y hist who (ep.startRound - 1)) = true := by simp [hsk, hnr, hu]
        rw [hk.2] at hf; cases hf
      have hm1_out : outSt.m_1 = 0 := by
        dsimp only [outSt, repPartyCounts]
        rw [countEpP_eq_zero_local (hd :: tl) _ (fun ep hep => by
          rcases List.mem_cons.mp hep with rfl | htl
          · rw [Bool.and_assoc, hm1_hd.1, Bool.and_false]
          · exact hm1_tl ep htl)]
      have hcf_out : outSt.c_fb_u = 0 := by
        dsimp only [outSt, repPartyCounts]
        rw [countEpP_eq_zero_local (hd :: tl) _ (fun ep hep => by
          rcases List.mem_cons.mp hep with rfl | htl
          · exact hm1_hd.2
          · exact hcf_tl ep htl)]
      have huf_tl0 : countEpP tl (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) &&
          uncOf π₀ x y hist who (ep.startRound - 1)) = 0 := by
        apply countEpP_eq_zero_local tl; intro ep hep
        have hk := out_epoch_after_rEnd_kills π₀ x y m hist hn rEnd (by omega) who hgt
          (by have := (hbd_out ep (List.mem_cons_of_mem hd hep)).2; omega)
          (hspec_out ep (List.mem_cons_of_mem hd hep)) (htl_gt ep hep)
        by_contra hnt
        rcases Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hnt) with ⟨h1, hu⟩
        rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
        rcases Bool.and_eq_true_iff.mp h2 with ⟨hsk, hnr⟩
        have hf : (epIsSkipMain who ep && !epRawOf who ep &&
            uncOf π₀ x y hist who (ep.startRound - 1)) = true := by simp [hsk, hnr, hu]
        rw [hk.2] at hf; cases hf
      have huf_le1 : outSt.u_fb_u ≤ 1 := by
        dsimp only [outSt, repPartyCounts]
        rw [countEpP, List.countP_cons]
        change countEpP tl _ + (if _ then 1 else 0) ≤ 1
        rw [huf_tl0, Nat.zero_add]
        split_ifs <;> omega
      dsimp only [outSt] at hm1_out hcf_out huf_le1
      refine ⟨by clear * - happ hm1_out; omega, by clear * - happ hcf_out; omega, ?_⟩
      cases hs : strad
      · obtain ⟨ha0, hb0⟩ := hstrad_iff.mp hs
        have hgt_hd : rEnd + 1 ≤ hd.startRound := by omega
        have hk_hd := out_epoch_after_rEnd_kills π₀ x y m hist hn rEnd (by omega) who hgt
          (by have := (hbd_out hd List.mem_cons_self).2; omega)
          (hspec_out hd List.mem_cons_self) hgt_hd
        have huf_out0 : outSt.u_fb_u = 0 := by
          dsimp only [outSt, repPartyCounts]
          rw [countEpP, List.countP_cons]
          change countEpP tl _ + (if _ then 1 else 0) = 0
          rw [huf_tl0, Nat.zero_add]
          by_contra hnz
          split_ifs at hnz with hc
          · rcases Bool.and_eq_true_iff.mp hc with ⟨h1, hu⟩
            rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
            rcases Bool.and_eq_true_iff.mp h2 with ⟨hsk, hnr⟩
            have hf : (epIsSkipMain who hd && !epRawOf who hd &&
                uncOf π₀ x y hist who (hd.startRound - 1)) = true := by simp [hsk, hnr, hu]
            rw [hk_hd.2] at hf; cases hf
          · omega
        dsimp only [outSt] at huf_out0
        exact Or.inl ⟨rfl, by clear * - happ huf_out0; omega⟩
      · exact Or.inr ⟨rfl, by clear * - happ huf_le1; omega⟩

/-- Case-2b tail-epoch feedback bounds (`hA_tail_fbu`, `hA_tail_fbc`, `hB_tail_fbu`,
`hB_tail_fbc`). -/
theorem rep_case2b_tail_fb_bounds {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (hm5 : 5 * m ≤ hist.length) (rEnd : Nat) (_hrEnd : rEnd ≤ 5 * m) (who : Party)
    (jOut jEnd : Nat) (hjOut : 1 ≤ jOut) (pTail pAll : Option Party)
    (inEps outEps : List Alg1RepEpoch)
    (hpw_out : outEps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil_out : RepEpochTiling jOut pTail outEps jEnd pAll)
    (hbd_out : ∀ ep ∈ outEps, jOut ≤ ep.startRound ∧ ep.endRound ≤ 5 * m)
    (hspec_out : ∀ ep ∈ outEps, RepEpochStepSpec m hist ep) :
    let inSt := repPartyCounts π₀ x y hist who inEps
    let allSt := repPartyCounts π₀ x y hist who (inEps ++ outEps)
    allSt.u_fb_u + allSt.c_fb_u + inSt.e_cu ≤ inSt.u_fb_u + inSt.c_fb_u + allSt.e_cu + 1 ∧
    allSt.u_fb_c + allSt.c_fb_c + inSt.e_uc + inSt.e_cc ≤
      inSt.u_fb_c + inSt.c_fb_c + allSt.e_uc + allSt.e_cc + 1 := by
  intro inSt allSt
  have happ := repPartyCounts_append π₀ x y hist who inEps outEps
  set outSt := repPartyCounts π₀ x y hist who outEps
  dsimp only [inSt, allSt, outSt] at happ ⊢
  cases outEps with
  | nil =>
      have h1 : outSt.u_fb_u = 0 := rfl
      have h2 : outSt.c_fb_u = 0 := rfl
      have h3 : outSt.u_fb_c = 0 := rfl
      have h4 : outSt.c_fb_c = 0 := rfl
      have h5 : outSt.e_cu = 0 := rfl
      have h6 : outSt.e_uc = 0 := rfl
      have h7 : outSt.e_cc = 0 := rfl
      dsimp only [outSt] at h1 h2 h3 h4 h5 h6 h7
      clear * - happ h1 h2 h3 h4 h5 h6 h7; omega
  | cons hd tl =>
      rw [List.pairwise_cons] at hpw_out
      have hpw_full : (hd :: tl).Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) :=
        List.pairwise_cons.mpr hpw_out
      have hfb_map : ∀ ep ∈ tl, epIsSkipMain who ep = true → epRawOf who ep = false →
          ∃ epPrev ∈ hd :: tl, epPrev.endRound + 1 = ep.startRound ∧
            epIsExParty who epPrev = true ∧
            (uncOf π₀ x y hist who epPrev.endRound = true →
              uncOf π₀ x y hist who (epPrimaryRound who epPrev) = false) ∧
            (parseChain who hist epPrev.endRound).length ≤ m := by
        intro ep hep hsk hnr
        rw [epIsSkipMain_eq_epSkOf] at hsk
        have hep_in : ep ∈ hd :: tl := List.mem_cons_of_mem hd hep
        rcases hspec_out ep hep_in with ⟨_, _, _, _, _, has, hbs, _⟩
        have hprev_len : ep.prevEx = some who ∧ (parseChain who hist (ep.startRound - 1)).length ≤ m := by
          cases who
          · simp only [epSkOf, ↓reduceIte] at hsk; simp only [epRawOf, ↓reduceIte] at hnr
            rcases has.mp hsk with hr | hp
            · rw [hr] at hnr; cases hnr
            · exact hp
          · simp only [epSkOf, reduceCtorEq, ↓reduceIte] at hsk
            simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hnr
            rcases hbs.mp hsk with hr | hp
            · rw [hr] at hnr; cases hnr
            · exact hp
        rcases repEpochTiling_prev_extra htil_out ep hep_in with ⟨hs0, _⟩ | ⟨epPrev, hpMem, hpe, hpx⟩
        · exfalso
          have hlt := hpw_out.1 ep hep
          have hst := htil_out.1
          have hbd_hd := (hspec_out hd List.mem_cons_self).1
          omega
        · have hpx_who : epPrev.extraSpeaker = some who := hpx.symm.trans hprev_len.1
          have hspP := hspec_out epPrev hpMem
          rcases hspec_out epPrev hpMem with ⟨hlP, hspA, hspB, _, _, _, _, h2P, h1P⟩
          have he2 : epPrev.endRound = epPrev.startRound + 2 := by
            rcases hlP with hl1 | hl2
            · have hex := (h1P (by omega)).2
              rw [hpx_who] at hex; cases hex
            · omega
          rcases h2P he2 with ⟨_, hspE, hexB, hexA⟩
          have hex_party : epIsExParty who epPrev = true := by
            cases who
            · rcases hexA.mp hpx_who with ⟨hb, ha⟩; simp [epIsExParty, ha, hb]
            · rcases hexB.mp hpx_who with ⟨ha, hb⟩; simp [epIsExParty, ha, hb]
          have hplen_end : (parseChain who hist epPrev.endRound).length ≤ m := by
            rw [← hpe, Nat.add_sub_cancel] at hprev_len; exact hprev_len.2
          have hnrP : epRawOf who epPrev = false := by
            cases hrp : epRawOf who epPrev
            · rfl
            · exfalso
              have := epRawOf_true_implies_skip m hist who hspP hrp
              rw [epIsExParty_ne_epIsSkipMain who epPrev hex_party] at this; cases this
          have hpr_gt := epRawOf_false_implies_gt m hist who (by
            have := (hbd_out epPrev hpMem).1; omega) hspP hnrP
          refine ⟨epPrev, hpMem, hpe, hex_party, fun huE => ?_, hplen_end⟩
          cases hu : uncOf π₀ x y hist who (epPrimaryRound who epPrev)
          · rfl
          · exfalso
            have hpr_bd := epPrimaryRound_bounds m hist who hspP
            have hle_end : epPrimaryRound who epPrev ≤ epPrev.endRound := hpr_bd.2.1
            have hu_len := uncOf_parseChain_len π₀ x y hist hn who
              (Nat.le_trans hle_end (Nat.le_trans (hbd_out epPrev hpMem).2 hm5)) hpr_bd.2.2 hu
            have hspE_who : speakerAt? hist epPrev.endRound = some who := by rw [hspE, hpx_who]
            have huE_len := uncOf_parseChain_len π₀ x y hist hn who
              (Nat.le_trans (hbd_out epPrev hpMem).2 hm5) hspE_who huE
            have hmono := countPredUp_mono (uncOf π₀ x y hist who) hle_end
            omega
      let Q_u : Alg1RepEpoch → Bool := fun ep =>
        epIsSkipMain who ep && !epRawOf who ep && uncOf π₀ x y hist who (ep.startRound - 1)
      let Q_c : Alg1RepEpoch → Bool := fun ep =>
        epIsSkipMain who ep && !epRawOf who ep && !uncOf π₀ x y hist who (ep.startRound - 1)
      have hsplit_u : outSt.u_fb_u + outSt.c_fb_u = countEpP (hd :: tl) Q_u := by
        dsimp only [outSt, repPartyCounts]
        have hsp := countEpP_split (hd :: tl) Q_u (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
        have ha1 : countEpP (hd :: tl) (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            uncOf π₀ x y hist who (epPrimaryRound who ep) &&
            uncOf π₀ x y hist who (ep.startRound - 1)) =
            countEpP (hd :: tl) (fun ep => Q_u ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
          apply countEpP_congr; intro ep _; simp only [Q_u]
          cases epIsSkipMain who ep <;> cases epRawOf who ep <;>
            cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
            cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
        have ha2 : countEpP (hd :: tl) (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            !uncOf π₀ x y hist who (epPrimaryRound who ep) &&
            uncOf π₀ x y hist who (ep.startRound - 1)) =
            countEpP (hd :: tl) (fun ep => Q_u ep && !uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
          apply countEpP_congr; intro ep _; simp only [Q_u]
          cases epIsSkipMain who ep <;> cases epRawOf who ep <;>
            cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
            cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
        omega
      have hsplit_c : outSt.u_fb_c + outSt.c_fb_c = countEpP (hd :: tl) Q_c := by
        dsimp only [outSt, repPartyCounts]
        have hsp := countEpP_split (hd :: tl) Q_c (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
        have ha1 : countEpP (hd :: tl) (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            uncOf π₀ x y hist who (epPrimaryRound who ep) &&
            !uncOf π₀ x y hist who (ep.startRound - 1)) =
            countEpP (hd :: tl) (fun ep => Q_c ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
          apply countEpP_congr; intro ep _; simp only [Q_c]
          cases epIsSkipMain who ep <;> cases epRawOf who ep <;>
            cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
            cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
        have ha2 : countEpP (hd :: tl) (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
            !uncOf π₀ x y hist who (epPrimaryRound who ep) &&
            !uncOf π₀ x y hist who (ep.startRound - 1)) =
            countEpP (hd :: tl) (fun ep => Q_c ep && !uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
          apply countEpP_congr; intro ep _; simp only [Q_c]
          cases epIsSkipMain who ep <;> cases epRawOf who ep <;>
            cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
            cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
        omega
      let Lu_l := (tl.filter Q_u).map (fun ep => ep.startRound - 1)
      let Lu_r := ((hd :: tl).filter (fun ep => epIsExParty who ep &&
        !uncOf π₀ x y hist who (epPrimaryRound who ep) &&
        uncOf π₀ x y hist who ep.endRound)).map (fun ep => ep.endRound)
      have hu_le : countEpP tl Q_u ≤ outSt.e_cu := by
        have hpw_l : Lu_l.Pairwise (· < ·) := by
          have hf := hpw_out.2.filter Q_u
          rw [List.pairwise_map]
          refine hf.imp_of_mem ?_
          intro e₁ e₂ he₁ _ hlt
          have he₁' := (List.mem_filter.mp he₁).1
          have h1 := (hspec_out e₁ (List.mem_cons_of_mem hd he₁')).1
          have hb1 := (hbd_out e₁ (List.mem_cons_of_mem hd he₁')).1
          omega
        have hpw_r : Lu_r.Pairwise (· < ·) := ep_filter_map_pairwise_lt (hd :: tl) _
          (fun ep => ep.endRound) hpw_full (fun ep hep _ => by
            have := (hspec_out ep hep).1; exact ⟨by omega, le_rfl⟩)
        have hsub : ∀ r ∈ Lu_l, r ∈ Lu_r := by
          intro r hr
          rw [List.mem_map] at hr
          rcases hr with ⟨ep, hep, rfl⟩
          rcases List.mem_filter.mp hep with ⟨hep', hQ⟩
          simp only [Q_u, Bool.and_eq_true] at hQ
          rcases hfb_map ep hep' hQ.1.1 (bang_eq_true hQ.1.2) with
            ⟨epPrev, hpMem, hpe, hexP, hnu_pr, _⟩
          have heq_r : epPrev.endRound = ep.startRound - 1 := by omega
          have huE : uncOf π₀ x y hist who epPrev.endRound = true := by rw [heq_r]; exact hQ.2
          rw [← heq_r, List.mem_map]
          refine ⟨epPrev, List.mem_filter.mpr ⟨hpMem, ?_⟩, rfl⟩
          simp [hexP, hnu_pr huE, huE]
        have hlen := pairwise_lt_sub_length_le Lu_r Lu_l hpw_l hpw_r hsub
        have hl1 : Lu_l.length = countEpP tl Q_u := by
          simp [Lu_l, countEpP, List.countP_eq_length_filter]
        have hl2 : Lu_r.length = outSt.e_cu := by
          dsimp only [outSt, repPartyCounts]
          simp [Lu_r, countEpP, List.countP_eq_length_filter]
        omega
      let Lc_l := (tl.filter Q_c).map (fun ep => ep.startRound - 1)
      let Lc_r := ((hd :: tl).filter (fun ep => epIsExParty who ep &&
        !uncOf π₀ x y hist who ep.endRound)).map (fun ep => ep.endRound)
      have hc_le : countEpP tl Q_c ≤ outSt.e_uc + outSt.e_cc := by
        have hpw_l : Lc_l.Pairwise (· < ·) := by
          have hf := hpw_out.2.filter Q_c
          rw [List.pairwise_map]
          refine hf.imp_of_mem ?_
          intro e₁ e₂ he₁ _ hlt
          have he₁' := (List.mem_filter.mp he₁).1
          have h1 := (hspec_out e₁ (List.mem_cons_of_mem hd he₁')).1
          have hb1 := (hbd_out e₁ (List.mem_cons_of_mem hd he₁')).1
          omega
        have hpw_r : Lc_r.Pairwise (· < ·) := ep_filter_map_pairwise_lt (hd :: tl) _
          (fun ep => ep.endRound) hpw_full (fun ep hep _ => by
            have := (hspec_out ep hep).1; exact ⟨by omega, le_rfl⟩)
        have hsub : ∀ r ∈ Lc_l, r ∈ Lc_r := by
          intro r hr
          rw [List.mem_map] at hr
          rcases hr with ⟨ep, hep, rfl⟩
          rcases List.mem_filter.mp hep with ⟨hep', hQ⟩
          simp only [Q_c, Bool.and_eq_true, Bool.not_eq_true'] at hQ
          rcases hfb_map ep hep' hQ.1.1 hQ.1.2 with ⟨epPrev, hpMem, hpe, hexP, _, _⟩
          have heq_r : epPrev.endRound = ep.startRound - 1 := by omega
          have hnuE : (!uncOf π₀ x y hist who epPrev.endRound) = true := by rw [heq_r]; simp [hQ.2]
          rw [← heq_r, List.mem_map]
          exact ⟨epPrev, List.mem_filter.mpr ⟨hpMem, by simp [hexP, hnuE]⟩, rfl⟩
        have hlen := pairwise_lt_sub_length_le Lc_r Lc_l hpw_l hpw_r hsub
        have hl1 : Lc_l.length = countEpP tl Q_c := by
          simp [Lc_l, countEpP, List.countP_eq_length_filter]
        have hl2 : Lc_r.length = outSt.e_uc + outSt.e_cc := by
          have hsp := countEpP_split (hd :: tl)
            (fun ep => epIsExParty who ep && !uncOf π₀ x y hist who ep.endRound)
            (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
          have ha1 : countEpP (hd :: tl) (fun ep => (epIsExParty who ep &&
              !uncOf π₀ x y hist who ep.endRound) && uncOf π₀ x y hist who (epPrimaryRound who ep)) =
              outSt.e_uc := by
            dsimp only [outSt, repPartyCounts]; apply countEpP_congr; intro ep _
            cases epIsExParty who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
              cases uncOf π₀ x y hist who ep.endRound <;> rfl
          have ha2 : countEpP (hd :: tl) (fun ep => (epIsExParty who ep &&
              !uncOf π₀ x y hist who ep.endRound) && !uncOf π₀ x y hist who (epPrimaryRound who ep)) =
              outSt.e_cc := by
            dsimp only [outSt, repPartyCounts]; apply countEpP_congr; intro ep _
            cases epIsExParty who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
              cases uncOf π₀ x y hist who ep.endRound <;> rfl
          have hl' : Lc_r.length = countEpP (hd :: tl) (fun ep => epIsExParty who ep &&
              !uncOf π₀ x y hist who ep.endRound) := by
            simp [Lc_r, countEpP, List.countP_eq_length_filter]
          omega
        omega
      have hu_hd : countEpP (hd :: tl) Q_u ≤ countEpP tl Q_u + 1 := by
        simp only [countEpP, List.countP_cons]; split_ifs <;> omega
      have hc_hd : countEpP (hd :: tl) Q_c ≤ countEpP tl Q_c + 1 := by
        simp only [countEpP, List.countP_cons]; split_ifs <;> omega
      dsimp only [outSt] at hsplit_u hsplit_c hu_le hc_le
      clear * - happ hsplit_u hsplit_c hu_le hc_le hu_hd hc_hd; omega

private theorem pairwise_gt_filter_add_le_count :
    ∀ (L : List Nat) (a m : Nat), L.Pairwise (· > ·) → a ≤ m →
      (L.filter (fun q => decide (a + (L.filter (fun r => decide (r ≤ q))).length ≤ m))).length =
        min L.length (m - a)
  | [], a, m, _, ham => by simp
  | hd :: tl, a, m, hpw, ham => by
      rw [List.pairwise_cons] at hpw
      have ih := pairwise_gt_filter_add_le_count tl a m hpw.2 ham
      have hsub : ∀ q ∈ tl, (hd :: tl).filter (fun r => decide (r ≤ q)) =
          tl.filter (fun r => decide (r ≤ q)) := by
        intro q hq
        have hngt : ¬ hd ≤ q := by have := hpw.1 q hq; omega
        simp [List.filter_cons, hngt]
      have hhead : (hd :: tl).filter (fun r => decide (r ≤ hd)) = hd :: tl :=
        List.filter_eq_self.mpr (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | htl
          · exact decide_eq_true le_rfl
          · exact decide_eq_true (Nat.le_of_lt (hpw.1 r htl)))
      have hcongr : tl.filter (fun q =>
          decide (a + ((hd :: tl).filter (fun r => decide (r ≤ q))).length ≤ m)) =
          tl.filter (fun q => decide (a + (tl.filter (fun r => decide (r ≤ q))).length ≤ m)) :=
        List.filter_congr (fun q hq => by rw [hsub q hq])
      rw [List.filter_cons, hhead, hcongr]
      by_cases hfit : a + (hd :: tl).length ≤ m
      · have hfit' : a + (tl.length + 1) ≤ m := by simpa only [List.length_cons] using hfit
        simp only [hfit', decide_true, ↓reduceIte, List.length_cons] at ih ⊢
        omega
      · have hfit' : ¬ (a + (tl.length + 1) ≤ m) := by simpa only [List.length_cons] using hfit
        simp only [hfit', decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢
        omega

/-- Case-2b cutoff chain threshold dichotomy (`hd_disj`). -/
theorem rep_case2b_hd_disj {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (S : Party) (uncS : Nat → Bool) (rEnd : Nat)
    (P_S : List Nat) (hP_eq : P_S = parseChain S hist (bestPrefixIndex S hist))
    (hP_pw : P_S.Pairwise (· > ·))
    (_hv_below : ∀ q ≤ rEnd, decide (q ∈ P_S) = uncS q)
    (hu_eq : countPredUp uncS rEnd = (P_S.filter (fun q => decide (q ≤ rEnd))).length) :
    let uS_tot := countPredUp uncS rEnd
    let d_out := (P_S.filter (fun q => decide (rEnd < q))).length
    let d_out_leM := (P_S.filter (fun q =>
      decide (rEnd < q ∧ (parseChain S hist q).length ≤ m))).length
    d_out_leM ≤ d_out ∧
    (m + 1 ≤ uS_tot → d_out_leM = 0) ∧
    (uS_tot ≤ m → uS_tot + d_out_leM ≤ m ∧ (d_out_leM = d_out ∨ uS_tot + d_out_leM = m)) := by
  intro uS_tot d_out d_out_leM
  have hle_bd : d_out_leM ≤ d_out := by
    dsimp only [d_out_leM, d_out]
    exact filter_length_le_of_imp P_S _ _ (fun q _ h => by
      simp only [decide_eq_true_eq] at h ⊢; exact h.1)
  let L_out := P_S.filter (fun q => decide (rEnd < q))
  have hlen_eq : ∀ q ∈ L_out, (parseChain S hist q).length =
      uS_tot + (L_out.filter (fun r => decide (r ≤ q))).length := by
    intro q hq
    rcases List.mem_filter.mp hq with ⟨hqP, hq_gt⟩
    simp only [decide_eq_true_eq] at hq_gt
    have hqP' : q ∈ parseChain S hist (bestPrefixIndex S hist) := hP_eq ▸ hqP
    have hsub_q := parseFrom_subset_le S hist (prevSameParty hist S (bestPrefixIndex S hist)) q hqP'
    have hpq : prevSameParty hist S q = q :=
      prevSameParty_eq_of_speaker_local hist S q hsub_q.1 hsub_q.2.2.2
    have hpw_q : (parseChain S hist q).Pairwise (· > ·) :=
      parseFrom_strictly_decreasing S hist (prevSameParty hist S q)
    have hrev_q : (parseChain S hist q).reverse.Pairwise (· < ·) := by
      rw [List.pairwise_reverse]; exact hpw_q.imp (fun h => h)
    let P_le_q := P_S.filter (fun r => decide (r ≤ q))
    have hrev_pq : P_le_q.reverse.Pairwise (· < ·) := by
      rw [List.pairwise_reverse]; exact (hP_pw.filter _).imp (fun h => h)
    have hiff := parseFrom_mem_le_iff S hist (prevSameParty hist S (bestPrefixIndex S hist)) q hqP'
    have h1 : ∀ r ∈ (parseChain S hist q).reverse, r ∈ P_le_q.reverse := by
      intro r hr
      rw [List.mem_reverse] at hr ⊢
      dsimp only [parseChain] at hr
      rw [hpq] at hr
      have hrl := (parseFrom_subset_le S hist q r hr).2.1
      have hrP : r ∈ P_S := by rw [hP_eq]; exact (hiff r hrl).mpr hr
      exact List.mem_filter.mpr ⟨hrP, decide_eq_true hrl⟩
    have h2 : ∀ r ∈ P_le_q.reverse, r ∈ (parseChain S hist q).reverse := by
      intro r hr
      rw [List.mem_reverse] at hr ⊢
      rcases List.mem_filter.mp hr with ⟨hrP, hrl⟩
      have hrl' := decide_eq_true_eq.mp hrl
      have hrP' : r ∈ parseChain S hist (bestPrefixIndex S hist) := hP_eq ▸ hrP
      dsimp only [parseChain]
      rw [hpq]
      exact (hiff r hrl').mp hrP'
    have hl1 := pairwise_lt_sub_length_le _ _ hrev_q hrev_pq h1
    have hl2 := pairwise_lt_sub_length_le _ _ hrev_pq hrev_q h2
    simp only [List.length_reverse] at hl1 hl2
    have hsplit_q : P_le_q.length =
        (P_S.filter (fun r => decide (r ≤ rEnd))).length +
        (L_out.filter (fun r => decide (r ≤ q))).length := by
      have haux : ∀ P : List Nat,
          (P.filter (fun r => decide (r ≤ q))).length =
            (P.filter (fun r => decide (r ≤ rEnd))).length +
            (P.filter (fun r => decide (rEnd < r) && decide (r ≤ q))).length := by
        intro P
        clear * - hq_gt
        induction P with
        | nil => rfl
        | cons a t ih =>
            simp only [List.filter_cons]
            by_cases h1 : a ≤ rEnd <;> by_cases h2 : a ≤ q <;> by_cases h3 : rEnd < a <;>
              simp [h1, h2, h3, List.length_cons] <;> omega
      dsimp only [P_le_q, L_out]
      rw [list_filter_filter_length]
      exact haux P_S
    omega
  have hd_eq : d_out_leM =
      (L_out.filter (fun q =>
        decide (uS_tot + (L_out.filter (fun r => decide (r ≤ q))).length ≤ m))).length := by
    have h1 : d_out_leM = (L_out.filter (fun q => decide ((parseChain S hist q).length ≤ m))).length := by
      dsimp only [d_out_leM, L_out]
      rw [list_filter_filter_length]
      congr 1; apply List.filter_congr; intro q _; simp [Bool.decide_and]
    rw [h1]
    congr 1
    exact List.filter_congr (fun q hq => by rw [hlen_eq q hq])
  refine ⟨hle_bd, fun hm_gt => ?_, fun hm_le => ?_⟩
  · rw [hd_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q _ hq
    simp only [decide_eq_true_eq] at hq
    omega
  · have hc := pairwise_gt_filter_add_le_count L_out uS_tot m (hP_pw.filter _) hm_le
    rw [hd_eq, hc]
    have hl_out : L_out.length = d_out := rfl
    omega

end PNP.BEGY19RepairedNextClosureCore
