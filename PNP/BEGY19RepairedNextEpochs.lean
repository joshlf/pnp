/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19RepairedNextEpochsCore
import PNP.BEGY19RepairedNextFarkas
import PNP.BEGY19RepairedNextFarkasCase2

/-!
# Repaired `Next'` Epoch Potentials & Case-1 / Case-2b Impossibility (BEGY '19 §4)

Establishes the exact signed potential invariants (`phiBonus`, `kGlobBonus`), `L = 1` extra-round
bound, symmetric Alice/Bob skip-chain inequalities, earliest `!oRaw` dichotomy, and Case-1
(`w* ≤ 2m`) / Case-2b (`w* > 2m`) impossibility theorems `case1_rep_impossible` and
`case2b_rep_impossible` for repaired `alg1RepNext` (`[BEGY-E5]` and `[BEGY-E5b]`).

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextEpochs

open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore
open PNP.BEGY19RepairedNextEpochsCore
open PNP.BEGY19RepairedNextFarkas
open PNP.BEGY19RepairedNextFarkasCase2

/-! ## Section 1: Transcript Step Laws, Potentials (`Phi`, `PhiDual`, `kGlob`), & `L = 1` -/

/-- Monotonicity of `impliedTranscript` length across rounds. -/
theorem impliedTranscript_length_mono {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) {a b : Nat} (hab : a ≤ b) :
    (impliedTranscript π₀ x y hist a).length ≤ (impliedTranscript π₀ x y hist b).length :=
  tempTranscriptOf_length_mono hist (isUncorruptedBoth π₀ x y hist) hab

/-- Party-indexed uncorruptedness indicator at round `r`. -/
def uncOf {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) (who : Party) (r : Nat) : Bool :=
  if who = .alice then isUncorruptedAlice π₀ x hist r else isUncorruptedBob π₀ y hist r

/-- Party-indexed corruptedness indicator at round `r`: `speakerAt? hist r = some who ∧ ¬unc`. -/
def corOf {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) (who : Party) (r : Nat) : Bool :=
  decide (speakerAt? hist r = some who) && !uncOf π₀ x y hist who r

/-- Party-indexed `ownNext` bit function (`aliceBit x` or `bobBit y`). -/
def ownNextOf {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y) (who : Party) :
    List Bool → Bool :=
  if who = .alice then π₀.aliceBit x else π₀.bobBit y

private theorem uncOf_eq_trace {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (who : Party) (r : Nat) :
    uncOf π₀ x y hist who r =
      (partyTraceAux π₀ who (ownNextOf π₀ x y who) hist hist.length).1 r := by
  cases who <;> rfl

/-- Uncorruptedness of `who` agrees with `isUncorruptedBoth` whenever `speakerAt? hist r = some who`. -/
theorem isUncorruptedBoth_eq_of_speaker {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (r : Nat) (who : Party)
    (hsp : speakerAt? hist r = some who) :
    isUncorruptedBoth π₀ x y hist r = uncOf π₀ x y hist who r := by
  dsimp only [isUncorruptedBoth, gUnion, uncOf]
  cases who with
  | alice =>
      simp only [↓reduceIte]
      cases hb : isUncorruptedBob π₀ y hist r with
      | false => simp
      | true =>
          have hs := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist hist.length).1 r hb).2.2
          rw [hsp] at hs
          cases hs
  | bob =>
      simp only [reduceCtorEq, ↓reduceIte]
      cases ha : isUncorruptedAlice π₀ x hist r with
      | false => simp
      | true =>
          have hs := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist hist.length).1 r ha).2.2
          rw [hsp] at hs
          cases hs

private theorem prevSameParty_eq_of_speaker {n : Nat} (hist : List (Alg1Entry n)) (who : Party)
    (r : Nat) (hr : 0 < r) (hsp : speakerAt? hist r = some who) :
    prevSameParty hist who r = r := by
  have hre : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hre]
  dsimp only [prevSameParty]
  rw [← hre, hsp]
  simp

private theorem prevSameParty_step_ne {n : Nat} (hist : List (Alg1Entry n)) (who oth : Party)
    (r : Nat) (hr : 0 < r) (hsp : speakerAt? hist r = some oth) (hne : oth ≠ who) :
    prevSameParty hist who r = prevSameParty hist who (r - 1) := by
  have hre : r = (r - 1) + 1 := by omega
  conv_lhs => rw [hre]
  dsimp only [prevSameParty]
  rw [← hre, hsp]
  simp [hne]

private theorem parseChain_other_eq_of_good {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    {k : Nat} (hk : k + 1 ≤ hist.length) (who : Party)
    (hsp : speakerAt? hist (k + 1) = some who)
    (hprev_ok : (decide (prevOpposite hist (k + 1) = 0) ||
        isUncorruptedBoth π₀ x y hist (prevOpposite hist (k + 1))) = true) :
    ∀ j ≤ k, decide (j ∈ parseChain who.other hist k) =
      (partyTraceAux π₀ who.other (ownNextOf π₀ x y who.other) hist hist.length).1 j := by
  intro j hj
  have hp_def : prevOpposite hist (k + 1) = prevSameParty hist who.other k := by
    dsimp only [prevOpposite]; rw [hsp]; rfl
  rcases Bool.or_eq_true_iff.mp hprev_ok with hp0 | hpg
  · exact parseChain_prevSameParty_zero π₀ who.other _ hist
      (by rw [← hp_def]; exact decide_eq_true_eq.mp hp0) j hj
  · rw [hp_def] at hpg
    have hpt : (partyTraceAux π₀ who.other (ownNextOf π₀ x y who.other) hist hist.length).1
        (prevSameParty hist who.other k) = true := by
      dsimp only [isUncorruptedBoth, gUnion] at hpg
      rcases Bool.or_eq_true_iff.mp hpg with hA | hB
      · cases who with
        | bob =>
            change isUncorruptedAlice π₀ x hist (prevSameParty hist Party.bob.other k) = true
            exact hA
        | alice =>
            have hspA := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist
              hist.length).1 _ hA).2.2
            have hps := prevSameParty_mem_spec hist .bob k
            rcases hps with ⟨_, h0 | ⟨_, _, hpsB⟩, _⟩
            · have hg0 := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist
                hist.length).1 _ hA).1
              have hp_eq : prevSameParty hist Party.alice.other k = prevSameParty hist .bob k := rfl
              rw [hp_eq] at hg0; omega
            · have hp_eq : prevSameParty hist Party.alice.other k = prevSameParty hist .bob k := rfl
              rw [hp_eq, hpsB] at hspA; simp at hspA
      · cases who with
        | alice =>
            change isUncorruptedBob π₀ y hist (prevSameParty hist Party.alice.other k) = true
            exact hB
        | bob =>
            have hspB := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist
              hist.length).1 _ hB).2.2
            have hps := prevSameParty_mem_spec hist .alice k
            rcases hps with ⟨_, h0 | ⟨_, _, hpsA⟩, _⟩
            · have hg0 := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist
                hist.length).1 _ hB).1
              have hp_eq : prevSameParty hist Party.bob.other k = prevSameParty hist .alice k := rfl
              rw [hp_eq] at hg0; omega
            · have hp_eq : prevSameParty hist Party.bob.other k = prevSameParty hist .alice k := rfl
              rw [hp_eq, hpsA] at hspB; simp at hspB
    exact parseChain_prevSameParty_uncorrupted π₀ who.other _ hist hn (by omega) rfl hpt j hj

private theorem partyTraceAux_accept_impliedTranscript_msg {n : Nat} {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (x : X) (y : Y) (hist : List (Alg1Entry n))
    (hn : hist.length ≤ n) {k : Nat} (hk : k + 1 ≤ hist.length) (who : Party)
    (hsp : speakerAt? hist (k + 1) = some who)
    (hgood : isGoodSet hist (isUncorruptedBoth π₀ x y hist) (k + 1) = true) :
    ∃ link : Fin (n + 1),
      msgAt? hist (k + 1) = some (LargeMsg.valid link
        (if π₀.turn (impliedTranscript π₀ x y hist k) = who ∧
            (impliedTranscript π₀ x y hist k).length < π₀.len
         then .bit (ownNextOf π₀ x y who (impliedTranscript π₀ x y hist k))
         else .empty)) := by
  dsimp only [isGoodSet] at hgood
  rcases Bool.and_eq_true_iff.mp hgood with ⟨hunc_k1, hprev_ok⟩
  rw [isUncorruptedBoth_eq_of_speaker π₀ x y hist (k + 1) who hsp, uncOf_eq_trace] at hunc_k1
  have hown_acc : (partyTraceAux π₀ who (ownNextOf π₀ x y who) hist (k + 1)).1 (k + 1) = true := by
    rw [← partyTraceAux_mono π₀ who (ownNextOf π₀ x y who) hist hist.length (k + 1) (k + 1)
      hk le_rfl]
    exact hunc_k1
  rcases (partyTraceAux_accept_iff π₀ who (ownNextOf π₀ x y who) hist k).mp hown_acc with ⟨_, hmsg⟩
  have hother := parseChain_other_eq_of_good π₀ x y hist hn hk who hsp hprev_ok
  have ht_eq : tempTranscriptOf hist
      (gUnion (partyTraceAux π₀ who (ownNextOf π₀ x y who) hist k).1
        (fun j => decide (j ∈ parseChain who.other hist k))) k =
      impliedTranscript π₀ x y hist k := by
    apply tempTranscriptOf_congr
    intro j _ hj2
    dsimp only [gUnion, isUncorruptedBoth]
    rw [← partyTraceAux_mono π₀ who (ownNextOf π₀ x y who) hist hist.length k j (by omega) hj2,
      hother j hj2]
    cases who
    · rfl
    · exact Bool.or_comm _ _
  have hprev_len : (partyTraceAux π₀ who (ownNextOf π₀ x y who) hist k).2 ≤ n :=
    le_trans (partyTraceAux_spec π₀ who (ownNextOf π₀ x y who) hist k).2.1 (by omega)
  refine ⟨⟨(partyTraceAux π₀ who (ownNextOf π₀ x y who) hist k).2,
    Nat.lt_succ_of_le hprev_len⟩, ?_⟩
  rw [hmsg]
  dsimp only [partyExpectedMsg]
  simp only [hprev_len, ↓reduceDIte, ht_eq]

/-- Exact single-round growth law for `(impliedTranscript π₀ x y hist r).length` when
`(impliedTranscript π₀ x y hist (r - 1)).length < π₀.len`. -/
theorem impliedTranscript_length_step {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) {r : Nat}
    (_hr0 : 0 < r) (hr : r ≤ hist.length) (who : Party)
    (hsp : speakerAt? hist r = some who)
    (hlt : (impliedTranscript π₀ x y hist (r - 1)).length < π₀.len) :
    let uncOpp := decide (prevOpposite hist r = 0) || isUncorruptedBoth π₀ x y hist (prevOpposite hist r)
    let uncOwn := uncOf π₀ x y hist who r
    let turnMatch := decide (((impliedTranscript π₀ x y hist (r - 1)).length % 2 = 0) ↔ who = .alice)
    (impliedTranscript π₀ x y hist r).length =
      (impliedTranscript π₀ x y hist (r - 1)).length +
        if (uncOwn && uncOpp && turnMatch) = true then 1 else 0 := by
  intro uncOpp uncOwn turnMatch
  have hgood_eq : isGoodSet hist (isUncorruptedBoth π₀ x y hist) r = (uncOwn && uncOpp) := by
    dsimp only [isGoodSet]
    rw [isUncorruptedBoth_eq_of_speaker π₀ x y hist r who hsp]
  have hturn_eq : (π₀.turn (impliedTranscript π₀ x y hist (r - 1)) == who) = turnMatch := by
    dsimp only [BinAltProto.turn, BinAltProto.speakerAt, turnMatch]
    cases who <;> by_cases hp2 : ((impliedTranscript π₀ x y hist (r - 1)).length % 2 = 0) <;>
      simp [hp2]
  have hr_eq : (r - 1) + 1 = r := by omega
  by_cases hg : isGoodSet hist (isUncorruptedBoth π₀ x y hist) r = true
  · have hgood_succ : isGoodSet hist (isUncorruptedBoth π₀ x y hist) ((r - 1) + 1) = true := by
      rwa [hr_eq]
    by_cases ht : π₀.turn (impliedTranscript π₀ x y hist (r - 1)) = who
    · have hadv := begy_lemma_4_2_step_advance π₀ x y hist hn (by omega : (r - 1) + 1 ≤ hist.length)
        hgood_succ ⟨who, by rwa [hr_eq], ht⟩ hlt
      rw [hr_eq] at hadv
      have htb : turnMatch = true := by rw [← hturn_eq, ht]; simp
      have hgb : (uncOwn && uncOpp) = true := by rw [← hgood_eq, hg]
      simp [hadv, htb, hgb]
    · have htb : turnMatch = false := by
        rw [← hturn_eq]
        cases hc : (π₀.turn (impliedTranscript π₀ x y hist (r - 1)) == who) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hc) ht
      have hmsg := partyTraceAux_accept_impliedTranscript_msg π₀ x y hist hn
        (by omega : (r - 1) + 1 ≤ hist.length) who (by rwa [hr_eq]) hgood_succ
      rcases hmsg with ⟨link, hmsg⟩
      have hns : impliedTranscript π₀ x y hist r = impliedTranscript π₀ x y hist (r - 1) := by
        rw [← hr_eq]
        dsimp only [impliedTranscript, tempTranscriptOf]
        rw [hr_eq, hg]
        rw [hr_eq] at hmsg
        rw [hmsg]
        have hcond : ¬ (π₀.turn (impliedTranscript π₀ x y hist (r - 1)) = who ∧
            (impliedTranscript π₀ x y hist (r - 1)).length < π₀.len) := fun h => ht h.1
        simp only [↓reduceIte, hcond, LargeMsg.payloadOpt]
      rw [hns]
      simp [htb]
  · have hg_f : isGoodSet hist (isUncorruptedBoth π₀ x y hist) r = false :=
      Bool.eq_false_of_not_eq_true hg
    have hgb : (uncOwn && uncOpp) = false := by rw [← hgood_eq, hg_f]
    have hns : impliedTranscript π₀ x y hist r = impliedTranscript π₀ x y hist (r - 1) := by
      rw [← hr_eq]
      dsimp only [impliedTranscript, tempTranscriptOf]
      rw [hr_eq, hg_f]
      rfl
    rw [hns]
    simp [hgb]

/-- Last-round uncorruptedness indicator for `who` up through round `r` (`true` at `r = 0`). -/
def lastPartyUnc {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) (who : Party) (r : Nat) : Bool :=
  let p := prevSameParty hist who r
  decide (p = 0) || isUncorruptedBoth π₀ x y hist p

private theorem lastPartyUnc_zero {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (who : Party) :
    lastPartyUnc π₀ x y hist who 0 = true := by
  simp [lastPartyUnc, prevSameParty]

private theorem lastPartyUnc_step_eq {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (who : Party) {r : Nat} (hr : 0 < r)
    (hsp : speakerAt? hist r = some who) :
    lastPartyUnc π₀ x y hist who r = uncOf π₀ x y hist who r := by
  dsimp only [lastPartyUnc]
  rw [prevSameParty_eq_of_speaker hist who r hr hsp, isUncorruptedBoth_eq_of_speaker _ _ _ _ _ who hsp]
  have hne : r ≠ 0 := Nat.ne_of_gt hr
  simp [hne]

private theorem lastPartyUnc_step_ne {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (who oth : Party) {r : Nat} (hr : 0 < r)
    (hsp : speakerAt? hist r = some oth) (hne : oth ≠ who) :
    lastPartyUnc π₀ x y hist who r = lastPartyUnc π₀ x y hist who (r - 1) := by
  dsimp only [lastPartyUnc]
  rw [prevSameParty_step_ne hist who oth r hr hsp hne]

private theorem opp_unc_eq_lastPartyUnc {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) {r : Nat} (_hr : 0 < r) (who : Party)
    (hsp : speakerAt? hist r = some who) :
    (decide (prevOpposite hist r = 0) || isUncorruptedBoth π₀ x y hist (prevOpposite hist r)) =
      lastPartyUnc π₀ x y hist who.other (r - 1) := by
  have hp : prevOpposite hist r = prevSameParty hist who.other (r - 1) := by
    dsimp only [prevOpposite]; rw [hsp]
  rw [hp]
  rfl

-- Unfolding equations matching the private `EpochsCore` step lemmas.
private theorem extractRepAux_lt {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (h : r < j) :
    extractRepEpochsAux thresh hist r j pEx = ([], 0, 0, 0, 0, pEx) := by
  rw [extractRepEpochsAux]; simp only [h, ↓reduceIte]

private theorem extractRepAux_eq {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (h : r = j) :
    extractRepEpochsAux thresh hist r j pEx = ([], 0, 0, 1, 0, pEx) := by
  subst h; rw [extractRepEpochsAux]; simp only [Nat.lt_irrefl, ↓reduceIte]

private theorem extractRepAux_eq1 {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (h : r = j + 1) :
    extractRepEpochsAux thresh hist r j pEx = ([], 0, 0, 1, 1, pEx) := by
  subst h; rw [extractRepEpochsAux]
  have h1 : ¬ (j + 1 < j) := by omega
  have h2 : j + 1 ≠ j := by omega
  simp only [h1, h2, ↓reduceIte]; split_ifs <;> rfl

private theorem extractRepAux_step_bothF {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (hj2 : j + 2 ≤ r)
    (ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) || (pEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = false)
    (hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) || (pEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = false) :
    extractRepEpochsAux thresh hist r j pEx =
      let aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
      let bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
      let sub := extractRepEpochsAux thresh hist r (j + 2) none
      (⟨j, j + 1, false, false, aRaw, bRaw, pEx, none⟩ :: sub.1,
        sub.2.1, sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2) := by
  rw [extractRepEpochsAux]
  have h1 : ¬ r < j := by omega
  have h2 : r ≠ j := by omega
  have h3 : r ≠ j + 1 := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  change (if _ && !_ then _ else _) = _
  simp only [ha, hb, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; simp

private theorem extractRepAux_step_exA {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (hj2 : j + 2 ≤ r)
    (ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) || (pEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = false)
    (hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) || (pEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = true) :
    extractRepEpochsAux thresh hist r j pEx =
      let aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
      let bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
      let sub := extractRepEpochsAux thresh hist r (j + 3) (some .alice)
      (⟨j, j + 2, false, true, aRaw, bRaw, pEx, some .alice⟩ :: sub.1,
        sub.2.1, 1 + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2) := by
  rw [extractRepEpochsAux]
  have h1 : ¬ r < j := by omega
  have h2 : r ≠ j := by omega
  have h3 : r ≠ j + 1 := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  change (if _ && !_ then _ else _) = _
  simp only [ha, hb, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, h3]; simp

private theorem extractRepAux_step_exB {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (hj2 : j + 2 ≤ r)
    (ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) || (pEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = true)
    (hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) || (pEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = false) :
    extractRepEpochsAux thresh hist r j pEx =
      let aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
      let bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
      let sub := extractRepEpochsAux thresh hist r (j + 3) (some .bob)
      (⟨j, j + 2, true, false, aRaw, bRaw, pEx, some .bob⟩ :: sub.1,
        1 + sub.2.1, sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2) := by
  rw [extractRepEpochsAux]
  have h1 : ¬ r < j := by omega
  have h2 : r ≠ j := by omega
  have h3 : r ≠ j + 1 := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  change (if _ && !_ then _ else _) = _
  simp only [ha, hb, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, h3]; simp

private theorem extractRepAux_step_bothT {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (hj2 : j + 2 ≤ r)
    (ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) || (pEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = true)
    (hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) || (pEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = true) :
    extractRepEpochsAux thresh hist r j pEx =
      let aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
      let bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
      let sub := extractRepEpochsAux thresh hist r (j + 2) none
      (⟨j, j + 1, true, true, aRaw, bRaw, pEx, none⟩ :: sub.1,
        1 + sub.2.1, 1 + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2) := by
  rw [extractRepEpochsAux]
  have h1 : ¬ r < j := by omega
  have h2 : r ≠ j := by omega
  have h3 : r ≠ j + 1 := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  change (if _ && !_ then _ else _) = _
  simp only [ha, hb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem nextRepAux_take_step_bothF {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (k j sA sB : Nat) (pEx : Option Party) (hjk : j + 2 ≤ k + 1) (hk : k ≤ hist.length)
    (ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) || (pEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = false)
    (hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) || (pEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = false) :
    nextStepRepAux thresh (hist.take k) j sA sB pEx =
      nextStepRepAux thresh (hist.take k) (j + 2) sA sB none := by
  rw [nextStepRepAux_take_match thresh hist (k + 2) k j sA sB pEx hk (by omega)]
  have hc1 : ¬ k + 1 ≤ j := by omega
  have hc2 : ¬ k + 1 = j + 1 := by omega
  simp only [hc1, hc2, ↓reduceIte]
  change (if _ && !_ then _ else _) = _
  simp only [ha, hb, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem nextRepAux_take_step_exA {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (k j sA sB : Nat) (pEx : Option Party) (hjk : j + 2 ≤ k + 1) (hk : k ≤ hist.length)
    (ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) || (pEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = false)
    (hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) || (pEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = true) :
    nextStepRepAux thresh (hist.take k) j sA sB pEx =
      if k + 1 = j + 2 then (.alice, sA, sB + 1)
      else nextStepRepAux thresh (hist.take k) (j + 3) sA (sB + 1) (some .alice) := by
  rw [nextStepRepAux_take_match thresh hist (k + 2) k j sA sB pEx hk (by omega)]
  have hc1 : ¬ k + 1 ≤ j := by omega
  have hc2 : ¬ k + 1 = j + 1 := by omega
  simp only [hc1, hc2, ↓reduceIte]
  change (if _ && !_ then _ else _) = _
  simp only [ha, hb, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

private theorem nextRepAux_take_step_exB {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (k j sA sB : Nat) (pEx : Option Party) (hjk : j + 2 ≤ k + 1) (hk : k ≤ hist.length)
    (ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) || (pEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = true)
    (hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) || (pEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = false) :
    nextStepRepAux thresh (hist.take k) j sA sB pEx =
      if k + 1 = j + 2 then (.bob, sA + 1, sB)
      else nextStepRepAux thresh (hist.take k) (j + 3) (sA + 1) sB (some .bob) := by
  rw [nextStepRepAux_take_match thresh hist (k + 2) k j sA sB pEx hk (by omega)]
  have hc1 : ¬ k + 1 ≤ j := by omega
  have hc2 : ¬ k + 1 = j + 1 := by omega
  simp only [hc1, hc2, ↓reduceIte]
  change (if _ && !_ then _ else _) = _
  simp only [ha, hb, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

private theorem nextRepAux_take_step_bothT {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (k j sA sB : Nat) (pEx : Option Party) (hjk : j + 2 ≤ k + 1) (hk : k ≤ hist.length)
    (ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) || (pEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = true)
    (hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) || (pEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = true) :
    nextStepRepAux thresh (hist.take k) j sA sB pEx =
      nextStepRepAux thresh (hist.take k) (j + 2) (sA + 1) (sB + 1) none := by
  rw [nextStepRepAux_take_match thresh hist (k + 2) k j sA sB pEx hk (by omega)]
  have hc1 : ¬ k + 1 ≤ j := by omega
  have hc2 : ¬ k + 1 = j + 1 := by omega
  simp only [hc1, hc2, ↓reduceIte]
  change (if _ && !_ then _ else _) = _
  simp only [ha, hb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Exact signed potential bonus `phiBonus (k, pB)`: `1` when `k` odd, `0` when `k` even and
`lastB` is uncorrupted, `2` when `k` even and `lastB` is corrupted. -/
def phiBonus (k : Nat) (pB : Bool) : Nat :=
  if k % 2 = 1 then 1 else if pB then 0 else 2

/-- Global turn-difference bonus `kGlobBonus`: `1` when `k` odd or `lastB` corrupted, `0` otherwise. -/
def kGlobBonus (k : Nat) (pB : Bool) : Nat :=
  if k % 2 = 1 || !pB then 1 else 0

private def simStepMod (who : Party) (unc : Bool) (st : Fin 2 × Bool × Bool) :
    Nat × (Fin 2 × Bool × Bool) :=
  let (k2, lA, lB) := st
  let oppOk := if who = .alice then lB else lA
  let turnOk := if who = .alice then decide (k2.val = 0) else decide (k2.val = 1)
  let dk := if unc && oppOk && turnOk then 1 else 0
  let k2' : Fin 2 := ⟨(k2.val + dk) % 2, Nat.mod_lt _ (by decide)⟩
  let lA' := if who = .alice then unc else lA
  let lB' := if who = .bob then unc else lB
  (dk, (k2', lA', lB'))

private theorem phiBonus_mod_eq (k : Nat) (pB : Bool) :
    phiBonus k pB = phiBonus (k % 2) pB := by
  dsimp only [phiBonus]; rw [Nat.mod_mod]

private theorem kGlobBonus_mod_eq (k : Nat) (pB : Bool) :
    kGlobBonus k pB = kGlobBonus (k % 2) pB := by
  dsimp only [kGlobBonus]; rw [Nat.mod_mod]

private theorem simStepMod_matches {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) {r : Nat}
    (hr0 : 0 < r) (hr : r ≤ hist.length) (who : Party)
    (hsp : speakerAt? hist r = some who)
    (hlt : (impliedTranscript π₀ x y hist (r - 1)).length < π₀.len)
    (k2_0 : Fin 2) (lA_0 lB_0 : Bool)
    (hk2 : (impliedTranscript π₀ x y hist (r - 1)).length % 2 = k2_0.val)
    (hlA : lastPartyUnc π₀ x y hist .alice (r - 1) = lA_0)
    (hlB : lastPartyUnc π₀ x y hist .bob (r - 1) = lB_0) :
    let u := uncOf π₀ x y hist who r
    let res := simStepMod who u (k2_0, lA_0, lB_0)
    (impliedTranscript π₀ x y hist r).length =
      (impliedTranscript π₀ x y hist (r - 1)).length + res.1 ∧
    ((impliedTranscript π₀ x y hist r).length % 2 = res.2.1.val) ∧
    (lastPartyUnc π₀ x y hist .alice r = res.2.2.1) ∧
    (lastPartyUnc π₀ x y hist .bob r = res.2.2.2) := by
  intro u res
  set k0 := (impliedTranscript π₀ x y hist (r - 1)).length
  have hstep := impliedTranscript_length_step π₀ x y hist hn hr0 hr who hsp hlt
  have hopp := opp_unc_eq_lastPartyUnc π₀ x y hist hr0 who hsp
  have hturn : decide ((k0 % 2 = 0) ↔ who = .alice) =
      (if who = .alice then decide (k2_0.val = 0) else decide (k2_0.val = 1)) := by
    rw [← hk2]
    cases who
    · rcases Nat.mod_two_eq_zero_or_one k0 with hm | hm <;> simp [hm]
    · rcases Nat.mod_two_eq_zero_or_one k0 with hm | hm <;> simp [hm]
  have hopp_st : (if who = .alice then lB_0 else lA_0) =
      lastPartyUnc π₀ x y hist who.other (r - 1) := by
    cases who
    · exact hlB.symm
    · exact hlA.symm
  have hdk : res.1 = if (u && (decide (prevOpposite hist r = 0) ||
      isUncorruptedBoth π₀ x y hist (prevOpposite hist r)) &&
      decide ((k0 % 2 = 0) ↔ who = .alice)) = true then 1 else 0 := by
    dsimp only [res, simStepMod]
    rw [hopp, hturn, hopp_st]
  have hk_len : (impliedTranscript π₀ x y hist r).length = k0 + res.1 := by rw [hstep, hdk]
  have hk_mod : (impliedTranscript π₀ x y hist r).length % 2 = res.2.1.val := by
    rw [hk_len]
    dsimp only [res, simStepMod]
    rcases Nat.mod_two_eq_zero_or_one k0 with hm | hm <;>
      · have hk2' : k2_0.val = k0 % 2 := hk2.symm
        split_ifs <;> simp [Nat.add_mod, hk2', hm]
  refine ⟨hk_len, hk_mod, ?_, ?_⟩
  · cases who with
    | alice => exact (lastPartyUnc_step_eq π₀ x y hist .alice hr0 hsp).trans rfl
    | bob => exact (lastPartyUnc_step_ne π₀ x y hist .alice .bob hr0 hsp (by decide)).trans hlA
  · cases who with
    | bob => exact (lastPartyUnc_step_eq π₀ x y hist .bob hr0 hsp).trans rfl
    | alice => exact (lastPartyUnc_step_ne π₀ x y hist .bob .alice hr0 hsp (by decide)).trans hlB

private theorem dec_step2_phi_ok :
    ∀ k2 : Fin 2, ∀ lA lB uA uB : Bool,
      let r1 := simStepMod .alice uA (k2, lA, lB)
      let r2 := simStepMod .bob uB r1.2
      (2 * (if uB then 1 else 0) + phiBonus r2.2.1.val r2.2.2.2 ≤
        2 * (if uA then 0 else 1) + (r1.1 + r2.1) + phiBonus k2.val lB) ∧
      (2 * (if uA then 1 else 0) + phiBonus r2.2.1.val r2.2.2.2 ≤
        2 * (if uB then 0 else 1) + (r1.1 + r2.1) + phiBonus k2.val lB) ∧
      (kGlobBonus r2.2.1.val r2.2.2.2 + (if uA then 1 else 0) ≤
        (r1.1 + r2.1) + (if uB then 0 else 1) + kGlobBonus k2.val lB) ∧
      (kGlobBonus r2.2.1.val r2.2.2.2 + (if uB then 1 else 0) ≤
        (r1.1 + r2.1) + (if uA then 0 else 1) + kGlobBonus k2.val lB) ∧
      (kGlobBonus r2.2.1.val r2.2.2.2 ≤
        (r1.1 + r2.1) + (if uA then 0 else 1) + (if uB then 0 else 1) + kGlobBonus k2.val lB) := by
  decide

private theorem dec_stepExB_phi_ok :
    ∀ k2 : Fin 2, ∀ lA lB uA uB1 uB2 : Bool,
      let r1 := simStepMod .alice uA (k2, lA, lB)
      let r2 := simStepMod .bob uB1 r1.2
      let r3 := simStepMod .bob uB2 r2.2
      let dk := r1.1 + r2.1 + r3.1
      let eBnotCC := if (uB1 || uB2) then 1 else 0
      (2 * (if uB2 then 1 else 0) + phiBonus r3.2.1.val r3.2.2.2 ≤
        2 * (if uA then 0 else 1) + dk + phiBonus k2.val lB) ∧
      (2 * (if uA then 1 else 0) + phiBonus r3.2.1.val r3.2.2.2 ≤
        2 * ((if uB1 then 0 else 1) + (if uB2 then 0 else 1)) + dk + phiBonus k2.val lB) ∧
      (kGlobBonus r3.2.1.val r3.2.2.2 + eBnotCC ≤
        dk + (if uA then 0 else 1) + ((if uB1 then 0 else 1) + (if uB2 then 0 else 1)) +
          kGlobBonus k2.val lB) := by
  decide

private theorem dec_stepExA_phi_ok :
    ∀ k2 : Fin 2, ∀ lA lB uA1 uB uA2 : Bool,
      let r1 := simStepMod .alice uA1 (k2, lA, lB)
      let r2 := simStepMod .bob uB r1.2
      let r3 := simStepMod .alice uA2 r2.2
      let dk := r1.1 + r2.1 + r3.1
      let eAnotCC := if (uA1 || uA2) then 1 else 0
      (2 * (if uB then 1 else 0) + phiBonus r3.2.1.val r3.2.2.2 ≤
        2 * (if uA1 then 0 else 1) + dk + phiBonus k2.val lB) ∧
      (2 * (if uA1 then 1 else 0) + phiBonus r3.2.1.val r3.2.2.2 ≤
        2 * (if uB then 0 else 1) + dk + phiBonus k2.val lB) ∧
      (kGlobBonus r3.2.1.val r3.2.2.2 + eAnotCC ≤
        dk + ((if uA1 then 0 else 1) + (if uA2 then 0 else 1)) + (if uB then 0 else 1) +
          kGlobBonus k2.val lB) := by
  decide

private theorem dec_step1A_phi_ok :
    ∀ k2 : Fin 2, ∀ lA lB uA : Bool,
      let r1 := simStepMod .alice uA (k2, lA, lB)
      (phiBonus r1.2.1.val r1.2.2.2 ≤
        2 * (if uA then 0 else 1) + r1.1 + phiBonus k2.val lB) ∧
      (kGlobBonus r1.2.1.val r1.2.2.2 ≤
        r1.1 + (if uA then 0 else 1) + kGlobBonus k2.val lB) ∧
      (2 * (if uA then 1 else 0) ≤ r1.1 + 1 + phiBonus k2.val lB) := by
  decide

/-- Unified 2-round `[r₀+1, r₀+2]` = `[Alice, Bob]` potential transition lemma used across both
the `[1..2m]` prefix and `2`-round suffix steps. -/
private theorem potStep_pair {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (r0 : Nat) (hr2 : r0 + 2 ≤ hist.length)
    (hsp1 : speakerAt? hist (r0 + 1) = some .alice)
    (hsp2 : speakerAt? hist (r0 + 2) = some .bob)
    (hlt : (impliedTranscript π₀ x y hist (r0 + 1)).length < π₀.len) :
    let uA := uncOf π₀ x y hist .alice (r0 + 1)
    let uB := uncOf π₀ x y hist .bob (r0 + 2)
    let duA := if uA then 1 else 0
    let duB := if uB then 1 else 0
    let dA := if uA then 0 else 1
    let dB := if uB then 0 else 1
    let k0 := (impliedTranscript π₀ x y hist r0).length
    let k1 := (impliedTranscript π₀ x y hist (r0 + 2)).length
    let p0 := lastPartyUnc π₀ x y hist .bob r0
    let p1 := lastPartyUnc π₀ x y hist .bob (r0 + 2)
    2 * duB + phiBonus k1 p1 ≤ 2 * dA + (k1 - k0) + phiBonus k0 p0 ∧
    2 * duA + phiBonus k1 p1 ≤ 2 * dB + (k1 - k0) + phiBonus k0 p0 ∧
    kGlobBonus k1 p1 + duA ≤ (k1 - k0) + dB + kGlobBonus k0 p0 ∧
    kGlobBonus k1 p1 + duB ≤ (k1 - k0) + dA + kGlobBonus k0 p0 ∧
    kGlobBonus k1 p1 ≤ (k1 - k0) + dA + dB + kGlobBonus k0 p0 := by
  have hlt0 : (impliedTranscript π₀ x y hist r0).length < π₀.len :=
    lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hlt
  let k2_0 : Fin 2 := ⟨(impliedTranscript π₀ x y hist r0).length % 2, Nat.mod_lt _ (by decide)⟩
  let lA_0 := lastPartyUnc π₀ x y hist .alice r0
  let lB_0 := lastPartyUnc π₀ x y hist .bob r0
  let r1 := simStepMod .alice (uncOf π₀ x y hist .alice (r0 + 1)) (k2_0, lA_0, lB_0)
  let r2 := simStepMod .bob (uncOf π₀ x y hist .bob (r0 + 2)) r1.2
  have hm1 := simStepMod_matches π₀ x y hist hn (by omega) (by omega) .alice hsp1
    (by simpa [Nat.add_sub_cancel] using hlt0) k2_0 lA_0 lB_0 rfl rfl rfl
  have hsub10 : r0 + 1 - 1 = r0 := by omega
  rw [hsub10] at hm1
  have hm2 := simStepMod_matches π₀ x y hist hn (by omega) hr2 .bob hsp2
    (by simpa [Nat.add_sub_cancel] using hlt)
    r1.2.1 r1.2.2.1 r1.2.2.2 hm1.2.1 hm1.2.2.1 hm1.2.2.2
  have hsub21 : r0 + 2 - 1 = r0 + 1 := by omega
  rw [hsub21] at hm2
  have hdec := dec_step2_phi_ok k2_0 lA_0 lB_0
    (uncOf π₀ x y hist .alice (r0 + 1)) (uncOf π₀ x y hist .bob (r0 + 2))
  dsimp only at hdec ⊢
  have hdk : (impliedTranscript π₀ x y hist (r0 + 2)).length -
      (impliedTranscript π₀ x y hist r0).length = r1.1 + r2.1 := by
    rw [hm2.1, hm1.1, Nat.add_assoc]
    exact Nat.add_sub_cancel_left _ _
  have hp0 : phiBonus (impliedTranscript π₀ x y hist r0).length
      (lastPartyUnc π₀ x y hist .bob r0) = phiBonus k2_0.val lB_0 :=
    phiBonus_mod_eq _ _
  have hp1 : phiBonus (impliedTranscript π₀ x y hist (r0 + 2)).length
      (lastPartyUnc π₀ x y hist .bob (r0 + 2)) = phiBonus r2.2.1.val r2.2.2.2 := by
    rw [phiBonus_mod_eq, hm2.2.1, hm2.2.2.2]
  have hkg0 : kGlobBonus (impliedTranscript π₀ x y hist r0).length
      (lastPartyUnc π₀ x y hist .bob r0) = kGlobBonus k2_0.val lB_0 :=
    kGlobBonus_mod_eq _ _
  have hkg1 : kGlobBonus (impliedTranscript π₀ x y hist (r0 + 2)).length
      (lastPartyUnc π₀ x y hist .bob (r0 + 2)) = kGlobBonus r2.2.1.val r2.2.2.2 := by
    rw [kGlobBonus_mod_eq, hm2.2.1, hm2.2.2.2]
  rw [hp0, hp1, hkg0, hkg1, hdk]
  exact hdec

/-- Unified 3-round `[r₀+1, r₀+2, r₀+3]` = `[Alice, Bob, extra]` (`extra ∈ {Alice, Bob}`) potential
transition helper. -/
private theorem potStep_three {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (r0 : Nat) (hr3 : r0 + 3 ≤ hist.length) (extra : Party)
    (hsp1 : speakerAt? hist (r0 + 1) = some .alice)
    (hsp2 : speakerAt? hist (r0 + 2) = some .bob)
    (hsp3 : speakerAt? hist (r0 + 3) = some extra)
    (hlt : (impliedTranscript π₀ x y hist (r0 + 2)).length < π₀.len) :
    let uA1 := uncOf π₀ x y hist .alice (r0 + 1)
    let uB1 := uncOf π₀ x y hist .bob (r0 + 2)
    let uE := uncOf π₀ x y hist extra (r0 + 3)
    let k0 := (impliedTranscript π₀ x y hist r0).length
    let k1 := (impliedTranscript π₀ x y hist (r0 + 3)).length
    let p0 := lastPartyUnc π₀ x y hist .bob r0
    let p1 := lastPartyUnc π₀ x y hist .bob (r0 + 3)
    (extra = .alice →
      2 * (if uB1 then 1 else 0) + phiBonus k1 p1 ≤
        2 * (if uA1 then 0 else 1) + (k1 - k0) + phiBonus k0 p0 ∧
      2 * (if uA1 then 1 else 0) + phiBonus k1 p1 ≤
        2 * (if uB1 then 0 else 1) + (k1 - k0) + phiBonus k0 p0 ∧
      kGlobBonus k1 p1 + (if uA1 || uE then 1 else 0) ≤
        (k1 - k0) + ((if uA1 then 0 else 1) + (if uE then 0 else 1)) +
          (if uB1 then 0 else 1) + kGlobBonus k0 p0) ∧
    (extra = .bob →
      2 * (if uE then 1 else 0) + phiBonus k1 p1 ≤
        2 * (if uA1 then 0 else 1) + (k1 - k0) + phiBonus k0 p0 ∧
      2 * (if uA1 then 1 else 0) + phiBonus k1 p1 ≤
        2 * ((if uB1 then 0 else 1) + (if uE then 0 else 1)) + (k1 - k0) + phiBonus k0 p0 ∧
      kGlobBonus k1 p1 + (if uB1 || uE then 1 else 0) ≤
        (k1 - k0) + (if uA1 then 0 else 1) +
          ((if uB1 then 0 else 1) + (if uE then 0 else 1)) + kGlobBonus k0 p0) := by
  have hlt0 : (impliedTranscript π₀ x y hist r0).length < π₀.len :=
    lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hlt
  have hlt1 : (impliedTranscript π₀ x y hist (r0 + 1)).length < π₀.len :=
    lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hlt
  let k2_0 : Fin 2 := ⟨(impliedTranscript π₀ x y hist r0).length % 2, Nat.mod_lt _ (by decide)⟩
  let lA_0 := lastPartyUnc π₀ x y hist .alice r0
  let lB_0 := lastPartyUnc π₀ x y hist .bob r0
  let r1 := simStepMod .alice (uncOf π₀ x y hist .alice (r0 + 1)) (k2_0, lA_0, lB_0)
  let r2 := simStepMod .bob (uncOf π₀ x y hist .bob (r0 + 2)) r1.2
  let r3 := simStepMod extra (uncOf π₀ x y hist extra (r0 + 3)) r2.2
  have hm1 := simStepMod_matches π₀ x y hist hn (by omega) (by omega) .alice hsp1
    (by simpa [Nat.add_sub_cancel] using hlt0) k2_0 lA_0 lB_0 rfl rfl rfl
  have hsub10 : r0 + 1 - 1 = r0 := by omega
  rw [hsub10] at hm1
  have hm2 := simStepMod_matches π₀ x y hist hn (by omega) (by omega) .bob hsp2
    (by simpa [Nat.add_sub_cancel] using hlt1)
    r1.2.1 r1.2.2.1 r1.2.2.2 hm1.2.1 hm1.2.2.1 hm1.2.2.2
  have hsub21 : r0 + 2 - 1 = r0 + 1 := by omega
  rw [hsub21] at hm2
  have hm3 := simStepMod_matches π₀ x y hist hn (by omega) hr3 extra hsp3
    (by simpa [Nat.add_sub_cancel] using hlt)
    r2.2.1 r2.2.2.1 r2.2.2.2 hm2.2.1 hm2.2.2.1 hm2.2.2.2
  have hsub32 : r0 + 3 - 1 = r0 + 2 := by omega
  rw [hsub32] at hm3
  dsimp only
  have hdk : (impliedTranscript π₀ x y hist (r0 + 3)).length -
      (impliedTranscript π₀ x y hist r0).length = r1.1 + r2.1 + r3.1 := by
    have h4 : ∀ k a b c : Nat, k + a + b + c - k = a + b + c := fun k a b c => by omega
    rw [hm3.1, hm2.1, hm1.1]
    exact h4 _ r1.1 r2.1 r3.1
  have hp0 : phiBonus (impliedTranscript π₀ x y hist r0).length
      (lastPartyUnc π₀ x y hist .bob r0) = phiBonus k2_0.val lB_0 :=
    phiBonus_mod_eq _ _
  have hp1 : phiBonus (impliedTranscript π₀ x y hist (r0 + 3)).length
      (lastPartyUnc π₀ x y hist .bob (r0 + 3)) = phiBonus r3.2.1.val r3.2.2.2 := by
    rw [phiBonus_mod_eq, hm3.2.1, hm3.2.2.2]
  have hkg0 : kGlobBonus (impliedTranscript π₀ x y hist r0).length
      (lastPartyUnc π₀ x y hist .bob r0) = kGlobBonus k2_0.val lB_0 :=
    kGlobBonus_mod_eq _ _
  have hkg1 : kGlobBonus (impliedTranscript π₀ x y hist (r0 + 3)).length
      (lastPartyUnc π₀ x y hist .bob (r0 + 3)) = kGlobBonus r3.2.1.val r3.2.2.2 := by
    rw [kGlobBonus_mod_eq, hm3.2.1, hm3.2.2.2]
  rw [hp0, hp1, hkg0, hkg1, hdk]
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · subst heq; exact dec_stepExA_phi_ok _ _ _ _ _ _
  · subst heq; exact dec_stepExB_phi_ok _ _ _ _ _ _

/-- Count helper over completed repaired epochs `eps` matching a Boolean predicate `P`. -/
def countEpP (eps : List Alg1RepEpoch) (P : Alg1RepEpoch → Bool) : Nat :=
  eps.countP P

/-- Alice or Bob's primary round in an epoch (`ep.startRound` for `.alice`, `ep.startRound + 1` for
`.bob`). -/
def epPrimaryRound (who : Party) (ep : Alg1RepEpoch) : Nat :=
  if who = .alice then ep.startRound else ep.startRound + 1

/-- Alice's primary round in an epoch is `ep.startRound`. -/
@[simp] theorem epPrimaryRound_alice (ep : Alg1RepEpoch) :
    epPrimaryRound .alice ep = ep.startRound := rfl

/-- Bob's primary round in an epoch is `ep.startRound + 1`. -/
@[simp] theorem epPrimaryRound_bob (ep : Alg1RepEpoch) :
    epPrimaryRound .bob ep = ep.startRound + 1 := rfl

/-- Boolean predicate for `both`-skipped epochs. -/
def epIsBothTT (ep : Alg1RepEpoch) : Bool := ep.aSkipped && ep.bSkipped

/-- Boolean predicate for `neither`-skipped epochs. -/
def epIsBothFF (ep : Alg1RepEpoch) : Bool := !ep.aSkipped && !ep.bSkipped

/-- Boolean predicate for `[S, O, S]` extra-round epochs where `who` did not skip. -/
def epIsExParty (who : Party) (ep : Alg1RepEpoch) : Bool :=
  if who = .alice then !ep.aSkipped && ep.bSkipped else ep.aSkipped && !ep.bSkipped

/-- Boolean predicate for `[S, O, ...]` main skip epochs where `who` skipped (`bothTT` or `exOther`). -/
def epIsSkipMain (who : Party) (ep : Alg1RepEpoch) : Bool :=
  epIsBothTT ep || epIsExParty who.other ep

private theorem countPredUp_pair_step (P : Nat → Bool) (r : Nat) :
    countPredUp P (r + 2) =
      countPredUp P r + (if P (r + 1) then 1 else 0) + (if P (r + 2) then 1 else 0) := by
  simp [countPredUp, Nat.add_assoc]

private theorem epIsExParty_alice_mk (s e : Nat) (a b ar br : Bool) (p x : Option Party) :
    epIsExParty .alice ⟨s, e, a, b, ar, br, p, x⟩ = (!a && b) := rfl

private theorem epIsExParty_bob_mk (s e : Nat) (a b ar br : Bool) (p x : Option Party) :
    epIsExParty .bob ⟨s, e, a, b, ar, br, p, x⟩ = (a && !b) := rfl

private theorem countEpP_cons (ep : Alg1RepEpoch) (eps : List Alg1RepEpoch)
    (P : Alg1RepEpoch → Bool) :
    countEpP (ep :: eps) P = countEpP eps P + if P ep then 1 else 0 :=
  List.countP_cons

/-- Prefix `[1..r]` (`r ≤ min (2*m) hist.length`) potential invariants: `alg1Phi`, `alg1PhiDual`
(including odd-length trailing `[A]` bound `2 * uA ≤ 2 * cB + k + 1`), and `kGlob`. -/
theorem repPrefix_2m_potentials {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (hfol : HistFollowsRepNext m hist) (hm : 2 * m ≤ hist.length)
    (r : Nat) (hr2m : r ≤ 2 * m)
    (hk_lt : (impliedTranscript π₀ x y hist r).length < π₀.len) :
    let uncA := uncOf π₀ x y hist .alice
    let uncB := uncOf π₀ x y hist .bob
    let corA := corOf π₀ x y hist .alice
    let corB := corOf π₀ x y hist .bob
    let uA := countPredUp uncA r
    let cA := countPredUp corA r
    let uB := countPredUp uncB r
    let cB := countPredUp corB r
    let k := (impliedTranscript π₀ x y hist r).length
    let pB := lastPartyUnc π₀ x y hist .bob r
    uA + cA = (r + 1) / 2 ∧
    uB + cB = r / 2 ∧
    2 * uB + phiBonus k pB ≤ 2 * cA + k ∧
    (r % 2 = 0 →
      2 * uA + phiBonus k pB ≤ 2 * cB + k ∧
      uA + kGlobBonus k pB ≤ cB + k ∧
      uB + kGlobBonus k pB ≤ cA + k) ∧
    (r % 2 = 1 → 2 * uA ≤ 2 * cB + k + 1) := by
  have halt := (begy_lemma_4_6_rep_prefix m hist hfol hm).1
  have hpairs : ∀ t : Nat, 2 * t ≤ 2 * m →
      (impliedTranscript π₀ x y hist (2 * t)).length < π₀.len →
      countPredUp (uncOf π₀ x y hist .alice) (2 * t) +
        countPredUp (corOf π₀ x y hist .alice) (2 * t) = t ∧
      countPredUp (uncOf π₀ x y hist .bob) (2 * t) +
        countPredUp (corOf π₀ x y hist .bob) (2 * t) = t ∧
      2 * countPredUp (uncOf π₀ x y hist .bob) (2 * t) +
        phiBonus (impliedTranscript π₀ x y hist (2 * t)).length
          (lastPartyUnc π₀ x y hist .bob (2 * t)) ≤
        2 * countPredUp (corOf π₀ x y hist .alice) (2 * t) +
          (impliedTranscript π₀ x y hist (2 * t)).length ∧
      2 * countPredUp (uncOf π₀ x y hist .alice) (2 * t) +
        phiBonus (impliedTranscript π₀ x y hist (2 * t)).length
          (lastPartyUnc π₀ x y hist .bob (2 * t)) ≤
        2 * countPredUp (corOf π₀ x y hist .bob) (2 * t) +
          (impliedTranscript π₀ x y hist (2 * t)).length ∧
      countPredUp (uncOf π₀ x y hist .alice) (2 * t) +
        kGlobBonus (impliedTranscript π₀ x y hist (2 * t)).length
          (lastPartyUnc π₀ x y hist .bob (2 * t)) ≤
        countPredUp (corOf π₀ x y hist .bob) (2 * t) +
          (impliedTranscript π₀ x y hist (2 * t)).length ∧
      countPredUp (uncOf π₀ x y hist .bob) (2 * t) +
        kGlobBonus (impliedTranscript π₀ x y hist (2 * t)).length
          (lastPartyUnc π₀ x y hist .bob (2 * t)) ≤
        countPredUp (corOf π₀ x y hist .alice) (2 * t) +
          (impliedTranscript π₀ x y hist (2 * t)).length := by
    intro t ht hlt
    induction t with
    | zero =>
        simp [countPredUp, phiBonus, kGlobBonus, lastPartyUnc_zero, impliedTranscript, tempTranscriptOf]
    | succ t' ih =>
        have hlt_prev : (impliedTranscript π₀ x y hist (2 * t')).length < π₀.len :=
          lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hlt
        rcases ih (by omega) hlt_prev with ⟨hsa, hsb, hp1, hp2, kg1, kg2⟩
        have hsp1 : speakerAt? hist (2 * t' + 1) = some .alice := by
          rw [halt (2 * t' + 1) (by omega) (by omega)]
          have hm1 : (2 * t' + 1) % 2 = 1 := by omega
          simp [hm1]
        have hsp2 : speakerAt? hist (2 * t' + 2) = some .bob := by
          rw [halt (2 * t' + 2) (by omega) (by omega)]
          have hm2 : (2 * t' + 2) % 2 ≠ 1 := by omega
          simp [hm2]
        have hlt1 : (impliedTranscript π₀ x y hist (2 * t' + 1)).length < π₀.len :=
          lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hlt
        have hpot := potStep_pair π₀ x y hist hn (2 * t') (by omega) hsp1 hsp2 hlt1
        have hkm : (impliedTranscript π₀ x y hist (2 * t')).length ≤
            (impliedTranscript π₀ x y hist (2 * t' + 2)).length :=
          impliedTranscript_length_mono π₀ x y hist (by omega)
        have hua2 : uncOf π₀ x y hist .alice (2 * t' + 2) = false := by
          cases h : uncOf π₀ x y hist .alice (2 * t' + 2)
          · rfl
          · exfalso
            have hs := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist hist.length).1 _ h).2.2
            rw [hsp2] at hs; cases hs
        have hub1 : uncOf π₀ x y hist .bob (2 * t' + 1) = false := by
          cases h : uncOf π₀ x y hist .bob (2 * t' + 1)
          · rfl
          · exfalso
            have hs := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist hist.length).1 _ h).2.2
            rw [hsp1] at hs; cases hs
        have hca1 : corOf π₀ x y hist .alice (2 * t' + 1) = !uncOf π₀ x y hist .alice (2 * t' + 1) := by
          simp [corOf, hsp1]
        have hca2 : corOf π₀ x y hist .alice (2 * t' + 2) = false := by simp [corOf, hsp2]
        have hcb1 : corOf π₀ x y hist .bob (2 * t' + 1) = false := by simp [corOf, hsp1]
        have hcb2 : corOf π₀ x y hist .bob (2 * t' + 2) = !uncOf π₀ x y hist .bob (2 * t' + 2) := by
          simp [corOf, hsp2]
        have h2t : 2 * (t' + 1) = (2 * t') + 2 := rfl
        rw [h2t, countPredUp_pair_step, countPredUp_pair_step, countPredUp_pair_step,
          countPredUp_pair_step, hua2, hub1, hca1, hca2, hcb1, hcb2]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        dsimp only at hpot
        set k0 := (impliedTranscript π₀ x y hist (2 * t')).length
        set k2 := (impliedTranscript π₀ x y hist (2 * t' + 2)).length
        set pb0 := phiBonus k0 (lastPartyUnc π₀ x y hist .bob (2 * t'))
        set pb2 := phiBonus k2 (lastPartyUnc π₀ x y hist .bob (2 * t' + 2))
        set kg0v := kGlobBonus k0 (lastPartyUnc π₀ x y hist .bob (2 * t'))
        set kg2v := kGlobBonus k2 (lastPartyUnc π₀ x y hist .bob (2 * t' + 2))
        set uA_t := countPredUp (uncOf π₀ x y hist .alice) (2 * t')
        set cA_t := countPredUp (corOf π₀ x y hist .alice) (2 * t')
        set uB_t := countPredUp (uncOf π₀ x y hist .bob) (2 * t')
        set cB_t := countPredUp (corOf π₀ x y hist .bob) (2 * t')
        cases huA : uncOf π₀ x y hist .alice (2 * t' + 1) <;>
          cases huB : uncOf π₀ x y hist .bob (2 * t' + 2) <;>
          simp only [huA, huB, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            Nat.add_zero] at hpot ⊢ <;>
          refine ⟨by clear * - hsa; omega, by clear * - hsb; omega, by clear * - hp1 hpot hkm; omega,
            by clear * - hp2 hpot hkm; omega, by clear * - kg1 hpot hkm; omega,
            by clear * - kg2 hpot hkm; omega⟩
  rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
  · have hr2 : r = 2 * (r / 2) := by omega
    rw [hr2]
    rcases hpairs (r / 2) (by omega) (by rwa [← hr2]) with ⟨h1, h2, h3, h4, h5, h6⟩
    have hdiv1 : (2 * (r / 2) + 1) / 2 = r / 2 := by omega
    have hdiv2 : (2 * (r / 2)) / 2 = r / 2 := by omega
    refine ⟨by omega, by omega, h3, fun _ => ⟨h4, h5, h6⟩, fun h => by omega⟩
  · have hr2 : r = 2 * (r / 2) + 1 := by omega
    have hlt_prev : (impliedTranscript π₀ x y hist (2 * (r / 2))).length < π₀.len :=
      lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hk_lt
    rcases hpairs (r / 2) (by omega) hlt_prev with ⟨hsa, hsb, hp1, hp2, kg1, kg2⟩
    have hsp1 : speakerAt? hist (2 * (r / 2) + 1) = some .alice := by
      rw [halt (2 * (r / 2) + 1) (by omega) (by omega)]
      have hm1 : (2 * (r / 2) + 1) % 2 = 1 := by omega
      simp [hm1]
    let k2_0 : Fin 2 :=
      ⟨(impliedTranscript π₀ x y hist (2 * (r / 2))).length % 2, Nat.mod_lt _ (by decide)⟩
    let lA_0 := lastPartyUnc π₀ x y hist .alice (2 * (r / 2))
    let lB_0 := lastPartyUnc π₀ x y hist .bob (2 * (r / 2))
    have hm1 := simStepMod_matches π₀ x y hist hn (by omega) (by omega) .alice hsp1
      (by simpa using hlt_prev) k2_0 lA_0 lB_0 rfl rfl rfl
    simp only [Nat.add_sub_cancel] at hm1
    have hdec := dec_step1A_phi_ok k2_0 lA_0 lB_0 (uncOf π₀ x y hist .alice (2 * (r / 2) + 1))
    dsimp only at hdec
    rcases hdec with ⟨hd1, _, hd3⟩
    have hca1 : corOf π₀ x y hist .alice (2 * (r / 2) + 1) =
        !uncOf π₀ x y hist .alice (2 * (r / 2) + 1) := by simp [corOf, hsp1]
    have hcb1 : corOf π₀ x y hist .bob (2 * (r / 2) + 1) = false := by simp [corOf, hsp1]
    have hub1 : uncOf π₀ x y hist .bob (2 * (r / 2) + 1) = false := by
      cases h : uncOf π₀ x y hist .bob (2 * (r / 2) + 1)
      · rfl
      · exfalso
        have hs := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist hist.length).1 _ h).2.2
        rw [hsp1] at hs; cases hs
    have hpb0 : phiBonus (impliedTranscript π₀ x y hist (2 * (r / 2))).length
          (lastPartyUnc π₀ x y hist .bob (2 * (r / 2))) =
        phiBonus k2_0.val lB_0 := phiBonus_mod_eq _ _
    have hpb1 : phiBonus (impliedTranscript π₀ x y hist (2 * (r / 2) + 1)).length
          (lastPartyUnc π₀ x y hist .bob (2 * (r / 2) + 1)) =
        phiBonus (simStepMod .alice (uncOf π₀ x y hist .alice (2 * (r / 2) + 1))
            (k2_0, lA_0, lB_0)).2.1.val
          (simStepMod .alice (uncOf π₀ x y hist .alice (2 * (r / 2) + 1))
            (k2_0, lA_0, lB_0)).2.2.2 := by
      rw [phiBonus_mod_eq, hm1.2.1, hm1.2.2.2]
    dsimp only
    rw [hr2]
    have hdiv1 : (2 * (r / 2) + 1 + 1) / 2 = r / 2 + 1 := by omega
    have hdiv2 : (2 * (r / 2) + 1) / 2 = r / 2 := by omega
    rw [hdiv1, hdiv2, countPredUp, countPredUp, countPredUp, countPredUp, hub1, hca1, hcb1,
      hpb1, hm1.1]
    rw [hpb0] at hp1 hp2
    have hmod_ne : (2 * (r / 2) + 1) % 2 ≠ 0 := by omega
    cases huA : uncOf π₀ x y hist .alice (2 * (r / 2) + 1) <;>
      simp only [huA, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        Nat.add_zero] at hd1 hd3 hm1 hpb1 ⊢
    · refine ⟨by clear * - hsa; omega, by clear * - hsb; omega, by clear * - hp1 hd1; omega,
        fun h => absurd h hmod_ne, fun _ => by clear * - hp2 hd3; omega⟩
    · refine ⟨by clear * - hsa; omega, by clear * - hsb; omega, by clear * - hp1 hd1; omega,
        fun h => absurd h hmod_ne, fun _ => by clear * - hp2 hd3; omega⟩

/-- Accumulated suffix potential and `kGlob` bounds over any `[2*m+1 .. rEnd]` prefix of epochs
under `HistFollowsRepNext m hist` when `(impliedTranscript π₀ x y hist rEnd).length < π₀.len`. -/
theorem repEpoch_potentials {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (hfol : HistFollowsRepNext m hist) (hm : 2 * m ≤ hist.length)
    (rEnd : Nat) (hr2m : 2 * m ≤ rEnd) (hrEnd : rEnd ≤ hist.length)
    (hk_lt : (impliedTranscript π₀ x y hist rEnd).length < π₀.len) :
    let uncA := uncOf π₀ x y hist .alice
    let uncB := uncOf π₀ x y hist .bob
    let corA := corOf π₀ x y hist .alice
    let corB := corOf π₀ x y hist .bob
    let uA1 := countPredUp uncA (2 * m)
    let cA1 := countPredUp corA (2 * m)
    let uB1 := countPredUp uncB (2 * m)
    let cB1 := countPredUp corB (2 * m)
    let sufRes := extractRepEpochsAux m hist rEnd (2 * m + 1) none
    let eps := sufRes.1
    let remA := sufRes.2.2.2.1
    let remB := sufRes.2.2.2.2.1
    let k := (impliedTranscript π₀ x y hist rEnd).length
    let pB := lastPartyUnc π₀ x y hist .bob rEnd
    let eA_notCC := countEpP eps (fun ep => epIsExParty .alice ep &&
      (uncA ep.startRound || uncA ep.endRound))
    let eB_notCC := countEpP eps (fun ep => epIsExParty .bob ep &&
      (uncB (ep.startRound + 1) || uncB ep.endRound))
    let cA_notA2 := countEpP eps (fun ep => !uncA ep.startRound) +
      (if remA = 1 ∧ !uncA (rEnd - if remB = 1 then 1 else 0) then 1 else 0)
    let cA_in := countPredUp corA rEnd - cA1
    let cB_in := countPredUp corB rEnd - cB1
    let uB_ep := countEpP eps (fun ep =>
      if epIsExParty .bob ep then uncB ep.endRound else uncB (ep.startRound + 1)) +
      (if remB = 1 ∧ uncB rEnd then 1 else 0)
    let uA_ep := countEpP eps (fun ep => uncA ep.startRound) +
      (if remA = 1 ∧ remB = 1 ∧ uncA (rEnd - 1) then 1 else 0)
    let uA_trail := if remA = 1 ∧ remB = 0 ∧ uncA rEnd then 1 else 0
    2 * (uB1 + uB_ep) + phiBonus k pB ≤ 2 * (cA1 + cA_notA2) + k ∧
    (remA = 1 ∧ remB = 0 →
      2 * (uA1 + uA_ep) + phiBonus (impliedTranscript π₀ x y hist (rEnd - 1)).length
          (lastPartyUnc π₀ x y hist .bob (rEnd - 1)) ≤
        2 * (cB1 + cB_in) + (impliedTranscript π₀ x y hist (rEnd - 1)).length ∧
      2 * (uA1 + uA_ep + uA_trail) ≤ 2 * (cB1 + cB_in) + k + 1) ∧
    (¬(remA = 1 ∧ remB = 0) →
      2 * (uA1 + uA_ep) + phiBonus k pB ≤ 2 * (cB1 + cB_in) + k) ∧
    uA1 + eA_notCC + eB_notCC + kGlobBonus k pB ≤ cB1 + cB_in + cA_in + k ∧
    uB1 + eA_notCC + eB_notCC + kGlobBonus k pB ≤ cA1 + cA_in + cB_in + k := by
  have h2m_lt : (impliedTranscript π₀ x y hist (2 * m)).length < π₀.len :=
    lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist hr2m) hk_lt
  have hbase := repPrefix_2m_potentials π₀ x y m hist hn hfol hm (2 * m) le_rfl h2m_lt
  rcases hbase with ⟨_, _, hB2m, hEv2m, _⟩
  rcases hEv2m (by omega) with ⟨hA2m, hKGA, hKGB⟩
  have halign := (begy_lemma_4_6_rep_prefix m hist hfol hm).2.2.2.2.1
  have hcorMono : ∀ who a b, a ≤ b →
      countPredUp (corOf π₀ x y hist who) a ≤ countPredUp (corOf π₀ x y hist who) b :=
    fun who _ _ hab => countPredUp_mono _ hab
  have hstepCor : ∀ r, r < hist.length →
      (speakerAt? hist (r + 1) = some .alice →
        countPredUp (corOf π₀ x y hist .alice) (r + 1) =
          countPredUp (corOf π₀ x y hist .alice) r +
            (if uncOf π₀ x y hist .alice (r + 1) then 0 else 1) ∧
        countPredUp (corOf π₀ x y hist .bob) (r + 1) =
          countPredUp (corOf π₀ x y hist .bob) r) ∧
      (speakerAt? hist (r + 1) = some .bob →
        countPredUp (corOf π₀ x y hist .alice) (r + 1) =
          countPredUp (corOf π₀ x y hist .alice) r ∧
        countPredUp (corOf π₀ x y hist .bob) (r + 1) =
          countPredUp (corOf π₀ x y hist .bob) r +
            (if uncOf π₀ x y hist .bob (r + 1) then 0 else 1)) := by
    intro r _
    refine ⟨fun ha => ⟨?_, ?_⟩, fun hb => ⟨?_, ?_⟩⟩ <;>
      · simp [countPredUp, corOf, *]
        try (cases uncOf π₀ x y hist _ (r + 1) <;> rfl)
  have hind : ∀ d (j : Nat) (pEx : Option Party),
      rEnd + 1 - j ≤ d → 2 * m + 1 ≤ j → j ≤ rEnd + 1 →
      (∀ k, k < rEnd → j ≤ k + 1 → ∀ sA sB,
        (nextStepRepAux m (hist.take k) j sA sB pEx).1 =
          (nextStepRepAux m (hist.take k) 1 0 0 none).1) →
      ∀ uB0 cA0 uA0 cB0 eNotCC0 cTot0 : Nat,
        2 * (countPredUp (uncOf π₀ x y hist .bob) (2 * m) + uB0) +
            phiBonus (impliedTranscript π₀ x y hist (j - 1)).length
              (lastPartyUnc π₀ x y hist .bob (j - 1)) ≤
          2 * (countPredUp (corOf π₀ x y hist .alice) (2 * m) + cA0) +
            (impliedTranscript π₀ x y hist (j - 1)).length →
        2 * (countPredUp (uncOf π₀ x y hist .alice) (2 * m) + uA0) +
            phiBonus (impliedTranscript π₀ x y hist (j - 1)).length
              (lastPartyUnc π₀ x y hist .bob (j - 1)) ≤
          2 * (countPredUp (corOf π₀ x y hist .bob) (2 * m) + cB0) +
            (impliedTranscript π₀ x y hist (j - 1)).length →
        countPredUp (uncOf π₀ x y hist .alice) (2 * m) + eNotCC0 +
            kGlobBonus (impliedTranscript π₀ x y hist (j - 1)).length
              (lastPartyUnc π₀ x y hist .bob (j - 1)) ≤
          countPredUp (corOf π₀ x y hist .bob) (2 * m) + cTot0 +
            (impliedTranscript π₀ x y hist (j - 1)).length →
        countPredUp (uncOf π₀ x y hist .bob) (2 * m) + eNotCC0 +
            kGlobBonus (impliedTranscript π₀ x y hist (j - 1)).length
              (lastPartyUnc π₀ x y hist .bob (j - 1)) ≤
          countPredUp (corOf π₀ x y hist .alice) (2 * m) + cTot0 +
            (impliedTranscript π₀ x y hist (j - 1)).length →
        countPredUp (corOf π₀ x y hist .alice) (j - 1) +
            countPredUp (corOf π₀ x y hist .bob) (j - 1) ≤
          countPredUp (corOf π₀ x y hist .alice) (2 * m) +
            countPredUp (corOf π₀ x y hist .bob) (2 * m) + cTot0 →
        let res := extractRepEpochsAux m hist rEnd j pEx
        let eps := res.1
        let remA := res.2.2.2.1
        let remB := res.2.2.2.2.1
        let eA_notCC := countEpP eps (fun ep => epIsExParty .alice ep &&
          (uncOf π₀ x y hist .alice ep.startRound || uncOf π₀ x y hist .alice ep.endRound))
        let eB_notCC := countEpP eps (fun ep => epIsExParty .bob ep &&
          (uncOf π₀ x y hist .bob (ep.startRound + 1) || uncOf π₀ x y hist .bob ep.endRound))
        let cA_notA2 := countEpP eps (fun ep => !uncOf π₀ x y hist .alice ep.startRound) +
          (if remA = 1 ∧ !uncOf π₀ x y hist .alice (rEnd - if remB = 1 then 1 else 0) then 1 else 0)
        let uB_ep := countEpP eps (fun ep =>
          if epIsExParty .bob ep then uncOf π₀ x y hist .bob ep.endRound
          else uncOf π₀ x y hist .bob (ep.startRound + 1)) +
          (if remB = 1 ∧ uncOf π₀ x y hist .bob rEnd then 1 else 0)
        let uA_ep := countEpP eps (fun ep => uncOf π₀ x y hist .alice ep.startRound) +
          (if remA = 1 ∧ remB = 1 ∧ uncOf π₀ x y hist .alice (rEnd - 1) then 1 else 0)
        let uA_trail := if remA = 1 ∧ remB = 0 ∧ uncOf π₀ x y hist .alice rEnd then 1 else 0
        let cB_suf := cB0 + (countPredUp (corOf π₀ x y hist .bob) rEnd -
          countPredUp (corOf π₀ x y hist .bob) (j - 1))
        let cTot_suf := cTot0 + (countPredUp (corOf π₀ x y hist .alice) rEnd -
          countPredUp (corOf π₀ x y hist .alice) (j - 1)) +
          (countPredUp (corOf π₀ x y hist .bob) rEnd -
            countPredUp (corOf π₀ x y hist .bob) (j - 1))
        2 * (countPredUp (uncOf π₀ x y hist .bob) (2 * m) + uB0 + uB_ep) +
            phiBonus (impliedTranscript π₀ x y hist rEnd).length
              (lastPartyUnc π₀ x y hist .bob rEnd) ≤
          2 * (countPredUp (corOf π₀ x y hist .alice) (2 * m) + cA0 + cA_notA2) +
            (impliedTranscript π₀ x y hist rEnd).length ∧
        (remA = 1 ∧ remB = 0 →
          2 * (countPredUp (uncOf π₀ x y hist .alice) (2 * m) + uA0 + uA_ep) +
              phiBonus (impliedTranscript π₀ x y hist (rEnd - 1)).length
                (lastPartyUnc π₀ x y hist .bob (rEnd - 1)) ≤
            2 * (countPredUp (corOf π₀ x y hist .bob) (2 * m) + cB_suf) +
              (impliedTranscript π₀ x y hist (rEnd - 1)).length ∧
          2 * (countPredUp (uncOf π₀ x y hist .alice) (2 * m) + uA0 + uA_ep + uA_trail) ≤
            2 * (countPredUp (corOf π₀ x y hist .bob) (2 * m) + cB_suf) +
              (impliedTranscript π₀ x y hist rEnd).length + 1) ∧
        (¬(remA = 1 ∧ remB = 0) →
          2 * (countPredUp (uncOf π₀ x y hist .alice) (2 * m) + uA0 + uA_ep) +
              phiBonus (impliedTranscript π₀ x y hist rEnd).length
                (lastPartyUnc π₀ x y hist .bob rEnd) ≤
            2 * (countPredUp (corOf π₀ x y hist .bob) (2 * m) + cB_suf) +
              (impliedTranscript π₀ x y hist rEnd).length) ∧
        countPredUp (uncOf π₀ x y hist .alice) (2 * m) + eNotCC0 + eA_notCC + eB_notCC +
            kGlobBonus (impliedTranscript π₀ x y hist rEnd).length
              (lastPartyUnc π₀ x y hist .bob rEnd) ≤
          countPredUp (corOf π₀ x y hist .bob) (2 * m) + cTot_suf +
            (impliedTranscript π₀ x y hist rEnd).length ∧
        countPredUp (uncOf π₀ x y hist .bob) (2 * m) + eNotCC0 + eA_notCC + eB_notCC +
            kGlobBonus (impliedTranscript π₀ x y hist rEnd).length
              (lastPartyUnc π₀ x y hist .bob rEnd) ≤
          countPredUp (corOf π₀ x y hist .alice) (2 * m) + cTot_suf +
            (impliedTranscript π₀ x y hist rEnd).length := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        intro j pEx hbd hj2m hjr hal uB0 cA0 uA0 cB0 eNotCC0 cTot0 ihB ihA ikgA ikgB hct
        by_cases hdone : rEnd < j
        · have hj_eq : j = rEnd + 1 := by omega
          subst hj_eq
          dsimp only
          rw [extractRepAux_lt m hist rEnd (rEnd + 1) pEx hdone]
          simp only [Nat.add_sub_cancel] at ihB ihA ikgA ikgB
          simp only [countEpP, List.countP_nil, Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
          refine ⟨ihB, fun h => by omega, fun _ => ihA, by simpa using ikgA, by simpa using ikgB⟩
        · by_cases h1 : rEnd = j
          · subst h1
            dsimp only
            rw [extractRepAux_eq m hist rEnd rEnd pEx rfl]
            have hsp1 : speakerAt? hist rEnd = some .alice := by
              have hfk := hfol (rEnd - 1) (by omega)
              rw [Nat.sub_add_cancel (by omega : 1 ≤ rEnd)] at hfk
              rw [hfk]; congr 1; dsimp only [alg1RepNext]
              rw [← hal (rEnd - 1) (by omega) (by omega) 0 0,
                nextStepRepAux_take_match m hist 2 (rEnd - 1) rEnd 0 0 pEx (by omega) (by omega)]
              simp [Nat.sub_add_cancel (by omega : 1 ≤ rEnd)]
            have hlt_prev : (impliedTranscript π₀ x y hist (rEnd - 1)).length < π₀.len :=
              lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hk_lt
            let k2_0 : Fin 2 :=
              ⟨(impliedTranscript π₀ x y hist (rEnd - 1)).length % 2, Nat.mod_lt _ (by decide)⟩
            let lA_0 := lastPartyUnc π₀ x y hist .alice (rEnd - 1)
            let lB_0 := lastPartyUnc π₀ x y hist .bob (rEnd - 1)
            let res1 := simStepMod .alice (uncOf π₀ x y hist .alice rEnd) (k2_0, lA_0, lB_0)
            have hm1 := simStepMod_matches π₀ x y hist hn (by omega) hrEnd .alice hsp1 hlt_prev
              k2_0 lA_0 lB_0 rfl rfl rfl
            have hdec := dec_step1A_phi_ok k2_0 lA_0 lB_0 (uncOf π₀ x y hist .alice rEnd)
            have hsc := hstepCor (rEnd - 1) (by omega)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ rEnd)] at hsc
            rcases hsc.1 hsp1 with ⟨hca, hcb⟩
            have hpb0 : phiBonus (impliedTranscript π₀ x y hist (rEnd - 1)).length
                  (lastPartyUnc π₀ x y hist .bob (rEnd - 1)) =
                phiBonus k2_0.val lB_0 := phiBonus_mod_eq _ _
            have hpb1 : phiBonus (impliedTranscript π₀ x y hist rEnd).length
                  (lastPartyUnc π₀ x y hist .bob rEnd) = phiBonus res1.2.1.val res1.2.2.2 := by
              rw [phiBonus_mod_eq, hm1.2.1, hm1.2.2.2]
            have hkg0 : kGlobBonus (impliedTranscript π₀ x y hist (rEnd - 1)).length
                  (lastPartyUnc π₀ x y hist .bob (rEnd - 1)) =
                kGlobBonus k2_0.val lB_0 := kGlobBonus_mod_eq _ _
            have hkg1 : kGlobBonus (impliedTranscript π₀ x y hist rEnd).length
                  (lastPartyUnc π₀ x y hist .bob rEnd) = kGlobBonus res1.2.1.val res1.2.2.2 := by
              rw [kGlobBonus_mod_eq, hm1.2.1, hm1.2.2.2]
            dsimp only [countEpP, List.countP_nil] at hdec ⊢
            rcases hdec with ⟨hd1, hd2, hd3⟩
            have hca' : countPredUp (corOf π₀ x y hist .alice) rEnd -
                countPredUp (corOf π₀ x y hist .alice) (rEnd - 1) =
                (if uncOf π₀ x y hist .alice rEnd then 0 else 1) := by
              clear * - hca; omega
            have hcb' : countPredUp (corOf π₀ x y hist .bob) rEnd -
                countPredUp (corOf π₀ x y hist .bob) (rEnd - 1) = 0 := by
              clear * - hcb; omega
            have hnot : (if (!uncOf π₀ x y hist .alice rEnd) = true then 1 else 0) =
                (if uncOf π₀ x y hist .alice rEnd then 0 else 1) := by
              cases uncOf π₀ x y hist .alice rEnd <;> rfl
            have hk_step : (impliedTranscript π₀ x y hist rEnd).length =
                (impliedTranscript π₀ x y hist (rEnd - 1)).length + res1.1 := hm1.1
            rw [hpb0] at ihB ihA ⊢
            rw [hkg0] at ikgA ikgB
            rw [hpb1, hkg1, hk_step, hca', hcb']
            simp only [true_and, eq_self_iff_true, Nat.one_ne_zero, Ne.symm Nat.one_ne_zero,
              false_and, ↓reduceIte, Nat.sub_zero, hnot, Nat.add_zero]
            set cA_2m := countPredUp (corOf π₀ x y hist .alice) (2 * m)
            set cB_2m := countPredUp (corOf π₀ x y hist .bob) (2 * m)
            set uA_2m := countPredUp (uncOf π₀ x y hist .alice) (2 * m)
            set uB_2m := countPredUp (uncOf π₀ x y hist .bob) (2 * m)
            set k0 := (impliedTranscript π₀ x y hist (rEnd - 1)).length
            set dA := if uncOf π₀ x y hist .alice rEnd then 0 else 1
            set duA := if uncOf π₀ x y hist .alice rEnd then 1 else 0
            set r1k := res1.1
            set pb0 := phiBonus k2_0.val lB_0
            set pb1 := phiBonus res1.2.1.val res1.2.2.2
            set kg0 := kGlobBonus k2_0.val lB_0
            set kg1 := kGlobBonus res1.2.1.val res1.2.2.2
            refine ⟨?_, fun _ => ⟨by clear * - ihA; omega, ?_⟩,
              fun h => absurd True.intro h, ?_, ?_⟩
            · clear * - ihB hd1 hnot; omega
            · clear * - ihA hd3; omega
            · clear * - ikgA hd2; omega
            · clear * - ikgB hd2; omega
          · by_cases h2 : rEnd = j + 1
            · subst h2
              dsimp only
              rw [extractRepAux_eq1 m hist (j + 1) j pEx rfl]
              have hsp1 : speakerAt? hist j = some .alice := by
                have hfk := hfol (j - 1) (by omega)
                rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hfk
                rw [hfk]; congr 1; dsimp only [alg1RepNext]
                rw [← hal (j - 1) (by omega) (by omega) 0 0,
                  nextStepRepAux_take_match m hist 2 (j - 1) j 0 0 pEx (by omega) (by omega)]
                simp [Nat.sub_add_cancel (by omega : 1 ≤ j)]
              have hsp2 : speakerAt? hist (j + 1) = some .bob := by
                have hfk := hfol j (by omega)
                rw [hfk]; congr 1; dsimp only [alg1RepNext]
                rw [← hal j (by omega) (by omega) 0 0,
                  nextStepRepAux_take_match m hist 2 j j 0 0 pEx (by omega) (by omega)]
                simp
              have hlt1 : (impliedTranscript π₀ x y hist j).length < π₀.len :=
                lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hk_lt
              have hsub21 : j - 1 + 2 = j + 1 := by omega
              have hsub11 : j - 1 + 1 = j := by omega
              have hpot := potStep_pair π₀ x y hist hn (j - 1) (by omega)
                (by rwa [hsub11]) (by rwa [hsub21]) (by rwa [hsub11])
              have hkm : (impliedTranscript π₀ x y hist (j - 1)).length ≤
                  (impliedTranscript π₀ x y hist (j + 1)).length :=
                impliedTranscript_length_mono π₀ x y hist (by omega)
              have hsc1 := (hstepCor (j - 1) (by omega)).1 (by rwa [hsub11])
              rw [hsub11] at hsc1
              have hsc2 := (hstepCor j (by omega)).2 hsp2
              dsimp only [countEpP, List.countP_nil] at hpot ⊢
              rw [hsub11, hsub21] at hpot
              rcases hpot with ⟨hpB, hpA, hkga, hkgb, _⟩
              have hca' : countPredUp (corOf π₀ x y hist .alice) (j + 1) -
                  countPredUp (corOf π₀ x y hist .alice) (j - 1) =
                  (if uncOf π₀ x y hist .alice j then 0 else 1) := by
                clear * - hsc1 hsc2; omega
              have hcb' : countPredUp (corOf π₀ x y hist .bob) (j + 1) -
                  countPredUp (corOf π₀ x y hist .bob) (j - 1) =
                  (if uncOf π₀ x y hist .bob (j + 1) then 0 else 1) := by
                clear * - hsc1 hsc2; omega
              have hnot : (if (!uncOf π₀ x y hist .alice j) = true then 1 else 0) =
                  (if uncOf π₀ x y hist .alice j then 0 else 1) := by
                cases uncOf π₀ x y hist .alice j <;> rfl
              simp only [Nat.add_sub_cancel, true_and, eq_self_iff_true, Nat.one_ne_zero,
                Ne.symm Nat.one_ne_zero, false_and, ↓reduceIte, Nat.add_zero]
              rw [hnot]
              refine ⟨?_, fun h => ?_, fun _ => ?_, ?_, ?_⟩
              · clear * - ihB hpB hkm; omega
              · exfalso; clear * - h; omega
              · clear * - ihA hpA hkm hcb'; omega
              · clear * - ikgA hkga hkm hca' hcb'; omega
              · clear * - ikgB hkgb hkm hca' hcb'; omega
            · have hj2 : j + 2 ≤ rEnd := by omega
              have hsp1 : speakerAt? hist j = some .alice := by
                have hfk := hfol (j - 1) (by omega)
                rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hfk
                rw [hfk]; congr 1; dsimp only [alg1RepNext]
                rw [← hal (j - 1) (by omega) (by omega) 0 0,
                  nextStepRepAux_take_match m hist 2 (j - 1) j 0 0 pEx (by omega) (by omega)]
                simp [Nat.sub_add_cancel (by omega : 1 ≤ j)]
              have hsp2 : speakerAt? hist (j + 1) = some .bob := by
                have hfk := hfol j (by omega)
                rw [hfk]; congr 1; dsimp only [alg1RepNext]
                rw [← hal j (by omega) (by omega) 0 0,
                  nextStepRepAux_take_match m hist 2 j j 0 0 pEx (by omega) (by omega)]
                simp
              have hj1' : j - 1 + 1 = j := by omega
              have hj2' : j - 1 + 2 = j + 1 := by omega
              have hj3' : j - 1 + 3 = j + 2 := by omega
              set bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ m)
              set aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ m)
              set bSkip := bRaw || (pEx == some .bob &&
                decide ((parseChain .bob hist (j - 1)).length ≤ m))
              set aSkip := aRaw || (pEx == some .alice &&
                decide ((parseChain .alice hist (j - 1)).length ≤ m))
              cases ha : aSkip <;> cases hb : bSkip
              · -- 2-round (!aSkip && !bSkip)
                dsimp only
                rw [extractRepAux_step_bothF m hist rEnd j pEx hj2 ha hb]
                have hal2 : ∀ k, k < rEnd → j + 2 ≤ k + 1 → ∀ sA sB,
                    (nextStepRepAux m (hist.take k) (j + 2) sA sB none).1 =
                      (nextStepRepAux m (hist.take k) 1 0 0 none).1 := by
                  intro k hk hjk sA sB
                  have hk0 := hal k hk (by omega) 0 0
                  have hsh := (nextStepRepAux_shift m (hist.take k)
                    ((hist.take k).length + 2) (j + 2) sA sB 0 0 none (by omega)).1
                  have hmatch := nextRepAux_take_step_bothF m hist k j 0 0 pEx hjk (by omega) ha hb
                  rw [hsh, ← hk0, hmatch]
                have hlt1 : (impliedTranscript π₀ x y hist j).length < π₀.len :=
                  lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hk_lt
                have hpot := potStep_pair π₀ x y hist hn (j - 1) (by omega)
                  (by rwa [hj1']) (by rwa [hj2']) (by rwa [hj1'])
                dsimp only at hpot
                rw [hj1', hj2'] at hpot
                rcases hpot with ⟨hpB, hpA, _, _, hkg⟩
                have hkm : (impliedTranscript π₀ x y hist (j - 1)).length ≤
                    (impliedTranscript π₀ x y hist (j + 1)).length :=
                  impliedTranscript_length_mono π₀ x y hist (by omega)
                have hsc1 := (hstepCor (j - 1) (by omega)).1 (by rwa [hj1'])
                rw [hj1'] at hsc1
                have hsc2 := (hstepCor j (by omega)).2 hsp2
                have hcmB2 := hcorMono .bob (j + 1) rEnd (by omega)
                have hcmA2 := hcorMono .alice (j + 1) rEnd (by omega)
                let dA := if uncOf π₀ x y hist .alice j then 0 else 1
                let dB := if uncOf π₀ x y hist .bob (j + 1) then 0 else 1
                let duA := if uncOf π₀ x y hist .alice j then 1 else 0
                let duB := if uncOf π₀ x y hist .bob (j + 1) then 1 else 0
                have hj2s : j + 2 - 1 = j + 1 := by omega
                have hsub := ih (d - 1) (by omega) (j + 2) none (by omega) (by omega)
                  (by omega : j + 2 ≤ rEnd + 1) hal2
                  (uB0 + duB) (cA0 + dA) (uA0 + duA) (cB0 + dB) eNotCC0 (cTot0 + dA + dB)
                  (by rw [hj2s]; clear * - ihB hpB hkm; omega)
                  (by rw [hj2s]; clear * - ihA hpA hkm; omega)
                  (by rw [hj2s]; clear * - ikgA hkg hkm; omega)
                  (by rw [hj2s]; clear * - ikgB hkg hkm; omega)
                  (by rw [hj2s]; clear * - hct hsc1 hsc2; omega)
                rcases hsub with ⟨hs1, hs2, hs3, hs4, hs5⟩
                rw [hj2s] at hs2 hs3 hs4 hs5
                have hnot : (if (!uncOf π₀ x y hist .alice j) = true then 1 else 0) = dA := by
                  cases h : uncOf π₀ x y hist .alice j <;> simp [dA, h]
                simp only [countEpP_cons, epIsExParty_alice_mk, epIsExParty_bob_mk,
                  Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                rw [hnot]
                refine ⟨by clear * - hs1; omega, fun h => ?_, fun h => ?_,
                  by clear * - hs4 hcmB2 hcmA2 hsc1 hsc2; omega,
                  by clear * - hs5 hcmB2 hcmA2 hsc1 hsc2; omega⟩
                · rcases hs2 h with ⟨hs2a, hs2b⟩
                  exact ⟨by clear * - hs2a hcmB2 hsc1 hsc2; omega,
                    by clear * - hs2b hcmB2 hsc1 hsc2; omega⟩
                · have hs3' := hs3 h
                  clear * - hs3' hcmB2 hsc1 hsc2; omega
              · -- exA: !aSkip && bSkip
                dsimp only
                rw [extractRepAux_step_exA m hist rEnd j pEx hj2 ha hb]
                have hsp3 : speakerAt? hist (j + 2) = some .alice := by
                  have hfk := hfol (j + 1) (by omega)
                  rw [hfk]; congr 1; dsimp only [alg1RepNext]
                  rw [← hal (j + 1) (by omega) (by omega) 0 0,
                    nextRepAux_take_step_exA m hist (j + 1) j 0 0 pEx le_rfl (by omega) ha hb]
                  simp
                have hal3 : ∀ k, k < rEnd → j + 3 ≤ k + 1 → ∀ sA sB,
                    (nextStepRepAux m (hist.take k) (j + 3) sA sB (some .alice)).1 =
                      (nextStepRepAux m (hist.take k) 1 0 0 none).1 := by
                  intro k hk hjk sA sB
                  have hk0 := hal k hk (by omega) 0 0
                  have hsh := (nextStepRepAux_shift m (hist.take k)
                    ((hist.take k).length + 2) (j + 3) sA sB 0 1 (some .alice) (by omega)).1
                  have hmatch := nextRepAux_take_step_exA m hist k j 0 0 pEx (by omega) (by omega) ha hb
                  have hneq3 : ¬ (k + 1 = j + 2) := by omega
                  simp only [hneq3, ↓reduceIte] at hmatch
                  rw [hsh, ← hk0, hmatch]
                have hlt2 : (impliedTranscript π₀ x y hist (j + 1)).length < π₀.len :=
                  lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hk_lt
                have hpot := (potStep_three π₀ x y hist hn (j - 1) (by omega) .alice
                  (by rwa [hj1']) (by rwa [hj2']) (by rwa [hj3']) (by rwa [hj2'])).1 rfl
                try dsimp only at hpot
                rw [hj1', hj2', hj3'] at hpot
                rcases hpot with ⟨hpB, hpA, hkg⟩
                have hkm : (impliedTranscript π₀ x y hist (j - 1)).length ≤
                    (impliedTranscript π₀ x y hist (j + 2)).length :=
                  impliedTranscript_length_mono π₀ x y hist (by omega)
                have hsc1 := (hstepCor (j - 1) (by omega)).1 (by rwa [hj1'])
                rw [hj1'] at hsc1
                have hsc2 := (hstepCor j (by omega)).2 hsp2
                have hsc3 := (hstepCor (j + 1) (by omega)).1 hsp3
                rw [show j + 1 + 1 = j + 2 from rfl] at hsc3
                have hcmB2 := hcorMono .bob (j + 2) rEnd hj2
                have hcmA2 := hcorMono .alice (j + 2) rEnd hj2
                let dA1 := if uncOf π₀ x y hist .alice j then 0 else 1
                let dA2 := if uncOf π₀ x y hist .alice (j + 2) then 0 else 1
                let dB := if uncOf π₀ x y hist .bob (j + 1) then 0 else 1
                let duA1 := if uncOf π₀ x y hist .alice j then 1 else 0
                let duB := if uncOf π₀ x y hist .bob (j + 1) then 1 else 0
                let eAnc :=
                  if (uncOf π₀ x y hist .alice j || uncOf π₀ x y hist .alice (j + 2)) then 1 else 0
                have hj3s : j + 3 - 1 = j + 2 := by omega
                have hsub := ih (d - 1) (by omega) (j + 3) (some .alice) (by omega) (by omega)
                  (by omega : j + 3 ≤ rEnd + 1) hal3
                  (uB0 + duB) (cA0 + dA1) (uA0 + duA1) (cB0 + dB) (eNotCC0 + eAnc)
                  (cTot0 + dA1 + dA2 + dB)
                  (by rw [hj3s]; clear * - ihB hpB hkm; omega)
                  (by rw [hj3s]; clear * - ihA hpA hkm; omega)
                  (by rw [hj3s]; clear * - ikgA hkg hkm; omega)
                  (by rw [hj3s]; clear * - ikgB hkg hkm; omega)
                  (by rw [hj3s]; clear * - hct hsc1 hsc2 hsc3; omega)
                rcases hsub with ⟨hs1, hs2, hs3, hs4, hs5⟩
                rw [hj3s] at hs2 hs3 hs4 hs5
                have hnot : (if (!uncOf π₀ x y hist .alice j) = true then 1 else 0) = dA1 := by
                  cases h : uncOf π₀ x y hist .alice j <;> simp [dA1, h]
                simp only [countEpP_cons, epIsExParty_alice_mk, epIsExParty_bob_mk,
                  Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                rw [hnot]
                refine ⟨by clear * - hs1; omega, fun h => ?_, fun h => ?_,
                  by clear * - hs4 hcmB2 hcmA2 hsc1 hsc2 hsc3; omega,
                  by clear * - hs5 hcmB2 hcmA2 hsc1 hsc2 hsc3; omega⟩
                · rcases hs2 h with ⟨hs2a, hs2b⟩
                  exact ⟨by clear * - hs2a hcmB2 hsc1 hsc2 hsc3; omega,
                    by clear * - hs2b hcmB2 hsc1 hsc2 hsc3; omega⟩
                · have hs3' := hs3 h
                  clear * - hs3' hcmB2 hsc1 hsc2 hsc3; omega
              · -- exB: aSkip && !bSkip
                dsimp only
                rw [extractRepAux_step_exB m hist rEnd j pEx hj2 ha hb]
                have hsp3 : speakerAt? hist (j + 2) = some .bob := by
                  have hfk := hfol (j + 1) (by omega)
                  rw [hfk]; congr 1; dsimp only [alg1RepNext]
                  rw [← hal (j + 1) (by omega) (by omega) 0 0,
                    nextRepAux_take_step_exB m hist (j + 1) j 0 0 pEx le_rfl (by omega) ha hb]
                  simp
                have hal3 : ∀ k, k < rEnd → j + 3 ≤ k + 1 → ∀ sA sB,
                    (nextStepRepAux m (hist.take k) (j + 3) sA sB (some .bob)).1 =
                      (nextStepRepAux m (hist.take k) 1 0 0 none).1 := by
                  intro k hk hjk sA sB
                  have hk0 := hal k hk (by omega) 0 0
                  have hsh := (nextStepRepAux_shift m (hist.take k)
                    ((hist.take k).length + 2) (j + 3) sA sB 1 0 (some .bob) (by omega)).1
                  have hmatch := nextRepAux_take_step_exB m hist k j 0 0 pEx (by omega) (by omega) ha hb
                  have hneq3 : ¬ (k + 1 = j + 2) := by omega
                  simp only [hneq3, ↓reduceIte] at hmatch
                  rw [hsh, ← hk0, hmatch]
                have hlt2 : (impliedTranscript π₀ x y hist (j + 1)).length < π₀.len :=
                  lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hk_lt
                have hpot := (potStep_three π₀ x y hist hn (j - 1) (by omega) .bob
                  (by rwa [hj1']) (by rwa [hj2']) (by rwa [hj3']) (by rwa [hj2'])).2 rfl
                try dsimp only at hpot
                rw [hj1', hj2', hj3'] at hpot
                rcases hpot with ⟨hpB, hpA, hkg⟩
                have hkm : (impliedTranscript π₀ x y hist (j - 1)).length ≤
                    (impliedTranscript π₀ x y hist (j + 2)).length :=
                  impliedTranscript_length_mono π₀ x y hist (by omega)
                have hsc1 := (hstepCor (j - 1) (by omega)).1 (by rwa [hj1'])
                rw [hj1'] at hsc1
                have hsc2 := (hstepCor j (by omega)).2 hsp2
                have hsc3 := (hstepCor (j + 1) (by omega)).2 hsp3
                rw [show j + 1 + 1 = j + 2 from rfl] at hsc3
                have hcmB2 := hcorMono .bob (j + 2) rEnd hj2
                have hcmA2 := hcorMono .alice (j + 2) rEnd hj2
                let dA := if uncOf π₀ x y hist .alice j then 0 else 1
                let dB1 := if uncOf π₀ x y hist .bob (j + 1) then 0 else 1
                let dB2 := if uncOf π₀ x y hist .bob (j + 2) then 0 else 1
                let duA := if uncOf π₀ x y hist .alice j then 1 else 0
                let duB2 := if uncOf π₀ x y hist .bob (j + 2) then 1 else 0
                let eBnc :=
                  if (uncOf π₀ x y hist .bob (j + 1) || uncOf π₀ x y hist .bob (j + 2)) then 1 else 0
                have hj3s : j + 3 - 1 = j + 2 := by omega
                have hsub := ih (d - 1) (by omega) (j + 3) (some .bob) (by omega) (by omega)
                  (by omega : j + 3 ≤ rEnd + 1) hal3
                  (uB0 + duB2) (cA0 + dA) (uA0 + duA) (cB0 + dB1 + dB2) (eNotCC0 + eBnc)
                  (cTot0 + dA + dB1 + dB2)
                  (by rw [hj3s]; clear * - ihB hpB hkm; omega)
                  (by rw [hj3s]; clear * - ihA hpA hkm; omega)
                  (by rw [hj3s]; clear * - ikgA hkg hkm; omega)
                  (by rw [hj3s]; clear * - ikgB hkg hkm; omega)
                  (by rw [hj3s]; clear * - hct hsc1 hsc2 hsc3; omega)
                rcases hsub with ⟨hs1, hs2, hs3, hs4, hs5⟩
                rw [hj3s] at hs2 hs3 hs4 hs5
                have hnot : (if (!uncOf π₀ x y hist .alice j) = true then 1 else 0) = dA := by
                  cases h : uncOf π₀ x y hist .alice j <;> simp [dA, h]
                simp only [countEpP_cons, epIsExParty_alice_mk, epIsExParty_bob_mk,
                  Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                rw [hnot]
                refine ⟨by clear * - hs1; omega, fun h => ?_, fun h => ?_,
                  by clear * - hs4 hcmB2 hcmA2 hsc1 hsc2 hsc3; omega,
                  by clear * - hs5 hcmB2 hcmA2 hsc1 hsc2 hsc3; omega⟩
                · rcases hs2 h with ⟨hs2a, hs2b⟩
                  exact ⟨by clear * - hs2a hcmB2 hsc1 hsc2 hsc3; omega,
                    by clear * - hs2b hcmB2 hsc1 hsc2 hsc3; omega⟩
                · have hs3' := hs3 h
                  clear * - hs3' hcmB2 hsc1 hsc2 hsc3; omega
              · -- 2-round (aSkip && bSkip)
                dsimp only
                rw [extractRepAux_step_bothT m hist rEnd j pEx hj2 ha hb]
                have hal2 : ∀ k, k < rEnd → j + 2 ≤ k + 1 → ∀ sA sB,
                    (nextStepRepAux m (hist.take k) (j + 2) sA sB none).1 =
                      (nextStepRepAux m (hist.take k) 1 0 0 none).1 := by
                  intro k hk hjk sA sB
                  have hk0 := hal k hk (by omega) 0 0
                  have hsh := (nextStepRepAux_shift m (hist.take k)
                    ((hist.take k).length + 2) (j + 2) sA sB 1 1 none (by omega)).1
                  have hmatch := nextRepAux_take_step_bothT m hist k j 0 0 pEx hjk (by omega) ha hb
                  rw [hsh, ← hk0, hmatch]
                have hlt1 : (impliedTranscript π₀ x y hist j).length < π₀.len :=
                  lt_of_le_of_lt (impliedTranscript_length_mono π₀ x y hist (by omega)) hk_lt
                have hpot := potStep_pair π₀ x y hist hn (j - 1) (by omega)
                  (by rwa [hj1']) (by rwa [hj2']) (by rwa [hj1'])
                dsimp only at hpot
                rw [hj1', hj2'] at hpot
                rcases hpot with ⟨hpB, hpA, _, _, hkg⟩
                have hkm : (impliedTranscript π₀ x y hist (j - 1)).length ≤
                    (impliedTranscript π₀ x y hist (j + 1)).length :=
                  impliedTranscript_length_mono π₀ x y hist (by omega)
                have hsc1 := (hstepCor (j - 1) (by omega)).1 (by rwa [hj1'])
                rw [hj1'] at hsc1
                have hsc2 := (hstepCor j (by omega)).2 hsp2
                have hcmB2 := hcorMono .bob (j + 1) rEnd (by omega)
                have hcmA2 := hcorMono .alice (j + 1) rEnd (by omega)
                let dA := if uncOf π₀ x y hist .alice j then 0 else 1
                let dB := if uncOf π₀ x y hist .bob (j + 1) then 0 else 1
                let duA := if uncOf π₀ x y hist .alice j then 1 else 0
                let duB := if uncOf π₀ x y hist .bob (j + 1) then 1 else 0
                have hj2s : j + 2 - 1 = j + 1 := by omega
                have hsub := ih (d - 1) (by omega) (j + 2) none (by omega) (by omega)
                  (by omega : j + 2 ≤ rEnd + 1) hal2
                  (uB0 + duB) (cA0 + dA) (uA0 + duA) (cB0 + dB) eNotCC0 (cTot0 + dA + dB)
                  (by rw [hj2s]; clear * - ihB hpB hkm; omega)
                  (by rw [hj2s]; clear * - ihA hpA hkm; omega)
                  (by rw [hj2s]; clear * - ikgA hkg hkm; omega)
                  (by rw [hj2s]; clear * - ikgB hkg hkm; omega)
                  (by rw [hj2s]; clear * - hct hsc1 hsc2; omega)
                rcases hsub with ⟨hs1, hs2, hs3, hs4, hs5⟩
                rw [hj2s] at hs2 hs3 hs4 hs5
                have hnot : (if (!uncOf π₀ x y hist .alice j) = true then 1 else 0) = dA := by
                  cases h : uncOf π₀ x y hist .alice j <;> simp [dA, h]
                simp only [countEpP_cons, epIsExParty_alice_mk, epIsExParty_bob_mk,
                  Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  Nat.add_zero]
                rw [hnot]
                refine ⟨by clear * - hs1; omega, fun h => ?_, fun h => ?_,
                  by clear * - hs4 hcmB2 hcmA2 hsc1 hsc2; omega,
                  by clear * - hs5 hcmB2 hcmA2 hsc1 hsc2; omega⟩
                · rcases hs2 h with ⟨hs2a, hs2b⟩
                  exact ⟨by clear * - hs2a hcmB2 hsc1 hsc2; omega,
                    by clear * - hs2b hcmB2 hsc1 hsc2; omega⟩
                · have hs3' := hs3 h
                  clear * - hs3' hcmB2 hsc1 hsc2; omega
  have h0 := hind (rEnd + 1) (2 * m + 1) none (by omega) le_rfl (by omega)
    (fun k hk1 hk2 sA sB => halign k (lt_of_lt_of_le hk1 hrEnd) hk2 sA sB)
    0 0 0 0 0 0
    (by simpa using hB2m) (by simpa using hA2m) (by simpa using hKGA) (by simpa using hKGB)
    (by simp)
  rcases h0 with ⟨hPhi, hSt, hNs, hKg1, hKg2⟩
  simp only [Nat.add_zero, Nat.zero_add, Nat.add_sub_cancel] at hPhi hSt hNs hKg1 hKg2
  refine ⟨hPhi, fun h => ?_, fun h => hNs h, ?_, ?_⟩
  · rcases hSt h with ⟨hSa, hSb⟩
    exact ⟨by simpa [Nat.add_assoc] using hSa, by simpa [Nat.add_assoc] using hSb⟩
  · omega
  · omega

/-- Special `L = 1` bound for `[A₁, B, A₂]` extra-Alice epochs: if `|(impliedTranscript ... rEnd)| = 0`,
every `exA` epoch in `(2*m, rEnd]` with `A₂` uncorrupted must have `B` corrupted inside `(2*m, rEnd]`. -/
theorem hL1_eA_bound {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (hfol : HistFollowsRepNext m hist) (hm : 2 * m ≤ hist.length)
    (rEnd : Nat) (hr2m : 2 * m ≤ rEnd) (hrEnd : rEnd ≤ hist.length)
    (hL : 1 ≤ π₀.len) (hk0 : (impliedTranscript π₀ x y hist rEnd).length = 0) :
    let eps := (extractRepEpochsAux m hist rEnd (2 * m + 1) none).1
    countEpP eps (fun ep => epIsExParty .alice ep && uncOf π₀ x y hist .alice ep.endRound) ≤
      countPredUp (corOf π₀ x y hist .bob) rEnd - countPredUp (corOf π₀ x y hist .bob) (2 * m) := by
  have halign := (begy_lemma_4_6_rep_prefix m hist hfol hm).2.2.2.2.1
  have hpart := extractRepEpochsAux_partition_from m hist hfol (rEnd + 1 - (2 * m + 1)) rEnd
    (2 * m + 1) none hrEnd le_rfl (by omega) (by omega)
    (fun k hk1 hk2 sA sB => halign k (lt_of_lt_of_le hk1 hrEnd) hk2 sA sB)
  rcases hpart with ⟨hpw, _, _, _, _, _, _, _, _, _, _, heps⟩
  set eps := (extractRepEpochsAux m hist rEnd (2 * m + 1) none).1
  have hinj : ∀ ep ∈ eps, epIsExParty .alice ep = true →
      uncOf π₀ x y hist .alice ep.endRound = true →
      2 * m < ep.startRound + 1 ∧ ep.startRound + 1 ≤ rEnd ∧
        corOf π₀ x y hist .bob (ep.startRound + 1) = true := by
    intro ep hep hexA huncA2
    rcases heps ep hep with ⟨hs, he, hl, _, hspB, _, _, _, _, h2, h1⟩
    have hexA' : ep.aSkipped = false ∧ ep.bSkipped = true := by
      dsimp only [epIsExParty] at hexA
      simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hexA
      exact hexA
    have hend2 : ep.endRound = ep.startRound + 2 := by
      rcases hl with h1' | h2'
      · exfalso
        have ha := (h1 (by omega)).1
        rw [hexA'.1, hexA'.2] at ha; cases ha
      · omega
    have hspA2 : speakerAt? hist ep.endRound = some .alice := by
      have h2' := h2 hend2
      rw [h2'.2.1]
      exact h2'.2.2.2.mpr ⟨hexA'.2, hexA'.1⟩
    have hcorB : corOf π₀ x y hist .bob (ep.startRound + 1) = true := by
      by_contra hnc
      have huncB : uncOf π₀ x y hist .bob (ep.startRound + 1) = true := by
        dsimp only [corOf] at hnc
        simp only [hspB, decide_true, Bool.true_and, Bool.not_eq_true'] at hnc
        exact Bool.eq_true_of_not_eq_false (by intro hf; simp [hf] at hnc)
      have hprev : prevOpposite hist ep.endRound = ep.startRound + 1 := by
        dsimp only [prevOpposite]
        rw [hspA2, hend2]
        have hre : ep.startRound + 2 - 1 = ep.startRound + 1 := by omega
        rw [hre]
        exact prevSameParty_eq_of_speaker hist .bob (ep.startRound + 1) (by omega) hspB
      have hlt0 : (impliedTranscript π₀ x y hist (ep.endRound - 1)).length < π₀.len := by
        have hm0 := impliedTranscript_length_mono π₀ x y hist (by omega : ep.endRound - 1 ≤ rEnd)
        omega
      have hstep := impliedTranscript_length_step π₀ x y hist hn (by omega : 0 < ep.endRound)
        (by omega : ep.endRound ≤ hist.length) .alice hspA2 hlt0
      have hk_prev : (impliedTranscript π₀ x y hist (ep.endRound - 1)).length = 0 := by
        have hm0 := impliedTranscript_length_mono π₀ x y hist (by omega : ep.endRound - 1 ≤ rEnd)
        omega
      have hopp_t : (decide (prevOpposite hist ep.endRound = 0) ||
          isUncorruptedBoth π₀ x y hist (prevOpposite hist ep.endRound)) = true := by
        rw [hprev, isUncorruptedBoth_eq_of_speaker _ _ _ _ _ .bob hspB, huncB]
        simp
      have hstep' : (impliedTranscript π₀ x y hist ep.endRound).length = 1 := by
        rw [hstep, hk_prev, huncA2, hopp_t]
        simp
      have hmono := impliedTranscript_length_mono π₀ x y hist he
      omega
    exact ⟨by omega, by omega, hcorB⟩
  let L := ((eps.filter (fun ep => epIsExParty .alice ep && uncOf π₀ x y hist .alice ep.endRound)).map
    (fun ep => ep.startRound + 1)).reverse
  have hpw_L : L.Pairwise (· > ·) := by
    have hpw_f : (eps.filter (fun ep => epIsExParty .alice ep &&
        uncOf π₀ x y hist .alice ep.endRound)).Pairwise
        (fun e₁ e₂ => e₁.startRound + 1 < e₂.startRound + 1) := by
      refine (hpw.filter _).imp_of_mem ?_
      intro e₁ e₂ he₁ _ _
      rcases heps e₁ (List.mem_filter.mp he₁).1 with ⟨_, _, hl1, _⟩
      omega
    rw [List.pairwise_reverse]
    simpa [List.pairwise_map] using hpw_f
  have hcnt_L : countEpP eps (fun ep => epIsExParty .alice ep && uncOf π₀ x y hist .alice ep.endRound) =
      L.length := by
    simp [L, countEpP, List.length_reverse, List.length_map, List.countP_eq_length_filter]
  have hL_le := pairwise_gt_length_le_countPredUp rEnd
    (fun r => decide (2 * m < r) && corOf π₀ x y hist .bob r) L hpw_L (fun q hq => by
      rw [List.mem_reverse, List.mem_map] at hq
      rcases hq with ⟨ep, hep, rfl⟩
      rcases List.mem_filter.mp hep with ⟨hep', hfl⟩
      rcases Bool.and_eq_true_iff.mp hfl with ⟨h1, h2⟩
      rcases hinj ep hep' h1 h2 with ⟨hm1, hm2, hcb⟩
      exact ⟨by omega, hm2, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm1, hcb⟩⟩)
  have hdiff_eq : countPredUp (fun r => decide (2 * m < r) && corOf π₀ x y hist .bob r) rEnd ≤
      countPredUp (corOf π₀ x y hist .bob) rEnd - countPredUp (corOf π₀ x y hist .bob) (2 * m) := by
    have hsplit_cor : ∀ b, 2 * m ≤ b →
        countPredUp (fun r => decide (2 * m < r) && corOf π₀ x y hist .bob r) b +
          countPredUp (corOf π₀ x y hist .bob) (2 * m) =
        countPredUp (corOf π₀ x y hist .bob) b := by
      intro b hb
      induction b with
      | zero =>
          have hm0 : 2 * m = 0 := by omega
          rw [hm0]
          rfl
      | succ b' ihb =>
          by_cases hbe : 2 * m = b' + 1
          · rw [← hbe]
            suffices hz : ∀ k ≤ 2 * m,
                countPredUp (fun r => decide (2 * m < r) && corOf π₀ x y hist .bob r) k = 0 from by
              rw [hz (2 * m) le_rfl, Nat.zero_add]
            intro k hk
            induction k with
            | zero => rfl
            | succ k' ihk =>
                have hn : ¬ 2 * m < k' + 1 := by omega
                simp [countPredUp, hn, ihk (by omega)]
          · have hih := ihb (by omega)
            dsimp only [countPredUp]
            have hgt : 2 * m < b' + 1 := by omega
            simp only [hgt, decide_true, Bool.true_and]
            omega
    have := hsplit_cor rEnd hr2m
    omega
  omega

/-! ## Section 2: Unified Epoch Counting, Skip-Chains, & Tail Bounds -/

/-- Split epoch count `P` into `P && Q` and `P && !Q`. -/
theorem countEpP_split (eps : List Alg1RepEpoch) (P Q : Alg1RepEpoch → Bool) :
    countEpP eps P = countEpP eps (fun ep => P ep && Q ep) +
      countEpP eps (fun ep => P ep && !Q ep) := by
  induction eps with
  | nil => simp [countEpP]
  | cons ep rest ih =>
      simp only [countEpP, List.countP_cons] at ih ⊢
      cases P ep <;> cases Q ep <;> simp <;> omega

/-- Congruence of epoch count `countEpP` over list membership. -/
theorem countEpP_congr {eps : List Alg1RepEpoch} {P Q : Alg1RepEpoch → Bool}
    (h : ∀ ep ∈ eps, P ep = Q ep) :
    countEpP eps P = countEpP eps Q := by
  induction eps with
  | nil => rfl
  | cons ep rest ih =>
      simp only [countEpP, List.countP_cons, h ep List.mem_cons_self]
      rw [show List.countP P rest = List.countP Q rest from
        ih (fun e he => h e (List.mem_cons_of_mem _ he))]

/-- Monotonicity of `countEpP` under pointwise Boolean implication. -/
theorem countEpP_le_of_imp {eps : List Alg1RepEpoch} {P Q : Alg1RepEpoch → Bool}
    (h : ∀ ep ∈ eps, P ep = true → Q ep = true) :
    countEpP eps P ≤ countEpP eps Q := by
  induction eps with
  | nil => exact le_rfl
  | cons ep rest ih =>
      have ih0 := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      simp only [countEpP, List.countP_cons] at ih0 ⊢
      cases hP : P ep
      · simp; omega
      · have hQ := h ep List.mem_cons_self hP
        simp [hQ]; omega

/-- Additivity of `countEpP` across list concatenation. -/
theorem countEpP_append (eps₁ eps₂ : List Alg1RepEpoch) (P : Alg1RepEpoch → Bool) :
    countEpP (eps₁ ++ eps₂) P = countEpP eps₁ P + countEpP eps₂ P := by
  simp [countEpP, List.countP_append]

/-- Split interval round count `countPredBetween P a c` at `a ≤ b ≤ c`. -/
theorem countPredBetween_split (P : Nat → Bool) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    countPredBetween P a c = countPredBetween P a b + countPredBetween P b c := by
  dsimp only [countPredBetween]
  have h1 := countPredUp_mono P hab
  have h2 := countPredUp_mono P hbc
  omega

/-- Single-step formula for `countPredBetween P a (a + 1)`. -/
theorem countPredBetween_step (P : Nat → Bool) (a : Nat) :
    countPredBetween P a (a + 1) = if P (a + 1) then 1 else 0 := by
  dsimp only [countPredBetween, countPredUp]
  omega

/-- Monotonicity of `countPredBetween` under interval-restricted implication. -/
theorem countPredBetween_le_of_imp (P Q : Nat → Bool) {a b : Nat} (hab : a ≤ b)
    (himp : ∀ r, a < r → r ≤ b → P r = true → Q r = true) :
    countPredBetween P a b ≤ countPredBetween Q a b := by
  dsimp only [countPredBetween]
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
  | succ b' ih =>
      by_cases heq : a = b' + 1
      · subst heq; simp
      · have ih0 := ih (by omega) (fun r h1 h2 => himp r h1 (by omega))
        have hPm := countPredUp_mono P (by omega : a ≤ b')
        have hQm := countPredUp_mono Q (by omega : a ≤ b')
        dsimp only [countPredUp]
        cases hP : P (b' + 1)
        · simp; split_ifs <;> omega
        · have hQ := himp (b' + 1) (by omega) le_rfl hP
          simp [hQ]; omega

/-- Raw skip-check flag of `who` in an `Alg1RepEpoch` (`aRaw` or `bRaw`). -/
def epRawOf (who : Party) (ep : Alg1RepEpoch) : Bool :=
  if who = .alice then ep.aRaw else ep.bRaw

/-- Effective skip flag of `who` in an `Alg1RepEpoch` (`aSkipped` or `bSkipped`). -/
def epSkOf (who : Party) (ep : Alg1RepEpoch) : Bool :=
  if who = .alice then ep.aSkipped else ep.bSkipped

/-- Equivalence between `epIsSkipMain who ep` and `epSkOf who ep`. -/
theorem epIsSkipMain_eq_epSkOf (who : Party) (ep : Alg1RepEpoch) :
    epIsSkipMain who ep = epSkOf who ep := by
  cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
    simp [epIsSkipMain, epSkOf, epIsBothTT, epIsExParty, Party.other, ha, hb]

/-- Bundled `12` epoch sub-counters for party `who : Party` over completed repaired epochs `eps`. -/
structure RepPartyCounts where
  m_1 : Nat
  u_fb_u : Nat
  u_fb_c : Nat
  c_1 : Nat
  c_fb_c : Nat
  c_fb_u : Nat
  u_ns_ff : Nat
  c_ns_ff : Nat
  e_uu : Nat
  e_uc : Nat
  e_cu : Nat
  e_cc : Nat

/-- Compute all `12` repaired-epoch sub-counters for party `who` over `eps`. -/
def repPartyCounts {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) (who : Party) (eps : List Alg1RepEpoch) : RepPartyCounts :=
  let u := uncOf π₀ x y hist who
  let pr := epPrimaryRound who
  let sk := epIsSkipMain who
  let rw := epRawOf who
  let ex := epIsExParty who
  { m_1 := countEpP eps (fun ep => sk ep && rw ep && u (pr ep))
    u_fb_u := countEpP eps (fun ep => sk ep && !rw ep && u (pr ep) && u (ep.startRound - 1))
    u_fb_c := countEpP eps (fun ep => sk ep && !rw ep && u (pr ep) && !u (ep.startRound - 1))
    c_1 := countEpP eps (fun ep => sk ep && rw ep && !u (pr ep))
    c_fb_c := countEpP eps (fun ep => sk ep && !rw ep && !u (pr ep) && !u (ep.startRound - 1))
    c_fb_u := countEpP eps (fun ep => sk ep && !rw ep && !u (pr ep) && u (ep.startRound - 1))
    u_ns_ff := countEpP eps (fun ep => epIsBothFF ep && u (pr ep))
    c_ns_ff := countEpP eps (fun ep => epIsBothFF ep && !u (pr ep))
    e_uu := countEpP eps (fun ep => ex ep && u (pr ep) && u ep.endRound)
    e_uc := countEpP eps (fun ep => ex ep && u (pr ep) && !u ep.endRound)
    e_cu := countEpP eps (fun ep => ex ep && !u (pr ep) && u ep.endRound)
    e_cc := countEpP eps (fun ep => ex ep && !u (pr ep) && !u ep.endRound) }

/-- Partition identities relating `repPartyCounts` sub-counters to epoch totals. -/
theorem repPartyCounts_sums {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) (who : Party) (eps : List Alg1RepEpoch) :
    let st := repPartyCounts π₀ x y hist who eps
    countEpP eps epIsBothTT + countEpP eps (epIsExParty who.other) =
      st.m_1 + st.u_fb_u + st.u_fb_c + st.c_1 + st.c_fb_c + st.c_fb_u ∧
    countEpP eps epIsBothFF = st.u_ns_ff + st.c_ns_ff ∧
    countEpP eps (epIsExParty who) = st.e_uu + st.e_uc + st.e_cu + st.e_cc := by
  intro st
  have h1 : countEpP eps epIsBothTT + countEpP eps (epIsExParty who.other) =
      countEpP eps (epIsSkipMain who) := by
    rw [countEpP_split eps (epIsSkipMain who) epIsBothTT]
    congr 1
    · apply countEpP_congr; intro ep _
      cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
        simp [epIsSkipMain, epIsBothTT, epIsExParty, Party.other, ha, hb]
    · apply countEpP_congr; intro ep _
      cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
        simp [epIsSkipMain, epIsBothTT, epIsExParty, Party.other, ha, hb]
  have h2 := countEpP_split eps (epIsSkipMain who) (epRawOf who)
  have h2a := countEpP_split eps (fun ep => epIsSkipMain who ep && epRawOf who ep)
    (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
  have h2b := countEpP_split eps (fun ep => epIsSkipMain who ep && !epRawOf who ep)
    (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
  have h2bu := countEpP_split eps
    (fun ep => epIsSkipMain who ep && !epRawOf who ep && uncOf π₀ x y hist who (epPrimaryRound who ep))
    (fun ep => uncOf π₀ x y hist who (ep.startRound - 1))
  have h2bc := countEpP_split eps
    (fun ep => epIsSkipMain who ep && !epRawOf who ep && !uncOf π₀ x y hist who (epPrimaryRound who ep))
    (fun ep => uncOf π₀ x y hist who (ep.startRound - 1))
  have h3 := countEpP_split eps epIsBothFF (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
  have h4 := countEpP_split eps (epIsExParty who)
    (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
  have h4a := countEpP_split eps
    (fun ep => epIsExParty who ep && uncOf π₀ x y hist who (epPrimaryRound who ep))
    (fun ep => uncOf π₀ x y hist who ep.endRound)
  have h4b := countEpP_split eps
    (fun ep => epIsExParty who ep && !uncOf π₀ x y hist who (epPrimaryRound who ep))
    (fun ep => uncOf π₀ x y hist who ep.endRound)
  refine ⟨by dsimp only [st, repPartyCounts]; omega,
    by dsimp only [st, repPartyCounts]; exact h3,
    by dsimp only [st, repPartyCounts]; omega⟩

/-- Componentwise additivity of `repPartyCounts` under epoch-list concatenation. -/
theorem repPartyCounts_append {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (hist : List (Alg1Entry n)) (who : Party) (eps₁ eps₂ : List Alg1RepEpoch) :
    let s1 := repPartyCounts π₀ x y hist who eps₁
    let s2 := repPartyCounts π₀ x y hist who eps₂
    let sa := repPartyCounts π₀ x y hist who (eps₁ ++ eps₂)
    sa.m_1 = s1.m_1 + s2.m_1 ∧ sa.u_fb_u = s1.u_fb_u + s2.u_fb_u ∧
    sa.u_fb_c = s1.u_fb_c + s2.u_fb_c ∧ sa.c_1 = s1.c_1 + s2.c_1 ∧
    sa.c_fb_c = s1.c_fb_c + s2.c_fb_c ∧ sa.c_fb_u = s1.c_fb_u + s2.c_fb_u ∧
    sa.u_ns_ff = s1.u_ns_ff + s2.u_ns_ff ∧ sa.c_ns_ff = s1.c_ns_ff + s2.c_ns_ff ∧
    sa.e_uu = s1.e_uu + s2.e_uu ∧ sa.e_uc = s1.e_uc + s2.e_uc ∧
    sa.e_cu = s1.e_cu + s2.e_cu ∧ sa.e_cc = s1.e_cc + s2.e_cc := by
  simp only [repPartyCounts, countEpP_append, and_self]

/-- Strictly increasing subset length inequality `L₁ ⊆ L₂ → L₁.length ≤ L₂.length`. -/
theorem pairwise_lt_sub_length_le :
    ∀ (L₂ L₁ : List Nat), L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length
  | [], [], _, _, _ => le_rfl
  | [], a :: _, _, _, hsub => by
      have hm := hsub a List.mem_cons_self
      simp at hm
  | b :: rest, [], _, _, _ => by simp
  | b :: rest, a :: t, hpw1, hpw2, hsub => by
      rw [List.pairwise_cons] at hpw1 hpw2
      by_cases hbin : b ∈ a :: t
      · rcases List.mem_cons.mp hbin with rfl | hbt
        · have htsub : ∀ y ∈ t, y ∈ rest := by
            intro y hy
            have hy2 := hsub y (List.mem_cons_of_mem _ hy)
            rcases List.mem_cons.mp hy2 with rfl | hyr
            · have := hpw1.1 y hy; omega
            · exact hyr
          have ih := pairwise_lt_sub_length_le rest t hpw1.2 hpw2.2 htsub
          simp; omega
        · exfalso
          have hab := hpw1.1 b hbt
          have ham := hsub a List.mem_cons_self
          rcases List.mem_cons.mp ham with rfl | har
          · omega
          · have hba := hpw2.1 a har; omega
      · have hsub' : ∀ x ∈ a :: t, x ∈ rest := by
          intro x hx
          have hx2 := hsub x hx
          rcases List.mem_cons.mp hx2 with rfl | hxr
          · exact absurd hx hbin
          · exact hxr
        have ih := pairwise_lt_sub_length_le rest (a :: t) (List.pairwise_cons.mpr hpw1) hpw2.2 hsub'
        simp only [List.length_cons] at ih ⊢
        omega

/-- Strict monotonicity along mapped intra-epoch rounds from disjoint epochs. -/
theorem ep_filter_map_pairwise_lt (eps : List Alg1RepEpoch) (P : Alg1RepEpoch → Bool)
    (f : Alg1RepEpoch → Nat)
    (hpw : eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (hbd : ∀ ep ∈ eps, P ep = true → ep.startRound ≤ f ep ∧ f ep ≤ ep.endRound) :
    ((eps.filter P).map f).Pairwise (· < ·) := by
  have hf : (eps.filter P).Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) := hpw.filter P
  rw [List.pairwise_map]
  refine hf.imp_of_mem ?_
  intro e₁ e₂ he₁ he₂ hlt
  have hm1 := List.mem_filter.mp he₁
  have hm2 := List.mem_filter.mp he₂
  have hb1 := hbd e₁ hm1.1 hm1.2
  have hb2 := hbd e₂ hm2.1 hm2.2
  omega

/-- Invariance of `parseChain` length between `ep.startRound + 1` and `epPrimaryRound who ep`. -/
theorem parseChain_epPrimaryRound_len {n : Nat} (hist : List (Alg1Entry n))
    (who : Party) (ep : Alg1RepEpoch) (hs : 1 ≤ ep.startRound)
    (hspA : speakerAt? hist ep.startRound = some .alice)
    (hspB : speakerAt? hist (ep.startRound + 1) = some .bob) :
    (parseChain who hist (ep.startRound + 1)).length =
      (parseChain who hist (epPrimaryRound who ep)).length := by
  cases who with
  | bob => rfl
  | alice =>
      dsimp only [parseChain, epPrimaryRound]
      simp only [↓reduceIte]
      have hp1 : prevSameParty hist .alice (ep.startRound + 1) = ep.startRound := by
        dsimp only [prevSameParty]
        rw [hspB]
        exact prevSameParty_eq_of_speaker hist .alice ep.startRound hs hspA
      have hp2 : prevSameParty hist .alice ep.startRound = ep.startRound :=
        prevSameParty_eq_of_speaker hist .alice ep.startRound hs hspA
      rw [hp1, hp2]

/-- Exact chain length equality `(parseChain who hist r).length = countPredUp unc r` at
uncorrupted round `r`. -/
theorem uncOf_parseChain_len {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (who : Party) {r : Nat} (hr : r ≤ hist.length) (hsp : speakerAt? hist r = some who)
    (hunc : uncOf π₀ x y hist who r = true) :
    (parseChain who hist r).length = countPredUp (uncOf π₀ x y hist who) r := by
  have htr : (partyTraceAux π₀ who (ownNextOf π₀ x y who) hist hist.length).1 r = true := by
    rwa [← uncOf_eq_trace]
  have hpos := ((partyTraceAux_spec π₀ who (ownNextOf π₀ x y who) hist hist.length).1 r htr).1
  have hpw := parseFrom_strictly_decreasing who hist (prevSameParty hist who r)
  change (parseChain who hist r).Pairwise (· > ·) at hpw
  have hsub : ∀ q ∈ parseChain who hist r, 0 < q ∧ q ≤ r := by
    intro q hq
    have hc := begy_lemma_4_1_chain π₀ who (ownNextOf π₀ x y who) hist hn hr hsp htr q
    have hq' := (hc.mp hq).2
    have qp := ((partyTraceAux_spec π₀ who (ownNextOf π₀ x y who) hist hist.length).1 q hq').1
    exact ⟨qp, (hc.mp hq).1⟩
  have hiff : ∀ q, 0 < q → q ≤ r →
      (q ∈ parseChain who hist r ↔ uncOf π₀ x y hist who q = true) := by
    intro q _ hqr
    rw [begy_lemma_4_1_chain π₀ who (ownNextOf π₀ x y who) hist hn hr hsp htr q, uncOf_eq_trace]
    exact ⟨fun h => h.2, fun h => ⟨hqr, h⟩⟩
  exact pairwise_gt_length_eq_countPredUp r (uncOf π₀ x y hist who) _ hpw hsub hiff

/-- Agreement of any chain containing uncorrupted `u` with `uncOf` on `[0, u]`. -/
theorem parseFrom_unc_prefix_eq {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) (who : Party)
    {j u : Nat} (hj : j ≤ hist.length) (hu_mem : u ∈ parseChain who hist j)
    (hu_unc : uncOf π₀ x y hist who u = true) :
    ∀ q ≤ u, decide (q ∈ parseChain who hist j) = uncOf π₀ x y hist who q := by
  have htr : (partyTraceAux π₀ who (ownNextOf π₀ x y who) hist hist.length).1 u = true := by
    rwa [← uncOf_eq_trace]
  have hsub := parseFrom_subset_le who hist (prevSameParty hist who j) u hu_mem
  have hp := prevSameParty_lt hist who j
  have hu_le : u ≤ hist.length := Nat.le_trans hsub.2.1 (Nat.le_trans hp hj)
  have hu_sp := hsub.2.2.2
  have hu_prev : prevSameParty hist who u = u :=
    prevSameParty_eq_of_speaker hist who u hsub.1 hu_sp
  intro q hqu
  have hiff := parseFrom_mem_le_iff who hist (prevSameParty hist who j) u hu_mem q hqu
  have hch := begy_lemma_4_1_chain π₀ who (ownNextOf π₀ x y who) hist hn hu_le hu_sp htr q
  dsimp only [parseChain] at hch ⊢
  rw [hu_prev] at hch
  by_cases hqm : q ∈ parseFrom who hist (prevSameParty hist who j)
  · have hq1 := hiff.mp hqm
    have hq2 := (hch.mp hq1).2
    rw [← uncOf_eq_trace] at hq2
    simp [hqm, hq2]
  · have hu_f : uncOf π₀ x y hist who q = false := by
      rw [uncOf_eq_trace]
      by_cases hqt : (partyTraceAux π₀ who (ownNextOf π₀ x y who) hist hist.length).1 q = true
      · exfalso
        have hqt_bd := ((partyTraceAux_spec π₀ who (ownNextOf π₀ x y who) hist hist.length).1 q hqt).1
        exact hqm (hiff.mpr (hch.mpr ⟨by omega, hqt⟩))
      · exact Bool.eq_false_of_not_eq_true hqt
    simp only [hqm, decide_false]
    exact hu_f.symm

/-- Chain-length monotonicity along ancestors `q ∈ parseChain who hist j`. -/
theorem parseChain_mem_chain_len_le {n : Nat} (hist : List (Alg1Entry n))
    (who : Party) {j q : Nat} (hq : q ∈ parseChain who hist j) :
    (parseChain who hist q).length ≤ (parseChain who hist j).length := by
  have hsub := parseFrom_subset_le who hist (prevSameParty hist who j) q hq
  have hpq : prevSameParty hist who q = q :=
    prevSameParty_eq_of_speaker hist who q hsub.1 hsub.2.2.2
  have hpw_q := parseFrom_strictly_decreasing who hist (prevSameParty hist who q)
  have hpw_j := parseFrom_strictly_decreasing who hist (prevSameParty hist who j)
  have hrev_q : (parseChain who hist q).reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]; exact hpw_q
  have hrev_j : (parseChain who hist j).reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]; exact hpw_j
  have hsub_rev : ∀ r ∈ (parseChain who hist q).reverse, r ∈ (parseChain who hist j).reverse := by
    intro r hr
    rw [List.mem_reverse] at hr ⊢
    dsimp only [parseChain] at hr ⊢
    rw [hpq] at hr
    have hrl := (parseFrom_subset_le who hist q r hr).2.1
    exact (parseFrom_mem_le_iff who hist (prevSameParty hist who j) q hq r hrl).mpr hr
  have hl := pairwise_lt_sub_length_le _ _ hrev_q hrev_j hsub_rev
  simpa using hl

/-- Trailing remainder rounds `(remA, remB)` in `extractRepEpochsAux` speak `.alice` at `rEnd`
(when `(1, 0)`) or `.alice, .bob` at `(rEnd - 1, rEnd)` (when `(1, 1)`). -/
theorem extractRepEpochsAux_trailing_speakers {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsRepNext m hist) :
    ∀ d (rEnd j0 : Nat) (p0 : Option Party),
      rEnd + 1 - j0 ≤ d → 1 ≤ j0 → j0 ≤ rEnd + 1 → rEnd ≤ hist.length →
      (∀ k, k < rEnd → j0 ≤ k + 1 → ∀ sA sB,
        (nextStepRepAux m (hist.take k) j0 sA sB p0).1 =
          (nextStepRepAux m (hist.take k) 1 0 0 none).1) →
      let res := extractRepEpochsAux m hist rEnd j0 p0
      let remA := res.2.2.2.1
      let remB := res.2.2.2.2.1
      (remA = 1 → remB = 0 → speakerAt? hist rEnd = some .alice) ∧
      (remA = 1 → remB = 1 →
        speakerAt? hist (rEnd - 1) = some .alice ∧ speakerAt? hist rEnd = some .bob) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro rEnd j0 p0 hbd hj0 hjr hr hal
      by_cases hdone : rEnd < j0
      · have hj : j0 = rEnd + 1 := by omega
        subst hj
        dsimp only
        rw [extractRepAux_lt m hist rEnd (rEnd + 1) p0 hdone]
        exact ⟨fun h => by simp at h, fun h => by simp at h⟩
      · by_cases h1 : rEnd = j0
        · subst h1
          dsimp only
          rw [extractRepAux_eq m hist rEnd rEnd p0 rfl]
          refine ⟨fun _ _ => ?_, fun _ h => by simp at h⟩
          have hfk := hfol (rEnd - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ rEnd)] at hfk
          rw [hfk]; congr 1; dsimp only [alg1RepNext]
          rw [← hal (rEnd - 1) (by omega) (by omega) 0 0,
            nextStepRepAux_take_match m hist 2 (rEnd - 1) rEnd 0 0 p0 (by omega) (by omega)]
          simp [Nat.sub_add_cancel (by omega : 1 ≤ rEnd)]
        · by_cases h2 : rEnd = j0 + 1
          · subst h2
            dsimp only
            rw [extractRepAux_eq1 m hist (j0 + 1) j0 p0 rfl]
            refine ⟨fun _ h => by simp at h, fun _ _ => ?_⟩
            have hA : speakerAt? hist j0 = some .alice := by
              have hfk := hfol (j0 - 1) (by omega)
              rw [Nat.sub_add_cancel (by omega : 1 ≤ j0)] at hfk
              rw [hfk]; congr 1; dsimp only [alg1RepNext]
              rw [← hal (j0 - 1) (by omega) (by omega) 0 0,
                nextStepRepAux_take_match m hist 2 (j0 - 1) j0 0 0 p0 (by omega) (by omega)]
              simp [Nat.sub_add_cancel (by omega : 1 ≤ j0)]
            have hB : speakerAt? hist (j0 + 1) = some .bob := by
              have hfk := hfol j0 (by omega)
              rw [hfk]; congr 1; dsimp only [alg1RepNext]
              rw [← hal j0 (by omega) (by omega) 0 0,
                nextStepRepAux_take_match m hist 2 j0 j0 0 0 p0 (by omega) (by omega)]
              simp
            exact ⟨by simpa [Nat.add_sub_cancel] using hA, hB⟩
          · have hj2 : j0 + 2 ≤ rEnd := by omega
            set bRaw := decide ((parseChain .bob hist (j0 + 1)).length ≤ m)
            set aRaw := decide ((parseChain .alice hist (j0 + 1)).length ≤ m)
            set bSkip := bRaw || (p0 == some .bob &&
              decide ((parseChain .bob hist (j0 - 1)).length ≤ m))
            set aSkip := aRaw || (p0 == some .alice &&
              decide ((parseChain .alice hist (j0 - 1)).length ≤ m))
            cases ha : aSkip <;> cases hb : bSkip
            · dsimp only
              rw [extractRepAux_step_bothF m hist rEnd j0 p0 hj2 ha hb]
              exact ih (d - 1) (by omega) rEnd (j0 + 2) none (by omega) (by omega)
                (by omega) hr (fun k hk hjk sA sB => by
                  have hk0 := hal k hk (by omega) 0 0
                  have hsh := (nextStepRepAux_shift m (hist.take k)
                    ((hist.take k).length + 2) (j0 + 2) sA sB 0 0 none (by omega)).1
                  rw [hsh, ← hk0, nextRepAux_take_step_bothF m hist k j0 0 0 p0 hjk (by omega) ha hb])
            · dsimp only
              rw [extractRepAux_step_exA m hist rEnd j0 p0 hj2 ha hb]
              exact ih (d - 1) (by omega) rEnd (j0 + 3) (some .alice) (by omega) (by omega)
                (by omega) hr (fun k hk hjk sA sB => by
                  have hk0 := hal k hk (by omega) 0 0
                  have hsh := (nextStepRepAux_shift m (hist.take k)
                    ((hist.take k).length + 2) (j0 + 3) sA sB 0 1 (some .alice) (by omega)).1
                  have hmatch := nextRepAux_take_step_exA m hist k j0 0 0 p0 (by omega) (by omega) ha hb
                  have hneq3 : ¬ (k + 1 = j0 + 2) := by omega
                  simp only [hneq3, ↓reduceIte] at hmatch
                  rw [hsh, ← hk0, hmatch])
            · dsimp only
              rw [extractRepAux_step_exB m hist rEnd j0 p0 hj2 ha hb]
              exact ih (d - 1) (by omega) rEnd (j0 + 3) (some .bob) (by omega) (by omega)
                (by omega) hr (fun k hk hjk sA sB => by
                  have hk0 := hal k hk (by omega) 0 0
                  have hsh := (nextStepRepAux_shift m (hist.take k)
                    ((hist.take k).length + 2) (j0 + 3) sA sB 1 0 (some .bob) (by omega)).1
                  have hmatch := nextRepAux_take_step_exB m hist k j0 0 0 p0 (by omega) (by omega) ha hb
                  have hneq3 : ¬ (k + 1 = j0 + 2) := by omega
                  simp only [hneq3, ↓reduceIte] at hmatch
                  rw [hsh, ← hk0, hmatch])
            · dsimp only
              rw [extractRepAux_step_bothT m hist rEnd j0 p0 hj2 ha hb]
              exact ih (d - 1) (by omega) rEnd (j0 + 2) none (by omega) (by omega)
                (by omega) hr (fun k hk hjk sA sB => by
                  have hk0 := hal k hk (by omega) 0 0
                  have hsh := (nextStepRepAux_shift m (hist.take k)
                    ((hist.take k).length + 2) (j0 + 2) sA sB 1 1 none (by omega)).1
                  rw [hsh, ← hk0, nextRepAux_take_step_bothT m hist k j0 0 0 p0 hjk (by omega) ha hb])

/-- Exact round-sum partition across any contiguous epoch tiling `RepEpochTiling j0 p0 eps tilEnd pTail`
ending at `tilEnd = rEnd + 1 - remA - remB`. -/
theorem tiling_predBetween_eq {n : Nat} (hist : List (Alg1Entry n)) (who : Party)
    (Q : Nat → Bool) :
    ∀ (eps : List Alg1RepEpoch) (j0 rEnd remA remB : Nat) (p0 pTail : Option Party),
      1 ≤ j0 → j0 ≤ rEnd + 1 → remB ≤ remA → remA ≤ 1 →
      RepEpochTiling j0 p0 eps (rEnd + 1 - remA - remB) pTail →
      (∀ ep ∈ eps, ep.startRound ≤ ep.endRound ∧
        (ep.endRound - ep.startRound = 1 ∨ ep.endRound - ep.startRound = 2) ∧
        speakerAt? hist ep.startRound = some .alice ∧
        speakerAt? hist (ep.startRound + 1) = some .bob ∧
        (ep.endRound = ep.startRound + 2 →
          ep.aSkipped ≠ ep.bSkipped ∧ speakerAt? hist ep.endRound = ep.extraSpeaker ∧
          (ep.extraSpeaker = some .bob ↔ ep.aSkipped = true ∧ ep.bSkipped = false) ∧
          (ep.extraSpeaker = some .alice ↔ ep.bSkipped = true ∧ ep.aSkipped = false)) ∧
        (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none)) →
      (remA = 1 → remB = 0 → speakerAt? hist rEnd = some .alice) →
      (remA = 1 → remB = 1 →
        speakerAt? hist (rEnd - 1) = some .alice ∧ speakerAt? hist rEnd = some .bob) →
      countPredBetween (fun r => decide (speakerAt? hist r = some who) && Q r) (j0 - 1) rEnd =
        countEpP eps (fun ep => Q (epPrimaryRound who ep)) +
        countEpP eps (fun ep => epIsExParty who ep && Q ep.endRound) +
        (if (if who = .alice then remA else remB) = 1 then
          if Q (rEnd - if who = .alice ∧ remB = 1 then 1 else 0) then 1 else 0 else 0)
  | [], j0, rEnd, remA, remB, p0, pTail, hj0, hjr, hrb, hra, htil, _, htr1, htr2 => by
      rcases htil with ⟨hje, _⟩
      simp only [countEpP, List.countP_nil, Nat.zero_add]
      by_cases ha0 : remA = 0
      · have hb0 : remB = 0 := by omega
        subst ha0 hb0
        have hrj : rEnd = j0 - 1 := by omega
        rw [hrj, show countPredBetween _ (j0 - 1) (j0 - 1) = 0 by simp [countPredBetween]]
        cases who <;> simp
      · have ha1 : remA = 1 := by omega
        subst ha1
        by_cases hb0 : remB = 0
        · subst hb0
          have hrj : rEnd = j0 := by omega
          have hsp := htr1 rfl rfl
          have hst : countPredBetween (fun r => decide (speakerAt? hist r = some who) && Q r)
              (j0 - 1) rEnd =
              if (decide (speakerAt? hist rEnd = some who) && Q rEnd) then 1 else 0 := by
            have hstep := countPredBetween_step
              (fun r => decide (speakerAt? hist r = some who) && Q r) (j0 - 1)
            rw [show (j0 - 1) + 1 = rEnd by omega] at hstep
            exact hstep
          rw [hst, hsp]
          cases who <;> simp
        · have hb1 : remB = 1 := by omega
          subst hb1
          have hsp := htr2 rfl rfl
          have hr1 : (j0 - 1) + 1 = rEnd - 1 := by omega
          have hr2 : (rEnd - 1) + 1 = rEnd := by omega
          rw [countPredBetween_split _ (by omega : j0 - 1 ≤ rEnd - 1) (by omega : rEnd - 1 ≤ rEnd)]
          have hst1 := countPredBetween_step
            (fun r => decide (speakerAt? hist r = some who) && Q r) (j0 - 1)
          have hst2 := countPredBetween_step
            (fun r => decide (speakerAt? hist r = some who) && Q r) (rEnd - 1)
          rw [hr1] at hst1
          rw [hr2] at hst2
          rw [hst1, hst2, hsp.1, hsp.2]
          cases who <;> simp
  | ep :: rest, j0, rEnd, remA, remB, p0, pTail, hj0, hjr, hrb, hra, htil, heps, htr1, htr2 => by
      rcases htil with ⟨rfl, rfl, htil_rest⟩
      rcases heps ep List.mem_cons_self with ⟨hse, hl, hspA, hspB, h2, h1⟩
      have hend_le : ep.endRound ≤ rEnd := by
        have hmb := repEpochTiling_mem_bounds htil_rest (fun e he => (heps e (List.mem_cons_of_mem _ he)).1)
        omega
      have ih := tiling_predBetween_eq hist who Q rest (ep.endRound + 1) rEnd remA remB ep.extraSpeaker pTail
        (by omega) (by omega) hrb hra htil_rest (fun e he => heps e (List.mem_cons_of_mem _ he)) htr1 htr2
      have hsp_out := countPredBetween_split (fun r => decide (speakerAt? hist r = some who) && Q r)
        (by omega : ep.startRound - 1 ≤ ep.endRound) hend_le
      rw [hsp_out]
      have hmid_eq : countPredBetween (fun r => decide (speakerAt? hist r = some who) && Q r)
          (ep.startRound - 1) ep.endRound =
          (if Q (epPrimaryRound who ep) then 1 else 0) +
          (if epIsExParty who ep && Q ep.endRound then 1 else 0) := by
        rcases hl with h1d | h2d
        · have he1 : ep.endRound = ep.startRound + 1 := by omega
          rcases h1 he1 with ⟨hask, hexn⟩
          have hsp_in := countPredBetween_split (fun r => decide (speakerAt? hist r = some who) && Q r)
            (by omega : ep.startRound - 1 ≤ ep.startRound) (by omega : ep.startRound ≤ ep.endRound)
          rw [hsp_in]
          have hst1 := countPredBetween_step
            (fun r => decide (speakerAt? hist r = some who) && Q r) (ep.startRound - 1)
          have hst2 := countPredBetween_step
            (fun r => decide (speakerAt? hist r = some who) && Q r) ep.startRound
          rw [show (ep.startRound - 1) + 1 = ep.startRound by omega] at hst1
          rw [he1, hst1, hst2, hspA, hspB]
          have hne_ex : epIsExParty who ep = false := by
            cases who <;> simp [epIsExParty, hask]
          rw [hne_ex]
          cases who <;> simp [epPrimaryRound]
        · have he2 : ep.endRound = ep.startRound + 2 := by omega
          rcases h2 he2 with ⟨hneq, hspE, hexB, hexA⟩
          have hsp_1 := countPredBetween_split (fun r => decide (speakerAt? hist r = some who) && Q r)
            (by omega : ep.startRound - 1 ≤ ep.startRound + 1) (by omega : ep.startRound + 1 ≤ ep.endRound)
          have hsp_2 := countPredBetween_split (fun r => decide (speakerAt? hist r = some who) && Q r)
            (by omega : ep.startRound - 1 ≤ ep.startRound) (by omega : ep.startRound ≤ ep.startRound + 1)
          rw [hsp_1, hsp_2]
          have hst1 := countPredBetween_step
            (fun r => decide (speakerAt? hist r = some who) && Q r) (ep.startRound - 1)
          have hst2 := countPredBetween_step
            (fun r => decide (speakerAt? hist r = some who) && Q r) ep.startRound
          have hst3 := countPredBetween_step
            (fun r => decide (speakerAt? hist r = some who) && Q r) (ep.startRound + 1)
          rw [show (ep.startRound - 1) + 1 = ep.startRound by omega] at hst1
          rw [show (ep.startRound + 1) + 1 = ep.endRound by omega] at hst3
          rw [hst1, hst2, hst3, hspA, hspB, hspE]
          cases who <;> cases hA : ep.aSkipped <;> cases hB : ep.bSkipped <;>
            simp [epPrimaryRound, epIsExParty, hA, hB] at hneq hexB hexA ⊢
          · rw [hexA] at hspE ⊢; simp
          · rw [hexB] at hspE ⊢; simp
          · rw [hexA] at hspE ⊢; simp
          · rw [hexB] at hspE ⊢; simp
      have hepr : (ep.endRound + 1) - 1 = ep.endRound := by omega
      rw [hepr] at ih
      rw [hmid_eq, ih]
      simp only [countEpP, List.countP_cons]
      omega

/-- Every epoch `ep ∈ eps` (starting from `(j0, p0)`) with `epIsSkipMain who ep && !epRawOf who ep`
requires a preceding epoch `epPrev ∈ eps` with `epPrev.endRound + 1 = ep.startRound`,
`epPrev.extraSpeaker = some who`, `epIsExParty who epPrev = true`, and
`(parseChain who hist epPrev.endRound).length ≤ m` whenever `p0 ≠ some who`. -/
theorem rep_tiling_fb_pred {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (eps : List Alg1RepEpoch) (j0 jEnd : Nat) (p0 pEnd : Option Party)
    (htil : RepEpochTiling j0 p0 eps jEnd pEnd) (who : Party) (hp0 : p0 ≠ some who)
    (heps : ∀ ep ∈ eps, j0 ≤ ep.startRound ∧ ep.endRound ≤ hist.length ∧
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
      (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none)) :
    ∀ ep ∈ eps, epIsSkipMain who ep = true → epRawOf who ep = false →
      ∃ epPrev ∈ eps, epPrev.endRound + 1 = ep.startRound ∧
        epPrev.extraSpeaker = some who ∧
        epIsExParty who epPrev = true ∧
        epPrev.endRound = epPrev.startRound + 2 ∧
        speakerAt? hist epPrev.endRound = some who ∧
        (parseChain who hist epPrev.endRound).length ≤ m := by
  intro ep hep hsk hnr
  rw [epIsSkipMain_eq_epSkOf] at hsk
  rcases heps ep hep with ⟨_, _, _, _, _, har, hbr, has, hbs, _⟩
  have hprev_len : ep.prevEx = some who ∧ (parseChain who hist (ep.startRound - 1)).length ≤ m := by
    cases who
    · simp only [epSkOf, ↓reduceIte] at hsk
      simp only [epRawOf, ↓reduceIte] at hnr
      rcases has.mp hsk with hr | hp
      · rw [hr] at hnr; cases hnr
      · exact hp
    · simp only [epSkOf, reduceCtorEq, ↓reduceIte] at hsk
      simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hnr
      rcases hbs.mp hsk with hr | hp
      · rw [hr] at hnr; cases hnr
      · exact hp
  rcases repEpochTiling_prev_extra htil ep hep with ⟨_, hp_eq⟩ | ⟨epPrev, hpMem, hpe, hpx⟩
  · exfalso; exact hp0 (hp_eq.symm.trans hprev_len.1)
  · have hpx_who : epPrev.extraSpeaker = some who := hpx.symm.trans hprev_len.1
    rcases heps epPrev hpMem with ⟨_, _, hlP, _, _, _, _, _, _, h2P, h1P⟩
    have he2 : epPrev.endRound = epPrev.startRound + 2 := by
      rcases hlP with hl1 | hl2
      · have hex := (h1P (by omega)).2
        rw [hpx_who] at hex; cases hex
      · omega
    rcases h2P he2 with ⟨_, hspE, hexB, hexA⟩
    have hex_party : epIsExParty who epPrev = true := by
      cases who
      · rcases hexA.mp hpx_who with ⟨hb, ha⟩
        simp [epIsExParty, ha, hb]
      · rcases hexB.mp hpx_who with ⟨ha, hb⟩
        simp [epIsExParty, ha, hb]
    have hsp_who : speakerAt? hist epPrev.endRound = some who := by rw [hspE, hpx_who]
    exact ⟨epPrev, hpMem, hpe, hpx_who, hex_party, he2, hsp_who,
      by rw [← hpe, Nat.add_sub_cancel] at hprev_len; exact hprev_len.2⟩

private theorem countEpP_eq_zero_of_all_false (eps : List Alg1RepEpoch) (P : Alg1RepEpoch → Bool)
    (h : ∀ ep ∈ eps, P ep = false) : countEpP eps P = 0 := by
  induction eps with
  | nil => rfl
  | cons ep rest ih =>
      simp only [countEpP, List.countP_cons, h ep List.mem_cons_self, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
      exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

/-- Interval trichotomy between distinct epochs in a strictly separated epoch list. -/
theorem rep_pairwise_trichotomy :
    ∀ {eps : List Alg1RepEpoch},
      eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) →
      ∀ {a b : Alg1RepEpoch}, a ∈ eps → b ∈ eps → a ≠ b →
      a.endRound < b.startRound ∨ b.endRound < a.startRound := by
  intro eps
  induction eps with
  | nil => intro _ a _ ha; cases ha
  | cons _ tl ih =>
      intro hpw a b ha hb hne
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp ha with rfl | h1 <;>
        rcases List.mem_cons.mp hb with rfl | h2
      · exact absurd rfl hne
      · exact Or.inl (hpw.1 b h2)
      · exact Or.inr (hpw.1 a h1)
      · exact ih hpw.2 h1 h2 hne

/-- Bound `u_fb_u ≤ 1`, `u_fb_u + c_fb_u ≤ e_cu`, and `u_fb_c + c_fb_c ≤ e_uc + e_cc` for any
suffix starting with `p0 ≠ some who` (`p0 = none` at `2*m + 1`). -/
theorem rep_exParty_unc_end_fb {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (eps : List Alg1RepEpoch) (j0 jEnd : Nat) (p0 pEnd : Option Party)
    (hj0 : 1 ≤ j0) (hpw : eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil : RepEpochTiling j0 p0 eps jEnd pEnd) (who : Party) (hp0 : p0 ≠ some who)
    (heps : ∀ ep ∈ eps, j0 ≤ ep.startRound ∧ ep.endRound ≤ hist.length ∧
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
      (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none)) :
    let st := repPartyCounts π₀ x y hist who eps
    st.u_fb_u ≤ 1 ∧ st.u_fb_u + st.c_fb_u ≤ st.e_cu ∧
      st.u_fb_c + st.c_fb_c ≤ st.e_uc + st.e_cc := by
  intro st
  have hpred := rep_tiling_fb_pred m hist eps j0 jEnd p0 pEnd htil who hp0 heps
  have hsp_pr : ∀ ep ∈ eps, speakerAt? hist (epPrimaryRound who ep) = some who := by
    intro ep hep
    rcases heps ep hep with ⟨_, _, _, hspA, hspB, _⟩
    cases who <;> simp [epPrimaryRound, hspA, hspB]
  have hpr_bd : ∀ ep ∈ eps, ep.startRound ≤ epPrimaryRound who ep ∧
      epPrimaryRound who ep ≤ ep.endRound := by
    intro ep hep
    rcases heps ep hep with ⟨_, _, h1 | h2, _⟩ <;> cases who <;> simp [epPrimaryRound] <;> omega
  have hraw_gt : ∀ ep ∈ eps, epRawOf who ep = false →
      m < (parseChain who hist (epPrimaryRound who ep)).length := by
    intro ep hep hnr
    rcases heps ep hep with ⟨_, _, _, hspA, hspB, har, hbr, _⟩
    have hlen : (parseChain who hist (ep.startRound + 1)).length =
        (parseChain who hist (epPrimaryRound who ep)).length :=
      parseChain_epPrimaryRound_len hist who ep (by
        have h1 := (heps ep hep).1; omega) hspA hspB
    rw [← hlen]
    cases who
    · simp only [epRawOf, ↓reduceIte] at hnr
      by_contra hle; exact absurd (har.mpr (by omega)) (by rw [hnr]; simp)
    · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hnr
      by_contra hle; exact absurd (hbr.mpr (by omega)) (by rw [hnr]; simp)
  have hpr_not_unc : ∀ ep ∈ eps, epIsSkipMain who ep = true → epRawOf who ep = false →
      uncOf π₀ x y hist who (ep.startRound - 1) = true →
      ∃ epPrev ∈ eps, epPrev.endRound + 1 = ep.startRound ∧
        epIsExParty who epPrev = true ∧
        (!uncOf π₀ x y hist who (epPrimaryRound who epPrev)) = true ∧
        uncOf π₀ x y hist who epPrev.endRound = true := by
    intro ep hep hsk hnr hunc_prev
    rcases hpred ep hep hsk hnr with ⟨epPrev, hpMem, hpe, _, hexP, _, hspP_end, hlenP⟩
    have huncP : uncOf π₀ x y hist who epPrev.endRound = true := by
      rw [← hpe, Nat.add_sub_cancel] at hunc_prev; exact hunc_prev
    have hrawP : epRawOf who epPrev = false := by
      cases h : epRawOf who epPrev with
      | false => rfl
      | true =>
          exfalso
          have hsP : epSkOf who epPrev = true := by
            rcases heps epPrev hpMem with ⟨_, _, _, _, _, _, _, has, hbs, _⟩
            cases who
            · simp only [epRawOf, ↓reduceIte] at h
              simp only [epSkOf, ↓reduceIte]; exact has.mpr (Or.inl h)
            · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at h
              simp only [epSkOf, reduceCtorEq, ↓reduceIte]; exact hbs.mpr (Or.inl h)
          rw [← epIsSkipMain_eq_epSkOf] at hsP
          cases who <;> cases ha : epPrev.aSkipped <;> cases hb : epPrev.bSkipped <;>
            simp only [epIsSkipMain, epIsBothTT, epIsExParty, Party.other, ha, hb] at hsP hexP <;>
            simp at hsP hexP
    have hgtP := hraw_gt epPrev hpMem hrawP
    have hnot_pr : uncOf π₀ x y hist who (epPrimaryRound who epPrev) = false := by
      by_contra hut
      have hut' : uncOf π₀ x y hist who (epPrimaryRound who epPrev) = true :=
        Bool.eq_true_of_not_eq_false (by intro hf; simp [hf] at hut)
      have hpe_le := (heps epPrev hpMem).2.1
      have hpr_le : epPrimaryRound who epPrev ≤ hist.length :=
        Nat.le_trans (hpr_bd epPrev hpMem).2 hpe_le
      have hc1 := uncOf_parseChain_len π₀ x y hist hn who hpr_le (hsp_pr epPrev hpMem) hut'
      have hc2 := uncOf_parseChain_len π₀ x y hist hn who hpe_le hspP_end huncP
      have hmo := countPredUp_mono (uncOf π₀ x y hist who) (hpr_bd epPrev hpMem).2
      omega
    exact ⟨epPrev, hpMem, hpe, hexP, by simp [hnot_pr], huncP⟩
  have heps_bd : ∀ ep ∈ eps, ep.startRound ≤ ep.endRound := fun ep hep => by
    have h1 := (heps ep hep).2.2.1; omega
  have hufbu_1 : st.u_fb_u ≤ 1 := by
    let Pu : Alg1RepEpoch → Bool := fun ep => epIsSkipMain who ep && !epRawOf who ep &&
      uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who (ep.startRound - 1)
    have hno2 : ∀ e₁ e₂ : Alg1RepEpoch, e₁ ∈ eps → e₂ ∈ eps → e₁.endRound < e₂.startRound →
        Pu e₁ = true → Pu e₂ = true → False := by
      intro e₁ e₂ he₁ he₂ hlt hP1 hP2
      simp only [Pu, Bool.and_eq_true, Bool.not_eq_true'] at hP1 hP2
      have hgt1 := hraw_gt e₁ he₁ hP1.1.1.2
      have hpr1_le : epPrimaryRound who e₁ ≤ hist.length :=
        Nat.le_trans (hpr_bd e₁ he₁).2 (heps e₁ he₁).2.1
      have hc1 := uncOf_parseChain_len π₀ x y hist hn who hpr1_le (hsp_pr e₁ he₁) hP1.1.2
      rcases hpred e₂ he₂ hP2.1.1.1 hP2.1.1.2 with ⟨e₂P, he₂P, hpe2, _, _, _, hsp2E, hlen2⟩
      have he₂P_le : e₂P.endRound ≤ hist.length := (heps e₂P he₂P).2.1
      have hunc2P : uncOf π₀ x y hist who e₂P.endRound = true := by
        rw [← hpe2, Nat.add_sub_cancel] at hP2; exact hP2.2
      have hc2 := uncOf_parseChain_len π₀ x y hist hn who he₂P_le hsp2E hunc2P
      have hlt_pr : epPrimaryRound who e₁ ≤ e₂P.endRound := by
        have := (hpr_bd e₁ he₁).2; omega
      have hmo := countPredUp_mono (uncOf π₀ x y hist who) hlt_pr
      omega
    have hle1 : ∀ (l : List Alg1RepEpoch), l.Pairwise (fun a b => a.endRound < b.startRound) →
        (∀ e₁ e₂, e₁ ∈ l → e₂ ∈ l → e₁.endRound < e₂.startRound →
          Pu e₁ = true → Pu e₂ = true → False) →
        countEpP l Pu ≤ 1 := by
      intro l hlpw hno
      induction l with
      | nil => simp [countEpP]
      | cons e rest ih =>
          rw [List.pairwise_cons] at hlpw
          simp only [countEpP, List.countP_cons]
          cases hPe : Pu e
          · simp; exact ih hlpw.2 (fun a b ha hb => hno a b (List.mem_cons_of_mem _ ha)
              (List.mem_cons_of_mem _ hb))
          · have hrest0 : countEpP rest Pu = 0 := by
              apply countEpP_eq_zero_of_all_false
              intro x hx
              cases hPx : Pu x
              · rfl
              · exact False.elim (hno e x List.mem_cons_self (List.mem_cons_of_mem _ hx)
                  (hlpw.1 x hx) hPe hPx)
            change List.countP Pu rest = 0 at hrest0
            rw [hrest0]
            simp [hPe]
    exact hle1 eps hpw hno2
  have hfbu_le : st.u_fb_u + st.c_fb_u ≤ st.e_cu := by
    let Pu : Alg1RepEpoch → Bool := fun ep => epIsSkipMain who ep && !epRawOf who ep &&
      uncOf π₀ x y hist who (ep.startRound - 1)
    let Qu : Alg1RepEpoch → Bool := fun ep => epIsExParty who ep &&
      !uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who ep.endRound
    have hsumL : st.u_fb_u + st.c_fb_u = countEpP eps Pu := by
      have hsp := countEpP_split eps Pu (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
      dsimp only [st, repPartyCounts]
      have ha1 : countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who (ep.startRound - 1)) =
          countEpP eps (fun ep => Pu ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
        apply countEpP_congr; intro ep _; simp only [Pu]; cases epIsSkipMain who ep <;>
          cases epRawOf who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
          cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
      have ha2 : countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who (ep.startRound - 1)) =
          countEpP eps (fun ep => Pu ep && !uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
        apply countEpP_congr; intro ep _; simp only [Pu]; cases epIsSkipMain who ep <;>
          cases epRawOf who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
          cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
      rw [ha1, ha2, ← hsp]
    have hL1_pw : ((eps.filter Pu).map (fun ep => ep.startRound - 1)).Pairwise (· < ·) := by
      have hf := hpw.filter Pu
      rw [List.pairwise_map]
      refine hf.imp_of_mem ?_
      intro e₁ e₂ he₁ he₂ hlt
      have he₁' := (List.mem_filter.mp he₁).1
      have hm1 : e₁.startRound + 1 ≤ e₁.endRound := by
        have := (heps e₁ he₁').2.2.1; omega
      have hj1 : 1 ≤ e₁.startRound := by
        have := (heps e₁ he₁').1; omega
      omega
    have hL2_pw : ((eps.filter Qu).map (fun ep => ep.endRound)).Pairwise (· < ·) :=
      ep_filter_map_pairwise_lt eps Qu (fun ep => ep.endRound) hpw
        (fun ep hep _ => ⟨heps_bd ep hep, le_rfl⟩)
    have hsub : ∀ r ∈ (eps.filter Pu).map (fun ep => ep.startRound - 1),
        r ∈ (eps.filter Qu).map (fun ep => ep.endRound) := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨ep, hep, rfl⟩
      rcases List.mem_filter.mp hep with ⟨hep', hPu⟩
      simp only [Pu, Bool.and_eq_true, Bool.not_eq_true'] at hPu
      rcases hpr_not_unc ep hep' hPu.1.1 hPu.1.2 hPu.2 with ⟨epP, hpMem, hpe, hexP, hnu, huc⟩
      rw [List.mem_map]
      refine ⟨epP, List.mem_filter.mpr ⟨hpMem, ?_⟩, by omega⟩
      simp [Qu, hexP, hnu, huc]
    have hle := pairwise_lt_sub_length_le _ _ hL1_pw hL2_pw hsub
    have hlen1 : ((eps.filter Pu).map (fun ep => ep.startRound - 1)).length = countEpP eps Pu := by
      simp [countEpP, List.countP_eq_length_filter]
    have hlen2 : ((eps.filter Qu).map (fun ep => ep.endRound)).length = countEpP eps Qu := by
      simp [countEpP, List.countP_eq_length_filter]
    have hQ_eq : countEpP eps Qu = st.e_cu := rfl
    omega
  have hfbc_le : st.u_fb_c + st.c_fb_c ≤ st.e_uc + st.e_cc := by
    let Pc : Alg1RepEpoch → Bool := fun ep => epIsSkipMain who ep && !epRawOf who ep &&
      !uncOf π₀ x y hist who (ep.startRound - 1)
    let Qc : Alg1RepEpoch → Bool := fun ep => epIsExParty who ep && !uncOf π₀ x y hist who ep.endRound
    have hsumL : st.u_fb_c + st.c_fb_c = countEpP eps Pc := by
      have hsp := countEpP_split eps Pc (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
      dsimp only [st, repPartyCounts]
      have ha1 : countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) && !uncOf π₀ x y hist who (ep.startRound - 1)) =
          countEpP eps (fun ep => Pc ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
        apply countEpP_congr; intro ep _; simp only [Pc]; cases epIsSkipMain who ep <;>
          cases epRawOf who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
          cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
      have ha2 : countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep) && !uncOf π₀ x y hist who (ep.startRound - 1)) =
          countEpP eps (fun ep => Pc ep && !uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
        apply countEpP_congr; intro ep _; simp only [Pc]; cases epIsSkipMain who ep <;>
          cases epRawOf who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
          cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
      rw [ha1, ha2, ← hsp]
    have hsumR : st.e_uc + st.e_cc = countEpP eps Qc := by
      have hsp := countEpP_split eps Qc (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
      dsimp only [st, repPartyCounts]
      have ha1 : countEpP eps (fun ep => epIsExParty who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) && !uncOf π₀ x y hist who ep.endRound) =
          countEpP eps (fun ep => Qc ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
        apply countEpP_congr; intro ep _; simp only [Qc]; cases epIsExParty who ep <;>
          cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
          cases uncOf π₀ x y hist who ep.endRound <;> rfl
      have ha2 : countEpP eps (fun ep => epIsExParty who ep &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep) && !uncOf π₀ x y hist who ep.endRound) =
          countEpP eps (fun ep => Qc ep && !uncOf π₀ x y hist who (epPrimaryRound who ep)) := by
        apply countEpP_congr; intro ep _; simp only [Qc]; cases epIsExParty who ep <;>
          cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
          cases uncOf π₀ x y hist who ep.endRound <;> rfl
      rw [ha1, ha2, ← hsp]
    have hL1_pw : ((eps.filter Pc).map (fun ep => ep.startRound - 1)).Pairwise (· < ·) := by
      have hf := hpw.filter Pc
      rw [List.pairwise_map]
      refine hf.imp_of_mem ?_
      intro e₁ e₂ he₁ _ hlt
      have he₁' := (List.mem_filter.mp he₁).1
      have hm1 : e₁.startRound + 1 ≤ e₁.endRound := by have := (heps e₁ he₁').2.2.1; omega
      have hj1 : 1 ≤ e₁.startRound := by have := (heps e₁ he₁').1; omega
      omega
    have hL2_pw : ((eps.filter Qc).map (fun ep => ep.endRound)).Pairwise (· < ·) :=
      ep_filter_map_pairwise_lt eps Qc (fun ep => ep.endRound) hpw
        (fun ep hep _ => ⟨heps_bd ep hep, le_rfl⟩)
    have hsub : ∀ r ∈ (eps.filter Pc).map (fun ep => ep.startRound - 1),
        r ∈ (eps.filter Qc).map (fun ep => ep.endRound) := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨ep, hep, rfl⟩
      rcases List.mem_filter.mp hep with ⟨hep', hPc⟩
      simp only [Pc, Bool.and_eq_true, Bool.not_eq_true'] at hPc
      rcases hpred ep hep' hPc.1.1 hPc.1.2 with ⟨epP, hpMem, hpe, _, hexP, _, _, _⟩
      have huf : uncOf π₀ x y hist who epP.endRound = false := by
        rw [← hpe, Nat.add_sub_cancel] at hPc
        exact Bool.eq_false_of_not_eq_true (by intro ht; simp [ht] at hPc)
      rw [List.mem_map]
      refine ⟨epP, List.mem_filter.mpr ⟨hpMem, ?_⟩, by omega⟩
      simp [Qc, hexP, huf]
    have hle := pairwise_lt_sub_length_le _ _ hL1_pw hL2_pw hsub
    have hlen1 : ((eps.filter Pc).map (fun ep => ep.startRound - 1)).length = countEpP eps Pc := by
      simp [countEpP, List.countP_eq_length_filter]
    have hlen2 : ((eps.filter Qc).map (fun ep => ep.endRound)).length = countEpP eps Qc := by
      simp [countEpP, List.countP_eq_length_filter]
    omega
  exact ⟨hufbu_1, hfbu_le, hfbc_le⟩

/-- Split interval count `countPredBetween P a b` along predicate `Q`. -/
theorem countPredBetween_split_pred (P Q : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    countPredBetween P a b =
      countPredBetween (fun r => P r && Q r) a b +
      countPredBetween (fun r => P r && !Q r) a b := by
  dsimp only [countPredBetween]
  have hgen : ∀ k,
      countPredUp P k = countPredUp (fun r => P r && Q r) k +
        countPredUp (fun r => P r && !Q r) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k' ih =>
        dsimp only [countPredUp]
        by_cases hP : P (k' + 1) = true <;> by_cases hQ : Q (k' + 1) = true <;>
          simp [hP, hQ] <;> omega
  rw [hgen a, hgen b]
  have h1 := countPredUp_mono (fun r => P r && Q r) hab
  have h2 := countPredUp_mono (fun r => P r && !Q r) hab
  omega

/-- Monotonicity of `countPredUp` under pointwise Boolean implication on `(0, b]`. -/
theorem countPredUp_le_of_imp (P Q : Nat → Bool) (b : Nat)
    (h : ∀ r, 0 < r → r ≤ b → P r = true → Q r = true) :
    countPredUp P b ≤ countPredUp Q b := by
  induction b with
  | zero => rfl
  | succ b' ih =>
      have ih0 := ih (fun r hr1 hr2 => h r hr1 (by omega))
      dsimp only [countPredUp]
      cases hP : P (b' + 1)
      · simp; split_ifs <;> omega
      · have hQ := h (b' + 1) (Nat.succ_pos _) le_rfl hP
        simp [hQ]; omega

/-- Upper bound on a strictly increasing `Nat` list inside `(a, b]` satisfying `P`. -/
theorem pairwise_lt_length_le_countPredBetween (P : Nat → Bool) {a b : Nat} (hab : a ≤ b)
    (L : List Nat) (hpw : L.Pairwise (· < ·)) (hmem : ∀ r ∈ L, a < r ∧ r ≤ b ∧ P r = true) :
    L.length ≤ countPredBetween P a b := by
  have hrev : L.reverse.Pairwise (· > ·) := by rw [List.pairwise_reverse]; exact hpw
  have hup := pairwise_gt_length_le_countPredUp b (fun r => decide (a < r) && P r) L.reverse hrev
    (fun q hq => by
      rw [List.mem_reverse] at hq
      rcases hmem q hq with ⟨h1, h2, hP⟩
      exact ⟨by omega, h2, by simp [h1, hP]⟩)
  have hsplit : countPredUp (fun r => decide (a < r) && P r) b + countPredUp P a = countPredUp P b := by
    have hsp := countPredBetween_split_pred P (fun r => decide (a < r)) (Nat.zero_le b)
    have hsp0 : countPredUp P b = countPredUp (fun r => P r && decide (a < r)) b +
        countPredUp (fun r => P r && !decide (a < r)) b := by
      dsimp only [countPredBetween] at hsp
      have hz : ∀ Q : Nat → Bool, countPredUp Q 0 = 0 := fun _ => rfl
      simpa [hz] using hsp
    have heq1 : countPredUp (fun r => decide (a < r) && P r) b =
        countPredUp (fun r => P r && decide (a < r)) b := by
      congr 1; funext r; exact Bool.and_comm _ _
    have heq2 : countPredUp (fun r => P r && !decide (a < r)) b = countPredUp P a := by
      clear * - hab
      induction b with
      | zero =>
          have ha0 : a = 0 := by omega
          rw [ha0]; rfl
      | succ b' ih =>
          by_cases hba : a = b' + 1
          · rw [← hba]
            suffices heqa : ∀ k ≤ a, countPredUp (fun r => P r && !decide (a < r)) k = countPredUp P k from
              heqa a le_rfl
            intro k hk
            induction k with
            | zero => rfl
            | succ k' ihk =>
                dsimp only [countPredUp]
                have hn : ¬ a < k' + 1 := by omega
                simp [hn, ihk (by omega)]
          · dsimp only [countPredUp]
            have hgt : a < b' + 1 := by omega
            simp [hgt, ih (by omega)]
    rw [heq1, ← heq2, ← hsp0]
  have hmono := countPredUp_mono P hab
  simp only [List.length_reverse] at hup
  dsimp only [countPredBetween]
  omega

/-- Bound `m_1 + u_fb_u + c_fb_u ≤ countPredUp (corOf who) (2 * m)` for `who` over any suffix
`eps` starting at `2*m + 1` with `p0 = none`. -/
theorem rep_m1_le_c2m {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (who : Party) (hm2 : 2 * m ≤ hist.length) (hcnt2m : countParty who (hist.take (2 * m)) = m)
    (eps : List Alg1RepEpoch) (jEnd : Nat) (pEnd : Option Party)
    (hpw : eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil : RepEpochTiling (2 * m + 1) none eps jEnd pEnd)
    (heps : ∀ ep ∈ eps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ hist.length ∧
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
      (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none)) :
    let st := repPartyCounts π₀ x y hist who eps
    st.m_1 + st.u_fb_u + st.c_fb_u ≤ countPredUp (corOf π₀ x y hist who) (2 * m) := by
  intro st
  have hpred := rep_tiling_fb_pred m hist eps (2 * m + 1) jEnd none pEnd htil who
    (by simp) heps
  let P1 : Alg1RepEpoch → Bool := fun ep => epIsSkipMain who ep && epRawOf who ep &&
    uncOf π₀ x y hist who (epPrimaryRound who ep)
  let P2 : Alg1RepEpoch → Bool := fun ep => epIsSkipMain who ep && !epRawOf who ep &&
    uncOf π₀ x y hist who (ep.startRound - 1)
  have hsumL : st.m_1 + st.u_fb_u + st.c_fb_u = countEpP eps (fun ep => P1 ep || P2 ep) := by
    have hdisj : ∀ ep, (P1 ep && P2 ep) = false := fun ep => by
      simp only [P1, P2]
      cases epIsSkipMain who ep <;> cases epRawOf who ep <;> simp
    have hsplit : ∀ l : List Alg1RepEpoch,
        countEpP l (fun ep => P1 ep || P2 ep) = countEpP l P1 + countEpP l P2 := by
      intro l
      induction l with
      | nil => simp [countEpP]
      | cons ep rest ih =>
          simp only [countEpP, List.countP_cons] at ih ⊢
          have hd := hdisj ep
          cases h1 : P1 ep <;> cases h2 : P2 ep
          · simp; exact ih
          · simp; omega
          · simp; omega
          · rw [h1, h2] at hd; cases hd
    have hsp2 := countEpP_split eps P2 (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep))
    rw [hsplit]
    dsimp only [st, repPartyCounts]
    have ha0 : countEpP eps P1 = countEpP eps (fun ep => epIsSkipMain who ep && epRawOf who ep &&
        uncOf π₀ x y hist who (epPrimaryRound who ep)) := rfl
    have ha1 : countEpP eps (fun ep => P2 ep && uncOf π₀ x y hist who (epPrimaryRound who ep)) =
        countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who (ep.startRound - 1)) := by
      apply countEpP_congr; intro ep _; simp only [P2]; cases epIsSkipMain who ep <;>
        cases epRawOf who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
        cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
    have ha2 : countEpP eps (fun ep => P2 ep && !uncOf π₀ x y hist who (epPrimaryRound who ep)) =
        countEpP eps (fun ep => epIsSkipMain who ep && !epRawOf who ep &&
          !uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who (ep.startRound - 1)) := by
      apply countEpP_congr; intro ep _; simp only [P2]; cases epIsSkipMain who ep <;>
        cases epRawOf who ep <;> cases uncOf π₀ x y hist who (epPrimaryRound who ep) <;>
        cases uncOf π₀ x y hist who (ep.startRound - 1) <;> rfl
    omega
  let roundOf : Alg1RepEpoch → Nat := fun ep =>
    if P1 ep then epPrimaryRound who ep else ep.startRound - 1
  have hr_spec : ∀ ep ∈ eps, (P1 ep || P2 ep) = true →
      2 * m < roundOf ep ∧ roundOf ep ≤ ep.endRound ∧
      speakerAt? hist (roundOf ep) = some who ∧
      uncOf π₀ x y hist who (roundOf ep) = true ∧
      (parseChain who hist (roundOf ep)).length ≤ m := by
    intro ep hep hP
    rcases Bool.or_eq_true_iff.mp hP with hP1 | hP2
    · simp only [roundOf, hP1, ↓reduceIte]
      simp only [P1, Bool.and_eq_true] at hP1
      rcases heps ep hep with ⟨hs, he, hl, hspA, hspB, har, hbr, _⟩
      have hsp_pr : speakerAt? hist (epPrimaryRound who ep) = some who := by
        cases who <;> simp [epPrimaryRound, hspA, hspB]
      have hpr_bd : ep.startRound ≤ epPrimaryRound who ep ∧ epPrimaryRound who ep ≤ ep.endRound := by
        rcases hl with h1 | h2 <;> cases who <;> simp [epPrimaryRound] <;> omega
      have hle_m : (parseChain who hist (epPrimaryRound who ep)).length ≤ m := by
        rw [← parseChain_epPrimaryRound_len hist who ep (by omega) hspA hspB]
        cases who
        · exact har.mp hP1.1.2
        · exact hbr.mp hP1.1.2
      exact ⟨by omega, hpr_bd.2, hsp_pr, hP1.2, hle_m⟩
    · have hP1f : P1 ep = false := by
        simp only [P1, P2, Bool.and_eq_true, Bool.not_eq_true'] at hP2 ⊢
        simp [hP2.1.2]
      simp only [roundOf, hP1f, Bool.false_eq_true, ↓reduceIte]
      simp only [P2, Bool.and_eq_true, Bool.not_eq_true'] at hP2
      rcases hpred ep hep hP2.1.1 hP2.1.2 with ⟨epP, hpMem, hpe, _, _, _, hspE, hlenE⟩
      have hsP := (heps epP hpMem).1
      have hmP := (heps epP hpMem).2.2.1
      have hs_ep := (heps ep hep).2.2.1
      refine ⟨by omega, by omega, by rwa [← hpe], hP2.2, by rwa [← hpe]⟩
  let L := (eps.filter (fun ep => P1 ep || P2 ep)).map roundOf
  have hL_pw : L.Pairwise (· < ·) := by
    have hf := hpw.filter (fun ep => P1 ep || P2 ep)
    rw [List.pairwise_map]
    refine hf.imp_of_mem ?_
    intro e₁ e₂ he₁ he₂ hlt
    have hm1 := List.mem_filter.mp he₁
    have hm2 := List.mem_filter.mp he₂
    have hb1 := hr_spec e₁ hm1.1 hm1.2
    have hb2 := hr_spec e₂ hm2.1 hm2.2
    rcases Bool.or_eq_true_iff.mp hm2.2 with h2a | h2b
    · have hge2 : e₂.startRound ≤ roundOf e₂ := by
        simp only [roundOf, h2a, ↓reduceIte]
        cases who <;> simp [epPrimaryRound]
      omega
    · have h2a : P1 e₂ = false := by
        simp only [P1, P2, Bool.and_eq_true, Bool.not_eq_true'] at h2b ⊢; simp [h2b.1.2]
      have hr2 : roundOf e₂ = e₂.startRound - 1 := by simp [roundOf, h2a]
      simp only [P2, Bool.and_eq_true, Bool.not_eq_true'] at h2b
      rcases hpred e₂ hm2.1 h2b.1.1 h2b.1.2 with ⟨e₂P, _, hpe2, _, _, he₂len, _, _⟩
      have hs_e1 : e₁.endRound < e₂.startRound := hlt
      by_cases heq_p : e₁.endRound = e₂.startRound - 1
      · have hr1_lt : roundOf e₁ < e₁.endRound := by
          rcases Bool.or_eq_true_iff.mp hm1.2 with h1a | h1b
          · simp only [roundOf, h1a, ↓reduceIte]
            have hep_e1 : e₁.extraSpeaker = some who := by
              rcases repEpochTiling_prev_extra htil e₂ hm2.1 with ⟨_, hp0⟩ | ⟨ep', hpM, hpe', hpx'⟩
              · exfalso
                rcases heps e₂ hm2.1 with ⟨_, _, _, _, _, har, hbr, has, hbs, _⟩
                rw [epIsSkipMain_eq_epSkOf] at h2b
                cases who
                · simp only [epSkOf, ↓reduceIte] at h2b
                  rcases has.mp h2b.1.1 with hr | ⟨hp, _⟩
                  · simp [epRawOf, hr] at h2b
                  · rw [hp0] at hp; cases hp
                · simp only [epSkOf, reduceCtorEq, ↓reduceIte] at h2b
                  rcases hbs.mp h2b.1.1 with hr | ⟨hp, _⟩
                  · simp [epRawOf, hr] at h2b
                  · rw [hp0] at hp; cases hp
              · have he1_eq_ep' : e₁ = ep' := by
                  by_contra hne
                  rcases rep_pairwise_trichotomy hpw hm1.1 hpM hne with hlt1 | hlt2
                  · have hm_ep' := (heps ep' hpM).2.2.1; omega
                  · have hm_e1 := (heps e₁ hm1.1).2.2.1; omega
                rw [he1_eq_ep', ← hpx']
                rcases heps e₂ hm2.1 with ⟨_, _, _, _, _, har, hbr, has, hbs, _⟩
                rw [epIsSkipMain_eq_epSkOf] at h2b
                cases who
                · simp only [epSkOf, ↓reduceIte] at h2b
                  rcases has.mp h2b.1.1 with hr | ⟨hp, _⟩
                  · simp [epRawOf, hr] at h2b
                  · exact hp
                · simp only [epSkOf, reduceCtorEq, ↓reduceIte] at h2b
                  rcases hbs.mp h2b.1.1 with hr | ⟨hp, _⟩
                  · simp [epRawOf, hr] at h2b
                  · exact hp
            have he1_2 : e₁.endRound = e₁.startRound + 2 := by
              rcases (heps e₁ hm1.1).2.2.1 with h1 | h2
              · exfalso
                have hex := ((heps e₁ hm1.1).2.2.2.2.2.2.2.2.2.2 (by omega)).2
                rw [hep_e1] at hex; cases hex
              · omega
            cases who <;> simp only [epPrimaryRound] at * <;> simp <;> omega
          · have h1af : P1 e₁ = false := by
              simp only [P1, P2, Bool.and_eq_true, Bool.not_eq_true'] at h1b ⊢; simp [h1b.1.2]
            simp only [roundOf, h1af, Bool.false_eq_true, ↓reduceIte]
            have hm_e1 := (heps e₁ hm1.1).2.2.1; have hs_e1' := (heps e₁ hm1.1).1; omega
        omega
      · omega
  have hcnt2m_eq : countPredUp (uncOf π₀ x y hist who) (2 * m) +
      countPredUp (corOf π₀ x y hist who) (2 * m) = m := by
    have hsp_eq := countPredUp_speaker_eq_countParty who hist (2 * m) hm2
    have hsp := countPredBetween_split_pred (fun r => decide (speakerAt? hist r = some who))
      (uncOf π₀ x y hist who) (Nat.zero_le (2 * m))
    have hz : ∀ Q : Nat → Bool, countPredUp Q 0 = 0 := fun _ => rfl
    dsimp only [countPredBetween] at hsp
    simp only [hz, Nat.sub_zero] at hsp
    have heq1 : countPredUp (uncOf π₀ x y hist who) (2 * m) =
        countPredUp (fun r => decide (speakerAt? hist r = some who) &&
          uncOf π₀ x y hist who r) (2 * m) := by
      apply countPredUp_congr; intro r hr1 hr2
      cases hu : uncOf π₀ x y hist who r
      · simp
      · have hsp_r : speakerAt? hist r = some who := by
          rw [uncOf_eq_trace] at hu
          exact ((partyTraceAux_spec π₀ who (ownNextOf π₀ x y who) hist hist.length).1 r hu).2.2
        simp [hsp_r]
    have heq2 : countPredUp (corOf π₀ x y hist who) (2 * m) =
        countPredUp (fun r => decide (speakerAt? hist r = some who) &&
          !uncOf π₀ x y hist who r) (2 * m) := rfl
    have hc_sum := hsp_eq.trans hcnt2m
    omega
  cases hL_eq : L.reverse with
  | nil =>
      have hL_nil : L = [] := List.reverse_eq_nil_iff.mp hL_eq
      have hsum0 : st.m_1 + st.u_fb_u + st.c_fb_u = 0 := by
        have hm : (eps.filter (fun ep => P1 ep || P2 ep)).map roundOf = [] := hL_nil
        have hfl0 : (eps.filter (fun ep => P1 ep || P2 ep)).length = 0 :=
          List.length_eq_zero_iff.mpr (List.map_eq_nil_iff.mp hm)
        rw [hsumL, countEpP, List.countP_eq_length_filter, hfl0]
      omega
  | cons r_last _ =>
      have hrl_mem : r_last ∈ L := by
        rw [← List.mem_reverse, hL_eq]; exact List.mem_cons_self
      have hrl_max : ∀ r ∈ L, r ≤ r_last := by
        intro r hr
        have hr' : r ∈ L.reverse := List.mem_reverse.mpr hr
        rw [hL_eq] at hr'
        rcases List.mem_cons.mp hr' with rfl | htl
        · exact le_rfl
        · have hrev : L.reverse.Pairwise (· > ·) := by rw [List.pairwise_reverse]; exact hL_pw
          rw [hL_eq, List.pairwise_cons] at hrev
          exact Nat.le_of_lt (hrev.1 r htl)
      have hr_last_in : ∃ ep ∈ eps, (P1 ep || P2 ep) = true ∧ roundOf ep = r_last := by
        rw [List.mem_map] at hrl_mem
        rcases hrl_mem with ⟨ep, hep, heq⟩
        rcases List.mem_filter.mp hep with ⟨hep', hP⟩
        exact ⟨ep, hep', hP, heq⟩
      rcases hr_last_in with ⟨ep_l, hep_l, hP_l, rfl⟩
      rcases hr_spec ep_l hep_l hP_l with ⟨h2m_l, hend_l, hsp_l, hunc_l, hch_l⟩
      have hrl_len_le : countPredUp (uncOf π₀ x y hist who) (roundOf ep_l) ≤ m := by
        have hep_le : roundOf ep_l ≤ hist.length := Nat.le_trans hend_l (heps ep_l hep_l).2.1
        rw [← uncOf_parseChain_len π₀ x y hist hn who hep_le hsp_l hunc_l]
        exact hch_l
      have hL_between := pairwise_lt_length_le_countPredBetween (uncOf π₀ x y hist who)
        (by omega : 2 * m ≤ roundOf ep_l) L hL_pw (fun r hr => by
          rw [List.mem_map] at hr
          rcases hr with ⟨ep, hep, rfl⟩
          rcases List.mem_filter.mp hep with ⟨hep', hP⟩
          rcases hr_spec ep hep' hP with ⟨h2m_e, _, _, hunc_e, _⟩
          have hle_rl := hrl_max (roundOf ep) (List.mem_map.mpr ⟨ep, hep, rfl⟩)
          exact ⟨h2m_e, hle_rl, hunc_e⟩)
      have hL_len : L.length = st.m_1 + st.u_fb_u + st.c_fb_u := by
        simp [L, hsumL, countEpP, List.countP_eq_length_filter]
      dsimp only [countPredBetween] at hL_between
      omega

/-- First `!epRawOf who ep` with uncorrupted primary round forces `c1 ≤ m_1 + e_cu`. -/
theorem rep_first_not_raw_impl {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (y : Y) (m : Nat) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    (who : Party) (hm2 : 2 * m ≤ hist.length) (hcnt2m : countParty who (hist.take (2 * m)) = m)
    (rEnd remA remB : Nat) (pTail : Option Party)
    (hr2m : 2 * m ≤ rEnd) (hrEnd : rEnd ≤ hist.length) (hrb : remB ≤ remA) (hra : remA ≤ 1)
    (eps : List Alg1RepEpoch)
    (hpw : eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound))
    (htil : RepEpochTiling (2 * m + 1) none eps (rEnd + 1 - remA - remB) pTail)
    (heps : ∀ ep ∈ eps, 2 * m + 1 ≤ ep.startRound ∧ ep.endRound ≤ rEnd ∧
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
      (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none))
    (htr1 : remA = 1 → remB = 0 → speakerAt? hist rEnd = some .alice)
    (htr2 : remA = 1 → remB = 1 →
      speakerAt? hist (rEnd - 1) = some .alice ∧ speakerAt? hist rEnd = some .bob) :
    let st := repPartyCounts π₀ x y hist who eps
    1 ≤ st.u_ns_ff + st.e_uu + st.e_uc + st.u_fb_u + st.u_fb_c →
      countPredUp (corOf π₀ x y hist who) (2 * m) ≤ st.m_1 + st.e_cu := by
  intro st hpos
  let T : Alg1RepEpoch → Bool := fun ep => !epRawOf who ep &&
    uncOf π₀ x y hist who (epPrimaryRound who ep)
  have hex : ∃ ep ∈ eps, T ep = true := by
    by_contra hnone
    have hall : ∀ ep ∈ eps, T ep = false := fun ep hep =>
      Bool.eq_false_of_not_eq_true (fun ht => hnone ⟨ep, hep, ht⟩)
    have hns : st.u_ns_ff = 0 := countEpP_eq_zero_of_all_false eps _ (fun ep hep => by
      cases hns : epIsBothFF ep && uncOf π₀ x y hist who (epPrimaryRound who ep)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true] at hns
        have hnr : epRawOf who ep = false := by
          cases hr : epRawOf who ep
          · rfl
          · exfalso
            have hs : epSkOf who ep = true := by
              rcases heps ep hep with ⟨_, _, _, _, _, _, _, has, hbs, _⟩
              cases who
              · simp only [epRawOf, ↓reduceIte] at hr; exact has.mpr (Or.inl hr)
              · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hr; exact hbs.mpr (Or.inl hr)
            rw [← epIsSkipMain_eq_epSkOf] at hs
            cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
              simp only [epIsBothFF, epIsSkipMain, epIsBothTT, epIsExParty, Party.other, ha, hb]
                at hns hs <;> simp at hns hs
        have hTe : T ep = true := by simp [T, hnr, hns.2]
        rw [hall ep hep] at hTe; cases hTe)
    have heuu : st.e_uu = 0 := countEpP_eq_zero_of_all_false eps _ (fun ep hep => by
      cases heu : epIsExParty who ep && uncOf π₀ x y hist who (epPrimaryRound who ep) &&
          uncOf π₀ x y hist who ep.endRound
      · rfl
      · exfalso
        simp only [Bool.and_eq_true] at heu
        have hnr : epRawOf who ep = false := by
          cases hr : epRawOf who ep
          · rfl
          · exfalso
            have hs : epSkOf who ep = true := by
              rcases heps ep hep with ⟨_, _, _, _, _, _, _, has, hbs, _⟩
              cases who
              · simp only [epRawOf, ↓reduceIte] at hr; exact has.mpr (Or.inl hr)
              · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hr; exact hbs.mpr (Or.inl hr)
            rw [← epIsSkipMain_eq_epSkOf] at hs
            cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
              simp only [epIsExParty, epIsSkipMain, epIsBothTT, Party.other, ha, hb]
                at heu hs <;> simp at heu hs
        have hTe : T ep = true := by simp [T, hnr, heu.1.2]
        rw [hall ep hep] at hTe; cases hTe)
    have heuc : st.e_uc = 0 := countEpP_eq_zero_of_all_false eps _ (fun ep hep => by
      cases hec : epIsExParty who ep && uncOf π₀ x y hist who (epPrimaryRound who ep) &&
          !uncOf π₀ x y hist who ep.endRound
      · rfl
      · exfalso
        simp only [Bool.and_eq_true] at hec
        have hnr : epRawOf who ep = false := by
          cases hr : epRawOf who ep
          · rfl
          · exfalso
            have hs : epSkOf who ep = true := by
              rcases heps ep hep with ⟨_, _, _, _, _, _, _, has, hbs, _⟩
              cases who
              · simp only [epRawOf, ↓reduceIte] at hr; exact has.mpr (Or.inl hr)
              · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hr; exact hbs.mpr (Or.inl hr)
            rw [← epIsSkipMain_eq_epSkOf] at hs
            cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
              simp only [epIsExParty, epIsSkipMain, epIsBothTT, Party.other, ha, hb]
                at hec hs <;> simp at hec hs
        have hTe : T ep = true := by simp [T, hnr, hec.1.2]
        rw [hall ep hep] at hTe; cases hTe)
    have hfbu : st.u_fb_u = 0 := countEpP_eq_zero_of_all_false eps _ (fun ep hep => by
      cases hfu : epIsSkipMain who ep && !epRawOf who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) && uncOf π₀ x y hist who (ep.startRound - 1)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfu
        have hTe : T ep = true := by simp [T, hfu.1.1.2, hfu.1.2]
        rw [hall ep hep] at hTe; cases hTe)
    have hfbc : st.u_fb_c = 0 := countEpP_eq_zero_of_all_false eps _ (fun ep hep => by
      cases hfc : epIsSkipMain who ep && !epRawOf who ep &&
          uncOf π₀ x y hist who (epPrimaryRound who ep) && !uncOf π₀ x y hist who (ep.startRound - 1)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfc
        have hTe : T ep = true := by simp [T, hfc.1.1.2, hfc.1.2]
        rw [hall ep hep] at hTe; cases hTe)
    omega
  have heps_bd : ∀ ep ∈ eps, ep.startRound ≤ ep.endRound := fun ep hep => by
    have := (heps ep hep).2.2.1; omega
  have hfirst : ∀ (l : List Alg1RepEpoch), l.Pairwise (fun a b => a.endRound < b.startRound) →
      (∀ ep ∈ l, ep.startRound ≤ ep.endRound) → (∃ ep ∈ l, T ep = true) →
      ∃ ep_star ∈ l, T ep_star = true ∧
        ∀ ep ∈ l, ep.endRound < ep_star.startRound → T ep = false := by
    intro l hlp hlbd hex0
    induction l with
    | nil => rcases hex0 with ⟨_, hm, _⟩; cases hm
    | cons hd tl ih =>
        rw [List.pairwise_cons] at hlp
        cases hhd : T hd with
        | true =>
            refine ⟨hd, List.mem_cons_self, hhd, fun ep hep hlt => ?_⟩
            have hhd_bd := hlbd hd List.mem_cons_self
            have hep_bd := hlbd ep hep
            rcases List.mem_cons.mp hep with rfl | htl
            · omega
            · have := hlp.1 ep htl; omega
        | false =>
            have hex_tl : ∃ ep ∈ tl, T ep = true := by
              rcases hex0 with ⟨e0, he0, hTe0⟩
              rcases List.mem_cons.mp he0 with rfl | htl
              · rw [hhd] at hTe0; cases hTe0
              · exact ⟨e0, htl, hTe0⟩
            rcases ih hlp.2 (fun e he => hlbd e (List.mem_cons_of_mem _ he)) hex_tl with
              ⟨ep_star, hep_star, hT_star, hmin_star⟩
            refine ⟨ep_star, List.mem_cons_of_mem _ hep_star, hT_star, fun ep hep hlt => ?_⟩
            rcases List.mem_cons.mp hep with rfl | htl
            · exact hhd
            · exact hmin_star ep htl hlt
  rcases hfirst eps hpw heps_bd hex with ⟨ep_star, hep_star, hT_star, hmin_star⟩
  simp only [T, Bool.and_eq_true, Bool.not_eq_true'] at hT_star
  rcases heps ep_star hep_star with ⟨hs_star, he_star, hl_star, hspA_star, hspB_star,
    har_star, hbr_star, _⟩
  have hsp_pr_star : speakerAt? hist (epPrimaryRound who ep_star) = some who := by
    cases who <;> simp [epPrimaryRound, hspA_star, hspB_star]
  have hpr_bd_star : ep_star.startRound ≤ epPrimaryRound who ep_star ∧
      epPrimaryRound who ep_star ≤ ep_star.endRound := by
    rcases hl_star with h1 | h2 <;> cases who <;> simp [epPrimaryRound] <;> omega
  have hgt_star : m < (parseChain who hist (epPrimaryRound who ep_star)).length := by
    rw [← parseChain_epPrimaryRound_len hist who ep_star (by omega) hspA_star hspB_star]
    cases who
    · simp only [epRawOf, ↓reduceIte] at hT_star
      by_contra hle; exact absurd (har_star.mpr (by omega)) (by rw [hT_star.1]; simp)
    · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hT_star
      by_contra hle; exact absurd (hbr_star.mpr (by omega)) (by rw [hT_star.1]; simp)
  have hc_ge_star : m + 1 ≤ countPredUp (uncOf π₀ x y hist who) (epPrimaryRound who ep_star) := by
    have hpr_le : epPrimaryRound who ep_star ≤ hist.length :=
      Nat.le_trans hpr_bd_star.2 (Nat.le_trans he_star hrEnd)
    rw [← uncOf_parseChain_len π₀ x y hist hn who hpr_le hsp_pr_star hT_star.2]
    exact hgt_star
  let bnd := epPrimaryRound who ep_star
  have htil_eq := tiling_predBetween_eq hist who (fun r => uncOf π₀ x y hist who r && decide (r < bnd))
    eps (2 * m + 1) rEnd remA remB none pTail (by omega) (by omega) hrb hra htil
    (fun ep hep => by
      rcases heps ep hep with ⟨h1, h2, h3, h4, h5, _, _, _, _, h6, h7⟩
      exact ⟨by omega, h3, h4, h5, h6, h7⟩) htr1 htr2
  have hmb := (repEpochTiling_mem_bounds htil heps_bd).2 ep_star hep_star
  have htrail0 : (if (if who = .alice then remA else remB) = 1 then
      if (uncOf π₀ x y hist who (rEnd - if who = .alice ∧ remB = 1 then 1 else 0) &&
        decide ((rEnd - if who = .alice ∧ remB = 1 then 1 else 0) < bnd)) then 1 else 0 else 0) = 0 := by
    by_cases hw : (if who = .alice then remA else remB) = 1
    · simp only [hw, ↓reduceIte]
      have hge_tr : bnd ≤ rEnd - if who = .alice ∧ remB = 1 then 1 else 0 := by
        dsimp only [bnd]
        by_cases hb1 : remB = 1 <;> cases who <;>
          simp only [epPrimaryRound, hb1, false_and, true_and, and_true, and_false,
            reduceCtorEq, ↓reduceIte] at hw ⊢ <;> omega
      have hnf : ¬ ((rEnd - if who = .alice ∧ remB = 1 then 1 else 0) < bnd) := by omega
      simp [hnf]
    · simp [hw]
  have hm1_bound : countEpP eps (fun ep => uncOf π₀ x y hist who (epPrimaryRound who ep) &&
      decide (epPrimaryRound who ep < bnd)) ≤ st.m_1 := by
    apply countEpP_le_of_imp
    intro ep hep hQ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
    have hlt_ep : ep.endRound < ep_star.startRound := by
      by_cases heq : ep = ep_star
      · subst heq; omega
      · rcases rep_pairwise_trichotomy hpw hep hep_star heq with hlt | hgt
        · exact hlt
        · have hpr_bd : ep.startRound ≤ epPrimaryRound who ep := by
            cases who <;> simp [epPrimaryRound]
          dsimp only [bnd] at hQ; omega
    have hTf : T ep = false := hmin_star ep hep hlt_ep
    have hraw_t : epRawOf who ep = true := by
      cases hr : epRawOf who ep
      · exfalso
        have : T ep = true := by simp [T, hr, hQ.1]
        rw [hTf] at this; cases this
      · rfl
    have hsk_t : epIsSkipMain who ep = true := by
      rw [epIsSkipMain_eq_epSkOf]
      rcases heps ep hep with ⟨_, _, _, _, _, _, _, has, hbs, _⟩
      cases who
      · simp only [epRawOf, ↓reduceIte] at hraw_t
        simp only [epSkOf, ↓reduceIte]; exact has.mpr (Or.inl hraw_t)
      · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hraw_t
        simp only [epSkOf, reduceCtorEq, ↓reduceIte]; exact hbs.mpr (Or.inl hraw_t)
    simp [hsk_t, hraw_t, hQ.1]
  have hecu_bound : countEpP eps (fun ep => epIsExParty who ep &&
      (uncOf π₀ x y hist who ep.endRound && decide (ep.endRound < bnd))) ≤ st.e_cu := by
    apply countEpP_le_of_imp
    intro ep hep hQ
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
    have hlt_ep : ep.endRound < ep_star.startRound := by
      by_cases heq : ep = ep_star
      · subst heq; dsimp only [bnd] at hQ; omega
      · rcases rep_pairwise_trichotomy hpw hep hep_star heq with hlt | hgt
        · exact hlt
        · have h1 := heps_bd ep hep; dsimp only [bnd] at hQ; omega
    have hTf : T ep = false := hmin_star ep hep hlt_ep
    have hnr : epRawOf who ep = false := by
      cases hr : epRawOf who ep
      · rfl
      · exfalso
        have hsk : epSkOf who ep = true := by
          rcases heps ep hep with ⟨_, _, _, _, _, _, _, has, hbs, _⟩
          cases who
          · simp only [epRawOf, ↓reduceIte] at hr
            simp only [epSkOf, ↓reduceIte]; exact has.mpr (Or.inl hr)
          · simp only [epRawOf, reduceCtorEq, ↓reduceIte] at hr
            simp only [epSkOf, reduceCtorEq, ↓reduceIte]; exact hbs.mpr (Or.inl hr)
        rw [← epIsSkipMain_eq_epSkOf] at hsk
        cases who <;> cases ha : ep.aSkipped <;> cases hb : ep.bSkipped <;>
          simp only [epIsExParty, epIsSkipMain, epIsBothTT, Party.other, ha, hb] at hQ hsk <;>
          simp at hQ hsk
    have hnu : uncOf π₀ x y hist who (epPrimaryRound who ep) = false := by
      cases hu : uncOf π₀ x y hist who (epPrimaryRound who ep)
      · rfl
      · exfalso
        have : T ep = true := by simp [T, hnr, hu]
        rw [hTf] at this; cases this
    simp [hQ.1, hnu, hQ.2.1]
  have hlhs_ge : countPredBetween (uncOf π₀ x y hist who) (2 * m) (bnd - 1) ≤
      countPredBetween (fun r => decide (speakerAt? hist r = some who) &&
        (uncOf π₀ x y hist who r && decide (r < bnd))) (2 * m) rEnd := by
    have hsp := countPredBetween_split (fun r => decide (speakerAt? hist r = some who) &&
      (uncOf π₀ x y hist who r && decide (r < bnd))) (by dsimp only [bnd]; omega : 2 * m ≤ bnd - 1)
      (by dsimp only [bnd]; omega : bnd - 1 ≤ rEnd)
    have hle := countPredBetween_le_of_imp (uncOf π₀ x y hist who)
      (fun r => decide (speakerAt? hist r = some who) &&
        (uncOf π₀ x y hist who r && decide (r < bnd))) (by dsimp only [bnd]; omega : 2 * m ≤ bnd - 1)
      (fun r _ hr2 hu => by
        have hsp_r : speakerAt? hist r = some who := by
          rw [uncOf_eq_trace] at hu
          exact ((partyTraceAux_spec π₀ who (ownNextOf π₀ x y who) hist hist.length).1 r hu).2.2
        have hlt_r : r < bnd := by omega
        simp [hsp_r, hu, hlt_r])
    omega
  have hbnd_step : countPredUp (uncOf π₀ x y hist who) bnd =
      countPredUp (uncOf π₀ x y hist who) (bnd - 1) + 1 := by
    have hre : bnd = (bnd - 1) + 1 := by dsimp only [bnd]; omega
    conv_lhs => rw [hre]
    dsimp only [countPredUp]
    rw [← hre, hT_star.2]
    rfl
  have hcnt2m_eq : countPredUp (uncOf π₀ x y hist who) (2 * m) +
      countPredUp (corOf π₀ x y hist who) (2 * m) = m := by
    have hsp_eq := countPredUp_speaker_eq_countParty who hist (2 * m) hm2
    have hsp := countPredBetween_split_pred (fun r => decide (speakerAt? hist r = some who))
      (uncOf π₀ x y hist who) (Nat.zero_le (2 * m))
    have hz : ∀ Q : Nat → Bool, countPredUp Q 0 = 0 := fun _ => rfl
    dsimp only [countPredBetween] at hsp
    simp only [hz, Nat.sub_zero] at hsp
    have heq1 : countPredUp (uncOf π₀ x y hist who) (2 * m) =
        countPredUp (fun r => decide (speakerAt? hist r = some who) &&
          uncOf π₀ x y hist who r) (2 * m) := by
      apply countPredUp_congr; intro r _ _
      cases hu : uncOf π₀ x y hist who r
      · simp
      · have hsp_r : speakerAt? hist r = some who := by
          rw [uncOf_eq_trace] at hu
          exact ((partyTraceAux_spec π₀ who (ownNextOf π₀ x y who) hist hist.length).1 r hu).2.2
        simp [hsp_r]
    have heq2 : countPredUp (corOf π₀ x y hist who) (2 * m) =
        countPredUp (fun r => decide (speakerAt? hist r = some who) &&
          !uncOf π₀ x y hist who r) (2 * m) := rfl
    have hc_sum := hsp_eq.trans hcnt2m
    omega
  have hmono_2m : countPredUp (uncOf π₀ x y hist who) (2 * m) ≤
      countPredUp (uncOf π₀ x y hist who) (bnd - 1) :=
    countPredUp_mono _ (by dsimp only [bnd]; omega)
  dsimp only [countPredBetween, bnd] at htil_eq hlhs_ge hbnd_step hmono_2m
  dsimp only [bnd] at hm1_bound hecu_bound htrail0 hc_ge_star
  rw [show (2 * m + 1) - 1 = 2 * m by omega] at htil_eq
  rw [htil_eq, htrail0, Nat.add_zero] at hlhs_ge
  omega

end PNP.BEGY19RepairedNextEpochs
