/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19BlockchainFeedbackCodingCore

/-!
# Repaired `Next'` Execution & Epoch Decomposition Core (`[BEGY-E5b]`, BEGY '19 §4)

Formalizes the single-round fallback repair `nextStepRepAux` / `alg1RepNext` closing the `[BEGY-E5b]`
`2/11 < 1/5` resilience gap in unmodified `Algorithm 1`, together with exact contiguous epoch
decomposition (`Alg1RepEpoch`, `extractRepEpochsAux_exact`, `RepEpochTiling`, prefix splitting
`extractRepEpochsAux_prefix_append`, and the `[1..2m]` alternating prefix `begy_lemma_4_6_rep_prefix`).

Reference: Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew, *Optimal Short-Circuit
Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19RepairedNextEpochsCore

open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore

/-! ## Section 1: Repaired `Next'` Loop & Epoch Extraction (`[BEGY-E5b]`) -/

/-- Repaired `Next'(R_A, R_B)` loop (`[BEGY-E5b]`): carries `prevEx : Option Party` so each party
falls back at most once to its immediately preceding `[A, B, S]` extra round `j - 1` whenever
`|Parse_S(j + 1)| > thresh` and `|Parse_S(j - 1)| ≤ thresh`. -/
def nextStepRepAux {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) (j skipA skipB : Nat)
    (prevEx : Option Party) : Party × Nat × Nat :=
  let i := hist.length + 1
  if _ : i ≤ j then (.alice, skipA, skipB)
  else if _ : i = j + 1 then (.bob, skipA, skipB)
  else
    let bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
    let aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
    let bSkip := bRaw || (prevEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))
    let aSkip := aRaw || (prevEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))
    let skipB' := if bSkip then skipB + 1 else skipB
    let skipA' := if aSkip then skipA + 1 else skipA
    if aSkip && !bSkip then
      if i = j + 2 then (.bob, skipA', skipB')
      else nextStepRepAux thresh hist (j + 3) skipA' skipB' (some .bob)
    else if bSkip && !aSkip then
      if i = j + 2 then (.alice, skipA', skipB')
      else nextStepRepAux thresh hist (j + 3) skipA' skipB' (some .alice)
    else
      nextStepRepAux thresh hist (j + 2) skipA' skipB' none
termination_by hist.length + 2 - j
decreasing_by
  all_goals omega

/-- Repaired speaker-schedule function `Next'(R_A, R_B)` for round `hist.length + 1`. -/
def alg1RepNext {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Party :=
  (nextStepRepAux thresh hist 1 0 0 none).1

/-- Repaired skip counters `(SkipCntA, SkipCntB)` from `nextStepRepAux` before round `hist.length + 1`. -/
def alg1RepSkipCounts {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Nat × Nat :=
  let res := nextStepRepAux thresh hist 1 0 0 none
  (res.2.1, res.2.2)

/-- History `hist` follows repaired `alg1RepNext thresh` if every round `k + 1` matches
`alg1RepNext thresh (hist.take k)`. -/
def HistFollowsRepNext {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Prop :=
  ∀ k : Nat, k < hist.length →
    speakerAt? hist (k + 1) = some (alg1RepNext thresh (hist.take k))

/-- Taking any prefix preserves the `HistFollowsRepNext` repaired-schedule invariant. -/
theorem histFollowsRepNext_take {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsRepNext thresh hist) (m : Nat) :
    HistFollowsRepNext thresh (hist.take m) := by
  intro k hk
  rw [List.length_take] at hk
  have hkh : k < hist.length := lt_of_lt_of_le hk (Nat.min_le_right _ _)
  have hkm : k < m := lt_of_lt_of_le hk (Nat.min_le_left _ _)
  rw [speakerAt?_take hist m (k + 1) (by omega), List.take_take, Nat.min_eq_left (by omega)]
  exact hfol k hkh

/-- Initial skip accumulators shift additively while leaving the next speaker of `nextStepRepAux` invariant. -/
theorem nextStepRepAux_shift {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ d j sA0 sB0 sA1 sB1 : Nat, ∀ pEx : Option Party, hist.length + 2 - j ≤ d →
      let r0 := nextStepRepAux thresh hist j sA0 sB0 pEx
      let r1 := nextStepRepAux thresh hist j sA1 sB1 pEx
      r0.1 = r1.1 ∧ r0.2.1 + sA1 = r1.2.1 + sA0 ∧ r0.2.2 + sB1 = r1.2.2 + sB0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro j sA0 sB0 sA1 sB1 pEx hbd
      rw [nextStepRepAux, nextStepRepAux]
      by_cases hj : hist.length + 1 ≤ j
      · dsimp only
        simp only [hj, ↓reduceDIte]
        exact ⟨by simp, by omega, by omega⟩
      · dsimp only
        simp only [hj, ↓reduceDIte]
        by_cases hj1 : hist.length + 1 = j + 1
        · simp only [hj1, ↓reduceDIte]
          exact ⟨by simp, by omega, by omega⟩
        · simp only [hj1, ↓reduceDIte]
          set bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
          set aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
          set bSkip := bRaw || (pEx == some .bob &&
            decide ((parseChain .bob hist (j - 1)).length ≤ thresh))
          set aSkip := aRaw || (pEx == some .alice &&
            decide ((parseChain .alice hist (j - 1)).length ≤ thresh))
          cases ha : aSkip <;> cases hb : bSkip
          · simp only [ha, hb, Bool.false_or, Bool.false_and, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte]
            have hs := ih (d - 1) (by omega) (j + 2) sA0 sB0 sA1 sB1 none (by omega)
            exact ⟨hs.1, by omega, by omega⟩
          · simp only [ha, hb, Bool.false_or, Bool.not_true, Bool.and_true, Bool.false_and,
              Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : hist.length + 1 = j + 2
            · simp only [h2, ↓reduceIte]; exact ⟨by simp, by omega, by omega⟩
            · simp only [h2, ↓reduceIte]
              have hs := ih (d - 1) (by omega) (j + 3) sA0 (sB0 + 1) sA1 (sB1 + 1)
                (some .alice) (by omega)
              exact ⟨hs.1, by omega, by omega⟩
          · simp only [ha, hb, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : hist.length + 1 = j + 2
            · simp only [h2, ↓reduceIte]; exact ⟨by simp, by omega, by omega⟩
            · simp only [h2, ↓reduceIte]
              have hs := ih (d - 1) (by omega) (j + 3) (sA0 + 1) sB0 (sA1 + 1) sB1
                (some .bob) (by omega)
              exact ⟨hs.1, by omega, by omega⟩
          · simp only [ha, hb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have hs := ih (d - 1) (by omega) (j + 2) (sA0 + 1) (sB0 + 1) (sA1 + 1) (sB1 + 1)
              none (by omega)
            exact ⟨hs.1, by omega, by omega⟩

/-- Evaluating `nextStepRepAux` on `hist.take k` depends only on prefix chains within `hist`. -/
theorem nextStepRepAux_take_match {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ d (k j sA sB : Nat) (pEx : Option Party), k ≤ hist.length → k + 2 - j ≤ d →
      nextStepRepAux thresh (hist.take k) j sA sB pEx =
      (let i := k + 1
       if i ≤ j then (.alice, sA, sB)
       else if i = j + 1 then (.bob, sA, sB)
       else
         let bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
         let aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
         let bSkip := bRaw || (pEx == some .bob &&
           decide ((parseChain .bob hist (j - 1)).length ≤ thresh))
         let aSkip := aRaw || (pEx == some .alice &&
           decide ((parseChain .alice hist (j - 1)).length ≤ thresh))
         let skipB' := if bSkip then sB + 1 else sB
         let skipA' := if aSkip then sA + 1 else sA
         if aSkip && !bSkip then
           if i = j + 2 then (.bob, skipA', skipB')
           else nextStepRepAux thresh (hist.take k) (j + 3) skipA' skipB' (some .bob)
         else if bSkip && !aSkip then
           if i = j + 2 then (.alice, skipA', skipB')
           else nextStepRepAux thresh (hist.take k) (j + 3) skipA' skipB' (some .alice)
         else
           nextStepRepAux thresh (hist.take k) (j + 2) skipA' skipB' none) := by
  intro d k j sA sB pEx hk _
  have hlen : (hist.take k).length = k := List.length_take_of_le hk
  conv_lhs => rw [nextStepRepAux]
  by_cases hj : k + 1 ≤ j
  · have hj' : (hist.take k).length + 1 ≤ j := by omega
    simp only [hj, hj', ↓reduceDIte, ↓reduceIte]
  · have hj' : ¬ (hist.take k).length + 1 ≤ j := by omega
    by_cases hj1 : k + 1 = j + 1
    · have hkj : k = j := by omega
      subst hkj
      have hjj : ¬ k + 1 ≤ k := Nat.not_succ_le_self k
      simp only [hlen, hj', hjj, ↓reduceDIte, ↓reduceIte]
    · have hj1' : ¬ (hist.take k).length + 1 = j + 1 := by omega
      simp only [hj, hj', hj1, hj1', hlen, ↓reduceDIte, ↓reduceIte]
      have hj1k : j + 1 ≤ k := by omega
      have hdrop : hist = hist.take k ++ hist.drop k := (List.take_append_drop k hist).symm
      have hpb1 : parseChain .bob (hist.take k) (j + 1) = parseChain .bob hist (j + 1) := by
        conv_rhs => rw [hdrop]
        exact (parseChain_append_left .bob (hist.take k) (hist.drop k) (j + 1)
          (by rw [hlen]; exact hj1k)).symm
      have hpa1 : parseChain .alice (hist.take k) (j + 1) = parseChain .alice hist (j + 1) := by
        conv_rhs => rw [hdrop]
        exact (parseChain_append_left .alice (hist.take k) (hist.drop k) (j + 1)
          (by rw [hlen]; exact hj1k)).symm
      have hpb0 : parseChain .bob (hist.take k) (j - 1) = parseChain .bob hist (j - 1) := by
        conv_rhs => rw [hdrop]
        exact (parseChain_append_left .bob (hist.take k) (hist.drop k) (j - 1)
          (by rw [hlen]; omega)).symm
      have hpa0 : parseChain .alice (hist.take k) (j - 1) = parseChain .alice hist (j - 1) := by
        conv_rhs => rw [hdrop]
        exact (parseChain_append_left .alice (hist.take k) (hist.drop k) (j - 1)
          (by rw [hlen]; omega)).symm
      rw [hpb1, hpa1, hpb0, hpa0]

private theorem nextStepRepAux_take_step_bothF {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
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

private theorem nextStepRepAux_take_step_exA {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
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

private theorem nextStepRepAux_take_step_exB {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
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

private theorem nextStepRepAux_take_step_bothT {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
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

/-- Completed repaired epoch record (`[BEGY-E5b]`) capturing raw skip checks, inherited fallback
marker `prevEx`, effective skip flags, and optional third extra speaker. -/
structure Alg1RepEpoch where
  startRound : Nat
  endRound : Nat
  aSkipped : Bool
  bSkipped : Bool
  aRaw : Bool
  bRaw : Bool
  prevEx : Option Party
  extraSpeaker : Option Party
  deriving DecidableEq, Repr

/-- Extract the exact contiguous list of completed repaired epochs up through round `r`, along with
`(skipA_done, skipB_done, remA, remB, tailPrevEx)`. -/
def extractRepEpochsAux {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (prevEx : Option Party) :
    List Alg1RepEpoch × Nat × Nat × Nat × Nat × Option Party :=
  if r < j then ([], 0, 0, 0, 0, prevEx)
  else if r = j then ([], 0, 0, 1, 0, prevEx)
  else
    let bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
    let aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
    let bSkip := bRaw || (prevEx == some .bob &&
      decide ((parseChain .bob hist (j - 1)).length ≤ thresh))
    let aSkip := aRaw || (prevEx == some .alice &&
      decide ((parseChain .alice hist (j - 1)).length ≤ thresh))
    let dA := if aSkip then 1 else 0
    let dB := if bSkip then 1 else 0
    if aSkip && !bSkip then
      if r = j + 1 then ([], 0, 0, 1, 1, prevEx)
      else
        let sub := extractRepEpochsAux thresh hist r (j + 3) (some .bob)
        (⟨j, j + 2, aSkip, bSkip, aRaw, bRaw, prevEx, some .bob⟩ :: sub.1,
          dA + sub.2.1, dB + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2)
    else if bSkip && !aSkip then
      if r = j + 1 then ([], 0, 0, 1, 1, prevEx)
      else
        let sub := extractRepEpochsAux thresh hist r (j + 3) (some .alice)
        (⟨j, j + 2, aSkip, bSkip, aRaw, bRaw, prevEx, some .alice⟩ :: sub.1,
          dA + sub.2.1, dB + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2)
    else
      if r = j + 1 then ([], 0, 0, 1, 1, prevEx)
      else
        let sub := extractRepEpochsAux thresh hist r (j + 2) none
        (⟨j, j + 1, aSkip, bSkip, aRaw, bRaw, prevEx, none⟩ :: sub.1,
          dA + sub.2.1, dB + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2)
termination_by r + 1 - j
decreasing_by
  all_goals omega

/-- Exact contiguous tiling predicate connecting adjacent epochs `(ep₁.endRound + 1 = ep₂.startRound)`
and carrying `prevEx ↦ ep.extraSpeaker` from `(j0, p0)` to `(jEnd, pEnd)`. -/
def RepEpochTiling : Nat → Option Party → List Alg1RepEpoch → Nat → Option Party → Prop
  | j0, p0, [], j1, p1 => j0 = j1 ∧ p0 = p1
  | j0, p0, ep :: rest, j1, p1 =>
      ep.startRound = j0 ∧ ep.prevEx = p0 ∧
      RepEpochTiling (ep.endRound + 1) ep.extraSpeaker rest j1 p1

/-- Concatenation preserves `RepEpochTiling` across a matching intermediate boundary and extra speaker. -/
theorem repEpochTiling_append {j0 j1 j2 : Nat} {p0 p1 p2 : Option Party}
    {eps1 eps2 : List Alg1RepEpoch}
    (h1 : RepEpochTiling j0 p0 eps1 j1 p1) (h2 : RepEpochTiling j1 p1 eps2 j2 p2) :
    RepEpochTiling j0 p0 (eps1 ++ eps2) j2 p2 := by
  induction eps1 generalizing j0 p0 with
  | nil =>
      rcases h1 with ⟨rfl, rfl⟩
      exact h2
  | cons ep rest ih =>
      rcases h1 with ⟨hs, hp, htail⟩
      exact ⟨hs, hp, ih htail⟩

/-- Any well-oriented `RepEpochTiling` has monotonic endpoints bounding all member epochs. -/
theorem repEpochTiling_mem_bounds {j0 j1 : Nat} {p0 p1 : Option Party} {eps : List Alg1RepEpoch}
    (ht : RepEpochTiling j0 p0 eps j1 p1)
    (hlen : ∀ ep ∈ eps, ep.startRound ≤ ep.endRound) :
    j0 ≤ j1 ∧ (∀ ep ∈ eps, j0 ≤ ep.startRound ∧ ep.endRound < j1) := by
  induction eps generalizing j0 p0 with
  | nil =>
      rcases ht with ⟨rfl, _⟩
      exact ⟨le_rfl, fun _ h => nomatch h⟩
  | cons ep rest ih =>
      rcases ht with ⟨rfl, _, htail⟩
      have he := hlen ep List.mem_cons_self
      have hsub := ih htail (fun e he' => hlen e (List.mem_cons_of_mem _ he'))
      refine ⟨by omega, fun e he' => ?_⟩
      rcases List.mem_cons.mp he' with rfl | her
      · exact ⟨le_rfl, by omega⟩
      · have hs := hsub.2 e her
        exact ⟨by omega, hs.2⟩

/-- Every epoch in a `RepEpochTiling` links its `prevEx` either to `p0` or to the preceding epoch. -/
theorem repEpochTiling_prev_extra {j0 j1 : Nat} {p0 p1 : Option Party} {eps : List Alg1RepEpoch}
    (ht : RepEpochTiling j0 p0 eps j1 p1) (ep : Alg1RepEpoch) (hep : ep ∈ eps) :
    (ep.startRound = j0 ∧ ep.prevEx = p0) ∨
    ∃ epPrev ∈ eps, epPrev.endRound + 1 = ep.startRound ∧ ep.prevEx = epPrev.extraSpeaker := by
  induction eps generalizing j0 p0 with
  | nil => cases hep
  | cons hd rest ih =>
      rcases ht with ⟨rfl, rfl, htail⟩
      rcases List.mem_cons.mp hep with rfl | hmem
      · exact Or.inl ⟨rfl, rfl⟩
      · rcases ih htail hmem with ⟨hs, hp⟩ | ⟨epP, hpM, hpe, hpx⟩
        · exact Or.inr ⟨hd, List.mem_cons_self, hs.symm, hp⟩
        · exact Or.inr ⟨epP, List.mem_cons_of_mem _ hpM, hpe, hpx⟩

/-- Map an `Alg1RepEpoch` to its underlying `Alg1Epoch` record. -/
def Alg1RepEpoch.toAlg1Epoch (ep : Alg1RepEpoch) : Alg1Epoch :=
  ⟨ep.startRound, ep.endRound, ep.aSkipped, ep.bSkipped, ep.extraSpeaker⟩

/-- Number of completed `[A, B, A]` (`!aSkipped && bSkipped`) epochs in `eps`. -/
def countRepExtraA (eps : List Alg1RepEpoch) : Nat :=
  eps.countP fun ep => !ep.aSkipped && ep.bSkipped

/-- Number of completed `[A, B, B]` (`aSkipped && !bSkipped`) epochs in `eps`. -/
def countRepExtraB (eps : List Alg1RepEpoch) : Nat :=
  eps.countP fun ep => ep.aSkipped && !ep.bSkipped

/-- Number of completed `2`-round (`aSkipped == bSkipped`) epochs in `eps`. -/
def countRepBoth (eps : List Alg1RepEpoch) : Nat :=
  eps.countP fun ep => ep.aSkipped == ep.bSkipped

/-- Number of completed Alice-skipped (`aSkipped = true`) epochs in `eps`. -/
def countRepSkipA (eps : List Alg1RepEpoch) : Nat :=
  eps.countP fun ep => ep.aSkipped

/-- Number of completed Bob-skipped (`bSkipped = true`) epochs in `eps`. -/
def countRepSkipB (eps : List Alg1RepEpoch) : Nat :=
  eps.countP fun ep => ep.bSkipped

/-- `countRepBoth` distributes additively over list append. -/
theorem countRep_append_both (a b : List Alg1RepEpoch) :
    countRepBoth (a ++ b) = countRepBoth a + countRepBoth b := by
  simp [countRepBoth, List.countP_append]

/-- `countRepExtraA` distributes additively over list append. -/
theorem countRep_append_exA (a b : List Alg1RepEpoch) :
    countRepExtraA (a ++ b) = countRepExtraA a + countRepExtraA b := by
  simp [countRepExtraA, List.countP_append]

/-- `countRepExtraB` distributes additively over list append. -/
theorem countRep_append_exB (a b : List Alg1RepEpoch) :
    countRepExtraB (a ++ b) = countRepExtraB a + countRepExtraB b := by
  simp [countRepExtraB, List.countP_append]

/-- `countRepSkipA` distributes additively over list append. -/
theorem countRep_append_skA (a b : List Alg1RepEpoch) :
    countRepSkipA (a ++ b) = countRepSkipA a + countRepSkipA b := by
  simp [countRepSkipA, List.countP_append]

/-- `countRepSkipB` distributes additively over list append. -/
theorem countRep_append_skB (a b : List Alg1RepEpoch) :
    countRepSkipB (a ++ b) = countRepSkipB a + countRepSkipB b := by
  simp [countRepSkipB, List.countP_append]

private theorem count_rep_cons_same (ep : Alg1RepEpoch) (eps : List Alg1RepEpoch)
    (h : ep.aSkipped = ep.bSkipped) :
    countRepBoth (ep :: eps) = countRepBoth eps + 1 ∧
    countRepExtraA (ep :: eps) = countRepExtraA eps ∧
    countRepExtraB (ep :: eps) = countRepExtraB eps ∧
    countRepSkipA (ep :: eps) = countRepSkipA eps + (if ep.aSkipped then 1 else 0) ∧
    countRepSkipB (ep :: eps) = countRepSkipB eps + (if ep.bSkipped then 1 else 0) := by
  cases hA : ep.aSkipped <;> cases hB : ep.bSkipped <;>
    simp_all [countRepBoth, countRepExtraA, countRepExtraB, countRepSkipA, countRepSkipB]

private theorem count_rep_cons_extraB (ep : Alg1RepEpoch) (eps : List Alg1RepEpoch)
    (hA : ep.aSkipped = true) (hB : ep.bSkipped = false) :
    countRepBoth (ep :: eps) = countRepBoth eps ∧
    countRepExtraA (ep :: eps) = countRepExtraA eps ∧
    countRepExtraB (ep :: eps) = countRepExtraB eps + 1 ∧
    countRepSkipA (ep :: eps) = countRepSkipA eps + 1 ∧
    countRepSkipB (ep :: eps) = countRepSkipB eps := by
  simp [countRepBoth, countRepExtraA, countRepExtraB, countRepSkipA, countRepSkipB, hA, hB]

private theorem count_rep_cons_extraA (ep : Alg1RepEpoch) (eps : List Alg1RepEpoch)
    (hA : ep.aSkipped = false) (hB : ep.bSkipped = true) :
    countRepBoth (ep :: eps) = countRepBoth eps ∧
    countRepExtraA (ep :: eps) = countRepExtraA eps + 1 ∧
    countRepExtraB (ep :: eps) = countRepExtraB eps ∧
    countRepSkipA (ep :: eps) = countRepSkipA eps ∧
    countRepSkipB (ep :: eps) = countRepSkipB eps + 1 := by
  simp [countRepBoth, countRepExtraA, countRepExtraB, countRepSkipA, countRepSkipB, hA, hB]

private theorem extractRepEpochsAux_lt {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (h : r < j) :
    extractRepEpochsAux thresh hist r j pEx = ([], 0, 0, 0, 0, pEx) := by
  rw [extractRepEpochsAux]
  simp only [h, ↓reduceIte]

private theorem extractRepEpochsAux_eq {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (h : r = j) :
    extractRepEpochsAux thresh hist r j pEx = ([], 0, 0, 1, 0, pEx) := by
  subst h
  rw [extractRepEpochsAux]
  simp only [Nat.lt_irrefl, ↓reduceIte]

private theorem extractRepEpochsAux_eq1 {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (r j : Nat) (pEx : Option Party) (h : r = j + 1) :
    extractRepEpochsAux thresh hist r j pEx = ([], 0, 0, 1, 1, pEx) := by
  subst h
  rw [extractRepEpochsAux]
  have h1 : ¬ (j + 1 < j) := by omega
  have h2 : j + 1 ≠ j := by omega
  simp only [h1, h2, ↓reduceIte]
  split_ifs <;> rfl

private theorem extractRepEpochsAux_step_bothT {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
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

private theorem extractRepEpochsAux_step_exB {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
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
  simp only [ha, hb, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, h3]
  simp

private theorem extractRepEpochsAux_step_exA {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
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
    Bool.false_eq_true, ↓reduceIte, h3]
  simp

private theorem extractRepEpochsAux_step_bothF {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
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
  simp only [ha, hb, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp

private theorem extractRepEpochsAux_struct_nil {r j rem : Nat}
    (hrem : 2 * 0 + 3 * 0 + 3 * 0 + rem = r + 1 - j) :
    ([] : List Alg1RepEpoch).length =
      countRepBoth [] + countRepExtraA [] + countRepExtraB [] ∧
    0 = countRepSkipA [] ∧
    0 = countRepSkipB [] ∧
    2 * countRepBoth [] + 3 * countRepExtraA [] + 3 * countRepExtraB [] + rem = r + 1 - j ∧
    (∀ ep ∈ ([] : List Alg1RepEpoch), j ≤ ep.startRound ∧ ep.endRound ≤ r) ∧
    ([] : List Alg1RepEpoch).Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) :=
  ⟨by simp [countRepBoth, countRepExtraA, countRepExtraB], by simp [countRepSkipA],
   by simp [countRepSkipB],
   by simpa [countRepBoth, countRepExtraA, countRepExtraB] using hrem,
   fun _ hm => (List.mem_nil_iff _).mp hm |>.elim, List.Pairwise.nil⟩

/-- Pure structural decomposition of `extractRepEpochsAux`: epoch counters, total-round identity,
pairwise ordering, and exact `RepEpochTiling` down to `r + 1 - remA - remB`. -/
theorem extractRepEpochsAux_struct {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ d (r j : Nat) (pEx : Option Party), r + 1 - j ≤ d → 1 ≤ j →
      let res := extractRepEpochsAux thresh hist r j pEx
      let eps := res.1
      eps.length = countRepBoth eps + countRepExtraA eps + countRepExtraB eps ∧
      res.2.1 = countRepSkipA eps ∧
      res.2.2.1 = countRepSkipB eps ∧
      2 * countRepBoth eps + 3 * countRepExtraA eps + 3 * countRepExtraB eps +
        (res.2.2.2.1 + res.2.2.2.2.1) = r + 1 - j ∧
      (∀ ep ∈ eps, j ≤ ep.startRound ∧ ep.endRound ≤ r) ∧
      eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) ∧
      (j ≤ r + 1 →
        RepEpochTiling j pEx eps (r + 1 - res.2.2.2.1 - res.2.2.2.2.1) res.2.2.2.2.2) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro r j pEx hbd hj1
      by_cases hdone : r < j
      · dsimp only
        rw [extractRepEpochsAux_lt thresh hist r j pEx hdone]
        dsimp only
        rcases extractRepEpochsAux_struct_nil
            (by omega : 2 * 0 + 3 * 0 + 3 * 0 + (0 + 0) = r + 1 - j) with
          ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨h1, h2, h3, ?_, h5, h6, fun hjr => ⟨by omega, rfl⟩⟩
        simpa [Nat.add_zero] using h4
      · by_cases h1 : r = j
        · dsimp only
          rw [extractRepEpochsAux_eq thresh hist r j pEx h1]
          dsimp only
          rcases extractRepEpochsAux_struct_nil
              (by omega : 2 * 0 + 3 * 0 + 3 * 0 + (1 + 0) = r + 1 - j) with
            ⟨h1', h2, h3, h4, h5, h6⟩
          refine ⟨h1', h2, h3, ?_, h5, h6, fun _ => ⟨by omega, rfl⟩⟩
          simpa using h4
        · by_cases h2 : r = j + 1
          · dsimp only
            rw [extractRepEpochsAux_eq1 thresh hist r j pEx h2]
            dsimp only
            rcases extractRepEpochsAux_struct_nil
                (by omega : 2 * 0 + 3 * 0 + 3 * 0 + (1 + 1) = r + 1 - j) with
              ⟨h1', h2', h3, h4, h5, h6⟩
            refine ⟨h1', h2', h3, ?_, h5, h6, fun _ => ⟨by omega, rfl⟩⟩
            simpa using h4
          · have hj2 : j + 2 ≤ r := by omega
            set bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
            set aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
            set bSkip := bRaw || (pEx == some .bob &&
              decide ((parseChain .bob hist (j - 1)).length ≤ thresh))
            set aSkip := aRaw || (pEx == some .alice &&
              decide ((parseChain .alice hist (j - 1)).length ≤ thresh))
            cases ha : aSkip <;> cases hb : bSkip
            · dsimp only
              rw [extractRepEpochsAux_step_bothF thresh hist r j pEx hj2 ha hb]
              dsimp only
              rcases ih (d - 1) (by omega) r (j + 2) none (by omega) (by omega) with
                ⟨hl, hsA, hsB, htot, hmem, hpw, htil⟩
              rcases count_rep_cons_same ⟨j, j + 1, false, false, aRaw, bRaw, pEx, none⟩
                (extractRepEpochsAux thresh hist r (j + 2) none).1 rfl with
                ⟨hc1, hc2, hc3, hc4, hc5⟩
              dsimp only [aRaw, bRaw] at hc1 hc2 hc3 hc4 hc5
              simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, hc1, hc2, hc3, hc4, hc5]
              refine ⟨by omega, by omega, by omega, by omega, fun ep hep => ?_,
                List.pairwise_cons.mpr ⟨fun ep hep => ?_, hpw⟩, fun _ => ?_⟩
              · rcases List.mem_cons.mp hep with rfl | hep'
                · exact ⟨le_rfl, by dsimp only; omega⟩
                · have hep1 := (hmem ep hep').1
                  exact ⟨by omega, (hmem ep hep').2⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self (j + 1)) (hmem ep hep).1
              · exact ⟨rfl, rfl, htil (by omega)⟩
            · dsimp only
              rw [extractRepEpochsAux_step_exA thresh hist r j pEx hj2 ha hb]
              dsimp only
              rcases ih (d - 1) (by omega) r (j + 3) (some .alice) (by omega) (by omega) with
                ⟨hl, hsA, hsB, htot, hmem, hpw, htil⟩
              rcases count_rep_cons_extraA
                ⟨j, j + 2, false, true, aRaw, bRaw, pEx, some .alice⟩
                (extractRepEpochsAux thresh hist r (j + 3) (some .alice)).1 rfl rfl with
                ⟨hc1, hc2, hc3, hc4, hc5⟩
              dsimp only [aRaw, bRaw] at hc1 hc2 hc3 hc4 hc5
              simp only [List.length_cons, hc1, hc2, hc3, hc4, hc5]
              refine ⟨by omega, by omega, by omega, by omega, fun ep hep => ?_,
                List.pairwise_cons.mpr ⟨fun ep hep => ?_, hpw⟩, fun _ => ?_⟩
              · rcases List.mem_cons.mp hep with rfl | hep'
                · exact ⟨le_rfl, by dsimp only; exact hj2⟩
                · have hep1 := (hmem ep hep').1
                  exact ⟨by omega, (hmem ep hep').2⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self (j + 2)) (hmem ep hep).1
              · exact ⟨rfl, rfl, htil (by omega)⟩
            · dsimp only
              rw [extractRepEpochsAux_step_exB thresh hist r j pEx hj2 ha hb]
              dsimp only
              rcases ih (d - 1) (by omega) r (j + 3) (some .bob) (by omega) (by omega) with
                ⟨hl, hsA, hsB, htot, hmem, hpw, htil⟩
              rcases count_rep_cons_extraB
                ⟨j, j + 2, true, false, aRaw, bRaw, pEx, some .bob⟩
                (extractRepEpochsAux thresh hist r (j + 3) (some .bob)).1 rfl rfl with
                ⟨hc1, hc2, hc3, hc4, hc5⟩
              dsimp only [aRaw, bRaw] at hc1 hc2 hc3 hc4 hc5
              simp only [List.length_cons, hc1, hc2, hc3, hc4, hc5]
              refine ⟨by omega, by omega, by omega, by omega, fun ep hep => ?_,
                List.pairwise_cons.mpr ⟨fun ep hep => ?_, hpw⟩, fun _ => ?_⟩
              · rcases List.mem_cons.mp hep with rfl | hep'
                · exact ⟨le_rfl, by dsimp only; exact hj2⟩
                · have hep1 := (hmem ep hep').1
                  exact ⟨by omega, (hmem ep hep').2⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self (j + 2)) (hmem ep hep).1
              · exact ⟨rfl, rfl, htil (by omega)⟩
            · dsimp only
              rw [extractRepEpochsAux_step_bothT thresh hist r j pEx hj2 ha hb]
              dsimp only
              rcases ih (d - 1) (by omega) r (j + 2) none (by omega) (by omega) with
                ⟨hl, hsA, hsB, htot, hmem, hpw, htil⟩
              rcases count_rep_cons_same ⟨j, j + 1, true, true, aRaw, bRaw, pEx, none⟩
                (extractRepEpochsAux thresh hist r (j + 2) none).1 rfl with
                ⟨hc1, hc2, hc3, hc4, hc5⟩
              dsimp only [aRaw, bRaw] at hc1 hc2 hc3 hc4 hc5
              simp only [List.length_cons, ↓reduceIte, hc1, hc2, hc3, hc4, hc5]
              refine ⟨by omega, by omega, by omega, by omega, fun ep hep => ?_,
                List.pairwise_cons.mpr ⟨fun ep hep => ?_, hpw⟩, fun _ => ?_⟩
              · rcases List.mem_cons.mp hep with rfl | hep'
                · exact ⟨le_rfl, by dsimp only; omega⟩
                · have hep1 := (hmem ep hep').1
                  exact ⟨by omega, (hmem ep hep').2⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self (j + 1)) (hmem ep hep).1
              · exact ⟨rfl, rfl, htil (by omega)⟩

/-- Exact execution decomposition of `extractRepEpochsAux` under `HistFollowsRepNext`, yielding
speaker identities, round balance, raw and fallback skip characterizations, and extra-speaker
conditions for every completed epoch. -/
theorem extractRepEpochsAux_exact {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsRepNext thresh hist) :
    ∀ d (r j : Nat) (pEx : Option Party), r ≤ hist.length → r + 1 - j ≤ d → 1 ≤ j →
      (∀ k, k < r → j ≤ k + 1 →
        ∀ sA sB, (nextStepRepAux thresh (hist.take k) j sA sB pEx).1 =
          (nextStepRepAux thresh (hist.take k) 1 0 0 none).1) →
      let res := extractRepEpochsAux thresh hist r j pEx
      let rcA := countPartyRange .alice hist r j
      let rcB := countPartyRange .bob hist r j
      rcA + rcB = r + 1 - j ∧
      2 * rcA = (r + 1 - j) - res.2.1 + res.2.2.1 + res.2.2.2.1 - res.2.2.2.2.1 ∧
      res.2.1 ≤ r + 1 - j ∧
      res.2.2.2.2.1 ≤ res.2.2.2.1 ∧
      res.2.2.2.1 ≤ 1 ∧
      res.2.2.2.2.1 ≤ 1 ∧
      (∀ ep ∈ res.1, ep.startRound ≥ j ∧ ep.endRound ≤ r ∧
        (ep.endRound - ep.startRound = 1 ∨ ep.endRound - ep.startRound = 2) ∧
        speakerAt? hist ep.startRound = some .alice ∧
        speakerAt? hist (ep.startRound + 1) = some .bob ∧
        (ep.aRaw = true ↔ (parseChain .alice hist (ep.startRound + 1)).length ≤ thresh) ∧
        (ep.bRaw = true ↔ (parseChain .bob hist (ep.startRound + 1)).length ≤ thresh) ∧
        (ep.aSkipped = true ↔
          ep.aRaw = true ∨ (ep.prevEx = some .alice ∧
            (parseChain .alice hist (ep.startRound - 1)).length ≤ thresh)) ∧
        (ep.bSkipped = true ↔
          ep.bRaw = true ∨ (ep.prevEx = some .bob ∧
            (parseChain .bob hist (ep.startRound - 1)).length ≤ thresh)) ∧
        (ep.endRound = ep.startRound + 2 →
          ep.aSkipped ≠ ep.bSkipped ∧
          speakerAt? hist ep.endRound = ep.extraSpeaker ∧
          (ep.extraSpeaker = some .bob ↔ ep.aSkipped = true ∧ ep.bSkipped = false) ∧
          (ep.extraSpeaker = some .alice ↔ ep.bSkipped = true ∧ ep.aSkipped = false)) ∧
        (ep.endRound = ep.startRound + 1 →
          ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro r j pEx hr hbd hj1 halign
      by_cases hdone : r < j
      · dsimp only
        rw [extractRepEpochsAux_lt thresh hist r j pEx hdone,
          countPartyRange_gt _ _ _ _ hdone, countPartyRange_gt _ _ _ _ hdone]
        have hrem0 : r + 1 - j = 0 := by omega
        rw [hrem0]
        exact ⟨rfl, rfl, le_rfl, le_rfl, Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩
      · by_cases h1 : r = j
        · subst h1
          dsimp only
          rw [extractRepEpochsAux_eq thresh hist r r pEx rfl]
          have hspj : speakerAt? hist r = some .alice := by
            have hfk := hfol (r - 1) (by omega)
            rw [Nat.sub_add_cancel hj1] at hfk
            rw [hfk]; congr 1; dsimp only [alg1RepNext]
            rw [← halign (r - 1) (by omega) (by omega) 0 0,
              nextStepRepAux_take_match thresh hist 2 (r - 1) r 0 0 pEx (by omega) (by omega)]
            simp [Nat.sub_add_cancel hj1]
          rw [countPartyRange_step _ _ _ _ (by omega : r ≤ r),
            countPartyRange_step _ _ _ _ (by omega : r ≤ r),
            countPartyRange_gt _ _ _ _ (by omega : r < r + 1),
            countPartyRange_gt _ _ _ _ (by omega : r < r + 1), hspj]
          dsimp only
          refine ⟨by simp, by simp, by omega, Nat.zero_le 1, le_rfl, Nat.zero_le 1,
            fun _ hm => nomatch hm⟩
        · have hspj : speakerAt? hist j = some .alice := by
            have hfk := hfol (j - 1) (by omega)
            rw [Nat.sub_add_cancel hj1] at hfk
            rw [hfk]; congr 1; dsimp only [alg1RepNext]
            rw [← halign (j - 1) (by omega) (by omega) 0 0,
              nextStepRepAux_take_match thresh hist 2 (j - 1) j 0 0 pEx (by omega) (by omega)]
            simp [Nat.sub_add_cancel hj1]
          have hspj1 : speakerAt? hist (j + 1) = some .bob := by
            have hfk := hfol j (by omega)
            rw [hfk]; congr 1; dsimp only [alg1RepNext]
            rw [← halign j (by omega) (by omega) 0 0,
              nextStepRepAux_take_match thresh hist 2 j j 0 0 pEx (by omega) (by omega)]
            simp
          by_cases h2 : r = j + 1
          · subst h2
            dsimp only
            rw [extractRepEpochsAux_eq1 thresh hist (j + 1) j pEx rfl,
              countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
              countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
              countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
              countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
              countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
              countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2), hspj, hspj1]
            dsimp only
            refine ⟨by simp; omega, by simp; omega, by omega, le_rfl, le_rfl, le_rfl,
              fun _ hm => nomatch hm⟩
          · have hj2 : j + 2 ≤ r := by omega
            set bRaw := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
            set aRaw := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
            set bSkip := bRaw || (pEx == some .bob &&
              decide ((parseChain .bob hist (j - 1)).length ≤ thresh))
            set aSkip := aRaw || (pEx == some .alice &&
              decide ((parseChain .alice hist (j - 1)).length ≤ thresh))
            have haRawSpec : aRaw = true ↔ (parseChain .alice hist (j + 1)).length ≤ thresh := by
              simp [aRaw]
            have hbRawSpec : bRaw = true ↔ (parseChain .bob hist (j + 1)).length ≤ thresh := by
              simp [bRaw]
            have haSkipSpec : aSkip = true ↔ aRaw = true ∨ (pEx = some .alice ∧
                (parseChain .alice hist (j - 1)).length ≤ thresh) := by
              simp [aSkip]
            have hbSkipSpec : bSkip = true ↔ bRaw = true ∨ (pEx = some .bob ∧
                (parseChain .bob hist (j - 1)).length ≤ thresh) := by
              simp [bSkip]
            cases ha : aSkip <;> cases hb : bSkip
            · dsimp only
              rw [extractRepEpochsAux_step_bothF thresh hist r j pEx hj2 ha hb]
              dsimp only
              have hal2 : ∀ k, k < r → j + 2 ≤ k + 1 →
                  ∀ sA sB, (nextStepRepAux thresh (hist.take k) (j + 2) sA sB none).1 =
                    (nextStepRepAux thresh (hist.take k) 1 0 0 none).1 := by
                intro k hk hjk sA sB
                have hk0 := halign k hk (by omega) 0 0
                have hsh := (nextStepRepAux_shift thresh (hist.take k)
                  ((hist.take k).length + 2) (j + 2) sA sB 0 0 none (by omega)).1
                have hmatch := nextStepRepAux_take_step_bothF thresh hist k j 0 0 pEx hjk (by omega)
                  ha hb
                rw [hsh, ← hk0, hmatch]
              have hsub := ih (d - 1) (by omega) r (j + 2) none hr (by omega) (by omega) hal2
              rcases hsub with ⟨hsum, hbal, hskle, hremle, hrA1, hrB1, heps⟩
              have hcA : countPartyRange .alice hist r j =
                  1 + countPartyRange .alice hist r (j + 2) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r), hspj, hspj1]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 = j + 2 := by omega
                rw [hja]; omega
              have hcB : countPartyRange .bob hist r j =
                  1 + countPartyRange .bob hist r (j + 2) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r), hspj, hspj1]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 = j + 2 := by omega
                rw [hja]; omega
              refine ⟨by omega, by omega, by omega, hremle, hrA1, hrB1, ?_⟩
              intro ep hep
              rcases List.mem_cons.mp hep with rfl | hep'
              · refine ⟨le_rfl, by dsimp only; omega, Or.inl (by dsimp only; omega), hspj, hspj1,
                  haRawSpec, hbRawSpec,
                  ⟨fun h => absurd h (by simp), fun h => absurd (haSkipSpec.mpr h) (by simp [ha])⟩,
                  ⟨fun h => absurd h (by simp), fun h => absurd (hbSkipSpec.mpr h) (by simp [hb])⟩,
                  fun h => by dsimp only at h; omega, fun _ => ⟨rfl, rfl⟩⟩
              · exact heps ep hep' |> fun ⟨hs, he, hl, h1s, h2s, har, hbr, has, hbs, he2, he1⟩ =>
                  ⟨by omega, he, hl, h1s, h2s, har, hbr, has, hbs, he2, he1⟩
            · dsimp only
              rw [extractRepEpochsAux_step_exA thresh hist r j pEx hj2 ha hb]
              dsimp only
              have hspj2 : speakerAt? hist (j + 2) = some .alice := by
                have hfk := hfol (j + 1) (by omega)
                rw [hfk]; congr 1; dsimp only [alg1RepNext]
                rw [← halign (j + 1) (by omega) (by omega) 0 0,
                  nextStepRepAux_take_step_exA thresh hist (j + 1) j 0 0 pEx le_rfl (by omega)
                    ha hb]
                simp
              have hal3 : ∀ k, k < r → j + 3 ≤ k + 1 →
                  ∀ sA sB, (nextStepRepAux thresh (hist.take k) (j + 3) sA sB (some .alice)).1 =
                    (nextStepRepAux thresh (hist.take k) 1 0 0 none).1 := by
                intro k hk hjk sA sB
                have hk0 := halign k hk (by omega) 0 0
                have hsh := (nextStepRepAux_shift thresh (hist.take k)
                  ((hist.take k).length + 2) (j + 3) sA sB 0 1 (some .alice) (by omega)).1
                have hmatch := nextStepRepAux_take_step_exA thresh hist k j 0 0 pEx
                  (by omega) (by omega) ha hb
                have hneq3 : ¬ (k + 1 = j + 2) := by omega
                simp only [hneq3, ↓reduceIte] at hmatch
                rw [hsh, ← hk0, hmatch]
              have hsub := ih (d - 1) (by omega) r (j + 3) (some .alice) hr (by omega) (by omega) hal3
              rcases hsub with ⟨hsum, hbal, hskle, hremle, hrA1, hrB1, heps⟩
              have hcA : countPartyRange .alice hist r j =
                  2 + countPartyRange .alice hist r (j + 3) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 2 ≤ r), hspj, hspj1, hspj2]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 + 1 = j + 3 := by omega
                rw [hja]; omega
              have hcB : countPartyRange .bob hist r j =
                  1 + countPartyRange .bob hist r (j + 3) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 2 ≤ r), hspj, hspj1, hspj2]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 + 1 = j + 3 := by omega
                rw [hja]; omega
              refine ⟨by omega, by omega, by omega, hremle, hrA1, hrB1, ?_⟩
              intro ep hep
              rcases List.mem_cons.mp hep with rfl | hep'
              · refine ⟨le_rfl, hj2, Or.inr (by dsimp only; omega), hspj, hspj1, haRawSpec,
                  hbRawSpec,
                  ⟨fun h => absurd h (by simp), fun h => absurd (haSkipSpec.mpr h) (by simp [ha])⟩,
                  ⟨fun _ => hbSkipSpec.mp hb, fun _ => rfl⟩,
                  fun _ => ⟨by simp, hspj2, ⟨fun h => by simp at h, fun h => by simp at h⟩,
                    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩,
                  fun h => by dsimp only at h; omega⟩
              · exact heps ep hep' |> fun ⟨hs, he, hl, h1s, h2s, har, hbr, has, hbs, he2, he1⟩ =>
                  ⟨by omega, he, hl, h1s, h2s, har, hbr, has, hbs, he2, he1⟩
            · dsimp only
              rw [extractRepEpochsAux_step_exB thresh hist r j pEx hj2 ha hb]
              dsimp only
              have hspj2 : speakerAt? hist (j + 2) = some .bob := by
                have hfk := hfol (j + 1) (by omega)
                rw [hfk]; congr 1; dsimp only [alg1RepNext]
                rw [← halign (j + 1) (by omega) (by omega) 0 0,
                  nextStepRepAux_take_step_exB thresh hist (j + 1) j 0 0 pEx le_rfl (by omega)
                    ha hb]
                simp
              have hal3 : ∀ k, k < r → j + 3 ≤ k + 1 →
                  ∀ sA sB, (nextStepRepAux thresh (hist.take k) (j + 3) sA sB (some .bob)).1 =
                    (nextStepRepAux thresh (hist.take k) 1 0 0 none).1 := by
                intro k hk hjk sA sB
                have hk0 := halign k hk (by omega) 0 0
                have hsh := (nextStepRepAux_shift thresh (hist.take k)
                  ((hist.take k).length + 2) (j + 3) sA sB 1 0 (some .bob) (by omega)).1
                have hmatch := nextStepRepAux_take_step_exB thresh hist k j 0 0 pEx
                  (by omega) (by omega) ha hb
                have hneq3 : ¬ (k + 1 = j + 2) := by omega
                simp only [hneq3, ↓reduceIte] at hmatch
                rw [hsh, ← hk0, hmatch]
              have hsub := ih (d - 1) (by omega) r (j + 3) (some .bob) hr (by omega) (by omega) hal3
              rcases hsub with ⟨hsum, hbal, hskle, hremle, hrA1, hrB1, heps⟩
              have hcA : countPartyRange .alice hist r j =
                  1 + countPartyRange .alice hist r (j + 3) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 2 ≤ r), hspj, hspj1, hspj2]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 + 1 = j + 3 := by omega
                rw [hja]; omega
              have hcB : countPartyRange .bob hist r j =
                  2 + countPartyRange .bob hist r (j + 3) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 2 ≤ r), hspj, hspj1, hspj2]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 + 1 = j + 3 := by omega
                rw [hja]; omega
              refine ⟨by omega, by omega, by omega, hremle, hrA1, hrB1, ?_⟩
              intro ep hep
              rcases List.mem_cons.mp hep with rfl | hep'
              · refine ⟨le_rfl, hj2, Or.inr (by dsimp only; omega), hspj, hspj1, haRawSpec,
                  hbRawSpec,
                  ⟨fun _ => haSkipSpec.mp ha, fun _ => rfl⟩,
                  ⟨fun h => absurd h (by simp), fun h => absurd (hbSkipSpec.mpr h) (by simp [hb])⟩,
                  fun _ => ⟨by simp, hspj2, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩,
                    ⟨fun h => by simp at h, fun h => by simp at h⟩⟩,
                  fun h => by dsimp only at h; omega⟩
              · exact heps ep hep' |> fun ⟨hs, he, hl, h1s, h2s, har, hbr, has, hbs, he2, he1⟩ =>
                  ⟨by omega, he, hl, h1s, h2s, har, hbr, has, hbs, he2, he1⟩
            · dsimp only
              rw [extractRepEpochsAux_step_bothT thresh hist r j pEx hj2 ha hb]
              dsimp only
              have hal2 : ∀ k, k < r → j + 2 ≤ k + 1 →
                  ∀ sA sB, (nextStepRepAux thresh (hist.take k) (j + 2) sA sB none).1 =
                    (nextStepRepAux thresh (hist.take k) 1 0 0 none).1 := by
                intro k hk hjk sA sB
                have hk0 := halign k hk (by omega) 0 0
                have hsh := (nextStepRepAux_shift thresh (hist.take k)
                  ((hist.take k).length + 2) (j + 2) sA sB 1 1 none (by omega)).1
                have hmatch := nextStepRepAux_take_step_bothT thresh hist k j 0 0 pEx
                  (by omega) (by omega) ha hb
                rw [hsh, ← hk0, hmatch]
              have hsub := ih (d - 1) (by omega) r (j + 2) none hr (by omega) (by omega) hal2
              rcases hsub with ⟨hsum, hbal, hskle, hremle, hrA1, hrB1, heps⟩
              have hcA : countPartyRange .alice hist r j =
                  1 + countPartyRange .alice hist r (j + 2) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r), hspj, hspj1]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 = j + 2 := by omega
                rw [hja]; omega
              have hcB : countPartyRange .bob hist r j =
                  1 + countPartyRange .bob hist r (j + 2) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r), hspj, hspj1]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 = j + 2 := by omega
                rw [hja]; omega
              refine ⟨by omega, by omega, by omega, hremle, hrA1, hrB1, ?_⟩
              intro ep hep
              rcases List.mem_cons.mp hep with rfl | hep'
              · refine ⟨le_rfl, by dsimp only; omega, Or.inl (by dsimp only; omega), hspj, hspj1,
                  haRawSpec, hbRawSpec,
                  ⟨fun _ => haSkipSpec.mp ha, fun _ => rfl⟩,
                  ⟨fun _ => hbSkipSpec.mp hb, fun _ => rfl⟩,
                  fun h => by dsimp only at h; omega, fun _ => ⟨rfl, rfl⟩⟩
              · exact heps ep hep' |> fun ⟨hs, he, hl, h1s, h2s, har, hbr, has, hbs, he2, he1⟩ =>
                  ⟨by omega, he, hl, h1s, h2s, har, hbr, has, hbs, he2, he1⟩

private theorem countRepSkipA_add_exA_eq_skipB_add_exB :
    ∀ eps : List Alg1RepEpoch,
      countRepSkipA eps + countRepExtraA eps = countRepSkipB eps + countRepExtraB eps
  | [] => rfl
  | ep :: rest => by
      have ih := countRepSkipA_add_exA_eq_skipB_add_exB rest
      dsimp only [countRepSkipA, countRepExtraA, countRepSkipB, countRepExtraB,
        List.countP_cons] at ih ⊢
      cases hA : ep.aSkipped <;> cases hB : ep.bSkipped <;> simp [hA, hB] at ⊢ <;> omega

/-- Exact round-count and epoch-partition summary at arbitrary starting state `(j0, p0)` for
`extractRepEpochsAux thresh hist r j0 p0`. -/
theorem extractRepEpochsAux_partition_from {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsRepNext thresh hist) (d r j0 : Nat) (p0 : Option Party)
    (hr : r ≤ hist.length) (hbd : r + 1 - j0 ≤ d) (hj0 : 1 ≤ j0) (hjr : j0 ≤ r + 1)
    (halign : ∀ k, k < r → j0 ≤ k + 1 → ∀ sA sB,
      (nextStepRepAux thresh (hist.take k) j0 sA sB p0).1 =
        (nextStepRepAux thresh (hist.take k) 1 0 0 none).1) :
    let res := extractRepEpochsAux thresh hist r j0 p0
    let eps := res.1
    eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) ∧
    eps.length = countRepBoth eps + countRepExtraA eps + countRepExtraB eps ∧
    res.2.1 = countRepSkipA eps ∧
    res.2.2.1 = countRepSkipB eps ∧
    countPartyRange .alice hist r j0 = eps.length + countRepExtraA eps + res.2.2.2.1 ∧
    countPartyRange .bob hist r j0 = eps.length + countRepExtraB eps + res.2.2.2.2.1 ∧
    2 * countRepBoth eps + 3 * countRepExtraA eps + 3 * countRepExtraB eps +
      (res.2.2.2.1 + res.2.2.2.2.1) = r + 1 - j0 ∧
    res.2.2.2.2.1 ≤ res.2.2.2.1 ∧ res.2.2.2.1 ≤ 1 ∧ res.2.2.2.2.1 ≤ 1 ∧
    RepEpochTiling j0 p0 eps (r + 1 - res.2.2.2.1 - res.2.2.2.2.1) res.2.2.2.2.2 ∧
    (∀ ep ∈ eps, j0 ≤ ep.startRound ∧ ep.endRound ≤ r ∧
      (ep.endRound - ep.startRound = 1 ∨ ep.endRound - ep.startRound = 2) ∧
      speakerAt? hist ep.startRound = some .alice ∧
      speakerAt? hist (ep.startRound + 1) = some .bob ∧
      (ep.aRaw = true ↔ (parseChain .alice hist (ep.startRound + 1)).length ≤ thresh) ∧
      (ep.bRaw = true ↔ (parseChain .bob hist (ep.startRound + 1)).length ≤ thresh) ∧
      (ep.aSkipped = true ↔
        ep.aRaw = true ∨ (ep.prevEx = some .alice ∧
          (parseChain .alice hist (ep.startRound - 1)).length ≤ thresh)) ∧
      (ep.bSkipped = true ↔
        ep.bRaw = true ∨ (ep.prevEx = some .bob ∧
          (parseChain .bob hist (ep.startRound - 1)).length ≤ thresh)) ∧
      (ep.endRound = ep.startRound + 2 →
        ep.aSkipped ≠ ep.bSkipped ∧ speakerAt? hist ep.endRound = ep.extraSpeaker ∧
        (ep.extraSpeaker = some .bob ↔ ep.aSkipped = true ∧ ep.bSkipped = false) ∧
        (ep.extraSpeaker = some .alice ↔ ep.bSkipped = true ∧ ep.aSkipped = false)) ∧
      (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none)) := by
  have hst := extractRepEpochsAux_struct thresh hist d r j0 p0 hbd hj0
  have hex := extractRepEpochsAux_exact thresh hist hfol d r j0 p0 hr hbd hj0 halign
  rcases hst with ⟨hl, hsA, hsB, htot, _, hpw, htil⟩
  rcases hex with ⟨hsum, hbal, _, hremle, hrA1, hrB1, heps⟩
  have hsk := countRepSkipA_add_exA_eq_skipB_add_exB
    (extractRepEpochsAux thresh hist r j0 p0).1
  refine ⟨hpw, hl, hsA, hsB, by omega, by omega, by omega, hremle, hrA1, hrB1, htil hjr, heps⟩

/-- Exact prefix split relating `extractRepEpochsAux thresh hist r1 j0 p0` (`r1 ≤ r2`) to
`extractRepEpochsAux thresh hist r2 j0 p0`: all completed epochs up to `r1` appear identically at the
front of the `r2` decomposition, followed by the suffix starting at `(r1 + 1 - remA - remB, pTail)`. -/
theorem extractRepEpochsAux_prefix_append {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ d (r1 r2 j0 : Nat) (p0 : Option Party),
      r1 ≤ r2 → r1 + 1 - j0 ≤ d → j0 ≤ r1 + 1 →
      let pfx := extractRepEpochsAux thresh hist r1 j0 p0
      let suf := extractRepEpochsAux thresh hist r2 (r1 + 1 - pfx.2.2.2.1 - pfx.2.2.2.2.1)
        pfx.2.2.2.2.2
      let allRes := extractRepEpochsAux thresh hist r2 j0 p0
      allRes.1 = pfx.1 ++ suf.1 ∧
      allRes.2.1 = pfx.2.1 + suf.2.1 ∧
      allRes.2.2.1 = pfx.2.2.1 + suf.2.2.1 ∧
      allRes.2.2.2 = suf.2.2.2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro r1 r2 j0 p0 h12 hbd hj0
      by_cases hdone1 : r1 < j0
      · have hjeq : j0 = r1 + 1 := by omega
        subst hjeq
        dsimp only
        rw [extractRepEpochsAux_lt thresh hist r1 (r1 + 1) p0 hdone1]
        simp [Nat.sub_zero]
      · by_cases h1 : r1 = j0
        · subst h1
          dsimp only
          rw [extractRepEpochsAux_eq thresh hist r1 r1 p0 rfl]
          have hsub : r1 + 1 - 1 - 0 = r1 := by omega
          simp [hsub]
        · by_cases h2 : r1 = j0 + 1
          · subst h2
            dsimp only
            rw [extractRepEpochsAux_eq1 thresh hist (j0 + 1) j0 p0 rfl]
            have hsub : (j0 + 1) + 1 - 1 - 1 = j0 := by omega
            simp [hsub]
          · have hj2 : j0 + 2 ≤ r1 := by omega
            have hj2' : j0 + 2 ≤ r2 := by omega
            set bRaw := decide ((parseChain .bob hist (j0 + 1)).length ≤ thresh)
            set aRaw := decide ((parseChain .alice hist (j0 + 1)).length ≤ thresh)
            set bSkip := bRaw || (p0 == some .bob &&
              decide ((parseChain .bob hist (j0 - 1)).length ≤ thresh))
            set aSkip := aRaw || (p0 == some .alice &&
              decide ((parseChain .alice hist (j0 - 1)).length ≤ thresh))
            cases ha : aSkip <;> cases hb : bSkip
            · dsimp only
              rw [extractRepEpochsAux_step_bothF thresh hist r2 j0 p0 hj2' ha hb,
                extractRepEpochsAux_step_bothF thresh hist r1 j0 p0 hj2 ha hb]
              have hsub := ih (d - 1) (by omega) r1 r2 (j0 + 2) none h12 (by omega) (by omega)
              rcases hsub with ⟨hs1, hs2, hs3, hs4⟩
              dsimp only at hs1 hs2 hs3 hs4 ⊢
              rw [hs1, hs2, hs3, hs4]
              exact ⟨rfl, rfl, rfl, rfl⟩
            · dsimp only
              rw [extractRepEpochsAux_step_exA thresh hist r2 j0 p0 hj2' ha hb,
                extractRepEpochsAux_step_exA thresh hist r1 j0 p0 hj2 ha hb]
              have hsub := ih (d - 1) (by omega) r1 r2 (j0 + 3) (some .alice) h12
                (by omega) (by omega)
              rcases hsub with ⟨hs1, hs2, hs3, hs4⟩
              dsimp only at hs1 hs2 hs3 hs4 ⊢
              rw [hs1, hs2, hs3, hs4]
              exact ⟨rfl, by omega, by omega, rfl⟩
            · dsimp only
              rw [extractRepEpochsAux_step_exB thresh hist r2 j0 p0 hj2' ha hb,
                extractRepEpochsAux_step_exB thresh hist r1 j0 p0 hj2 ha hb]
              have hsub := ih (d - 1) (by omega) r1 r2 (j0 + 3) (some .bob) h12
                (by omega) (by omega)
              rcases hsub with ⟨hs1, hs2, hs3, hs4⟩
              dsimp only at hs1 hs2 hs3 hs4 ⊢
              rw [hs1, hs2, hs3, hs4]
              exact ⟨rfl, by omega, by omega, rfl⟩
            · dsimp only
              rw [extractRepEpochsAux_step_bothT thresh hist r2 j0 p0 hj2' ha hb,
                extractRepEpochsAux_step_bothT thresh hist r1 j0 p0 hj2 ha hb]
              have hsub := ih (d - 1) (by omega) r1 r2 (j0 + 2) none h12 (by omega) (by omega)
              rcases hsub with ⟨hs1, hs2, hs3, hs4⟩
              dsimp only at hs1 hs2 hs3 hs4 ⊢
              rw [hs1, hs2, hs3, hs4]
              exact ⟨rfl, by omega, by omega, rfl⟩

private theorem parseChain_length_le_countParty_rep {n : Nat} (who : Party)
    (hist : List (Alg1Entry n)) {limit : Nat} (hlim : limit ≤ hist.length) :
    (parseChain who hist limit).length ≤ countParty who (hist.take limit) := by
  have hsub := parseFrom_subset_le who hist (prevSameParty hist who limit)
  have hpw := parseFrom_strictly_decreasing who hist (prevSameParty hist who limit)
  have hp := prevSameParty_lt hist who limit
  have hlen := pairwise_gt_length_le_countPredUp limit
    (fun q => decide (speakerAt? hist q = some who)) (parseChain who hist limit) hpw
    (fun q hq => by
      rcases hsub q hq with ⟨h1, h2, _, h4⟩
      exact ⟨h1, Nat.le_trans h2 hp, by simp [h4]⟩)
  rw [countPredUp_speaker_eq_countParty who hist limit hlim] at hlen
  exact hlen

private theorem alg1Rep_prefix_2m_ind {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsRepNext m hist) (hm : 2 * m ≤ hist.length) :
    ∀ t ≤ m,
      (∀ q, 0 < q → q ≤ 2 * t →
        speakerAt? hist q = some (if q % 2 = 1 then .alice else .bob)) ∧
      (∀ i sA sB, 2 * t ≤ i → i ≤ hist.length →
        nextStepRepAux m (hist.take i) 1 sA sB none =
          nextStepRepAux m (hist.take i) (2 * t + 1) (sA + t) (sB + t) none) := by
  intro t ht
  induction t with
  | zero =>
      refine ⟨fun q h1 h2 => by omega, fun i sA sB _ _ => ?_⟩
      simp
  | succ t' ih =>
      rcases ih (by omega) with ⟨halt, hnxt⟩
      have ht_le : 2 * t' + 2 ≤ hist.length := by omega
      have hsp1 : speakerAt? hist (2 * t' + 1) = some .alice := by
        have hfk := hfol (2 * t') (by omega)
        rw [hfk]
        congr 1
        dsimp only [alg1RepNext]
        rw [hnxt (2 * t') 0 0 le_rfl (by omega),
          nextStepRepAux_take_match m hist 2 (2 * t') (2 * t' + 1) (0 + t') (0 + t') none
            (by omega) (by omega)]
        simp
      have hsp2 : speakerAt? hist (2 * t' + 2) = some .bob := by
        have hfk := hfol (2 * t' + 1) (by omega)
        rw [hfk]
        congr 1
        dsimp only [alg1RepNext]
        rw [hnxt (2 * t' + 1) 0 0 (by omega) (by omega),
          nextStepRepAux_take_match m hist 2 (2 * t' + 1) (2 * t' + 1) (0 + t') (0 + t') none
            (by omega) (by omega)]
        simp
      have halt' : ∀ q, 0 < q → q ≤ 2 * (t' + 1) →
          speakerAt? hist q = some (if q % 2 = 1 then .alice else .bob) := by
        intro q hq1 hq2
        by_cases hq2t : q ≤ 2 * t'
        · exact halt q hq1 hq2t
        · by_cases hq1' : q = 2 * t' + 1
          · subst hq1'
            have hm1 : (2 * t' + 1) % 2 = 1 := by omega
            simp only [hm1, ↓reduceIte, hsp1]
          · have hq2' : q = 2 * t' + 2 := by omega
            subst hq2'
            have hm2 : ¬ (2 * t' + 2) % 2 = 1 := by omega
            simp only [hm2, ↓reduceIte, hsp2]
      have hcntA : countParty .alice (hist.take (2 * t' + 2)) = t' + 1 := by
        rw [← countPredUp_speaker_eq_countParty .alice hist (2 * t' + 2) ht_le]
        have hcongr : countPredUp (fun q => decide (speakerAt? hist q = some .alice)) (2 * t' + 2) =
            countPredUp (fun q => decide (q % 2 = 1)) (2 * t' + 2) := by
          apply countPredUp_congr
          intro q h1 h2
          rw [halt' q h1 h2]
          by_cases hq : q % 2 = 1 <;> simp [hq]
        rw [hcongr]
        have hcount_odd : ∀ k : Nat, countPredUp (fun q => decide (q % 2 = 1)) (2 * k) = k := by
          intro k
          induction k with
          | zero => rfl
          | succ k' ihk =>
              have h2k : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
              rw [h2k, countPredUp, countPredUp, ihk]
              have h1 : (2 * k' + 1) % 2 = 1 := by omega
              have h2 : ¬ (2 * k' + 2) % 2 = 1 := by omega
              simp [h1, h2]
        exact hcount_odd (t' + 1)
      have hcntB : countParty .bob (hist.take (2 * t' + 2)) = t' + 1 := by
        have hsum := countParty_sum (hist.take (2 * t' + 2))
        have hlt : (hist.take (2 * t' + 2)).length = 2 * t' + 2 := List.length_take_of_le ht_le
        omega
      have haSkip : (parseChain .alice hist (2 * t' + 2)).length ≤ m := by
        exact le_trans (parseChain_length_le_countParty_rep .alice hist ht_le) (by omega)
      have hbSkip : (parseChain .bob hist (2 * t' + 2)).length ≤ m := by
        exact le_trans (parseChain_length_le_countParty_rep .bob hist ht_le) (by omega)
      refine ⟨halt', fun i sA sB hi2 hi_le => ?_⟩
      rw [hnxt i sA sB (by omega) hi_le]
      rw [nextStepRepAux_take_match m hist (i + 2) i (2 * t' + 1) (sA + t') (sB + t') none
        hi_le (by omega)]
      have hc1 : ¬ i + 1 ≤ 2 * t' + 1 := by omega
      have hc2 : ¬ i + 1 = (2 * t' + 1) + 1 := by omega
      have h21 : (2 * t' + 1) + 1 = 2 * t' + 2 := by omega
      have h22 : (2 * t' + 1) + 2 = 2 * (t' + 1) + 1 := by omega
      simp only [hc1, hc2, ↓reduceIte]
      rw [h21]
      have haT : decide ((parseChain .alice hist (2 * t' + 2)).length ≤ m) = true :=
        decide_eq_true haSkip
      have hbT : decide ((parseChain .bob hist (2 * t' + 2)).length ≤ m) = true :=
        decide_eq_true hbSkip
      simp only [haT, hbT, Bool.or_true, Bool.true_or, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, h22]
      have haddA : sA + t' + 1 = sA + (t' + 1) := by omega
      have haddB : sB + t' + 1 = sB + (t' + 1) := by omega
      rw [haddA, haddB]

/-- **`Lemma 4.6` (`BEGY '19`, Repaired `Next'`):** Under `HistFollowsRepNext m hist` with
`2 * m ≤ hist.length`, the first `2 * m` rounds strictly alternate between `.alice` and `.bob`,
giving `alg1RepSkipCounts m (hist.take (2 * m)) = (m, m)` and splitting
`extractRepEpochsAux m hist r 1 none` into `m` prefix `both`-skipped epochs followed by
`extractRepEpochsAux m hist r (2 * m + 1) none`, with step-alignment at `(2 * m + 1, none)`. -/
theorem begy_lemma_4_6_rep_prefix {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsRepNext m hist) (hm : 2 * m ≤ hist.length) :
    (∀ q, 0 < q → q ≤ 2 * m →
      speakerAt? hist q = some (if q % 2 = 1 then .alice else .bob)) ∧
    countParty .alice (hist.take (2 * m)) = m ∧
    countParty .bob (hist.take (2 * m)) = m ∧
    alg1RepSkipCounts m (hist.take (2 * m)) = (m, m) ∧
    (∀ k, k < hist.length → 2 * m + 1 ≤ k + 1 → ∀ sA sB,
      (nextStepRepAux m (hist.take k) (2 * m + 1) sA sB none).1 =
        (nextStepRepAux m (hist.take k) 1 0 0 none).1) ∧
    (∀ r, 2 * m < r → r ≤ hist.length →
      let pfx := extractRepEpochsAux m hist r 1 none
      let suf := extractRepEpochsAux m hist r (2 * m + 1) none
      ∃ eps1 : List Alg1RepEpoch,
        eps1.length = m ∧
        (∀ ep ∈ eps1, 1 ≤ ep.startRound ∧ ep.endRound ≤ 2 * m ∧
          ep.endRound = ep.startRound + 1 ∧ ep.aSkipped = true ∧ ep.bSkipped = true ∧
          ep.extraSpeaker = none) ∧
        pfx.1 = eps1 ++ suf.1 ∧
        pfx.2.1 = m + suf.2.1 ∧
        pfx.2.2.1 = m + suf.2.2.1 ∧
        pfx.2.2.2 = suf.2.2.2) := by
  have hind := alg1Rep_prefix_2m_ind m hist hfol hm m le_rfl
  rcases hind with ⟨halt, hnxt⟩
  have hcA : countParty .alice (hist.take (2 * m)) = m := by
    rw [← countPredUp_speaker_eq_countParty .alice hist (2 * m) hm]
    have hcg : countPredUp (fun q => decide (speakerAt? hist q = some .alice)) (2 * m) =
        countPredUp (fun q => decide (q % 2 = 1)) (2 * m) := by
      apply countPredUp_congr
      intro q h1 h2
      rw [halt q h1 h2]
      by_cases hq : q % 2 = 1 <;> simp [hq]
    rw [hcg]
    have hcount_odd : ∀ k : Nat, countPredUp (fun q => decide (q % 2 = 1)) (2 * k) = k := by
      intro k
      induction k with
      | zero => rfl
      | succ k' ihk =>
          have h2k : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
          rw [h2k, countPredUp, countPredUp, ihk]
          have h1 : (2 * k' + 1) % 2 = 1 := by omega
          have h2 : ¬ (2 * k' + 2) % 2 = 1 := by omega
          simp [h1, h2]
    exact hcount_odd m
  have hcB : countParty .bob (hist.take (2 * m)) = m := by
    have hsum := countParty_sum (hist.take (2 * m))
    have hlen : (hist.take (2 * m)).length = 2 * m := List.length_take_of_le hm
    omega
  have hsk : alg1RepSkipCounts m (hist.take (2 * m)) = (m, m) := by
    dsimp only [alg1RepSkipCounts]
    rw [hnxt (2 * m) 0 0 le_rfl hm, nextStepRepAux]
    have hlen : (hist.take (2 * m)).length = 2 * m := List.length_take_of_le hm
    have hc : (hist.take (2 * m)).length + 1 ≤ 2 * m + 1 := by omega
    simp only [hc, ↓reduceDIte, Nat.zero_add]
  have halign2m : ∀ k, k < hist.length → 2 * m + 1 ≤ k + 1 → ∀ sA sB,
      (nextStepRepAux m (hist.take k) (2 * m + 1) sA sB none).1 =
        (nextStepRepAux m (hist.take k) 1 0 0 none).1 := by
    intro k hk hjk sA sB
    have h0 := hnxt k 0 0 (by omega) (by omega)
    have hsh := (nextStepRepAux_shift m (hist.take k) ((hist.take k).length + 2) (2 * m + 1)
      sA sB (0 + m) (0 + m) none (by omega)).1
    rw [hsh, ← h0]
  have hsplit : ∀ t ≤ m, ∀ r, 2 * t < r → r ≤ hist.length →
      let pfx := extractRepEpochsAux m hist r 1 none
      let suf := extractRepEpochsAux m hist r (2 * t + 1) none
      ∃ eps1 : List Alg1RepEpoch,
        eps1.length = t ∧
        (∀ ep ∈ eps1, 1 ≤ ep.startRound ∧ ep.endRound ≤ 2 * t ∧
          ep.endRound = ep.startRound + 1 ∧ ep.aSkipped = true ∧ ep.bSkipped = true ∧
          ep.extraSpeaker = none) ∧
        pfx.1 = eps1 ++ suf.1 ∧
        pfx.2.1 = t + suf.2.1 ∧
        pfx.2.2.1 = t + suf.2.2.1 ∧
        pfx.2.2.2 = suf.2.2.2 := by
    intro t ht
    induction t with
    | zero =>
        intro r _ _
        have h20 : 2 * 0 + 1 = 1 := rfl
        refine ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, ?_, ?_, ?_, ?_⟩ <;>
          simp only [h20, List.nil_append, Nat.zero_add, Nat.mul_zero]
    | succ t' ih =>
        intro r hr hrl
        rcases ih (by omega) r (by omega) hrl with
          ⟨eps1, hl1, hm1, heq1, hsA1, hsB1, hrem1⟩
        have ht2_le : 2 * t' + 2 ≤ hist.length := by omega
        have hcntA_sub : countParty .alice (hist.take (2 * t' + 2)) = t' + 1 := by
          rw [← countPredUp_speaker_eq_countParty .alice hist (2 * t' + 2) ht2_le]
          have hcg : countPredUp (fun q => decide (speakerAt? hist q = some .alice)) (2 * t' + 2) =
              countPredUp (fun q => decide (q % 2 = 1)) (2 * t' + 2) := by
            apply countPredUp_congr
            intro q h1 h2
            rw [halt q h1 (by omega)]
            by_cases hq : q % 2 = 1 <;> simp [hq]
          rw [hcg]
          have hcount_odd : ∀ k : Nat, countPredUp (fun q => decide (q % 2 = 1)) (2 * k) = k := by
            intro k
            induction k with
            | zero => rfl
            | succ k' ihk =>
                have h2k : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
                rw [h2k, countPredUp, countPredUp, ihk]
                have h1 : (2 * k' + 1) % 2 = 1 := by omega
                have h2 : ¬ (2 * k' + 2) % 2 = 1 := by omega
                simp [h1, h2]
          exact hcount_odd (t' + 1)
        have hcntB_sub : countParty .bob (hist.take (2 * t' + 2)) = t' + 1 := by
          have hsum := countParty_sum (hist.take (2 * t' + 2))
          have hlen : (hist.take (2 * t' + 2)).length = 2 * t' + 2 := List.length_take_of_le ht2_le
          omega
        have haT : decide ((parseChain .alice hist (2 * t' + 2)).length ≤ m) = true :=
          decide_eq_true (le_trans (parseChain_length_le_countParty_rep .alice hist ht2_le) (by omega))
        have hbT : decide ((parseChain .bob hist (2 * t' + 2)).length ≤ m) = true :=
          decide_eq_true (le_trans (parseChain_length_le_countParty_rep .bob hist ht2_le) (by omega))
        have hstep : extractRepEpochsAux m hist r (2 * t' + 1) none =
            (⟨2 * t' + 1, 2 * t' + 2, true, true, true, true, none, none⟩ ::
                (extractRepEpochsAux m hist r (2 * (t' + 1) + 1) none).1,
              1 + (extractRepEpochsAux m hist r (2 * (t' + 1) + 1) none).2.1,
              1 + (extractRepEpochsAux m hist r (2 * (t' + 1) + 1) none).2.2.1,
              (extractRepEpochsAux m hist r (2 * (t' + 1) + 1) none).2.2.2) := by
          conv_lhs => rw [extractRepEpochsAux]
          have hrlt : ¬ r < 2 * t' + 1 := by omega
          have hreq : ¬ r = 2 * t' + 1 := by omega
          have hr1 : ¬ r = (2 * t' + 1) + 1 := by omega
          have h21 : (2 * t' + 1) + 1 = 2 * t' + 2 := by omega
          have h22 : (2 * t' + 1) + 2 = 2 * (t' + 1) + 1 := by omega
          simp only [hrlt, hreq, ↓reduceIte]
          rw [h21]
          simp only [haT, hbT, Bool.or_true, Bool.true_or, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, hr1, h22]
        refine ⟨eps1 ++ [⟨2 * t' + 1, 2 * t' + 2, true, true, true, true, none, none⟩],
          by simp [hl1], fun ep hep => ?_, ?_, ?_, ?_, ?_⟩
        · rcases List.mem_append.mp hep with hp | hp
          · rcases hm1 ep hp with ⟨h1, h2, h3, h4, h5, h6⟩
            exact ⟨h1, by omega, h3, h4, h5, h6⟩
          · rcases List.mem_singleton.mp hp with rfl
            dsimp only
            exact ⟨by omega, by omega, rfl, rfl, rfl, rfl⟩
        · rw [heq1, hstep]
          simp [List.append_assoc]
        · rw [hsA1, hstep]; dsimp only; omega
        · rw [hsB1, hstep]; dsimp only; omega
        · rw [hrem1, hstep]
  exact ⟨halt, hcA, hcB, hsk, halign2m, fun r hr1 hr2 => hsplit m le_rfl r hr1 hr2⟩

end PNP.BEGY19RepairedNextEpochsCore
