/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19BlockchainFeedbackCodingCore
import PNP.BEGY19RepairedNextClosure

/-!
# Blockchain Feedback Coding Resilience Theorem (`1/5 - ε`) & Efficiency (BEGY '19 §4)

This module completes the formalization of Section 4 of Mark Braverman, Klim Efremenko, Ran Gelles,
and Michael A. Yitayew, *Optimal Short-Circuit Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137,
pp. 10:1–10:22, `https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`):

1. **Computable Fuel Evaluators & Finite Refutation Witnesses (`[BEGY-E5]`, `[BEGY-E5b]`,
   `Claim 4.4`):**
   - `parseFromFuel`, `parseChainFuel`, `nextStepFuel`, and fast boolean trace evaluators mirror
     `parseFrom`, `parseChain`, `nextStepAux`, and `partyTraceAux` while reducing under `decide`.
   - `begy_claim_4_4_naive_counterexample`: concrete `n = 20, m = 4, A = 1, B = 2` execution of
     `Algorithm 1` (`HistFollowsNext 4 hist`) where naive `Claim 4.4` (`Skip_B ≥ m + w_B`) fails.
   - `begy_e5_n50_eq5_counterexample`: concrete `n = 50, m = 10, L = 2` witness refuting published
     `Eq. (5)` (`16 > 15`).
   - `begy_e5b_2_over_11_counterexample`: concrete `n = 110, m = 22, L = 2` execution of
     unmodified `alg1Next` (`HistFollowsNext 22`) with `cA = 20, cB = 20` (`2/11 < 1/5` of `n`)
     where both `|T(min u0 v0)| = 1 < 2` and `sharedDecode` fail.
2. **Repaired `Claim 4.4` & Full Resilience `Theorem 4.7`:**
   - `begy_claim_4_4_repaired`: exact `[1..2m]` skip counts `(m, m)`, global monotonicity
     `m ≤ SkipCntA, SkipCntB`, repaired `[BEGY-E1]` `Remark 2` bounds, and skip-corruption
     balance for repaired `alg1RepNext`.
   - `begy_theorem_4_7`: unconditional correctness `sharedDecode π₀ x y hist = (π₀.run x y,
     π₀.run x y)` under `HistFollowsRepNext m hist`, `hist.length = 5 * m ≤ n`, and per-party
     corruptions `+ π₀.len ≤ m` (plus `max π₀.len 1` corollary `begy_theorem_4_7_eps`).
3. **Interactive Protocol Compilation (`Proposition 4.9`):**
   - Compiles repaired `Algorithm 1` into `alg1ToFeedbackProto π₀ m` of depth `5 * m`, proving exact
     trace correspondence and `(m - max π₀.len 1)` resilience (`begy_proposition_4_9`,
     `begy_proposition_4_9_rel`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19BlockchainFeedbackTheorem

open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore
open PNP.BEGY19RepairedNextEpochsCore
open PNP.BEGY19RepairedNextEpochs
open PNP.BEGY19RepairedNextClosureCore
open PNP.BEGY19RepairedNextClosure

/-! ## Section 1: Fuel Evaluators & Kernel-Checked Counterexamples (`Claim 4.4`, `[BEGY-E5]`) -/

/-- Structural fuel mirror of `parseFrom` for `decide`-reducible finite witnesses. -/
def parseFromFuel {n : Nat} (sender : Party) (hist : List (Alg1Entry n)) :
    Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, cur =>
      if 0 < cur ∧ cur ≤ hist.length then
        match speakerAt? hist cur, msgAt? hist cur with
        | some sp, some m =>
            if sp = sender then
              match m with
              | .erased => []
              | .valid link _ =>
                  if link.val < cur then cur :: parseFromFuel sender hist fuel link.val
                  else [cur]
            else []
        | _, _ => []
      else []

/-- Exact equivalence between `parseFrom` and fuel-bounded `parseFromFuel`. -/
theorem parseFrom_eq_parseFromFuel {n : Nat} (sender : Party) (hist : List (Alg1Entry n)) :
    ∀ fuel cur : Nat, cur ≤ fuel →
      parseFrom sender hist cur = parseFromFuel sender hist fuel cur
  | 0, cur, hcur => by
      have hc0 : cur = 0 := by omega
      subst hc0
      rw [parseFrom]
      simp [parseFromFuel]
  | fuel + 1, cur, hcur => by
      rw [parseFrom]
      dsimp only [parseFromFuel]
      by_cases hc : 0 < cur ∧ cur ≤ hist.length
      · simp only [hc, and_self, ↓reduceIte]
        cases hs : speakerAt? hist cur with
        | none => rfl
        | some sp =>
            cases hm : msgAt? hist cur with
            | none => rfl
            | some m =>
                dsimp only
                by_cases hsp : sp = sender
                · simp only [hsp, ↓reduceIte]
                  cases m with
                  | erased => rfl
                  | valid link _ =>
                      dsimp only
                      by_cases hlt : link.val < cur
                      · simp only [hlt, ↓reduceIte]
                        congr 1
                        exact parseFrom_eq_parseFromFuel sender hist fuel link.val (by omega)
                      · simp only [hlt, ↓reduceIte]
                · simp only [hsp, ↓reduceIte]
      · simp only [hc, ↓reduceIte]

/-- Structural fuel mirror of `parseChain`. -/
def parseChainFuel {n : Nat} (sender : Party) (hist : List (Alg1Entry n)) (limit : Nat) :
    List Nat :=
  parseFromFuel sender hist (hist.length + 1) (prevSameParty hist sender limit)

/-- Exact equivalence between `parseChain` and fuel-bounded `parseChainFuel`. -/
theorem parseChain_eq_parseChainFuel {n : Nat} (sender : Party) (hist : List (Alg1Entry n))
    (limit : Nat) (hlim : limit ≤ hist.length) :
    parseChain sender hist limit = parseChainFuel sender hist limit := by
  dsimp only [parseChain, parseChainFuel]
  have hp := prevSameParty_lt hist sender limit
  exact parseFrom_eq_parseFromFuel sender hist (hist.length + 1) _ (by omega)

/-- Structural fuel mirror of `nextStepAux` for `decide`-reducible finite witnesses. -/
def nextStepFuel {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    Nat → Nat → Nat → Nat → Party × Nat × Nat
  | 0, _, skipA, skipB => (.alice, skipA, skipB)
  | fuel + 1, j, skipA, skipB =>
      let i := hist.length + 1
      if i ≤ j then (.alice, skipA, skipB)
      else if i = j + 1 then (.bob, skipA, skipB)
      else
        let bSkip := decide ((parseChainFuel .bob hist (j + 1)).length ≤ thresh)
        let aSkip := decide ((parseChainFuel .alice hist (j + 1)).length ≤ thresh)
        let skipB' := if bSkip then skipB + 1 else skipB
        let skipA' := if aSkip then skipA + 1 else skipA
        if aSkip && !bSkip then
          if i = j + 2 then (.bob, skipA', skipB')
          else nextStepFuel thresh hist fuel (j + 3) skipA' skipB'
        else if bSkip && !aSkip then
          if i = j + 2 then (.alice, skipA', skipB')
          else nextStepFuel thresh hist fuel (j + 3) skipA' skipB'
        else
          nextStepFuel thresh hist fuel (j + 2) skipA' skipB'

/-- Exact equivalence between `nextStepAux` and fuel-bounded `nextStepFuel`. -/
theorem nextStepAux_eq_nextStepFuel {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ fuel j skipA skipB : Nat, 1 ≤ j → hist.length + 2 - j ≤ fuel →
      nextStepAux thresh hist j skipA skipB = nextStepFuel thresh hist fuel j skipA skipB
  | 0, j, sA, sB, hj1, hbd => by
      rw [nextStepAux]
      have hj : hist.length + 1 ≤ j := by omega
      simp [hj, nextStepFuel]
  | fuel + 1, j, sA, sB, hj1, hbd => by
      rw [nextStepAux]
      dsimp only [nextStepFuel]
      by_cases hj : hist.length + 1 ≤ j
      · simp [hj, nextStepFuel]
      · by_cases hj1' : hist.length + 1 = j + 1
        · have hjj : ¬ j + 1 ≤ j := Nat.not_succ_le_self j
          have hkj : hist.length = j := by omega
          subst hkj
          simp only [hjj, ↓reduceDIte, ↓reduceIte]
        · have hj2 : j + 1 ≤ hist.length := by omega
          simp only [hj, hj1', ↓reduceDIte, ↓reduceIte]
          rw [parseChain_eq_parseChainFuel .bob hist (j + 1) hj2,
            parseChain_eq_parseChainFuel .alice hist (j + 1) hj2]
          by_cases hA : decide ((parseChainFuel .alice hist (j + 1)).length ≤ thresh) = true <;>
            by_cases hB : decide ((parseChainFuel .bob hist (j + 1)).length ≤ thresh) = true
          · simp only [hA, hB, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact nextStepAux_eq_nextStepFuel thresh hist fuel (j + 2) _ _ (by omega) (by omega)
          · have hbF : decide ((parseChainFuel .bob hist (j + 1)).length ≤ thresh) = false :=
              Bool.eq_false_of_not_eq_true hB
            simp only [hA, hbF, Bool.not_false, Bool.and_true, ↓reduceIte]
            by_cases h2 : hist.length + 1 = j + 2
            · simp [h2]
            · simp only [h2, ↓reduceIte]
              exact nextStepAux_eq_nextStepFuel thresh hist fuel (j + 3) _ _ (by omega) (by omega)
          · have haF : decide ((parseChainFuel .alice hist (j + 1)).length ≤ thresh) = false :=
              Bool.eq_false_of_not_eq_true hA
            simp only [haF, hB, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : hist.length + 1 = j + 2
            · simp [h2]
            · simp only [h2, ↓reduceIte]
              exact nextStepAux_eq_nextStepFuel thresh hist fuel (j + 3) _ _ (by omega) (by omega)
          · have haF : decide ((parseChainFuel .alice hist (j + 1)).length ≤ thresh) = false :=
              Bool.eq_false_of_not_eq_true hA
            have hbF : decide ((parseChainFuel .bob hist (j + 1)).length ≤ thresh) = false :=
              Bool.eq_false_of_not_eq_true hB
            simp only [haF, hbF, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact nextStepAux_eq_nextStepFuel thresh hist fuel (j + 2) _ _ (by omega) (by omega)

/-- Structural fuel mirror of `alg1Next`. -/
def alg1NextFuel {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Party :=
  (nextStepFuel thresh hist (hist.length + 2) 1 0 0).1

/-- Structural fuel mirror of `alg1SkipCounts`. -/
def alg1SkipCountsFuel {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Nat × Nat :=
  let res := nextStepFuel thresh hist (hist.length + 2) 1 0 0
  (res.2.1, res.2.2)

/-- Exact equivalence between `alg1Next` and fuel-bounded `alg1NextFuel`. -/
theorem alg1Next_eq_fuel {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    alg1Next thresh hist = alg1NextFuel thresh hist := by
  dsimp only [alg1Next, alg1NextFuel]
  rw [nextStepAux_eq_nextStepFuel thresh hist (hist.length + 2) 1 0 0 le_rfl (by omega)]

/-- Exact equivalence between `alg1SkipCounts` and fuel-bounded `alg1SkipCountsFuel`. -/
theorem alg1SkipCounts_eq_fuel {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    alg1SkipCounts thresh hist = alg1SkipCountsFuel thresh hist := by
  dsimp only [alg1SkipCounts, alg1SkipCountsFuel]
  rw [nextStepAux_eq_nextStepFuel thresh hist (hist.length + 2) 1 0 0 le_rfl (by omega)]

/-- Structural fuel mirror of `partyExpectedMsg` using `parseChainFuel`. -/
def partyExpectedMsgFuel {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (who : Party)
    (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (ownUnc : Nat → Bool)
    (lastUnc k : Nat) : LargeMsg n :=
  let gOther : Nat → Bool := fun r => decide (r ∈ parseChainFuel who.other hist k)
  let tSim := tempTranscriptOf hist (gUnion ownUnc gOther) k
  let link : Fin (n + 1) :=
    if h : lastUnc ≤ n then ⟨lastUnc, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ n⟩
  let payload : Payload :=
    if π₀.turn tSim = who ∧ tSim.length < π₀.len then .bit (ownNext tSim) else .empty
  LargeMsg.valid link payload

/-- Exact equivalence between `partyExpectedMsg` and fuel-bounded `partyExpectedMsgFuel`. -/
theorem partyExpectedMsg_eq_fuel {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (ownUnc : Nat → Bool)
    (lastUnc k : Nat) (hk : k ≤ hist.length) :
    partyExpectedMsg π₀ who ownNext hist ownUnc lastUnc k =
      partyExpectedMsgFuel π₀ who ownNext hist ownUnc lastUnc k := by
  dsimp only [partyExpectedMsg, partyExpectedMsgFuel]
  congr 2
  · have ht : tempTranscriptOf hist
        (gUnion ownUnc (fun r => decide (r ∈ parseChain who.other hist k))) k =
      tempTranscriptOf hist
        (gUnion ownUnc (fun r => decide (r ∈ parseChainFuel who.other hist k))) k := by
      apply tempTranscriptOf_congr
      intro r _ _
      rw [parseChain_eq_parseChainFuel who.other hist k hk]
    rw [ht]
  · have ht : tempTranscriptOf hist
        (gUnion ownUnc (fun r => decide (r ∈ parseChain who.other hist k))) k =
      tempTranscriptOf hist
        (gUnion ownUnc (fun r => decide (r ∈ parseChainFuel who.other hist k))) k := by
      apply tempTranscriptOf_congr
      intro r _ _
      rw [parseChain_eq_parseChainFuel who.other hist k hk]
    rw [ht]

/-- Structural fuel mirror of `partyTraceAux`. -/
def partyTraceAuxFuel {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (who : Party)
    (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) : Nat → (Nat → Bool) × Nat
  | 0 => (fun _ => false, 0)
  | k + 1 =>
      let prevSt := partyTraceAuxFuel π₀ who ownNext hist k
      let expMsg := partyExpectedMsgFuel π₀ who ownNext hist prevSt.1 prevSt.2 k
      if speakerAt? hist (k + 1) = some who ∧ msgAt? hist (k + 1) = some expMsg then
        (fun r => if r = k + 1 then true else prevSt.1 r, k + 1)
      else prevSt

/-- Exact equivalence between `partyTraceAux` and fuel-bounded `partyTraceAuxFuel`. -/
theorem partyTraceAux_eq_fuel {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) :
    ∀ k ≤ hist.length,
      (∀ r, (partyTraceAux π₀ who ownNext hist k).1 r =
        (partyTraceAuxFuel π₀ who ownNext hist k).1 r) ∧
      (partyTraceAux π₀ who ownNext hist k).2 = (partyTraceAuxFuel π₀ who ownNext hist k).2
  | 0, _ => ⟨fun _ => rfl, rfl⟩
  | k + 1, hk => by
      rcases partyTraceAux_eq_fuel π₀ who ownNext hist k (by omega) with ⟨ih1, ih2⟩
      have hexp : partyExpectedMsg π₀ who ownNext hist
            (partyTraceAux π₀ who ownNext hist k).1
            (partyTraceAux π₀ who ownNext hist k).2 k =
          partyExpectedMsgFuel π₀ who ownNext hist
            (partyTraceAuxFuel π₀ who ownNext hist k).1
            (partyTraceAuxFuel π₀ who ownNext hist k).2 k := by
        rw [← partyExpectedMsg_eq_fuel π₀ who ownNext hist _ _ k (by omega)]
        dsimp only [partyExpectedMsg]
        have ht : tempTranscriptOf hist
            (gUnion (partyTraceAux π₀ who ownNext hist k).1
              (fun r => decide (r ∈ parseChain who.other hist k))) k =
          tempTranscriptOf hist
            (gUnion (partyTraceAuxFuel π₀ who ownNext hist k).1
              (fun r => decide (r ∈ parseChain who.other hist k))) k := by
          apply tempTranscriptOf_congr
          intro r _ _
          dsimp only [gUnion]
          rw [ih1 r]
        rw [ht, ih2]
      dsimp only [partyTraceAux, partyTraceAuxFuel]
      rw [hexp]
      split_ifs with hc
      · refine ⟨fun r => ?_, rfl⟩
        dsimp only
        split_ifs
        · rfl
        · exact ih1 r
      · exact ⟨ih1, ih2⟩

private def trivialTwoProto : BinAltProto Unit Unit Bool where
  len := 2
  aliceBit := fun _ _ => false
  bobBit := fun _ _ => false
  decode := fun _ => true

private def claim44BadHist : List (Alg1Entry 20) :=
  [ (.alice, .valid ⟨0, by decide⟩ (.bit false))   -- 1: uncA (link 0)
  , (.bob,   .valid ⟨0, by decide⟩ (.bit false))   -- 2: uncB (link 0)
  , (.alice, .valid ⟨1, by decide⟩ .empty)         -- 3: uncA (link 1)
  , (.bob,   .valid ⟨2, by decide⟩ .empty)         -- 4: uncB (link 2)
  , (.alice, .valid ⟨3, by decide⟩ .empty)         -- 5: uncA (link 3)
  , (.bob,   .valid ⟨4, by decide⟩ .empty)         -- 6: uncB (link 4)
  , (.alice, .valid ⟨5, by decide⟩ (.bit true))    -- 7: corA (links to 5; chain [7,5,3,1])
  , (.bob,   .valid ⟨6, by decide⟩ (.bit true))    -- 8: corB (links to 6; chain [8,6,4,2]; wB=1)
  , (.alice, .valid ⟨5, by decide⟩ .empty)         -- 9: uncA (links to 5; len 4 <= 4 => aSkip)
  , (.bob,   .valid ⟨8, by decide⟩ (.bit true))    -- 10: corB (links to 8; len 5 > 4 => !bSkip!)
  , (.bob,   .valid ⟨6, by decide⟩ .empty)         -- 11: uncB (links to 6; exB extra round)
  , (.alice, .valid ⟨9, by decide⟩ .empty)         -- 12: uncA (links to 9; len 5 > 4)
  , (.bob,   .valid ⟨11, by decide⟩ .empty)        -- 13: uncB (links to 11; len 5 > 4)
  , (.alice, .valid ⟨12, by decide⟩ .empty)        -- 14: uncA
  , (.bob,   .valid ⟨13, by decide⟩ .empty)        -- 15: uncB
  , (.alice, .valid ⟨14, by decide⟩ .empty)        -- 16: uncA
  , (.bob,   .valid ⟨15, by decide⟩ .empty)        -- 17: uncB
  , (.alice, .valid ⟨16, by decide⟩ .empty)        -- 18: uncA
  , (.bob,   .valid ⟨17, by decide⟩ .empty)        -- 19: uncB
  , (.alice, .valid ⟨18, by decide⟩ .empty)        -- 20: uncA
  ]

private def countCorPartyInRange {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n))
    (lo hi : Nat) : Nat :=
  let st := partyTraceAux π₀ who ownNext hist hist.length
  (List.range (hi - lo)).countP fun d =>
    let r := lo + d + 1
    decide (speakerAt? hist r = some who) && !st.1 r

private def countCorPartyInRangeFuel {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n))
    (lo hi : Nat) : Nat :=
  let st := partyTraceAuxFuel π₀ who ownNext hist hist.length
  (List.range (hi - lo)).countP fun d =>
    let r := lo + d + 1
    decide (speakerAt? hist r = some who) && !st.1 r

private theorem countCorPartyInRange_eq_fuel {n : Nat} {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (Alg1Entry n)) (lo hi : Nat) :
    countCorPartyInRange π₀ who ownNext hist lo hi =
      countCorPartyInRangeFuel π₀ who ownNext hist lo hi := by
  dsimp only [countCorPartyInRange, countCorPartyInRangeFuel]
  have h1 := (partyTraceAux_eq_fuel π₀ who ownNext hist hist.length le_rfl).1
  congr 1
  funext d
  rw [h1]

private def histFollowsNextBool {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Bool :=
  (List.range hist.length).all fun k =>
    decide (speakerAt? hist (k + 1) = some (alg1NextFuel thresh (hist.take k)))

private theorem histFollowsNext_of_bool {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (h : histFollowsNextBool thresh hist = true) : HistFollowsNext thresh hist := by
  intro k hk
  rw [alg1Next_eq_fuel]
  exact decide_eq_true_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk))

/-- **Concrete Counterexample to Naive `Claim 4.4` (`decide`):**
At `n = 20, m = 4`, `claim44BadHist` is a valid `Algorithm 1` execution (`HistFollowsNext 4`)
with only `cA = 1 ≤ 2` Alice corruption and `cB = 2 ≤ 2` Bob corruptions (`1` in rounds `1..8`, so
`w_B = 1`), yet corrupted round `10` links back into round `8` (`|Parse_B(10)| = 5 > 4`) and
blocks every Bob-skip after round `8`, yielding `alg1SkipCounts.2 = 4 < 4 + 1 = m + w_B`. -/
theorem begy_claim_4_4_naive_counterexample :
    let m := 4
    let hist := claim44BadHist
    let cA := countCorPartyInRange trivialTwoProto .alice (trivialTwoProto.aliceBit ()) hist 0 20
    let cB := countCorPartyInRange trivialTwoProto .bob (trivialTwoProto.bobBit ()) hist 0 20
    let wB := countCorPartyInRange trivialTwoProto .bob (trivialTwoProto.bobBit ()) hist 0 (2 * m)
    hist.length = 20 ∧
    HistFollowsNext m hist ∧
    cA = 1 ∧ cB = 2 ∧ wB = 1 ∧
    (alg1SkipCounts m hist).2 = 4 ∧
    (alg1SkipCounts m hist).2 < m + wB := by
  have hfol : HistFollowsNext 4 claim44BadHist :=
    histFollowsNext_of_bool 4 claim44BadHist (by decide)
  dsimp only
  rw [countCorPartyInRange_eq_fuel, countCorPartyInRange_eq_fuel, countCorPartyInRange_eq_fuel,
    alg1SkipCounts_eq_fuel]
  refine ⟨rfl, hfol, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Concrete `[BEGY-E5]` `n = 50` Counterexample to Published `Eq. (5)` & Erroneous Repair:**
At `n = 50, m = 10, L = 2` (`εn = 2, B = m - L = 8`), `SkipCntA = 16 > 15 = 2*m - nc₁ + j₂`
refutes published `Eq. (5)` (and `2*(|U_A| - |P_A|) = 0 < 2 = 3*L - 4` refutes bounding uncorrupted
counts instead of `RC_A`), while repaired `2*(RC_A - B - |P_A|) = 16 ≥ 2 = 3*L - 4` holds. -/
theorem begy_e5_n50_eq5_counterexample :
    let m := 10
    let L := 2
    let B := m - L
    let nc1 := 7
    let d2 := 3
    let j2 := 2
    let skipA := 16
    let rcA := 26
    let uA := 10
    let pA := nc1 + d2
    ¬ (skipA ≤ 2 * m - nc1 + j2) ∧
    ¬ (2 * (uA - pA) ≥ 3 * L - 4) ∧
    2 * (rcA - B - pA) ≥ 3 * L - 4 ∧
    1 ≤ 3 * L - 4 := by
  decide

/-- **`[BEGY-E5]` Pure Repaired Case-1 Contradiction Arithmetic:** Whenever `Case 1` bounds on
`skipB2`, `skipA2`, `pA`, `rcA`, and `Φ` prefix holds for Alice (`u0 ≤ 2*m`) or Bob (`v0 ≤ 2*m`),
no execution with `L ≥ 1` satisfies `pA ≥ rcA - (m - L)` (strictly `pA < rcA - (m - L)`). -/
theorem begy_e5_repaired_arithmetic
    (L m u1l c1l u1g c1g u2 c2 uOl cOl uOg cOg uO2 cO2
      nc1 d1 d2 d2eff mO bothTT bothFF exSame exOpp rem1 rem2 : Nat)
    (hL : 1 ≤ L)
    (hk : u1l + c1l = uOl + cOl)
    (hm1 : u1l + c1l + u1g + c1g = m)
    (hmO : uOl + cOl + uOg + cOg = m)
    (hb1 : c1l + c1g + c2 + L ≤ m)
    (hbO : cOl + cOg + cO2 + L ≤ m)
    (hep : 2 * bothTT + 2 * bothFF + 3 * exSame + 3 * exOpp + rem1 + rem2 = 3 * m)
    (hrem2 : rem2 ≤ rem1) (hrem1 : rem1 ≤ 1)
    (hrc1 : u2 + c2 = bothTT + bothFF + exSame + 2 * exOpp + rem1)
    (hrcO : uO2 + cO2 = bothTT + bothFF + 2 * exSame + exOpp + rem2)
    (hnc1 : nc1 = u1l) (hd1 : d1 ≤ c1g) (hd2 : d2 ≤ c2)
    (hpA_ge : u1l + u1g + u2 ≤ nc1 + d1 + d2)
    (hphi : (L % 2 = 1 → 2 * nc1 ≤ 2 * cOl + L + 1) ∧
            (L % 2 = 0 → 2 * nc1 ≤ 2 * cOl + L))
    (hd2e2 : nc1 + d1 + d2eff ≤ m)
    (hsA2 : bothTT + exSame + d2 ≤ c1l + c1g + c2 + d2eff)
    (hmO1 : mO = min uO2 (cOl + cOg))
    (hchainO : mO ≤ bothTT + exOpp + rem2 ∨
               (uOg ≤ bothTT + exOpp ∧ mO + uOg ≤ bothTT + exOpp + rem2 + cO2) ∨
               (cOl ≤ bothTT + exOpp ∧ mO + cOl ≤ bothTT + exOpp + rem2 + cO2)) :
    nc1 + d1 + d2 < m + bothTT + bothFF + exSame + 2 * exOpp + rem1 - (m - L) := by
  by_contra hge
  have hneg : bothTT + bothFF + exSame + 2 * exOpp + rem1 + L ≤ nc1 + d1 + d2 := by
    clear * - hge hb1; omega
  rw [hnc1] at hneg hpA_ge hd2e2 hphi
  have hu1_le : u1l + c1l + c1g ≤ m := by clear * - hm1; omega
  have huOg_eq : u1l + c1l + uOg + cOg = m := by clear * - hk hmO; omega
  have hp_sub : m + bothTT + bothFF + exSame + 2 * exOpp + rem1 ≤
      u1l + c1l + c1g + c2 + d1 + d2 := by
    clear * - hpA_ge hm1 hrc1; omega
  have hsA2' : bothTT + exSame + u1l + d1 + d2 ≤ c1l + c1g + c2 + m := by
    clear * - hsA2 hd2e2; omega
  rcases hphi with ⟨hodd, heven⟩
  have hphi_b : 2 * u1l ≤ 2 * cOl + L + 1 := by
    by_cases hp : L % 2 = 1
    · exact hodd hp
    · have hp0 : L % 2 = 0 := by clear * - hp; omega
      have h0 := heven hp0
      clear * - h0; omega
  by_cases hgap : u1l + d1 + d2 ≤ m
  · have : False := by
      clear * - hL hp_sub hb1 hep hrem2 hgap
      omega
    exact this.elim
  · by_cases h_uO : bothTT + bothFF + 2 * exSame + exOpp + rem2 ≤ cOl + cOg + cO2
    · have hm_u : bothTT + bothFF + 2 * exSame + exOpp + rem2 ≤ cOl + cOg + cO2 := h_uO
      have : False := by
        clear * - hL hu1_le hb1 hbO hep hd1 hd2 hp_sub hm_u
        omega
      exact this.elim
    · have hc_le_u : cOl + cOg + cO2 ≤ bothTT + bothFF + 2 * exSame + exOpp + rem2 := by
        clear * - h_uO; omega
      have hm_c : mO = cOl + cOg := by clear * - hmO1 hrcO hc_le_u; omega
      rcases hchainO with h1' | ⟨huOg, h2'⟩ | ⟨hcOl, h3'⟩
      · have : False := by
          clear * - hL hb1 hep hrem2 hrem1 hd1 hd2 hp_sub hphi_b hsA2' hm_c h1'
          omega
        exact this.elim
      · have h2a : m ≤ u1l + c1l + cOg + bothTT + exOpp := by
          clear * - huOg_eq huOg; omega
        have h2b : m + mO ≤ u1l + c1l + bothTT + exOpp + rem2 + cO2 + cOg := by
          clear * - huOg_eq h2'; omega
        have : False := by
          clear * - hL hb1 hbO hep hrem2 hrem1 hd1 hd2 hp_sub hphi_b hsA2' hm_c h2a h2b
          omega
        exact this.elim
      · have : False := by
          clear * - hL hb1 hep hrem2 hd1 hd2 hp_sub hphi_b hsA2' hm_c hcOl h3'
          omega
        exact this.elim

/-! ## Section 1B: `[BEGY-E5b]` `2/11 < 1/5` Constructive Refutation of Unmodified `alg1Next` -/

private def eqFalseTwoProto : BinAltProto Unit Unit Bool where
  len := 2
  aliceBit := fun _ _ => false
  bobBit := fun _ _ => false
  decode := fun t => decide (t == [false, false])

private def e5bBadHist : List (Alg1Entry 110) :=
  let mk (l : Fin 111) (p : Payload) : LargeMsg 110 := .valid l p
  let pT : Payload := .bit true
  let pF : Payload := .bit false
  let pE : Payload := .empty
  [(.alice, mk 0 pF), (.bob, .erased), (.alice, mk 1 pE), (.bob, .erased), (.alice, mk 3 pE),
   (.bob, .erased), (.alice, mk 5 pE), (.bob, .erased), (.alice, mk 7 pE), (.bob, .erased),
   (.alice, mk 9 pE), (.bob, .erased), (.alice, mk 11 pE), (.bob, .erased), (.alice, mk 13 pE),
   (.bob, .erased), (.alice, mk 15 pE), (.bob, .erased), (.alice, mk 17 pE), (.bob, .erased),
   (.alice, mk 19 pE), (.bob, .erased), (.alice, mk 21 pE), (.bob, .erased), (.alice, mk 23 pT),
   (.bob, mk 0 pF), (.alice, mk 25 pT), (.bob, mk 26 pE), (.alice, mk 27 pT), (.bob, mk 28 pE),
   (.alice, mk 29 pT), (.bob, mk 30 pE), (.alice, mk 31 pT), (.bob, mk 32 pE), (.alice, mk 33 pT),
   (.bob, mk 34 pE), (.alice, mk 35 pT), (.bob, mk 36 pE), (.alice, mk 37 pT), (.bob, mk 38 pE),
   (.alice, mk 39 pT), (.bob, mk 40 pE), (.alice, mk 41 pT), (.bob, mk 42 pE), (.alice, mk 43 pT),
   (.bob, mk 44 pE), (.alice, mk 23 pE), (.alice, mk 45 pT), (.bob, mk 46 pE), (.alice, mk 47 pE),
   (.alice, mk 48 pT), (.bob, mk 49 pE), (.alice, mk 50 pE), (.alice, mk 51 pT), (.bob, mk 52 pE),
   (.alice, mk 53 pE), (.alice, mk 54 pT), (.bob, mk 55 pE), (.alice, mk 56 pE),
   (.alice, mk 57 pT), (.bob, mk 58 pE), (.alice, mk 59 pE), (.alice, mk 60 pT), (.bob, mk 61 pE),
   (.alice, mk 62 pE), (.alice, mk 63 pT), (.bob, mk 64 pE), (.alice, mk 65 pE),
   (.alice, mk 66 pT), (.bob, mk 67 pE), (.alice, mk 68 pE), (.alice, mk 69 pT), (.bob, mk 70 pE),
   (.alice, mk 71 pE), (.alice, mk 74 pE), (.bob, mk 73 pT), (.alice, mk 75 pE),
   (.alice, mk 77 pE), (.bob, mk 76 pT), (.alice, mk 78 pE), (.alice, mk 80 pE), (.bob, mk 73 pF),
   (.alice, mk 81 pE), (.alice, mk 83 pE), (.bob, mk 82 pE), (.alice, mk 84 pE),
   (.alice, mk 86 pE), (.bob, mk 79 pT), (.alice, mk 87 pE), (.bob, mk 88 pT), (.alice, mk 89 pE),
   (.bob, mk 90 pT), (.alice, mk 91 pE), (.bob, mk 92 pT), (.alice, mk 93 pE), (.bob, mk 94 pT),
   (.alice, mk 95 pE), (.bob, mk 96 pT), (.alice, mk 97 pE), (.bob, mk 85 pE), (.alice, mk 99 pE),
   (.bob, mk 100 pE), (.alice, mk 101 pE), (.bob, mk 102 pE), (.alice, mk 103 pE),
   (.bob, mk 104 pE), (.alice, mk 105 pE), (.bob, mk 106 pE), (.alice, mk 107 pE),
   (.bob, mk 108 pE)]

private def tempTranscriptFastAux {n : Nat} (hist : List (Alg1Entry n)) (gSet : Nat → Bool) :
    Nat → List Bool × Bool × Bool
  | 0 => ([], true, true)
  | k + 1 =>
      let prev := tempTranscriptFastAux hist gSet k
      match speakerAt? hist (k + 1) with
      | none => prev
      | some .alice =>
          let gHere := gSet (k + 1)
          let rev' :=
            if gHere && prev.2.2 then
              match msgAt? hist (k + 1) with
              | some m =>
                  match m.payloadOpt with
                  | some b => b :: prev.1
                  | none => prev.1
              | none => prev.1
            else prev.1
          (rev', gHere, prev.2.2)
      | some .bob =>
          let gHere := gSet (k + 1)
          let rev' :=
            if gHere && prev.2.1 then
              match msgAt? hist (k + 1) with
              | some m =>
                  match m.payloadOpt with
                  | some b => b :: prev.1
                  | none => prev.1
              | none => prev.1
            else prev.1
          (rev', prev.2.1, gHere)

private theorem prevSameParty_succ_none {n : Nat} (hist : List (Alg1Entry n)) (who : Party)
    (k : Nat) (h : speakerAt? hist (k + 1) = none) :
    prevSameParty hist who (k + 1) = prevSameParty hist who k := by
  dsimp only [prevSameParty]; rw [h]

private theorem prevSameParty_succ_some {n : Nat} (hist : List (Alg1Entry n)) (who sp : Party)
    (k : Nat) (h : speakerAt? hist (k + 1) = some sp) :
    prevSameParty hist who (k + 1) = if sp = who then k + 1 else prevSameParty hist who k := by
  dsimp only [prevSameParty]; rw [h]

private theorem isGoodSet_succ_alice {n : Nat} (hist : List (Alg1Entry n)) (gSet : Nat → Bool)
    (k : Nat) (hsp : speakerAt? hist (k + 1) = some .alice) :
    isGoodSet hist gSet (k + 1) =
      (gSet (k + 1) && (decide (prevSameParty hist .bob k = 0) ||
        gSet (prevSameParty hist .bob k))) := by
  have hpo : prevOpposite hist (k + 1) = prevSameParty hist .bob k := by
    dsimp only [prevOpposite]; rw [hsp]; rfl
  dsimp only [isGoodSet]
  by_cases hp0 : prevOpposite hist (k + 1) = 0
  · have hb0 : prevSameParty hist .bob k = 0 := hpo ▸ hp0
    simp only [hp0, hb0, decide_true, Bool.true_or]
  · have hb0 : prevSameParty hist .bob k ≠ 0 := by rwa [← hpo]
    simp only [hp0, hb0, decide_false, Bool.false_or, hpo]

private theorem isGoodSet_succ_bob {n : Nat} (hist : List (Alg1Entry n)) (gSet : Nat → Bool)
    (k : Nat) (hsp : speakerAt? hist (k + 1) = some .bob) :
    isGoodSet hist gSet (k + 1) =
      (gSet (k + 1) && (decide (prevSameParty hist .alice k = 0) ||
        gSet (prevSameParty hist .alice k))) := by
  have hpo : prevOpposite hist (k + 1) = prevSameParty hist .alice k := by
    dsimp only [prevOpposite]; rw [hsp]; rfl
  dsimp only [isGoodSet]
  by_cases hp0 : prevOpposite hist (k + 1) = 0
  · have ha0 : prevSameParty hist .alice k = 0 := hpo ▸ hp0
    simp only [hp0, ha0, decide_true, Bool.true_or]
  · have ha0 : prevSameParty hist .alice k ≠ 0 := by rwa [← hpo]
    simp only [hp0, ha0, decide_false, Bool.false_or, hpo]

private theorem tempTranscriptFastAux_eq {n : Nat} (hist : List (Alg1Entry n))
    (gSet : Nat → Bool) : ∀ k : Nat,
    (tempTranscriptFastAux hist gSet k).1.reverse = tempTranscriptOf hist gSet k ∧
    (tempTranscriptFastAux hist gSet k).2.1 =
      (decide (prevSameParty hist .alice k = 0) || gSet (prevSameParty hist .alice k)) ∧
    (tempTranscriptFastAux hist gSet k).2.2 =
      (decide (prevSameParty hist .bob k = 0) || gSet (prevSameParty hist .bob k))
  | 0 => ⟨rfl, rfl, rfl⟩
  | k + 1 => by
      rcases tempTranscriptFastAux_eq hist gSet k with ⟨ihT, ihA, ihB⟩
      by_cases hs0 : speakerAt? hist (k + 1) = none
      · have hmn : msgAt? hist (k + 1) = none := by
          dsimp only [speakerAt?] at hs0
          dsimp only [msgAt?]
          split_ifs at hs0 ⊢
          all_goals simp at hs0 ⊢
        have hpo : prevOpposite hist (k + 1) = 0 := by
          dsimp only [prevOpposite]; rw [hs0]
        dsimp only [tempTranscriptFastAux, tempTranscriptOf]
        rw [hs0, prevSameParty_succ_none hist .alice k hs0,
          prevSameParty_succ_none hist .bob k hs0, hmn, ihT]
        refine ⟨by simp [isGoodSet, hpo], ihA, ihB⟩
      · rcases Option.ne_none_iff_exists'.mp hs0 with ⟨sp, hsp⟩
        cases sp
        · have hgood := isGoodSet_succ_alice hist gSet k hsp
          rw [tempTranscriptFastAux, tempTranscriptOf, hsp, hgood,
            prevSameParty_succ_some hist .alice .alice k hsp,
            prevSameParty_succ_some hist .bob .alice k hsp, ← ihB]
          refine ⟨?_, by simp, by simp [ihB]⟩
          by_cases hcond : (gSet (k + 1) && (tempTranscriptFastAux hist gSet k).2.2) = true
          · simp only [hcond, ↓reduceIte]
            cases hm : msgAt? hist (k + 1) with
            | none => dsimp only; exact ihT
            | some m =>
                dsimp only
                cases hpl : m.payloadOpt with
                | none => dsimp only; exact ihT
                | some b => simp [ihT]
          · have hcf : (gSet (k + 1) && (tempTranscriptFastAux hist gSet k).2.2) = false :=
              Bool.eq_false_of_not_eq_true hcond
            simp [hcf, ihT]
        · have hgood := isGoodSet_succ_bob hist gSet k hsp
          rw [tempTranscriptFastAux, tempTranscriptOf, hsp, hgood,
            prevSameParty_succ_some hist .alice .bob k hsp,
            prevSameParty_succ_some hist .bob .bob k hsp, ← ihA]
          refine ⟨?_, by simp [ihA], by simp⟩
          by_cases hcond : (gSet (k + 1) && (tempTranscriptFastAux hist gSet k).2.1) = true
          · simp only [hcond, ↓reduceIte]
            cases hm : msgAt? hist (k + 1) with
            | none => dsimp only; exact ihT
            | some m =>
                dsimp only
                cases hpl : m.payloadOpt with
                | none => dsimp only; exact ihT
                | some b => simp [ihT]
          · have hcf : (gSet (k + 1) && (tempTranscriptFastAux hist gSet k).2.1) = false :=
              Bool.eq_false_of_not_eq_true hcond
            simp [hcf, ihT]

private def partyExpectedMsgFast {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (ownUnc : Nat → Bool)
    (lastUnc k : Nat) : LargeMsg n :=
  let gOther : Nat → Bool := fun r => decide (r ∈ parseChainFuel who.other hist k)
  let tSim := (tempTranscriptFastAux hist (gUnion ownUnc gOther) k).1.reverse
  let link : Fin (n + 1) :=
    if h : lastUnc ≤ n then ⟨lastUnc, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ n⟩
  let payload : Payload :=
    if π₀.turn tSim = who ∧ tSim.length < π₀.len then .bit (ownNext tSim) else .empty
  LargeMsg.valid link payload

private theorem partyExpectedMsgFast_eq {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (ownUnc : Nat → Bool)
    (lastUnc k : Nat) :
    partyExpectedMsgFast π₀ who ownNext hist ownUnc lastUnc k =
      partyExpectedMsgFuel π₀ who ownNext hist ownUnc lastUnc k := by
  dsimp only [partyExpectedMsgFast, partyExpectedMsgFuel]
  rw [(tempTranscriptFastAux_eq hist _ k).1]

private def partyTraceListAux {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) :
    Nat → List Nat × Nat
  | 0 => ([], 0)
  | k + 1 =>
      let prev := partyTraceListAux π₀ who ownNext hist k
      let ownUnc : Nat → Bool := fun r => decide (r ∈ prev.1)
      let expMsg := partyExpectedMsgFast π₀ who ownNext hist ownUnc prev.2 k
      if speakerAt? hist (k + 1) = some who ∧ msgAt? hist (k + 1) = some expMsg then
        ((k + 1) :: prev.1, k + 1)
      else prev

private theorem partyTraceListAux_eq {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) :
    ∀ k ≤ hist.length,
      (∀ r, decide (r ∈ (partyTraceListAux π₀ who ownNext hist k).1) =
        (partyTraceAux π₀ who ownNext hist k).1 r) ∧
      (partyTraceListAux π₀ who ownNext hist k).2 = (partyTraceAux π₀ who ownNext hist k).2
  | 0, _ => ⟨fun _ => by simp [partyTraceListAux, partyTraceAux], rfl⟩
  | k + 1, hk => by
      rcases partyTraceListAux_eq π₀ who ownNext hist k (by omega) with ⟨ih1, ih2⟩
      have hexp : partyExpectedMsgFast π₀ who ownNext hist
            (fun r => decide (r ∈ (partyTraceListAux π₀ who ownNext hist k).1))
            (partyTraceListAux π₀ who ownNext hist k).2 k =
          partyExpectedMsg π₀ who ownNext hist
            (partyTraceAux π₀ who ownNext hist k).1
            (partyTraceAux π₀ who ownNext hist k).2 k := by
        rw [partyExpectedMsgFast_eq, ← partyExpectedMsg_eq_fuel π₀ who ownNext hist _ _ k (by omega)]
        dsimp only [partyExpectedMsg]
        have ht : tempTranscriptOf hist
            (gUnion (fun r => decide (r ∈ (partyTraceListAux π₀ who ownNext hist k).1))
              (fun r => decide (r ∈ parseChain who.other hist k))) k =
          tempTranscriptOf hist
            (gUnion (partyTraceAux π₀ who ownNext hist k).1
              (fun r => decide (r ∈ parseChain who.other hist k))) k := by
          apply tempTranscriptOf_congr
          intro r _ _
          dsimp only [gUnion]
          rw [ih1 r]
        rw [ht, ih2]
      dsimp only [partyTraceListAux, partyTraceAux]
      split_ifs
      · refine ⟨fun r => ?_, rfl⟩
        by_cases hre : r = k + 1
        · subst hre; simp
        · simp [hre, ih1 r]
      · rename_i hc1 hc2; exfalso; rw [← hexp] at hc2; exact hc2 hc1
      · rename_i hc1 hc2; exfalso; rw [← hexp] at hc2; exact hc1 hc2
      · exact ⟨ih1, ih2⟩

private def partyTraceChunkAux {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (start : Nat) :
    Nat → List Nat × Nat → List Nat × Nat
  | 0, acc => acc
  | len + 1, acc =>
      let prev := partyTraceChunkAux π₀ who ownNext hist start len acc
      let k := start + len
      let ownUnc : Nat → Bool := fun r => decide (r ∈ prev.1)
      let expMsg := partyExpectedMsgFast π₀ who ownNext hist ownUnc prev.2 k
      if speakerAt? hist (k + 1) = some who ∧ msgAt? hist (k + 1) = some expMsg then
        ((k + 1) :: prev.1, k + 1)
      else prev

private theorem partyTraceListAux_split {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (start : Nat) :
    ∀ len : Nat,
      partyTraceListAux π₀ who ownNext hist (start + len) =
        partyTraceChunkAux π₀ who ownNext hist start len (partyTraceListAux π₀ who ownNext hist start)
  | 0 => rfl
  | len + 1 => by
      have ih := partyTraceListAux_split π₀ who ownNext hist start len
      rw [← Nat.add_assoc]
      dsimp only [partyTraceListAux, partyTraceChunkAux]
      rw [ih]

private theorem partyTraceListAux_chunk {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n))
    (total start len : Nat) (htot : total = start + len) :
    partyTraceListAux π₀ who ownNext hist total =
      partyTraceChunkAux π₀ who ownNext hist start len (partyTraceListAux π₀ who ownNext hist start) := by
  subst htot
  exact partyTraceListAux_split π₀ who ownNext hist start len

private def bestPrefixIndexFuel {n : Nat} (who : Party) (hist : List (Alg1Entry n)) : Nat :=
  (List.range (hist.length + 1)).foldl
    (fun best i => if (parseChainFuel who hist best).length < (parseChainFuel who hist i).length
      then i else best) 0

private theorem bestPrefixIndex_eq_fuel {n : Nat} (who : Party) (hist : List (Alg1Entry n)) :
    bestPrefixIndex who hist = bestPrefixIndexFuel who hist := by
  dsimp only [bestPrefixIndex, bestPrefixIndexFuel]
  have hinv : ∀ (L : List Nat) (acc : Nat), acc ≤ hist.length → (∀ x ∈ L, x ≤ hist.length) →
      L.foldl (fun b i => if (parseChain who hist b).length < (parseChain who hist i).length
        then i else b) acc =
      L.foldl (fun b i => if (parseChainFuel who hist b).length < (parseChainFuel who hist i).length
        then i else b) acc := by
    intro L
    induction L with
    | nil => intro acc _ _; rfl
    | cons a t ih =>
        intro acc ha hl
        have ha_le := hl a List.mem_cons_self
        have ht_le : ∀ x ∈ t, x ≤ hist.length := fun x hx => hl x (List.mem_cons_of_mem _ hx)
        dsimp only [List.foldl_cons]
        rw [parseChain_eq_parseChainFuel who hist acc ha,
          parseChain_eq_parseChainFuel who hist a ha_le]
        split_ifs
        · exact ih a ha_le ht_le
        · exact ih acc ha ht_le
  exact hinv _ 0 (Nat.zero_le _) (fun x hx => Nat.lt_succ_iff.mp (List.mem_range.mp hx))

private def bestPrefixRangeFuel {n : Nat} (who : Party) (hist : List (Alg1Entry n)) (start : Nat) :
    Nat → Nat → Nat
  | 0, best => best
  | len + 1, best =>
      let prev := bestPrefixRangeFuel who hist start len best
      let i := start + len
      if (parseChainFuel who hist prev).length < (parseChainFuel who hist i).length
      then i else prev

private theorem bestPrefixRangeFuel_eq_foldl {n : Nat} (who : Party) (hist : List (Alg1Entry n))
    (start : Nat) :
    ∀ len best : Nat,
      bestPrefixRangeFuel who hist start len best =
        ((List.range len).map (start + ·)).foldl
          (fun b i => if (parseChainFuel who hist b).length < (parseChainFuel who hist i).length
            then i else b) best
  | 0, _ => rfl
  | len + 1, best => by
      rw [bestPrefixRangeFuel, List.range_succ, List.map_append, List.map_singleton,
        List.foldl_append, List.foldl_cons, List.foldl_nil, bestPrefixRangeFuel_eq_foldl]

private theorem bestPrefixRangeFuel_split {n : Nat} (who : Party) (hist : List (Alg1Entry n))
    (start len₁ : Nat) :
    ∀ len₂ best : Nat,
      bestPrefixRangeFuel who hist start (len₁ + len₂) best =
        bestPrefixRangeFuel who hist (start + len₁) len₂
          (bestPrefixRangeFuel who hist start len₁ best)
  | 0, _ => rfl
  | len₂ + 1, best => by
      rw [← Nat.add_assoc]
      dsimp only [bestPrefixRangeFuel]
      rw [bestPrefixRangeFuel_split who hist start len₁ len₂ best, Nat.add_assoc]

private theorem bestPrefixIndexFuel_eq_range {n : Nat} (who : Party) (hist : List (Alg1Entry n)) :
    bestPrefixIndexFuel who hist = bestPrefixRangeFuel who hist 0 (hist.length + 1) 0 := by
  rw [bestPrefixIndexFuel, bestPrefixRangeFuel_eq_foldl]
  congr 1
  simp

private theorem bestPrefixRangeFuel_chunk {n : Nat} (who : Party) (hist : List (Alg1Entry n))
    (start tot len₁ len₂ best : Nat) (htot : tot = len₁ + len₂) :
    bestPrefixRangeFuel who hist start tot best =
      bestPrefixRangeFuel who hist (start + len₁) len₂
        (bestPrefixRangeFuel who hist start len₁ best) := by
  subst htot
  exact bestPrefixRangeFuel_split who hist start len₁ len₂ best

private def e5bFolChunk (lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    decide (speakerAt? e5bBadHist (lo + d + 1) = some (alg1NextFuel 22 (e5bBadHist.take (lo + d))))

private theorem e5b_fol_0 : e5bFolChunk 0 10 = true := by decide
private theorem e5b_fol_1 : e5bFolChunk 10 10 = true := by decide
private theorem e5b_fol_2 : e5bFolChunk 20 10 = true := by decide
private theorem e5b_fol_3 : e5bFolChunk 30 10 = true := by decide
private theorem e5b_fol_4 : e5bFolChunk 40 10 = true := by decide
private theorem e5b_fol_5 : e5bFolChunk 50 10 = true := by decide
private theorem e5b_fol_6 : e5bFolChunk 60 10 = true := by decide
private theorem e5b_fol_7 : e5bFolChunk 70 10 = true := by decide
private theorem e5b_fol_8 : e5bFolChunk 80 10 = true := by decide
private theorem e5b_fol_9 : e5bFolChunk 90 10 = true := by decide
private theorem e5b_fol_10 : e5bFolChunk 100 10 = true := by decide

private theorem e5b_hist_fol : HistFollowsNext 22 e5bBadHist := by
  intro k hk
  have hlen : e5bBadHist.length = 110 := by decide
  have h0 := e5b_fol_0
  have h1 := e5b_fol_1
  have h2 := e5b_fol_2
  have h3 := e5b_fol_3
  have h4 := e5b_fol_4
  have h5 := e5b_fol_5
  have h6 := e5b_fol_6
  have h7 := e5b_fol_7
  have h8 := e5b_fol_8
  have h9 := e5b_fol_9
  have h10 := e5b_fol_10
  dsimp only [e5bFolChunk] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [alg1Next_eq_fuel]
  by_cases c0 : k < 10
  · simpa using h0 k c0
  · by_cases c1 : k < 20
    · simpa [show 10 + (k - 10) = k by omega] using h1 (k - 10) (by omega)
    · by_cases c2 : k < 30
      · simpa [show 20 + (k - 20) = k by omega] using h2 (k - 20) (by omega)
      · by_cases c3 : k < 40
        · simpa [show 30 + (k - 30) = k by omega] using h3 (k - 30) (by omega)
        · by_cases c4 : k < 50
          · simpa [show 40 + (k - 40) = k by omega] using h4 (k - 40) (by omega)
          · by_cases c5 : k < 60
            · simpa [show 50 + (k - 50) = k by omega] using h5 (k - 50) (by omega)
            · by_cases c6 : k < 70
              · simpa [show 60 + (k - 60) = k by omega] using h6 (k - 60) (by omega)
              · by_cases c7 : k < 80
                · simpa [show 70 + (k - 70) = k by omega] using h7 (k - 70) (by omega)
                · by_cases c8 : k < 90
                  · simpa [show 80 + (k - 80) = k by omega] using h8 (k - 80) (by omega)
                  · by_cases c9 : k < 100
                    · simpa [show 90 + (k - 90) = k by omega] using h9 (k - 90) (by omega)
                    · simpa [show 100 + (k - 100) = k by omega] using h10 (k - 100) (by omega)

private def e5bPAVal : List Nat :=
  [109, 107, 105, 103, 101, 99, 97, 95, 93, 91, 89, 87, 86, 84, 83, 81, 80, 78, 77, 75, 74, 71,
   68, 65, 62, 59, 56, 53, 50, 47, 23, 21, 19, 17, 15, 13, 11, 9, 7, 5, 3, 1]
private def e5bPBVal : List Nat :=
  [98, 96, 94, 92, 90, 88, 79, 76, 73, 70, 67, 64, 61, 58, 55, 52, 49, 46, 44, 42, 40, 38, 36,
   34, 32, 30, 28, 26]
private def e5bAccB : List Nat :=
  [110, 108, 106, 104, 102, 100, 85, 82, 73, 70, 67, 64, 61, 58, 55, 52, 49, 46, 44, 42, 40, 38,
   36, 34, 32, 30, 28, 26]

private def e5bStateOf (acc : List Nat) (k : Nat) : List Nat × Nat :=
  let L := acc.filter (· ≤ k)
  (L, L.headD 0)

private def e5bTraceStepOk (who : Party) (ownNext : List Bool → Bool) (acc : List Nat)
    (lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    let k := lo + d
    let prev := e5bStateOf acc k
    let expMsg := partyExpectedMsgFast eqFalseTwoProto who ownNext e5bBadHist
      (fun r => decide (r ∈ prev.1)) prev.2 k
    let next :=
      if speakerAt? e5bBadHist (k + 1) = some who ∧ msgAt? e5bBadHist (k + 1) = some expMsg then
        ((k + 1) :: prev.1, k + 1)
      else prev
    decide (next = e5bStateOf acc (k + 1))

private theorem e5bStA_c0 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 0 10 = true := by decide
private theorem e5bStA_c1 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 10 10 = true := by decide
private theorem e5bStA_c2 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 20 10 = true := by decide
private theorem e5bStA_c3 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 30 10 = true := by decide
private theorem e5bStA_c4 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 40 10 = true := by decide
private theorem e5bStA_c5 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 50 10 = true := by decide
private theorem e5bStA_c6 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 60 10 = true := by decide
private theorem e5bStA_c7 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 70 10 = true := by decide
private theorem e5bStA_c8 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 80 10 = true := by decide
private theorem e5bStA_c9 : e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 90 10 = true := by decide
private theorem e5bStA_c10 :
    e5bTraceStepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal 100 10 = true := by decide

private theorem e5bStB_c0 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 0 10 = true := by decide
private theorem e5bStB_c1 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 10 10 = true := by decide
private theorem e5bStB_c2 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 20 10 = true := by decide
private theorem e5bStB_c3 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 30 10 = true := by decide
private theorem e5bStB_c4 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 40 10 = true := by decide
private theorem e5bStB_c5 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 50 10 = true := by decide
private theorem e5bStB_c6 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 60 10 = true := by decide
private theorem e5bStB_c7 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 70 10 = true := by decide
private theorem e5bStB_c8 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 80 10 = true := by decide
private theorem e5bStB_c9 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 90 10 = true := by decide
private theorem e5bStB_c10 : e5bTraceStepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB 100 10 = true := by decide

private theorem partyTraceListAux_of_stepOk (who : Party) (ownNext : List Bool → Bool) (acc : List Nat)
    (h0 : e5bStateOf acc 0 = ([], 0))
    (hstep : ∀ k < 110,
      let prev := e5bStateOf acc k
      let expMsg := partyExpectedMsgFast eqFalseTwoProto who ownNext e5bBadHist
        (fun r => decide (r ∈ prev.1)) prev.2 k
      (if speakerAt? e5bBadHist (k + 1) = some who ∧ msgAt? e5bBadHist (k + 1) = some expMsg then
        ((k + 1) :: prev.1, k + 1)
      else prev) = e5bStateOf acc (k + 1)) :
    ∀ k ≤ 110, partyTraceListAux eqFalseTwoProto who ownNext e5bBadHist k = e5bStateOf acc k
  | 0, _ => h0.symm
  | k + 1, hk => by
      have ih := partyTraceListAux_of_stepOk who ownNext acc h0 hstep k (by omega)
      dsimp only [partyTraceListAux]
      rw [ih]
      exact hstep k (by omega)

private theorem e5bTraceStepOk_unpack (who : Party) (ownNext : List Bool → Bool) (acc : List Nat)
    (h0 : e5bTraceStepOk who ownNext acc 0 10 = true)
    (h1 : e5bTraceStepOk who ownNext acc 10 10 = true)
    (h2 : e5bTraceStepOk who ownNext acc 20 10 = true)
    (h3 : e5bTraceStepOk who ownNext acc 30 10 = true)
    (h4 : e5bTraceStepOk who ownNext acc 40 10 = true)
    (h5 : e5bTraceStepOk who ownNext acc 50 10 = true)
    (h6 : e5bTraceStepOk who ownNext acc 60 10 = true)
    (h7 : e5bTraceStepOk who ownNext acc 70 10 = true)
    (h8 : e5bTraceStepOk who ownNext acc 80 10 = true)
    (h9 : e5bTraceStepOk who ownNext acc 90 10 = true)
    (h10 : e5bTraceStepOk who ownNext acc 100 10 = true) :
    ∀ k < 110,
      let prev := e5bStateOf acc k
      let expMsg := partyExpectedMsgFast eqFalseTwoProto who ownNext e5bBadHist
        (fun r => decide (r ∈ prev.1)) prev.2 k
      (if speakerAt? e5bBadHist (k + 1) = some who ∧ msgAt? e5bBadHist (k + 1) = some expMsg then
        ((k + 1) :: prev.1, k + 1)
      else prev) = e5bStateOf acc (k + 1) := by
  dsimp only [e5bTraceStepOk] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  intro k hk
  by_cases c0 : k < 10
  · simpa using h0 k c0
  · by_cases c1 : k < 20
    · simpa [show 10 + (k - 10) = k by omega] using h1 (k - 10) (by omega)
    · by_cases c2 : k < 30
      · simpa [show 20 + (k - 20) = k by omega] using h2 (k - 20) (by omega)
      · by_cases c3 : k < 40
        · simpa [show 30 + (k - 30) = k by omega] using h3 (k - 30) (by omega)
        · by_cases c4 : k < 50
          · simpa [show 40 + (k - 40) = k by omega] using h4 (k - 40) (by omega)
          · by_cases c5 : k < 60
            · simpa [show 50 + (k - 50) = k by omega] using h5 (k - 50) (by omega)
            · by_cases c6 : k < 70
              · simpa [show 60 + (k - 60) = k by omega] using h6 (k - 60) (by omega)
              · by_cases c7 : k < 80
                · simpa [show 70 + (k - 70) = k by omega] using h7 (k - 70) (by omega)
                · by_cases c8 : k < 90
                  · simpa [show 80 + (k - 80) = k by omega] using h8 (k - 80) (by omega)
                  · by_cases c9 : k < 100
                    · simpa [show 90 + (k - 90) = k by omega] using h9 (k - 90) (by omega)
                    · simpa [show 100 + (k - 100) = k by omega] using h10 (k - 100) (by omega)

private theorem e5bStA110_eq :
    (partyTraceListAux eqFalseTwoProto .alice (eqFalseTwoProto.aliceBit ()) e5bBadHist 110).1 =
      e5bPAVal := by
  have h1 := partyTraceListAux_of_stepOk .alice (eqFalseTwoProto.aliceBit ()) e5bPAVal
    (by decide) (e5bTraceStepOk_unpack .alice _ _ e5bStA_c0 e5bStA_c1 e5bStA_c2 e5bStA_c3
      e5bStA_c4 e5bStA_c5 e5bStA_c6 e5bStA_c7 e5bStA_c8 e5bStA_c9 e5bStA_c10) 110 le_rfl
  have h2 : (e5bStateOf e5bPAVal 110).1 = e5bPAVal := by decide
  rw [h1, h2]

private theorem e5bStB110_eq :
    (partyTraceListAux eqFalseTwoProto .bob (eqFalseTwoProto.bobBit ()) e5bBadHist 110).1 =
      e5bAccB := by
  have h1 := partyTraceListAux_of_stepOk .bob (eqFalseTwoProto.bobBit ()) e5bAccB
    (by decide) (e5bTraceStepOk_unpack .bob _ _ e5bStB_c0 e5bStB_c1 e5bStB_c2 e5bStB_c3
      e5bStB_c4 e5bStB_c5 e5bStB_c6 e5bStB_c7 e5bStB_c8 e5bStB_c9 e5bStB_c10) 110 le_rfl
  have h2 : (e5bStateOf e5bAccB 110).1 = e5bAccB := by decide
  rw [h1, h2]

private def e5bLenA : List Nat :=
  [0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15,
   0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 13, 24, 0, 14, 25, 0, 15, 26, 0, 16,
   27, 0, 17, 28, 0, 18, 29, 0, 19, 30, 0, 20, 31, 0, 21, 32, 0, 22, 23, 0, 24, 25, 0, 26, 27, 0,
   28, 29, 0, 30, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0]

private def e5bLenB : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0,
   4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 12, 0, 0, 13, 0, 0, 14, 0, 0, 15, 0, 0, 16,
   0, 0, 17, 0, 0, 18, 0, 0, 19, 0, 0, 20, 0, 0, 21, 0, 0, 22, 0, 0, 21, 0, 0, 22, 0, 0, 23, 0, 24,
   0, 25, 0, 26, 0, 27, 0, 28, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28]

private def e5bLenStepVal (who : Party) (tbl : List Nat) (cur : Nat) : Nat :=
  if cur = 0 then 0
  else
    match speakerAt? e5bBadHist cur, msgAt? e5bBadHist cur with
    | some sp, some m =>
        if sp = who then
          match m with
          | .erased => 0
          | .valid link _ => if link.val < cur then 1 + tbl.getD link.val 0 else 1
        else 0
    | _, _ => 0

private def e5bLenStepOk (who : Party) (tbl : List Nat) (lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    decide (tbl.getD (lo + d) 0 = e5bLenStepVal who tbl (lo + d))

private theorem e5bLenA_0 : e5bLenStepOk .alice e5bLenA 0 40 = true := by decide
private theorem e5bLenA_1 : e5bLenStepOk .alice e5bLenA 40 40 = true := by decide
private theorem e5bLenA_2 : e5bLenStepOk .alice e5bLenA 80 31 = true := by decide
private theorem e5bLenB_0 : e5bLenStepOk .bob e5bLenB 0 40 = true := by decide
private theorem e5bLenB_1 : e5bLenStepOk .bob e5bLenB 40 40 = true := by decide
private theorem e5bLenB_2 : e5bLenStepOk .bob e5bLenB 80 31 = true := by decide

private theorem e5b_parseFrom_len_eq (who : Party) (tbl : List Nat)
    (h0 : e5bLenStepOk who tbl 0 40 = true)
    (h1 : e5bLenStepOk who tbl 40 40 = true)
    (h2 : e5bLenStepOk who tbl 80 31 = true) :
    ∀ cur ≤ 110, (parseFrom who e5bBadHist cur).length = tbl.getD cur 0 := by
  dsimp only [e5bLenStepOk] at h0 h1 h2
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h0 h1 h2
  intro cur
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      intro hc
      have heq : tbl.getD c 0 = e5bLenStepVal who tbl c := by
        by_cases c0 : c < 40
        · simpa using h0 c c0
        · by_cases c1 : c < 80
          · simpa [show 40 + (c - 40) = c by omega] using h1 (c - 40) (by omega)
          · simpa [show 80 + (c - 80) = c by omega] using h2 (c - 80) (by omega)
      rw [heq]
      have hlen : e5bBadHist.length = 110 := by decide
      rw [parseFrom]
      dsimp only [e5bLenStepVal]
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hpos : 0 < c ∧ c ≤ e5bBadHist.length := ⟨Nat.pos_of_ne_zero hc0, by omega⟩
        simp only [hpos, and_self, ↓reduceIte, hc0]
        cases speakerAt? e5bBadHist c with
        | none => simp
        | some sp =>
            cases msgAt? e5bBadHist c with
            | none => simp
            | some m =>
                dsimp only
                split_ifs with hsp
                · cases m with
                  | erased => simp
                  | valid link _ =>
                      dsimp only
                      split_ifs with hlt
                      · rw [List.length_cons, ih link.val hlt (by omega), Nat.add_comm]
                      · simp
                · simp

private def e5bPrevA : List Nat :=
  [0, 1, 1, 3, 3, 5, 5, 7, 7, 9, 9, 11, 11, 13, 13, 15, 15, 17, 17, 19, 19, 21, 21, 23, 23, 25, 25,
   27, 27, 29, 29, 31, 31, 33, 33, 35, 35, 37, 37, 39, 39, 41, 41, 43, 43, 45, 45, 47, 48, 48, 50,
   51, 51, 53, 54, 54, 56, 57, 57, 59, 60, 60, 62, 63, 63, 65, 66, 66, 68, 69, 69, 71, 72, 72, 74,
   75, 75, 77, 78, 78, 80, 81, 81, 83, 84, 84, 86, 87, 87, 89, 89, 91, 91, 93, 93, 95, 95, 97, 97,
   99, 99, 101, 101, 103, 103, 105, 105, 107, 107, 109, 109]

private def e5bPrevB : List Nat :=
  [0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14, 16, 16, 18, 18, 20, 20, 22, 22, 24, 24, 26,
   26, 28, 28, 30, 30, 32, 32, 34, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 46, 49, 49,
   49, 52, 52, 52, 55, 55, 55, 58, 58, 58, 61, 61, 61, 64, 64, 64, 67, 67, 67, 70, 70, 70, 73, 73,
   73, 76, 76, 76, 79, 79, 79, 82, 82, 82, 85, 85, 85, 88, 88, 90, 90, 92, 92, 94, 94, 96, 96, 98,
   98, 100, 100, 102, 102, 104, 104, 106, 106, 108, 108, 110]

private def e5bPrevStepOk (who : Party) (tbl : List Nat) (lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    let k := lo + d
    let nxt :=
      match speakerAt? e5bBadHist (k + 1) with
      | some sp => if sp = who then k + 1 else tbl.getD k 0
      | none => tbl.getD k 0
    decide (tbl.getD (k + 1) 0 = nxt)

private theorem e5bPrevA_0 : e5bPrevStepOk .alice e5bPrevA 0 40 = true := by decide
private theorem e5bPrevA_1 : e5bPrevStepOk .alice e5bPrevA 40 40 = true := by decide
private theorem e5bPrevA_2 : e5bPrevStepOk .alice e5bPrevA 80 30 = true := by decide
private theorem e5bPrevB_0 : e5bPrevStepOk .bob e5bPrevB 0 40 = true := by decide
private theorem e5bPrevB_1 : e5bPrevStepOk .bob e5bPrevB 40 40 = true := by decide
private theorem e5bPrevB_2 : e5bPrevStepOk .bob e5bPrevB 80 30 = true := by decide

private theorem e5b_prevSameParty_eq (who : Party) (tbl : List Nat)
    (h00 : tbl.getD 0 0 = 0)
    (h0 : e5bPrevStepOk who tbl 0 40 = true)
    (h1 : e5bPrevStepOk who tbl 40 40 = true)
    (h2 : e5bPrevStepOk who tbl 80 30 = true) :
    ∀ k ≤ 110, prevSameParty e5bBadHist who k = tbl.getD k 0
  | 0, _ => h00.symm
  | k + 1, hk => by
      have ih := e5b_prevSameParty_eq who tbl h00 h0 h1 h2 k (by omega)
      dsimp only [e5bPrevStepOk] at h0 h1 h2
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h0 h1 h2
      have hstep : tbl.getD (k + 1) 0 =
          match speakerAt? e5bBadHist (k + 1) with
          | some sp => if sp = who then k + 1 else tbl.getD k 0
          | none => tbl.getD k 0 := by
        by_cases c0 : k < 40
        · simpa using h0 k c0
        · by_cases c1 : k < 80
          · simpa [show 40 + (k - 40) = k by omega] using h1 (k - 40) (by omega)
          · simpa [show 80 + (k - 80) = k by omega] using h2 (k - 80) (by omega)
      dsimp only [prevSameParty]
      rw [hstep, ih]
      rfl

private def e5bChainLtOk (lenTbl prevTbl : List Nat) (maxVal lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    decide (lenTbl.getD (prevTbl.getD (lo + d) 0) 0 < maxVal)

private def e5bChainLeOk (lenTbl prevTbl : List Nat) (maxVal lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    decide (lenTbl.getD (prevTbl.getD (lo + d) 0) 0 ≤ maxVal)

private theorem e5bMaxA_0 : e5bChainLtOk e5bLenA e5bPrevA 42 0 25 = true := by decide
private theorem e5bMaxA_1 : e5bChainLtOk e5bLenA e5bPrevA 42 25 25 = true := by decide
private theorem e5bMaxA_2 : e5bChainLtOk e5bLenA e5bPrevA 42 50 25 = true := by decide
private theorem e5bMaxA_3 : e5bChainLtOk e5bLenA e5bPrevA 42 75 25 = true := by decide
private theorem e5bMaxA_4 : e5bChainLtOk e5bLenA e5bPrevA 42 100 9 = true := by decide
private theorem e5bMaxA_at : e5bLenA.getD (e5bPrevA.getD 109 0) 0 = 42 := by decide
private theorem e5bMaxA_tail : e5bChainLeOk e5bLenA e5bPrevA 42 109 2 = true := by decide

private theorem e5bMaxB_0 : e5bChainLtOk e5bLenB e5bPrevB 28 0 25 = true := by decide
private theorem e5bMaxB_1 : e5bChainLtOk e5bLenB e5bPrevB 28 25 25 = true := by decide
private theorem e5bMaxB_2 : e5bChainLtOk e5bLenB e5bPrevB 28 50 25 = true := by decide
private theorem e5bMaxB_3 : e5bChainLtOk e5bLenB e5bPrevB 28 75 23 = true := by decide
private theorem e5bMaxB_at : e5bLenB.getD (e5bPrevB.getD 98 0) 0 = 28 := by decide
private theorem e5bMaxB_tail : e5bChainLeOk e5bLenB e5bPrevB 28 98 13 = true := by decide

private theorem foldl_best_of_bounds (f : Nat → Nat) (best maxVal : Nat)
    (hlt : ∀ i < best, f i < maxVal) (_hat : f best = maxVal) :
    ∀ L : List Nat, (∀ x ∈ L, x < best) →
      f 0 < maxVal →
      f (L.foldl (fun b i => if f b < f i then i else b) 0) < maxVal := by
  suffices h : ∀ (L : List Nat) (acc : Nat), (∀ x ∈ L, x < best) → f acc < maxVal →
      f (L.foldl (fun b i => if f b < f i then i else b) acc) < maxVal from
    fun L hL h0 => h L 0 hL h0
  intro L
  induction L with
  | nil => intro acc _ hacc; exact hacc
  | cons a t ih =>
      intro acc hL hacc
      dsimp only [List.foldl_cons]
      have ha := hL a List.mem_cons_self
      have ht : ∀ x ∈ t, x < best := fun x hx => hL x (List.mem_cons_of_mem _ hx)
      split_ifs
      · exact ih a ht (hlt a ha)
      · exact ih acc ht hacc

private theorem foldl_best_stay (f : Nat → Nat) (best maxVal : Nat) (hat : f best = maxVal) :
    ∀ L : List Nat, (∀ x ∈ L, f x ≤ maxVal) →
      L.foldl (fun b i => if f b < f i then i else b) best = best := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a t ih =>
      intro hL
      dsimp only [List.foldl_cons]
      have ha : f a ≤ maxVal := hL a List.mem_cons_self
      have hn : ¬ (f best < f a) := by omega
      simp only [hn, ↓reduceIte]
      exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)

private theorem bestPrefixIndex_eq_of_bounds {n : Nat} (who : Party) (hist : List (Alg1Entry n))
    (f : Nat → Nat) (best maxVal : Nat)
    (hbest_le : best ≤ hist.length)
    (heq : ∀ i ≤ hist.length, (parseChain who hist i).length = f i)
    (h0pos : 0 < best) (hlt : ∀ i < best, f i < maxVal) (hat : f best = maxVal)
    (hge : ∀ i, best ≤ i → i ≤ hist.length → f i ≤ maxVal) :
    bestPrefixIndex who hist = best := by
  have hfold_eq : ∀ (L : List Nat) (acc : Nat), acc ≤ hist.length → (∀ x ∈ L, x ≤ hist.length) →
      L.foldl (fun b i => if (parseChain who hist b).length < (parseChain who hist i).length
        then i else b) acc =
      L.foldl (fun b i => if f b < f i then i else b) acc := by
    intro L
    induction L with
    | nil => intro _ _ _; rfl
    | cons a t ih =>
        intro acc ha hl
        have ha1 := hl a List.mem_cons_self
        have ht1 : ∀ x ∈ t, x ≤ hist.length := fun x hx => hl x (List.mem_cons_of_mem _ hx)
        dsimp only [List.foldl_cons]
        rw [heq acc ha, heq a ha1]
        split_ifs
        · exact ih a ha1 ht1
        · exact ih acc ha ht1
  dsimp only [bestPrefixIndex]
  rw [hfold_eq _ 0 (Nat.zero_le _) (fun x hx => Nat.lt_succ_iff.mp (List.mem_range.mp hx))]
  have hr : List.range (hist.length + 1) =
      List.range best ++ (best :: (List.range (hist.length - best)).map (best + 1 + ·)) := by
    have hsplit : hist.length + 1 = best + (1 + (hist.length - best)) := by omega
    rw [hsplit, List.range_add, List.range_add, List.map_append, List.map_map]
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.cons_append,
      List.nil_append, Function.comp_def, Nat.add_assoc, List.append_assoc]
  rw [hr, List.foldl_append, List.foldl_cons]
  have h1 := foldl_best_of_bounds f best maxVal hlt hat (List.range best)
    (fun x hx => List.mem_range.mp hx) (hlt 0 h0pos)
  have hlt_b : f ((List.range best).foldl (fun b i => if f b < f i then i else b) 0) < f best := by
    omega
  simp only [hlt_b, ↓reduceIte]
  refine foldl_best_stay f best maxVal hat _ fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have hd' := List.mem_range.mp hd
  exact hge (best + 1 + d) (by omega) (by omega)

private theorem e5bJ_eq : bestPrefixIndex .alice e5bBadHist = 109 := by
  have hblen : e5bBadHist.length = 110 := by decide
  have hlen_fn : ∀ r ≤ 110, (parseFrom .alice e5bBadHist r).length = e5bLenA.getD r 0 :=
    e5b_parseFrom_len_eq .alice e5bLenA e5bLenA_0 e5bLenA_1 e5bLenA_2
  have hprev_fn : ∀ k ≤ 110, prevSameParty e5bBadHist .alice k = e5bPrevA.getD k 0 :=
    e5b_prevSameParty_eq .alice e5bPrevA rfl e5bPrevA_0 e5bPrevA_1 e5bPrevA_2
  let f : Nat → Nat := fun i => e5bLenA.getD (e5bPrevA.getD i 0) 0
  have heq : ∀ i ≤ e5bBadHist.length, (parseChain .alice e5bBadHist i).length = f i := by
    intro i hi
    dsimp only [parseChain, f]
    rw [hprev_fn i (by omega)]
    exact hlen_fn _ (by rw [← hprev_fn i (by omega)]; exact le_trans (prevSameParty_lt _ _ _) (by omega))
  have hlt : ∀ i < 109, f i < 42 := by
    have h0 := e5bMaxA_0; have h1 := e5bMaxA_1; have h2 := e5bMaxA_2
    have h3 := e5bMaxA_3; have h4 := e5bMaxA_4
    dsimp only [e5bChainLtOk] at h0 h1 h2 h3 h4
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h0 h1 h2 h3 h4
    intro i hi
    by_cases c0 : i < 25
    · simpa [f] using h0 i c0
    · by_cases c1 : i < 50
      · simpa [f, show 25 + (i - 25) = i by omega] using h1 (i - 25) (by omega)
      · by_cases c2 : i < 75
        · simpa [f, show 50 + (i - 50) = i by omega] using h2 (i - 50) (by omega)
        · by_cases c3 : i < 100
          · simpa [f, show 75 + (i - 75) = i by omega] using h3 (i - 75) (by omega)
          · simpa [f, show 100 + (i - 100) = i by omega] using h4 (i - 100) (by omega)
  have hge : ∀ i, 109 ≤ i → i ≤ e5bBadHist.length → f i ≤ 42 := by
    have ht := e5bMaxA_tail
    dsimp only [e5bChainLeOk] at ht
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
    intro i hi1 hi2
    simpa [f, show 109 + (i - 109) = i by omega] using ht (i - 109) (by omega)
  exact bestPrefixIndex_eq_of_bounds .alice e5bBadHist f 109 42 (by omega) heq (by omega)
    hlt e5bMaxA_at hge

private theorem e5bJp_eq : bestPrefixIndex .bob e5bBadHist = 98 := by
  have hblen : e5bBadHist.length = 110 := by decide
  have hlen_fn : ∀ r ≤ 110, (parseFrom .bob e5bBadHist r).length = e5bLenB.getD r 0 :=
    e5b_parseFrom_len_eq .bob e5bLenB e5bLenB_0 e5bLenB_1 e5bLenB_2
  have hprev_fn : ∀ k ≤ 110, prevSameParty e5bBadHist .bob k = e5bPrevB.getD k 0 :=
    e5b_prevSameParty_eq .bob e5bPrevB rfl e5bPrevB_0 e5bPrevB_1 e5bPrevB_2
  let f : Nat → Nat := fun i => e5bLenB.getD (e5bPrevB.getD i 0) 0
  have heq : ∀ i ≤ e5bBadHist.length, (parseChain .bob e5bBadHist i).length = f i := by
    intro i hi
    dsimp only [parseChain, f]
    rw [hprev_fn i (by omega)]
    exact hlen_fn _ (by rw [← hprev_fn i (by omega)]; exact le_trans (prevSameParty_lt _ _ _) (by omega))
  have hlt : ∀ i < 98, f i < 28 := by
    have h0 := e5bMaxB_0; have h1 := e5bMaxB_1; have h2 := e5bMaxB_2; have h3 := e5bMaxB_3
    dsimp only [e5bChainLtOk] at h0 h1 h2 h3
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h0 h1 h2 h3
    intro i hi
    by_cases c0 : i < 25
    · simpa [f] using h0 i c0
    · by_cases c1 : i < 50
      · simpa [f, show 25 + (i - 25) = i by omega] using h1 (i - 25) (by omega)
      · by_cases c2 : i < 75
        · simpa [f, show 50 + (i - 50) = i by omega] using h2 (i - 50) (by omega)
        · simpa [f, show 75 + (i - 75) = i by omega] using h3 (i - 75) (by omega)
  have hge : ∀ i, 98 ≤ i → i ≤ e5bBadHist.length → f i ≤ 28 := by
    have ht := e5bMaxB_tail
    dsimp only [e5bChainLeOk] at ht
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
    intro i hi1 hi2
    simpa [f, show 98 + (i - 98) = i by omega] using ht (i - 98) (by omega)
  exact bestPrefixIndex_eq_of_bounds .bob e5bBadHist f 98 28 (by omega) heq (by omega)
    hlt e5bMaxB_at hge

private theorem e5bPA_eq : parseChainFuel .alice e5bBadHist 109 = e5bPAVal := by decide
private theorem e5bPB_eq : parseChainFuel .bob e5bBadHist 98 = e5bPBVal := by decide

private def e5bEvalCheck : Bool :=
  let hist := e5bBadHist
  let uncA : Nat → Bool := fun r => decide (r ∈ e5bPAVal)
  let uncB : Nat → Bool := fun r => decide (r ∈ e5bAccB)
  let cA := (List.range hist.length).countP fun d =>
    decide (speakerAt? hist (d + 1) = some .alice) && !uncA (d + 1)
  let cB := (List.range hist.length).countP fun d =>
    decide (speakerAt? hist (d + 1) = some .bob) && !uncB (d + 1)
  let u0 := largestUnc uncA e5bPAVal
  let v0 := largestUnc uncB e5bPBVal
  let w := min u0 v0
  let tw := (tempTranscriptFastAux hist (gUnion uncA uncB) w).1.reverse
  let gA_Alice : Nat → Bool := fun r => decide (r ≤ 109) && uncA r
  let gB_Alice : Nat → Bool := fun r => decide (r ∈ e5bPBVal)
  let tA := (tempTranscriptFastAux hist (gUnion gA_Alice gB_Alice) hist.length).1.reverse
  let gA_Bob : Nat → Bool := fun r => decide (r ∈ e5bPAVal)
  let gB_Bob : Nat → Bool := fun r => decide (r ≤ 98) && uncB r
  let tB := (tempTranscriptFastAux hist (gUnion gA_Bob gB_Bob) hist.length).1.reverse
  decide (hist.length = 110) &&
  decide (cA = 20) &&
  decide (cB = 20) &&
  decide (u0 = 109) &&
  decide (v0 = 73) &&
  decide (tw.length = 1) &&
  decide (eqFalseTwoProto.decode (tA.take 2) = false) &&
  decide (eqFalseTwoProto.decode (tB.take 2) = true)

private theorem e5bEvalCheck_true : e5bEvalCheck = true := by decide

private theorem countPredUp_eq_range_countP (P : Nat → Bool) (k : Nat) :
    countPredUp P k = (List.range k).countP (fun d => P (d + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [countPredUp, List.range_succ, List.countP_append, List.countP_singleton, ih]

/-- **Constructive `[BEGY-E5b]` `2/11 < 1/5` Counterexample to Unmodified `alg1Next`:**
At `n = 110, m = 22, L = 2`, `e5bBadHist` is a valid execution of unmodified `Algorithm 1`
(`HistFollowsNext 22`) suffering `cA = 20` Alice corruptions and `cB = 20` Bob corruptions
(`20 / 110 = 2 / 11 < 1 / 5`, with `cA + 2 ≤ 22` and `cB + 2 ≤ 22`), yet both
`|(impliedTranscript ... (min u0 v0)).length| = 1 < 2` (`v0 = 73`) and `sharedDecode` fail. -/
theorem begy_e5b_2_over_11_counterexample :
    let m := 22
    let hist := e5bBadHist
    let cA := countPredUp (fun r => decide (speakerAt? hist r = some .alice) &&
      !isUncorruptedAlice eqFalseTwoProto () hist r) (5 * m)
    let cB := countPredUp (fun r => decide (speakerAt? hist r = some .bob) &&
      !isUncorruptedBob eqFalseTwoProto () hist r) (5 * m)
    let u0 := largestUnc (isUncorruptedAlice eqFalseTwoProto () hist)
      (parseChain .alice hist (bestPrefixIndex .alice hist))
    let v0 := largestUnc (isUncorruptedBob eqFalseTwoProto () hist)
      (parseChain .bob hist (bestPrefixIndex .bob hist))
    hist.length = 5 * m ∧
    HistFollowsNext m hist ∧
    cA = 20 ∧ cB = 20 ∧
    cA * 11 = 2 * hist.length ∧ cB * 11 = 2 * hist.length ∧
    cA + eqFalseTwoProto.len ≤ m ∧ cB + eqFalseTwoProto.len ≤ m ∧
    u0 = 109 ∧ v0 = 73 ∧
    (impliedTranscript eqFalseTwoProto () () hist (min u0 v0)).length < eqFalseTwoProto.len ∧
    sharedDecode eqFalseTwoProto () () hist ≠
      (eqFalseTwoProto.run () (), eqFalseTwoProto.run () ()) := by
  have hc := e5bEvalCheck_true
  dsimp only [e5bEvalCheck] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨hlen, hcA⟩, hcB⟩, hu0⟩, hv0⟩, htw⟩, htA⟩, htB⟩
  have hfol : HistFollowsNext 22 e5bBadHist := e5b_hist_fol
  have hlen110 : e5bBadHist.length = 110 := hlen
  have hstA := (partyTraceListAux_eq eqFalseTwoProto .alice (eqFalseTwoProto.aliceBit ())
    e5bBadHist e5bBadHist.length le_rfl).1
  have hstB := (partyTraceListAux_eq eqFalseTwoProto .bob (eqFalseTwoProto.bobBit ())
    e5bBadHist e5bBadHist.length le_rfl).1
  have hstA_val : (partyTraceListAux eqFalseTwoProto .alice (eqFalseTwoProto.aliceBit ())
      e5bBadHist e5bBadHist.length).1 = e5bPAVal := by
    rw [hlen110, e5bStA110_eq]
  have hstB_val : (partyTraceListAux eqFalseTwoProto .bob (eqFalseTwoProto.bobBit ())
      e5bBadHist e5bBadHist.length).1 = e5bAccB := by
    rw [hlen110, e5bStB110_eq]
  rw [hstA_val] at hstA
  rw [hstB_val] at hstB
  have huncA_eq : (fun r => decide (r ∈ e5bPAVal)) =
      isUncorruptedAlice eqFalseTwoProto () e5bBadHist := by
    funext r
    dsimp only [isUncorruptedAlice, alg1AliceTraceAux]
    exact hstA r
  have huncB_eq : (fun r => decide (r ∈ e5bAccB)) =
      isUncorruptedBob eqFalseTwoProto () e5bBadHist := by
    funext r
    dsimp only [isUncorruptedBob, alg1BobTraceAux]
    exact hstB r
  have hj_eq : bestPrefixIndex .alice e5bBadHist = 109 := e5bJ_eq
  have hjp_eq : bestPrefixIndex .bob e5bBadHist = 98 := e5bJp_eq
  have hPA : e5bPAVal =
      parseChain .alice e5bBadHist (bestPrefixIndex .alice e5bBadHist) := by
    rw [hj_eq, parseChain_eq_parseChainFuel .alice e5bBadHist 109 (by omega), e5bPA_eq]
  have hPB : e5bPBVal =
      parseChain .bob e5bBadHist (bestPrefixIndex .bob e5bBadHist) := by
    rw [hjp_eq, parseChain_eq_parseChainFuel .bob e5bBadHist 98 (by omega), e5bPB_eq]
  have hcA_eq : countPredUp (fun r => decide (speakerAt? e5bBadHist r = some .alice) &&
      !isUncorruptedAlice eqFalseTwoProto () e5bBadHist r) (5 * 22) = 20 := by
    rw [show (5 * 22 : Nat) = e5bBadHist.length by rw [hlen110], countPredUp_eq_range_countP]
    rw [← huncA_eq]
    exact hcA
  have hcB_eq : countPredUp (fun r => decide (speakerAt? e5bBadHist r = some .bob) &&
      !isUncorruptedBob eqFalseTwoProto () e5bBadHist r) (5 * 22) = 20 := by
    rw [show (5 * 22 : Nat) = e5bBadHist.length by rw [hlen110], countPredUp_eq_range_countP]
    rw [← huncB_eq]
    exact hcB
  have hu0_eq : largestUnc (isUncorruptedAlice eqFalseTwoProto () e5bBadHist)
      (parseChain .alice e5bBadHist (bestPrefixIndex .alice e5bBadHist)) = 109 := by
    rw [← huncA_eq, ← hPA]; exact hu0
  have hv0_eq : largestUnc (isUncorruptedBob eqFalseTwoProto () e5bBadHist)
      (parseChain .bob e5bBadHist (bestPrefixIndex .bob e5bBadHist)) = 73 := by
    rw [← huncB_eq, ← hPB]; exact hv0
  have htw_eq : (impliedTranscript eqFalseTwoProto () () e5bBadHist
      (min (largestUnc (isUncorruptedAlice eqFalseTwoProto () e5bBadHist)
        (parseChain .alice e5bBadHist (bestPrefixIndex .alice e5bBadHist)))
        (largestUnc (isUncorruptedBob eqFalseTwoProto () e5bBadHist)
        (parseChain .bob e5bBadHist (bestPrefixIndex .bob e5bBadHist))))).length = 1 := by
    dsimp only [impliedTranscript, isUncorruptedBoth]
    rw [(tempTranscriptFastAux_eq e5bBadHist _ _).1] at htw
    rw [← huncA_eq, ← huncB_eq, ← hPA, ← hPB]
    exact htw
  have hrun : eqFalseTwoProto.run () () = true := by decide
  have hdec : sharedDecode eqFalseTwoProto () () e5bBadHist = (false, true) := by
    dsimp only [sharedDecode]
    rw [(tempTranscriptFastAux_eq e5bBadHist _ _).1] at htA htB
    have heq2 : eqFalseTwoProto.len = 2 := rfl
    change (eqFalseTwoProto.decode _, eqFalseTwoProto.decode _) = (false, true)
    rw [heq2, ← hPA, ← hPB, hj_eq, hjp_eq, ← huncA_eq, ← huncB_eq, htA, htB]
  refine ⟨by rw [hlen110], hfol, hcA_eq, hcB_eq, by rw [hcA_eq, hlen110], by rw [hcB_eq, hlen110],
    by rw [hcA_eq]; change 20 + 2 ≤ 22; omega, by rw [hcB_eq]; change 20 + 2 ≤ 22; omega,
    hu0_eq, hv0_eq, by rw [htw_eq]; decide, ?_⟩
  rw [hdec, hrun]
  decide

/-! ## Section 2: Repaired `Claim 4.4` & Full Execution Resilience (`Theorem 4.7`) -/

private theorem nextStepRepAux_skip_ge_extract {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ d j sA sB : Nat, ∀ pEx : Option Party, 1 ≤ j → hist.length + 2 - j ≤ d →
      let ex := extractRepEpochsAux thresh hist hist.length j pEx
      let nx := nextStepRepAux thresh hist j sA sB pEx
      sA + ex.2.1 ≤ nx.2.1 ∧ sB + ex.2.2.1 ≤ nx.2.2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro j sA sB pEx hj hbd
      dsimp only
      by_cases hdone : hist.length < j
      · have hex : extractRepEpochsAux thresh hist hist.length j pEx = ([], 0, 0, 0, 0, pEx) := by
          rw [extractRepEpochsAux]; simp only [hdone, ↓reduceIte]
        rw [hex, nextStepRepAux]
        have hj' : hist.length + 1 ≤ j := by omega
        simp [hj']
      · by_cases h1 : hist.length = j
        · have hex : extractRepEpochsAux thresh hist hist.length j pEx = ([], 0, 0, 1, 0, pEx) := by
            rw [extractRepEpochsAux]; simp only [hdone, h1, Nat.lt_irrefl, ↓reduceIte]
          rw [hex, nextStepRepAux]
          have hj' : ¬ hist.length + 1 ≤ j := by omega
          have hj1 : hist.length + 1 = j + 1 := by omega
          simp [hj', hj1]
        · by_cases h2 : hist.length = j + 1
          · have hex : extractRepEpochsAux thresh hist hist.length j pEx = ([], 0, 0, 1, 1, pEx) := by
              rw [extractRepEpochsAux]
              have hlt1 : ¬ j + 1 < j := by omega
              have hne1 : j + 1 ≠ j := by omega
              simp only [h2, hlt1, hne1, ↓reduceIte]
              split_ifs <;> rfl
            rw [hex, nextStepRepAux]
            have hle : ¬ hist.length + 1 ≤ j := by omega
            have hj1 : ¬ hist.length + 1 = j + 1 := by omega
            have hj2 : hist.length + 1 = j + 2 := by omega
            have hnx2 : ∀ s1 s2 p', nextStepRepAux thresh hist (j + 2) s1 s2 p' = (.alice, s1, s2) :=
              fun s1 s2 p' => by rw [nextStepRepAux]; simp [show hist.length + 1 ≤ j + 2 by omega]
            simp only [hle, hj1, hj2, hnx2, ↓reduceDIte, ↓reduceIte]
            split_ifs
            all_goals simp
          · have hj2 : j + 2 ≤ hist.length := by omega
            have hle : ¬ hist.length + 1 ≤ j := by omega
            have hj1 : ¬ hist.length + 1 = j + 1 := by omega
            have hj2n : ¬ hist.length + 1 = j + 2 := by omega
            by_cases ha : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) ||
                (pEx == some .alice && decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = true <;>
              by_cases hb : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) ||
                (pEx == some .bob && decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = true
            · have hex : extractRepEpochsAux thresh hist hist.length j pEx =
                  let sub := extractRepEpochsAux thresh hist hist.length (j + 2) none
                  (⟨j, j + 1, true, true, decide ((parseChain .alice hist (j + 1)).length ≤ thresh),
                    decide ((parseChain .bob hist (j + 1)).length ≤ thresh), pEx, none⟩ :: sub.1,
                    1 + sub.2.1, 1 + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2) := by
                rw [extractRepEpochsAux]
                simp only [hdone, h1, h2, ↓reduceIte]
                simp only [ha, hb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              have hnx : nextStepRepAux thresh hist j sA sB pEx =
                  nextStepRepAux thresh hist (j + 2) (sA + 1) (sB + 1) none := by
                rw [nextStepRepAux]
                simp only [hle, hj1, ↓reduceDIte]
                simp only [ha, hb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [hex, hnx]
              have hs := ih (d - 1) (by omega) (j + 2) (sA + 1) (sB + 1) none (by omega) (by omega)
              dsimp only at hs ⊢
              omega
            · have hbF : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) ||
                  (pEx == some .bob && decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = false :=
                Bool.eq_false_of_not_eq_true hb
              have hex : extractRepEpochsAux thresh hist hist.length j pEx =
                  let sub := extractRepEpochsAux thresh hist hist.length (j + 3) (some .bob)
                  (⟨j, j + 2, true, false, decide ((parseChain .alice hist (j + 1)).length ≤ thresh),
                    decide ((parseChain .bob hist (j + 1)).length ≤ thresh), pEx, some .bob⟩ :: sub.1,
                    1 + sub.2.1, sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2) := by
                rw [extractRepEpochsAux]
                simp only [hdone, h1, h2, ↓reduceIte]
                simp only [ha, hbF, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
                  Nat.zero_add]
              have hnx : nextStepRepAux thresh hist j sA sB pEx =
                  nextStepRepAux thresh hist (j + 3) (sA + 1) sB (some .bob) := by
                rw [nextStepRepAux]
                simp only [hle, hj1, ↓reduceDIte]
                simp only [ha, hbF, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, hj2n]
              rw [hex, hnx]
              have hs := ih (d - 1) (by omega) (j + 3) (sA + 1) sB (some .bob) (by omega) (by omega)
              dsimp only at hs ⊢
              omega
            · have haF : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) ||
                  (pEx == some .alice && decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = false :=
                Bool.eq_false_of_not_eq_true ha
              have hex : extractRepEpochsAux thresh hist hist.length j pEx =
                  let sub := extractRepEpochsAux thresh hist hist.length (j + 3) (some .alice)
                  (⟨j, j + 2, false, true, decide ((parseChain .alice hist (j + 1)).length ≤ thresh),
                    decide ((parseChain .bob hist (j + 1)).length ≤ thresh), pEx, some .alice⟩ :: sub.1,
                    sub.2.1, 1 + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2) := by
                rw [extractRepEpochsAux]
                simp only [hdone, h1, h2, ↓reduceIte]
                simp only [haF, hb, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              have hnx : nextStepRepAux thresh hist j sA sB pEx =
                  nextStepRepAux thresh hist (j + 3) sA (sB + 1) (some .alice) := by
                rw [nextStepRepAux]
                simp only [hle, hj1, ↓reduceDIte]
                simp only [haF, hb, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte, hj2n]
              rw [hex, hnx]
              have hs := ih (d - 1) (by omega) (j + 3) sA (sB + 1) (some .alice) (by omega) (by omega)
              dsimp only at hs ⊢
              omega
            · have haF : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) ||
                  (pEx == some .alice && decide ((parseChain .alice hist (j - 1)).length ≤ thresh))) = false :=
                Bool.eq_false_of_not_eq_true ha
              have hbF : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) ||
                  (pEx == some .bob && decide ((parseChain .bob hist (j - 1)).length ≤ thresh))) = false :=
                Bool.eq_false_of_not_eq_true hb
              have hex : extractRepEpochsAux thresh hist hist.length j pEx =
                  let sub := extractRepEpochsAux thresh hist hist.length (j + 2) none
                  (⟨j, j + 1, false, false, decide ((parseChain .alice hist (j + 1)).length ≤ thresh),
                    decide ((parseChain .bob hist (j + 1)).length ≤ thresh), pEx, none⟩ :: sub.1,
                    sub.2.1, sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2.1, sub.2.2.2.2.2) := by
                rw [extractRepEpochsAux]
                simp only [hdone, h1, h2, ↓reduceIte]
                simp only [haF, hbF, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  Nat.zero_add]
              have hnx : nextStepRepAux thresh hist j sA sB pEx =
                  nextStepRepAux thresh hist (j + 2) sA sB none := by
                rw [nextStepRepAux]
                simp only [hle, hj1, ↓reduceDIte]
                simp only [haF, hbF, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rw [hex, hnx]
              exact ih (d - 1) (by omega) (j + 2) sA sB none (by omega) (by omega)

/-- **Repaired `Claim 4.4` & `[BEGY-E1]` Skip-Counter Invariants (`alg1RepNext`):**
Under `HistFollowsRepNext m hist` with `hist.length ≤ n` and `2 * m ≤ hist.length`:
1. The first `2 * m` rounds produce exact skip counts `(m, m)`;
2. Globally `m ≤ (alg1RepSkipCounts m hist).1` and `m ≤ (alg1RepSkipCounts m hist).2`;
3. For every prefix `[1 .. r]` (`2 * m < r ≤ hist.length`), `extractRepEpochsAux` yields `m ≤ skipA`,
   `m ≤ skipB`, repaired `Remark 2` round bounds (`2 * RC_A ≥ r - skipA + skipB - 4`), and the
   exact corruption-vs-skip balance `skipA + exA = skipB + exB` alongside `m₁ + u_fb ≤ w_S`. -/
theorem begy_claim_4_4_repaired {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n))
    (hn : hist.length ≤ n) (hfol : HistFollowsRepNext m hist) (hm2 : 2 * m ≤ hist.length) :
    alg1RepSkipCounts m (hist.take (2 * m)) = (m, m) ∧
    m ≤ (alg1RepSkipCounts m hist).1 ∧
    m ≤ (alg1RepSkipCounts m hist).2 ∧
    (∀ r, 2 * m < r → r ≤ hist.length →
      let res := extractRepEpochsAux m hist r 1 none
      m ≤ res.2.1 ∧ m ≤ res.2.2.1 ∧
      res.2.1 + countRepExtraA res.1 = res.2.2.1 + countRepExtraB res.1 ∧
      r - res.2.1 + res.2.2.1 ≤ 2 * countParty .alice (hist.take r) + 4 ∧
      (let tail := extractRepEpochsAux m hist r (2 * m + 1) none
       (repPartyCounts π₀ x y hist .alice tail.1).m_1 +
         (repPartyCounts π₀ x y hist .alice tail.1).u_fb_u +
         (repPartyCounts π₀ x y hist .alice tail.1).c_fb_u ≤
         countPredUp (corOf π₀ x y hist .alice) (2 * m) ∧
       (repPartyCounts π₀ x y hist .bob tail.1).m_1 +
         (repPartyCounts π₀ x y hist .bob tail.1).u_fb_u +
         (repPartyCounts π₀ x y hist .bob tail.1).c_fb_u ≤
         countPredUp (corOf π₀ x y hist .bob) (2 * m))) := by
  have h46 := begy_lemma_4_6_rep_prefix m hist hfol hm2
  rcases h46 with ⟨_, hcA2m, hcB2m, hsk2m, halign2m, hsplit⟩
  have hge_ext : ∀ r, 2 * m < r → r ≤ hist.length →
      let res := extractRepEpochsAux m hist r 1 none
      m ≤ res.2.1 ∧ m ≤ res.2.2.1 := fun r hr1 hr2 => by
    have hs := hsplit r hr1 hr2
    omega
  have hglob : m ≤ (alg1RepSkipCounts m hist).1 ∧ m ≤ (alg1RepSkipCounts m hist).2 := by
    by_cases hgt : 2 * m < hist.length
    · have hex := hge_ext hist.length hgt le_rfl
      have hnx := nextStepRepAux_skip_ge_extract m hist (hist.length + 2) 1 0 0 none le_rfl (by omega)
      dsimp only [alg1RepSkipCounts]
      omega
    · have heq : hist.length = 2 * m := by omega
      have htk : hist.take (2 * m) = hist := by rw [← heq, List.take_length]
      rw [htk] at hsk2m
      rw [hsk2m]
      exact ⟨le_rfl, le_rfl⟩
  refine ⟨hsk2m, hglob.1, hglob.2, fun r hr1 hr2 => ?_⟩
  have hex := hge_ext r hr1 hr2
  have hpart := extractRepEpochsAux_partition_from m hist hfol (r + 1) r 1 none hr2 (by omega)
    le_rfl (by omega) (fun k _ _ sA sB =>
      (nextStepRepAux_shift m (hist.take k) ((hist.take k).length + 2) 1 sA sB 0 0 none (by omega)).1)
  rcases hpart with ⟨_, hlen, hsA, hsB, hrcA, _, hround, hrm, hrA1, hrB1, _, heps⟩
  have hsk_bal : ∀ eps : List Alg1RepEpoch,
      countRepSkipA eps + countRepExtraA eps = countRepSkipB eps + countRepExtraB eps := by
    intro eps
    induction eps with
    | nil => rfl
    | cons ep rest ih =>
        dsimp only [countRepSkipA, countRepExtraA, countRepSkipB, countRepExtraB,
          List.countP_cons] at ih ⊢
        cases hA : ep.aSkipped <;> cases hB : ep.bSkipped <;> simp [hA, hB] at ⊢ <;> omega
  have hsk_bal_r := hsk_bal (extractRepEpochsAux m hist r 1 none).1
  have hsA_le : countRepSkipA (extractRepEpochsAux m hist r 1 none).1 ≤
      (extractRepEpochsAux m hist r 1 none).1.length := List.countP_le_length
  have hsB_le : countRepSkipB (extractRepEpochsAux m hist r 1 none).1 ≤
      (extractRepEpochsAux m hist r 1 none).1.length := List.countP_le_length
  rw [countPartyRange_one_eq_countParty_take .alice hist r hr2] at hrcA
  have hrem2 : 2 * countParty .alice (hist.take r) ≥ r - (extractRepEpochsAux m hist r 1 none).2.1 +
      (extractRepEpochsAux m hist r 1 none).2.2.1 - 4 := by
    omega
  have htail_part := extractRepEpochsAux_partition_from m hist hfol (r + 1 - (2 * m + 1))
    r (2 * m + 1) none hr2 le_rfl (by omega) (by omega)
    (fun k hk1 hk2 sA sB => halign2m k (by omega) hk2 sA sB)
  rcases htail_part with ⟨hpw_t, _, _, _, _, _, _, _, _, _, htil_t, heps_t⟩
  have hm1A := rep_m1_le_c2m π₀ x y m hist hn .alice hm2 hcA2m
    (extractRepEpochsAux m hist r (2 * m + 1) none).1
    (r + 1 - (extractRepEpochsAux m hist r (2 * m + 1) none).2.2.2.1 -
      (extractRepEpochsAux m hist r (2 * m + 1) none).2.2.2.2.1)
    (extractRepEpochsAux m hist r (2 * m + 1) none).2.2.2.2.2
    hpw_t htil_t (fun ep hep => ⟨(heps_t ep hep).1,
      by have h2 := (heps_t ep hep).2.1; omega, (heps_t ep hep).2.2⟩)
  have hm1B := rep_m1_le_c2m π₀ x y m hist hn .bob hm2 hcB2m
    (extractRepEpochsAux m hist r (2 * m + 1) none).1
    (r + 1 - (extractRepEpochsAux m hist r (2 * m + 1) none).2.2.2.1 -
      (extractRepEpochsAux m hist r (2 * m + 1) none).2.2.2.2.1)
    (extractRepEpochsAux m hist r (2 * m + 1) none).2.2.2.2.2
    hpw_t htil_t (fun ep hep => ⟨(heps_t ep hep).1,
      by have h2 := (heps_t ep hep).2.1; omega, (heps_t ep hep).2.2⟩)
  refine ⟨hex.1, hex.2, by omega, by omega, hm1A, hm1B⟩

/-- **`Theorem 4.7` (`BEGY '19`, Repaired `Next'`):**
For any binary alternating protocol `π₀`, inputs `(x, y)`, and repaired `Algorithm 1` execution
`hist` of length `5 * m ≤ n` (`HistFollowsRepNext m hist`), whenever `1 ≤ π₀.len` and both Alice
and Bob incur at most `m - π₀.len` corruptions (`cA + π₀.len ≤ m`, `cB + π₀.len ≤ m`),
`sharedDecode π₀ x y hist = (π₀.run x y, π₀.run x y)`. -/
theorem begy_theorem_4_7 {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n))
    (hn : hist.length ≤ n) (hm5 : hist.length = 5 * m)
    (hfol : HistFollowsRepNext m hist) (hL : 1 ≤ π₀.len)
    (hbA : countPredUp (corOf π₀ x y hist .alice) (5 * m) + π₀.len ≤ m)
    (hbB : countPredUp (corOf π₀ x y hist .bob) (5 * m) + π₀.len ≤ m) :
    sharedDecode π₀ x y hist = (π₀.run x y, π₀.run x y) := by
  let uncA := uncOf π₀ x y hist .alice
  let uncB := uncOf π₀ x y hist .bob
  let P_A := parseChain .alice hist (bestPrefixIndex .alice hist)
  let P_B := parseChain .bob hist (bestPrefixIndex .bob hist)
  let u0 := largestUnc uncA P_A
  let v0 := largestUnc uncB P_B
  by_cases hlen : π₀.len ≤ (impliedTranscript π₀ x y hist (min u0 v0)).length
  · have hspA := parseChain_best_split π₀ .alice (π₀.aliceBit x) hist hn
    have hspB := parseChain_best_split π₀ .bob (π₀.bobBit y) hist hn
    exact sharedDecode_correct_of_goodPrefix π₀ x y hist hn hspA.1 hspB.1 hspA.2.2.2.1
      hspB.2.2.2.1 hlen
  · exfalso
    by_cases hw : min u0 v0 ≤ 2 * m
    · exact case1_rep_impossible π₀ x y m hist hn hm5 hfol hL hbA hbB hw hlen
    · exact case2b_rep_impossible π₀ x y m hist hn hm5 hfol hL hbA hbB (Nat.lt_of_not_ge hw) hlen

/-- Uniform `m - max π₀.len 1` corollary of `begy_theorem_4_7` covering `π₀.len = 0` as well. -/
theorem begy_theorem_4_7_eps {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (m : Nat) (hist : List (Alg1Entry n))
    (hn : hist.length ≤ n) (hm5 : hist.length = 5 * m)
    (hfol : HistFollowsRepNext m hist) (hm1 : max π₀.len 1 ≤ m)
    (hbA : countPredUp (corOf π₀ x y hist .alice) (5 * m) ≤ m - max π₀.len 1)
    (hbB : countPredUp (corOf π₀ x y hist .bob) (5 * m) ≤ m - max π₀.len 1) :
    sharedDecode π₀ x y hist = (π₀.run x y, π₀.run x y) := by
  by_cases hL0 : π₀.len = 0
  · dsimp only [sharedDecode, BinAltProto.run, BinAltProto.transcript, BinAltProto.transcriptPrefix]
    rw [hL0]
    simp [BinAltProto.transcriptPrefix]
  · have hL : 1 ≤ π₀.len := Nat.pos_of_ne_zero hL0
    have hmx : max π₀.len 1 = π₀.len := Nat.max_eq_left hL
    rw [hmx] at hm1 hbA hbB
    exact begy_theorem_4_7 π₀ x y m hist hn hm5 hfol hL (by omega) (by omega)

/-! ## Section 3: Interactive `FeedbackProto` Compilation (`Proposition 4.9`) -/

private theorem parseFrom_append_left {n : Nat} (sender : Party)
    (h₁ h₂ : List (Alg1Entry n)) :
    ∀ cur : Nat, cur ≤ h₁.length → parseFrom sender (h₁ ++ h₂) cur = parseFrom sender h₁ cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      intro hc
      rw [parseFrom, parseFrom]
      by_cases hpos : 0 < c ∧ c ≤ h₁.length
      · have hpos2 : 0 < c ∧ c ≤ (h₁ ++ h₂).length :=
          ⟨hpos.1, le_trans hpos.2 (by simp)⟩
        simp only [hpos, hpos2, and_self, ↓reduceIte]
        rw [speakerAt?_append_left h₁ h₂ c hpos.2, msgAt?_append_left h₁ h₂ c hpos.2]
        cases hs : speakerAt? h₁ c with
        | none => rfl
        | some sp =>
            cases hm : msgAt? h₁ c with
            | none => rfl
            | some m =>
                dsimp only
                split_ifs with hsp
                · cases m with
                  | erased => rfl
                  | valid link _ =>
                      dsimp only
                      split_ifs with hlt
                      · congr 1
                        exact ih link.val hlt (by omega)
                      · rfl
                · rfl
      · have hpos' : ¬ (0 < c ∧ c ≤ h₁.length) := hpos
        by_cases hc0 : c = 0
        · subst hc0; simp
        · exfalso; omega

private theorem partyTraceAux_append_left {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (h₁ h₂ : List (Alg1Entry n)) :
    ∀ k ≤ h₁.length,
      (∀ r, (partyTraceAux π₀ who ownNext (h₁ ++ h₂) k).1 r =
        (partyTraceAux π₀ who ownNext h₁ k).1 r) ∧
      (partyTraceAux π₀ who ownNext (h₁ ++ h₂) k).2 =
        (partyTraceAux π₀ who ownNext h₁ k).2 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ => rfl, rfl⟩
  | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨ih1, ih2⟩
      have hsp := speakerAt?_append_left h₁ h₂ (k + 1) hk
      have hmsg := msgAt?_append_left h₁ h₂ (k + 1) hk
      have hexp : partyExpectedMsg π₀ who ownNext (h₁ ++ h₂)
            (partyTraceAux π₀ who ownNext (h₁ ++ h₂) k).1
            (partyTraceAux π₀ who ownNext (h₁ ++ h₂) k).2 k =
          partyExpectedMsg π₀ who ownNext h₁
            (partyTraceAux π₀ who ownNext h₁ k).1
            (partyTraceAux π₀ who ownNext h₁ k).2 k := by
        dsimp only [partyExpectedMsg]
        have hpc : parseChain who.other (h₁ ++ h₂) k = parseChain who.other h₁ k :=
          parseChain_append_left who.other h₁ h₂ k (by omega)
        have ht : tempTranscriptOf (h₁ ++ h₂) (gUnion (partyTraceAux π₀ who ownNext (h₁ ++ h₂) k).1
              (fun r => decide (r ∈ parseChain who.other (h₁ ++ h₂) k))) k =
            tempTranscriptOf h₁ (gUnion (partyTraceAux π₀ who ownNext h₁ k).1
              (fun r => decide (r ∈ parseChain who.other h₁ k))) k := by
          have hc1 : ∀ lim ≤ k,
              tempTranscriptOf (h₁ ++ h₂) (gUnion (partyTraceAux π₀ who ownNext (h₁ ++ h₂) k).1
                (fun r => decide (r ∈ parseChain who.other (h₁ ++ h₂) k))) lim =
              tempTranscriptOf h₁ (gUnion (partyTraceAux π₀ who ownNext h₁ k).1
                (fun r => decide (r ∈ parseChain who.other h₁ k))) lim := by
            intro lim
            induction lim with
            | zero => intro _; rfl
            | succ l ihl =>
                intro hl
                dsimp only [tempTranscriptOf]
                have hp1 := ihl (by omega)
                have hpo_lt := prevOpposite_lt h₁ (l + 1) (Nat.succ_pos l)
                have hpo_eq : prevOpposite (h₁ ++ h₂) (l + 1) = prevOpposite h₁ (l + 1) := by
                  dsimp only [prevOpposite]
                  rw [speakerAt?_append_left h₁ h₂ (l + 1) (by omega)]
                  cases speakerAt? h₁ (l + 1) with
                  | none => rfl
                  | some sp => exact prevSameParty_append_left h₁ h₂ sp.other l (by omega)
                have hg_eq : ∀ q ≤ k,
                    gUnion (partyTraceAux π₀ who ownNext (h₁ ++ h₂) k).1
                      (fun r => decide (r ∈ parseChain who.other (h₁ ++ h₂) k)) q =
                    gUnion (partyTraceAux π₀ who ownNext h₁ k).1
                      (fun r => decide (r ∈ parseChain who.other h₁ k)) q := fun q _ => by
                  dsimp only [gUnion]
                  rw [ih1 q, hpc]
                have hgood : isGoodSet (h₁ ++ h₂)
                      (gUnion (partyTraceAux π₀ who ownNext (h₁ ++ h₂) k).1
                        (fun r => decide (r ∈ parseChain who.other (h₁ ++ h₂) k))) (l + 1) =
                    isGoodSet h₁ (gUnion (partyTraceAux π₀ who ownNext h₁ k).1
                      (fun r => decide (r ∈ parseChain who.other h₁ k))) (l + 1) := by
                  dsimp only [isGoodSet]
                  rw [hg_eq (l + 1) hl, hpo_eq]
                  by_cases hp0 : prevOpposite h₁ (l + 1) = 0
                  · simp [hp0]
                  · rw [hg_eq _ (by omega)]
                rw [hp1, hgood, msgAt?_append_left h₁ h₂ (l + 1) (by omega)]
          exact hc1 k le_rfl
        rw [ht, ih2]
      dsimp only [partyTraceAux]
      rw [hsp, hmsg, hexp]
      split_ifs
      · refine ⟨fun r => ?_, rfl⟩
        dsimp only
        split_ifs
        · rfl
        · exact ih1 r
      · exact ⟨ih1, ih2⟩

/-- Expected transmission of `who` in repaired `Algorithm 1` after partial history `hist`. -/
def alg1PartySend {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) : LargeMsg n :=
  let st := partyTraceAux π₀ who ownNext hist hist.length
  partyExpectedMsg π₀ who ownNext hist st.1 st.2 hist.length

/-- Inductive compiler building the `FeedbackProto` tree of repaired `Algorithm 1` for `rem`
remaining rounds given received entry history `hist`. -/
def alg1ToFeedbackProtoAux {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat) :
    Nat → List (Alg1Entry (5 * m)) → FeedbackProto X Y (LargeMsg (5 * m)) (List (Alg1Entry (5 * m)))
  | 0, hist => .leaf hist
  | rem + 1, hist =>
      match alg1RepNext m hist with
      | .alice =>
          .alice (fun x => alg1PartySend π₀ .alice (π₀.aliceBit x) hist)
            (fun σ => alg1ToFeedbackProtoAux π₀ m rem (hist ++ [(.alice, σ)]))
      | .bob =>
          .bob (fun y => alg1PartySend π₀ .bob (π₀.bobBit y) hist)
            (fun σ => alg1ToFeedbackProtoAux π₀ m rem (hist ++ [(.bob, σ)]))

/-- Compiled `FeedbackProto` for repaired `Algorithm 1` (`n = 5 * m` rounds, returning the executed
`Alg1Entry (5 * m)` transcript). -/
def alg1ToFeedbackProto {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat) :
    FeedbackProto X Y (LargeMsg (5 * m)) (List (Alg1Entry (5 * m))) :=
  alg1ToFeedbackProtoAux π₀ m (5 * m) []

/-- Depth of `alg1ToFeedbackProtoAux π₀ m rem hist` equals `rem`. -/
theorem alg1ToFeedbackProtoAux_depth {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat) :
    ∀ rem (hist : List (Alg1Entry (5 * m))),
      (alg1ToFeedbackProtoAux π₀ m rem hist).depth = rem
  | 0, _ => rfl
  | rem + 1, hist => by
      dsimp only [alg1ToFeedbackProtoAux]
      cases alg1RepNext m hist
      · dsimp only [FeedbackProto.depth]
        have hsup : Finset.univ.sup
            (fun σ : LargeMsg (5 * m) => (alg1ToFeedbackProtoAux π₀ m rem (hist ++ [(.alice, σ)])).depth) =
            rem := by
          have hcon : (fun σ : LargeMsg (5 * m) =>
              (alg1ToFeedbackProtoAux π₀ m rem (hist ++ [(.alice, σ)])).depth) =
              fun _ => rem := funext fun _ => alg1ToFeedbackProtoAux_depth π₀ m rem _
          rw [hcon]
          exact Finset.sup_const ⟨LargeMsg.erased, Finset.mem_univ _⟩ rem
        rw [hsup]
      · dsimp only [FeedbackProto.depth]
        have hsup : Finset.univ.sup
            (fun σ : LargeMsg (5 * m) => (alg1ToFeedbackProtoAux π₀ m rem (hist ++ [(.bob, σ)])).depth) =
            rem := by
          have hcon : (fun σ : LargeMsg (5 * m) =>
              (alg1ToFeedbackProtoAux π₀ m rem (hist ++ [(.bob, σ)])).depth) =
              fun _ => rem := funext fun _ => alg1ToFeedbackProtoAux_depth π₀ m rem _
          rw [hcon]
          exact Finset.sup_const ⟨LargeMsg.erased, Finset.mem_univ _⟩ rem
        rw [hsup]

/-- Exact depth bound `|(alg1ToFeedbackProto π₀ m).depth| = 5 * m`. -/
theorem alg1ToFeedbackProto_depth {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat) :
    (alg1ToFeedbackProto π₀ m).depth = 5 * m :=
  alg1ToFeedbackProtoAux_depth π₀ m (5 * m) []

private theorem alg1ToFeedbackProtoAux_exec_spec {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (m : Nat) (E : NoisePattern (LargeMsg (5 * m))) (x : X) (y : Y) :
    ∀ rem (hist : List (Alg1Entry (5 * m))),
      hist.length + rem = 5 * m →
      HistFollowsRepNext m hist →
      let res := (alg1ToFeedbackProtoAux π₀ m rem hist).execFrom E x y (hist.map Prod.snd)
      let out := res.1
      out.length = 5 * m ∧
      (∃ suf : List (Alg1Entry (5 * m)), out = hist ++ suf) ∧
      HistFollowsRepNext m out ∧
      res.2.2.1 = countPredBetween (corOf π₀ x y out .alice) hist.length (5 * m) ∧
      res.2.2.2 = countPredBetween (corOf π₀ x y out .bob) hist.length (5 * m) := by
  intro rem
  induction rem with
  | zero =>
      intro hist hlen hfol
      dsimp only [alg1ToFeedbackProtoAux, FeedbackProto.execFrom]
      have hl : hist.length = 5 * m := by omega
      refine ⟨hl, ⟨[], by simp⟩, hfol, ?_, ?_⟩ <;>
        simp [countPredBetween, hl]
  | succ rem ih =>
      intro hist hlen hfol
      have hcor_step : ∀ (who : Party) (ownNext : List Bool → Bool) (σ : LargeMsg (5 * m))
          (out suf : List (Alg1Entry (5 * m))),
          out = (hist ++ [(who, σ)]) ++ suf →
          out.length = 5 * m →
          (who = .alice → ownNext = π₀.aliceBit x) →
          (who = .bob → ownNext = π₀.bobBit y) →
          (corOf π₀ x y out who (hist.length + 1) = true ↔
            σ ≠ alg1PartySend π₀ who ownNext hist) ∧
          corOf π₀ x y out who.other (hist.length + 1) = false := by
        intro who ownNext σ out suf hout hlen_out hownA hownB
        have h1 : hist.length + 1 ≤ (hist ++ [(who, σ)]).length := by simp
        have hsp_eq : speakerAt? out (hist.length + 1) = some who := by
          rw [hout, speakerAt?_append_left (hist ++ [(who, σ)]) suf _ h1, speakerAt?]
          have hc : 0 < hist.length + 1 ∧ hist.length + 1 ≤ (hist ++ [(who, σ)]).length :=
            ⟨Nat.succ_pos _, h1⟩
          simp [hc]
        have hmsg_eq : msgAt? out (hist.length + 1) = some σ := by
          rw [hout, msgAt?_append_left (hist ++ [(who, σ)]) suf _ h1, msgAt?]
          have hc : 0 < hist.length + 1 ∧ hist.length + 1 ≤ (hist ++ [(who, σ)]).length :=
            ⟨Nat.succ_pos _, h1⟩
          simp [hc]
        have ho_ne : who ≠ who.other := by cases who <;> decide
        have ho_false : corOf π₀ x y out who.other (hist.length + 1) = false := by
          dsimp only [corOf]
          rw [hsp_eq]
          simp [ho_ne]
        refine ⟨?_, ho_false⟩
        dsimp only [corOf, uncOf]
        have hunc_iff : uncOf π₀ x y out who (hist.length + 1) = true ↔
            σ = alg1PartySend π₀ who ownNext hist := by
          have hout_app : out = hist ++ ((who, σ) :: suf) := by
            simpa [List.append_assoc] using hout
          have htr_app := partyTraceAux_append_left π₀ who ownNext hist ((who, σ) :: suf)
            hist.length le_rfl
          have hmon : (partyTraceAux π₀ who ownNext out out.length).1 (hist.length + 1) =
              (partyTraceAux π₀ who ownNext out (hist.length + 1)).1 (hist.length + 1) :=
            partyTraceAux_mono π₀ who ownNext out out.length (hist.length + 1) (hist.length + 1)
              (by omega) le_rfl
          have hacc := partyTraceAux_accept_iff π₀ who ownNext out hist.length
          have htr_k := partyTraceAux_append_left π₀ who ownNext (hist ++ [(who, σ)]) suf
            hist.length (by simp)
          have hexp_eq : partyExpectedMsg π₀ who ownNext out
                (partyTraceAux π₀ who ownNext out hist.length).1
                (partyTraceAux π₀ who ownNext out hist.length).2 hist.length =
              alg1PartySend π₀ who ownNext hist := by
            dsimp only [alg1PartySend, partyExpectedMsg]
            rw [hout_app]
            have hpc : parseChain who.other (hist ++ (who, σ) :: suf) hist.length =
                parseChain who.other hist hist.length :=
              parseChain_append_left who.other hist ((who, σ) :: suf) hist.length le_rfl
            have ht : tempTranscriptOf (hist ++ (who, σ) :: suf)
                  (gUnion (partyTraceAux π₀ who ownNext (hist ++ (who, σ) :: suf) hist.length).1
                    (fun r => decide (r ∈ parseChain who.other (hist ++ (who, σ) :: suf)
                      hist.length))) hist.length =
                tempTranscriptOf hist
                  (gUnion (partyTraceAux π₀ who ownNext hist hist.length).1
                    (fun r => decide (r ∈ parseChain who.other hist hist.length))) hist.length := by
              have hc1 : ∀ lim ≤ hist.length,
                  tempTranscriptOf (hist ++ (who, σ) :: suf)
                    (gUnion (partyTraceAux π₀ who ownNext (hist ++ (who, σ) :: suf) hist.length).1
                      (fun r => decide (r ∈ parseChain who.other (hist ++ (who, σ) :: suf)
                        hist.length))) lim =
                  tempTranscriptOf hist
                    (gUnion (partyTraceAux π₀ who ownNext hist hist.length).1
                      (fun r => decide (r ∈ parseChain who.other hist hist.length))) lim := by
                intro lim
                induction lim with
                | zero => intro _; rfl
                | succ l ihl =>
                    intro hl
                    dsimp only [tempTranscriptOf]
                    have hp1 := ihl (by omega)
                    have hpo_lt := prevOpposite_lt hist (l + 1) (Nat.succ_pos l)
                    have hpo_eq : prevOpposite (hist ++ (who, σ) :: suf) (l + 1) =
                        prevOpposite hist (l + 1) := by
                      dsimp only [prevOpposite]
                      rw [speakerAt?_append_left hist ((who, σ) :: suf) (l + 1) (by omega)]
                      cases speakerAt? hist (l + 1) with
                      | none => rfl
                      | some sp =>
                          exact prevSameParty_append_left hist ((who, σ) :: suf) sp.other l
                            (by omega)
                    have hg_eq : ∀ q ≤ hist.length,
                        gUnion (partyTraceAux π₀ who ownNext (hist ++ (who, σ) :: suf)
                          hist.length).1 (fun r => decide (r ∈ parseChain who.other
                          (hist ++ (who, σ) :: suf) hist.length)) q =
                        gUnion (partyTraceAux π₀ who ownNext hist hist.length).1
                          (fun r => decide (r ∈ parseChain who.other hist hist.length)) q :=
                      fun q _ => by dsimp only [gUnion]; rw [htr_app.1 q, hpc]
                    have hgood : isGoodSet (hist ++ (who, σ) :: suf)
                          (gUnion (partyTraceAux π₀ who ownNext (hist ++ (who, σ) :: suf)
                            hist.length).1 (fun r => decide (r ∈ parseChain who.other
                            (hist ++ (who, σ) :: suf) hist.length))) (l + 1) =
                        isGoodSet hist (gUnion (partyTraceAux π₀ who ownNext hist hist.length).1
                          (fun r => decide (r ∈ parseChain who.other hist hist.length))) (l + 1) := by
                      dsimp only [isGoodSet]
                      rw [hg_eq (l + 1) hl, hpo_eq]
                      by_cases hp0 : prevOpposite hist (l + 1) = 0
                      · simp [hp0]
                      · rw [hg_eq _ (by omega)]
                    rw [hp1, hgood, msgAt?_append_left hist ((who, σ) :: suf) (l + 1) (by omega)]
              exact hc1 hist.length le_rfl
            rw [ht, htr_app.2]
          have huf : (partyTraceAux π₀ who ownNext out out.length).1 (hist.length + 1) = true ↔
              σ = alg1PartySend π₀ who ownNext hist := by
            rw [hmon, hacc, hsp_eq, hmsg_eq, hexp_eq]
            simp
          cases who
          · have hown : ownNext = π₀.aliceBit x := hownA rfl
            dsimp only [uncOf, isUncorruptedAlice, alg1AliceTraceAux]
            simp only [↓reduceIte]
            rw [← hown]
            exact huf
          · have hown : ownNext = π₀.bobBit y := hownB rfl
            dsimp only [uncOf, isUncorruptedBob, alg1BobTraceAux]
            simp only [reduceCtorEq, ↓reduceIte]
            rw [← hown]
            exact huf
        dsimp only [uncOf] at hunc_iff ⊢
        rw [hsp_eq]
        simp only [decide_true, Bool.true_and, Bool.not_eq_true']
        constructor
        · intro hf heq; rw [hunc_iff.mpr heq] at hf; cases hf
        · intro hne; by_contra ht
          have hb : uncOf π₀ x y out who (hist.length + 1) = true :=
            Bool.eq_true_of_not_eq_false ht
          exact hne (hunc_iff.mp hb)
      have hfol_step : ∀ (who : Party) (σ : LargeMsg (5 * m)),
          alg1RepNext m hist = who → HistFollowsRepNext m (hist ++ [(who, σ)]) := by
        intro who σ hnx k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hk_lt : k < hist.length
        · rw [speakerAt?_append_left hist [(who, σ)] (k + 1) (by omega),
            List.take_append_of_le_length (by omega)]
          exact hfol k hk_lt
        · have hke : k = hist.length := by omega
          subst hke
          rw [List.take_append_of_le_length le_rfl, List.take_length, hnx, speakerAt?]
          have hc : 0 < hist.length + 1 ∧ hist.length + 1 ≤ (hist ++ [(who, σ)]).length :=
            ⟨Nat.succ_pos _, by simp⟩
          simp [hc]
      have hbetween_step : ∀ (P : Nat → Bool) (a b : Nat), a < b →
          countPredBetween P a b = (if P (a + 1) then 1 else 0) + countPredBetween P (a + 1) b := by
        intro P a b hab
        have h1 := countPredUp_eq_add_between P (by omega : a ≤ b)
        have h2 := countPredUp_eq_add_between P (by omega : a + 1 ≤ b)
        dsimp only [countPredUp] at h2
        omega
      dsimp only [alg1ToFeedbackProtoAux]
      cases hnx : alg1RepNext m hist
      · dsimp only [FeedbackProto.execFrom]
        let sent := alg1PartySend π₀ .alice (π₀.aliceBit x) hist
        cases he : E (hist.map Prod.snd) with
        | none =>
            have hmap : (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.alice, sent)]).map Prod.snd =
                hist.map Prod.snd ++ [sent] := by simp
            have hsub := ih (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.alice, sent)])
              (by simp; omega) (hfol_step .alice sent hnx)
            rw [hmap] at hsub
            rcases hsub with ⟨hlen_s, ⟨suf, hsuf⟩, hfol_s, hcA_s, hcB_s⟩
            let outSub :=
              ((alg1ToFeedbackProtoAux π₀ m rem
                (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.alice, sent)])).execFrom
                E x y (hist.map Prod.snd ++ [sent])).1
            have hcs := hcor_step .alice (π₀.aliceBit x) sent outSub suf hsuf hlen_s
              (fun _ => rfl) (fun h => by cases h)
            have hpa_eq : corOf π₀ x y outSub .alice (hist.length + 1) = false :=
              Bool.eq_false_of_not_eq_true (fun h => hcs.1.mp h rfl)
            have hpb_eq : corOf π₀ x y outSub .bob (hist.length + 1) = false := hcs.2
            have hba := hbetween_step (corOf π₀ x y outSub .alice) hist.length (5 * m) (by omega)
            have hbb := hbetween_step (corOf π₀ x y outSub .bob) hist.length (5 * m) (by omega)
            simp only [List.length_append, List.length_singleton] at hcA_s hcB_s
            refine ⟨hlen_s,
              ⟨(BEGY19BlockchainFeedbackCodingCore.Party.alice, sent) :: suf,
                by simpa [List.append_assoc] using hsuf⟩,
              hfol_s, ?_, ?_⟩
            · change 0 + _ = _
              rw [hba, hpa_eq, hcA_s]
              simp [outSub]
            · rw [hbb, hpb_eq, hcB_s]
              simp [outSub]
        | some σ' =>
            have hmap : (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.alice, σ')]).map Prod.snd =
                hist.map Prod.snd ++ [σ'] := by simp
            have hsub := ih (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.alice, σ')])
              (by simp; omega) (hfol_step .alice σ' hnx)
            rw [hmap] at hsub
            rcases hsub with ⟨hlen_s, ⟨suf, hsuf⟩, hfol_s, hcA_s, hcB_s⟩
            let outSub :=
              ((alg1ToFeedbackProtoAux π₀ m rem
                (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.alice, σ')])).execFrom
                E x y (hist.map Prod.snd ++ [σ'])).1
            have hcs := hcor_step .alice (π₀.aliceBit x) σ' outSub suf hsuf hlen_s
              (fun _ => rfl) (fun h => by cases h)
            have hpa_eq : (if σ' = sent then 0 else 1) =
                if corOf π₀ x y outSub .alice (hist.length + 1) then 1 else 0 := by
              by_cases hc : σ' = sent
              · have hnf : corOf π₀ x y outSub .alice (hist.length + 1) = false :=
                  Bool.eq_false_of_not_eq_true (fun h => hcs.1.mp h hc)
                simp [hc, hnf]
              · have ht : corOf π₀ x y outSub .alice (hist.length + 1) = true := hcs.1.mpr hc
                simp [hc, ht]
            have hpb_eq : corOf π₀ x y outSub .bob (hist.length + 1) = false := hcs.2
            have hba := hbetween_step (corOf π₀ x y outSub .alice) hist.length (5 * m) (by omega)
            have hbb := hbetween_step (corOf π₀ x y outSub .bob) hist.length (5 * m) (by omega)
            simp only [List.length_append, List.length_singleton] at hcA_s hcB_s
            refine ⟨hlen_s,
              ⟨(BEGY19BlockchainFeedbackCodingCore.Party.alice, σ') :: suf,
                by simpa [List.append_assoc] using hsuf⟩,
              hfol_s, ?_, ?_⟩
            · change (if σ' = sent then 0 else 1) + _ = _
              rw [hpa_eq, hba, hcA_s]
            · rw [hbb, hpb_eq, hcB_s]
              simp [outSub]
      · dsimp only [FeedbackProto.execFrom]
        let sent := alg1PartySend π₀ .bob (π₀.bobBit y) hist
        cases he : E (hist.map Prod.snd) with
        | none =>
            have hmap : (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.bob, sent)]).map Prod.snd =
                hist.map Prod.snd ++ [sent] := by simp
            have hsub := ih (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.bob, sent)])
              (by simp; omega) (hfol_step .bob sent hnx)
            rw [hmap] at hsub
            rcases hsub with ⟨hlen_s, ⟨suf, hsuf⟩, hfol_s, hcA_s, hcB_s⟩
            let outSub :=
              ((alg1ToFeedbackProtoAux π₀ m rem
                (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.bob, sent)])).execFrom
                E x y (hist.map Prod.snd ++ [sent])).1
            have hcs := hcor_step .bob (π₀.bobBit y) sent outSub suf hsuf hlen_s
              (fun h => by cases h) (fun _ => rfl)
            have hpb_eq : corOf π₀ x y outSub .bob (hist.length + 1) = false :=
              Bool.eq_false_of_not_eq_true (fun h => hcs.1.mp h rfl)
            have hpa_eq : corOf π₀ x y outSub .alice (hist.length + 1) = false := hcs.2
            have hba := hbetween_step (corOf π₀ x y outSub .alice) hist.length (5 * m) (by omega)
            have hbb := hbetween_step (corOf π₀ x y outSub .bob) hist.length (5 * m) (by omega)
            simp only [List.length_append, List.length_singleton] at hcA_s hcB_s
            refine ⟨hlen_s,
              ⟨(BEGY19BlockchainFeedbackCodingCore.Party.bob, sent) :: suf,
                by simpa [List.append_assoc] using hsuf⟩,
              hfol_s, ?_, ?_⟩
            · rw [hba, hpa_eq, hcA_s]
              simp [outSub]
            · change 0 + _ = _
              rw [hbb, hpb_eq, hcB_s]
              simp [outSub]
        | some σ' =>
            have hmap : (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.bob, σ')]).map Prod.snd =
                hist.map Prod.snd ++ [σ'] := by simp
            have hsub := ih (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.bob, σ')])
              (by simp; omega) (hfol_step .bob σ' hnx)
            rw [hmap] at hsub
            rcases hsub with ⟨hlen_s, ⟨suf, hsuf⟩, hfol_s, hcA_s, hcB_s⟩
            let outSub :=
              ((alg1ToFeedbackProtoAux π₀ m rem
                (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.bob, σ')])).execFrom
                E x y (hist.map Prod.snd ++ [σ'])).1
            have hcs := hcor_step .bob (π₀.bobBit y) σ' outSub suf hsuf hlen_s
              (fun h => by cases h) (fun _ => rfl)
            have hpb_eq : (if σ' = sent then 0 else 1) =
                if corOf π₀ x y outSub .bob (hist.length + 1) then 1 else 0 := by
              by_cases hc : σ' = sent
              · have hnf : corOf π₀ x y outSub .bob (hist.length + 1) = false :=
                  Bool.eq_false_of_not_eq_true (fun h => hcs.1.mp h hc)
                simp [hc, hnf]
              · have ht : corOf π₀ x y outSub .bob (hist.length + 1) = true := hcs.1.mpr hc
                simp [hc, ht]
            have hpa_eq : corOf π₀ x y outSub .alice (hist.length + 1) = false := hcs.2
            have hba := hbetween_step (corOf π₀ x y outSub .alice) hist.length (5 * m) (by omega)
            have hbb := hbetween_step (corOf π₀ x y outSub .bob) hist.length (5 * m) (by omega)
            simp only [List.length_append, List.length_singleton] at hcA_s hcB_s
            refine ⟨hlen_s,
              ⟨(BEGY19BlockchainFeedbackCodingCore.Party.bob, σ') :: suf,
                by simpa [List.append_assoc] using hsuf⟩,
              hfol_s, ?_, ?_⟩
            · rw [hba, hpa_eq, hcA_s]
              simp [outSub]
            · change (if σ' = sent then 0 else 1) + _ = _
              rw [hpb_eq, hbb, hcB_s]

/-- **`Proposition 4.9` (Execution-Level Resilience of Compiled `alg1ToFeedbackProto`):**
For `max π₀.len 1 ≤ m`, `alg1ToFeedbackProto π₀ m` has exact depth `5 * m` and solves
`fun x y hist => sharedDecode π₀ x y hist = (π₀.run x y, π₀.run x y)` against every execution-level
`(m - max π₀.len 1, m - max π₀.len 1)`-corruption. -/
theorem begy_proposition_4_9 {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat)
    (hm1 : max π₀.len 1 ≤ m) :
    (alg1ToFeedbackProto π₀ m).depth = 5 * m ∧
    (alg1ToFeedbackProto π₀ m).SolvesRelExecDespite
      (fun x y hist => sharedDecode π₀ x y hist = (π₀.run x y, π₀.run x y))
      (m - max π₀.len 1) (m - max π₀.len 1) := by
  refine ⟨alg1ToFeedbackProto_depth π₀ m, fun x y E hA hB => ?_⟩
  have hsp := alg1ToFeedbackProtoAux_exec_spec π₀ m E x y (5 * m) [] (by simp)
    (fun k hk => by simp at hk)
  rcases hsp with ⟨hlen, _, hfol, hcA, hcB⟩
  simp only [List.length_nil, List.map_nil, countPredBetween, countPredUp, Nat.sub_zero] at hcA hcB
  have hA' : countPredUp (corOf π₀ x y ((alg1ToFeedbackProto π₀ m).run E x y) .alice) (5 * m) ≤
      m - max π₀.len 1 := by
    simpa [FeedbackProto.run, FeedbackProto.aliceCorruptions, alg1ToFeedbackProto, hcA] using hA
  have hB' : countPredUp (corOf π₀ x y ((alg1ToFeedbackProto π₀ m).run E x y) .bob) (5 * m) ≤
      m - max π₀.len 1 := by
    simpa [FeedbackProto.run, FeedbackProto.bobCorruptions, alg1ToFeedbackProto, hcB] using hB
  exact begy_theorem_4_7_eps π₀ x y m _
    (by simpa [FeedbackProto.run, alg1ToFeedbackProto] using le_of_eq hlen)
    hlen hfol hm1 hA' hB'

/-- Path-wise `SolvesRelDespite` corollary of `begy_proposition_4_9`. -/
theorem begy_proposition_4_9_rel {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat)
    (hm1 : max π₀.len 1 ≤ m) :
    (alg1ToFeedbackProto π₀ m).SolvesRelDespite
      (fun x y hist => sharedDecode π₀ x y hist = (π₀.run x y, π₀.run x y))
      (m - max π₀.len 1) (m - max π₀.len 1) :=
  FeedbackProto.solvesRelExecDespite_implies_solvesRelDespite (begy_proposition_4_9 π₀ m hm1).2

end PNP.BEGY19BlockchainFeedbackTheorem
