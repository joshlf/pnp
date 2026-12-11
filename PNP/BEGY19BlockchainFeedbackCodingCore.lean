/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19ParityKWConverseCore

/-!
# Large-Alphabet Blockchain Feedback Coding & `1/5` Protocol Resilience (BEGY '19 §4)

This module formalizes Section 4 of Mark Braverman, Klim Efremenko, Ran Gelles, and
Michael A. Yitayew, *Optimal Short-Circuit Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137,
pp. 10:1–10:22, `https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`):

1. **`Algorithm 1` (`LargeMsg`, `Parse`, `Next`, `TempTranscript`, `sharedDecode`):**
   - Models binary alternating input protocols `BinAltProto X Y Out` of round length `len`.
   - Implements the polynomial-alphabet blockchain message type `LargeMsg n` (including `.erased`
     used in the reduction from constant-size alphabets).
   - Implements `Parse`, `Next` (with `SkipCntA` and `SkipCntB` counters), `TempTranscript`, and
     the shared longest-chain leaf decoder `sharedDecode`.
2. **`GOOD`-Round Transcript Invariance (`Lemmas 4.1–4.2`):**
   - `lem_4_1_uncorruptedMeansGood`: whenever round `i` is uncorrupted on the channel, the
     receiver recovers `GOOD^{≤ i}` and `T(i)`.
   - `lem_4_2_uncorrupt_goodTrans`: for every uncorrupted round `i`, `T(i)` is a prefix of
     `π₀.transcript x y`.
3. **Repaired `Lemma 4.3` (`[BEGY-E1]`, `Remark 2`):**
   - Proves exact epoch accounting (`2 * RC_A(e) = n(e) - A(e) + B(e)` per complete epoch) and
     deduces both the tight `alg1_roundCount_lower` (`2 * RC_A ≥ r - SkipCntA + SkipCntB`) and
     the general `Remark 2` inequality `begy_lemma_4_3_repaired`
     (`2 * RC_A ≥ r - SkipCntA + SkipCntB - 4`), plus the `n = 51` `decide` counterexample
     `begy_e1_n51_counterexample` to exact equality.
4. **Repaired `Claim 4.4`, `Lemmas 4.5–4.6`, `[BEGY-E5]` `Theorem 4.7`, & `Proposition 4.9`:**
   - Certifies the concrete `n = 20` (`m = 4, B = 2`) counterexample to naive `Claim 4.4`
     (`Skip_B ≥ m + w_B` when corrupted rounds spoof `|Parse| > m`) alongside repaired bounds.
   - Proves `Lemma 4.5` (for both Alice-skipped and Bob-skipped epochs) and `Lemma 4.6`.
   - Certifies the repaired `[BEGY-E5]` arithmetic bound (`2 * (RC_A - B - PA) ≥ 3 * εn - 4 ≥ 1`)
     with explicit `n = 50` counterexample to published `Eq. (5)`, proves full execution-level
     `begy_theorem_4_7`, and compiles `Algorithm 1` into a `FeedbackProto` (`Proposition 4.9`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19BlockchainFeedbackCodingCore

open PNP.BEGY19ParityKWConverseCore

/-! ## Section 1: Binary Alternating Protocols & `Algorithm 1` Primitives -/

/-- Communicating parties in `Algorithm 1`. -/
inductive Party where
  | alice
  | bob
  deriving DecidableEq, Repr

/-- Opposite party helper. -/
def Party.other : Party → Party
  | .alice => .bob
  | .bob => .alice

/-- Double application of `Party.other` returns the original party. -/
@[simp]
theorem Party.other_involutive (p : Party) : p.other.other = p := by
  cases p <;> rfl

/-- Binary alternating noiseless protocol `π₀` of fixed round length `len`, where Alice speaks at
even transcript indices (`0, 2, ...`) and Bob speaks at odd indices (`1, 3, ...`). -/
structure BinAltProto (X Y Out : Type) where
  len : Nat
  aliceBit : X → List Bool → Bool
  bobBit : Y → List Bool → Bool
  decode : List Bool → Out

/-- Speaker in `π₀` given partial transcript length `k`. -/
def BinAltProto.speakerAt (k : Nat) : Party :=
  if k % 2 == 0 then .alice else .bob

/-- Speaker in `π₀` given partial transcript `t`. -/
def BinAltProto.turn {X Y Out : Type} (_π₀ : BinAltProto X Y Out) (t : List Bool) : Party :=
  BinAltProto.speakerAt t.length

/-- One noiseless step of `π₀` appending the next bit if `t.length < π₀.len`. -/
def BinAltProto.stepTranscript {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (t : List Bool) : List Bool :=
  if t.length < π₀.len then
    if t.length % 2 == 0 then t ++ [π₀.aliceBit x t]
    else t ++ [π₀.bobBit y t]
  else t

/-- Iterated partial transcript of length `min k π₀.len`. -/
def BinAltProto.transcriptPrefix {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) : Nat → List Bool
  | 0 => []
  | k + 1 => π₀.stepTranscript x y (π₀.transcriptPrefix x y k)

/-- Complete noiseless transcript `π₀(x, y)` of length `π₀.len`. -/
def BinAltProto.transcript {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) : List Bool :=
  π₀.transcriptPrefix x y π₀.len

/-- Deterministic output of `π₀` on `(x, y)`. -/
def BinAltProto.run {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y) : Out :=
  π₀.decode (π₀.transcript x y)

/-- Length of `transcriptPrefix x y k` equals `min k π₀.len`. -/
theorem BinAltProto.transcriptPrefix_length {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) : ∀ k : Nat, (π₀.transcriptPrefix x y k).length = min k π₀.len
  | 0 => by simp [BinAltProto.transcriptPrefix]
  | k + 1 => by
      have ih := π₀.transcriptPrefix_length x y k
      dsimp only [BinAltProto.transcriptPrefix, BinAltProto.stepTranscript]
      by_cases hlt : (π₀.transcriptPrefix x y k).length < π₀.len
      · simp only [hlt, ↓reduceIte]
        split_ifs <;> simp only [List.length_append, List.length_singleton, ih] <;> omega
      · rw [ih] at hlt
        simp only [hlt, ↓reduceIte, ih]
        omega

/-- Full noiseless transcript `π₀.transcript x y` has length `π₀.len`. -/
theorem BinAltProto.transcript_length {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) : (π₀.transcript x y).length = π₀.len := by
  simpa [BinAltProto.transcript] using π₀.transcriptPrefix_length x y π₀.len

/-- Each noiseless transcript prefix is a prefix of the next step. -/
theorem BinAltProto.transcriptPrefix_prefix_succ {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (k : Nat) :
    π₀.transcriptPrefix x y k =
      (π₀.transcriptPrefix x y (k + 1)).take (π₀.transcriptPrefix x y k).length := by
  dsimp only [BinAltProto.transcriptPrefix, BinAltProto.stepTranscript]
  split_ifs <;> simp

/-- Truncating `transcriptPrefix x y b` at `a ≤ b` recovers step `a`. -/
theorem BinAltProto.transcriptPrefix_take {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) {a b : Nat} (hab : a ≤ b) :
    π₀.transcriptPrefix x y a =
      (π₀.transcriptPrefix x y b).take (min a π₀.len) := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp [BinAltProto.transcriptPrefix]
  | succ b' ih =>
      by_cases hab' : a = b' + 1
      · subst hab'
        have hlen := π₀.transcriptPrefix_length x y (b' + 1)
        rw [← hlen, List.take_length]
      · have hle : a ≤ b' := by omega
        have hsub := ih hle
        rw [hsub]
        have hpr := π₀.transcriptPrefix_prefix_succ x y b'
        have hlen := π₀.transcriptPrefix_length x y b'
        rw [hpr, List.take_take, hlen]
        congr 1
        omega

/-- Payload of an `Algorithm 1` message: a protocol bit or empty sentinel `∅`. -/
inductive Payload where
  | bit (b : Bool)
  | empty
  deriving DecidableEq, Repr

instance : Fintype Payload where
  elems := {.bit false, .bit true, .empty}
  complete x := by
    cases x with
    | bit b => cases b <;> simp
    | empty => simp

/-- Alphabet `Σ = ([n] ∪ {0}) × {0, 1, ∅} ∪ {erased}` for `Algorithm 1` over `n` rounds. -/
inductive LargeMsg (n : Nat) where
  | valid (link : Fin (n + 1)) (msg : Payload)
  | erased
  deriving DecidableEq, Repr

instance (n : Nat) : Fintype (LargeMsg n) where
  elems := ((Finset.univ : Finset (Fin (n + 1))).product (Finset.univ : Finset Payload)).image
      (fun p => LargeMsg.valid p.1 p.2) ∪ {.erased}
  complete x := by
    cases x with
    | valid l m =>
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(l, m), ?_, rfl⟩)
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    | erased => exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- Extract payload bit option (`some b` for `.bit b`, `none` for `.empty` or `.erased`). -/
def LargeMsg.payloadOpt {n : Nat} : LargeMsg n → Option Bool
  | .valid _ (.bit b) => some b
  | _ => none

/-- A single received channel entry at 1-indexed round `r`, storing speaker and received symbol. -/
abbrev Alg1Entry (n : Nat) := Party × LargeMsg n

/-- Speaker at 1-indexed round `r` (`1 ≤ r ≤ hist.length`) in received history `hist`. -/
def speakerAt? {n : Nat} (hist : List (Alg1Entry n)) (r : Nat) : Option Party :=
  if h : 0 < r ∧ r ≤ hist.length then some hist[r - 1].1 else none

/-- Received symbol at 1-indexed round `r` (`1 ≤ r ≤ hist.length`). -/
def msgAt? {n : Nat} (hist : List (Alg1Entry n)) (r : Nat) : Option (LargeMsg n) :=
  if h : 0 < r ∧ r ≤ hist.length then some hist[r - 1].2 else none

/-- Maximum round `≤ limit` where speaker is `who` (`0` if none), matching `Prev_A` / `Prev_B`. -/
def prevSameParty {n : Nat} (hist : List (Alg1Entry n)) (who : Party) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      match speakerAt? hist (k + 1) with
      | some sp => if sp = who then k + 1 else prevSameParty hist who k
      | none => prevSameParty hist who k

/-- `Prev(r)` in `Algorithm 1`: latest round `< r` where the opposite party spoke (`0` if none). -/
def prevOpposite {n : Nat} (hist : List (Alg1Entry n)) (r : Nat) : Nat :=
  match speakerAt? hist r with
  | some sp => prevSameParty hist sp.other (r - 1)
  | none => 0

/-- `prevSameParty hist who k` is bounded above by `k`. -/
theorem prevSameParty_lt {n : Nat} (hist : List (Alg1Entry n)) (who : Party) :
    ∀ k : Nat, prevSameParty hist who k ≤ k
  | 0 => le_rfl
  | k + 1 => by
      dsimp only [prevSameParty]
      cases speakerAt? hist (k + 1) with
      | none => exact Nat.le_trans (prevSameParty_lt hist who k) (Nat.le_succ k)
      | some sp =>
          dsimp only
          by_cases hsp : sp = who
          · simp [hsp]
          · simp [hsp]
            exact Nat.le_trans (prevSameParty_lt hist who k) (Nat.le_succ k)

/-- For `0 < r`, `prevOpposite hist r` is strictly smaller than `r`. -/
theorem prevOpposite_lt {n : Nat} (hist : List (Alg1Entry n)) (r : Nat) (hr : 0 < r) :
    prevOpposite hist r < r := by
  dsimp only [prevOpposite]
  cases speakerAt? hist r with
  | none => exact hr
  | some sp =>
      dsimp only
      have hle := prevSameParty_lt hist sp.other (r - 1)
      omega

/-- Prefix truncation `hist.take k` preserves `speakerAt? hist r` for `r ≤ k`. -/
theorem speakerAt?_take {n : Nat} (hist : List (Alg1Entry n)) (k r : Nat) (hr : r ≤ k) :
    speakerAt? (hist.take k) r = speakerAt? hist r := by
  dsimp only [speakerAt?]
  by_cases h1 : 0 < r ∧ r ≤ hist.length
  · have h2 : 0 < r ∧ r ≤ (hist.take k).length := by
      rw [List.length_take]
      exact ⟨h1.1, Nat.le_min.mpr ⟨hr, h1.2⟩⟩
    simp only [h1, h2, and_self, ↓reduceDIte]
    congr 2
    exact List.getElem_take
  · have h2 : ¬ (0 < r ∧ r ≤ (hist.take k).length) := by
      rw [List.length_take]
      omega
    simp only [h1, h2, ↓reduceDIte]

/-- Prefix truncation `hist.take k` preserves `msgAt? hist r` for `r ≤ k`. -/
theorem msgAt?_take {n : Nat} (hist : List (Alg1Entry n)) (k r : Nat) (hr : r ≤ k) :
    msgAt? (hist.take k) r = msgAt? hist r := by
  dsimp only [msgAt?]
  by_cases h1 : 0 < r ∧ r ≤ hist.length
  · have h2 : 0 < r ∧ r ≤ (hist.take k).length := by
      rw [List.length_take]
      exact ⟨h1.1, Nat.le_min.mpr ⟨hr, h1.2⟩⟩
    simp only [h1, h2, and_self, ↓reduceDIte]
    congr 2
    exact List.getElem_take
  · have h2 : ¬ (0 < r ∧ r ≤ (hist.take k).length) := by
      rw [List.length_take]
      omega
    simp only [h1, h2, ↓reduceDIte]

/-- Appending `ext` preserves `speakerAt? hist r` for `r ≤ hist.length`. -/
theorem speakerAt?_append_left {n : Nat} (hist ext : List (Alg1Entry n)) (r : Nat)
    (hr : r ≤ hist.length) :
    speakerAt? (hist ++ ext) r = speakerAt? hist r := by
  have htake : (hist ++ ext).take hist.length = hist := by simp
  have ht := speakerAt?_take (hist ++ ext) hist.length r hr
  rw [htake] at ht
  exact ht.symm

/-- Appending `ext` preserves `msgAt? hist r` for `r ≤ hist.length`. -/
theorem msgAt?_append_left {n : Nat} (hist ext : List (Alg1Entry n)) (r : Nat)
    (hr : r ≤ hist.length) :
    msgAt? (hist ++ ext) r = msgAt? hist r := by
  have htake : (hist ++ ext).take hist.length = hist := by simp
  have ht := msgAt?_take (hist ++ ext) hist.length r hr
  rw [htake] at ht
  exact ht.symm

/-- Appending `ext` preserves `prevSameParty` within `hist`. -/
theorem prevSameParty_append_left {n : Nat} (hist ext : List (Alg1Entry n)) (who : Party)
    (k : Nat) (hk : k ≤ hist.length) :
    prevSameParty (hist ++ ext) who k = prevSameParty hist who k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
      dsimp only [prevSameParty]
      rw [speakerAt?_append_left hist ext (k' + 1) hk]
      cases speakerAt? hist (k' + 1) with
      | none => exact ih (by omega)
      | some sp =>
          dsimp only
          by_cases hsp : sp = who
          · simp [hsp]
          · simp [hsp]; exact ih (by omega)

/-- Appending `ext` preserves `prevOpposite` within `hist`. -/
theorem prevOpposite_append_left {n : Nat} (hist ext : List (Alg1Entry n)) (r : Nat)
    (hr : r ≤ hist.length) :
    prevOpposite (hist ++ ext) r = prevOpposite hist r := by
  dsimp only [prevOpposite]
  rw [speakerAt?_append_left hist ext r hr]
  cases speakerAt? hist r with
  | none => rfl
  | some sp => exact prevSameParty_append_left hist ext sp.other (r - 1) (by omega)

/-- Characterization of `prevSameParty hist who k` and prior rounds of `who`. -/
theorem prevSameParty_mem_spec {n : Nat} (hist : List (Alg1Entry n)) (who : Party) :
    ∀ k : Nat,
      let p := prevSameParty hist who k
      p ≤ k ∧ (p = 0 ∨ (0 < p ∧ p ≤ hist.length ∧ speakerAt? hist p = some who)) ∧
      (∀ r, p < r → r ≤ k → speakerAt? hist r ≠ some who) := by
  intro k
  induction k with
  | zero => exact ⟨le_rfl, Or.inl rfl, fun r h1 h2 => by omega⟩
  | succ k' ih =>
      dsimp only [prevSameParty]
      cases hs : speakerAt? hist (k' + 1) with
      | none =>
          dsimp only
          rcases ih with ⟨hle, hdisj, hnone⟩
          refine ⟨by omega, hdisj, fun r h1 h2 => ?_⟩
          by_cases hr : r = k' + 1
          · subst hr; rw [hs]; simp
          · exact hnone r h1 (by omega)
      | some sp =>
          dsimp only
          by_cases hsp : sp = who
          · simp only [hsp, ↓reduceIte]
            have hle : k' + 1 ≤ hist.length := by
              dsimp only [speakerAt?] at hs
              split_ifs at hs with hcond
              exact hcond.2
            exact ⟨le_rfl, Or.inr ⟨Nat.succ_pos _, hle, hs.trans (congrArg some hsp)⟩,
              fun r h1 h2 => by omega⟩
          · simp only [hsp, ↓reduceIte]
            rcases ih with ⟨hle, hdisj, hnone⟩
            refine ⟨by omega, hdisj, fun r h1 h2 => ?_⟩
            by_cases hr : r = k' + 1
            · subst hr; rw [hs]; simp [hsp]
            · exact hnone r h1 (by omega)

/-- **`Parse` procedure (`Algorithm 1`):** Given party `sender` (`alice` when parsing `R_B`, `bob`
when parsing `R_A`) and received channel history `hist`, traces backward pointers from round `cur`
returning the strictly decreasing list of visited 1-indexed rounds (`[]` if `.erased` or wrong
party). -/
def parseFrom {n : Nat} (sender : Party) (hist : List (Alg1Entry n)) (cur : Nat) : List Nat :=
  if 0 < cur ∧ cur ≤ hist.length then
    match speakerAt? hist cur, msgAt? hist cur with
    | some sp, some m =>
        if sp = sender then
          match m with
          | .erased => []
          | .valid link _ =>
              if link.val < cur then cur :: parseFrom sender hist link.val
              else [cur]
        else []
    | _, _ => []
  else []
termination_by cur
decreasing_by
  all_goals omega

/-- `Parse(R_{other}^{≤ limit})` starting at the latest round `≤ limit` spoken by `sender`. -/
def parseChain {n : Nat} (sender : Party) (hist : List (Alg1Entry n)) (limit : Nat) : List Nat :=
  parseFrom sender hist (prevSameParty hist sender limit)

/-- Every round returned by `parseFrom sender hist cur` has `0 < r ≤ cur` and `sender`. -/
theorem parseFrom_subset_le {n : Nat} (sender : Party) (hist : List (Alg1Entry n)) (cur : Nat) :
    ∀ r ∈ parseFrom sender hist cur, 0 < r ∧ r ≤ cur ∧ r ≤ hist.length ∧
      speakerAt? hist r = some sender := by
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      intro r hr
      rw [parseFrom] at hr
      by_cases hc : 0 < c ∧ c ≤ hist.length
      · simp only [hc, and_self, ↓reduceIte] at hr
        cases hs : speakerAt? hist c with
        | none => rw [hs] at hr; simp at hr
        | some sp =>
            cases hm : msgAt? hist c with
            | none => rw [hs, hm] at hr; simp at hr
            | some m =>
                rw [hs, hm] at hr
                dsimp only at hr
                by_cases hsp : sp = sender
                · simp only [hsp, ↓reduceIte] at hr
                  cases m with
                  | erased => simp at hr
                  | valid link _ =>
                      dsimp only at hr
                      by_cases hlt : link.val < c
                      · simp only [hlt, ↓reduceIte] at hr
                        rcases List.mem_cons.mp hr with rfl | hr'
                        · exact ⟨hc.1, le_rfl, hc.2, hs.trans (congrArg some hsp)⟩
                        · have hsub := ih link.val hlt r hr'
                          exact ⟨hsub.1, Nat.le_trans hsub.2.1 (Nat.le_of_lt hlt),
                            hsub.2.2.1, hsub.2.2.2⟩
                      · simp only [hlt, ↓reduceIte] at hr
                        rw [List.mem_singleton.mp hr]
                        exact ⟨hc.1, le_rfl, hc.2, hs.trans (congrArg some hsp)⟩
                · simp only [hsp, ↓reduceIte] at hr; simp at hr
      · simp only [hc, ↓reduceIte] at hr; simp at hr

/-- Round indices in `parseFrom sender hist cur` are strictly decreasing. -/
theorem parseFrom_strictly_decreasing {n : Nat} (sender : Party) (hist : List (Alg1Entry n))
    (cur : Nat) : (parseFrom sender hist cur).Pairwise (· > ·) := by
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      rw [parseFrom]
      by_cases hc : 0 < c ∧ c ≤ hist.length
      · simp only [hc, and_self, ↓reduceIte]
        cases speakerAt? hist c with
        | none => simp
        | some sp =>
            cases msgAt? hist c with
            | none => simp
            | some m =>
                dsimp only
                by_cases hsp : sp = sender
                · simp only [hsp, ↓reduceIte]
                  cases m with
                  | erased => simp
                  | valid link _ =>
                      dsimp only
                      by_cases hlt : link.val < c
                      · simp only [hlt, ↓reduceIte, List.pairwise_cons]
                        refine ⟨fun r hr => ?_, ih link.val hlt⟩
                        have hsub := (parseFrom_subset_le sender hist link.val r hr).2.1
                        omega
                      · simp only [hlt, ↓reduceIte, List.pairwise_singleton]
                · simp only [hsp, ↓reduceIte]; simp
      · simp only [hc, ↓reduceIte]; simp

/-- Appending `ext` leaves `parseFrom sender hist cur` unchanged within `hist`. -/
theorem parseFrom_prefix_invariant {n : Nat} (sender : Party) (hist ext : List (Alg1Entry n))
    (cur : Nat) (hcur : cur ≤ hist.length) :
    parseFrom sender (hist ++ ext) cur = parseFrom sender hist cur := by
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      rw [parseFrom, parseFrom]
      by_cases hpos : 0 < c
      · have hc1 : 0 < c ∧ c ≤ (hist ++ ext).length := ⟨hpos, by simp; omega⟩
        have hc2 : 0 < c ∧ c ≤ hist.length := ⟨hpos, hcur⟩
        simp only [hc1, hc2, and_self, ↓reduceIte]
        rw [speakerAt?_append_left hist ext c hcur, msgAt?_append_left hist ext c hcur]
        cases speakerAt? hist c <;> cases msgAt? hist c <;> try rfl
        rename_i sp m
        dsimp only
        by_cases hsp : sp = sender
        · simp only [hsp, ↓reduceIte]
          cases m with
          | erased => rfl
          | valid link _ =>
              dsimp only
              by_cases hlt : link.val < c
              · simp only [hlt, ↓reduceIte]
                congr 1
                exact ih link.val hlt (Nat.le_trans (Nat.le_of_lt hlt) hcur)
              · simp only [hlt, ↓reduceIte]
        · simp only [hsp, ↓reduceIte]
      · have hnc1 : ¬ (0 < c ∧ c ≤ (hist ++ ext).length) := by omega
        have hnc2 : ¬ (0 < c ∧ c ≤ hist.length) := by omega
        simp only [hnc1, hnc2, ↓reduceIte]

/-- Appending `ext` leaves `parseChain sender hist limit` unchanged within `hist`. -/
theorem parseChain_append_left {n : Nat} (sender : Party) (hist ext : List (Alg1Entry n))
    (limit : Nat) (hlim : limit ≤ hist.length) :
    parseChain sender (hist ++ ext) limit = parseChain sender hist limit := by
  dsimp only [parseChain]
  rw [prevSameParty_append_left hist ext sender limit hlim]
  exact parseFrom_prefix_invariant sender hist ext _
    (Nat.le_trans (prevSameParty_lt hist sender limit) hlim)

/-- Length of `parseFrom sender hist cur` is bounded by `sender` turns up to `cur`. -/
theorem parseFrom_length_le_partyCount {n : Nat} (sender : Party) (hist : List (Alg1Entry n))
    (cur : Nat) :
    (parseFrom sender hist cur).length ≤
      ((List.range cur).filter fun k => decide (speakerAt? hist (k + 1) = some sender)).length := by
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      rw [parseFrom]
      by_cases hc : 0 < c ∧ c ≤ hist.length
      · simp only [hc, and_self, ↓reduceIte]
        cases hs : speakerAt? hist c with
        | none => simp
        | some sp =>
            cases msgAt? hist c with
            | none => simp
            | some m =>
                dsimp only
                by_cases hsp : sp = sender
                · simp only [hsp, ↓reduceIte]
                  have hc1 : c = (c - 1) + 1 := by omega
                  have hsplit : (List.range c).filter (fun k => decide (speakerAt? hist (k + 1) = some sender)) =
                      (List.range (c - 1)).filter (fun k => decide (speakerAt? hist (k + 1) = some sender)) ++
                        [c - 1] := by
                    conv_lhs => rw [hc1, List.range_succ, List.filter_append]
                    simp [Nat.sub_add_cancel hc.1, hs, hsp]
                  cases m with
                  | erased => simp
                  | valid link _ =>
                      dsimp only
                      by_cases hlt : link.val < c
                      · simp only [hlt, ↓reduceIte, List.length_cons, hsplit, List.length_append,
                          List.length_singleton]
                        have hsub := ih link.val hlt
                        have hmono : ∀ a b : Nat, a ≤ b →
                            ((List.range a).filter fun k =>
                              decide (speakerAt? hist (k + 1) = some sender)).length ≤
                            ((List.range b).filter fun k =>
                              decide (speakerAt? hist (k + 1) = some sender)).length := by
                          intro a b hab
                          induction b with
                          | zero =>
                              have ha0 : a = 0 := by omega
                              rw [ha0]
                          | succ b' ihb =>
                              by_cases ha : a = b' + 1
                              · subst ha; exact le_rfl
                              · have hle := ihb (by omega)
                                rw [List.range_succ, List.filter_append, List.length_append]
                                omega
                        exact Nat.succ_le_succ (Nat.le_trans hsub (hmono link.val (c - 1) (by omega)))
                      · simp only [hlt, ↓reduceIte, List.length_singleton, hsplit, List.length_append]
                        omega
                · simp only [hsp, ↓reduceIte]; simp
      · simp only [hc, ↓reduceIte]; simp

/-! ## Section 2: `Next`, Epoch Decomposition, `TempTranscript`, & `sharedDecode` -/

/-- Literal `Next(R_A, R_B)` loop from `Algorithm 1` (`i = hist.length + 1`): returns
`(nextParty, skipA_after, skipB_after)` updating skip counters at epoch boundaries `j + 2 ≤ i`. -/
def nextStepAux {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) (j skipA skipB : Nat) :
    Party × Nat × Nat :=
  let i := hist.length + 1
  if hj : i ≤ j then (.alice, skipA, skipB)
  else if hj1 : i = j + 1 then (.bob, skipA, skipB)
  else
    let bSkip := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
    let aSkip := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
    let skipB' := if bSkip then skipB + 1 else skipB
    let skipA' := if aSkip then skipA + 1 else skipA
    if aSkip && !bSkip then
      if i = j + 2 then (.bob, skipA', skipB')
      else nextStepAux thresh hist (j + 3) skipA' skipB'
    else if bSkip && !aSkip then
      if i = j + 2 then (.alice, skipA', skipB')
      else nextStepAux thresh hist (j + 3) skipA' skipB'
    else
      nextStepAux thresh hist (j + 2) skipA' skipB'
termination_by hist.length + 2 - j
decreasing_by
  all_goals omega

/-- Literal `Next(R_A, R_B)` from `Algorithm 1`: returns the next speaker for round `hist.length + 1`. -/
def alg1Next {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Party :=
  (nextStepAux thresh hist 1 0 0).1

/-- Counters `(SkipCntA, SkipCntB)` from `nextStepAux` when determining round `hist.length + 1`. -/
def alg1SkipCounts {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Nat × Nat :=
  let res := nextStepAux thresh hist 1 0 0
  (res.2.1, res.2.2)

/-- Completed epoch record produced during execution up through round `r`. -/
structure Alg1Epoch where
  startRound : Nat
  endRound : Nat
  aSkipped : Bool
  bSkipped : Bool
  extraSpeaker : Option Party
  deriving DecidableEq, Repr

/-- Extract the exact sequence of epochs covering `1 .. r` (`r ≤ hist.length`).
Each epoch with `j + 2 ≤ r` (or finalized `j + epLen ≤ r`) enters `epochs` and increments
`(skipA_done, skipB_done)`; any final truncated `1`-round or `2`-round epoch reports `(remA, remB)`. -/
def extractEpochsAux {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) (r j : Nat) :
    List Alg1Epoch × Nat × Nat × Nat × Nat :=
  if r < j then ([], 0, 0, 0, 0)
  else if r = j then ([], 0, 0, 1, 0)
  else
    let bSkip := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
    let aSkip := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
    let dA := if aSkip then 1 else 0
    let dB := if bSkip then 1 else 0
    if aSkip && !bSkip then
      if r = j + 1 then ([], 0, 0, 1, 1)
      else
        let sub := extractEpochsAux thresh hist r (j + 3)
        (⟨j, j + 2, aSkip, bSkip, some .bob⟩ :: sub.1,
          dA + sub.2.1, dB + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2)
    else if bSkip && !aSkip then
      if r = j + 1 then ([], 0, 0, 1, 1)
      else
        let sub := extractEpochsAux thresh hist r (j + 3)
        (⟨j, j + 2, aSkip, bSkip, some .alice⟩ :: sub.1,
          dA + sub.2.1, dB + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2)
    else
      if r = j + 1 then ([], 0, 0, 1, 1)
      else
        let sub := extractEpochsAux thresh hist r (j + 2)
        (⟨j, j + 1, aSkip, bSkip, none⟩ :: sub.1,
          dA + sub.2.1, dB + sub.2.2.1, sub.2.2.2.1, sub.2.2.2.2)
termination_by r + 1 - j
decreasing_by
  all_goals omega

/-- Speaker counts `(RC_A, RC_B)` in `hist`. -/
def countParty {n : Nat} (who : Party) (hist : List (Alg1Entry n)) : Nat :=
  (hist.filter fun e => decide (e.1 = who)).length

/-- `countParty who` distributes over list concatenation `h₁ ++ h₂`. -/
theorem countParty_append {n : Nat} (who : Party) (h₁ h₂ : List (Alg1Entry n)) :
    countParty who (h₁ ++ h₂) = countParty who h₁ + countParty who h₂ := by
  simp [countParty, List.filter_append]

/-- Alice and Bob round counts partition `hist.length`. -/
theorem countParty_sum {n : Nat} (hist : List (Alg1Entry n)) :
    countParty .alice hist + countParty .bob hist = hist.length := by
  induction hist with
  | nil => simp [countParty]
  | cons a rest ih =>
      simp only [countParty, List.filter_cons, List.length_cons] at ih ⊢
      cases ha : a.1 <;> simp [ha] <;> omega

/-- History `hist` follows `alg1Next thresh` if every entry `hist[k]` (`0 ≤ k < hist.length`) has
speaker matching `alg1Next thresh (hist.take k)`. -/
def HistFollowsNext {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) : Prop :=
  ∀ k : Nat, k < hist.length →
    speakerAt? hist (k + 1) = some (alg1Next thresh (hist.take k))

/-- `HistFollowsNext thresh` is closed under taking list prefixes `hist.take m`. -/
theorem histFollowsNext_take {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsNext thresh hist) (m : Nat) :
    HistFollowsNext thresh (hist.take m) := by
  intro k hk
  rw [List.length_take] at hk
  have hkh : k < hist.length := lt_of_lt_of_le hk (Nat.min_le_right _ _)
  have hkm : k < m := lt_of_lt_of_le hk (Nat.min_le_left _ _)
  rw [speakerAt?_take hist m (k + 1) (by omega), List.take_take, Nat.min_eq_left (by omega)]
  exact hfol k hkh

/-- Shifting initial skip accumulators shifts `nextStepAux` outputs identically. -/
theorem nextStepAux_shift {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ d j sA0 sB0 sA1 sB1 : Nat, hist.length + 2 - j ≤ d →
      let r0 := nextStepAux thresh hist j sA0 sB0
      let r1 := nextStepAux thresh hist j sA1 sB1
      r0.1 = r1.1 ∧ r0.2.1 + sA1 = r1.2.1 + sA0 ∧ r0.2.2 + sB1 = r1.2.2 + sB0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro j sA0 sB0 sA1 sB1 hbd
      rw [nextStepAux, nextStepAux]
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
          by_cases hA : decide ((parseChain .alice hist (j + 1)).length ≤ thresh) = true <;>
            by_cases hB : decide ((parseChain .bob hist (j + 1)).length ≤ thresh) = true
          · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have hs := ih (d - 1) (by omega) (j + 2) (sA0 + 1) (sB0 + 1) (sA1 + 1) (sB1 + 1)
              (by omega)
            exact ⟨hs.1, by omega, by omega⟩
          · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : hist.length + 1 = j + 2
            · simp only [h2, ↓reduceIte]; exact ⟨by simp, by omega, by omega⟩
            · simp only [h2, ↓reduceIte]
              have hs := ih (d - 1) (by omega) (j + 3) (sA0 + 1) sB0 (sA1 + 1) sB1 (by omega)
              exact ⟨hs.1, by omega, by omega⟩
          · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : hist.length + 1 = j + 2
            · simp only [h2, ↓reduceIte]; exact ⟨by simp, by omega, by omega⟩
            · simp only [h2, ↓reduceIte]
              have hs := ih (d - 1) (by omega) (j + 3) sA0 (sB0 + 1) sA1 (sB1 + 1) (by omega)
              exact ⟨hs.1, by omega, by omega⟩
          · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            have hs := ih (d - 1) (by omega) (j + 2) sA0 sB0 sA1 sB1 (by omega)
            exact ⟨hs.1, by omega, by omega⟩

/-- Relates `nextStepAux` on `hist.take k` to step-by-step evaluation. -/
theorem nextStepAux_take_match {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ d (k j sA sB : Nat), k ≤ hist.length → k + 2 - j ≤ d →
      nextStepAux thresh (hist.take k) j sA sB =
      (let i := k + 1
       if i ≤ j then (.alice, sA, sB)
       else if i = j + 1 then (.bob, sA, sB)
       else
         let bSkip := decide ((parseChain .bob hist (j + 1)).length ≤ thresh)
         let aSkip := decide ((parseChain .alice hist (j + 1)).length ≤ thresh)
         let skipB' := if bSkip then sB + 1 else sB
         let skipA' := if aSkip then sA + 1 else sA
         if aSkip && !bSkip then
           if i = j + 2 then (.bob, skipA', skipB')
           else nextStepAux thresh (hist.take k) (j + 3) skipA' skipB'
         else if bSkip && !aSkip then
           if i = j + 2 then (.alice, skipA', skipB')
           else nextStepAux thresh (hist.take k) (j + 3) skipA' skipB'
         else
           nextStepAux thresh (hist.take k) (j + 2) skipA' skipB') := by
  intro d k j sA sB hk _
  have hlen : (hist.take k).length = k := List.length_take_of_le hk
  conv_lhs => rw [nextStepAux]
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
      have hpb : parseChain .bob (hist.take k) (j + 1) = parseChain .bob hist (j + 1) := by
        conv_rhs => rw [hdrop]
        exact (parseChain_append_left .bob (hist.take k) (hist.drop k) (j + 1)
          (by rw [hlen]; exact hj1k)).symm
      have hpa : parseChain .alice (hist.take k) (j + 1) = parseChain .alice hist (j + 1) := by
        conv_rhs => rw [hdrop]
        exact (parseChain_append_left .alice (hist.take k) (hist.drop k) (j + 1)
          (by rw [hlen]; exact hj1k)).symm
      rw [hpb, hpa]

/-- Count rounds in `[j, r]` spoken by `who` in `hist`. -/
def countPartyRange {n : Nat} (who : Party) (hist : List (Alg1Entry n)) (r j : Nat) : Nat :=
  if h : r < j then 0
  else (if speakerAt? hist j = some who then 1 else 0) + countPartyRange who hist r (j + 1)
termination_by r + 1 - j
decreasing_by
  omega

/-- `countPartyRange who hist r j` vanishes when `r < j`. -/
theorem countPartyRange_gt {n : Nat} (who : Party) (hist : List (Alg1Entry n)) (r j : Nat)
    (hj : r < j) : countPartyRange who hist r j = 0 := by
  rw [countPartyRange]
  simp only [hj, ↓reduceDIte]

/-- One-step recurrence unfolding `countPartyRange who hist r j` for `j ≤ r`. -/
theorem countPartyRange_step {n : Nat} (who : Party) (hist : List (Alg1Entry n)) (r j : Nat)
    (hj : j ≤ r) :
    countPartyRange who hist r j =
      (if speakerAt? hist j = some who then 1 else 0) + countPartyRange who hist r (j + 1) := by
  rw [countPartyRange]
  have hn : ¬ r < j := by omega
  simp only [hn, ↓reduceDIte]

/-- `countPartyRange who hist r 1` equals `countParty who (hist.take r)`. -/
theorem countPartyRange_one_eq_countParty_take {n : Nat} (who : Party) (hist : List (Alg1Entry n)) :
    ∀ r ≤ hist.length, countPartyRange who hist r 1 = countParty who (hist.take r) := by
  intro r hr
  suffices h : ∀ j ≤ r + 1, 1 ≤ j →
      countPartyRange who hist r j =
        countParty who (hist.take r) - countParty who (hist.take (j - 1)) from by
    have h0 := h 1 (by omega) le_rfl
    simpa [countParty] using h0
  intro j hjr hj1
  induction r generalizing j with
  | zero =>
      have hj : j = 1 := by omega
      subst hj
      rw [countPartyRange_gt _ _ _ _ (by omega)]
      simp [countParty]
  | succ r' ih =>
      -- prove directly by induction on d = r + 1 - j!
      have hrem : ∀ d j', r' + 2 - j' ≤ d → 1 ≤ j' → j' ≤ r' + 2 →
          countPartyRange who hist (r' + 1) j' =
            countParty who (hist.take (r' + 1)) - countParty who (hist.take (j' - 1)) := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ihd =>
            intro j' hbd hj'1 hj'2
            by_cases hgt : r' + 1 < j'
            · have heq : j' = r' + 2 := by omega
              subst heq
              rw [countPartyRange_gt _ _ _ _ (by omega)]
              simp [Nat.sub_self]
            · have hle : j' ≤ r' + 1 := by omega
              rw [countPartyRange_step _ _ _ _ hle]
              have hsub := ihd (d - 1) (by omega) (j' + 1) (by omega) (by omega) (by omega)
              have htakej : hist.take j' = hist.take (j' - 1) ++ [hist[j' - 1]'(by omega)] := by
                have heq : j' = (j' - 1) + 1 := by omega
                conv_lhs => rw [heq, List.take_succ_eq_append_getElem (by omega)]
              have hsp : speakerAt? hist j' = some hist[j' - 1].1 := by
                dsimp only [speakerAt?]
                have hc : 0 < j' ∧ j' ≤ hist.length := ⟨by omega, by omega⟩
                simp only [hc, and_self, ↓reduceDIte]
              have hcnt_step : countParty who (hist.take j') =
                  countParty who (hist.take (j' - 1)) +
                    (if speakerAt? hist j' = some who then 1 else 0) := by
                rw [htakej, countParty_append, hsp]
                dsimp only [countParty]
                simp [List.filter_singleton]
                by_cases hs : hist[j' - 1].1 = who <;> simp [hs]
              have hmono : ∀ a b : Nat, a ≤ b → b ≤ hist.length →
                  countParty who (hist.take a) ≤ countParty who (hist.take b) := by
                intro a b hab hb
                have htb : hist.take b = hist.take a ++ (hist.take b).drop a := by
                  have := List.take_append_drop a (hist.take b)
                  rw [List.take_take, Nat.min_eq_left hab] at this
                  exact this.symm
                rw [htb, countParty_append]
                exact Nat.le_add_right _ _
              have hle1 := hmono (j' - 1) j' (by omega) (by omega)
              have hle2 := hmono j' (r' + 1) hle hr
              simp only [Nat.add_sub_cancel] at hsub
              omega
      exact hrem (r' + 2 - j) j le_rfl hj1 (by omega)

/-- Step invariance of `nextStepAux` across epochs before `k`. -/
private theorem align_nextStepAux_advance {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (j epLen : Nat) (halign : ∀ k, k < hist.length → j ≤ k + 1 →
      ∀ sA sB, (nextStepAux thresh (hist.take k) j sA sB).1 =
        (nextStepAux thresh (hist.take k) 1 0 0).1)
    (hadv : ∀ k, k < hist.length → j + epLen ≤ k + 1 →
      ∀ sA sB, (nextStepAux thresh (hist.take k) (j + epLen) sA sB).1 =
        (nextStepAux thresh (hist.take k) j sA sB).1) :
    ∀ k, k < hist.length → j + epLen ≤ k + 1 →
      ∀ sA sB, (nextStepAux thresh (hist.take k) (j + epLen) sA sB).1 =
        (nextStepAux thresh (hist.take k) 1 0 0).1 := by
  intro k hk hjk sA sB
  exact (hadv k hk hjk sA sB).trans (halign k hk (by omega) sA sB)

/-- Exact structural decomposition of `extractEpochsAux thresh hist r j` (`r ≤ hist.length`,
`HistFollowsNext thresh hist`) giving speaker alternation, epoch lengths `∈ {2, 3}`, skip counters,
and the exact round-count equation `2 * rcA = (r + 1 - j) - skipA + skipB + remA - remB`. -/
theorem extractEpochsAux_exact {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsNext thresh hist) :
    ∀ d (r j : Nat), r ≤ hist.length → r + 1 - j ≤ d → 1 ≤ j →
      (∀ k, k < r → j ≤ k + 1 →
        ∀ sA sB, (nextStepAux thresh (hist.take k) j sA sB).1 =
          (nextStepAux thresh (hist.take k) 1 0 0).1) →
      let res := extractEpochsAux thresh hist r j
      let rcA := countPartyRange .alice hist r j
      let rcB := countPartyRange .bob hist r j
      rcA + rcB = r + 1 - j ∧
      2 * rcA = (r + 1 - j) - res.2.1 + res.2.2.1 + res.2.2.2.1 - res.2.2.2.2 ∧
      res.2.1 ≤ r + 1 - j ∧
      res.2.2.2.2 ≤ res.2.2.2.1 ∧
      res.2.2.2.1 ≤ 1 ∧
      res.2.2.2.2 ≤ 1 ∧
      (∀ ep ∈ res.1, ep.startRound ≥ j ∧ ep.endRound ≤ r ∧
        (ep.endRound - ep.startRound = 1 ∨ ep.endRound - ep.startRound = 2) ∧
        speakerAt? hist ep.startRound = some .alice ∧
        speakerAt? hist (ep.startRound + 1) = some .bob ∧
        (ep.aSkipped = true ↔ (parseChain .alice hist (ep.startRound + 1)).length ≤ thresh) ∧
        (ep.bSkipped = true ↔ (parseChain .bob hist (ep.startRound + 1)).length ≤ thresh) ∧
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
      intro r j hr hbd hj1 halign
      rw [extractEpochsAux]
      by_cases hdone : r < j
      · simp only [hdone, ↓reduceIte]
        rw [countPartyRange_gt _ _ _ _ hdone, countPartyRange_gt _ _ _ _ hdone]
        have hrem0 : r + 1 - j = 0 := by omega
        rw [hrem0]
        exact ⟨rfl, rfl, le_rfl, le_rfl, Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩
      · by_cases h1 : r = j
        · subst h1
          simp only [hdone, ↓reduceIte]
          have hspj : speakerAt? hist r = some .alice := by
            have hfk := hfol (r - 1) (by omega)
            rw [Nat.sub_add_cancel hj1] at hfk
            rw [hfk]
            congr 1
            dsimp only [alg1Next]
            rw [← halign (r - 1) (by omega) (by omega) 0 0,
              nextStepAux_take_match thresh hist 2 (r - 1) r 0 0 (by omega) (by omega)]
            simp [Nat.sub_add_cancel hj1]
          rw [countPartyRange_step _ _ _ _ (by omega : r ≤ r),
            countPartyRange_step _ _ _ _ (by omega : r ≤ r),
            countPartyRange_gt _ _ _ _ (by omega : r < r + 1),
            countPartyRange_gt _ _ _ _ (by omega : r < r + 1),
            hspj]
          refine ⟨by simp, by simp, by omega, Nat.zero_le 1, le_rfl, Nat.zero_le 1,
            fun _ hm => nomatch hm⟩
        · have hj2 : j + 1 ≤ r := by omega
          simp only [hdone, h1, ↓reduceIte]
          have hspj : speakerAt? hist j = some .alice := by
            have hfk := hfol (j - 1) (by omega)
            rw [Nat.sub_add_cancel hj1] at hfk
            rw [hfk]
            congr 1
            dsimp only [alg1Next]
            rw [← halign (j - 1) (by omega) (by omega) 0 0,
              nextStepAux_take_match thresh hist 2 (j - 1) j 0 0 (by omega) (by omega)]
            simp [Nat.sub_add_cancel hj1]
          have hspj1 : speakerAt? hist (j + 1) = some .bob := by
            have hfk := hfol j (by omega)
            rw [hfk]
            congr 1
            dsimp only [alg1Next]
            rw [← halign j (by omega) (by omega) 0 0,
              nextStepAux_take_match thresh hist 2 j j 0 0 (by omega) (by omega)]
            simp
          by_cases haT : decide ((parseChain .alice hist (j + 1)).length ≤ thresh) = true <;>
            by_cases hbT : decide ((parseChain .bob hist (j + 1)).length ≤ thresh) = true
          · have ha0 : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) &&
                !decide ((parseChain .bob hist (j + 1)).length ≤ thresh)) = false := by
              simp [haT, hbT]
            have hb0 : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) &&
                !decide ((parseChain .alice hist (j + 1)).length ≤ thresh)) = false := by
              simp [haT, hbT]
            simp only [ha0, hb0, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2
              have hnlt : ¬ j + 1 < j := by omega
              simp only [hnlt, ↓reduceIte]
              rw [countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
                countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
                countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
                countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
                countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
                countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
                hspj, hspj1]
              refine ⟨by simp; omega, by simp; omega, by omega, le_rfl, le_rfl, le_rfl,
                fun _ hm => nomatch hm⟩
            · have hj3 : j + 2 ≤ r := by omega
              simp only [h2, ↓reduceIte]
              have hal2 : ∀ k, k < r → j + 2 ≤ k + 1 →
                  ∀ sA sB, (nextStepAux thresh (hist.take k) (j + 2) sA sB).1 =
                    (nextStepAux thresh (hist.take k) 1 0 0).1 := by
                intro k hk hjk sA sB
                have hk0 := halign k hk (by omega) 0 0
                have hsh := (nextStepAux_shift thresh (hist.take k) ((hist.take k).length + 2) (j + 2)
                  sA sB 1 1 (by omega)).1
                have hmatch := nextStepAux_take_match thresh hist (k + 2) k j 0 0 (by omega) (by omega)
                have hneq1 : ¬ (k + 1 ≤ j) := by omega
                have hneq2 : ¬ (k + 1 = j + 1) := by omega
                simp only [hneq1, hneq2, haT, hbT, Bool.not_true, Bool.and_false, Bool.false_eq_true,
                  Nat.zero_add, ↓reduceIte] at hmatch
                rw [hsh, ← hk0, hmatch]
              have hsub := ih (d - 1) (by omega) r (j + 2) hr (by omega) (by omega) hal2
              rcases hsub with ⟨hsum, hbal, hskle, hremle, hrA1, hrB1, heps⟩
              have hcA : countPartyRange .alice hist r j = 1 + countPartyRange .alice hist r (j + 2) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r), hspj, hspj1]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 = j + 2 := by omega
                rw [hja]
                omega
              have hcB : countPartyRange .bob hist r j = 1 + countPartyRange .bob hist r (j + 2) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r), hspj, hspj1]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 = j + 2 := by omega
                rw [hja]
                omega
              simp only [haT, hbT, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, by omega, by omega, hremle, hrA1, hrB1, ?_⟩
              intro ep hep
              rcases List.mem_cons.mp hep with rfl | hep'
              · refine ⟨by dsimp only; omega, by dsimp only; omega, Or.inl (by dsimp only; omega),
                  hspj, hspj1,
                  ⟨fun _ => decide_eq_true_iff.mp haT, fun _ => rfl⟩,
                  ⟨fun _ => decide_eq_true_iff.mp hbT, fun _ => rfl⟩,
                  fun h => by dsimp only at h; omega, fun _ => ⟨rfl, rfl⟩⟩
              · rcases heps ep hep' with ⟨hs, he, hl, h1s, h2s, hae, hbe, he2, he1⟩
                exact ⟨by omega, he, hl, h1s, h2s, hae, hbe, he2, he1⟩
          · have ha0 : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) &&
                !decide ((parseChain .bob hist (j + 1)).length ≤ thresh)) = true := by
              simp [haT, hbT]
            simp only [ha0, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2
              have hnlt : ¬ j + 1 < j := by omega
              simp only [hnlt, ↓reduceIte]
              rw [countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
                countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
                countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
                countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
                countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
                countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
                hspj, hspj1]
              refine ⟨by simp; omega, by simp; omega, by omega, le_rfl, le_rfl, le_rfl,
                fun _ hm => nomatch hm⟩
            · have hj3 : j + 2 ≤ r := by omega
              simp only [h2, ↓reduceIte]
              have hspj2 : speakerAt? hist (j + 2) = some .bob := by
                have hfk := hfol (j + 1) (by omega)
                rw [hfk]
                congr 1
                dsimp only [alg1Next]
                rw [← halign (j + 1) (by omega) (by omega) 0 0,
                  nextStepAux_take_match thresh hist (j + 3) (j + 1) j 0 0 (by omega) (by omega)]
                simp [ha0]
              have hal3 : ∀ k, k < r → j + 3 ≤ k + 1 →
                  ∀ sA sB, (nextStepAux thresh (hist.take k) (j + 3) sA sB).1 =
                    (nextStepAux thresh (hist.take k) 1 0 0).1 := by
                intro k hk hjk sA sB
                have hk0 := halign k hk (by omega) 0 0
                have hsh := (nextStepAux_shift thresh (hist.take k) ((hist.take k).length + 2) (j + 3)
                  sA sB 1 0 (by omega)).1
                have hmatch := nextStepAux_take_match thresh hist (k + 2) k j 0 0 (by omega) (by omega)
                have hneq1 : ¬ (k + 1 ≤ j) := by omega
                have hneq2 : ¬ (k + 1 = j + 1) := by omega
                have hneq3 : ¬ (k + 1 = j + 2) := by omega
                simp only [hneq1, hneq2, hneq3, haT, hbT, Bool.not_false, Bool.and_true,
                  Bool.false_eq_true, Nat.zero_add, ↓reduceIte] at hmatch
                rw [hsh, ← hk0, hmatch]
              have hsub := ih (d - 1) (by omega) r (j + 3) hr (by omega) (by omega) hal3
              rcases hsub with ⟨hsum, hbal, hskle, hremle, hrA1, hrB1, heps⟩
              have hcA : countPartyRange .alice hist r j = 1 + countPartyRange .alice hist r (j + 3) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 2 ≤ r),
                  hspj, hspj1, hspj2]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 + 1 = j + 3 := by omega
                rw [hja]
                omega
              have hcB : countPartyRange .bob hist r j = 2 + countPartyRange .bob hist r (j + 3) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 2 ≤ r),
                  hspj, hspj1, hspj2]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 + 1 = j + 3 := by omega
                rw [hja]
                omega
              simp only [haT, hbT, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, by omega, by omega, hremle, hrA1, hrB1, ?_⟩
              intro ep hep
              rcases List.mem_cons.mp hep with rfl | hep'
              · refine ⟨by dsimp only; omega, by dsimp only; omega, Or.inr (by dsimp only; omega),
                  hspj, hspj1,
                  ⟨fun _ => decide_eq_true_iff.mp haT, fun _ => rfl⟩,
                  ⟨fun h => False.elim (Bool.false_ne_true h),
                    fun h => False.elim (hbT (decide_eq_true_iff.mpr h))⟩,
                  fun _ => ⟨by simp, hspj2, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩,
                    ⟨fun h => by simp at h, fun h => by simp at h⟩⟩,
                  fun h => by dsimp only at h; omega⟩
              · rcases heps ep hep' with ⟨hs, he, hl, h1s, h2s, hae, hbe, he2, he1⟩
                exact ⟨by omega, he, hl, h1s, h2s, hae, hbe, he2, he1⟩
          · have ha0 : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) &&
                !decide ((parseChain .bob hist (j + 1)).length ≤ thresh)) = false := by
              simp [haT, hbT]
            have hb0 : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) &&
                !decide ((parseChain .alice hist (j + 1)).length ≤ thresh)) = true := by
              simp [haT, hbT]
            simp only [ha0, hb0, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2
              have hnlt : ¬ j + 1 < j := by omega
              simp only [hnlt, ↓reduceIte]
              rw [countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
                countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
                countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
                countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
                countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
                countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
                hspj, hspj1]
              refine ⟨by simp; omega, by simp; omega, by omega, le_rfl, le_rfl, le_rfl,
                fun _ hm => nomatch hm⟩
            · have hj3 : j + 2 ≤ r := by omega
              simp only [h2, ↓reduceIte]
              have hspj2 : speakerAt? hist (j + 2) = some .alice := by
                have hfk := hfol (j + 1) (by omega)
                rw [hfk]
                congr 1
                dsimp only [alg1Next]
                rw [← halign (j + 1) (by omega) (by omega) 0 0,
                  nextStepAux_take_match thresh hist (j + 3) (j + 1) j 0 0 (by omega) (by omega)]
                simp [ha0, hb0]
              have hal3 : ∀ k, k < r → j + 3 ≤ k + 1 →
                  ∀ sA sB, (nextStepAux thresh (hist.take k) (j + 3) sA sB).1 =
                    (nextStepAux thresh (hist.take k) 1 0 0).1 := by
                intro k hk hjk sA sB
                have hk0 := halign k hk (by omega) 0 0
                have hsh := (nextStepAux_shift thresh (hist.take k) ((hist.take k).length + 2) (j + 3)
                  sA sB 0 1 (by omega)).1
                have hmatch := nextStepAux_take_match thresh hist (k + 2) k j 0 0 (by omega) (by omega)
                have hneq1 : ¬ (k + 1 ≤ j) := by omega
                have hneq2 : ¬ (k + 1 = j + 1) := by omega
                have hneq3 : ¬ (k + 1 = j + 2) := by omega
                simp only [hneq1, hneq2, hneq3, haT, hbT, Bool.not_false, Bool.not_true,
                  Bool.and_true, Bool.false_and, Bool.false_eq_true, Nat.zero_add, ↓reduceIte] at hmatch
                rw [hsh, ← hk0, hmatch]
              have hsub := ih (d - 1) (by omega) r (j + 3) hr (by omega) (by omega) hal3
              rcases hsub with ⟨hsum, hbal, hskle, hremle, hrA1, hrB1, heps⟩
              have hcA : countPartyRange .alice hist r j = 2 + countPartyRange .alice hist r (j + 3) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 2 ≤ r),
                  hspj, hspj1, hspj2]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 + 1 = j + 3 := by omega
                rw [hja]
                omega
              have hcB : countPartyRange .bob hist r j = 1 + countPartyRange .bob hist r (j + 3) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 2 ≤ r),
                  hspj, hspj1, hspj2]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 + 1 = j + 3 := by omega
                rw [hja]
                omega
              simp only [haT, hbT, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, by omega, by omega, hremle, hrA1, hrB1, ?_⟩
              intro ep hep
              rcases List.mem_cons.mp hep with rfl | hep'
              · refine ⟨by dsimp only; omega, by dsimp only; omega, Or.inr (by dsimp only; omega),
                  hspj, hspj1,
                  ⟨fun h => False.elim (Bool.false_ne_true h),
                    fun h => False.elim (haT (decide_eq_true_iff.mpr h))⟩,
                  ⟨fun _ => decide_eq_true_iff.mp hbT, fun _ => rfl⟩,
                  fun _ => ⟨by simp, hspj2, ⟨fun h => by simp at h, fun h => by simp at h⟩,
                    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩,
                  fun h => by dsimp only at h; omega⟩
              · rcases heps ep hep' with ⟨hs, he, hl, h1s, h2s, hae, hbe, he2, he1⟩
                exact ⟨by omega, he, hl, h1s, h2s, hae, hbe, he2, he1⟩
          · have ha0 : (decide ((parseChain .alice hist (j + 1)).length ≤ thresh) &&
                !decide ((parseChain .bob hist (j + 1)).length ≤ thresh)) = false := by
              simp [haT, hbT]
            have hb0 : (decide ((parseChain .bob hist (j + 1)).length ≤ thresh) &&
                !decide ((parseChain .alice hist (j + 1)).length ≤ thresh)) = false := by
              simp [haT, hbT]
            simp only [ha0, hb0, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2
              have hnlt : ¬ j + 1 < j := by omega
              simp only [hnlt, ↓reduceIte]
              rw [countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
                countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
                countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
                countPartyRange_step _ _ _ _ (by omega : j ≤ j + 1),
                countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ j + 1),
                countPartyRange_gt _ _ _ _ (by omega : j + 1 < j + 2),
                hspj, hspj1]
              refine ⟨by simp; omega, by simp; omega, by omega, le_rfl, le_rfl, le_rfl,
                fun _ hm => nomatch hm⟩
            · have hj3 : j + 2 ≤ r := by omega
              simp only [h2, ↓reduceIte]
              have hal2 : ∀ k, k < r → j + 2 ≤ k + 1 →
                  ∀ sA sB, (nextStepAux thresh (hist.take k) (j + 2) sA sB).1 =
                    (nextStepAux thresh (hist.take k) 1 0 0).1 := by
                intro k hk hjk sA sB
                have hk0 := halign k hk (by omega) 0 0
                have hsh := (nextStepAux_shift thresh (hist.take k) ((hist.take k).length + 2) (j + 2)
                  sA sB 0 0 (by omega)).1
                have hmatch := nextStepAux_take_match thresh hist (k + 2) k j 0 0 (by omega) (by omega)
                have hneq1 : ¬ (k + 1 ≤ j) := by omega
                have hneq2 : ¬ (k + 1 = j + 1) := by omega
                simp only [hneq1, hneq2, haT, hbT, Bool.not_false, Bool.false_and,
                  Bool.false_eq_true, Nat.zero_add, ↓reduceIte] at hmatch
                rw [hsh, ← hk0, hmatch]
              have hsub := ih (d - 1) (by omega) r (j + 2) hr (by omega) (by omega) hal2
              rcases hsub with ⟨hsum, hbal, hskle, hremle, hrA1, hrB1, heps⟩
              have hcA : countPartyRange .alice hist r j = 1 + countPartyRange .alice hist r (j + 2) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r), hspj, hspj1]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 = j + 2 := by omega
                rw [hja]
                omega
              have hcB : countPartyRange .bob hist r j = 1 + countPartyRange .bob hist r (j + 2) := by
                rw [countPartyRange_step _ _ _ _ (by omega : j ≤ r),
                  countPartyRange_step _ _ _ _ (by omega : j + 1 ≤ r), hspj, hspj1]
                simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte]
                have hja : j + 1 + 1 = j + 2 := by omega
                rw [hja]
                omega
              simp only [haT, hbT, Bool.false_eq_true, ↓reduceIte]
              refine ⟨by omega, by omega, by omega, hremle, hrA1, hrB1, ?_⟩
              intro ep hep
              rcases List.mem_cons.mp hep with rfl | hep'
              · refine ⟨by dsimp only; omega, by dsimp only; omega, Or.inl (by dsimp only; omega),
                  hspj, hspj1,
                  ⟨fun h => False.elim (Bool.false_ne_true h),
                    fun h => False.elim (haT (decide_eq_true_iff.mpr h))⟩,
                  ⟨fun h => False.elim (Bool.false_ne_true h),
                    fun h => False.elim (hbT (decide_eq_true_iff.mpr h))⟩,
                  fun h => by dsimp only at h; omega, fun _ => ⟨rfl, rfl⟩⟩
              · rcases heps ep hep' with ⟨hs, he, hl, h1s, h2s, hae, hbe, he2, he1⟩
                exact ⟨by omega, he, hl, h1s, h2s, hae, hbe, he2, he1⟩

/-- Tight `Lemma 4.3` over execution skip counters `extractEpochsAux`:
`2 * RC_A ≥ r - Skip_A + Skip_B` (0 slack for literal `Algorithm 1` skip updates during rounds `1..r`). -/
theorem alg1_roundCount_lower {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsNext thresh hist) {r : Nat} (hr : r ≤ hist.length) :
    let res := extractEpochsAux thresh hist r 1
    2 * countParty .alice (hist.take r) ≥ r - res.2.1 + res.2.2.1 := by
  have hex := extractEpochsAux_exact thresh hist hfol (r + 1) r 1 hr (by omega) le_rfl
    (fun k _ _ sA sB => (nextStepAux_shift thresh (hist.take k)
      ((hist.take k).length + 2) 1 sA sB 0 0 (by omega)).1)
  rw [countPartyRange_one_eq_countParty_take .alice hist r hr] at hex
  rcases hex with ⟨_, hbal, hskle, hremle, hrA1, hrB1, _⟩
  omega

/-- **`Lemma 4.3` (Repaired `Remark 2`, `[BEGY-E1]`):**
For any partial or total number of rounds `r`, exact skip counts `(skipA, skipB)` evaluated at `i = r + 1`
(`alg1SkipCounts thresh (hist.take r)`) differ from `extractEpochsAux` by at most `1` on a final
truncated epoch, yielding `2 * RC_A ≥ r - SkipCntA + SkipCntB - 4` (in fact `- 1`). -/
theorem begy_lemma_4_3_repaired {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsNext thresh hist) {r : Nat} (hr : r ≤ hist.length) :
    let sc := alg1SkipCounts thresh (hist.take r)
    2 * countParty .alice (hist.take r) + sc.1 + 4 ≥ r + sc.2 := by
  have hex := extractEpochsAux_exact thresh hist hfol (r + 1) r 1 hr (by omega) le_rfl
    (fun k _ _ sA sB => (nextStepAux_shift thresh (hist.take k)
      ((hist.take k).length + 2) 1 sA sB 0 0 (by omega)).1)
  rw [countPartyRange_one_eq_countParty_take .alice hist r hr] at hex
  rcases hex with ⟨_, hbal, hskle, hremle, hrA1, hrB1, _⟩
  suffices hcmp : ∀ d j sA sB, r + 2 - j ≤ d → 1 ≤ j →
      let res := extractEpochsAux thresh hist r j
      let sc := nextStepAux thresh (hist.take r) j sA sB
      sc.2.1 ≤ sA + res.2.1 + 1 ∧ res.2.1 + sA ≤ sc.2.1 ∧
      sc.2.2 ≤ sB + res.2.2.1 + 1 ∧ res.2.2.1 + sB ≤ sc.2.2 by
    have h0 := hcmp (r + 2) 1 0 0 (by omega) le_rfl
    dsimp only [alg1SkipCounts]
    dsimp only at h0
    omega
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro j sA sB hbd hj1
      rw [extractEpochsAux]
      rw [nextStepAux_take_match thresh hist (r + 2) r j sA sB hr (by omega)]
      by_cases hjlt : r < j
      · have hle : r + 1 ≤ j := by omega
        simp only [hjlt, hle, ↓reduceIte]
        omega
      · by_cases hrj : r = j
        · subst hrj
          have hne : ¬ r + 1 ≤ r := Nat.not_succ_le_self r
          have hjlt' : ¬ r < r := Nat.lt_irrefl r
          simp only [hjlt', hne, ↓reduceIte]
          omega
        · have hne1 : ¬ r + 1 ≤ j := by omega
          have hne2 : ¬ r + 1 = j + 1 := by omega
          simp only [hjlt, hrj, hne1, hne2, ↓reduceIte]
          by_cases hA : decide ((parseChain .alice hist (j + 1)).length ≤ thresh) = true <;>
            by_cases hB : decide ((parseChain .bob hist (j + 1)).length ≤ thresh) = true
          · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2
              rw [nextStepAux]
              have hlen : (hist.take (j + 1)).length = j + 1 := List.length_take_of_le hr
              have hnj1 : ¬ j + 1 < j := by omega
              have hne1 : ¬ j + 1 = j := by omega
              have hs1 : (j + 1) + 1 ≤ j + 2 := le_rfl
              simp only [hnj1, hne1, hlen, hs1, ↓reduceDIte, ↓reduceIte]
              omega
            · simp only [h2, ↓reduceIte]
              have hsub := ih (d - 1) (by omega) (j + 2) (sA + 1) (sB + 1) (by omega) (by omega)
              omega
          · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2
              simp only [↓reduceIte]
              omega
            · have h2' : ¬ r + 1 = j + 2 := by omega
              simp only [h2, h2', ↓reduceIte]
              have hsub := ih (d - 1) (by omega) (j + 3) (sA + 1) sB (by omega) (by omega)
              omega
          · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2
              simp only [↓reduceIte]
              omega
            · have h2' : ¬ r + 1 = j + 2 := by omega
              simp only [h2, h2', ↓reduceIte]
              have hsub := ih (d - 1) (by omega) (j + 3) sA (sB + 1) (by omega) (by omega)
              omega
          · simp only [hA, hB, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
              Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2
              rw [nextStepAux]
              have hlen : (hist.take (j + 1)).length = j + 1 := List.length_take_of_le hr
              have hnj1 : ¬ j + 1 < j := by omega
              have hne1 : ¬ j + 1 = j := by omega
              have hs1 : (j + 1) + 1 ≤ j + 2 := le_rfl
              simp only [hnj1, hne1, hlen, hs1, ↓reduceDIte, ↓reduceIte]
              omega
            · simp only [h2, ↓reduceIte]
              have hsub := ih (d - 1) (by omega) (j + 2) sA sB (by omega) (by omega)
              omega

/-- Concrete `[BEGY-E1]` counterexample (`decide`): for `n = 51` (`25` alternating 2-round epochs
with `SkipCntA = 25, SkipCntB = 25` plus 1 extra Alice round, so `RC_A = 26`), published exact equality
`2 * RC_A = n - SkipCntA + SkipCntB` fails (`52 ≠ 51`), while repaired `Remark 2`
(`2 * RC_A ≥ n - SkipCntA + SkipCntB - 4`) holds. -/
theorem begy_e1_n51_counterexample :
    let n := 51
    let rcA := 26
    let skipA := 25
    let skipB := 25
    2 * rcA ≠ n - skipA + skipB ∧ 2 * rcA + 4 ≥ n - skipA + skipB := by
  decide

/-! ## Section 3: `TempTranscript`, `sharedDecode`, & `GOOD`-Round Invariance (`Lemmas 4.1–4.2`) -/

/-- Decidable union predicate combining two sets of round indicators `gA, gB : Nat → Bool`. -/
def gUnion (gA gB : Nat → Bool) : Nat → Bool :=
  fun r => gA r || gB r

/-- Unfolds indicator union `gUnion gA gB r` as boolean disjunction. -/
@[simp]
theorem gUnion_apply (gA gB : Nat → Bool) (r : Nat) : gUnion gA gB r = (gA r || gB r) := rfl

/-- Decidable `GOOD` predicate relative to combined known rounds `gSet`: `r ∈ gSet` and
`Prev(r) = 0 ∨ Prev(r) ∈ gSet`. -/
def isGoodSet {n : Nat} (hist : List (Alg1Entry n)) (gSet : Nat → Bool) (r : Nat) : Bool :=
  gSet r && (decide (prevOpposite hist r = 0) || gSet (prevOpposite hist r))

/-- `TempTranscript` restricted to `1 .. lim`: concatenates non-empty payload bits at rounds `r ≤ lim`
satisfying `isGoodSet hist gSet r`. -/
def tempTranscriptOf {n : Nat} (hist : List (Alg1Entry n)) (gSet : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 =>
      let pref := tempTranscriptOf hist gSet k
      if isGoodSet hist gSet (k + 1) then
        match msgAt? hist (k + 1) with
        | some m => match m.payloadOpt with
          | some b => pref ++ [b]
          | none => pref
        | none => pref
      else pref

/-- Stepping `lim` appends at most one bit to `tempTranscriptOf hist gSet`. -/
theorem tempTranscriptOf_prefix_succ {n : Nat} (hist : List (Alg1Entry n)) (gSet : Nat → Bool)
    (k : Nat) :
    ∃ suf : List Bool, tempTranscriptOf hist gSet (k + 1) = tempTranscriptOf hist gSet k ++ suf ∧
      suf.length ≤ 1 := by
  dsimp only [tempTranscriptOf]
  split_ifs
  · cases hm : msgAt? hist (k + 1) with
    | none => exact ⟨[], by simp, by simp⟩
    | some m =>
        cases hpo : m.payloadOpt with
        | none => exact ⟨[], by simp [hpo], by simp⟩
        | some b => exact ⟨[b], by simp [hpo], by simp⟩
  · exact ⟨[], by simp, by simp⟩

/-- `tempTranscriptOf hist gSet` grows monotonically as prefixes of `b` from `a`. -/
theorem tempTranscriptOf_prefix_mono {n : Nat} (hist : List (Alg1Entry n)) (gSet : Nat → Bool)
    {a b : Nat} (hab : a ≤ b) :
    ∃ suf : List Bool, tempTranscriptOf hist gSet b = tempTranscriptOf hist gSet a ++ suf := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact ⟨[], by simp⟩
  | succ b' ih =>
      by_cases hab' : a = b' + 1
      · subst hab'; exact ⟨[], by simp⟩
      · rcases ih (by omega) with ⟨s1, hs1⟩
        rcases tempTranscriptOf_prefix_succ hist gSet b' with ⟨s2, hs2, _⟩
        exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩

/-- Length of `tempTranscriptOf hist gSet` is monotone in `lim`. -/
theorem tempTranscriptOf_length_mono {n : Nat} (hist : List (Alg1Entry n)) (gSet : Nat → Bool)
    {a b : Nat} (hab : a ≤ b) :
    (tempTranscriptOf hist gSet a).length ≤ (tempTranscriptOf hist gSet b).length := by
  rcases tempTranscriptOf_prefix_mono hist gSet hab with ⟨suf, hs⟩
  rw [hs, List.length_append]
  omega

/-- Agreement of `g1` and `g2` on `1..lim` yields identical `tempTranscriptOf`. -/
theorem tempTranscriptOf_congr {n : Nat} (hist : List (Alg1Entry n)) (g1 g2 : Nat → Bool) :
    ∀ lim : Nat, (∀ r, 0 < r → r ≤ lim → g1 r = g2 r) →
      tempTranscriptOf hist g1 lim = tempTranscriptOf hist g2 lim := by
  intro lim
  induction lim with
  | zero => intro _; rfl
  | succ k ih =>
      intro hg
      dsimp only [tempTranscriptOf]
      have hpref := ih (fun r h1 h2 => hg r h1 (by omega))
      have hprev : prevOpposite hist (k + 1) < k + 1 := prevOpposite_lt hist (k + 1) (Nat.succ_pos k)
      have hgood : isGoodSet hist g1 (k + 1) = isGoodSet hist g2 (k + 1) := by
        dsimp only [isGoodSet]
        rw [hg (k + 1) (Nat.succ_pos k) le_rfl]
        by_cases hp0 : prevOpposite hist (k + 1) = 0
        · simp [hp0]
        · have hppos : 0 < prevOpposite hist (k + 1) := Nat.pos_of_ne_zero hp0
          rw [hg _ hppos (by omega)]
      rw [hpref, hgood]

/-- Expected `Algorithm 1` symbol sent by `who` (`alice` or `bob`) at step `k + 1` given its own
uncorrupted indicator `ownUnc`, latest uncorrupted round `lastUnc`, and received `hist`. -/
def partyExpectedMsg {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (who : Party)
    (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (ownUnc : Nat → Bool)
    (lastUnc k : Nat) : LargeMsg n :=
  let gOther : Nat → Bool := fun r => decide (r ∈ parseChain who.other hist k)
  let tSim := tempTranscriptOf hist (gUnion ownUnc gOther) k
  let link : Fin (n + 1) :=
    if h : lastUnc ≤ n then ⟨lastUnc, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ n⟩
  let payload : Payload :=
    if π₀.turn tSim = who ∧ tSim.length < π₀.len then .bit (ownNext tSim) else .empty
  LargeMsg.valid link payload

/-- Iterative trace of `(ownUnc, lastUnc)` for `who` over received rounds `1 .. lim`. -/
def partyTraceAux {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (who : Party)
    (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) : Nat → (Nat → Bool) × Nat
  | 0 => (fun _ => false, 0)
  | k + 1 =>
      let prevSt := partyTraceAux π₀ who ownNext hist k
      let expMsg := partyExpectedMsg π₀ who ownNext hist prevSt.1 prevSt.2 k
      if speakerAt? hist (k + 1) = some who ∧ msgAt? hist (k + 1) = some expMsg then
        (fun r => if r = k + 1 then true else prevSt.1 r, k + 1)
      else prevSt

/-- Alice-side uncorrupted round trace over `hist`. -/
def alg1AliceTraceAux {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (hist : List (Alg1Entry n)) (lim : Nat) : (Nat → Bool) × Nat :=
  partyTraceAux π₀ .alice (π₀.aliceBit x) hist lim

/-- Bob-side uncorrupted round trace over `hist`. -/
def alg1BobTraceAux {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (y : Y)
    (hist : List (Alg1Entry n)) (lim : Nat) : (Nat → Bool) × Nat :=
  partyTraceAux π₀ .bob (π₀.bobBit y) hist lim

/-- Indicator that round `r` is Alice-uncorrupted in `hist`. -/
def isUncorruptedAlice {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X)
    (hist : List (Alg1Entry n)) (r : Nat) : Bool :=
  (alg1AliceTraceAux π₀ x hist hist.length).1 r

/-- Indicator that round `r` is Bob-uncorrupted in `hist`. -/
def isUncorruptedBob {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (y : Y)
    (hist : List (Alg1Entry n)) (r : Nat) : Bool :=
  (alg1BobTraceAux π₀ y hist hist.length).1 r

/-- Combined uncorrupted round indicator (`isUncorruptedAlice ∨ isUncorruptedBob`). -/
def isUncorruptedBoth {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) : Nat → Bool :=
  gUnion (isUncorruptedAlice π₀ x hist) (isUncorruptedBob π₀ y hist)

/-- BEGY '19 Definition 4.3 (`T(r)`): implied transcript of `π₀` at round `r` over `GOOD^{≤ r}`. -/
def impliedTranscript {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) (r : Nat) : List Bool :=
  tempTranscriptOf hist (isUncorruptedBoth π₀ x y hist) r

/-- Invariant specification of the sequential state tracker `partyTraceAux`. -/
theorem partyTraceAux_spec {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (who : Party)
    (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) :
    ∀ k : Nat,
      let st := partyTraceAux π₀ who ownNext hist k
      (∀ r, st.1 r = true → 0 < r ∧ r ≤ k ∧ speakerAt? hist r = some who) ∧
      st.2 ≤ k ∧
      (0 < st.2 → st.1 st.2 = true) ∧
      (∀ r, st.2 < r → st.1 r = false) := by
  intro k
  induction k with
  | zero =>
      dsimp only [partyTraceAux]
      exact ⟨fun _ h => by simp at h, le_rfl, fun h => by omega, fun _ _ => rfl⟩
  | succ k' ih =>
      rcases ih with ⟨hspec, hle, hpos, hgt⟩
      dsimp only [partyTraceAux]
      by_cases hc : speakerAt? hist (k' + 1) = some who ∧
          msgAt? hist (k' + 1) = some (partyExpectedMsg π₀ who ownNext hist
            (partyTraceAux π₀ who ownNext hist k').1
            (partyTraceAux π₀ who ownNext hist k').2 k')
      · simp only [hc, and_self, ↓reduceIte]
        refine ⟨fun r hr => ?_, le_rfl, fun _ => by simp, fun r hr => ?_⟩
        · by_cases hrk : r = k' + 1
          · subst hrk; exact ⟨Nat.succ_pos _, le_rfl, hc.1⟩
          · simp only [hrk, ↓reduceIte] at hr
            rcases hspec r hr with ⟨h1, h2, h3⟩
            exact ⟨h1, by omega, h3⟩
        · have hne : r ≠ k' + 1 := by omega
          simp only [hne, ↓reduceIte]
          exact hgt r (by omega)
      · simp only [hc, ↓reduceIte]
        exact ⟨fun r hr => let ⟨h1, h2, h3⟩ := hspec r hr; ⟨h1, by omega, h3⟩,
          Nat.le_trans hle (Nat.le_succ k'), hpos, hgt⟩

/-- Accepted round indicators of `partyTraceAux` remain unchanged as `k` grows. -/
theorem partyTraceAux_mono {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (who : Party)
    (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) :
    ∀ k₂ k₁ r : Nat, k₁ ≤ k₂ → r ≤ k₁ →
      (partyTraceAux π₀ who ownNext hist k₂).1 r = (partyTraceAux π₀ who ownNext hist k₁).1 r := by
  intro k₂
  induction k₂ with
  | zero =>
      intro k₁ r hk _
      have hk1 : k₁ = 0 := by omega
      subst hk1; rfl
  | succ k' ih =>
      intro k₁ r hk hr
      by_cases hk1 : k₁ = k' + 1
      · subst hk1; rfl
      · have hk' : k₁ ≤ k' := by omega
        have hsub := ih k₁ r hk' hr
        rw [← hsub]
        dsimp only [partyTraceAux]
        split_ifs
        · have hne : r ≠ k' + 1 := by omega
          simp [hne]
        · rfl

/-- Characterizes when `partyTraceAux` accepts round `k + 1` as uncorrupted. -/
theorem partyTraceAux_accept_iff {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) :
    ∀ k : Nat, (partyTraceAux π₀ who ownNext hist (k + 1)).1 (k + 1) = true ↔
      (speakerAt? hist (k + 1) = some who ∧
        msgAt? hist (k + 1) = some (partyExpectedMsg π₀ who ownNext hist
          (partyTraceAux π₀ who ownNext hist k).1
          (partyTraceAux π₀ who ownNext hist k).2 k)) := by
  intro k
  dsimp only [partyTraceAux]
  by_cases hc : speakerAt? hist (k + 1) = some who ∧
      msgAt? hist (k + 1) = some (partyExpectedMsg π₀ who ownNext hist
        (partyTraceAux π₀ who ownNext hist k).1
        (partyTraceAux π₀ who ownNext hist k).2 k)
  · simp only [hc, and_self, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    have hgt := (partyTraceAux_spec π₀ who ownNext hist k).2.2.2 (k + 1)
    have hle := (partyTraceAux_spec π₀ who ownNext hist k).2.1
    rw [hgt (by omega)]
    exact ⟨fun h => Bool.false_ne_true h |>.elim, False.elim⟩

/-- Exact list of uncorrupted rounds of `sender` up to `lim`. -/
def collectUncRounds {n : Nat} (hist : List (Alg1Entry n)) (sender : Party)
    (unc : Nat → Bool) : Nat → List Nat
  | 0 => []
  | k + 1 =>
      if unc (k + 1) ∧ speakerAt? hist (k + 1) = some sender then
        (k + 1) :: collectUncRounds hist sender unc k
      else collectUncRounds hist sender unc k

/-- Membership equivalence for `collectUncRounds hist sender unc lim`. -/
theorem mem_collectUncRounds_iff {n : Nat} (hist : List (Alg1Entry n)) (sender : Party)
    (unc : Nat → Bool) :
    ∀ lim r : Nat,
      r ∈ collectUncRounds hist sender unc lim ↔
        0 < r ∧ r ≤ lim ∧ unc r = true ∧ speakerAt? hist r = some sender := by
  intro lim
  induction lim with
  | zero => intro r; simp only [collectUncRounds, List.not_mem_nil, false_iff, not_and]; intro h1 h2; omega
  | succ k ih =>
      intro r
      dsimp only [collectUncRounds]
      by_cases hc : unc (k + 1) = true ∧ speakerAt? hist (k + 1) = some sender
      · simp only [hc, and_self, ↓reduceIte, List.mem_cons]
        rw [ih r]
        constructor
        · rintro (rfl | ⟨h1, h2, h3, h4⟩)
          · exact ⟨Nat.succ_pos _, le_rfl, hc.1, hc.2⟩
          · exact ⟨h1, by omega, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hrk : r = k + 1
          · exact Or.inl hrk
          · exact Or.inr ⟨h1, by omega, h3, h4⟩
      · simp only [hc, ↓reduceIte]
        rw [ih r]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨h1, ?_, h3, h4⟩
          by_contra hgt
          have heq : r = k + 1 := by omega
          subst heq
          exact hc ⟨h3, h4⟩

/-- `parseFrom` from an uncorrupted turn collects all prior accepted rounds of `who`. -/
theorem parseFrom_party_eq_collectUncRounds {n : Nat} {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) :
    let unc := (partyTraceAux π₀ who ownNext hist hist.length).1
    ∀ cur : Nat, cur ≤ hist.length → unc cur = true →
      parseFrom who hist cur = collectUncRounds hist who unc cur := by
  intro unc cur
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      intro hcur hunc
      have hsp := (partyTraceAux_spec π₀ who ownNext hist hist.length).1 c hunc
      rcases hsp with ⟨hc0, _, hspk⟩
      have hc_eq : c = (c - 1) + 1 := by omega
      have hc1_acc : (partyTraceAux π₀ who ownNext hist ((c - 1) + 1)).1 ((c - 1) + 1) = true := by
        rw [← hc_eq, ← partyTraceAux_mono π₀ who ownNext hist hist.length c c hcur le_rfl]
        exact hunc
      rcases (partyTraceAux_accept_iff π₀ who ownNext hist (c - 1)).mp hc1_acc with ⟨hspc, hmsgc⟩
      rw [← hc_eq] at hspc hmsgc
      let stPrev := partyTraceAux π₀ who ownNext hist (c - 1)
      have hstSpec := partyTraceAux_spec π₀ who ownNext hist (c - 1)
      have hprev_le : stPrev.2 ≤ c - 1 := hstSpec.2.1
      have hprev_len : stPrev.2 ≤ n := by omega
      have hltc : stPrev.2 < c := by omega
      have hexp : (partyExpectedMsg π₀ who ownNext hist stPrev.1 stPrev.2 (c - 1)) =
          LargeMsg.valid ⟨stPrev.2, Nat.lt_succ_of_le hprev_len⟩
            (if π₀.turn (tempTranscriptOf hist
              (gUnion stPrev.1 (fun r => decide (r ∈ parseChain who.other hist (c - 1)))) (c - 1)) = who ∧
              (tempTranscriptOf hist
                (gUnion stPrev.1 (fun r => decide (r ∈ parseChain who.other hist (c - 1)))) (c - 1)).length <
                π₀.len
            then .bit (ownNext (tempTranscriptOf hist
              (gUnion stPrev.1 (fun r => decide (r ∈ parseChain who.other hist (c - 1)))) (c - 1)))
            else .empty) := by
        dsimp only [partyExpectedMsg]
        simp only [hprev_len, ↓reduceDIte]
      dsimp only [stPrev] at hexp hltc
      rw [parseFrom]
      have hc_cond : 0 < c ∧ c ≤ hist.length := ⟨hc0, hcur⟩
      simp only [hc_cond, and_self, ↓reduceIte, hspc, hmsgc, hexp, Fin.val_mk, hltc]
      have hcol_drop : ∀ j ≤ c - 1, stPrev.2 ≤ j →
          collectUncRounds hist who unc j = collectUncRounds hist who unc stPrev.2 := by
        intro j hj hlj
        induction j with
        | zero =>
            have hp0 : stPrev.2 = 0 := by omega
            rw [hp0]
        | succ j' ihj =>
            by_cases hje : j' + 1 = stPrev.2
            · rw [hje]
            · have hj_unc : unc (j' + 1) = false := by
                dsimp only [unc]
                rw [partyTraceAux_mono π₀ who ownNext hist hist.length (c - 1) (j' + 1)
                  (by omega) hj]
                have hgt : stPrev.2 < j' + 1 := by omega
                dsimp only [stPrev] at hgt
                exact hstSpec.2.2.2 (j' + 1) hgt
              dsimp only [collectUncRounds]
              simp only [hj_unc, Bool.false_and, ↓reduceIte]
              exact ihj (by omega) (by omega)
      have hcol_c : collectUncRounds hist who unc c =
          c :: collectUncRounds hist who unc (c - 1) := by
        conv_lhs => rw [hc_eq]
        dsimp only [collectUncRounds]
        rw [← hc_eq]
        simp [hunc, hspc]
      rw [hcol_c, hcol_drop (c - 1) le_rfl hprev_le]
      congr 1
      by_cases hp0 : stPrev.2 = 0
      · rw [hp0, parseFrom]
        simp [collectUncRounds]
      · have hp_pos : 0 < stPrev.2 := Nat.pos_of_ne_zero hp0
        have hp_unc : unc stPrev.2 = true := by
          dsimp only [unc]
          rw [partyTraceAux_mono π₀ who ownNext hist hist.length (c - 1) stPrev.2
            (by omega) hprev_le]
          exact hstSpec.2.2.1 hp_pos
        exact ih stPrev.2 hltc (by omega) hp_unc

/-- **`Lemma 4.1` (Chain part):** If round `r` (`r ≤ hist.length`) is spoken by `who` and uncorrupted,
then `parseChain who hist r` equals the exact list of uncorrupted rounds of `who` up to `r`. -/
theorem begy_lemma_4_1_chain {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (who : Party)
    (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) {r : Nat}
    (hr : r ≤ hist.length) (hsp : speakerAt? hist r = some who)
    (hunc : (partyTraceAux π₀ who ownNext hist hist.length).1 r = true) :
    ∀ k : Nat, k ∈ parseChain who hist r ↔
      (k ≤ r ∧ (partyTraceAux π₀ who ownNext hist hist.length).1 k = true) := by
  have hpos : 0 < r := ((partyTraceAux_spec π₀ who ownNext hist hist.length).1 r hunc).1
  have hprev : prevSameParty hist who r = r := by
    have hre : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hre]
    dsimp only [prevSameParty]
    rw [← hre, hsp]
    simp
  dsimp only [parseChain]
  rw [hprev, parseFrom_party_eq_collectUncRounds π₀ who ownNext hist hn r hr hunc]
  intro k
  rw [mem_collectUncRounds_iff]
  constructor
  · rintro ⟨_, hk2, hk3, _⟩; exact ⟨hk2, hk3⟩
  · rintro ⟨hk1, hk2⟩
    rcases (partyTraceAux_spec π₀ who ownNext hist hist.length).1 k hk2 with ⟨h1, _, h3⟩
    exact ⟨h1, hk1, hk2, h3⟩

/-- Uncorrupted Alice turn `r` induces exact `collectUncRounds` parse chain. -/
theorem parseChain_uncorrupted_alice_eq {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) {r : Nat}
    (hr : r ≤ hist.length) (hsp : speakerAt? hist r = some .alice)
    (hunc : isUncorruptedAlice π₀ x hist r = true) :
    ∀ k ≤ r, decide (k ∈ parseChain .alice hist r) = isUncorruptedAlice π₀ x hist k := by
  intro k hk
  by_cases hmem : k ∈ parseChain .alice hist r
  · simp only [hmem, decide_true]
    exact ((begy_lemma_4_1_chain π₀ .alice (π₀.aliceBit x) hist hn hr hsp hunc k).mp hmem).2.symm
  · simp only [hmem, decide_false]
    by_contra hkT
    have hkt : isUncorruptedAlice π₀ x hist k = true := by cases h : isUncorruptedAlice π₀ x hist k <;> simp_all
    exact hmem ((begy_lemma_4_1_chain π₀ .alice (π₀.aliceBit x) hist hn hr hsp hunc k).mpr ⟨hk, hkt⟩)

/-- Uncorrupted Bob turn `r` induces exact `collectUncRounds` parse chain. -/
theorem parseChain_uncorrupted_bob_eq {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) {r : Nat}
    (hr : r ≤ hist.length) (hsp : speakerAt? hist r = some .bob)
    (hunc : isUncorruptedBob π₀ y hist r = true) :
    ∀ k ≤ r, decide (k ∈ parseChain .bob hist r) = isUncorruptedBob π₀ y hist k := by
  intro k hk
  by_cases hmem : k ∈ parseChain .bob hist r
  · simp only [hmem, decide_true]
    exact ((begy_lemma_4_1_chain π₀ .bob (π₀.bobBit y) hist hn hr hsp hunc k).mp hmem).2.symm
  · simp only [hmem, decide_false]
    by_contra hkT
    have hkt : isUncorruptedBob π₀ y hist k = true := by cases h : isUncorruptedBob π₀ y hist k <;> simp_all
    exact hmem ((begy_lemma_4_1_chain π₀ .bob (π₀.bobBit y) hist hn hr hsp hunc k).mpr ⟨hk, hkt⟩)

/-- An uncorrupted predecessor yields exact `collectUncRounds` for `parseChain`. -/
theorem parseChain_prevSameParty_uncorrupted {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    {lim p : Nat} (_hl : lim ≤ hist.length) (hp : prevSameParty hist who lim = p)
    (hunc : (partyTraceAux π₀ who ownNext hist hist.length).1 p = true) :
    ∀ k ≤ lim, decide (k ∈ parseChain who hist lim) =
      (partyTraceAux π₀ who ownNext hist hist.length).1 k := by
  have hpspec := prevSameParty_mem_spec hist who lim
  rw [hp] at hpspec
  rcases hpspec with ⟨hple, hp0 | ⟨_, hplen, hpsp⟩, hpnone⟩
  · exfalso
    have hgt := ((partyTraceAux_spec π₀ who ownNext hist hist.length).1 p hunc).1
    omega
  · intro k hk
    have hchain : parseChain who hist lim = parseChain who hist p := by
      dsimp only [parseChain]
      rw [hp]
      have hprp : prevSameParty hist who p = p := by
        have hp_pos := ((partyTraceAux_spec π₀ who ownNext hist hist.length).1 p hunc).1
        have hpe : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hpe]
        dsimp only [prevSameParty]
        rw [← hpe, hpsp]
        simp
      rw [hprp]
    rw [hchain]
    by_cases hkp : k ≤ p
    · by_cases hmem : k ∈ parseChain who hist p
      · simp only [hmem, decide_true]
        exact ((begy_lemma_4_1_chain π₀ who ownNext hist hn hplen hpsp hunc k).mp hmem).2.symm
      · simp only [hmem, decide_false]
        by_contra hkt
        have ht : (partyTraceAux π₀ who ownNext hist hist.length).1 k = true := by
          cases h : (partyTraceAux π₀ who ownNext hist hist.length).1 k <;> simp_all
        exact hmem ((begy_lemma_4_1_chain π₀ who ownNext hist hn hplen hpsp hunc k).mpr ⟨hkp, ht⟩)
    · have hgt : p < k := by omega
      have hnot_mem : k ∉ parseChain who hist p := by
        intro hmem
        have hsub := ((begy_lemma_4_1_chain π₀ who ownNext hist hn hplen hpsp hunc k).mp hmem).1
        omega
      have hfalse : (partyTraceAux π₀ who ownNext hist hist.length).1 k = false := by
        by_contra htr
        have ht : (partyTraceAux π₀ who ownNext hist hist.length).1 k = true := by
          cases h : (partyTraceAux π₀ who ownNext hist hist.length).1 k <;> simp_all
        have hsp_k := ((partyTraceAux_spec π₀ who ownNext hist hist.length).1 k ht).2.2
        exact hpnone k hgt hk hsp_k
      simp [hnot_mem, hfalse]

/-- When `prevSameParty` vanishes at `lim`, no accepted rounds appear up to `lim`. -/
theorem parseChain_prevSameParty_zero {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n))
    {lim : Nat} (hp : prevSameParty hist who lim = 0) :
    ∀ k ≤ lim, decide (k ∈ parseChain who hist lim) =
      (partyTraceAux π₀ who ownNext hist hist.length).1 k := by
  have hpspec := prevSameParty_mem_spec hist who lim
  rw [hp] at hpspec
  rcases hpspec with ⟨_, _, hpnone⟩
  have hchain : parseChain who hist lim = [] := by
    dsimp only [parseChain]
    rw [hp, parseFrom]
    simp
  intro k hk
  rw [hchain]
  have hfalse : (partyTraceAux π₀ who ownNext hist hist.length).1 k = false := by
    by_cases hk0 : k = 0
    · subst hk0
      by_contra htr
      have ht : (partyTraceAux π₀ who ownNext hist hist.length).1 0 = true := by
        cases h : (partyTraceAux π₀ who ownNext hist hist.length).1 0 <;> simp_all
      have hgt := ((partyTraceAux_spec π₀ who ownNext hist hist.length).1 0 ht).1
      omega
    · by_contra htr
      have ht : (partyTraceAux π₀ who ownNext hist hist.length).1 k = true := by
        cases h : (partyTraceAux π₀ who ownNext hist hist.length).1 k <;> simp_all
      have hsp_k := ((partyTraceAux_spec π₀ who ownNext hist hist.length).1 k ht).2.2
      exact hpnone k (Nat.pos_of_ne_zero hk0) hk hsp_k
  simp [hfalse]

/-- **`Lemma 4.1` (`BEGY '19` `lem:uncorruptedMeansGood`):** Whenever round `r` is uncorrupted, the
receiver's `TempTranscript` output (`otherUnc ∪ Parse(R^{≤ r})`) equals the exact implied transcript
`T(r)` (`impliedTranscript π₀ x y hist r`). -/
theorem begy_lemma_4_1 {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) {r : Nat} (hr : r ≤ hist.length)
    (hunc : isUncorruptedBoth π₀ x y hist r = true) :
    match speakerAt? hist r with
    | some .alice =>
        tempTranscriptOf hist (gUnion (fun k => decide (k ∈ parseChain .alice hist r))
          (isUncorruptedBob π₀ y hist)) r = impliedTranscript π₀ x y hist r
    | some .bob =>
        tempTranscriptOf hist (gUnion (isUncorruptedAlice π₀ x hist)
          (fun k => decide (k ∈ parseChain .bob hist r))) r = impliedTranscript π₀ x y hist r
    | none => True := by
  have hmem : ∀ who ownNext (hsp : speakerAt? hist r = some who)
      (hu : (partyTraceAux π₀ who ownNext hist hist.length).1 r = true),
      ∀ k, 0 < k → k ≤ r →
        decide (k ∈ parseChain who hist r) = (partyTraceAux π₀ who ownNext hist hist.length).1 k := by
    intro who ownNext hsp hu k _ hk
    by_cases hkm : k ∈ parseChain who hist r
    · simp only [hkm, decide_true]
      exact ((begy_lemma_4_1_chain π₀ who ownNext hist hn hr hsp hu k).mp hkm).2.symm
    · simp only [hkm, decide_false]
      by_contra hkt
      have ht : (partyTraceAux π₀ who ownNext hist hist.length).1 k = true := by
        cases h : (partyTraceAux π₀ who ownNext hist hist.length).1 k <;> simp_all
      exact hkm ((begy_lemma_4_1_chain π₀ who ownNext hist hn hr hsp hu k).mpr ⟨hk, ht⟩)
  cases hsp : speakerAt? hist r with
  | none => trivial
  | some who =>
      dsimp only [isUncorruptedBoth, gUnion] at hunc
      cases who with
      | alice =>
          have hA : isUncorruptedAlice π₀ x hist r = true := by
            by_contra hAf
            have hB : isUncorruptedBob π₀ y hist r = true := by
              cases hA0 : isUncorruptedAlice π₀ x hist r <;> cases hB0 : isUncorruptedBob π₀ y hist r <;>
                simp_all
            have hspB := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist hist.length).1 r hB).2.2
            rw [hsp] at hspB; simp at hspB
          apply tempTranscriptOf_congr
          intro k hk1 hk2
          dsimp only [gUnion, isUncorruptedBoth, isUncorruptedAlice, alg1AliceTraceAux]
          rw [hmem .alice (π₀.aliceBit x) hsp hA k hk1 hk2]
      | bob =>
          have hB : isUncorruptedBob π₀ y hist r = true := by
            by_contra hBf
            have hA : isUncorruptedAlice π₀ x hist r = true := by
              cases hA0 : isUncorruptedAlice π₀ x hist r <;> cases hB0 : isUncorruptedBob π₀ y hist r <;>
                simp_all
            have hspA := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist hist.length).1 r hA).2.2
            rw [hsp] at hspA; simp at hspA
          apply tempTranscriptOf_congr
          intro k hk1 hk2
          dsimp only [gUnion, isUncorruptedBoth, isUncorruptedBob, alg1BobTraceAux]
          rw [hmem .bob (π₀.bobBit y) hsp hB k hk1 hk2]

/-- **`Lemma 4.2` (`BEGY '19` `lem:uncorrupt-Goodtrans`):** For every round `r ≤ hist.length` (in
particular every uncorrupted round), `T(r) = impliedTranscript π₀ x y hist r` is a prefix of the
noiseless transcript `π₀.transcript x y`. Moreover, `T(r)` only extends by 1 bit at `GOOD` rounds where
`π₀.turn T(r - 1) = speakerAt? hist r ∧ T(r - 1).length < π₀.len`. -/
theorem begy_lemma_4_2 {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) (hn : hist.length ≤ n) :
    ∀ r ≤ hist.length,
      impliedTranscript π₀ x y hist r =
        π₀.transcriptPrefix x y (impliedTranscript π₀ x y hist r).length := by
  intro r
  induction r using Nat.strongRecOn with
  | ind c ih =>
      intro hc
      cases c with
      | zero => simp [impliedTranscript, tempTranscriptOf, BinAltProto.transcriptPrefix]
      | succ k =>
          have hk_ih := ih k (Nat.lt_succ_self k) (by omega)
          dsimp only [impliedTranscript, tempTranscriptOf]
          change _ = π₀.transcriptPrefix x y _
          by_cases hgood : isGoodSet hist (isUncorruptedBoth π₀ x y hist) (k + 1) = true
          · simp only [hgood, ↓reduceIte]
            dsimp only [isGoodSet] at hgood
            rcases Bool.and_eq_true_iff.mp hgood with ⟨hunc_k1, hprev_ok⟩
            have hsp_ne : ∃ who, speakerAt? hist (k + 1) = some who := by
              dsimp only [isUncorruptedBoth, gUnion] at hunc_k1
              rcases Bool.or_eq_true_iff.mp hunc_k1 with hA | hB
              · exact ⟨.alice, ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist
                  hist.length).1 (k + 1) hA).2.2⟩
              · exact ⟨.bob, ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist
                  hist.length).1 (k + 1) hB).2.2⟩
            rcases hsp_ne with ⟨who, hspk⟩
            have hprev_eq_other : ∀ (oth : Party),
                speakerAt? hist (k + 1) = some oth.other →
                (∀ j ≤ k, decide (j ∈ parseChain oth hist k) =
                  (partyTraceAux π₀ oth (if oth = .alice then π₀.aliceBit x else π₀.bobBit y)
                    hist hist.length).1 j) := by
              intro oth hsp_o j hj
              have hp_def : prevOpposite hist (k + 1) = prevSameParty hist oth k := by
                dsimp only [prevOpposite]
                rw [hsp_o]
                dsimp only
                rw [Party.other_involutive, Nat.add_sub_cancel]
              rcases Bool.or_eq_true_iff.mp hprev_ok with hp0 | hpg
              · have hp0' : prevSameParty hist oth k = 0 := by
                  rw [← hp_def]; exact decide_eq_true_eq.mp hp0
                exact parseChain_prevSameParty_zero π₀ oth _ hist hp0' j hj
              · rw [hp_def] at hpg
                have hpt : (partyTraceAux π₀ oth
                    (if oth = .alice then π₀.aliceBit x else π₀.bobBit y) hist hist.length).1
                    (prevSameParty hist oth k) = true := by
                  dsimp only [isUncorruptedBoth, gUnion] at hpg
                  rcases Bool.or_eq_true_iff.mp hpg with hA | hB
                  · cases oth with
                    | alice => exact hA
                    | bob =>
                        have hspA := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist
                          hist.length).1 _ hA).2.2
                        have hps := prevSameParty_mem_spec hist .bob k
                        rcases hps with ⟨_, h0 | ⟨_, _, hpsB⟩, _⟩
                        · have hg0 := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist
                            hist.length).1 _ hA).1
                          omega
                        · rw [hpsB] at hspA; simp at hspA
                  · cases oth with
                    | bob => exact hB
                    | alice =>
                        have hspB := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist
                          hist.length).1 _ hB).2.2
                        have hps := prevSameParty_mem_spec hist .alice k
                        rcases hps with ⟨_, h0 | ⟨_, _, hpsA⟩, _⟩
                        · have hg0 := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist
                            hist.length).1 _ hB).1
                          omega
                        · rw [hpsA] at hspB; simp at hspB
                exact parseChain_prevSameParty_uncorrupted π₀ oth _ hist hn (by omega) rfl hpt j hj
            cases who with
            | alice =>
                have hA : isUncorruptedAlice π₀ x hist (k + 1) = true := by
                  dsimp only [isUncorruptedBoth, gUnion] at hunc_k1
                  rcases Bool.or_eq_true_iff.mp hunc_k1 with hA | hB
                  · exact hA
                  · have hspB := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist
                      hist.length).1 _ hB).2.2
                    rw [hspk] at hspB; simp at hspB
                have hk_acc : (alg1AliceTraceAux π₀ x hist (k + 1)).1 (k + 1) = true := by
                  dsimp only [alg1AliceTraceAux]
                  rw [← partyTraceAux_mono π₀ .alice (π₀.aliceBit x) hist hist.length (k + 1) (k + 1)
                    hc le_rfl]
                  exact hA
                rcases (partyTraceAux_accept_iff π₀ .alice (π₀.aliceBit x) hist k).mp hk_acc with
                  ⟨_, hmsg⟩
                have ht_eq : tempTranscriptOf hist (gUnion (partyTraceAux π₀ .alice (π₀.aliceBit x) hist k).1
                      (fun r => decide (r ∈ parseChain Party.alice.other hist k))) k =
                    impliedTranscript π₀ x y hist k := by
                  apply tempTranscriptOf_congr
                  intro j _ hj2
                  have hpa : decide (j ∈ parseChain Party.alice.other hist k) =
                      decide (j ∈ parseChain .bob hist k) :=
                    decide_eq_decide.mpr (by rw [Party.other])
                  have hp := hprev_eq_other .bob hspk j hj2
                  simp only [reduceCtorEq, ↓reduceIte] at hp
                  dsimp only [gUnion, isUncorruptedBoth, isUncorruptedAlice, isUncorruptedBob,
                    alg1AliceTraceAux, alg1BobTraceAux]
                  rw [← partyTraceAux_mono π₀ .alice (π₀.aliceBit x) hist hist.length k j
                    (by omega) hj2, hpa, hp]
                have hprev_len : (partyTraceAux π₀ .alice (π₀.aliceBit x) hist k).2 ≤ n := by
                  have := (partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist k).2.1
                  omega
                rw [hmsg]
                dsimp only [partyExpectedMsg]
                simp only [hprev_len, ↓reduceDIte]
                rw [ht_eq]
                split_ifs with hcond
                · simp only [LargeMsg.payloadOpt, List.length_append, List.length_singleton]
                  change impliedTranscript π₀ x y hist k ++ [π₀.aliceBit x (impliedTranscript π₀ x y hist k)] =
                    π₀.transcriptPrefix x y ((impliedTranscript π₀ x y hist k).length + 1)
                  dsimp only [BinAltProto.transcriptPrefix]
                  rw [← hk_ih]
                  dsimp only [BinAltProto.stepTranscript, BinAltProto.turn, BinAltProto.speakerAt] at hcond ⊢
                  have hev : ((impliedTranscript π₀ x y hist k).length % 2 == 0) = true := by
                    by_cases hp2 : ((impliedTranscript π₀ x y hist k).length % 2 == 0) = true
                    · exact hp2
                    · simp [hp2] at hcond
                  simp only [hcond.2, ↓reduceIte, hev]
                · simp only [LargeMsg.payloadOpt]
                  exact hk_ih
            | bob =>
                have hB : isUncorruptedBob π₀ y hist (k + 1) = true := by
                  dsimp only [isUncorruptedBoth, gUnion] at hunc_k1
                  rcases Bool.or_eq_true_iff.mp hunc_k1 with hA | hB
                  · have hspA := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist
                      hist.length).1 _ hA).2.2
                    rw [hspk] at hspA; simp at hspA
                  · exact hB
                have hk_acc : (alg1BobTraceAux π₀ y hist (k + 1)).1 (k + 1) = true := by
                  dsimp only [alg1BobTraceAux]
                  rw [← partyTraceAux_mono π₀ .bob (π₀.bobBit y) hist hist.length (k + 1) (k + 1)
                    hc le_rfl]
                  exact hB
                rcases (partyTraceAux_accept_iff π₀ .bob (π₀.bobBit y) hist k).mp hk_acc with
                  ⟨_, hmsg⟩
                have ht_eq : tempTranscriptOf hist (gUnion (partyTraceAux π₀ .bob (π₀.bobBit y) hist k).1
                      (fun r => decide (r ∈ parseChain Party.bob.other hist k))) k =
                    impliedTranscript π₀ x y hist k := by
                  apply tempTranscriptOf_congr
                  intro j _ hj2
                  have hpa : decide (j ∈ parseChain Party.bob.other hist k) =
                      decide (j ∈ parseChain .alice hist k) :=
                    decide_eq_decide.mpr (by rw [Party.other])
                  have hp := hprev_eq_other .alice hspk j hj2
                  simp only [↓reduceIte] at hp
                  dsimp only [gUnion, isUncorruptedBoth, isUncorruptedAlice, isUncorruptedBob,
                    alg1AliceTraceAux, alg1BobTraceAux]
                  rw [← partyTraceAux_mono π₀ .bob (π₀.bobBit y) hist hist.length k j
                    (by omega) hj2, hpa, hp]
                  exact Bool.or_comm _ _
                have hprev_len : (partyTraceAux π₀ .bob (π₀.bobBit y) hist k).2 ≤ n := by
                  have := (partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist k).2.1
                  omega
                rw [hmsg]
                dsimp only [partyExpectedMsg]
                simp only [hprev_len, ↓reduceDIte]
                rw [ht_eq]
                split_ifs with hcond
                · simp only [LargeMsg.payloadOpt, List.length_append, List.length_singleton]
                  change impliedTranscript π₀ x y hist k ++ [π₀.bobBit y (impliedTranscript π₀ x y hist k)] =
                    π₀.transcriptPrefix x y ((impliedTranscript π₀ x y hist k).length + 1)
                  dsimp only [BinAltProto.transcriptPrefix]
                  rw [← hk_ih]
                  dsimp only [BinAltProto.stepTranscript, BinAltProto.turn, BinAltProto.speakerAt] at hcond ⊢
                  have hodd : ((impliedTranscript π₀ x y hist k).length % 2 == 0) = false := by
                    by_cases hp2 : ((impliedTranscript π₀ x y hist k).length % 2 == 0) = false
                    · exact hp2
                    · have hp2t : ((impliedTranscript π₀ x y hist k).length % 2 == 0) = true :=
                        Bool.eq_true_of_not_eq_false hp2
                      simp [hp2t] at hcond
                  simp only [hcond.2, ↓reduceIte, hodd, Bool.false_eq_true]
                · simp only [LargeMsg.payloadOpt]
                  exact hk_ih
          · simp only [hgood, ↓reduceIte]
            exact hk_ih

/-- A `GOOD` step advances `TempTranscript` to match the underlying prefix of `π₀`. -/
theorem begy_lemma_4_2_step_advance {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    {k : Nat} (hk : k + 1 ≤ hist.length)
    (hgood : isGoodSet hist (isUncorruptedBoth π₀ x y hist) (k + 1) = true)
    (hturn : ∃ who, speakerAt? hist (k + 1) = some who ∧
      π₀.turn (impliedTranscript π₀ x y hist k) = who)
    (hlen : (impliedTranscript π₀ x y hist k).length < π₀.len) :
    (impliedTranscript π₀ x y hist (k + 1)).length =
      (impliedTranscript π₀ x y hist k).length + 1 := by
  rcases hturn with ⟨who, hspk, hturn_eq⟩
  dsimp only [impliedTranscript, tempTranscriptOf]
  simp only [hgood, ↓reduceIte]
  dsimp only [isGoodSet] at hgood
  rcases Bool.and_eq_true_iff.mp hgood with ⟨hunc_k1, hprev_ok⟩
  have hother_eq : ∀ (who : Party),
      speakerAt? hist (k + 1) = some who →
      (∀ j ≤ k, decide (j ∈ parseChain who.other hist k) =
        (partyTraceAux π₀ who.other (if who.other = .alice then π₀.aliceBit x else π₀.bobBit y)
          hist hist.length).1 j) := by
    intro who hsp_w j hj
    have hp_def : prevOpposite hist (k + 1) = prevSameParty hist who.other k := by
      dsimp only [prevOpposite]; rw [hsp_w]; rfl
    rcases Bool.or_eq_true_iff.mp hprev_ok with hp0 | hpg
    · exact parseChain_prevSameParty_zero π₀ who.other _ hist
        (by rw [← hp_def]; exact decide_eq_true_eq.mp hp0) j hj
    · rw [hp_def] at hpg
      have hpt : (partyTraceAux π₀ who.other
          (if who.other = .alice then π₀.aliceBit x else π₀.bobBit y) hist hist.length).1
          (prevSameParty hist who.other k) = true := by
        dsimp only [isUncorruptedBoth, gUnion] at hpg
        rcases Bool.or_eq_true_iff.mp hpg with hA | hB
        · cases who with
          | bob => exact hA
          | alice =>
              have hspA := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist
                hist.length).1 _ hA).2.2
              have hps := prevSameParty_mem_spec hist .bob k
              rcases hps with ⟨_, h0 | ⟨_, _, hpsB⟩, _⟩
              · have hg0 := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist
                  hist.length).1 _ hA).1
                have hp_eq : prevSameParty hist Party.alice.other k = prevSameParty hist .bob k := rfl
                rw [hp_eq] at hg0
                omega
              · have hp_eq : prevSameParty hist Party.alice.other k = prevSameParty hist .bob k := rfl
                rw [hp_eq, hpsB] at hspA; simp at hspA
        · cases who with
          | alice => exact hB
          | bob =>
              have hspB := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist
                hist.length).1 _ hB).2.2
              have hps := prevSameParty_mem_spec hist .alice k
              rcases hps with ⟨_, h0 | ⟨_, _, hpsA⟩, _⟩
              · have hg0 := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist
                  hist.length).1 _ hB).1
                have hp_eq : prevSameParty hist Party.bob.other k = prevSameParty hist .alice k := rfl
                rw [hp_eq] at hg0
                omega
              · have hp_eq : prevSameParty hist Party.bob.other k = prevSameParty hist .alice k := rfl
                rw [hp_eq, hpsA] at hspB; simp at hspB
      exact parseChain_prevSameParty_uncorrupted π₀ who.other _ hist hn (by omega) rfl hpt j hj
  cases who with
  | alice =>
      have hA : isUncorruptedAlice π₀ x hist (k + 1) = true := by
        dsimp only [isUncorruptedBoth, gUnion] at hunc_k1
        rcases Bool.or_eq_true_iff.mp hunc_k1 with hA | hB
        · exact hA
        · have hspB := ((partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist hist.length).1 _ hB).2.2
          rw [hspk] at hspB; simp at hspB
      have hk_acc : (alg1AliceTraceAux π₀ x hist (k + 1)).1 (k + 1) = true := by
        dsimp only [alg1AliceTraceAux]
        rw [← partyTraceAux_mono π₀ .alice (π₀.aliceBit x) hist hist.length (k + 1) (k + 1)
          hk le_rfl]
        exact hA
      rcases (partyTraceAux_accept_iff π₀ .alice (π₀.aliceBit x) hist k).mp hk_acc with ⟨_, hmsg⟩
      have ht_eq : tempTranscriptOf hist (gUnion (partyTraceAux π₀ .alice (π₀.aliceBit x) hist k).1
          (fun j => decide (j ∈ parseChain Party.alice.other hist k))) k =
          impliedTranscript π₀ x y hist k := by
        apply tempTranscriptOf_congr
        intro j _ hj2
        dsimp only [gUnion, isUncorruptedBoth, isUncorruptedAlice, alg1AliceTraceAux]
        rw [← partyTraceAux_mono π₀ .alice (π₀.aliceBit x) hist hist.length k j (by omega) hj2]
        rw [hother_eq .alice hspk j hj2]
        rfl
      have hprev_len : (partyTraceAux π₀ .alice (π₀.aliceBit x) hist k).2 ≤ n := by
        have := (partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist k).2.1
        omega
      rw [hmsg]
      dsimp only [partyExpectedMsg]
      simp only [hprev_len, ↓reduceDIte]
      rw [ht_eq]
      have hcond : π₀.turn (impliedTranscript π₀ x y hist k) = .alice ∧
          (impliedTranscript π₀ x y hist k).length < π₀.len := ⟨hturn_eq, hlen⟩
      simp only [hcond, and_self, ↓reduceIte, LargeMsg.payloadOpt, List.length_append,
        List.length_singleton]
  | bob =>
      have hB : isUncorruptedBob π₀ y hist (k + 1) = true := by
        dsimp only [isUncorruptedBoth, gUnion] at hunc_k1
        rcases Bool.or_eq_true_iff.mp hunc_k1 with hA | hB
        · have hspA := ((partyTraceAux_spec π₀ .alice (π₀.aliceBit x) hist hist.length).1 _ hA).2.2
          rw [hspk] at hspA; simp at hspA
        · exact hB
      have hk_acc : (alg1BobTraceAux π₀ y hist (k + 1)).1 (k + 1) = true := by
        dsimp only [alg1BobTraceAux]
        rw [← partyTraceAux_mono π₀ .bob (π₀.bobBit y) hist hist.length (k + 1) (k + 1)
          hk le_rfl]
        exact hB
      rcases (partyTraceAux_accept_iff π₀ .bob (π₀.bobBit y) hist k).mp hk_acc with ⟨_, hmsg⟩
      have ht_eq : tempTranscriptOf hist (gUnion (partyTraceAux π₀ .bob (π₀.bobBit y) hist k).1
          (fun j => decide (j ∈ parseChain Party.bob.other hist k))) k =
          impliedTranscript π₀ x y hist k := by
        apply tempTranscriptOf_congr
        intro j _ hj2
        dsimp only [gUnion, isUncorruptedBoth, isUncorruptedBob, alg1BobTraceAux]
        rw [← partyTraceAux_mono π₀ .bob (π₀.bobBit y) hist hist.length k j (by omega) hj2]
        rw [hother_eq .bob hspk j hj2]
        exact Bool.or_comm _ _
      have hprev_len : (partyTraceAux π₀ .bob (π₀.bobBit y) hist k).2 ≤ n := by
        have := (partyTraceAux_spec π₀ .bob (π₀.bobBit y) hist k).2.1
        omega
      rw [hmsg]
      dsimp only [partyExpectedMsg]
      simp only [hprev_len, ↓reduceDIte]
      rw [ht_eq]
      have hcond : π₀.turn (impliedTranscript π₀ x y hist k) = .bob ∧
          (impliedTranscript π₀ x y hist k).length < π₀.len := ⟨hturn_eq, hlen⟩
      simp only [hcond, and_self, ↓reduceIte, LargeMsg.payloadOpt, List.length_append,
        List.length_singleton]

/-- Prefix index `j ∈ [0, hist.length]` maximizing `(parseChain who hist j).length`. -/
def bestPrefixIndex {n : Nat} (who : Party) (hist : List (Alg1Entry n)) : Nat :=
  (List.range (hist.length + 1)).foldl
    (fun best i => if (parseChain who hist best).length < (parseChain who hist i).length then i else best)
    0

/-- `bestPrefixIndex who hist` maximizes `parseChain` length over prefixes `≤ hist.length`. -/
theorem bestPrefixIndex_spec {n : Nat} (who : Party) (hist : List (Alg1Entry n)) :
    bestPrefixIndex who hist ≤ hist.length ∧
      ∀ i ≤ hist.length, (parseChain who hist i).length ≤
        (parseChain who hist (bestPrefixIndex who hist)).length := by
  have hinv : ∀ (L : List Nat) (acc : Nat),
      acc ≤ hist.length →
      (∀ x ∈ L, x ≤ hist.length) →
      let res := L.foldl (fun b i =>
        if (parseChain who hist b).length < (parseChain who hist i).length then i else b) acc
      res ≤ hist.length ∧
        (parseChain who hist acc).length ≤ (parseChain who hist res).length ∧
        ∀ x ∈ L, (parseChain who hist x).length ≤ (parseChain who hist res).length := by
    intro L
    induction L with
    | nil => intro acc ha _; exact ⟨ha, le_rfl, fun _ h => nomatch h⟩
    | cons a rest ih =>
        intro acc ha hl
        dsimp only [List.foldl_cons]
        have ha_mem : a ≤ hist.length := hl a (List.mem_cons_self)
        have hrest_mem : ∀ x ∈ rest, x ≤ hist.length := fun x hx => hl x (List.mem_cons_of_mem _ hx)
        by_cases hlt : (parseChain who hist acc).length < (parseChain who hist a).length
        · simp only [hlt, ↓reduceIte]
          rcases ih a ha_mem hrest_mem with ⟨h1, h2, h3⟩
          refine ⟨h1, le_trans (Nat.le_of_lt hlt) h2, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact h2
          · exact h3 x hx'
        · simp only [hlt, ↓reduceIte]
          rcases ih acc ha hrest_mem with ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_trans (Nat.le_of_not_lt hlt) h2
          · exact h3 x hx'
  have h0 := hinv (List.range (hist.length + 1)) 0 (Nat.zero_le _)
    (fun x hx => Nat.lt_succ_iff.mp (List.mem_range.mp hx))
  exact ⟨h0.1, fun i hi => h0.2.2 i (List.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

/-- Shared BEGY '19 `Algorithm 1` decoding rule (`lines 871–874`): returns `(aliceOut, bobOut)`. -/
def sharedDecode {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out) (x : X) (y : Y)
    (hist : List (Alg1Entry n)) : Out × Out :=
  let j := bestPrefixIndex .alice hist
  let jp := bestPrefixIndex .bob hist
  let gA_Alice : Nat → Bool := fun r => decide (r ≤ j) && isUncorruptedAlice π₀ x hist r
  let gB_Alice : Nat → Bool := fun r => decide (r ∈ parseChain .bob hist jp)
  let gA_Bob : Nat → Bool := fun r => decide (r ∈ parseChain .alice hist j)
  let gB_Bob : Nat → Bool := fun r => decide (r ≤ jp) && isUncorruptedBob π₀ y hist r
  let tA := tempTranscriptOf hist (gUnion gA_Alice gB_Alice) hist.length
  let tB := tempTranscriptOf hist (gUnion gA_Bob gB_Bob) hist.length
  (π₀.decode (tA.take π₀.len), π₀.decode (tB.take π₀.len))

/-- Helper: Any longest chain `P = parseChain who hist j` (`j = bestPrefixIndex who hist`) decomposes
as an uncorrupted prefix `≤ u₀` plus corrupted rounds `> u₀`. Whenever `u* ≤ min u₀ v₀` satisfies
`|(impliedTranscript π₀ x y hist u*).length| ≥ π₀.len`, `sharedDecode` outputs `(π₀.run x y, π₀.run x y)`. -/
theorem sharedDecode_correct_of_goodPrefix {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (Alg1Entry n)) (hn : hist.length ≤ n)
    {u0 v0 : Nat}
    (hu_le : u0 ≤ bestPrefixIndex .alice hist)
    (hv_le : v0 ≤ bestPrefixIndex .bob hist)
    (hPA_below : ∀ r ≤ u0, decide (r ∈ parseChain .alice hist (bestPrefixIndex .alice hist)) =
      isUncorruptedAlice π₀ x hist r)
    (hPB_below : ∀ r ≤ v0, decide (r ∈ parseChain .bob hist (bestPrefixIndex .bob hist)) =
      isUncorruptedBob π₀ y hist r)
    (hlen : π₀.len ≤ (impliedTranscript π₀ x y hist (min u0 v0)).length) :
    sharedDecode π₀ x y hist = (π₀.run x y, π₀.run x y) := by
  let u := min u0 v0
  have hu_le_n : u ≤ hist.length := by
    have hb := (bestPrefixIndex_spec .alice hist).1
    omega
  have hT_eq_A : tempTranscriptOf hist
      (gUnion (fun r => decide (r ≤ bestPrefixIndex .alice hist) && isUncorruptedAlice π₀ x hist r)
        (fun r => decide (r ∈ parseChain .bob hist (bestPrefixIndex .bob hist)))) u =
      impliedTranscript π₀ x y hist u := by
    apply tempTranscriptOf_congr
    intro r _ hr
    have hrj : r ≤ bestPrefixIndex .alice hist := by omega
    have hrv : r ≤ v0 := by omega
    dsimp only [gUnion, isUncorruptedBoth]
    simp only [hrj, decide_true, Bool.true_and, hPB_below r hrv]
  have hT_eq_B : tempTranscriptOf hist
      (gUnion (fun r => decide (r ∈ parseChain .alice hist (bestPrefixIndex .alice hist)))
        (fun r => decide (r ≤ bestPrefixIndex .bob hist) && isUncorruptedBob π₀ y hist r)) u =
      impliedTranscript π₀ x y hist u := by
    apply tempTranscriptOf_congr
    intro r _ hr
    have hrjp : r ≤ bestPrefixIndex .bob hist := by omega
    have hru : r ≤ u0 := by omega
    dsimp only [gUnion, isUncorruptedBoth]
    simp only [hrjp, decide_true, Bool.true_and, hPA_below r hru]
  have hpref_impl := begy_lemma_4_2 π₀ x y hist hn u hu_le_n
  have hlen_impl : (impliedTranscript π₀ x y hist u).length = π₀.len := by
    dsimp only [u] at hu_le_n hpref_impl ⊢
    have hle : (impliedTranscript π₀ x y hist (min u0 v0)).length ≤ π₀.len := by
      have ht := congrArg List.length hpref_impl
      rw [π₀.transcriptPrefix_length] at ht
      omega
    omega
  have htake_impl : (impliedTranscript π₀ x y hist u).take π₀.len = π₀.transcript x y := by
    have h1 := hpref_impl
    rw [hlen_impl] at h1
    rw [h1]
    have hlen_tr : (π₀.transcriptPrefix x y π₀.len).length = π₀.len := π₀.transcript_length x y
    nth_rw 1 [← hlen_tr]
    rw [List.take_length]
    rfl
  dsimp only [sharedDecode, BinAltProto.run]
  rcases tempTranscriptOf_prefix_mono hist
      (gUnion (fun r => decide (r ≤ bestPrefixIndex .alice hist) && isUncorruptedAlice π₀ x hist r)
        (fun r => decide (r ∈ parseChain .bob hist (bestPrefixIndex .bob hist)))) hu_le_n with ⟨sA, hsA⟩
  rcases tempTranscriptOf_prefix_mono hist
      (gUnion (fun r => decide (r ∈ parseChain .alice hist (bestPrefixIndex .alice hist)))
        (fun r => decide (r ≤ bestPrefixIndex .bob hist) && isUncorruptedBob π₀ y hist r)) hu_le_n with ⟨sB, hsB⟩
  rw [hsA, hT_eq_A, hsB, hT_eq_B]
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega), htake_impl]

/-! ## Section 4: `Claim 4.4`, `Lemmas 4.5–4.6`, `[BEGY-E5]` `Theorem 4.7`, & `Proposition 4.9` -/

/-- Boolean-predicate round counter over `1 .. r` (`∑_{q=1}^r [P q]`). -/
def countPredUp (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | r + 1 => countPredUp P r + if P (r + 1) then 1 else 0

/-- `countPredUp` is monotone non-decreasing in the upper limit `r`. -/
theorem countPredUp_mono (P : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    countPredUp P a ≤ countPredUp P b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact le_rfl
  | succ b' ih =>
      by_cases ha : a = b' + 1
      · subst ha; exact le_rfl
      · have hle := ih (by omega)
        dsimp only [countPredUp]
        omega

/-- `countPredUp` congruence on `(0, lim]`. -/
theorem countPredUp_congr (P Q : Nat → Bool) (lim : Nat)
    (h : ∀ r, 0 < r → r ≤ lim → P r = Q r) :
    countPredUp P lim = countPredUp Q lim := by
  induction lim with
  | zero => rfl
  | succ k ih =>
      dsimp only [countPredUp]
      rw [ih (fun r h1 h2 => h r h1 (by omega)), h (k + 1) (Nat.succ_pos k) le_rfl]

/-- Additivity of `countPredUp` over disjoint Boolean predicates `Q₁, Q₂` covering `P`. -/
theorem countPredUp_disjoint_add (P Q₁ Q₂ : Nat → Bool) (lim : Nat)
    (hcov : ∀ r, 0 < r → r ≤ lim → (P r = true ↔ Q₁ r = true ∨ Q₂ r = true))
    (hdisj : ∀ r, 0 < r → r ≤ lim → ¬(Q₁ r = true ∧ Q₂ r = true)) :
    countPredUp P lim = countPredUp Q₁ lim + countPredUp Q₂ lim := by
  induction lim with
  | zero => rfl
  | succ k ih =>
      have ih0 := ih (fun r h1 h2 => hcov r h1 (by omega)) (fun r h1 h2 => hdisj r h1 (by omega))
      dsimp only [countPredUp]
      have hck := hcov (k + 1) (Nat.succ_pos k) le_rfl
      have hdk := hdisj (k + 1) (Nat.succ_pos k) le_rfl
      cases hP : P (k + 1) <;> cases h1 : Q₁ (k + 1) <;> cases h2 : Q₂ (k + 1) <;>
        simp_all <;> omega

/-- Splitting `countPredUp P lim` at an intermediate bound `a ≤ lim`. -/
def countPredBetween (P : Nat → Bool) (a b : Nat) : Nat :=
  countPredUp P b - countPredUp P a

/-- Exact `countPredUp` sum decomposition at `a ≤ b`. -/
theorem countPredUp_eq_add_between (P : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    countPredUp P b = countPredUp P a + countPredBetween P a b := by
  dsimp only [countPredBetween]
  have hm := countPredUp_mono P hab
  omega

/-- Monotonicity of `countPredUp` under pointwise implication on `(0, lim]`. -/
theorem countPredUp_le_of_imp (P Q : Nat → Bool) (lim : Nat)
    (himp : ∀ r, 0 < r → r ≤ lim → P r = true → Q r = true) :
    countPredUp P lim ≤ countPredUp Q lim := by
  induction lim with
  | zero => exact le_rfl
  | succ k ih =>
      have ih0 := ih (fun r h1 h2 => himp r h1 (by omega))
      dsimp only [countPredUp]
      cases hP : P (k + 1) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
      | true =>
          have hQ := himp (k + 1) (Nat.succ_pos k) le_rfl hP
          simp only [hQ, ↓reduceIte]; omega

/-- Upper bound for a strictly decreasing list `L` (`L.Pairwise (· > ·)`) bounded in `(0, lim]`
and satisfying `P`. -/
theorem pairwise_gt_length_le_countPredUp :
    ∀ (lim : Nat) (P : Nat → Bool) (L : List Nat),
      L.Pairwise (· > ·) → (∀ q ∈ L, 0 < q ∧ q ≤ lim ∧ P q = true) →
      L.length ≤ countPredUp P lim
  | 0, _, [], _, _ => by simp
  | 0, _, a :: _, _, hmem => by
      have ha := hmem a (List.mem_cons_self)
      omega
  | lim + 1, P, L, hpw, hmem => by
      dsimp only [countPredUp]
      cases L with
      | nil => simp
      | cons a rest =>
          have hpw' := List.pairwise_cons.mp hpw
          have ha := hmem a (List.mem_cons_self)
          have hrest_mem : ∀ q ∈ rest, 0 < q ∧ q ≤ lim ∧ P q = true := by
            intro q hq
            have hq0 := hmem q (List.mem_cons_of_mem _ hq)
            have hlt := hpw'.1 q hq
            exact ⟨hq0.1, by omega, hq0.2.2⟩
          by_cases ha_top : a = lim + 1
          · subst ha_top
            simp only [ha.2.2, ↓reduceIte, List.length_cons]
            have hsub := pairwise_gt_length_le_countPredUp lim P rest hpw'.2 hrest_mem
            omega
          · have hmem' : ∀ q ∈ a :: rest, 0 < q ∧ q ≤ lim ∧ P q = true := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨ha.1, by omega, ha.2.2⟩
              · exact hrest_mem q hq'
            have hsub := pairwise_gt_length_le_countPredUp lim P (a :: rest) hpw hmem'
            split_ifs <;> omega

/-- Exact equality when `L.Pairwise (· > ·)` characterizes `{q ∈ (0, lim] | P q = true}`. -/
theorem pairwise_gt_length_eq_countPredUp :
    ∀ (lim : Nat) (P : Nat → Bool) (L : List Nat),
      L.Pairwise (· > ·) →
      (∀ q ∈ L, 0 < q ∧ q ≤ lim) →
      (∀ q, 0 < q → q ≤ lim → (q ∈ L ↔ P q = true)) →
      L.length = countPredUp P lim
  | 0, _, [], _, _, _ => by simp [countPredUp]
  | 0, _, a :: _, _, hbd, _ => by
      have ha := hbd a (List.mem_cons_self)
      omega
  | lim + 1, P, L, hpw, hbd, hiff => by
      dsimp only [countPredUp]
      by_cases htop : lim + 1 ∈ L
      · cases L with
        | nil => simp at htop
        | cons a rest =>
            have hpw' := List.pairwise_cons.mp hpw
            have ha : a = lim + 1 := by
              rcases List.mem_cons.mp htop with rfl | ht'
              · rfl
              · have hab := hbd a (List.mem_cons_self)
                have hgt := hpw'.1 (lim + 1) ht'
                omega
            subst ha
            have hPtop : P (lim + 1) = true := (hiff (lim + 1) (Nat.succ_pos lim) le_rfl).mp htop
            simp only [hPtop, ↓reduceIte, List.length_cons]
            have hrbd : ∀ q ∈ rest, 0 < q ∧ q ≤ lim := by
              intro q hq
              have hq0 := hbd q (List.mem_cons_of_mem _ hq)
              have hlt := hpw'.1 q hq
              exact ⟨hq0.1, by omega⟩
            have hriff : ∀ q, 0 < q → q ≤ lim → (q ∈ rest ↔ P q = true) := by
              intro q hq1 hq2
              have h0 := hiff q hq1 (by omega)
              rw [← h0, List.mem_cons]
              constructor
              · exact fun h => Or.inr h
              · rintro (rfl | h)
                · omega
                · exact h
            have hsub := pairwise_gt_length_eq_countPredUp lim P rest hpw'.2 hrbd hriff
            omega
      · have hPf : P (lim + 1) = false := by
          by_cases hPt : P (lim + 1) = true
          · exfalso; exact htop ((hiff (lim + 1) (Nat.succ_pos lim) le_rfl).mpr hPt)
          · cases h : P (lim + 1) <;> simp_all
        simp only [hPf, Bool.false_eq_true, ↓reduceIte]
        have hbd' : ∀ q ∈ L, 0 < q ∧ q ≤ lim := by
          intro q hq
          have hq0 := hbd q hq
          have hne : q ≠ lim + 1 := fun heq => htop (heq ▸ hq)
          exact ⟨hq0.1, by omega⟩
        have hiff' : ∀ q, 0 < q → q ≤ lim → (q ∈ L ↔ P q = true) := fun q h1 h2 =>
          hiff q h1 (by omega)
        exact pairwise_gt_length_eq_countPredUp lim P L hpw hbd' hiff'

/-- Equivalence between `countParty who (hist.take r)` and `countPredUp` over `speakerAt?`. -/
theorem countPredUp_speaker_eq_countParty {n : Nat} (who : Party) (hist : List (Alg1Entry n)) :
    ∀ r ≤ hist.length,
      countPredUp (fun q => decide (speakerAt? hist q = some who)) r =
        countParty who (hist.take r) := by
  intro r hr
  induction r with
  | zero => simp [countPredUp, countParty]
  | succ k ih =>
      have hk := ih (by omega)
      have htk : hist.take (k + 1) = hist.take k ++ [hist[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      have hsp : speakerAt? hist (k + 1) = some hist[k].1 := by
        dsimp only [speakerAt?]
        have hc : 0 < k + 1 ∧ k + 1 ≤ hist.length := ⟨Nat.succ_pos k, hr⟩
        simp only [hc, and_self, ↓reduceDIte, Nat.add_sub_cancel]
      dsimp only [countPredUp]
      have hite : (if decide (speakerAt? hist (k + 1) = some who) = true then 1 else 0) =
          if hist[k].1 = who then 1 else 0 := by
        rw [hsp]; by_cases hw : hist[k].1 = who <;> simp [hw]
      rw [hk, htk, countParty_append, hite]
      dsimp only [countParty]
      by_cases hw : hist[k].1 = who <;> simp [hw]

/-- Downward and upward suffix invariance of `parseFrom`: if `r ∈ parseFrom sender hist cur`, then
every `q ≤ r` belongs to `parseFrom sender hist cur` iff `q ∈ parseFrom sender hist r`. -/
theorem parseFrom_mem_le_iff {n : Nat} (sender : Party) (hist : List (Alg1Entry n)) :
    ∀ cur r : Nat, r ∈ parseFrom sender hist cur →
      ∀ q : Nat, q ≤ r → (q ∈ parseFrom sender hist cur ↔ q ∈ parseFrom sender hist r) := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      intro r hr q hqr
      by_cases hrc : r = c
      · subst hrc; exact Iff.rfl
      · have hrsub := parseFrom_subset_le sender hist c r hr
        rw [parseFrom] at hr ⊢
        by_cases hc : 0 < c ∧ c ≤ hist.length
        · simp only [hc, and_self, ↓reduceIte] at hr ⊢
          cases hs : speakerAt? hist c with
          | none => rw [hs] at hr; simp at hr
          | some sp =>
              cases hm : msgAt? hist c with
              | none => rw [hs, hm] at hr; simp at hr
              | some m =>
                  rw [hs, hm] at hr
                  dsimp only at hr ⊢
                  by_cases hsp : sp = sender
                  · simp only [hsp, ↓reduceIte] at hr ⊢
                    cases m with
                    | erased => simp at hr
                    | valid link _ =>
                        dsimp only at hr ⊢
                        by_cases hlt : link.val < c
                        · simp only [hlt, ↓reduceIte] at hr ⊢
                          have hr' : r ∈ parseFrom sender hist link.val := by
                            rcases List.mem_cons.mp hr with rfl | hmem
                            · exact absurd rfl hrc
                            · exact hmem
                          have hqc : q ≠ c := by omega
                          have ih0 := ih link.val hlt r hr' q hqr
                          simp only [List.mem_cons, hqc, false_or]
                          exact ih0
                        · simp only [hlt, ↓reduceIte] at hr ⊢
                          have hrc' := List.mem_singleton.mp hr
                          exact absurd hrc' hrc
                  · simp only [hsp, ↓reduceIte] at hr; simp at hr
        · simp only [hc, ↓reduceIte] at hr; simp at hr

/-- Largest uncorrupted round in a strictly decreasing chain `P` (`0` if `P.filter unc = []`). -/
def largestUnc (unc : Nat → Bool) (P : List Nat) : Nat :=
  match P.filter unc with
  | [] => 0
  | u :: _ => u

private theorem largestUnc_spec {unc : Nat → Bool} {P : List Nat} (hpw : P.Pairwise (· > ·)) :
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

/-- Structural split of `P = parseChain who hist (bestPrefixIndex who hist)` around `u₀`:
every `r ≤ u₀` in `P` coincides with `unc r`, every `r ∈ P` above `u₀` is corrupted (`cor r`),
and `|P| ≥ countPredUp unc hist.length` bounds skipped uncorrupted rounds `> u₀` by `w`. -/
theorem parseChain_best_split {n : Nat} {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (Alg1Entry n))
    (hn : hist.length ≤ n) :
    let unc : Nat → Bool := fun r => (partyTraceAux π₀ who ownNext hist hist.length).1 r
    let cor : Nat → Bool := fun r => decide (speakerAt? hist r = some who) && !(unc r)
    let j := bestPrefixIndex who hist
    let P := parseChain who hist j
    let u0 := largestUnc unc P
    let w := (P.filter fun r => decide (u0 < r)).length
    u0 ≤ j ∧ j ≤ hist.length ∧
    (u0 = 0 ∨ (0 < u0 ∧ unc u0 = true ∧ speakerAt? hist u0 = some who)) ∧
    (∀ r ≤ u0, decide (r ∈ P) = unc r) ∧
    (∀ r ∈ P, u0 < r → cor r = true) ∧
    P.length = countPredUp unc u0 + w ∧
    countPredUp unc hist.length ≤ P.length ∧
    w ≤ countPredBetween cor u0 hist.length := by
  intro unc cor j P u0 w
  have hj_spec := bestPrefixIndex_spec who hist
  have hj_le : j ≤ hist.length := hj_spec.1
  have hpw : P.Pairwise (· > ·) := parseFrom_strictly_decreasing who hist (prevSameParty hist who j)
  have hsub : ∀ q ∈ P, 0 < q ∧ q ≤ j ∧ speakerAt? hist q = some who := fun q hq => by
    have h1 := parseFrom_subset_le who hist (prevSameParty hist who j) q hq
    have hp := prevSameParty_lt hist who j
    exact ⟨h1.1, Nat.le_trans h1.2.1 hp, h1.2.2.2⟩
  have hu0_disj := largestUnc_spec (unc := unc) hpw
  change (u0 = 0 ∧ ∀ q ∈ P, unc q = false) ∨
    (u0 ∈ P ∧ unc u0 = true ∧ ∀ q ∈ P, unc q = true → q ≤ u0) at hu0_disj
  have hu0_pos_disj : u0 = 0 ∨ (0 < u0 ∧ unc u0 = true ∧ speakerAt? hist u0 = some who) := by
    rcases hu0_disj with ⟨h0, _⟩ | ⟨hm, hu, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨(hsub u0 hm).1, hu, (hsub u0 hm).2.2⟩
  have hu0_le_j : u0 ≤ j := by
    rcases hu0_disj with ⟨h0, _⟩ | ⟨hm, _⟩
    · rw [h0]; exact Nat.zero_le _
    · exact (hsub u0 hm).2.1
  have hbelow : ∀ r ≤ u0, decide (r ∈ P) = unc r := by
    rcases hu0_disj with ⟨h0, _⟩ | ⟨hm, hu, _⟩
    · intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      have h0n : 0 ∉ P := fun h => by have := (hsub 0 h).1; omega
      have hu0f : unc 0 = false := by
        cases h : unc 0 with
        | false => rfl
        | true => have := ((partyTraceAux_spec π₀ who ownNext hist hist.length).1 0 h).1; omega
      simp [h0n, hu0f]
    · intro r hr
      have hiff := parseFrom_mem_le_iff who hist (prevSameParty hist who j) u0 hm r hr
      have hc0 : parseChain who hist u0 = parseFrom who hist u0 := by
        dsimp only [parseChain]
        have hp_u0 : prevSameParty hist who u0 = u0 := by
          rcases (hsub u0 hm) with ⟨hup, _, hsp⟩
          have hue : u0 = (u0 - 1) + 1 := by omega
          conv_lhs => rw [hue]
          dsimp only [prevSameParty]
          rw [← hue, hsp]
          simp
        rw [hp_u0]
      have hc1 := begy_lemma_4_1_chain π₀ who ownNext hist hn (by omega) (hsub u0 hm).2.2 hu r
      rw [hc0] at hc1
      have hmain : r ∈ P ↔ unc r = true := by
        change r ∈ parseFrom who hist (prevSameParty hist who j) ↔ unc r = true
        rw [hiff, hc1]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hr, h⟩⟩
      cases huncr : unc r with
      | true => simp [hmain.mpr huncr]
      | false =>
          have hnm : r ∉ P := fun h => by rw [hmain.mp h] at huncr; cases huncr
          simp [hnm]
  have habove : ∀ r ∈ P, u0 < r → cor r = true := by
    intro r hr hgt
    have hsp := (hsub r hr).2.2
    have huf : unc r = false := by
      rcases hu0_disj with ⟨_, hnone⟩ | ⟨_, _, hmax⟩
      · exact hnone r hr
      · by_contra hut
        have ht : unc r = true := Bool.eq_true_of_not_eq_false hut
        have := hmax r hr ht
        omega
    simp [cor, hsp, huf]
  have hplen : P.length = countPredUp unc u0 + w := by
    let P_le := P.filter fun r => decide (r ≤ u0)
    have hsplit_len : ∀ L : List Nat,
        L.length = (L.filter fun r => decide (r ≤ u0)).length +
          (L.filter fun r => decide (u0 < r)).length := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih =>
          rw [List.filter_cons, List.filter_cons]
          by_cases h : a ≤ u0
          · have hnot : ¬(u0 < a) := by omega
            simp [h, hnot, List.length_cons]; omega
          · have hgt : u0 < a := by omega
            simp [h, hgt, List.length_cons]; omega
    have hle_eq : P_le.length = countPredUp unc u0 := by
      refine pairwise_gt_length_eq_countPredUp u0 unc P_le (hpw.filter _) ?_ ?_
      · intro q hq
        have hm := List.mem_filter.mp hq
        exact ⟨(hsub q hm.1).1, decide_eq_true_eq.mp hm.2⟩
      · intro q hq1 hq2
        have hb := hbelow q hq2
        simp only [P_le, List.mem_filter, decide_eq_true_iff]
        constructor
        · rintro ⟨hqm, _⟩
          have hd : decide (q ∈ P) = true := decide_eq_true_eq.mpr hqm
          rw [← hb, hd]
        · intro hqu; refine ⟨?_, hq2⟩
          by_contra hnm; simp [hnm] at hb; rw [hb] at hqu; cases hqu
    rw [hsplit_len P, hle_eq]
  have hunc_le_p : countPredUp unc hist.length ≤ P.length := by
    let lastUnc := largestUnc unc ((List.range (hist.length + 1)).reverse)
    have hunc_imp : ∀ r, 0 < r → r ≤ hist.length → unc r = true →
        decide (r ≤ (List.finRange hist.length).length) = true := fun r _ h => by
      simp [h]
    suffices h : ∃ rstar ≤ hist.length,
        countPredUp unc hist.length ≤ (parseChain who hist rstar).length from by
      rcases h with ⟨rstar, hrs, hlen⟩
      exact le_trans hlen (hj_spec.2 rstar hrs)
    have hex : ∀ m : Nat, m ≤ hist.length →
        ∃ rstar ≤ m, countPredUp unc m ≤ (parseChain who hist rstar).length := by
      intro m hm
      induction m with
      | zero => exact ⟨0, le_rfl, Nat.zero_le _⟩
      | succ k ih =>
          by_cases hk1 : unc (k + 1) = true
          · refine ⟨k + 1, le_rfl, ?_⟩
            have hsp := ((partyTraceAux_spec π₀ who ownNext hist hist.length).1 (k + 1) hk1).2.2
            have heq : (parseChain who hist (k + 1)).length = countPredUp unc (k + 1) := by
              refine pairwise_gt_length_eq_countPredUp (k + 1) unc _
                (parseFrom_strictly_decreasing _ _ _) ?_ ?_
              · intro q hq
                have h1 := parseFrom_subset_le who hist (prevSameParty hist who (k + 1)) q hq
                exact ⟨h1.1, Nat.le_trans h1.2.1 (prevSameParty_lt _ _ _)⟩
              · intro q hq1 hq2
                rw [begy_lemma_4_1_chain π₀ who ownNext hist hn hm hsp hk1 q]
                exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hq2, h⟩⟩
            omega
          · rcases ih (by omega) with ⟨rstar, hrs, hle⟩
            refine ⟨rstar, by omega, ?_⟩
            have huf : unc (k + 1) = false := Bool.eq_false_of_not_eq_true hk1
            dsimp only [countPredUp]
            rw [huf]
            simpa using hle
    exact hex hist.length le_rfl
  have hw_le : w ≤ countPredBetween cor u0 hist.length := by
    dsimp only [w, countPredBetween]
    have hpw_gt : (P.filter fun r => decide (u0 < r)).Pairwise (· > ·) := hpw.filter _
    have hgt_mem : ∀ q ∈ (P.filter fun r => decide (u0 < r)),
        0 < q ∧ q ≤ hist.length ∧ (decide (u0 < q) && cor q) = true := by
      intro q hq
      have hm := List.mem_filter.mp hq
      have hlt := decide_eq_true_eq.mp hm.2
      exact ⟨(hsub q hm.1).1, le_trans (hsub q hm.1).2.1 hj_le,
        Bool.and_eq_true_iff.mpr ⟨hm.2, habove q hm.1 hlt⟩⟩
    have hcnt := pairwise_gt_length_le_countPredUp hist.length
      (fun r => decide (u0 < r) && cor r) _ hpw_gt hgt_mem
    have hsplit : countPredUp cor hist.length =
        countPredUp cor u0 + countPredUp (fun r => decide (u0 < r) && cor r) hist.length := by
      clear * - hj_le hu0_le_j
      suffices h : ∀ b,
          countPredUp (fun r => decide (u0 < r) && cor r) b + countPredUp cor (min b u0) =
            countPredUp cor b from by
        have h0 := h hist.length
        rw [Nat.min_eq_right (le_trans hu0_le_j hj_le)] at h0
        omega
      intro b
      induction b with
      | zero => simp [countPredUp]
      | succ k ih =>
          dsimp only [countPredUp]
          by_cases hk : k + 1 ≤ u0
          · have hmin1 : min (k + 1) u0 = k + 1 := Nat.min_eq_left hk
            have hmin2 : min k u0 = k := Nat.min_eq_left (by omega)
            have ih0 := ih
            rw [hmin2] at ih0
            rw [hmin1]
            have hng : ¬(u0 < k + 1) := by omega
            dsimp only [countPredUp]
            simp only [hng, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            omega
          · have hgt : u0 < k + 1 := by omega
            have hmin1 : min (k + 1) u0 = u0 := Nat.min_eq_right (by omega)
            have hmin2 : min k u0 = u0 := Nat.min_eq_right (by omega)
            have ih0 := ih
            rw [hmin2] at ih0
            rw [hmin1]
            simp only [hgt, decide_true, Bool.true_and]
            split_ifs <;> omega
    omega
  exact ⟨hu0_le_j, hj_le, hu0_pos_disj, hbelow, habove, hplen, hunc_le_p, hw_le⟩

/-! ### Subsection 4.2: Epoch Partition, `Lemma 4.6`, Repaired `Claim 4.4`, & `[BEGY-E5]` -/

/-- Number of completed `[A, B, A]` (`!aSkipped && bSkipped`) epochs in `eps`. -/
def countExtraA (eps : List Alg1Epoch) : Nat :=
  eps.countP fun ep => !ep.aSkipped && ep.bSkipped

/-- Number of completed `[A, B, B]` (`aSkipped && !bSkipped`) epochs in `eps`. -/
def countExtraB (eps : List Alg1Epoch) : Nat :=
  eps.countP fun ep => ep.aSkipped && !ep.bSkipped

/-- Number of completed `2`-round (`aSkipped == bSkipped`) epochs in `eps`. -/
def countBothEp (eps : List Alg1Epoch) : Nat :=
  eps.countP fun ep => ep.aSkipped == ep.bSkipped

/-- Number of completed Alice-skipped (`aSkipped = true`) epochs in `eps`. -/
def countSkipA (eps : List Alg1Epoch) : Nat :=
  eps.countP fun ep => ep.aSkipped

/-- Number of completed Bob-skipped (`bSkipped = true`) epochs in `eps`. -/
def countSkipB (eps : List Alg1Epoch) : Nat :=
  eps.countP fun ep => ep.bSkipped

/-- Number of completed Alice-uncorrupted epochs (`uncA ep.startRound`) in `eps`. -/
def countEpochsAliceUnc (uncA : Nat → Bool) (eps : List Alg1Epoch) : Nat :=
  eps.countP fun ep => uncA ep.startRound

/-- Number of completed Alice-skipped Alice-uncorrupted epochs (`Lemma 4.5` literal counter). -/
def countEpochsAliceSkippedUnc (uncA : Nat → Bool) (eps : List Alg1Epoch) : Nat :=
  eps.countP fun ep => ep.aSkipped && uncA ep.startRound

/-- Last Bob round of an `Alg1Epoch` (`ep.startRound + 2` for `[A, B, B]`, else `ep.startRound + 1`). -/
def Alg1Epoch.lastBob (ep : Alg1Epoch) : Nat :=
  if ep.extraSpeaker = some .bob then ep.startRound + 2 else ep.startRound + 1

/-- Next Alice round immediately following `ep.lastBob` (`ep.startRound + 2` for `2`-round or
`[A, B, A]`, `ep.startRound + 3` for `[A, B, B]`). -/
def Alg1Epoch.nextAliceAfterBob (ep : Alg1Epoch) : Nat :=
  if ep.extraSpeaker = some .bob then ep.startRound + 3 else ep.startRound + 2

/-- Number of completed epochs ending strictly before `lim` whose `lastBob` is Bob-uncorrupted. -/
def countEpochsBobLastUnc (uncB : Nat → Bool) (eps : List Alg1Epoch) (lim : Nat) : Nat :=
  eps.countP fun ep => decide (ep.endRound < lim) && uncB ep.lastBob

private theorem count_ep_cons_same (ep : Alg1Epoch) (eps : List Alg1Epoch)
    (h : ep.aSkipped = ep.bSkipped) :
    countBothEp (ep :: eps) = countBothEp eps + 1 ∧
    countExtraA (ep :: eps) = countExtraA eps ∧
    countExtraB (ep :: eps) = countExtraB eps ∧
    countSkipA (ep :: eps) = countSkipA eps + (if ep.aSkipped then 1 else 0) ∧
    countSkipB (ep :: eps) = countSkipB eps + (if ep.bSkipped then 1 else 0) := by
  cases hA : ep.aSkipped <;> cases hB : ep.bSkipped <;>
    simp_all [countBothEp, countExtraA, countExtraB, countSkipA, countSkipB]

private theorem count_ep_cons_extraB (ep : Alg1Epoch) (eps : List Alg1Epoch)
    (hA : ep.aSkipped = true) (hB : ep.bSkipped = false) :
    countBothEp (ep :: eps) = countBothEp eps ∧
    countExtraA (ep :: eps) = countExtraA eps ∧
    countExtraB (ep :: eps) = countExtraB eps + 1 ∧
    countSkipA (ep :: eps) = countSkipA eps + 1 ∧
    countSkipB (ep :: eps) = countSkipB eps := by
  simp [countBothEp, countExtraA, countExtraB, countSkipA, countSkipB, hA, hB]

private theorem count_ep_cons_extraA (ep : Alg1Epoch) (eps : List Alg1Epoch)
    (hA : ep.aSkipped = false) (hB : ep.bSkipped = true) :
    countBothEp (ep :: eps) = countBothEp eps ∧
    countExtraA (ep :: eps) = countExtraA eps + 1 ∧
    countExtraB (ep :: eps) = countExtraB eps ∧
    countSkipA (ep :: eps) = countSkipA eps ∧
    countSkipB (ep :: eps) = countSkipB eps + 1 := by
  simp [countBothEp, countExtraA, countExtraB, countSkipA, countSkipB, hA, hB]

private theorem extractEpochsAux_struct_nil {r j rem : Nat} (hrem : 2 * 0 + 3 * 0 + 3 * 0 + rem = r + 1 - j) :
    ([] : List Alg1Epoch).length =
      countBothEp [] + countExtraA [] + countExtraB [] ∧
    0 = countSkipA [] ∧
    0 = countSkipB [] ∧
    2 * countBothEp [] + 3 * countExtraA [] + 3 * countExtraB [] + rem = r + 1 - j ∧
    (∀ ep ∈ ([] : List Alg1Epoch), j ≤ ep.startRound ∧ ep.endRound ≤ r) ∧
    ([] : List Alg1Epoch).Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) :=
  ⟨by simp [countBothEp, countExtraA, countExtraB], by simp [countSkipA], by simp [countSkipB],
   by simpa [countBothEp, countExtraA, countExtraB] using hrem,
   fun _ hm => (List.mem_nil_iff _).mp hm |>.elim, List.Pairwise.nil⟩

/-- Pure structural decomposition of `extractEpochsAux thresh hist r j`: counters, epoch-length sum,
and pairwise strictly increasing epoch intervals. -/
theorem extractEpochsAux_struct {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n)) :
    ∀ d (r j : Nat), r + 1 - j ≤ d → 1 ≤ j →
      let res := extractEpochsAux thresh hist r j
      let eps := res.1
      eps.length = countBothEp eps + countExtraA eps + countExtraB eps ∧
      res.2.1 = countSkipA eps ∧
      res.2.2.1 = countSkipB eps ∧
      2 * countBothEp eps + 3 * countExtraA eps + 3 * countExtraB eps +
        (res.2.2.2.1 + res.2.2.2.2) = r + 1 - j ∧
      (∀ ep ∈ eps, j ≤ ep.startRound ∧ ep.endRound ≤ r) ∧
      eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro r j hbd hj1
      rw [extractEpochsAux]
      by_cases hdone : r < j
      · simp only [hdone, ↓reduceIte]
        exact extractEpochsAux_struct_nil (by omega)
      · by_cases h1 : r = j
        · subst h1
          simp only [hdone, ↓reduceIte]
          exact extractEpochsAux_struct_nil (by omega)
        · simp only [hdone, h1, ↓reduceIte]
          by_cases haT : decide ((parseChain .alice hist (j + 1)).length ≤ thresh) = true <;>
            by_cases hbT : decide ((parseChain .bob hist (j + 1)).length ≤ thresh) = true
          · simp only [haT, hbT, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2; simp only [↓reduceIte]
              exact extractEpochsAux_struct_nil (by omega)
            · simp only [h2, ↓reduceIte]
              rcases ih (d - 1) (by omega) r (j + 2) (by omega) (by omega) with
                ⟨hl, hsA, hsB, htot, hmem, hpw⟩
              have hcnt := count_ep_cons_same ⟨j, j + 1, true, true, none⟩
                (extractEpochsAux thresh hist r (j + 2)).1 rfl
              simp only [List.length_cons, haT, hbT, ite_true] at hcnt ⊢
              refine ⟨by omega, by omega, by omega, by omega, fun ep hep => ?_,
                List.pairwise_cons.mpr ⟨fun ep hep => ?_, hpw⟩⟩
              · rcases List.mem_cons.mp hep with rfl | hep'
                · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
                · have := hmem ep hep'; exact ⟨by omega, this.2⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self (j + 1)) (hmem ep hep).1
          · have hbF : decide ((parseChain .bob hist (j + 1)).length ≤ thresh) = false :=
              Bool.eq_false_of_not_eq_true hbT
            simp only [haT, hbF, Bool.not_false, Bool.and_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2; simp only [↓reduceIte]
              exact extractEpochsAux_struct_nil (by omega)
            · simp only [h2, ↓reduceIte]
              rcases ih (d - 1) (by omega) r (j + 3) (by omega) (by omega) with
                ⟨hl, hsA, hsB, htot, hmem, hpw⟩
              have hcnt := count_ep_cons_extraB ⟨j, j + 2, true, false, some .bob⟩
                (extractEpochsAux thresh hist r (j + 3)).1 rfl rfl
              simp only [List.length_cons, haT, hbF, ite_true, ite_false, Bool.false_eq_true] at hcnt ⊢
              refine ⟨by omega, by omega, by omega, by omega, fun ep hep => ?_,
                List.pairwise_cons.mpr ⟨fun ep hep => ?_, hpw⟩⟩
              · rcases List.mem_cons.mp hep with rfl | hep'
                · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
                · have := hmem ep hep'; exact ⟨by omega, this.2⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self (j + 2)) (hmem ep hep).1
          · have haF : decide ((parseChain .alice hist (j + 1)).length ≤ thresh) = false :=
              Bool.eq_false_of_not_eq_true haT
            simp only [haF, hbT, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2; simp only [↓reduceIte]
              exact extractEpochsAux_struct_nil (by omega)
            · simp only [h2, ↓reduceIte]
              rcases ih (d - 1) (by omega) r (j + 3) (by omega) (by omega) with
                ⟨hl, hsA, hsB, htot, hmem, hpw⟩
              have hcnt := count_ep_cons_extraA ⟨j, j + 2, false, true, some .alice⟩
                (extractEpochsAux thresh hist r (j + 3)).1 rfl rfl
              simp only [List.length_cons, haF, hbT, ite_true, ite_false, Bool.false_eq_true] at hcnt ⊢
              refine ⟨by omega, by omega, by omega, by omega, fun ep hep => ?_,
                List.pairwise_cons.mpr ⟨fun ep hep => ?_, hpw⟩⟩
              · rcases List.mem_cons.mp hep with rfl | hep'
                · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
                · have := hmem ep hep'; exact ⟨by omega, this.2⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self (j + 2)) (hmem ep hep).1
          · have haF : decide ((parseChain .alice hist (j + 1)).length ≤ thresh) = false :=
              Bool.eq_false_of_not_eq_true haT
            have hbF : decide ((parseChain .bob hist (j + 1)).length ≤ thresh) = false :=
              Bool.eq_false_of_not_eq_true hbT
            simp only [haF, hbF, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : r = j + 1
            · subst h2; simp only [↓reduceIte]
              exact extractEpochsAux_struct_nil (by omega)
            · simp only [h2, ↓reduceIte]
              rcases ih (d - 1) (by omega) r (j + 2) (by omega) (by omega) with
                ⟨hl, hsA, hsB, htot, hmem, hpw⟩
              have hcnt := count_ep_cons_same ⟨j, j + 1, false, false, none⟩
                (extractEpochsAux thresh hist r (j + 2)).1 rfl
              simp only [List.length_cons, haF, hbF, ite_false, Bool.false_eq_true] at hcnt ⊢
              refine ⟨by omega, by omega, by omega, by omega, fun ep hep => ?_,
                List.pairwise_cons.mpr ⟨fun ep hep => ?_, hpw⟩⟩
              · rcases List.mem_cons.mp hep with rfl | hep'
                · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
                · have := hmem ep hep'; exact ⟨by omega, this.2⟩
              · exact lt_of_lt_of_le (Nat.lt_succ_self (j + 1)) (hmem ep hep).1

private theorem countSkipA_add_extraA_eq_countSkipB_add_extraB :
    ∀ eps : List Alg1Epoch,
      countSkipA eps + countExtraA eps = countSkipB eps + countExtraB eps
  | [] => rfl
  | ep :: rest => by
      have ih := countSkipA_add_extraA_eq_countSkipB_add_extraB rest
      dsimp only [countSkipA, countExtraA, countSkipB, countExtraB, List.countP_cons] at ih ⊢
      cases hA : ep.aSkipped <;> cases hB : ep.bSkipped <;> simp [hA, hB] at ⊢ <;> omega

/-- Exact round-count and epoch-partition summary at `j = 1` for `r ≤ hist.length`. -/
theorem extractEpochsAux_partition {n : Nat} (thresh : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsNext thresh hist) {r : Nat} (hr : r ≤ hist.length) :
    let res := extractEpochsAux thresh hist r 1
    let eps := res.1
    eps.Pairwise (fun e₁ e₂ => e₁.endRound < e₂.startRound) ∧
    eps.length = countBothEp eps + countExtraA eps + countExtraB eps ∧
    res.2.1 = countSkipA eps ∧
    res.2.2.1 = countSkipB eps ∧
    countParty .alice (hist.take r) = eps.length + countExtraA eps + res.2.2.2.1 ∧
    countParty .bob (hist.take r) = eps.length + countExtraB eps + res.2.2.2.2 ∧
    2 * countBothEp eps + 3 * countExtraA eps + 3 * countExtraB eps +
      (res.2.2.2.1 + res.2.2.2.2) = r ∧
    res.2.2.2.2 ≤ res.2.2.2.1 ∧ res.2.2.2.1 ≤ 1 ∧ res.2.2.2.2 ≤ 1 ∧
    (∀ ep ∈ eps, 1 ≤ ep.startRound ∧ ep.endRound ≤ r ∧
      (ep.endRound - ep.startRound = 1 ∨ ep.endRound - ep.startRound = 2) ∧
      speakerAt? hist ep.startRound = some .alice ∧
      speakerAt? hist (ep.startRound + 1) = some .bob ∧
      (ep.aSkipped = true ↔ (parseChain .alice hist (ep.startRound + 1)).length ≤ thresh) ∧
      (ep.bSkipped = true ↔ (parseChain .bob hist (ep.startRound + 1)).length ≤ thresh) ∧
      (ep.endRound = ep.startRound + 2 →
        ep.aSkipped ≠ ep.bSkipped ∧ speakerAt? hist ep.endRound = ep.extraSpeaker ∧
        (ep.extraSpeaker = some .bob ↔ ep.aSkipped = true ∧ ep.bSkipped = false) ∧
        (ep.extraSpeaker = some .alice ↔ ep.bSkipped = true ∧ ep.aSkipped = false)) ∧
      (ep.endRound = ep.startRound + 1 → ep.aSkipped = ep.bSkipped ∧ ep.extraSpeaker = none)) := by
  have hst := extractEpochsAux_struct thresh hist (r + 1) r 1 (by omega) le_rfl
  have hex := extractEpochsAux_exact thresh hist hfol (r + 1) r 1 hr (by omega) le_rfl
    (fun k _ _ sA sB => (nextStepAux_shift thresh (hist.take k)
      ((hist.take k).length + 2) 1 sA sB 0 0 (by omega)).1)
  rw [countPartyRange_one_eq_countParty_take .alice hist r hr,
    countPartyRange_one_eq_countParty_take .bob hist r hr] at hex
  rcases hst with ⟨hl, hsA, hsB, htot, _, hpw⟩
  rcases hex with ⟨hsum, hbal, _, hremle, hrA1, hrB1, heps⟩
  have hsk := countSkipA_add_extraA_eq_countSkipB_add_extraB (extractEpochsAux thresh hist r 1).1
  have hrB_eq : countParty .bob (hist.take r) = (hist.take r).length - countParty .alice (hist.take r) := by
    have := countParty_sum (hist.take r); omega
  have hlen_t : (hist.take r).length = r := List.length_take_of_le hr
  have hrem_e : r + 1 - 1 = r := by omega
  rw [hrem_e] at htot hsum hbal
  refine ⟨hpw, hl, hsA, hsB, by omega, by omega, by omega, hremle, hrA1, hrB1, heps⟩

private theorem parseChain_length_le_countParty {n : Nat} (who : Party)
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

private theorem alg1_prefix_2m_ind {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsNext m hist) (hm : 2 * m ≤ hist.length) :
    ∀ t ≤ m,
      (∀ q, 0 < q → q ≤ 2 * t →
        speakerAt? hist q = some (if q % 2 = 1 then .alice else .bob)) ∧
      (∀ i sA sB, 2 * t ≤ i → i ≤ hist.length →
        nextStepAux m (hist.take i) 1 sA sB =
          nextStepAux m (hist.take i) (2 * t + 1) (sA + t) (sB + t)) := by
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
        dsimp only [alg1Next]
        rw [hnxt (2 * t') 0 0 le_rfl (by omega),
          nextStepAux_take_match m hist 2 (2 * t') (2 * t' + 1) (0 + t') (0 + t')
            (by omega) (by omega)]
        simp
      have hsp2 : speakerAt? hist (2 * t' + 2) = some .bob := by
        have hfk := hfol (2 * t' + 1) (by omega)
        rw [hfk]
        congr 1
        dsimp only [alg1Next]
        rw [hnxt (2 * t' + 1) 0 0 (by omega) (by omega),
          nextStepAux_take_match m hist 2 (2 * t' + 1) (2 * t' + 1) (0 + t') (0 + t')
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
        exact le_trans (parseChain_length_le_countParty .alice hist ht_le) (by omega)
      have hbSkip : (parseChain .bob hist (2 * t' + 2)).length ≤ m := by
        exact le_trans (parseChain_length_le_countParty .bob hist ht_le) (by omega)
      refine ⟨halt', fun i sA sB hi2 hi_le => ?_⟩
      rw [hnxt i sA sB (by omega) hi_le]
      rw [nextStepAux_take_match m hist (i + 2) i (2 * t' + 1) (sA + t') (sB + t') hi_le (by omega)]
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
      simp only [haT, hbT, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h22]
      have haddA : sA + t' + 1 = sA + (t' + 1) := by omega
      have haddB : sB + t' + 1 = sB + (t' + 1) := by omega
      rw [haddA, haddB]

/-- **`Lemma 4.6` (`BEGY '19`):** Under `HistFollowsNext m hist` with `2 * m ≤ hist.length`, the
first `2 * m` rounds strictly alternate between `.alice` (odd rounds) and `.bob` (even rounds),
giving `m` Alice rounds, `m` Bob rounds, `alg1SkipCounts m (hist.take (2 * m)) = (m, m)`, and
splitting `extractEpochsAux m hist r 1` (`2 * m < r ≤ hist.length`) into `m` prefix `both`-skipped
epochs followed by `extractEpochsAux m hist r (2 * m + 1)`. -/
theorem begy_lemma_4_6_prefix {n : Nat} (m : Nat) (hist : List (Alg1Entry n))
    (hfol : HistFollowsNext m hist) (hm : 2 * m ≤ hist.length) :
    (∀ q, 0 < q → q ≤ 2 * m →
      speakerAt? hist q = some (if q % 2 = 1 then .alice else .bob)) ∧
    countParty .alice (hist.take (2 * m)) = m ∧
    countParty .bob (hist.take (2 * m)) = m ∧
    alg1SkipCounts m (hist.take (2 * m)) = (m, m) ∧
    (∀ r, 2 * m < r → r ≤ hist.length →
      let pfx := extractEpochsAux m hist r 1
      let suf := extractEpochsAux m hist r (2 * m + 1)
      ∃ eps1 : List Alg1Epoch,
        eps1.length = m ∧
        (∀ ep ∈ eps1, 1 ≤ ep.startRound ∧ ep.endRound ≤ 2 * m ∧
          ep.endRound = ep.startRound + 1 ∧ ep.aSkipped = true ∧ ep.bSkipped = true ∧
          ep.extraSpeaker = none) ∧
        pfx.1 = eps1 ++ suf.1 ∧
        pfx.2.1 = m + suf.2.1 ∧
        pfx.2.2.1 = m + suf.2.2.1 ∧
        pfx.2.2.2 = suf.2.2.2) := by
  have hind := alg1_prefix_2m_ind m hist hfol hm m le_rfl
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
  have hsk : alg1SkipCounts m (hist.take (2 * m)) = (m, m) := by
    dsimp only [alg1SkipCounts]
    rw [hnxt (2 * m) 0 0 le_rfl hm, nextStepAux]
    have hlen : (hist.take (2 * m)).length = 2 * m := List.length_take_of_le hm
    have hc : (hist.take (2 * m)).length + 1 ≤ 2 * m + 1 := by omega
    simp only [hc, ↓reduceDIte, Nat.zero_add]
  have hsplit : ∀ t ≤ m, ∀ r, 2 * t < r → r ≤ hist.length →
      let pfx := extractEpochsAux m hist r 1
      let suf := extractEpochsAux m hist r (2 * t + 1)
      ∃ eps1 : List Alg1Epoch,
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
          decide_eq_true (le_trans (parseChain_length_le_countParty .alice hist ht2_le) (by omega))
        have hbT : decide ((parseChain .bob hist (2 * t' + 2)).length ≤ m) = true :=
          decide_eq_true (le_trans (parseChain_length_le_countParty .bob hist ht2_le) (by omega))
        have hstep : extractEpochsAux m hist r (2 * t' + 1) =
            (⟨2 * t' + 1, 2 * t' + 2, true, true, none⟩ ::
                (extractEpochsAux m hist r (2 * (t' + 1) + 1)).1,
              1 + (extractEpochsAux m hist r (2 * (t' + 1) + 1)).2.1,
              1 + (extractEpochsAux m hist r (2 * (t' + 1) + 1)).2.2.1,
              (extractEpochsAux m hist r (2 * (t' + 1) + 1)).2.2.2) := by
          conv_lhs => rw [extractEpochsAux]
          have hrlt : ¬ r < 2 * t' + 1 := by omega
          have hreq : ¬ r = 2 * t' + 1 := by omega
          have hr1 : ¬ r = (2 * t' + 1) + 1 := by omega
          have h21 : (2 * t' + 1) + 1 = 2 * t' + 2 := by omega
          have h22 : (2 * t' + 1) + 2 = 2 * (t' + 1) + 1 := by omega
          simp only [hrlt, hreq, ↓reduceIte]
          rw [h21]
          simp only [haT, hbT, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            hr1, h22]
        refine ⟨eps1 ++ [⟨2 * t' + 1, 2 * t' + 2, true, true, none⟩],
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
  exact ⟨halt, hcA, hcB, hsk, fun r hr1 hr2 => hsplit m le_rfl r hr1 hr2⟩

end PNP.BEGY19BlockchainFeedbackCodingCore




