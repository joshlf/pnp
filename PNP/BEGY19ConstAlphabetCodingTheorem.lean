/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BEGY19BlockchainFeedbackTheorem

/-!
# Constant-Alphabet Blockchain Coding (`Alg 3–4`, `[BEGY-E2]`, `[BEGY-E4]`, `Theorem 5.3`)

This module formalizes Section 5 of Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew,
*Optimal Short-Circuit Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`):

1. **Constant-Size Alphabet `SmallMsg C` & Base-`C` Block Encoding:**
   - Defines `SmallMsgType` (`std`, `start`, `cont`, `stop`), `SmallPayload C` (`[C] ∪ {0, 1, ∅}`),
     and `SmallMsg C` of exact cardinality `(C + 1) * 4 * (C + 3)`.
   - Formalizes MSB-first base-`C` offset encoding `digitsBasePos` / `fromDigitsBase`, proving
     exact round-trip recovery (`fromDigitsBase_digitsBasePos`) and exact length `Nat.log C x + 1`
     (`begy_e2_encoding_witness` refuting published `⌈log_C t⌉` at `t = C^2` and handling `k = 0`).
2. **Repaired `Algorithm 3` (`Parse` / `EffectiveAddress`) & `Algorithm 4` (`[BEGY-E4a/b]`):**
   - `effectiveAddressSmall` returns `some (j_start, val)` and advances inner `.stop` blocks via
     `j_start - val` rather than `j_stop - val` (`[BEGY-E4a]`), while `.start` clamps `link := 0`.
   - `smallPartyStep` commits `pendingStack` and `lastUnc` updates strictly after noiseless feedback
     confirms uncorrupted delivery (`[BEGY-E4b]`).
   - Certifies concrete `decide` witnesses comparing naive vs. repaired `Algorithm 3–4` on `C = 4`
     non-nested (`[1..9]`) and nested (`n = 22, 29`) traces (`begy_e4_counterexamples_and_repairs`).
3. **Overhead Potential (`Lemma 5.2`) & Constant-Alphabet Resilience (`Theorem 5.3`):**
   - Proves the pure-`Nat` encoding inequality `C * (Nat.log C t + 1) ≤ 2 * t` for `C ≥ 4, t ≥ C`
     (`begy_lemma_5_2_encoding_bound`), deriving `|E_S| ≤ 2 * n / C` and `|E_A| + |E_B| ≤ a * n / b`
     for `C := chooseSmallC a b` via the potential `C * (uncEnc + pendingStack.length) ≤ 2 * lastUnc`.
   - Translates `SmallEntry C` transcripts to `Alg1Entry (5 * m)` (`smallToLargeHist`) preserving
     `parseSmallChain` identically (`parseSmallChain_eq_parseChain_smallToLarge`), reducing
     compiled `alg34ToFeedbackProto` directly to `begy_theorem_4_7_eps` (`begy_theorem_5_3`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19ConstAlphabetCodingTheorem

open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore
open PNP.BEGY19RepairedNextEpochsCore
open PNP.BEGY19RepairedNextEpochs
open PNP.BEGY19BlockchainFeedbackTheorem

/-! ## Section 1: Constant-Size Alphabet `SmallMsg C` & Base-`C` Offset Encoding (`[BEGY-E2]`) -/

/-- Message tag in `Algorithm 3–4`: normal protocol symbol (`std`) or link-encoding delimiters. -/
inductive SmallMsgType where
  | std
  | start
  | cont
  | stop
  deriving DecidableEq, Repr

instance : Fintype SmallMsgType where
  elems := {.std, .start, .cont, .stop}
  complete x := by cases x <;> simp

/-- Constant tag alphabet `SmallMsgType` has exact cardinality `4`. -/
@[simp]
theorem fintype_card_smallMsgType : Fintype.card SmallMsgType = 4 := by decide

/-- Payload symbol in `[C] ∪ {0, 1, ∅}` (`digit d` encodes base-`C` offset fragments). -/
inductive SmallPayload (C : Nat) where
  | digit (d : Fin C)
  | bit (b : Bool)
  | empty
  deriving DecidableEq, Repr

instance (C : Nat) : Fintype (SmallPayload C) where
  elems := ((Finset.univ : Finset (Fin C)).image SmallPayload.digit) ∪
    {.bit false, .bit true, .empty}
  complete x := by
    cases x with
    | digit d => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩)
    | bit b => cases b <;> simp
    | empty => simp

/-- Exact cardinality `|SmallPayload C| = C + 3`. -/
theorem fintype_card_smallPayload (C : Nat) : Fintype.card (SmallPayload C) = C + 3 := by
  have hdisj : Disjoint ((Finset.univ : Finset (Fin C)).image SmallPayload.digit)
      ({SmallPayload.bit false, SmallPayload.bit true, SmallPayload.empty} :
        Finset (SmallPayload C)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
    simp at hy
  have hinj : Function.Injective (SmallPayload.digit : Fin C → SmallPayload C) := by
    intro a b hab; injection hab
  have htail : ({SmallPayload.bit false, SmallPayload.bit true, SmallPayload.empty} :
      Finset (SmallPayload C)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  change (((Finset.univ : Finset (Fin C)).image SmallPayload.digit) ∪
    {SmallPayload.bit false, SmallPayload.bit true, SmallPayload.empty}).card = C + 3
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_fin, htail]

/-- Constant-size symbol alphabet `Σ_C = {0..C} × {std, start, cont, stop} × ([C] ∪ {0, 1, ∅})`. -/
structure SmallMsg (C : Nat) where
  link : Fin (C + 1)
  msgType : SmallMsgType
  msg : SmallPayload C
  deriving DecidableEq, Repr

instance (C : Nat) : Nonempty (SmallMsg C) :=
  ⟨⟨⟨0, Nat.zero_lt_succ C⟩, .std, .empty⟩⟩

instance (C : Nat) : Fintype (SmallMsg C) where
  elems := ((Finset.univ : Finset (Fin (C + 1))) ×ˢ
      ((Finset.univ : Finset SmallMsgType) ×ˢ (Finset.univ : Finset (SmallPayload C)))).image
    (fun t => ⟨t.1, t.2.1, t.2.2⟩)
  complete x := by
    refine Finset.mem_image.mpr ⟨(x.link, (x.msgType, x.msg)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    · cases x; rfl

/-- Exact cardinality `|SmallMsg C| = (C + 1) * 4 * (C + 3)`. -/
theorem fintype_card_smallMsg (C : Nat) :
    Fintype.card (SmallMsg C) = (C + 1) * 4 * (C + 3) := by
  have hinj : Function.Injective (fun t : Fin (C + 1) × SmallMsgType × SmallPayload C =>
      (⟨t.1, t.2.1, t.2.2⟩ : SmallMsg C)) := by
    rintro ⟨l1, t1, p1⟩ ⟨l2, t2, p2⟩ h
    injection h with hl ht hp
    subst hl; subst ht; subst hp; rfl
  change (((Finset.univ : Finset (Fin (C + 1))) ×ˢ
      ((Finset.univ : Finset SmallMsgType) ×ˢ
        (Finset.univ : Finset (SmallPayload C)))).image
    (fun t => (⟨t.1, t.2.1, t.2.2⟩ : SmallMsg C))).card = (C + 1) * 4 * (C + 3)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
    Finset.card_fin]
  have h1 : (Finset.univ : Finset SmallMsgType).card = 4 := fintype_card_smallMsgType
  have h2 : (Finset.univ : Finset (SmallPayload C)).card = C + 3 := fintype_card_smallPayload C
  rw [h1, h2, Nat.mul_assoc]

/-- Valid `std` symbol predicate: `msgType = .std` and payload is `.bit b` or `.empty`. -/
def SmallMsg.isValidStd {C : Nat} (m : SmallMsg C) : Bool :=
  match m.msgType, m.msg with
  | .std, .bit _ => true
  | .std, .empty => true
  | _, _ => false

/-- Extract `Payload` (`Algorithm 1` payload) from a `SmallPayload C`. -/
def smallPayloadToLarge {C : Nat} : SmallPayload C → Payload
  | .bit b => .bit b
  | .empty => .empty
  | .digit _ => .empty

/-- Extract `SmallPayload C` from a `Payload` (`Algorithm 1` payload). -/
def largePayloadToSmall {C : Nat} : Payload → SmallPayload C
  | .bit b => .bit b
  | .empty => .empty

/-- `smallPayloadToLarge` is left-inverse to `largePayloadToSmall`. -/
@[simp]
theorem smallPayloadToLarge_largePayloadToSmall {C : Nat} (p : Payload) :
    smallPayloadToLarge (largePayloadToSmall (C := C) p) = p := by
  cases p <;> rfl

/-- Extract optional `Bool` from a `SmallMsg C` (only valid `std` messages carry `π₀` bits). -/
def SmallMsg.payloadOpt {C : Nat} : SmallMsg C → Option Bool
  | ⟨_, .std, .bit b⟩ => some b
  | _ => none

/-- A single received channel entry in `Algorithm 3–4` storing speaker and `SmallMsg C`. -/
abbrev SmallEntry (C : Nat) := Party × SmallMsg C

/-- Speaker at 1-indexed round `r` (`1 ≤ r ≤ hist.length`) in a `SmallEntry C` trace. -/
def speakerAtS? {C : Nat} (hist : List (SmallEntry C)) (r : Nat) : Option Party :=
  if h : 0 < r ∧ r ≤ hist.length then some hist[r - 1].1 else none

/-- Received `SmallMsg C` at 1-indexed round `r` (`1 ≤ r ≤ hist.length`). -/
def msgAtS? {C : Nat} (hist : List (SmallEntry C)) (r : Nat) : Option (SmallMsg C) :=
  if h : 0 < r ∧ r ≤ hist.length then some hist[r - 1].2 else none

/-- Latest round `≤ limit` spoken by `who` in `SmallEntry C` trace (`0` if none). -/
def prevSamePartyS {C : Nat} (hist : List (SmallEntry C)) (who : Party) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      match speakerAtS? hist (k + 1) with
      | some sp => if sp = who then k + 1 else prevSamePartyS hist who k
      | none => prevSamePartyS hist who k

/-- Latest round `< r` spoken by the opposite party in `SmallEntry C` trace (`0` if none). -/
def prevOppositeS {C : Nat} (hist : List (SmallEntry C)) (r : Nat) : Nat :=
  match speakerAtS? hist r with
  | some sp => prevSamePartyS hist sp.other (r - 1)
  | none => 0

/-- Prefix truncation `hist.take k` preserves `speakerAtS? hist r` for `r ≤ k`. -/
theorem speakerAtS?_take {C : Nat} (hist : List (SmallEntry C)) (k r : Nat) (hr : r ≤ k) :
    speakerAtS? (hist.take k) r = speakerAtS? hist r := by
  dsimp only [speakerAtS?]
  by_cases h1 : 0 < r ∧ r ≤ hist.length
  · have h2 : 0 < r ∧ r ≤ (hist.take k).length := by
      rw [List.length_take]; exact ⟨h1.1, Nat.le_min.mpr ⟨hr, h1.2⟩⟩
    simp only [h1, h2, and_self, ↓reduceDIte]
    congr 2
    exact List.getElem_take
  · have h2 : ¬ (0 < r ∧ r ≤ (hist.take k).length) := by rw [List.length_take]; omega
    simp only [h1, h2, ↓reduceDIte]

/-- Prefix truncation `hist.take k` preserves `msgAtS? hist r` for `r ≤ k`. -/
theorem msgAtS?_take {C : Nat} (hist : List (SmallEntry C)) (k r : Nat) (hr : r ≤ k) :
    msgAtS? (hist.take k) r = msgAtS? hist r := by
  dsimp only [msgAtS?]
  by_cases h1 : 0 < r ∧ r ≤ hist.length
  · have h2 : 0 < r ∧ r ≤ (hist.take k).length := by
      rw [List.length_take]; exact ⟨h1.1, Nat.le_min.mpr ⟨hr, h1.2⟩⟩
    simp only [h1, h2, and_self, ↓reduceDIte]
    congr 2
    exact List.getElem_take
  · have h2 : ¬ (0 < r ∧ r ≤ (hist.take k).length) := by rw [List.length_take]; omega
    simp only [h1, h2, ↓reduceDIte]

/-- Appending `ext` preserves `speakerAtS? hist r` for `r ≤ hist.length`. -/
theorem speakerAtS?_append_left {C : Nat} (hist ext : List (SmallEntry C)) (r : Nat)
    (hr : r ≤ hist.length) :
    speakerAtS? (hist ++ ext) r = speakerAtS? hist r := by
  have htake : (hist ++ ext).take hist.length = hist := by simp
  have ht := speakerAtS?_take (hist ++ ext) hist.length r hr
  rw [htake] at ht
  exact ht.symm

/-- Appending `ext` preserves `msgAtS? hist r` for `r ≤ hist.length`. -/
theorem msgAtS?_append_left {C : Nat} (hist ext : List (SmallEntry C)) (r : Nat)
    (hr : r ≤ hist.length) :
    msgAtS? (hist ++ ext) r = msgAtS? hist r := by
  have htake : (hist ++ ext).take hist.length = hist := by simp
  have ht := msgAtS?_take (hist ++ ext) hist.length r hr
  rw [htake] at ht
  exact ht.symm

/-- `prevSamePartyS hist who k` is bounded above by `k`. -/
theorem prevSamePartyS_lt {C : Nat} (hist : List (SmallEntry C)) (who : Party) :
    ∀ k : Nat, prevSamePartyS hist who k ≤ k
  | 0 => le_rfl
  | k + 1 => by
      dsimp only [prevSamePartyS]
      cases speakerAtS? hist (k + 1) with
      | none => exact Nat.le_trans (prevSamePartyS_lt hist who k) (Nat.le_succ k)
      | some sp =>
          dsimp only
          by_cases hsp : sp = who
          · simp [hsp]
          · simp [hsp]; exact Nat.le_trans (prevSamePartyS_lt hist who k) (Nat.le_succ k)

/-- MSB-first base-`C` digits of natural number `x` (`[]` when `x = 0`). -/
def digitsBasePos (C : Nat) (hC : 2 ≤ C) : Nat → List (Fin C)
  | 0 => []
  | x + 1 =>
      have _ : (x + 1) / C < x + 1 := Nat.div_lt_self (Nat.succ_pos x) (by omega)
      digitsBasePos C hC ((x + 1) / C) ++ [⟨(x + 1) % C, Nat.mod_lt _ (by omega)⟩]
termination_by x => x

/-- Decode an MSB-first list of base-`C` digits back into a `Nat`. -/
def fromDigitsBase (C : Nat) (ds : List (Fin C)) : Nat :=
  ds.foldl (fun acc d => acc * C + d.val) 0

/-- `fromDigitsBase` decomposes across list concatenation via base shifting. -/
@[simp]
theorem fromDigitsBase_append (C : Nat) (a b : List (Fin C)) :
    fromDigitsBase C (a ++ b) =
      b.foldl (fun acc d => acc * C + d.val) (fromDigitsBase C a) := by
  dsimp only [fromDigitsBase]
  exact List.foldl_append

/-- Exact round-trip decoding `fromDigitsBase C (digitsBasePos C hC x) = x`. -/
theorem fromDigitsBase_digitsBasePos (C : Nat) (hC : 2 ≤ C) (x : Nat) :
    fromDigitsBase C (digitsBasePos C hC x) = x := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [digitsBasePos, fromDigitsBase]
      | succ k =>
          rw [digitsBasePos, fromDigitsBase_append, List.foldl_cons, List.foldl_nil]
          have hsub := ih ((k + 1) / C) (Nat.div_lt_self (Nat.succ_pos k) (by omega))
          rw [hsub, Nat.mul_comm]
          exact Nat.div_add_mod (k + 1) C

/-- Exact digit length of `digitsBasePos C hC x` for `1 ≤ x`: `Nat.log C x + 1`. -/
theorem digitsBasePos_length (C : Nat) (hC : 2 ≤ C) (x : Nat) (hx : 1 ≤ x) :
    (digitsBasePos C hC x).length = Nat.log C x + 1 := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ k =>
          rw [digitsBasePos, List.length_append, List.length_singleton]
          by_cases hlt : k + 1 < C
          · have hd : (k + 1) / C = 0 := Nat.div_eq_of_lt hlt
            rw [hd, digitsBasePos, List.length_nil, Nat.log_of_lt hlt]
          · have hge : C ≤ k + 1 := Nat.le_of_not_lt hlt
            have hq : 1 ≤ (k + 1) / C := Nat.div_pos hge (by omega)
            have ih0 := ih ((k + 1) / C) (Nat.div_lt_self (Nat.succ_pos k) (by omega)) hq
            rw [ih0, Nat.log_of_one_lt_of_le (by omega) hge]

/-- When `C < x` and `2 ≤ C`, `digitsBasePos C hC x` has length at least `2`. -/
theorem two_le_digitsBasePos_length {C x : Nat} (hC : 2 ≤ C) (hx : C < x) :
    2 ≤ (digitsBasePos C hC x).length := by
  rw [digitsBasePos_length C hC x (by omega)]
  have hpos : 0 < Nat.log C x := Nat.log_pos (by omega) (by omega)
  omega

/-- Pure-`Nat` encoding-overhead inequality (`[BEGY-E2]`): for all `C ≥ 4` and `t ≥ C`,
`C * (Nat.log C t + 1) ≤ 2 * t`. -/
theorem begy_lemma_5_2_encoding_bound (C t : Nat) (hC : 4 ≤ C) (ht : C ≤ t) :
    C * (Nat.log C t + 1) ≤ 2 * t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
      by_cases hlt : t < C * C
      · have hlog : Nat.log C t = 1 := by
          have h1 : 1 ≤ Nat.log C t := Nat.log_pos (by omega) ht
          have h2 : Nat.log C t < 2 := by
            rw [Nat.log_lt_iff_lt_pow (by omega) (by omega), pow_two]
            exact hlt
          omega
        rw [hlog]
        omega
      · have hge2 : C * C ≤ t := Nat.le_of_not_lt hlt
        have hq : C ≤ t / C := Nat.le_div_iff_mul_le (by omega) |>.mpr hge2
        have hq_lt : t / C < t := Nat.div_lt_self (by omega) (by omega)
        have ih0 := ih (t / C) hq_lt hq
        rw [Nat.log_of_one_lt_of_le (by omega) ht]
        have hmul : C * (t / C) ≤ t := Nat.mul_div_le t C
        have h4 : 4 * (t / C) ≤ t := Nat.le_trans (Nat.mul_le_mul_right (t / C) hC) hmul
        calc C * (Nat.log C (t / C) + 1 + 1)
            = C * (Nat.log C (t / C) + 1) + C := by ring
          _ ≤ 2 * (t / C) + C := by omega
          _ ≤ 3 * (t / C) := by omega
          _ ≤ 8 * (t / C) := by omega
          _ ≤ 2 * t := by omega

/-- `[BEGY-E2]` Concrete witnesses refuting `⌈log_C t⌉` at `t = C^2` (`C = 4, t = 16` takes `3`
base-4 digits `[1, 0, 0]`, whereas `Nat.log 4 16 = 2`) and certifying `k = 0` (`|E_A| = 0`). -/
theorem begy_e2_encoding_witness :
    Nat.log 4 16 = 2 ∧
    (digitsBasePos 4 (by omega) 16).length = 3 ∧
    (digitsBasePos 4 (by omega) 16).map Fin.val = [1, 0, 0] ∧
    fromDigitsBase 4 (digitsBasePos 4 (by omega) 16) = 16 ∧
    4 * (Nat.log 4 16 + 1) ≤ 2 * 16 := by
  have hlog4 : Nat.log 4 4 = 1 := by
    rw [Nat.log_of_one_lt_of_le (by omega) le_rfl, Nat.div_self (by omega), Nat.log_of_lt (by omega)]
  have hlog16 : Nat.log 4 16 = 2 := by
    rw [Nat.log_of_one_lt_of_le (by omega) (by omega), show (16 : Nat) / 4 = 4 from rfl, hlog4]
  have hd1 : digitsBasePos 4 (by omega) 1 = [⟨1, by omega⟩] := by
    rw [digitsBasePos]; simp [digitsBasePos]
  have hd4 : digitsBasePos 4 (by omega) 4 = [⟨1, by omega⟩, ⟨0, by omega⟩] := by
    rw [digitsBasePos]; simp [hd1]
  have hd16 : digitsBasePos 4 (by omega) 16 =
      [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] := by
    rw [digitsBasePos]; simp [hd4]
  refine ⟨hlog16, by simp [hd16], by simp [hd16], fromDigitsBase_digitsBasePos 4 (by omega) 16, ?_⟩
  omega

/-- Ceiling integer division `⌈a / b⌉` for `b ≥ 1`. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Choice of constant alphabet base `C = max 4 (2 ^ ⌈log₂ ⌈4b/a⌉⌉)` for `ε = a / b` (`[BEGY-E2]`),
guaranteeing `4 ≤ C`, `log₂ C ∈ ℕ`, and `4 * b ≤ a * C`. -/
def chooseSmallC (a b : Nat) : Nat :=
  max 4 (2 ^ Nat.clog 2 (ceilDiv (4 * b) a))

/-- Constant alphabet parameter `chooseSmallC a b` is always at least `4`. -/
theorem chooseSmallC_ge_four (a b : Nat) : 4 ≤ chooseSmallC a b :=
  le_max_left _ _

/-- For `1 ≤ a`, `chooseSmallC a b` satisfies `4 * b ≤ a * chooseSmallC a b`. -/
theorem chooseSmallC_mul_bound {a b : Nat} (ha : 1 ≤ a) :
    4 * b ≤ a * chooseSmallC a b := by
  have hclog : ceilDiv (4 * b) a ≤ 2 ^ Nat.clog 2 (ceilDiv (4 * b) a) :=
    (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
  have hceil : 4 * b ≤ a * ceilDiv (4 * b) a := by
    dsimp only [ceilDiv]
    have h1 := Nat.lt_div_mul_add (a := 4 * b + a - 1) (b := a) ha
    rw [Nat.mul_comm a]
    omega
  exact le_trans hceil (Nat.mul_le_mul_left a (le_trans hclog (le_max_right _ _)))

/-- Build the frame sequence `[(.start, d₀), (.cont, d₁), ..., (.stop, d_{k-1})]` from `ds`
assuming `2 ≤ ds.length` (returns `[]` for degenerate shorter lists). -/
def framesFromDigits {C : Nat} : List (Fin C) → List (SmallMsgType × SmallPayload C)
  | [] => []
  | [_] => []
  | d0 :: d1 :: rest =>
      let rec goContStop : Fin C → List (Fin C) → List (SmallMsgType × SmallPayload C)
        | last, [] => [(.stop, .digit last)]
        | cur, nxt :: tl => (.cont, .digit cur) :: goContStop nxt tl
      (.start, .digit d0) :: goContStop d1 rest

/-- Tail frame sequence `[(.cont, d₁), ..., (.stop, d_{k-1})]` for non-empty remaining digits. -/
def tailFramesFromDigits {C : Nat} : List (Fin C) → List (SmallMsgType × SmallPayload C)
  | [] => []
  | [last] => [(.stop, .digit last)]
  | cur :: nxt :: tl => (.cont, .digit cur) :: tailFramesFromDigits (nxt :: tl)

/-- Continuation frame list length equals digit tail length. -/
@[simp]
theorem tailFramesFromDigits_length {C : Nat} :
    ∀ ds : List (Fin C), (tailFramesFromDigits ds).length = ds.length
  | [] => rfl
  | [_] => rfl
  | _ :: nxt :: tl => by
      dsimp only [tailFramesFromDigits, List.length_cons]
      rw [tailFramesFromDigits_length (nxt :: tl)]
      rfl

/-- Non-empty frame stream splits into `.start` head and `tailFramesFromDigits`. -/
theorem framesFromDigits_eq_cons_tail {C : Nat} (d0 : Fin C) (ds : List (Fin C)) (hds : ds ≠ []) :
    framesFromDigits (d0 :: ds) = (.start, .digit d0) :: tailFramesFromDigits ds := by
  cases ds with
  | nil => exact absurd rfl hds
  | cons d1 rest =>
      dsimp only [framesFromDigits]
      congr 1
      induction rest generalizing d1 with
      | nil => rfl
      | cons d2 tl ih =>
          dsimp only [framesFromDigits.goContStop, tailFramesFromDigits]
          rw [ih d2 (by simp)]

/-- Encode offset `x` (`C < x`, `2 ≤ C`) into `[(.start, d₀), ..., (.stop, d_{k-1})]`. -/
def encodeOffset (C : Nat) (hC : 2 ≤ C) (x : Nat) : List (SmallMsgType × SmallPayload C) :=
  framesFromDigits (digitsBasePos C hC x)

/-- Base-`C` frame encoding of offset `x > C` uses `Nat.log C x + 1` symbols. -/
theorem encodeOffset_length {C x : Nat} (hC : 2 ≤ C) (hx : C < x) :
    (encodeOffset C hC x).length = Nat.log C x + 1 := by
  have hlen := two_le_digitsBasePos_length hC hx
  cases hd : digitsBasePos C hC x with
  | nil => rw [hd] at hlen; simp at hlen
  | cons d0 ds =>
      have hne : ds ≠ [] := by
        intro hnil; rw [hd, hnil] at hlen; simp at hlen
      rw [encodeOffset, hd, framesFromDigits_eq_cons_tail d0 ds hne, List.length_cons,
        tailFramesFromDigits_length]
      rw [← digitsBasePos_length C hC x (by omega), hd]
      rfl

/-! ## Section 2: Repaired `Algorithm 3` (`Parse` / `EffectiveAddress`) & `smallToLarge` Bridge (`[BEGY-E4a]`) -/

/-- Repaired `EffectiveAddress` loop (`[BEGY-E4a]`): walks backwards from `j` collecting `.cont`
payload digits into `acc`, recursing cleanly at inner `.stop` via `j_inner_start - inner_val`,
and returning `some (j_start, decoded_val)` upon hitting `.start`. -/
def effLoop {C : Nat} (sender : Party) (hist : List (SmallEntry C))
    (j : Nat) (acc : List (SmallPayload C)) : Option (Nat × Nat) :=
  if _hbd : 0 < j ∧ j ≤ hist.length then
    match speakerAtS? hist j, msgAtS? hist j with
    | some sp, some m =>
        if sp = sender then
          match m.msgType with
          | .cont =>
              if _hlt : 0 < m.link.val ∧ m.link.val < j then
                effLoop sender hist (j - m.link.val) (m.msg :: acc)
              else none
          | .start =>
              let ds : List (Fin C) := (m.msg :: acc).filterMap fun
                | .digit d => some d
                | _ => none
              some (j, fromDigitsBase C ds)
          | .stop =>
              if _hlt : 0 < m.link.val ∧ m.link.val < j then
                match effLoop sender hist (j - m.link.val) [m.msg] with
                | none => none
                | some (jStart, val) =>
                    if _hsub : 0 < val ∧ val ≤ jStart ∧ jStart ≤ j then
                      effLoop sender hist (jStart - val) acc
                    else none
              else none
          | .std => none
        else none
    | _, _ => none
  else none
termination_by j
decreasing_by
  · exact Nat.sub_lt (by omega) _hlt.1
  · exact Nat.sub_lt (by omega) _hlt.1
  · omega

/-- Repaired `EffectiveAddress(m_1..m_cur)` returning `some (j_start, offset)`. -/
def effectiveAddressSmall {C : Nat} (sender : Party) (hist : List (SmallEntry C))
    (cur : Nat) : Option (Nat × Nat) :=
  if 0 < cur ∧ cur ≤ hist.length then
    match speakerAtS? hist cur, msgAtS? hist cur with
    | some sp, some m =>
        if sp = sender ∧ m.msgType = .stop ∧ 0 < m.link.val ∧ m.link.val < cur then
          effLoop sender hist (cur - m.link.val) [m.msg]
        else none
    | _, _ => none
  else none

/-- Resolution result when walking backwards from a `.std` pointer target `p`:
either `.good q` (`q` is a valid `.std` round of `sender`), `.zero` (head of chain `0`),
or `.stopAt bad` (`bad ≤ p` is wrong-speaker or non-`std` in `smallToLarge`). -/
inductive ResolveTarget where
  | good (q : Nat)
  | zero
  | stopAt (bad : Nat)
  deriving DecidableEq, Repr

/-- Follow zero or more `.stop` encoding blocks from `p` (`1 ≤ p ≤ hist.length`) down to the
previous valid `.std` round of `sender`, `0`, or the first failing round `bad`. -/
def resolveStdTarget {C : Nat} (sender : Party) (hist : List (SmallEntry C)) (p : Nat) :
    ResolveTarget :=
  if hp : 0 < p ∧ p ≤ hist.length then
    match speakerAtS? hist p, msgAtS? hist p with
    | some sp, some m =>
        if sp = sender then
          if m.isValidStd then .good p
          else if m.msgType = .stop then
            match effectiveAddressSmall sender hist p with
            | none => .stopAt p
            | some (jStart, val) =>
                if hsub : 0 < val ∧ val ≤ jStart ∧ jStart ≤ p then
                  let q := jStart - val
                  if q = 0 then .zero
                  else
                    have _ : q < p := by omega
                    resolveStdTarget sender hist q
                else .stopAt p
          else .stopAt p
        else .stopAt p
    | _, _ => .stopAt p
  else .stopAt p
termination_by p

/-- Target resolution in standard mode returns either `.good q` bounds or fault signal. -/
theorem resolveStdTarget_bounds {C : Nat} (sender : Party) (hist : List (SmallEntry C)) :
    ∀ p : Nat, 0 < p → p ≤ hist.length →
      match resolveStdTarget sender hist p with
      | .good q => 0 < q ∧ q ≤ p ∧ q ≤ hist.length ∧
          speakerAtS? hist q = some sender ∧
          (∃ m, msgAtS? hist q = some m ∧ m.isValidStd = true)
      | .zero => True
      | .stopAt bad => 0 < bad ∧ bad ≤ p ∧ bad ≤ hist.length ∧
          (speakerAtS? hist bad ≠ some sender ∨
           ∃ m, msgAtS? hist bad = some m ∧ m.isValidStd = false) := by
  intro p
  induction p using Nat.strongRecOn with
  | ind c ih =>
      intro hc0 hcl
      rw [resolveStdTarget]
      simp only [hc0, hcl, and_self, ↓reduceDIte]
      cases hs : speakerAtS? hist c with
      | none =>
          dsimp only; refine ⟨hc0, le_rfl, hcl, Or.inl (by rw [hs]; simp)⟩
      | some sp =>
          cases hm : msgAtS? hist c with
          | none =>
              dsimp only; refine ⟨hc0, le_rfl, hcl, Or.inl ?_⟩
              dsimp only [speakerAtS?] at hs; dsimp only [msgAtS?] at hm
              simp [hc0, hcl] at hs hm
          | some m =>
              dsimp only
              by_cases hsp : sp = sender
              · simp only [hsp, ↓reduceIte]
                by_cases hst : m.isValidStd = true
                · simp only [hst, ↓reduceIte]
                  exact ⟨hc0, le_rfl, hcl, hs.trans (congrArg some hsp), m, hm, hst⟩
                · have hstF : m.isValidStd = false := Bool.eq_false_of_not_eq_true hst
                  simp only [hst, Bool.false_eq_true, ↓reduceIte]
                  by_cases hstop : m.msgType = .stop
                  · simp only [hstop, ↓reduceIte]
                    cases hea : effectiveAddressSmall sender hist c with
                    | none =>
                        dsimp only
                        exact ⟨hc0, le_rfl, hcl, Or.inr ⟨m, hm, hstF⟩⟩
                    | some pair =>
                        dsimp only
                        by_cases hsub : 0 < pair.2 ∧ pair.2 ≤ pair.1 ∧ pair.1 ≤ c
                        · simp only [hsub, ↓reduceDIte]
                          by_cases hq0 : pair.1 - pair.2 = 0
                          · simp only [hq0, ↓reduceIte]; trivial
                          · simp only [hq0, ↓reduceIte]
                            have hsub0 := ih (pair.1 - pair.2) (by omega)
                              (Nat.pos_of_ne_zero hq0) (by omega)
                            cases hr : resolveStdTarget sender hist (pair.1 - pair.2) with
                            | zero => trivial
                            | good q =>
                                rw [hr] at hsub0
                                exact ⟨hsub0.1, by omega, hsub0.2.2.1, hsub0.2.2.2.1, hsub0.2.2.2.2⟩
                            | stopAt bad =>
                                rw [hr] at hsub0
                                exact ⟨hsub0.1, by omega, hsub0.2.2.1, hsub0.2.2.2⟩
                        · simp only [hsub, ↓reduceDIte]
                          exact ⟨hc0, le_rfl, hcl, Or.inr ⟨m, hm, hstF⟩⟩
                  · simp only [hstop, ↓reduceIte]
                    exact ⟨hc0, le_rfl, hcl, Or.inr ⟨m, hm, hstF⟩⟩
              · simp only [hsp, ↓reduceIte]
                refine ⟨hc0, le_rfl, hcl, Or.inl ?_⟩
                rw [hs]; simp [hsp]

/-- Repaired `Parse` procedure (`Algorithm 3`) over `SmallEntry C` histories. -/
def parseSmallFrom {C : Nat} (sender : Party) (hist : List (SmallEntry C)) (cur : Nat) :
    List Nat :=
  if hbd : 0 < cur ∧ cur ≤ hist.length then
    match speakerAtS? hist cur, msgAtS? hist cur with
    | some sp, some m =>
        if sp = sender ∧ m.isValidStd then
          if hm0 : m.link.val = 0 then [cur]
          else if hlt : m.link.val < cur then
            match hres : resolveStdTarget sender hist (cur - m.link.val) with
            | .good q =>
                have _ : q < cur := by
                  have hb := resolveStdTarget_bounds sender hist (cur - m.link.val)
                    (by omega) (by omega)
                  rw [hres] at hb
                  omega
                cur :: parseSmallFrom sender hist q
            | .zero => [cur]
            | .stopAt _ => [cur]
          else [cur]
        else []
    | _, _ => []
  else []
termination_by cur

/-- Parse `sender`'s uncorrupted `.std` chain up to `limit` in `SmallEntry C` history. -/
def parseSmallChain {C : Nat} (sender : Party) (hist : List (SmallEntry C)) (limit : Nat) :
    List Nat :=
  parseSmallFrom sender hist (prevSamePartyS hist sender limit)

/-- Prefix-invariance of `effLoop` (`hist ++ ext`, `j ≤ hist.length`). -/
theorem effLoop_append_left {C : Nat} (sender : Party) (hist ext : List (SmallEntry C)) :
    ∀ (j : Nat) (acc : List (SmallPayload C)), j ≤ hist.length →
      effLoop sender (hist ++ ext) j acc = effLoop sender hist j acc := by
  intro j
  induction j using Nat.strongRecOn with
  | ind c ih =>
      intro acc hcl
      rw [effLoop, effLoop]
      by_cases hc : 0 < c
      · have h1 : 0 < c ∧ c ≤ (hist ++ ext).length := ⟨hc, by simp; omega⟩
        have h2 : 0 < c ∧ c ≤ hist.length := ⟨hc, hcl⟩
        simp only [h1, h2, and_self, ↓reduceDIte]
        rw [speakerAtS?_append_left hist ext c hcl, msgAtS?_append_left hist ext c hcl]
        cases speakerAtS? hist c <;> cases msgAtS? hist c <;> try rfl
        rename_i sp m
        dsimp only
        by_cases hsp : sp = sender
        · simp only [hsp, ↓reduceIte]
          cases hm : m.msgType with
          | std => rfl
          | start => rfl
          | cont =>
              dsimp only
              by_cases hlt : 0 < m.link.val ∧ m.link.val < c
              · simp only [hlt, ↓reduceDIte]
                exact ih (c - m.link.val) (by omega) (m.msg :: acc) (by omega)
              · simp only [hlt, ↓reduceDIte]
          | stop =>
              dsimp only
              by_cases hlt : 0 < m.link.val ∧ m.link.val < c
              · simp only [hlt, ↓reduceDIte]
                rw [ih (c - m.link.val) (by omega) [m.msg] (by omega)]
                cases he : effLoop sender hist (c - m.link.val) [m.msg] with
                | none => rfl
                | some pair =>
                    dsimp only
                    by_cases hsub : 0 < pair.2 ∧ pair.2 ≤ pair.1 ∧ pair.1 ≤ c
                    · simp only [hsub, ↓reduceDIte]
                      exact ih (pair.1 - pair.2) (by omega) acc (by omega)
                    · simp only [hsub, ↓reduceDIte]
              · simp only [hlt, ↓reduceDIte]
        · simp only [hsp, ↓reduceIte]
      · have h1 : ¬ (0 < c ∧ c ≤ (hist ++ ext).length) := by omega
        have h2 : ¬ (0 < c ∧ c ≤ hist.length) := by omega
        simp only [h1, h2, ↓reduceDIte]

/-- Prefix-invariance of `effectiveAddressSmall` (`hist ++ ext`, `cur ≤ hist.length`). -/
theorem effectiveAddressSmall_append_left {C : Nat} (sender : Party)
    (hist ext : List (SmallEntry C)) (cur : Nat) (hcur : cur ≤ hist.length) :
    effectiveAddressSmall sender (hist ++ ext) cur = effectiveAddressSmall sender hist cur := by
  dsimp only [effectiveAddressSmall]
  by_cases hc : 0 < cur
  · have h1 : 0 < cur ∧ cur ≤ (hist ++ ext).length := ⟨hc, by simp; omega⟩
    have h2 : 0 < cur ∧ cur ≤ hist.length := ⟨hc, hcur⟩
    simp only [h1, h2, and_self, ↓reduceIte]
    rw [speakerAtS?_append_left hist ext cur hcur, msgAtS?_append_left hist ext cur hcur]
    cases speakerAtS? hist cur <;> cases msgAtS? hist cur <;> try rfl
    rename_i sp m
    dsimp only
    split_ifs with hcond
    · exact effLoop_append_left sender hist ext (cur - m.link.val) [m.msg] (by omega)
    · rfl
  · have h1 : ¬ (0 < cur ∧ cur ≤ (hist ++ ext).length) := by omega
    have h2 : ¬ (0 < cur ∧ cur ≤ hist.length) := by omega
    simp only [h1, h2, ↓reduceIte]

/-- Prefix-invariance of `resolveStdTarget` (`hist ++ ext`, `p ≤ hist.length`). -/
theorem resolveStdTarget_append_left {C : Nat} (sender : Party) (hist ext : List (SmallEntry C)) :
    ∀ p : Nat, p ≤ hist.length →
      resolveStdTarget sender (hist ++ ext) p = resolveStdTarget sender hist p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind c ih =>
      intro hcl
      rw [resolveStdTarget, resolveStdTarget]
      by_cases hc : 0 < c
      · have h1 : 0 < c ∧ c ≤ (hist ++ ext).length := ⟨hc, by simp; omega⟩
        have h2 : 0 < c ∧ c ≤ hist.length := ⟨hc, hcl⟩
        simp only [h1, h2, and_self, ↓reduceDIte]
        rw [speakerAtS?_append_left hist ext c hcl, msgAtS?_append_left hist ext c hcl]
        cases speakerAtS? hist c <;> cases msgAtS? hist c <;> try rfl
        rename_i sp m
        dsimp only
        split_ifs with hsp hst hstop
        · rfl
        · rw [effectiveAddressSmall_append_left sender hist ext c hcl]
          cases effectiveAddressSmall sender hist c with
          | none => rfl
          | some pair =>
              dsimp only
              by_cases hsub : 0 < pair.2 ∧ pair.2 ≤ pair.1 ∧ pair.1 ≤ c
              · simp only [hsub, ↓reduceDIte]
                by_cases hq0 : pair.1 - pair.2 = 0
                · simp only [hq0, ↓reduceIte]
                · simp only [hq0, ↓reduceIte]
                  exact ih (pair.1 - pair.2) (by omega) (by omega)
              · simp only [hsub, ↓reduceDIte]
        · rfl
        · rfl
      · have h1 : ¬ (0 < c ∧ c ≤ (hist ++ ext).length) := by omega
        have h2 : ¬ (0 < c ∧ c ≤ hist.length) := by omega
        simp only [h1, h2, ↓reduceDIte]

/-- Translate a single `SmallEntry C` at 1-indexed round `r` inside `hist` (with total bound `n`,
`hist.length ≤ n`) into an `Alg1Entry n`, collapsing encoding rounds (`!isValidStd`) to `.erased`
and resolving `.std` links via `resolveStdTarget`. -/
def smallEntryToLarge {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (r : Nat) (hr : 0 < r ∧ r ≤ hist.length) : Alg1Entry n :=
  let (sp, m) := hist[r - 1]
  if !m.isValidStd then (sp, .erased)
  else
    let pay := smallPayloadToLarge m.msg
    let linkVal : Nat :=
      if m.link.val = 0 then 0
      else if m.link.val < r then
        match resolveStdTarget sp hist (r - m.link.val) with
        | .good q => q
        | .zero => 0
        | .stopAt bad => bad
      else r
    let hle : linkVal ≤ n := by
      dsimp only [linkVal]
      split_ifs with h0 hlt
      · exact Nat.zero_le n
      · cases hres : resolveStdTarget sp hist (r - m.link.val) with
        | zero => exact Nat.zero_le n
        | good q =>
            have hb := resolveStdTarget_bounds sp hist (r - m.link.val) (by omega) (by omega)
            rw [hres] at hb; exact Nat.le_trans hb.2.2.1 hn
        | stopAt bad =>
            have hb := resolveStdTarget_bounds sp hist (r - m.link.val) (by omega) (by omega)
            rw [hres] at hb; exact Nat.le_trans hb.2.2.1 hn
      · exact le_trans hr.2 hn
    (sp, .valid ⟨linkVal, Nat.lt_succ_of_le hle⟩ pay)

/-- Full translation from `SmallEntry C` history (`hist.length ≤ n`) to `Alg1Entry n`. -/
def smallToLargeHist {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) : List (Alg1Entry n) :=
  (List.finRange hist.length).map fun d =>
    smallEntryToLarge n hist hn (d.val + 1) ⟨Nat.succ_pos d.val, d.isLt⟩

private def smallToLargeAux {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (k : Nat) (hk : k ≤ hist.length) : List (Alg1Entry n) :=
  (List.finRange k).map fun d =>
    smallEntryToLarge n hist hn (d.val + 1) ⟨Nat.succ_pos d.val, Nat.lt_of_lt_of_le d.isLt hk⟩

/-- Clean `[0..hist.length)` map representation of `smallToLargeHist`. -/
def smallToLarge {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) : List (Alg1Entry n) :=
  smallToLargeAux n hist hn hist.length le_rfl

/-- `smallToLarge` lifts `SmallEntry C` histories without changing list length. -/
theorem smallToLarge_length {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) :
    (smallToLarge n hist hn).length = hist.length := by
  simp [smallToLarge, smallToLargeAux]

private theorem smallToLarge_getElem {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (i : Nat) (hi : i < (smallToLarge n hist hn).length)
    (hi2 : i < hist.length) :
    GetElem.getElem (smallToLarge n hist hn) i hi =
      smallEntryToLarge n hist hn (i + 1) ⟨Nat.succ_pos i, hi2⟩ := by
  simp [smallToLarge, smallToLargeAux]

/-- `smallToLarge` preserves per-round speaker identity. -/
theorem speakerAt_smallToLarge {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (r : Nat) :
    speakerAt? (smallToLarge n hist hn) r = speakerAtS? hist r := by
  dsimp only [speakerAt?, speakerAtS?]
  have hlen := smallToLarge_length n hist hn
  split_ifs with h1 h2 h2
  · have hr2 : r - 1 < hist.length := by omega
    rw [smallToLarge_getElem n hist hn (r - 1) (by omega) hr2]
    have hsub : (r - 1) + 1 = r := by omega
    simp only [smallEntryToLarge]
    split_ifs <;> rfl
  · omega
  · omega
  · rfl

/-- `smallToLarge` preserves previous same-party round indices. -/
theorem prevSameParty_smallToLarge {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (who : Party) :
    ∀ k : Nat, prevSameParty (smallToLarge n hist hn) who k = prevSamePartyS hist who k
  | 0 => rfl
  | k + 1 => by
      dsimp only [prevSameParty, prevSamePartyS]
      rw [speakerAt_smallToLarge, prevSameParty_smallToLarge n hist hn who k]
      rfl

/-- Inside history bounds, `msgAt?` on `smallToLarge` matches lifted payload. -/
theorem msgAt?_smallToLarge {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) {r : Nat} (hr : 0 < r ∧ r ≤ hist.length) :
    msgAt? (smallToLarge n hist hn) r =
      some (smallEntryToLarge n hist hn r hr).2 := by
  dsimp only [msgAt?]
  have hlen := smallToLarge_length n hist hn
  split_ifs with h1
  · have hr2 : r - 1 < hist.length := by omega
    rw [smallToLarge_getElem n hist hn (r - 1) (by omega) hr2]
    have hsub : (r - 1) + 1 = r := by omega
    simp only [hsub]
  · omega

/-- Outside history bounds, `msgAt?` on `smallToLarge` returns `none`. -/
theorem msgAt?_smallToLarge_none {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) {r : Nat} (hr : ¬ (0 < r ∧ r ≤ hist.length)) :
    msgAt? (smallToLarge n hist hn) r = none := by
  dsimp only [msgAt?]
  have hlen := smallToLarge_length n hist hn
  split_ifs with h1
  · omega
  · rfl

/-- **Exact `Parse` Equivalence (`[BEGY-E4a]`):** For every `hist : List (SmallEntry C)` (even under
arbitrary corruptions), `parseSmallFrom` coincides identically with `parseFrom` on
`smallToLarge n hist hn`. -/
theorem parseSmallFrom_eq_parseFrom_smallToLarge {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (sender : Party) :
    ∀ cur : Nat,
      parseSmallFrom sender hist cur = parseFrom sender (smallToLarge n hist hn) cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      rw [parseSmallFrom, parseFrom, smallToLarge_length]
      by_cases hc : 0 < c ∧ c ≤ hist.length
      · simp only [hc, and_self, ↓reduceIte, ↓reduceDIte]
        rw [speakerAt_smallToLarge, msgAt?_smallToLarge n hist hn hc]
        dsimp only [speakerAtS?, msgAtS?]
        simp only [hc, and_self, ↓reduceDIte, smallEntryToLarge]
        cases hst_eq : hist[c - 1].2.isValidStd
        · simp only [hst_eq, Bool.false_eq_true, Bool.not_false, ↓reduceIte, and_false]
          by_cases hcs : hist[c - 1].1 = sender <;> simp [hcs]
        · simp only [hst_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_true]
          by_cases hsp : hist[c - 1].1 = sender
          · simp only [hsp, ↓reduceIte]
            by_cases h0 : hist[c - 1].2.link.val = 0
            · have h0lt : 0 < c := hc.1
              simp only [h0, ↓reduceIte, ↓reduceDIte, Fin.val_mk, h0lt]
              rw [parseFrom]; simp
            · simp only [h0, ↓reduceIte, ↓reduceDIte]
              by_cases hlt : hist[c - 1].2.link.val < c
              · simp only [hlt, ↓reduceIte, ↓reduceDIte, Fin.val_mk]
                cases hres : resolveStdTarget sender hist (c - hist[c - 1].2.link.val) with
                | good q =>
                    have hb := resolveStdTarget_bounds sender hist (c - hist[c - 1].2.link.val)
                      (by omega) (by omega)
                    rw [hres] at hb
                    have hqc : q < c := by omega
                    simp only [hqc, ↓reduceIte]
                    congr 1
                    exact ih q hqc
                | zero =>
                    have h0lt : 0 < c := hc.1
                    simp only [h0lt, ↓reduceIte]
                    rw [parseFrom]; simp
                | stopAt bad =>
                    have hb := resolveStdTarget_bounds sender hist (c - hist[c - 1].2.link.val)
                      (by omega) (by omega)
                    rw [hres] at hb
                    have hbc : bad < c := by omega
                    simp only [hbc, ↓reduceIte]
                    have hnil : parseFrom sender (smallToLarge n hist hn) bad = [] := by
                      rw [parseFrom, smallToLarge_length]
                      have hbd : 0 < bad ∧ bad ≤ hist.length := ⟨hb.1, hb.2.2.1⟩
                      simp only [hbd, and_self, ↓reduceIte, speakerAt_smallToLarge,
                        msgAt?_smallToLarge n hist hn hbd, speakerAtS?, ↓reduceDIte]
                      rcases hb.2.2.2 with hns | ⟨mb, hmb, hmbF⟩
                      · dsimp only [speakerAtS?] at hns
                        simp only [hbd, and_self, ↓reduceDIte] at hns
                        have hne : hist[bad - 1].1 ≠ sender := fun he => hns (congrArg some he)
                        simp [hne]
                      · dsimp only [msgAtS?] at hmb
                        simp only [hbd, and_self, ↓reduceDIte, Option.some.injEq] at hmb
                        subst hmb
                        dsimp only [smallEntryToLarge]
                        simp only [hmbF, Bool.not_false, ↓reduceIte]
                        split_ifs <;> rfl
                    rw [hnil]
              · simp only [hlt, ↓reduceIte, ↓reduceDIte, Fin.val_mk]
                have hnlt : ¬ c < c := Nat.lt_irrefl c
                simp [hnlt]
          · simp [hsp]
      · simp only [hc, ↓reduceIte, ↓reduceDIte]

/-- Exact `parseChain` equivalence between `SmallEntry C` and `smallToLarge`. -/
theorem parseSmallChain_eq_parseChain_smallToLarge {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (sender : Party) (limit : Nat) :
    parseSmallChain sender hist limit = parseChain sender (smallToLarge n hist hn) limit := by
  dsimp only [parseSmallChain, parseChain]
  rw [← prevSameParty_smallToLarge n hist hn sender limit]
  exact parseSmallFrom_eq_parseFrom_smallToLarge n hist hn sender _

/-! ## Section 3: Repaired `Algorithm 4` Local State, `OpenBlk` Invariant, & `Lemma 5.2` Potential -/

/-- `TempTranscript` over `SmallEntry C` relative to combined indicator `gSet : Nat → Bool`. -/
def tempTranscriptSmallOf {C : Nat} (hist : List (SmallEntry C)) (gSet : Nat → Bool) :
    Nat → List Bool
  | 0 => []
  | k + 1 =>
      let pref := tempTranscriptSmallOf hist gSet k
      let opp := prevOppositeS hist (k + 1)
      if gSet (k + 1) && (decide (opp = 0) || gSet opp) then
        match msgAtS? hist (k + 1) with
        | some m => match m.payloadOpt with
          | some b => pref ++ [b]
          | none => pref
        | none => pref
      else pref

private theorem largePayload_payloadOpt_smallPayload {C : Nat} {n : Nat}
    (lnk : Fin (n + 1)) (m : SmallMsg C) (hv : m.isValidStd = true) :
    (LargeMsg.valid lnk (smallPayloadToLarge m.msg)).payloadOpt = m.payloadOpt := by
  rcases m with ⟨_, mt, mp⟩
  cases mt <;> cases mp <;> simp [SmallMsg.isValidStd, SmallMsg.payloadOpt,
    LargeMsg.payloadOpt, smallPayloadToLarge] at hv ⊢

private theorem smallMsg_payloadOpt_of_invalid {C : Nat} (m : SmallMsg C)
    (hvf : m.isValidStd = false) : m.payloadOpt = none := by
  rcases m with ⟨_, mt, mp⟩
  cases mt <;> cases mp <;> simp [SmallMsg.isValidStd, SmallMsg.payloadOpt] at hvf ⊢

/-- `tempTranscriptSmallOf` matches `tempTranscriptOf` via `smallToLarge`. -/
theorem tempTranscriptSmallOf_eq_tempTranscriptOf {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (gSet : Nat → Bool) :
    ∀ lim : Nat, lim ≤ hist.length →
      tempTranscriptSmallOf hist gSet lim =
        tempTranscriptOf (smallToLarge n hist hn) gSet lim
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := tempTranscriptSmallOf_eq_tempTranscriptOf n hist hn gSet k (by omega)
      dsimp only [tempTranscriptSmallOf, tempTranscriptOf, isGoodSet]
      have hopp : prevOpposite (smallToLarge n hist hn) (k + 1) = prevOppositeS hist (k + 1) := by
        dsimp only [prevOpposite, prevOppositeS]
        rw [speakerAt_smallToLarge]
        cases speakerAtS? hist (k + 1) with
        | none => rfl
        | some sp => exact prevSameParty_smallToLarge n hist hn sp.other k
      simp_rw [hopp, ih]
      have hk1 : 0 < k + 1 ∧ k + 1 ≤ hist.length := ⟨Nat.succ_pos k, hk⟩
      rw [msgAt?_smallToLarge n hist hn hk1]
      dsimp only [msgAtS?]
      simp only [hk1, and_self, ↓reduceDIte, Nat.add_sub_cancel, smallEntryToLarge]
      by_cases hgood : (gSet (k + 1) &&
          (decide (prevOppositeS hist (k + 1) = 0) || gSet (prevOppositeS hist (k + 1)))) = true
      · simp only [hgood, ↓reduceIte]
        by_cases hv : hist[k].2.isValidStd = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [largePayload_payloadOpt_smallPayload _ hist[k].2 hv]
          rfl
        · have hvf : hist[k].2.isValidStd = false := Bool.eq_false_of_not_eq_true hv
          simp only [hvf, Bool.not_false, ↓reduceIte]
          rw [smallMsg_payloadOpt_of_invalid hist[k].2 hvf]
          rfl
      · have hgf : (gSet (k + 1) &&
            (decide (prevOppositeS hist (k + 1) = 0) || gSet (prevOppositeS hist (k + 1)))) = false :=
          Bool.eq_false_of_not_eq_true hgood
        simp [hgf]

/-- Local `Algorithm 4` state for one party (`who`):
`stdUnc` marks uncorrupted `.std` rounds, `lastStd` tracks the latest `.std` round,
`lastUnc` tracks the latest uncorrupted round overall (including encodings), `pendingStack` holds
remaining encoding frames, and `uncEnc` counts uncorrupted `type ≠ .std` encoding rounds. -/
structure SmallPartyState (C : Nat) where
  stdUnc : Nat → Bool
  lastStd : Nat
  lastUnc : Nat
  pendingStack : List (SmallMsgType × SmallPayload C)
  uncEnc : Nat

/-- Initial `SmallPartyState` at round `0`. -/
def SmallPartyState.init (C : Nat) : SmallPartyState C where
  stdUnc := fun _ => false
  lastStd := 0
  lastUnc := 0
  pendingStack := []
  uncEnc := 0

/-- Next-round message expectation for `who` in repaired `Algorithm 4` at round `k + 1`:
returns `(expMsg, nextPendingStackAfterCommit, isEncodingRound)` (`[BEGY-E4a/b]`). -/
def alg4PartyExpected {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (SmallEntry C))
    (st : SmallPartyState C) (k : Nat) :
    SmallMsg C × List (SmallMsgType × SmallPayload C) × Bool :=
  let offset := if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc
  let gOther : Nat → Bool := fun r => decide (r ∈ parseSmallChain who.other hist k)
  let tSim := tempTranscriptSmallOf hist (gUnion st.stdUnc gOther) k
  let pay : SmallPayload C :=
    if π₀.turn tSim = who ∧ tSim.length < π₀.len then .bit (ownNext tSim) else .empty
  if hgt : C < offset then
    let blk := encodeOffset C (by omega) offset
    let fst := blk.headD (.start, .empty)
    (⟨⟨0, Nat.zero_lt_succ C⟩, fst.1, fst.2⟩, blk.tail ++ st.pendingStack, true)
  else
    let hle : offset ≤ C := Nat.le_of_not_lt hgt
    let lnk : Fin (C + 1) := ⟨offset, Nat.lt_succ_of_le hle⟩
    match st.pendingStack with
    | [] => (⟨lnk, .std, pay⟩, [], false)
    | frame :: rest => (⟨lnk, frame.1, frame.2⟩, rest, true)

private theorem alg4PartyExpected_of_gt {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (SmallEntry C)) (st : SmallPartyState C) (k : Nat)
    (hgt : C < (if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc)) :
    let offset := if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc
    let blk := encodeOffset C (by omega) offset
    let fst := blk.headD (.start, .empty)
    alg4PartyExpected hC π₀ who ownNext hist st k =
      (⟨⟨0, Nat.zero_lt_succ C⟩, fst.1, fst.2⟩, blk.tail ++ st.pendingStack, true) := by
  dsimp only [alg4PartyExpected]
  rw [dite_eq_left_of_eq_true (eq_true hgt)]

private theorem alg4PartyExpected_of_le_nil {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (SmallEntry C)) (st : SmallPartyState C) (k : Nat)
    (hle : ¬ C < (if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc))
    (hnil : st.pendingStack = []) :
    let offset := if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc
    let tSim := tempTranscriptSmallOf hist
      (gUnion st.stdUnc (fun r => decide (r ∈ parseSmallChain who.other hist k))) k
    let pay : SmallPayload C :=
      if π₀.turn tSim = who ∧ tSim.length < π₀.len then .bit (ownNext tSim) else .empty
    alg4PartyExpected hC π₀ who ownNext hist st k =
      (⟨⟨offset, Nat.lt_succ_of_le (Nat.le_of_not_lt hle)⟩, .std, pay⟩, [], false) := by
  dsimp only [alg4PartyExpected]
  rw [dite_eq_right_of_eq_false (eq_false hle), hnil]

private theorem alg4PartyExpected_of_le_cons {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (SmallEntry C)) (st : SmallPartyState C) (k : Nat)
    (hle : ¬ C < (if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc))
    (fr : SmallMsgType × SmallPayload C) (rest : List (SmallMsgType × SmallPayload C))
    (hcons : st.pendingStack = fr :: rest) :
    let offset := if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc
    alg4PartyExpected hC π₀ who ownNext hist st k =
      (⟨⟨offset, Nat.lt_succ_of_le (Nat.le_of_not_lt hle)⟩, fr.1, fr.2⟩, rest, true) := by
  dsimp only [alg4PartyExpected]
  rw [dite_eq_right_of_eq_false (eq_false hle), hcons]

/-- Target resolution check used in feedback confirmation so adversarial `.std` shortcuts
resolving identically to `st.lastStd` keep `stdUnc` synchronized with `Alg 1`. -/
def resolvesToLastStd {C : Nat} (who : Party) (hist : List (SmallEntry C))
    (k : Nat) (m : SmallMsg C) (lastStd : Nat) : Bool :=
  if !m.isValidStd then false
  else if m.link.val = 0 then decide (lastStd = 0)
  else if _hlt : m.link.val < k + 1 then
    match resolveStdTarget who hist ((k + 1) - m.link.val) with
    | .good q => decide (q = lastStd)
    | .zero => decide (lastStd = 0)
    | .stopAt _ => false
  else false

/-- Feedback-gated state transition from step `k` to `k + 1` in repaired `Algorithm 4`
(`[BEGY-E4b]`): commits `pendingStack` and `lastUnc` only upon uncorrupted delivery. -/
def smallPartyStep {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (SmallEntry C))
    (st : SmallPartyState C) (k : Nat) : SmallPartyState C :=
  let (expMsg, nextStack, isEnc) := alg4PartyExpected hC π₀ who ownNext hist st k
  let gOther : Nat → Bool := fun r => decide (r ∈ parseSmallChain who.other hist k)
  let tSim := tempTranscriptSmallOf hist (gUnion st.stdUnc gOther) k
  let expPay : SmallPayload C :=
    if π₀.turn tSim = who ∧ tSim.length < π₀.len then .bit (ownNext tSim) else .empty
  match speakerAtS? hist (k + 1), msgAtS? hist (k + 1) with
  | some sp, some m =>
      if sp = who then
        if isEnc && decide (m = expMsg) then
          { st with lastUnc := k + 1, pendingStack := nextStack, uncEnc := st.uncEnc + 1 }
        else if resolvesToLastStd who hist k m st.lastStd && decide (m.msg = expPay) then
          { stdUnc := fun r => if r = k + 1 then true else st.stdUnc r,
            lastStd := k + 1,
            lastUnc := k + 1,
            pendingStack := [],
            uncEnc := st.uncEnc }
        else st
      else st
  | _, _ => st

/-- Iterative state `smallPartyStateAux` over rounds `1 .. lim`. -/
def smallPartyStateAux {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (SmallEntry C)) :
    Nat → SmallPartyState C
  | 0 => SmallPartyState.init C
  | k + 1 => smallPartyStep hC π₀ who ownNext hist (smallPartyStateAux hC π₀ who ownNext hist k) k

private theorem prevSamePartyS_append_left {C : Nat} (hist ext : List (SmallEntry C))
    (who : Party) :
    ∀ m : Nat, m ≤ hist.length →
      prevSamePartyS (hist ++ ext) who m = prevSamePartyS hist who m
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [prevSamePartyS]
      rw [speakerAtS?_append_left hist ext (m + 1) hm,
        prevSamePartyS_append_left hist ext who m (by omega)]

private theorem parseSmallChain_append_left {C : Nat} (hist ext : List (SmallEntry C))
    (sender : Party) (k : Nat) (hk : k ≤ hist.length) :
    parseSmallChain sender (hist ++ ext) k = parseSmallChain sender hist k := by
  dsimp only [parseSmallChain]
  rw [prevSamePartyS_append_left hist ext sender k hk]
  suffices ∀ c : Nat, c ≤ hist.length →
      parseSmallFrom sender (hist ++ ext) c = parseSmallFrom sender hist c from
    this _ (le_trans (prevSamePartyS_lt hist sender k) hk)
  intro c0 hc0
  induction c0 using Nat.strongRecOn with
  | ind c ihc =>
      rw [parseSmallFrom, parseSmallFrom]
      by_cases hc : 0 < c ∧ c ≤ hist.length
      · have hc2 : 0 < c ∧ c ≤ (hist ++ ext).length := ⟨hc.1, by simp; omega⟩
        simp only [hc, hc2, ↓reduceIte, speakerAtS?_append_left hist ext c hc.2,
          msgAtS?_append_left hist ext c hc.2]
        cases speakerAtS? hist c with
        | none => rfl
        | some sp =>
            cases msgAtS? hist c with
            | none => rfl
            | some m =>
                dsimp only
                by_cases hcond : sp = sender ∧ m.isValidStd = true
                · simp only [hcond, ↓reduceIte]
                  by_cases h0 : m.link.val = 0
                  · simp [h0]
                  · simp only [h0, ↓reduceIte]
                    by_cases hlt : m.link.val < c
                    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
                      rw [resolveStdTarget_append_left sender hist ext (c - m.link.val) (by omega)]
                      cases hres : resolveStdTarget sender hist (c - m.link.val) with
                      | zero => rfl
                      | stopAt _ => rfl
                      | good q =>
                          have hb := resolveStdTarget_bounds sender hist (c - m.link.val)
                            (by omega) (by omega)
                          rw [hres] at hb
                          exact congrArg (c :: ·) (ihc q (by omega) hb.2.2.1)
                    · simp [hlt]
                · simp [hcond]
      · have hnc1 : ¬ (0 < c ∧ c ≤ hist.length) := hc
        have hnc2 : ¬ (0 < c ∧ c ≤ (hist ++ ext).length) := by
          intro hbad; exact hc ⟨hbad.1, hc0⟩
        simp only [hnc1, hnc2, ↓reduceIte, ↓reduceDIte]

private theorem tempTranscriptSmallOf_append_left {C : Nat} (hist ext : List (SmallEntry C))
    (gSet : Nat → Bool) :
    ∀ k : Nat, k ≤ hist.length →
      tempTranscriptSmallOf (hist ++ ext) gSet k = tempTranscriptSmallOf hist gSet k
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [tempTranscriptSmallOf]
      have hopp : prevOppositeS (hist ++ ext) (k + 1) = prevOppositeS hist (k + 1) := by
        dsimp only [prevOppositeS]
        rw [speakerAtS?_append_left hist ext (k + 1) hk]
        cases speakerAtS? hist (k + 1) with
        | none => rfl
        | some sp => exact prevSamePartyS_append_left hist ext sp.other k (by omega)
      rw [hopp, tempTranscriptSmallOf_append_left hist ext gSet k (by omega),
        msgAtS?_append_left hist ext (k + 1) hk]

/-- Prefix-invariance of `smallPartyStateAux`: `lim ≤ hist.length` depends only on `hist`. -/
theorem smallPartyStateAux_append_left {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist ext : List (SmallEntry C)) :
    ∀ k : Nat, k ≤ hist.length →
      smallPartyStateAux hC π₀ who ownNext (hist ++ ext) k =
        smallPartyStateAux hC π₀ who ownNext hist k
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := smallPartyStateAux_append_left hC π₀ who ownNext hist ext k (by omega)
      dsimp only [smallPartyStateAux]
      rw [ih]
      have hpc := parseSmallChain_append_left hist ext who.other k (by omega)
      have htt := tempTranscriptSmallOf_append_left hist ext
        (gUnion (smallPartyStateAux hC π₀ who ownNext hist k).stdUnc
          (fun r => decide (r ∈ parseSmallChain who.other hist k))) k (by omega)
      have hres_app : ∀ m,
          resolvesToLastStd who (hist ++ ext) k m
            (smallPartyStateAux hC π₀ who ownNext hist k).lastStd =
          resolvesToLastStd who hist k m (smallPartyStateAux hC π₀ who ownNext hist k).lastStd := by
        intro m
        dsimp only [resolvesToLastStd]
        split_ifs with hv h0 hlt
        · rfl
        · rfl
        · rw [resolveStdTarget_append_left who hist ext ((k + 1) - m.link.val) (by omega)]
        · rfl
      dsimp only [smallPartyStep, alg4PartyExpected]
      simp_rw [hpc, htt]
      rw [speakerAtS?_append_left hist ext (k + 1) hk, msgAtS?_append_left hist ext (k + 1) hk]
      cases speakerAtS? hist (k + 1) with
      | none => rfl
      | some sp =>
          cases msgAtS? hist (k + 1) with
          | none => rfl
          | some m =>
              dsimp only
              rw [hres_app m]
              rfl

/-- Potential invariant proving `Lemma 5.2` (`|E_S| ≤ 2 * n / C`) without Jensen or division. -/
theorem smallPartyStateAux_enc_potential {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (SmallEntry C)) :
    ∀ k : Nat,
      let st := smallPartyStateAux hC π₀ who ownNext hist k
      C * (st.uncEnc + st.pendingStack.length) ≤ 2 * st.lastUnc ∧
      st.lastUnc ≤ k ∧
      (st.lastUnc = 0 → st.lastStd = 0 ∧ st.pendingStack = [] ∧ st.uncEnc = 0) := by
  intro k
  induction k with
  | zero => exact ⟨Nat.zero_le _, le_rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | succ k ih =>
      rcases ih with ⟨hpot, hlu, hzero⟩
      dsimp only [smallPartyStateAux, smallPartyStep]
      set st := smallPartyStateAux hC π₀ who ownNext hist k
      cases hsp : speakerAtS? hist (k + 1) with
      | none => exact ⟨hpot, Nat.le_trans hlu (Nat.le_succ k), hzero⟩
      | some sp =>
          cases hm : msgAtS? hist (k + 1) with
          | none => exact ⟨hpot, Nat.le_trans hlu (Nat.le_succ k), hzero⟩
          | some m =>
              dsimp only
              by_cases hwho : sp = who
              · simp only [hwho, ↓reduceIte]
                let expPay : SmallPayload C :=
                  if π₀.turn (tempTranscriptSmallOf hist (gUnion st.stdUnc
                      (fun r => decide (r ∈ parseSmallChain who.other hist k))) k) = who ∧
                    (tempTranscriptSmallOf hist (gUnion st.stdUnc
                      (fun r => decide (r ∈ parseSmallChain who.other hist k))) k).length < π₀.len
                  then .bit (ownNext (tempTranscriptSmallOf hist (gUnion st.stdUnc
                      (fun r => decide (r ∈ parseSmallChain who.other hist k))) k))
                  else .empty
                by_cases hgt : C < (if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc)
                · rw [alg4PartyExpected_of_gt hC π₀ who ownNext hist st k hgt]
                  dsimp only
                  have hlu_pos : 0 < st.lastUnc := by
                    by_cases hz : st.lastUnc = 0
                    · simp [hz] at hgt
                    · exact Nat.pos_of_ne_zero hz
                  have hoff : (if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc) =
                      (k + 1) - st.lastUnc := ite_eq_right (Nat.ne_of_gt hlu_pos)
                  have hgt' : C < (k + 1) - st.lastUnc := by rw [← hoff]; exact hgt
                  by_cases henc : (true && decide (m = ⟨⟨0, Nat.zero_lt_succ C⟩,
                      ((encodeOffset C (by omega) (if st.lastUnc = 0 then 0 else
                        (k + 1) - st.lastUnc)).headD (.start, .empty)).1,
                      ((encodeOffset C (by omega) (if st.lastUnc = 0 then 0 else
                        (k + 1) - st.lastUnc)).headD (.start, .empty)).2⟩)) = true
                  · simp only [henc, ↓reduceIte]
                    have hblen := encodeOffset_length (C := C) (x := (k + 1) - st.lastUnc)
                      (by omega) hgt'
                    have hne : encodeOffset C (by omega) ((k + 1) - st.lastUnc) ≠ [] := by
                      intro hn; rw [hn] at hblen; simp at hblen
                    have htail_len : (encodeOffset C (by omega) ((k + 1) - st.lastUnc)).tail.length =
                        Nat.log C ((k + 1) - st.lastUnc) := by
                      cases heq : encodeOffset C (by omega) ((k + 1) - st.lastUnc) with
                      | nil => exact absurd heq hne
                      | cons _ _ => rw [heq] at hblen; simp at hblen; simp [hblen]
                    have hbnd := begy_lemma_5_2_encoding_bound C ((k + 1) - st.lastUnc) hC (by omega)
                    refine ⟨?_, le_rfl, fun h => absurd h (Nat.succ_ne_zero k)⟩
                    rw [hoff, List.length_append, htail_len]
                    have heq_mul : C * (st.uncEnc + 1 + (Nat.log C ((k + 1) - st.lastUnc) +
                        st.pendingStack.length)) =
                        C * (st.uncEnc + st.pendingStack.length) +
                          C * (Nat.log C ((k + 1) - st.lastUnc) + 1) := by ring
                    rw [heq_mul]
                    omega
                  · have hencF : (true && decide (m = ⟨⟨0, Nat.zero_lt_succ C⟩,
                        ((encodeOffset C (by omega) (if st.lastUnc = 0 then 0 else
                          (k + 1) - st.lastUnc)).headD (.start, .empty)).1,
                        ((encodeOffset C (by omega) (if st.lastUnc = 0 then 0 else
                          (k + 1) - st.lastUnc)).headD (.start, .empty)).2⟩)) = false :=
                      Bool.eq_false_of_not_eq_true henc
                    simp only [hencF, Bool.false_eq_true, ↓reduceIte]
                    by_cases hres : (resolvesToLastStd who hist k m st.lastStd &&
                        decide (m.msg = expPay)) = true
                    · dsimp only [expPay] at hres
                      change _ ∧ _ ∧ _; simp only [hres, ↓reduceIte]
                      refine ⟨?_, le_rfl, fun h => absurd h (Nat.succ_ne_zero k)⟩
                      simp only [List.length_nil, Nat.add_zero]
                      exact Nat.le_trans (Nat.mul_le_mul_left C (Nat.le_add_right _ _))
                        (Nat.le_trans hpot (by omega))
                    · have hresF : (resolvesToLastStd who hist k m st.lastStd &&
                          decide (m.msg = expPay)) = false := Bool.eq_false_of_not_eq_true hres
                      dsimp only [expPay] at hresF
                      change _ ∧ _ ∧ _; simp only [hresF, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨hpot, Nat.le_trans hlu (Nat.le_succ k), hzero⟩
                · cases hst : st.pendingStack with
                  | nil =>
                      rw [alg4PartyExpected_of_le_nil hC π₀ who ownNext hist st k hgt hst]
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      by_cases hres : (resolvesToLastStd who hist k m st.lastStd &&
                          decide (m.msg = expPay)) = true
                      · dsimp only [expPay] at hres
                        change _ ∧ _ ∧ _; simp only [hres, ↓reduceIte, List.length_nil, Nat.add_zero]
                        rw [hst] at hpot
                        simp only [List.length_nil, Nat.add_zero] at hpot
                        exact ⟨Nat.le_trans hpot (by omega), le_rfl,
                          fun h => absurd h (Nat.succ_ne_zero k)⟩
                      · have hresF : (resolvesToLastStd who hist k m st.lastStd &&
                            decide (m.msg = expPay)) = false := Bool.eq_false_of_not_eq_true hres
                        dsimp only [expPay] at hresF
                        change _ ∧ _ ∧ _; simp only [hresF, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨hpot, Nat.le_trans hlu (Nat.le_succ k), hzero⟩
                  | cons fr rest =>
                      rw [alg4PartyExpected_of_le_cons hC π₀ who ownNext hist st k hgt fr rest hst]
                      dsimp only
                      by_cases henc : (true && decide (m = ⟨⟨if st.lastUnc = 0 then 0 else
                          (k + 1) - st.lastUnc, Nat.lt_succ_of_le (Nat.le_of_not_lt hgt)⟩,
                          fr.1, fr.2⟩)) = true
                      · simp only [henc, ↓reduceIte]
                        rw [hst] at hpot
                        simp only [List.length_cons] at hpot
                        refine ⟨?_, le_rfl, fun h => absurd h (Nat.succ_ne_zero k)⟩
                        have hsum : st.uncEnc + 1 + rest.length =
                            st.uncEnc + (rest.length + 1) := by omega
                        rw [hsum]
                        exact Nat.le_trans hpot (by omega)
                      · have hencF : (true && decide (m = ⟨⟨if st.lastUnc = 0 then 0 else
                            (k + 1) - st.lastUnc, Nat.lt_succ_of_le (Nat.le_of_not_lt hgt)⟩,
                            fr.1, fr.2⟩)) = false := Bool.eq_false_of_not_eq_true henc
                        simp only [hencF, Bool.false_eq_true, ↓reduceIte]
                        by_cases hres : (resolvesToLastStd who hist k m st.lastStd &&
                            decide (m.msg = expPay)) = true
                        · dsimp only [expPay] at hres
                          change _ ∧ _ ∧ _
                          simp only [hres, ↓reduceIte, List.length_nil, Nat.add_zero]
                          rw [hst] at hpot
                          simp only [List.length_cons] at hpot
                          exact ⟨Nat.le_trans (Nat.mul_le_mul_left C (Nat.le_add_right _ _))
                            (Nat.le_trans hpot (by omega)), le_rfl,
                            fun h => absurd h (Nat.succ_ne_zero k)⟩
                        · have hresF : (resolvesToLastStd who hist k m st.lastStd &&
                              decide (m.msg = expPay)) = false := Bool.eq_false_of_not_eq_true hres
                          dsimp only [expPay] at hresF
                          change _ ∧ _ ∧ _; simp only [hresF, Bool.false_eq_true, ↓reduceIte]
                          exact ⟨hpot, Nat.le_trans hlu (Nat.le_succ k), hzero⟩
              · simp only [hwho, ↓reduceIte]
                exact ⟨hpot, Nat.le_trans hlu (Nat.le_succ k), hzero⟩

/-- **`Lemma 5.2` Bound (`[BEGY-E2]`):** For any `hist` of length `n` and `C ≥ 4`, uncorrupted
encoding rounds `uncEnc` satisfy `uncEnc ≤ 2 * n / C` (hence `|E_A| + |E_B| ≤ 4 * n / C`, and
with `C = chooseSmallC a b`, `|E_A| + |E_B| ≤ a * n / b`). -/
theorem begy_lemma_5_2_uncEnc_bound {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (SmallEntry C)) :
    (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc ≤
      2 * hist.length / C := by
  have hp := smallPartyStateAux_enc_potential hC π₀ who ownNext hist hist.length
  have hle : C * (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc ≤
      2 * hist.length := by
    have h1 := Nat.mul_le_mul_left C (Nat.le_add_right
      (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc
      (smallPartyStateAux hC π₀ who ownNext hist hist.length).pendingStack.length)
    exact Nat.le_trans h1 (Nat.le_trans hp.1 (by omega))
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hle)

private structure OpenBlk (C : Nat) where
  jStart : Nat
  target : Nat
  sentDigits : List (Fin C)
  remDigits : List (Fin C)

private def digitsPayloads {C : Nat} : List (SmallPayload C) → List (Fin C)
  | [] => []
  | .digit d :: rest => d :: digitsPayloads rest
  | _ :: rest => digitsPayloads rest

@[simp]
private theorem digitsPayloads_cons_digit {C : Nat} (d : Fin C) (ps : List (SmallPayload C)) :
    digitsPayloads (.digit d :: ps) = d :: digitsPayloads ps := rfl

private theorem digitsPayloads_eq_filterMap {C : Nat} (ps : List (SmallPayload C)) :
    (ps.filterMap fun | .digit d => some d | _ => none) = digitsPayloads ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => cases p <;> simp [digitsPayloads, ih]

private theorem digitsPayloads_map_digit {C : Nat} :
    ∀ ds : List (Fin C), digitsPayloads (ds.map SmallPayload.digit) = ds
  | [] => rfl
  | _ :: tl => by simp [digitsPayloads, digitsPayloads_map_digit tl]

private theorem tailFramesFromDigits_head {C : Nat} (d : Fin C) (ds : List (Fin C)) :
    tailFramesFromDigits (d :: ds) =
      (if ds = [] then .stop else .cont, .digit d) :: tailFramesFromDigits ds := by
  cases ds <;> rfl

/-- Recursive block-stack invariant tying `smallPartyStateAux` to `effLoop` and
`resolveStdTarget`. -/
private def BlocksValid {C : Nat} (hC : 4 ≤ C) (who : Party) (hist : List (SmallEntry C))
    (k : Nat) (stLastStd : Nat) : Nat → List (OpenBlk C) → Prop
  | node, [] =>
      (node = 0 → stLastStd = 0) ∧
      (0 < node →
        resolveStdTarget who hist node = if stLastStd = 0 then .zero else .good stLastStd)
  | node, b :: rest =>
      0 < node ∧
      b.target < b.jStart ∧ b.jStart ≤ k ∧
      b.sentDigits ≠ [] ∧ b.remDigits ≠ [] ∧
      b.sentDigits ++ b.remDigits = digitsBasePos C (by omega) (b.jStart - b.target) ∧
      (∀ extra : List (Fin C),
        effLoop who hist node (extra.map SmallPayload.digit) =
          some (b.jStart, fromDigitsBase C (b.sentDigits ++ extra))) ∧
      (rest ≠ [] → 0 < b.target) ∧
      BlocksValid hC who hist k stLastStd b.target rest

private theorem blocksValid_mono_k {C : Nat} (hC : 4 ≤ C) (who : Party) (hist : List (SmallEntry C))
    {k k' stLastStd : Nat} (hk : k ≤ k') :
    ∀ (node : Nat) (blks : List (OpenBlk C)),
      BlocksValid hC who hist k stLastStd node blks →
        BlocksValid hC who hist k' stLastStd node blks
  | _, [], h => h
  | _, _ :: rest, ⟨hnd, h1, h2, h3, h4, h5, h6, h7, htail⟩ =>
      ⟨hnd, h1, le_trans h2 hk, h3, h4, h5, h6, h7, blocksValid_mono_k hC who hist hk _ rest htail⟩

private theorem resolveStdTarget_of_resolvesToLastStd {C : Nat} (who : Party)
    (hist : List (SmallEntry C)) (k lastStd : Nat) (m : SmallMsg C)
    (hkpos : 0 < k + 1 ∧ k + 1 ≤ hist.length)
    (hsp : speakerAtS? hist (k + 1) = some who)
    (hm : msgAtS? hist (k + 1) = some m)
    (hres : resolvesToLastStd who hist k m lastStd = true) :
    resolveStdTarget who hist (k + 1) = .good (k + 1) := by
  dsimp only [resolvesToLastStd] at hres
  have hvt : m.isValidStd = true := by
    by_contra hf
    have hmf : m.isValidStd = false := Bool.eq_false_of_not_eq_true hf
    simp [hmf] at hres
  rw [resolveStdTarget]
  simp [hkpos, hsp, hm, hvt]

private theorem blocksValid_reset_std {C : Nat} (hC : 4 ≤ C) (who : Party)
    (hist : List (SmallEntry C)) (k lastStd : Nat) (m : SmallMsg C)
    (hkpos : 0 < k + 1 ∧ k + 1 ≤ hist.length)
    (hsp : speakerAtS? hist (k + 1) = some who)
    (hm : msgAtS? hist (k + 1) = some m)
    (hres : resolvesToLastStd who hist k m lastStd = true) :
    BlocksValid hC who hist (k + 1) (k + 1) (k + 1) [] := by
  refine ⟨fun h => absurd h (Nat.succ_ne_zero k), fun _ => ?_⟩
  rw [resolveStdTarget_of_resolvesToLastStd who hist k lastStd m hkpos hsp hm hres]
  simp

private theorem blocksValid_holds {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (SmallEntry C)) :
    ∀ k : Nat, ∃ blks : List (OpenBlk C),
      let st := smallPartyStateAux hC π₀ who ownNext hist k
      st.lastUnc ≤ k ∧
      st.pendingStack = blks.flatMap (fun b => tailFramesFromDigits b.remDigits) ∧
      BlocksValid hC who hist k st.lastStd st.lastUnc blks
  | 0 => ⟨[], le_rfl, rfl, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | k + 1 => by
      rcases blocksValid_holds hC π₀ who ownNext hist k with ⟨blks, hlu, hstk, hbv⟩
      dsimp only [smallPartyStateAux, smallPartyStep]
      set st := smallPartyStateAux hC π₀ who ownNext hist k
      have hsame : ∀ s : SmallPartyState C, ∀ bs : List (OpenBlk C),
          s.lastUnc ≤ k →
          s.pendingStack = bs.flatMap (fun b => tailFramesFromDigits b.remDigits) →
          BlocksValid hC who hist k s.lastStd s.lastUnc bs →
          s.lastUnc ≤ k + 1 ∧
          s.pendingStack = bs.flatMap (fun b => tailFramesFromDigits b.remDigits) ∧
          BlocksValid hC who hist (k + 1) s.lastStd s.lastUnc bs := fun s bs h1 h2 h3 =>
        ⟨Nat.le_trans h1 (Nat.le_succ k), h2, blocksValid_mono_k hC who hist (Nat.le_succ k) _ bs h3⟩
      cases hsp : speakerAtS? hist (k + 1) with
      | none => exact ⟨blks, hsame st blks hlu hstk hbv⟩
      | some sp =>
          cases hm : msgAtS? hist (k + 1) with
          | none => exact ⟨blks, hsame st blks hlu hstk hbv⟩
          | some m =>
              dsimp only
              have hkpos : 0 < k + 1 ∧ k + 1 ≤ hist.length := by
                dsimp only [msgAtS?] at hm; split_ifs at hm with hbd; exact hbd
              by_cases hwho : sp = who
              · simp only [hwho, ↓reduceIte]
                let expPay : SmallPayload C :=
                  if π₀.turn (tempTranscriptSmallOf hist (gUnion st.stdUnc
                      (fun r => decide (r ∈ parseSmallChain who.other hist k))) k) = who ∧
                    (tempTranscriptSmallOf hist (gUnion st.stdUnc
                      (fun r => decide (r ∈ parseSmallChain who.other hist k))) k).length < π₀.len
                  then .bit (ownNext (tempTranscriptSmallOf hist (gUnion st.stdUnc
                      (fun r => decide (r ∈ parseSmallChain who.other hist k))) k))
                  else .empty
                have hspw : speakerAtS? hist (k + 1) = some who := hsp.trans (congrArg some hwho)
                by_cases hgt : C < (if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc)
                · rw [alg4PartyExpected_of_gt hC π₀ who ownNext hist st k hgt]
                  dsimp only
                  have hlu_pos : 0 < st.lastUnc := by
                    by_cases hz : st.lastUnc = 0
                    · simp [hz] at hgt
                    · exact Nat.pos_of_ne_zero hz
                  have hoff : (if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc) =
                      (k + 1) - st.lastUnc := ite_eq_right (Nat.ne_of_gt hlu_pos)
                  have hgt' : C < (k + 1) - st.lastUnc := by rw [← hoff]; exact hgt
                  by_cases henc : (true && decide (m = ⟨⟨0, Nat.zero_lt_succ C⟩,
                      ((encodeOffset C (by omega) (if st.lastUnc = 0 then 0 else
                        (k + 1) - st.lastUnc)).headD (.start, .empty)).1,
                      ((encodeOffset C (by omega) (if st.lastUnc = 0 then 0 else
                        (k + 1) - st.lastUnc)).headD (.start, .empty)).2⟩)) = true
                  · simp only [henc, ↓reduceIte]
                    have hm_eq : m = (⟨⟨0, Nat.zero_lt_succ C⟩,
                        ((encodeOffset C (by omega) ((k + 1) - st.lastUnc)).headD (.start, .empty)).1,
                        ((encodeOffset C (by omega) ((k + 1) - st.lastUnc)).headD (.start, .empty)).2⟩ :
                          SmallMsg C) := by
                      have hdec := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp henc).2
                      simpa [hoff] using hdec
                    have hdig := two_le_digitsBasePos_length (C := C) (x := (k + 1) - st.lastUnc)
                      (by omega) hgt'
                    cases hds : digitsBasePos C (by omega) ((k + 1) - st.lastUnc) with
                    | nil => rw [hds] at hdig; simp at hdig
                    | cons d0 rem =>
                        have hrem_ne : rem ≠ [] := by
                          intro hn; rw [hds, hn] at hdig; simp at hdig
                        have hfr : encodeOffset C (by omega) ((k + 1) - st.lastUnc) =
                            (.start, .digit d0) :: tailFramesFromDigits rem := by
                          rw [encodeOffset, hds, framesFromDigits_eq_cons_tail d0 rem hrem_ne]
                        let bNew : OpenBlk C := ⟨k + 1, st.lastUnc, [d0], rem⟩
                        refine ⟨bNew :: blks, le_rfl, ?_, Nat.succ_pos k, Nat.lt_succ_of_le hlu, le_rfl,
                          by simp [bNew], hrem_ne, by simp [bNew, hds], fun extra => ?_,
                          fun _ => hlu_pos,
                          blocksValid_mono_k hC who hist (Nat.le_succ k) _ blks hbv⟩
                        · dsimp only [bNew]; rw [hoff, hfr]; simp [List.flatMap_cons, hstk]
                        · rw [effLoop]
                          simp only [hkpos, and_self, ↓reduceDIte, hsp, hm, hwho, ↓reduceIte,
                            hm_eq, hfr, List.headD_cons]
                          dsimp only [bNew]
                          rw [digitsPayloads_eq_filterMap, digitsPayloads_cons_digit,
                            digitsPayloads_map_digit]
                          rfl
                  · have hencF : (true && decide (m = ⟨⟨0, Nat.zero_lt_succ C⟩,
                        ((encodeOffset C (by omega) (if st.lastUnc = 0 then 0 else
                          (k + 1) - st.lastUnc)).headD (.start, .empty)).1,
                        ((encodeOffset C (by omega) (if st.lastUnc = 0 then 0 else
                          (k + 1) - st.lastUnc)).headD (.start, .empty)).2⟩)) = false :=
                      Bool.eq_false_of_not_eq_true henc
                    simp only [hencF, Bool.false_eq_true, ↓reduceIte]
                    by_cases hres : (resolvesToLastStd who hist k m st.lastStd &&
                        decide (m.msg = expPay)) = true
                    · dsimp only [expPay] at hres
                      simp only [hres, ↓reduceIte]
                      refine ⟨[], le_rfl, rfl,
                        blocksValid_reset_std hC who hist k st.lastStd m hkpos hspw hm
                          (Bool.and_eq_true_iff.mp hres).1⟩
                    · have hresF : (resolvesToLastStd who hist k m st.lastStd &&
                          decide (m.msg = expPay)) = false := Bool.eq_false_of_not_eq_true hres
                      dsimp only [expPay] at hresF
                      simp only [hresF, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨blks, hsame st blks hlu hstk hbv⟩
                · cases hbl : blks with
                  | nil =>
                      have hpnil : st.pendingStack = [] := by rw [hstk, hbl]; rfl
                      rw [alg4PartyExpected_of_le_nil hC π₀ who ownNext hist st k hgt hpnil]
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      by_cases hres : (resolvesToLastStd who hist k m st.lastStd &&
                          decide (m.msg = expPay)) = true
                      · dsimp only [expPay] at hres
                        simp only [hres, ↓reduceIte]
                        refine ⟨[], le_rfl, rfl,
                          blocksValid_reset_std hC who hist k st.lastStd m hkpos hspw hm
                            (Bool.and_eq_true_iff.mp hres).1⟩
                      · have hresF : (resolvesToLastStd who hist k m st.lastStd &&
                            decide (m.msg = expPay)) = false := Bool.eq_false_of_not_eq_true hres
                        dsimp only [expPay] at hresF
                        simp only [hresF, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨[], hsame st [] hlu hpnil (by rw [hbl] at hbv; exact hbv)⟩
                  | cons b rest =>
                      rw [hbl] at hbv
                      rcases hbv with ⟨hnd_pos, hbt_lt, hbjs_le, hbs_ne, hbr_ne, hdigits, heff_b,
                        hrest_pos, hbv_rest⟩
                      cases hrd : b.remDigits with
                      | nil => exact absurd hrd hbr_ne
                      | cons d rd =>
                          have hst_cons : st.pendingStack =
                              (if rd = [] then .stop else .cont, .digit d) ::
                                (tailFramesFromDigits rd ++
                                  rest.flatMap fun b => tailFramesFromDigits b.remDigits) := by
                            rw [hstk, hbl, List.flatMap_cons, hrd, tailFramesFromDigits_head]
                            rfl
                          rw [alg4PartyExpected_of_le_cons hC π₀ who ownNext hist st k hgt _ _ hst_cons]
                          dsimp only
                          have hoff_pos : 0 < k + 1 - st.lastUnc ∧ k + 1 - st.lastUnc < k + 1 :=
                            ⟨by omega, by omega⟩
                          have hsub_off : (k + 1) - (k + 1 - st.lastUnc) = st.lastUnc := by omega
                          by_cases henc : (true && decide (m = ⟨⟨if st.lastUnc = 0 then 0 else
                              k + 1 - st.lastUnc, Nat.lt_succ_of_le (Nat.le_of_not_lt hgt)⟩,
                              if rd = [] then .stop else .cont, .digit d⟩)) = true
                          · simp only [henc, ↓reduceIte]
                            have hm_eq : m = (⟨⟨if st.lastUnc = 0 then 0 else k + 1 - st.lastUnc,
                                    Nat.lt_succ_of_le (Nat.le_of_not_lt hgt)⟩,
                                    if rd = [] then .stop else .cont, .digit d⟩ : SmallMsg C) :=
                              decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp henc).2
                            have hm_lnk : m.link.val = k + 1 - st.lastUnc := by
                              rw [hm_eq]; simp [Nat.ne_of_gt hnd_pos]
                            cases rd with
                            | nil =>
                                have hfull : b.sentDigits ++ [d] =
                                    digitsBasePos C (by omega) (b.jStart - b.target) := by
                                  simpa [hrd] using hdigits
                                have hval_eq : fromDigitsBase C (b.sentDigits ++ [d]) =
                                    b.jStart - b.target := by
                                  rw [hfull, fromDigitsBase_digitsBasePos]
                                have hm_type : m.msgType = .stop := by rw [hm_eq]; simp
                                have hm_msg : m.msg = .digit d := by rw [hm_eq]
                                have hea_k1 : effectiveAddressSmall who hist (k + 1) =
                                    some (b.jStart, b.jStart - b.target) := by
                                  dsimp only [effectiveAddressSmall]
                                  simp only [hkpos, and_self, ↓reduceIte, hsp, hm, hwho, hm_type,
                                    hm_lnk, hoff_pos, true_and]
                                  rw [hsub_off, hm_msg]
                                  simpa [hval_eq] using heff_b [d]
                                refine ⟨rest, le_rfl, ?_, ?_⟩
                                · simp [hstk, hbl, List.flatMap_cons, hrd, tailFramesFromDigits]
                                · cases rest with
                                  | nil =>
                                      dsimp only [BlocksValid] at hbv_rest ⊢
                                      refine ⟨fun h => absurd h (Nat.succ_ne_zero k), fun _ => ?_⟩
                                      rw [resolveStdTarget]
                                      have hnv : m.isValidStd = false := by
                                        rw [hm_eq]; simp [SmallMsg.isValidStd]
                                      simp only [hkpos, and_self, ↓reduceDIte, hsp, hm, hwho,
                                        ↓reduceIte, hnv, Bool.false_eq_true, hm_type, hea_k1]
                                      have hcd : 0 < b.jStart - b.target ∧
                                          b.jStart - b.target ≤ b.jStart ∧ b.jStart ≤ k + 1 :=
                                        ⟨by omega, by omega, by omega⟩
                                      rw [dite_eq_left_of_eq_true (eq_true hcd)]
                                      have heqb : b.jStart - (b.jStart - b.target) = b.target := by omega
                                      rw [heqb]
                                      by_cases hbt0 : b.target = 0
                                      · simp only [hbt0, ↓reduceIte]
                                        simp [hbv_rest.1 hbt0]
                                      · simp only [hbt0, ↓reduceIte]
                                        exact hbv_rest.2 (Nat.pos_of_ne_zero hbt0)
                                  | cons b2 rest2 =>
                                      have hbpos : 0 < b.target := hrest_pos (by simp)
                                      rcases blocksValid_mono_k hC who hist (Nat.le_succ k) _
                                        (b2 :: rest2) hbv_rest with
                                        ⟨_, hb2_1, hb2_2, hb2_3, hb2_4, hb2_5, heff_b2, hb2_pos,
                                          hbv_rest2⟩
                                      refine ⟨Nat.succ_pos k, hb2_1, hb2_2, hb2_3, hb2_4, hb2_5,
                                        fun extra => ?_, hb2_pos, hbv_rest2⟩
                                      rw [effLoop]
                                      simp only [hkpos, and_self, ↓reduceDIte, hsp, hm, hwho,
                                        ↓reduceIte, hm_type, hm_lnk, hoff_pos, true_and]
                                      rw [hsub_off, hm_msg]
                                      have hinner : effLoop who hist st.lastUnc [SmallPayload.digit d] =
                                          some (b.jStart, b.jStart - b.target) := by
                                        simpa [hval_eq] using heff_b [d]
                                      rw [hinner]
                                      dsimp only
                                      have hcd : 0 < b.jStart - b.target ∧
                                          b.jStart - b.target ≤ b.jStart ∧ b.jStart ≤ k + 1 :=
                                        ⟨by omega, by omega, by omega⟩
                                      simp only [hcd, ↓reduceDIte]
                                      have heqb : b.jStart - (b.jStart - b.target) = b.target := by omega
                                      rw [heqb]
                                      exact heff_b2 extra
                            | cons d1 rd1 =>
                                have hm_type : m.msgType = .cont := by rw [hm_eq]; simp
                                have hm_msg : m.msg = .digit d := by rw [hm_eq]
                                let b' : OpenBlk C :=
                                  ⟨b.jStart, b.target, b.sentDigits ++ [d], d1 :: rd1⟩
                                refine ⟨b' :: rest, le_rfl, ?_, Nat.succ_pos k, hbt_lt,
                                  Nat.le_trans hbjs_le (Nat.le_succ k), by simp [b'], by simp [b'],
                                  by simpa [b', hrd, List.append_assoc] using hdigits,
                                  fun extra => ?_, hrest_pos,
                                  blocksValid_mono_k hC who hist (Nat.le_succ k) _ rest hbv_rest⟩
                                · simp [hstk, hbl, List.flatMap_cons, b']
                                · rw [effLoop]
                                  simp only [hkpos, and_self, ↓reduceDIte, hsp, hm, hwho,
                                    ↓reduceIte, hm_type, hm_lnk, hoff_pos, true_and]
                                  rw [hsub_off, hm_msg]
                                  simpa [b', List.append_assoc] using heff_b (d :: extra)
                          · have hencF : (true && decide (m = ⟨⟨if st.lastUnc = 0 then 0 else
                                k + 1 - st.lastUnc, Nat.lt_succ_of_le (Nat.le_of_not_lt hgt)⟩,
                                if rd = [] then .stop else .cont, .digit d⟩)) = false :=
                              Bool.eq_false_of_not_eq_true henc
                            simp only [hencF, Bool.false_eq_true, ↓reduceIte]
                            by_cases hres : (resolvesToLastStd who hist k m st.lastStd &&
                                decide (m.msg = expPay)) = true
                            · dsimp only [expPay] at hres
                              simp only [hres, ↓reduceIte]
                              refine ⟨[], le_rfl, rfl,
                                blocksValid_reset_std hC who hist k st.lastStd m hkpos hspw hm
                                  (Bool.and_eq_true_iff.mp hres).1⟩
                            · have hresF : (resolvesToLastStd who hist k m st.lastStd &&
                                  decide (m.msg = expPay)) = false := Bool.eq_false_of_not_eq_true hres
                              dsimp only [expPay] at hresF
                              simp only [hresF, Bool.false_eq_true, ↓reduceIte]
                              exact ⟨b :: rest, hsame st (b :: rest) hlu (by rw [← hbl]; exact hstk)
                                ⟨hnd_pos, hbt_lt, hbjs_le, hbs_ne, hbr_ne, hdigits, heff_b,
                                  hrest_pos, hbv_rest⟩⟩
              · simp only [hwho, ↓reduceIte]
                exact ⟨blks, hsame st blks hlu hstk hbv⟩

/-- **Exact Trace Correspondence (`smallPartyStateAux` = `partyTraceAux` on `smallToLarge`):**
At every step `k ≤ hist.length`, `smallPartyStateAux`'s `stdUnc` and `lastStd` agree identically
with `(partyTraceAux π₀ who ownNext (smallToLarge n hist hn) k)` AND every uncorrupted round in
`smallToLarge` is a valid `.std` round of `smallPartyStateAux`. -/
theorem smallPartyStateAux_eq_partyTraceAux {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool) (n : Nat)
    (hist : List (SmallEntry C)) (hn : hist.length ≤ n) :
    ∀ k : Nat, k ≤ hist.length →
      let st := smallPartyStateAux hC π₀ who ownNext hist k
      let pt := partyTraceAux π₀ who ownNext (smallToLarge n hist hn) k
      (∀ r, st.stdUnc r = pt.1 r) ∧ st.lastStd = pt.2 := by
  intro k hk
  induction k with
  | zero => exact ⟨fun _ => rfl, rfl⟩
  | succ k ih =>
      rcases ih (by omega) with ⟨ihU, ihL⟩
      rcases blocksValid_holds hC π₀ who ownNext hist k with ⟨blks, hlu, hstk, hbv⟩
      set st := smallPartyStateAux hC π₀ who ownNext hist k
      set L := smallToLarge n hist hn
      set pt := partyTraceAux π₀ who ownNext L k
      have hk1 : 0 < k + 1 ∧ k + 1 ≤ hist.length := ⟨Nat.succ_pos k, hk⟩
      have hspL : speakerAt? L (k + 1) = speakerAtS? hist (k + 1) :=
        speakerAt_smallToLarge n hist hn (k + 1)
      have hmsgL : msgAt? L (k + 1) = some (smallEntryToLarge n hist hn (k + 1) hk1).2 :=
        msgAt?_smallToLarge n hist hn hk1
      have hspS : speakerAtS? hist (k + 1) = some hist[k].1 := by
        dsimp only [speakerAtS?]; simp [hk1]
      have hmS : msgAtS? hist (k + 1) = some hist[k].2 := by
        dsimp only [msgAtS?]; simp [hk1]
      have htt : tempTranscriptSmallOf hist (gUnion st.stdUnc
            (fun r => decide (r ∈ parseSmallChain who.other hist k))) k =
          tempTranscriptOf L (gUnion pt.1 (fun r => decide (r ∈ parseChain who.other L k))) k := by
        rw [tempTranscriptSmallOf_eq_tempTranscriptOf n hist hn _ k (by omega)]
        apply tempTranscriptOf_congr
        intro r _ _
        dsimp only [gUnion]
        rw [ihU r, parseSmallChain_eq_parseChain_smallToLarge n hist hn who.other k]
      have hexp_pay_eq :
          (if π₀.turn (tempTranscriptSmallOf hist (gUnion st.stdUnc
              (fun r => decide (r ∈ parseSmallChain who.other hist k))) k) = who ∧
            (tempTranscriptSmallOf hist (gUnion st.stdUnc
              (fun r => decide (r ∈ parseSmallChain who.other hist k))) k).length < π₀.len
          then .bit (ownNext (tempTranscriptSmallOf hist (gUnion st.stdUnc
              (fun r => decide (r ∈ parseSmallChain who.other hist k))) k)) else .empty) =
          largePayloadToSmall (C := C) (if π₀.turn (tempTranscriptOf L
              (gUnion pt.1 (fun r => decide (r ∈ parseChain who.other L k))) k) = who ∧
            (tempTranscriptOf L (gUnion pt.1
              (fun r => decide (r ∈ parseChain who.other L k))) k).length < π₀.len
          then .bit (ownNext (tempTranscriptOf L (gUnion pt.1
              (fun r => decide (r ∈ parseChain who.other L k))) k)) else .empty) := by
        rw [htt]; split_ifs <;> rfl
      have hpt_le : pt.2 ≤ n := le_trans (partyTraceAux_spec π₀ who ownNext L k).2.1 (by omega)
      have hpt_exp : partyExpectedMsg π₀ who ownNext L pt.1 pt.2 k =
          LargeMsg.valid ⟨pt.2, Nat.lt_succ_of_le hpt_le⟩
            (if π₀.turn (tempTranscriptOf L (gUnion pt.1
                (fun r => decide (r ∈ parseChain who.other L k))) k) = who ∧
              (tempTranscriptOf L (gUnion pt.1
                (fun r => decide (r ∈ parseChain who.other L k))) k).length < π₀.len
            then .bit (ownNext (tempTranscriptOf L (gUnion pt.1
                (fun r => decide (r ∈ parseChain who.other L k))) k)) else .empty) := by
        dsimp only [partyExpectedMsg]; simp [hpt_le]
      dsimp only [smallPartyStateAux, smallPartyStep, partyTraceAux]
      rw [hspL, hmsgL, hspS, hmS]
      dsimp only
      by_cases hwho : hist[k].1 = who
      · simp only [hwho, ↓reduceIte, decide_true, Bool.true_and]
        have hres_iff : resolvesToLastStd who hist k hist[k].2 st.lastStd = true ↔
            hist[k].2.isValidStd = true ∧
            (if hist[k].2.link.val = 0 then 0
             else if hist[k].2.link.val < k + 1 then
               match resolveStdTarget who hist ((k + 1) - hist[k].2.link.val) with
               | .good q => q
               | .zero => 0
               | .stopAt bad => bad
             else k + 1) = st.lastStd := by
          dsimp only [resolvesToLastStd]
          by_cases hv : hist[k].2.isValidStd = true
          · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
            by_cases h0 : hist[k].2.link.val = 0
            · simp only [h0, ↓reduceIte, decide_eq_true_eq]
              exact eq_comm
            · by_cases hlt : hist[k].2.link.val < k + 1
              · simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
                cases hrt : resolveStdTarget who hist ((k + 1) - hist[k].2.link.val) with
                | good q => simp [decide_eq_true_eq]
                | zero => simp [decide_eq_true_eq, eq_comm]
                | stopAt bad =>
                    have hb := resolveStdTarget_bounds who hist ((k + 1) - hist[k].2.link.val)
                      (by omega) (by omega)
                    rw [hrt] at hb
                    have hls : st.lastStd ≤ k := by
                      rw [ihL]; exact (partyTraceAux_spec π₀ who ownNext L k).2.1
                    have hne : bad ≠ st.lastStd := by
                      intro he
                      have hbad_pt : bad = pt.2 := he.trans ihL
                      rw [hbad_pt] at hb
                      by_cases hpt0 : pt.2 = 0
                      · rw [hpt0] at hb; omega
                      · have hpt_spec := (partyTraceAux_spec π₀ who ownNext L k).1 pt.2
                        have hpt_pos : 0 < pt.2 := Nat.pos_of_ne_zero hpt0
                        have hpt_t : pt.1 pt.2 = true :=
                          (partyTraceAux_spec π₀ who ownNext L k).2.2.1 hpt_pos
                        have hm1 : 0 < pt.2 ∧ pt.2 ≤ k := by
                          have hh := hpt_spec hpt_t; exact ⟨hh.1, hh.2.1⟩
                        have hsp_pt := (hpt_spec hpt_t).2.2
                        have hkpt : 0 < pt.2 ∧ pt.2 ≤ hist.length := ⟨hm1.1, by omega⟩
                        have hpt_acc : (partyTraceAux π₀ who ownNext L ((pt.2 - 1) + 1)).1
                            ((pt.2 - 1) + 1) = true := by
                          have heq_p : (pt.2 - 1) + 1 = pt.2 := by omega
                          rw [heq_p]
                          rw [← partyTraceAux_mono π₀ who ownNext L k pt.2 pt.2 (by omega) le_rfl]
                          exact hpt_t
                        have hm_pt := ((partyTraceAux_accept_iff π₀ who ownNext L (pt.2 - 1)).mp
                          hpt_acc).2
                        have heq_p : (pt.2 - 1) + 1 = pt.2 := by omega
                        rw [heq_p, msgAt?_smallToLarge n hist hn hkpt] at hm_pt
                        dsimp only [smallEntryToLarge, partyExpectedMsg] at hm_pt
                        have hinv_pt : hist[pt.2 - 1].2.isValidStd = true := by
                          by_cases hf : hist[pt.2 - 1].2.isValidStd = true
                          · exact hf
                          · have hnf : hist[pt.2 - 1].2.isValidStd = false :=
                              Bool.eq_false_of_not_eq_true hf
                            simp only [hnf, Bool.not_false, ↓reduceIte] at hm_pt
                            split_ifs at hm_pt <;> cases hm_pt
                        rcases hb.2.2.2 with hns | ⟨mb, hmb, hmbF⟩
                        · dsimp only [speakerAtS?] at hns
                          simp only [hkpt, and_self, ↓reduceDIte] at hns
                          rw [speakerAt_smallToLarge, speakerAtS?] at hsp_pt
                          simp only [hkpt, and_self, ↓reduceDIte] at hsp_pt
                          exact hns hsp_pt
                        · dsimp only [msgAtS?] at hmb
                          simp only [hkpt, and_self, ↓reduceDIte, Option.some.injEq] at hmb
                          rw [hmb] at hinv_pt; rw [hinv_pt] at hmbF; cases hmbF
                    simp [hne]
              · have hls : st.lastStd ≤ k := by
                  rw [ihL]; exact (partyTraceAux_spec π₀ who ownNext L k).2.1
                simp only [h0, hlt, ↓reduceIte, ↓reduceDIte]
                exact ⟨fun h => Bool.false_ne_true h |>.elim, fun h => absurd h (by omega)⟩
          · have hvf : hist[k].2.isValidStd = false := Bool.eq_false_of_not_eq_true hv
            simp [hvf]
        have hL_match : (smallEntryToLarge n hist hn (k + 1) hk1).2 =
            partyExpectedMsg π₀ who ownNext L pt.1 pt.2 k ↔
            resolvesToLastStd who hist k hist[k].2 st.lastStd = true ∧
            hist[k].2.msg = (if π₀.turn (tempTranscriptSmallOf hist (gUnion st.stdUnc
                (fun r => decide (r ∈ parseSmallChain who.other hist k))) k) = who ∧
              (tempTranscriptSmallOf hist (gUnion st.stdUnc
                (fun r => decide (r ∈ parseSmallChain who.other hist k))) k).length < π₀.len
            then .bit (ownNext (tempTranscriptSmallOf hist (gUnion st.stdUnc
                (fun r => decide (r ∈ parseSmallChain who.other hist k))) k)) else .empty) := by
          rw [hpt_exp, hres_iff, hexp_pay_eq]
          dsimp only [smallEntryToLarge]
          by_cases hv : hist[k].2.isValidStd = true
          · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and,
              Nat.add_sub_cancel, LargeMsg.valid.injEq, Fin.ext_iff, Fin.val_mk]
            rw [ihL, hwho]
            constructor
            · rintro ⟨hl, hp⟩
              refine ⟨hl, ?_⟩
              cases hmm : hist[k].2.msg with
              | digit d =>
                  cases hmt : hist[k].2.msgType <;> simp [SmallMsg.isValidStd, hmt, hmm] at hv
              | bit b =>
                  simp only [hmm, smallPayloadToLarge] at hp
                  cases hp' : (if π₀.turn (tempTranscriptOf L (gUnion pt.1
                      (fun r => decide (r ∈ parseChain who.other L k))) k) = who ∧
                    (tempTranscriptOf L (gUnion pt.1
                      (fun r => decide (r ∈ parseChain who.other L k))) k).length < π₀.len
                  then Payload.bit (ownNext (tempTranscriptOf L (gUnion pt.1
                      (fun r => decide (r ∈ parseChain who.other L k))) k))
                  else Payload.empty) with
                  | bit b' => rw [hp'] at hp; cases hp; rfl
                  | empty => rw [hp'] at hp; cases hp
              | empty =>
                  simp only [hmm, smallPayloadToLarge] at hp
                  cases hp' : (if π₀.turn (tempTranscriptOf L (gUnion pt.1
                      (fun r => decide (r ∈ parseChain who.other L k))) k) = who ∧
                    (tempTranscriptOf L (gUnion pt.1
                      (fun r => decide (r ∈ parseChain who.other L k))) k).length < π₀.len
                  then Payload.bit (ownNext (tempTranscriptOf L (gUnion pt.1
                      (fun r => decide (r ∈ parseChain who.other L k))) k))
                  else Payload.empty) with
                  | bit b' => rw [hp'] at hp; cases hp
                  | empty => rfl
            · rintro ⟨hl, hp⟩
              refine ⟨hl, ?_⟩
              rw [hp, smallPayloadToLarge_largePayloadToSmall]
          · have hvf : hist[k].2.isValidStd = false := Bool.eq_false_of_not_eq_true hv
            simp [hvf]
        have henc_false :
            ((alg4PartyExpected hC π₀ who ownNext hist st k).2.2 &&
              decide (hist[k].2 = (alg4PartyExpected hC π₀ who ownNext hist st k).1)) = true →
            hist[k].2.isValidStd = false := by
          intro hc
          rcases Bool.and_eq_true_iff.mp hc with ⟨h2, hdec⟩
          have heq := decide_eq_true_eq.mp hdec
          dsimp only [alg4PartyExpected] at heq h2
          by_cases hgt : C < (if st.lastUnc = 0 then 0 else (k + 1) - st.lastUnc)
          · simp only [hgt, ↓reduceDIte] at heq
            cases hds : digitsBasePos C (by omega)
                (if st.lastUnc = 0 then 0 else k + 1 - st.lastUnc) with
            | nil =>
                rw [heq]; simp [encodeOffset, hds, framesFromDigits, SmallMsg.isValidStd]
            | cons d0 ds =>
                cases ds with
                | nil => rw [heq]; simp [encodeOffset, hds, framesFromDigits, SmallMsg.isValidStd]
                | cons d1 tl =>
                    rw [heq]; simp [encodeOffset, hds, framesFromDigits, SmallMsg.isValidStd]
          · simp only [hgt, ↓reduceDIte] at heq h2
            cases hst : st.pendingStack with
            | nil => simp [hst] at h2
            | cons fr _ =>
                rw [hst] at heq
                -- Every frame in `pendingStack` is `.cont` or `.stop` by `hstk`!
                rw [hstk] at hst
                have hno_std : ∀ b ∈ blks, ∀ fr ∈ tailFramesFromDigits b.remDigits, fr.1 ≠ .std := by
                  intro b _ fr hfr
                  have : ∀ ds : List (Fin C), ∀ x ∈ tailFramesFromDigits ds, x.1 ≠ .std := by
                    intro ds x hx
                    induction ds with
                    | nil => simp [tailFramesFromDigits] at hx
                    | cons dd dl ihd =>
                        cases dl with
                        | nil => simp [tailFramesFromDigits] at hx; rw [hx]; simp
                        | cons d2 tl2 =>
                            rw [tailFramesFromDigits_head] at hx
                            rcases List.mem_cons.mp hx with rfl | hx'
                            · simp
                            · exact ihd hx'
                  exact this b.remDigits fr hfr
                have hmem : fr ∈ blks.flatMap (fun b => tailFramesFromDigits b.remDigits) := by
                  rw [hst]; exact List.mem_cons_self
                rcases List.mem_flatMap.mp hmem with ⟨b0, hb0, hfr0⟩
                have hns := hno_std b0 hb0 fr hfr0
                rw [heq]
                cases hft : fr.1 <;> simp [SmallMsg.isValidStd, hft] at hns ⊢
        dsimp only [st, pt, L] at hL_match henc_false ihU ihL ⊢
        let expPay : SmallPayload C :=
          if π₀.turn (tempTranscriptSmallOf hist (gUnion
              (smallPartyStateAux hC π₀ who ownNext hist k).stdUnc
              (fun r => decide (r ∈ parseSmallChain who.other hist k))) k) = who ∧
            (tempTranscriptSmallOf hist (gUnion
              (smallPartyStateAux hC π₀ who ownNext hist k).stdUnc
              (fun r => decide (r ∈ parseSmallChain who.other hist k))) k).length < π₀.len
          then .bit (ownNext (tempTranscriptSmallOf hist (gUnion
              (smallPartyStateAux hC π₀ who ownNext hist k).stdUnc
              (fun r => decide (r ∈ parseSmallChain who.other hist k))) k))
          else .empty
        by_cases henc : ((alg4PartyExpected hC π₀ who ownNext hist
            (smallPartyStateAux hC π₀ who ownNext hist k) k).2.2 &&
            decide (hist[k].2 = (alg4PartyExpected hC π₀ who ownNext hist
              (smallPartyStateAux hC π₀ who ownNext hist k) k).1)) = true
        · have hnv := henc_false henc
          have hnotL : (smallEntryToLarge n hist hn (k + 1) hk1).2 ≠
              partyExpectedMsg π₀ who ownNext (smallToLarge n hist hn)
                (partyTraceAux π₀ who ownNext (smallToLarge n hist hn) k).1
                (partyTraceAux π₀ who ownNext (smallToLarge n hist hn) k).2 k := by
            intro hbad
            have h1 := hL_match.mp hbad
            dsimp only [resolvesToLastStd] at h1
            simp [hnv] at h1
          simp only [henc, ↓reduceIte, hnotL, Option.some.injEq, ↓reduceIte]
          exact ⟨ihU, ihL⟩
        · have hencF : ((alg4PartyExpected hC π₀ who ownNext hist
              (smallPartyStateAux hC π₀ who ownNext hist k) k).2.2 &&
              decide (hist[k].2 = (alg4PartyExpected hC π₀ who ownNext hist
                (smallPartyStateAux hC π₀ who ownNext hist k) k).1)) = false :=
            Bool.eq_false_of_not_eq_true henc
          simp only [hencF, Bool.false_eq_true, ↓reduceIte]
          by_cases hstd_ok : (resolvesToLastStd who hist k hist[k].2
              (smallPartyStateAux hC π₀ who ownNext hist k).lastStd &&
              decide (hist[k].2.msg = expPay)) = true
          · have hL_ok := hL_match.mpr (by
              rcases Bool.and_eq_true_iff.mp hstd_ok with ⟨h1, h2⟩
              exact ⟨h1, decide_eq_true_eq.mp h2⟩)
            dsimp only [expPay] at hstd_ok
            simp only [hstd_ok, hL_ok, ↓reduceIte]
            refine ⟨fun r => ?_, rfl⟩
            by_cases hr : r = k + 1 <;> simp [hr, ihU r]
          · have hstdF : (resolvesToLastStd who hist k hist[k].2
                (smallPartyStateAux hC π₀ who ownNext hist k).lastStd &&
                decide (hist[k].2.msg = expPay)) = false :=
              Bool.eq_false_of_not_eq_true hstd_ok
            have hL_no : (smallEntryToLarge n hist hn (k + 1) hk1).2 ≠
                partyExpectedMsg π₀ who ownNext (smallToLarge n hist hn)
                  (partyTraceAux π₀ who ownNext (smallToLarge n hist hn) k).1
                  (partyTraceAux π₀ who ownNext (smallToLarge n hist hn) k).2 k := by
              intro hbad
              rcases hL_match.mp hbad with ⟨h1, h2⟩
              have ht : (resolvesToLastStd who hist k hist[k].2
                  (smallPartyStateAux hC π₀ who ownNext hist k).lastStd &&
                  decide (hist[k].2.msg = expPay)) = true := by
                simp [h1, h2, expPay]
              rw [ht] at hstdF; cases hstdF
            dsimp only [expPay] at hstdF
            simp only [hstdF, Bool.false_eq_true, ↓reduceIte, hL_no, Option.some.injEq]
            exact ⟨ihU, ihL⟩
      · simp only [hwho, ↓reduceIte, Option.some.injEq, false_and]
        exact ⟨ihU, ihL⟩

/-- Uncorruptedness equivalence for `smallPartyStateAux` on uncorrupted `.std` vs `.start..stop`
transmissions: whenever `hist[k]` equals `who`'s expected `alg4PartyExpected` symbol,
`smallPartyStep` accepts it cleanly (`std` enters `stdUnc`, encoding increments `uncEnc`). -/
theorem alg4PartyExpected_step_accepted {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (SmallEntry C)) (k : Nat) (hk : k + 1 ≤ hist.length)
    (hsp : speakerAtS? hist (k + 1) = some who)
    (hm : msgAtS? hist (k + 1) =
      some (alg4PartyExpected hC π₀ who ownNext hist
        (smallPartyStateAux hC π₀ who ownNext hist k) k).1) :
    let st0 := smallPartyStateAux hC π₀ who ownNext hist k
    let st1 := smallPartyStateAux hC π₀ who ownNext hist (k + 1)
    let isEnc := (alg4PartyExpected hC π₀ who ownNext hist st0 k).2.2
    (isEnc = true → st1.uncEnc = st0.uncEnc + 1 ∧ st1.stdUnc (k + 1) = false) ∧
    (isEnc = false → st1.uncEnc = st0.uncEnc ∧ st1.stdUnc (k + 1) = true) := by
  rcases blocksValid_holds hC π₀ who ownNext hist k with ⟨blks, hlu, hstk, hbv⟩
  dsimp only [smallPartyStateAux, smallPartyStep]
  rw [hsp, hm]
  simp only [↓reduceIte, decide_true, Bool.and_true]
  by_cases henc : (alg4PartyExpected hC π₀ who ownNext hist
      (smallPartyStateAux hC π₀ who ownNext hist k) k).2.2 = true
  · simp only [henc, ↓reduceIte, true_implies, Bool.true_eq_false, false_implies, and_true]
    rw [(smallPartyStateAux_eq_partyTraceAux hC π₀ who ownNext hist.length hist le_rfl k
      (by omega)).1 (k + 1)]
    have hpt_le := (partyTraceAux_spec π₀ who ownNext (smallToLarge hist.length hist le_rfl) k).2.1
    exact ⟨True.intro, (partyTraceAux_spec π₀ who ownNext
      (smallToLarge hist.length hist le_rfl) k).2.2.2 (k + 1) (by omega)⟩
  · have hencF : (alg4PartyExpected hC π₀ who ownNext hist
        (smallPartyStateAux hC π₀ who ownNext hist k) k).2.2 = false :=
      Bool.eq_false_of_not_eq_true henc
    simp only [hencF, Bool.false_eq_true, ↓reduceIte, false_implies, true_implies, true_and]
    set st0 := smallPartyStateAux hC π₀ who ownNext hist k
    have hblks_nil : blks = [] ∧
        ¬ C < (if st0.lastUnc = 0 then 0 else (k + 1) - st0.lastUnc) ∧
        st0.pendingStack = [] := by
      dsimp only [alg4PartyExpected] at hencF
      by_cases hgt : C < (if st0.lastUnc = 0 then 0 else (k + 1) - st0.lastUnc)
      · simp only [hgt, ↓reduceDIte] at hencF; cases hencF
      · simp only [hgt, ↓reduceDIte] at hencF
        cases hst : st0.pendingStack with
        | cons fr rest => simp [hst] at hencF
        | nil =>
            refine ⟨?_, hgt, rfl⟩
            cases blks with
            | nil => rfl
            | cons b rest =>
                rw [hstk] at hst
                have hbr : b.remDigits ≠ [] := hbv.2.2.2.2.1
                cases hrd : b.remDigits with
                | nil => exact absurd hrd hbr
                | cons d rd =>
                    rw [List.flatMap_cons, hrd, tailFramesFromDigits_head] at hst
                    cases hst
    rcases hblks_nil with ⟨rfl, hgt, hpnil⟩
    have hbv0 : (st0.lastUnc = 0 → st0.lastStd = 0) ∧
        (0 < st0.lastUnc → resolveStdTarget who hist st0.lastUnc =
          if st0.lastStd = 0 then .zero else .good st0.lastStd) := hbv
    have hres_true : resolvesToLastStd who hist k
        (alg4PartyExpected hC π₀ who ownNext hist st0 k).1 st0.lastStd = true := by
      dsimp only [alg4PartyExpected]
      simp only [hgt, ↓reduceDIte, hpnil, resolvesToLastStd]
      have hv : (⟨⟨if st0.lastUnc = 0 then 0 else k + 1 - st0.lastUnc,
            Nat.lt_succ_of_le (Nat.le_of_not_lt hgt)⟩, .std,
          if π₀.turn (tempTranscriptSmallOf hist (gUnion st0.stdUnc fun r =>
              decide (r ∈ parseSmallChain who.other hist k)) k) = who ∧
            (tempTranscriptSmallOf hist (gUnion st0.stdUnc fun r =>
              decide (r ∈ parseSmallChain who.other hist k)) k).length < π₀.len
          then SmallPayload.bit (ownNext (tempTranscriptSmallOf hist (gUnion st0.stdUnc fun r =>
              decide (r ∈ parseSmallChain who.other hist k)) k))
          else SmallPayload.empty⟩ : SmallMsg C).isValidStd = true := by
        by_cases hpay : π₀.turn (tempTranscriptSmallOf hist (gUnion st0.stdUnc fun r =>
            decide (r ∈ parseSmallChain who.other hist k)) k) = who ∧
          (tempTranscriptSmallOf hist (gUnion st0.stdUnc fun r =>
            decide (r ∈ parseSmallChain who.other hist k)) k).length < π₀.len <;>
          simp [hpay, SmallMsg.isValidStd]
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Fin.val_mk]
      by_cases h0 : st0.lastUnc = 0
      · simp [h0, hbv0.1 h0]
      · have hlu_pos : 0 < st0.lastUnc := Nat.pos_of_ne_zero h0
        have hlt_k : k + 1 - st0.lastUnc < k + 1 := by omega
        have hne0 : k + 1 - st0.lastUnc ≠ 0 := by omega
        have hsub_eq : (k + 1) - (k + 1 - st0.lastUnc) = st0.lastUnc := by omega
        simp only [h0, ↓reduceIte, hne0, hlt_k, ↓reduceDIte, hsub_eq, hbv0.2 hlu_pos]
        by_cases hs0 : st0.lastStd = 0 <;> simp [hs0]
    let expPay : SmallPayload C :=
      if π₀.turn (tempTranscriptSmallOf hist (gUnion st0.stdUnc
          (fun r => decide (r ∈ parseSmallChain who.other hist k))) k) = who ∧
        (tempTranscriptSmallOf hist (gUnion st0.stdUnc
          (fun r => decide (r ∈ parseSmallChain who.other hist k))) k).length < π₀.len
      then .bit (ownNext (tempTranscriptSmallOf hist (gUnion st0.stdUnc
          (fun r => decide (r ∈ parseSmallChain who.other hist k))) k))
      else .empty
    have hmsg_eq : (alg4PartyExpected hC π₀ who ownNext hist st0 k).1.msg = expPay := by
      dsimp only [alg4PartyExpected]
      simp only [hgt, ↓reduceDIte, hpnil]
      rfl
    have hcond : (resolvesToLastStd who hist k
        (alg4PartyExpected hC π₀ who ownNext hist st0 k).1 st0.lastStd &&
        decide ((alg4PartyExpected hC π₀ who ownNext hist st0 k).1.msg = expPay)) = true := by
      rw [hres_true, hmsg_eq]; simp
    dsimp only [expPay] at hcond
    simp [st0, hcond]

/-! ## Section 4: `[BEGY-E4a/b]` Counterexamples, `Algorithm 3–4` Compilation, & `Theorem 5.3` -/

/-- Buggy `EffectiveAddress` loop modeling published `Algorithm 3` (`[BEGY-E4a]`):
returns only the decoded value (losing `j_start`) and subtracts `val` from `j_stop` instead of
`j_start` at inner `.stop` frames and in `parseSmallFromBuggy`. -/
def effLoopBuggy {C : Nat} (sender : Party) (hist : List (SmallEntry C))
    (j : Nat) (acc : List (SmallPayload C)) : Option Nat :=
  if _hbd : 0 < j ∧ j ≤ hist.length then
    match speakerAtS? hist j, msgAtS? hist j with
    | some sp, some m =>
        if sp = sender then
          match m.msgType with
          | .cont =>
              if _hlt : 0 < m.link.val ∧ m.link.val < j then
                effLoopBuggy sender hist (j - m.link.val) (m.msg :: acc)
              else none
          | .start =>
              let ds : List (Fin C) := (m.msg :: acc).filterMap fun
                | .digit d => some d
                | _ => none
              some (fromDigitsBase C ds)
          | .stop =>
              if _hlt : 0 < m.link.val ∧ m.link.val < j then
                match effLoopBuggy sender hist (j - m.link.val) [m.msg] with
                | none => none
                | some val =>
                    if _hsub : 0 < val ∧ val ≤ j then
                      effLoopBuggy sender hist (j - val) acc
                    else none
              else none
          | .std => none
        else none
    | _, _ => none
  else none
termination_by j
decreasing_by
  · exact Nat.sub_lt (by omega) _hlt.1
  · exact Nat.sub_lt (by omega) _hlt.1
  · omega

/-- Buggy `Parse` (`[BEGY-E4a]`) subtracting `effLoopBuggy` from `j_stop = cur - m.link.val`. -/
def parseSmallFromBuggy {C : Nat} (sender : Party) (hist : List (SmallEntry C)) (cur : Nat) :
    List Nat :=
  if _hbd : 0 < cur ∧ cur ≤ hist.length then
    match speakerAtS? hist cur, msgAtS? hist cur with
    | some sp, some m =>
        if sp = sender ∧ m.isValidStd then
          if _hm0 : m.link.val = 0 then [cur]
          else if _hlt : m.link.val < cur then
            let jStop := cur - m.link.val
            match msgAtS? hist jStop with
            | some ms =>
                if ms.msgType = .stop ∧ 0 < ms.link.val ∧ ms.link.val < jStop then
                  match effLoopBuggy sender hist (jStop - ms.link.val) [ms.msg] with
                  | some val =>
                      if _hsub : 0 < val ∧ val ≤ jStop then
                        cur :: parseSmallFromBuggy sender hist (jStop - val)
                      else [cur]
                  | none => [cur]
                else cur :: parseSmallFromBuggy sender hist jStop
            | none => [cur]
          else [cur]
        else []
    | _, _ => []
  else []
termination_by cur
decreasing_by
  all_goals omega

/-- Ungated `Algorithm 4` step (`[BEGY-E4b]`): commits `nextStack` unconditionally before
noiseless feedback confirms uncorrupted delivery. -/
def smallPartyStepUngated {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (SmallEntry C))
    (st : SmallPartyState C) (k : Nat) : SmallPartyState C :=
  let (expMsg, nextStack, isEnc) := alg4PartyExpected hC π₀ who ownNext hist st k
  let gOther : Nat → Bool := fun r => decide (r ∈ parseSmallChain who.other hist k)
  let tSim := tempTranscriptSmallOf hist (gUnion st.stdUnc gOther) k
  let expPay : SmallPayload C :=
    if π₀.turn tSim = who ∧ tSim.length < π₀.len then .bit (ownNext tSim) else .empty
  match speakerAtS? hist (k + 1), msgAtS? hist (k + 1) with
  | some sp, some m =>
      if sp = who then
        let stBase := if isEnc then { st with pendingStack := nextStack } else st
        if isEnc && decide (m = expMsg) then
          { stBase with lastUnc := k + 1, uncEnc := st.uncEnc + 1 }
        else if resolvesToLastStd who hist k m st.lastStd && decide (m.msg = expPay) then
          { stdUnc := fun r => if r = k + 1 then true else st.stdUnc r,
            lastStd := k + 1,
            lastUnc := k + 1,
            pendingStack := [],
            uncEnc := st.uncEnc }
        else stBase
      else st
  | _, _ => st

/-- Iterative state for `smallPartyStepUngated`. -/
def smallPartyStateAuxUngated {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (SmallEntry C)) :
    Nat → SmallPartyState C
  | 0 => SmallPartyState.init C
  | k + 1 =>
      smallPartyStepUngated hC π₀ who ownNext hist
        (smallPartyStateAuxUngated hC π₀ who ownNext hist k) k

private def dummyBinProto : BinAltProto Unit Unit Bool where
  len := 4
  aliceBit _ _ := false
  bobBit _ _ := true
  decode _ := true

private def mkSM (C : Nat) (l : Nat) (hl : l < C + 1) (t : SmallMsgType) (p : SmallPayload C) :
    SmallMsg C :=
  ⟨⟨l, hl⟩, t, p⟩

/-- Non-nested `C = 4` witness (`[BEGY-E4a]`): repaired `parseSmallChain` recovers `[9, 1]`,
whereas published `j_stop - val` jumps to corrupted round `2` (`[9, 2]`). -/
private def traceE4a : List (SmallEntry 4) :=
  [ (.alice, mkSM 4 0 (by omega) .std (.bit false)),
    (.alice, mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.alice, mkSM 4 0 (by omega) .start (.digit ⟨1, by omega⟩)),
    (.alice, mkSM 4 1 (by omega) .stop (.digit ⟨2, by omega⟩)),
    (.alice, mkSM 4 1 (by omega) .std (.bit false)) ]

/-- Nested `C = 4` witness (`[BEGY-E4a]`): outer block `6 .. 10` interrupted by inner block `8 .. 9`
jumping `8 - 2 = 6` (`[11, 1]` repaired vs. `[11]` buggy). -/
private def traceE4aNested : List (SmallEntry 4) :=
  [ (.alice, mkSM 4 0 (by omega) .std (.bit false)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.alice, mkSM 4 0 (by omega) .start (.digit ⟨1, by omega⟩)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.alice, mkSM 4 0 (by omega) .start (.digit ⟨0, by omega⟩)),
    (.alice, mkSM 4 1 (by omega) .stop (.digit ⟨2, by omega⟩)),
    (.alice, mkSM 4 1 (by omega) .stop (.digit ⟨1, by omega⟩)),
    (.alice, mkSM 4 1 (by omega) .std (.bit false)) ]

/-- Feedback-gated rollback witness (`[BEGY-E4b]`): a corrupted encoding frame leaves `pendingStack`
empty in repaired `smallPartyStateAux` (`[]`) while ungated `smallPartyStepUngated` leaks an
orphan `.stop` frame onto `pendingStack`. -/
private def traceE4b : List (SmallEntry 4) :=
  [ (.alice, mkSM 4 0 (by omega) .std (.bit false)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.bob,   mkSM 4 0 (by omega) .std (.bit true)),
    (.alice, mkSM 4 0 (by omega) .stop (.digit ⟨0, by omega⟩)) ]

/-- **`[BEGY-E4a/b]` Certified Counterexamples and Repairs:**
1. Non-nested `C = 4` trace: repaired `parseSmallChain` returns `[9, 1]`, while buggy `j_stop - val`
   returns `[9, 2]`;
2. Nested `C = 4` trace: repaired `effectiveAddressSmall` returns `some (6, 5)` and
   `parseSmallChain` returns `[11, 1]`, while buggy `j_stop - val` fails at `9 - 2 = 7`;
3. Feedback-gated rollback: on corrupted frame `7` (`offset = 6 > 4`), repaired `smallPartyStateAux`
   keeps `pendingStack = []` whereas ungated `smallPartyStepUngated` leaks orphan `.stop` frames. -/
theorem begy_e4_counterexamples_and_repairs :
    parseSmallChain .alice traceE4a 9 = [9, 1] ∧
    parseSmallFromBuggy .alice traceE4a 9 = [9, 2] ∧
    effectiveAddressSmall .alice traceE4aNested 10 = some (6, 5) ∧
    parseSmallChain .alice traceE4aNested 11 = [11, 1] ∧
    parseSmallFromBuggy .alice traceE4aNested 11 = [11] ∧
    (smallPartyStateAux le_rfl dummyBinProto .alice
      (dummyBinProto.aliceBit ()) traceE4b 7).pendingStack = [] ∧
    (smallPartyStateAuxUngated le_rfl dummyBinProto .alice
      (dummyBinProto.aliceBit ()) traceE4b 7).pendingStack ≠ [] := by
  have hd12 : fromDigitsBase 4 [⟨1, by omega⟩, ⟨2, by omega⟩] = 6 := by decide
  have hd02 : fromDigitsBase 4 [⟨0, by omega⟩, ⟨2, by omega⟩] = 2 := by decide
  have hd11 : fromDigitsBase 4 [⟨1, by omega⟩, ⟨1, by omega⟩] = 5 := by decide
  have hc1 : parseSmallChain .alice traceE4a 9 = [9, 1] := by
    have hp : prevSamePartyS traceE4a .alice 9 = 9 := by decide
    dsimp only [parseSmallChain]
    rw [hp, parseSmallFrom]
    simp [traceE4a, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd]
    rw [resolveStdTarget]
    simp [traceE4a, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd, effectiveAddressSmall]
    rw [effLoop]
    simp [traceE4a, mkSM, speakerAtS?, msgAtS?, List.filterMap, fromDigitsBase]
    rw [resolveStdTarget]
    simp [traceE4a, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd]
    rw [parseSmallFrom]
    simp [traceE4a, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd]
  have hc2 : parseSmallFromBuggy .alice traceE4a 9 = [9, 2] := by
    rw [parseSmallFromBuggy]
    simp [traceE4a, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd]
    rw [effLoopBuggy]
    simp [traceE4a, mkSM, speakerAtS?, msgAtS?, List.filterMap, fromDigitsBase]
    rw [parseSmallFromBuggy]
    simp [traceE4a, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd]
  have hc3 : effectiveAddressSmall .alice traceE4aNested 10 = some (6, 5) := by
    dsimp only [effectiveAddressSmall]
    simp [traceE4aNested, mkSM, speakerAtS?, msgAtS?]
    rw [effLoop]
    simp [traceE4aNested, mkSM, speakerAtS?, msgAtS?]
    rw [effLoop]
    simp [traceE4aNested, mkSM, speakerAtS?, msgAtS?, List.filterMap, fromDigitsBase]
    rw [effLoop]
    simp [traceE4aNested, mkSM, speakerAtS?, msgAtS?, List.filterMap, fromDigitsBase]
  have hc4 : parseSmallChain .alice traceE4aNested 11 = [11, 1] := by
    have hp : prevSamePartyS traceE4aNested .alice 11 = 11 := by decide
    have hsp11 : speakerAtS? traceE4aNested 11 = some .alice := rfl
    have hm11 : msgAtS? traceE4aNested 11 =
        some (mkSM 4 1 (by omega) .std (.bit false)) := rfl
    have hsp10 : speakerAtS? traceE4aNested 10 = some .alice := rfl
    have hm10 : msgAtS? traceE4aNested 10 =
        some (mkSM 4 1 (by omega) .stop (.digit ⟨1, by omega⟩)) := rfl
    have hsp1 : speakerAtS? traceE4aNested 1 = some .alice := rfl
    have hm1 : msgAtS? traceE4aNested 1 =
        some (mkSM 4 0 (by omega) .std (.bit false)) := rfl
    have hlen : traceE4aNested.length = 11 := rfl
    have hres10 : resolveStdTarget .alice traceE4aNested 10 = .good 1 := by
      rw [resolveStdTarget]
      simp only [hlen, hsp10, hm10, mkSM, SmallMsg.isValidStd]
      rw [hc3]
      simp only [↓reduceDIte, ↓reduceIte]
      rw [resolveStdTarget]
      simp [hlen, hsp1, hm1, mkSM, SmallMsg.isValidStd]
    dsimp only [parseSmallChain]
    rw [hp, parseSmallFrom]
    simp only [hlen, hsp11, hm11, mkSM, SmallMsg.isValidStd, Fin.val_mk, ↓reduceDIte, ↓reduceIte]
    cases hres : resolveStdTarget .alice traceE4aNested 10 <;> rw [hres] at hres10 <;>
      cases hres10
    dsimp only
    rw [parseSmallFrom]
    simp [hlen, hsp1, hm1, mkSM, SmallMsg.isValidStd]
  have hc5 : parseSmallFromBuggy .alice traceE4aNested 11 = [11] := by
    rw [parseSmallFromBuggy]
    simp [traceE4aNested, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd]
    rw [effLoopBuggy]
    simp [traceE4aNested, mkSM, speakerAtS?, msgAtS?, fromDigitsBase]
    rw [effLoopBuggy]
    simp [traceE4aNested, mkSM, speakerAtS?, msgAtS?, List.filterMap, fromDigitsBase]
    rw [effLoopBuggy]
    simp [traceE4aNested, mkSM, speakerAtS?, msgAtS?]
  have hst0 : (smallPartyStateAux le_rfl dummyBinProto .alice
      (dummyBinProto.aliceBit ()) traceE4b 1) =
      { stdUnc := fun r => r == 1, lastStd := 1, lastUnc := 1, pendingStack := [], uncEnc := 0 } := by
    dsimp only [smallPartyStateAux, smallPartyStep, alg4PartyExpected, parseSmallChain,
      prevSamePartyS, tempTranscriptSmallOf, gUnion, resolvesToLastStd]
    simp [traceE4b, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd, SmallPartyState.init,
      dummyBinProto, BinAltProto.turn, BinAltProto.speakerAt, Party.other]
    funext r; by_cases hr : r = 1 <;> simp [hr]
  have hst0u : (smallPartyStateAuxUngated le_rfl dummyBinProto .alice
      (dummyBinProto.aliceBit ()) traceE4b 1) =
      { stdUnc := fun r => r == 1, lastStd := 1, lastUnc := 1, pendingStack := [], uncEnc := 0 } := by
    dsimp only [smallPartyStateAuxUngated, smallPartyStepUngated, alg4PartyExpected, parseSmallChain,
      prevSamePartyS, tempTranscriptSmallOf, gUnion, resolvesToLastStd]
    simp [traceE4b, mkSM, speakerAtS?, msgAtS?, SmallMsg.isValidStd, SmallPartyState.init,
      dummyBinProto, BinAltProto.turn, BinAltProto.speakerAt, Party.other]
    funext r; by_cases hr : r = 1 <;> simp [hr]
  have hbob_step : ∀ k, 1 ≤ k → k ≤ 5 →
      ∀ st : SmallPartyState 4,
        smallPartyStep le_rfl dummyBinProto .alice (dummyBinProto.aliceBit ()) traceE4b st k = st ∧
        smallPartyStepUngated le_rfl dummyBinProto .alice (dummyBinProto.aliceBit ())
          traceE4b st k = st := by
    intro k hk1 hk5 st
    have hsp : speakerAtS? traceE4b (k + 1) = some .bob := by
      dsimp only [speakerAtS?, traceE4b]
      have hk_bd : 0 < k + 1 ∧ k + 1 ≤ 7 := ⟨Nat.succ_pos _, by omega⟩
      simp only [List.length_cons, List.length_nil, hk_bd, ↓reduceDIte]
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl <;>
        rfl
    have hm : msgAtS? traceE4b (k + 1) = some (traceE4b[k]'(by dsimp [traceE4b]; omega)).2 := by
      dsimp only [msgAtS?]
      have hk_bd : 0 < k + 1 ∧ k + 1 ≤ traceE4b.length := ⟨Nat.succ_pos _, by dsimp [traceE4b]; omega⟩
      simp [hk_bd]
    dsimp only [smallPartyStep, smallPartyStepUngated]
    rw [hsp, hm]
    simp
  have hst6 : smallPartyStateAux le_rfl dummyBinProto .alice (dummyBinProto.aliceBit ()) traceE4b 6 =
      smallPartyStateAux le_rfl dummyBinProto .alice (dummyBinProto.aliceBit ()) traceE4b 1 := by
    rw [smallPartyStateAux, (hbob_step 5 (by omega) (by omega) _).1,
      smallPartyStateAux, (hbob_step 4 (by omega) (by omega) _).1,
      smallPartyStateAux, (hbob_step 3 (by omega) (by omega) _).1,
      smallPartyStateAux, (hbob_step 2 (by omega) (by omega) _).1,
      smallPartyStateAux, (hbob_step 1 (by omega) (by omega) _).1]
  have hst6u : smallPartyStateAuxUngated le_rfl dummyBinProto .alice
      (dummyBinProto.aliceBit ()) traceE4b 6 =
      smallPartyStateAuxUngated le_rfl dummyBinProto .alice
        (dummyBinProto.aliceBit ()) traceE4b 1 := by
    rw [smallPartyStateAuxUngated, (hbob_step 5 (by omega) (by omega) _).2,
      smallPartyStateAuxUngated, (hbob_step 4 (by omega) (by omega) _).2,
      smallPartyStateAuxUngated, (hbob_step 3 (by omega) (by omega) _).2,
      smallPartyStateAuxUngated, (hbob_step 2 (by omega) (by omega) _).2,
      smallPartyStateAuxUngated, (hbob_step 1 (by omega) (by omega) _).2]
  have hd6 : digitsBasePos 4 (by omega) 6 = [⟨1, by omega⟩, ⟨2, by omega⟩] := by
    rw [digitsBasePos, show (6 : Nat) / 4 = 1 from rfl, digitsBasePos,
      show (1 : Nat) / 4 = 0 from rfl, digitsBasePos]; rfl
  have hc6 : (smallPartyStateAux le_rfl dummyBinProto .alice
      (dummyBinProto.aliceBit ()) traceE4b 7).pendingStack = [] := by
    rw [smallPartyStateAux, hst6, hst0]
    dsimp only [smallPartyStep, alg4PartyExpected, encodeOffset, resolvesToLastStd]
    simp [traceE4b, speakerAtS?, msgAtS?, hd6, framesFromDigits_eq_cons_tail, tailFramesFromDigits,
      SmallMsg.isValidStd, mkSM]
  have hc7 : (smallPartyStateAuxUngated le_rfl dummyBinProto .alice
      (dummyBinProto.aliceBit ()) traceE4b 7).pendingStack ≠ [] := by
    rw [smallPartyStateAuxUngated, hst6u, hst0u]
    dsimp only [smallPartyStepUngated, alg4PartyExpected, encodeOffset, resolvesToLastStd]
    simp [traceE4b, speakerAtS?, msgAtS?, hd6, framesFromDigits_eq_cons_tail, tailFramesFromDigits,
      SmallMsg.isValidStd, mkSM]
  exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩

/-- Local `bestPrefixIndex` over `SmallEntry C` histories using `parseSmallChain`. -/
def bestPrefixIndexS {C : Nat} (who : Party) (hist : List (SmallEntry C)) : Nat :=
  (List.range (hist.length + 1)).foldl
    (fun best i =>
      if (parseSmallChain who hist best).length < (parseSmallChain who hist i).length then i
      else best)
    0

/-- `bestPrefixIndexS` matches `bestPrefixIndex` via `smallToLarge`. -/
theorem bestPrefixIndexS_eq_bestPrefixIndex {C : Nat} (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) (who : Party) :
    bestPrefixIndexS who hist = bestPrefixIndex who (smallToLarge n hist hn) := by
  dsimp only [bestPrefixIndexS, bestPrefixIndex]
  rw [smallToLarge_length]
  congr 1
  ext best i
  simp only [parseSmallChain_eq_parseChain_smallToLarge n hist hn who]

/-- Local BEGY '19 `Algorithm 3–4` decoding rule over `SmallEntry C` histories. -/
def sharedDecodeSmall {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (x : X) (y : Y) (hist : List (SmallEntry C)) : Out × Out :=
  let j := bestPrefixIndexS .alice hist
  let jp := bestPrefixIndexS .bob hist
  let stA := smallPartyStateAux hC π₀ .alice (π₀.aliceBit x) hist hist.length
  let stB := smallPartyStateAux hC π₀ .bob (π₀.bobBit y) hist hist.length
  let gA_Alice : Nat → Bool := fun r => decide (r ≤ j) && stA.stdUnc r
  let gB_Alice : Nat → Bool := fun r => decide (r ∈ parseSmallChain .bob hist jp)
  let gA_Bob : Nat → Bool := fun r => decide (r ∈ parseSmallChain .alice hist j)
  let gB_Bob : Nat → Bool := fun r => decide (r ≤ jp) && stB.stdUnc r
  let tA := tempTranscriptSmallOf hist (gUnion gA_Alice gB_Alice) hist.length
  let tB := tempTranscriptSmallOf hist (gUnion gA_Bob gB_Bob) hist.length
  (π₀.decode (tA.take π₀.len), π₀.decode (tB.take π₀.len))

/-- `sharedDecodeSmall` produces the exact same output pair as `sharedDecode`. -/
theorem sharedDecodeSmall_eq_sharedDecode {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (x : X) (y : Y) (n : Nat) (hist : List (SmallEntry C))
    (hn : hist.length ≤ n) :
    sharedDecodeSmall hC π₀ x y hist = sharedDecode π₀ x y (smallToLarge n hist hn) := by
  dsimp only [sharedDecodeSmall, sharedDecode]
  rw [bestPrefixIndexS_eq_bestPrefixIndex n hist hn .alice,
    bestPrefixIndexS_eq_bestPrefixIndex n hist hn .bob]
  have hstA := smallPartyStateAux_eq_partyTraceAux hC π₀ .alice (π₀.aliceBit x) n hist hn
    hist.length le_rfl
  have hstB := smallPartyStateAux_eq_partyTraceAux hC π₀ .bob (π₀.bobBit y) n hist hn
    hist.length le_rfl
  have hL : (smallToLarge n hist hn).length = hist.length := smallToLarge_length n hist hn
  have htA : tempTranscriptSmallOf hist (gUnion
        (fun r => decide (r ≤ bestPrefixIndex .alice (smallToLarge n hist hn)) &&
          (smallPartyStateAux hC π₀ .alice (π₀.aliceBit x) hist hist.length).stdUnc r)
        (fun r => decide (r ∈ parseSmallChain .bob hist
          (bestPrefixIndex .bob (smallToLarge n hist hn))))) hist.length =
      tempTranscriptOf (smallToLarge n hist hn) (gUnion
        (fun r => decide (r ≤ bestPrefixIndex .alice (smallToLarge n hist hn)) &&
          isUncorruptedAlice π₀ x (smallToLarge n hist hn) r)
        (fun r => decide (r ∈ parseChain .bob (smallToLarge n hist hn)
          (bestPrefixIndex .bob (smallToLarge n hist hn)))))
        (smallToLarge n hist hn).length := by
    rw [hL, tempTranscriptSmallOf_eq_tempTranscriptOf n hist hn _ hist.length le_rfl]
    apply tempTranscriptOf_congr
    intro r _ _
    dsimp only [gUnion, isUncorruptedAlice, alg1AliceTraceAux]
    rw [hstA.1 r, parseSmallChain_eq_parseChain_smallToLarge, hL]
  have htB : tempTranscriptSmallOf hist (gUnion
        (fun r => decide (r ∈ parseSmallChain .alice hist
          (bestPrefixIndex .alice (smallToLarge n hist hn))))
        (fun r => decide (r ≤ bestPrefixIndex .bob (smallToLarge n hist hn)) &&
          (smallPartyStateAux hC π₀ .bob (π₀.bobBit y) hist hist.length).stdUnc r))
        hist.length =
      tempTranscriptOf (smallToLarge n hist hn) (gUnion
        (fun r => decide (r ∈ parseChain .alice (smallToLarge n hist hn)
          (bestPrefixIndex .alice (smallToLarge n hist hn))))
        (fun r => decide (r ≤ bestPrefixIndex .bob (smallToLarge n hist hn)) &&
          isUncorruptedBob π₀ y (smallToLarge n hist hn) r))
        (smallToLarge n hist hn).length := by
    rw [hL, tempTranscriptSmallOf_eq_tempTranscriptOf n hist hn _ hist.length le_rfl]
    apply tempTranscriptOf_congr
    intro r _ _
    dsimp only [gUnion, isUncorruptedBob, alg1BobTraceAux]
    rw [hstB.1 r, parseSmallChain_eq_parseChain_smallToLarge, hL]
  rw [htA, htB]

/-- Repaired speaker schedule `Next'` over `SmallEntry C` histories. -/
def alg34RepNext {C : Nat} (m : Nat) (hist : List (SmallEntry C)) : Party :=
  alg1RepNext m (smallToLarge hist.length hist le_rfl)

/-- Expected transmission of `who` in repaired `Algorithm 3–4` after `hist`. -/
def alg34PartySend {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (who : Party) (ownNext : List Bool → Bool) (hist : List (SmallEntry C)) : SmallMsg C :=
  let st := smallPartyStateAux hC π₀ who ownNext hist hist.length
  (alg4PartyExpected hC π₀ who ownNext hist st hist.length).1

/-- Inductive `FeedbackProto` tree of repaired `Algorithm 3–4` (`Σ = SmallMsg C`). -/
def alg34ToFeedbackProtoAux {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (m : Nat) :
    Nat → List (SmallEntry C) → FeedbackProto X Y (SmallMsg C) (List (SmallEntry C))
  | 0, hist => .leaf hist
  | rem + 1, hist =>
      match alg34RepNext m hist with
      | .alice =>
          .alice (fun x => alg34PartySend hC π₀ .alice (π₀.aliceBit x) hist)
            (fun σ => alg34ToFeedbackProtoAux hC π₀ m rem (hist ++ [(.alice, σ)]))
      | .bob =>
          .bob (fun y => alg34PartySend hC π₀ .bob (π₀.bobBit y) hist)
            (fun σ => alg34ToFeedbackProtoAux hC π₀ m rem (hist ++ [(.bob, σ)]))

/-- Compiled `FeedbackProto` for constant-alphabet `Algorithm 3–4` (`n = 5 * m` rounds). -/
def alg34ToFeedbackProto {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (m : Nat) : FeedbackProto X Y (SmallMsg C) (List (SmallEntry C)) :=
  alg34ToFeedbackProtoAux hC π₀ m (5 * m) []

/-- Depth of `alg34ToFeedbackProtoAux` equals its remaining round counter `rem`. -/
theorem alg34ToFeedbackProtoAux_depth {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (m : Nat) :
    ∀ rem (hist : List (SmallEntry C)),
      (alg34ToFeedbackProtoAux hC π₀ m rem hist).depth = rem
  | 0, _ => rfl
  | rem + 1, hist => by
      dsimp only [alg34ToFeedbackProtoAux]
      cases alg34RepNext m hist
      · dsimp only [FeedbackProto.depth]
        have hsup : Finset.univ.sup (fun σ : SmallMsg C =>
            (alg34ToFeedbackProtoAux hC π₀ m rem (hist ++ [(.alice, σ)])).depth) = rem := by
          have hcon : (fun σ : SmallMsg C =>
              (alg34ToFeedbackProtoAux hC π₀ m rem (hist ++ [(.alice, σ)])).depth) =
              fun _ => rem := funext fun _ => alg34ToFeedbackProtoAux_depth hC π₀ m rem _
          rw [hcon]
          exact Finset.sup_const ⟨⟨⟨0, Nat.zero_lt_succ C⟩, .std, .empty⟩, Finset.mem_univ _⟩ rem
        rw [hsup]
      · dsimp only [FeedbackProto.depth]
        have hsup : Finset.univ.sup (fun σ : SmallMsg C =>
            (alg34ToFeedbackProtoAux hC π₀ m rem (hist ++ [(.bob, σ)])).depth) = rem := by
          have hcon : (fun σ : SmallMsg C =>
              (alg34ToFeedbackProtoAux hC π₀ m rem (hist ++ [(.bob, σ)])).depth) =
              fun _ => rem := funext fun _ => alg34ToFeedbackProtoAux_depth hC π₀ m rem _
          rw [hcon]
          exact Finset.sup_const ⟨⟨⟨0, Nat.zero_lt_succ C⟩, .std, .empty⟩, Finset.mem_univ _⟩ rem
        rw [hsup]

/-- Exact depth `(alg34ToFeedbackProto hC π₀ m).depth = 5 * m`. -/
theorem alg34ToFeedbackProto_depth {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (m : Nat) :
    (alg34ToFeedbackProto hC π₀ m).depth = 5 * m :=
  alg34ToFeedbackProtoAux_depth hC π₀ m (5 * m) []

private theorem alg1RepNext_eq_of_prefix {n₁ n₂ : Nat} (m : Nat)
    (h₁ : List (Alg1Entry n₁)) (h₂ : List (Alg1Entry n₂))
    (hlen : h₁.length = h₂.length)
    (hch : ∀ who r, r ≤ h₁.length → parseChain who h₁ r = parseChain who h₂ r) :
    alg1RepNext m h₁ = alg1RepNext m h₂ := by
  dsimp only [alg1RepNext]
  suffices ∀ d j sA sB pEx, h₁.length + 2 - j ≤ d →
      nextStepRepAux m h₁ j sA sB pEx = nextStepRepAux m h₂ j sA sB pEx by
    exact congrArg Prod.fst (this (h₁.length + 2) 1 0 0 none (by omega))
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro j sA sB pEx hbd
      rw [nextStepRepAux, nextStepRepAux]
      have hlen' : h₁.length + 1 = h₂.length + 1 := by omega
      by_cases hi1 : h₁.length + 1 ≤ j
      · have hi2 : h₂.length + 1 ≤ j := by omega
        simp only [hi1, hi2, ↓reduceDIte]
      · have hi2 : ¬ h₂.length + 1 ≤ j := by omega
        simp only [hi1, hi2, ↓reduceDIte]
        by_cases hj1 : h₁.length + 1 = j + 1
        · have hj2 : h₂.length + 1 = j + 1 := by omega
          simp only [hj1, hj2, ↓reduceDIte]
        · have hj2 : ¬ h₂.length + 1 = j + 1 := by omega
          simp only [hj1, hj2, ↓reduceDIte]
          have hjb : j + 1 ≤ h₁.length := by omega
          have hjm : j - 1 ≤ h₁.length := by omega
          rw [hch .bob (j + 1) hjb, hch .alice (j + 1) hjb,
            hch .bob (j - 1) hjm, hch .alice (j - 1) hjm, hlen']
          by_cases ha : (decide ((parseChain .alice h₂ (j + 1)).length ≤ m) ||
              (pEx == some .alice && decide ((parseChain .alice h₂ (j - 1)).length ≤ m))) = true
          · by_cases hb : (decide ((parseChain .bob h₂ (j + 1)).length ≤ m) ||
                (pEx == some .bob && decide ((parseChain .bob h₂ (j - 1)).length ≤ m))) = true
            · simp only [ha, hb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact ih (d - 1) (by omega) (j + 2) _ _ none (by omega)
            · have hbF : (decide ((parseChain .bob h₂ (j + 1)).length ≤ m) ||
                  (pEx == some .bob && decide ((parseChain .bob h₂ (j - 1)).length ≤ m))) =
                  false := Bool.eq_false_of_not_eq_true hb
              simp only [ha, hbF, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hij : h₂.length + 1 = j + 2
              · simp [hij]
              · simp only [hij, ↓reduceIte]
                exact ih (d - 1) (by omega) (j + 3) _ _ (some .bob) (by omega)
          · have haF : (decide ((parseChain .alice h₂ (j + 1)).length ≤ m) ||
                (pEx == some .alice && decide ((parseChain .alice h₂ (j - 1)).length ≤ m))) =
                false := Bool.eq_false_of_not_eq_true ha
            by_cases hb : (decide ((parseChain .bob h₂ (j + 1)).length ≤ m) ||
                (pEx == some .bob && decide ((parseChain .bob h₂ (j - 1)).length ≤ m))) = true
            · simp only [haF, hb, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
              by_cases hij : h₂.length + 1 = j + 2
              · simp [hij]
              · simp only [hij, ↓reduceIte]
                exact ih (d - 1) (by omega) (j + 3) _ _ (some .alice) (by omega)
            · have hbF : (decide ((parseChain .bob h₂ (j + 1)).length ≤ m) ||
                  (pEx == some .bob && decide ((parseChain .bob h₂ (j - 1)).length ≤ m))) =
                  false := Bool.eq_false_of_not_eq_true hb
              simp only [haF, hbF, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact ih (d - 1) (by omega) (j + 2) _ _ none (by omega)

private theorem smallToLarge_take_prefix_equiv {C : Nat} (n : Nat) (hist ext : List (SmallEntry C))
    (hno : (hist ++ ext).length ≤ n) :
    let L1 := smallToLarge hist.length hist le_rfl
    let L2 := (smallToLarge n (hist ++ ext) hno).take hist.length
    L1.length = L2.length ∧
    (∀ r, r ≤ L1.length → speakerAt? L1 r = speakerAt? L2 r) ∧
    (∀ who r, r ≤ L1.length → parseChain who L1 r = parseChain who L2 r) := by
  dsimp only
  have hL1 : (smallToLarge hist.length hist le_rfl).length = hist.length :=
    smallToLarge_length _ _ _
  have hL2 : ((smallToLarge n (hist ++ ext) hno).take hist.length).length = hist.length := by
    rw [List.length_take, smallToLarge_length, List.length_append]
    omega
  refine ⟨by omega, fun r hr => ?_, fun who r hr => ?_⟩
  · have hr' : r ≤ hist.length := by omega
    rw [speakerAt?_take _ _ _ hr', speakerAt_smallToLarge, speakerAt_smallToLarge,
      speakerAtS?_append_left hist ext r hr']
  · have hr' : r ≤ hist.length := by omega
    rw [← parseSmallChain_eq_parseChain_smallToLarge, ← parseSmallChain_append_left hist ext who r hr']
    rw [parseSmallChain_eq_parseChain_smallToLarge n (hist ++ ext) hno who r]
    have htake : parseChain who ((smallToLarge n (hist ++ ext) hno).take hist.length) r =
        parseChain who (smallToLarge n (hist ++ ext) hno) r := by
      dsimp only [parseChain]
      have hsp_tk : prevSameParty ((smallToLarge n (hist ++ ext) hno).take hist.length) who r =
          prevSameParty (smallToLarge n (hist ++ ext) hno) who r := by
        clear hr
        induction r with
        | zero => rfl
        | succ r' ihr =>
            dsimp only [prevSameParty]
            rw [speakerAt?_take _ _ _ (by omega), ihr (by omega)]
      rw [hsp_tk]
      suffices ∀ c, c ≤ hist.length →
          parseFrom who ((smallToLarge n (hist ++ ext) hno).take hist.length) c =
            parseFrom who (smallToLarge n (hist ++ ext) hno) c from
        this _ (le_trans (prevSameParty_lt _ _ _) hr')
      intro c0
      induction c0 using Nat.strongRecOn with
      | ind c ih =>
          intro hcl
          rw [parseFrom, parseFrom]
          by_cases hc : 0 < c ∧ c ≤ hist.length
          · have hc1 : 0 < c ∧ c ≤ ((smallToLarge n (hist ++ ext) hno).take hist.length).length :=
              ⟨hc.1, by omega⟩
            have hc2 : 0 < c ∧ c ≤ (smallToLarge n (hist ++ ext) hno).length :=
              ⟨hc.1, by rw [smallToLarge_length, List.length_append]; omega⟩
            simp only [hc1, hc2, ↓reduceIte, speakerAt?_take _ _ _ hc.2, msgAt?_take _ _ _ hc.2]
            cases speakerAt? (smallToLarge n (hist ++ ext) hno) c <;>
              cases msgAt? (smallToLarge n (hist ++ ext) hno) c <;> try rfl
            rename_i sp m
            dsimp only
            split_ifs with hsp
            · cases m with
              | erased => rfl
              | valid link _ =>
                  dsimp only
                  split_ifs with hlt
                  · exact congrArg (c :: ·) (ih link.val hlt (by omega))
                  · rfl
            · rfl
            · rfl
          · have hnc1 : ¬ (0 < c ∧ c ≤ ((smallToLarge n (hist ++ ext) hno).take hist.length).length) := by
              intro hbad; exact hc ⟨hbad.1, by omega⟩
            have hnc2 : ¬ (0 < c ∧ c ≤ (smallToLarge n (hist ++ ext) hno).length) := by
              intro hbad; exact hc ⟨hbad.1, hcl⟩
            simp only [hnc1, hnc2, ↓reduceIte]
    rw [htake, ← parseSmallChain_eq_parseChain_smallToLarge]

private theorem smallPartyStateAux_uncEnc_mono {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (who : Party) (ownNext : List Bool → Bool)
    (hist : List (SmallEntry C)) :
    ∀ a b : Nat, a ≤ b →
      (smallPartyStateAux hC π₀ who ownNext hist a).uncEnc ≤
        (smallPartyStateAux hC π₀ who ownNext hist b).uncEnc := by
  intro a b hab
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact le_rfl
  | succ k ih =>
      by_cases hak : a = k + 1
      · subst hak; exact le_rfl
      · have hstep : (smallPartyStateAux hC π₀ who ownNext hist k).uncEnc ≤
            (smallPartyStateAux hC π₀ who ownNext hist (k + 1)).uncEnc := by
          dsimp only [smallPartyStateAux, smallPartyStep]
          cases speakerAtS? hist (k + 1) <;> cases msgAtS? hist (k + 1) <;> try exact le_rfl
          dsimp only
          split_ifs <;> simp
        exact le_trans (ih (by omega)) hstep

private theorem alg34ToFeedbackProtoAux_length {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (m : Nat) (E : NoisePattern (SmallMsg C)) (x : X) (y : Y) :
    ∀ rem (hist : List (SmallEntry C)),
      hist.length + rem = 5 * m →
      ∃ suf : List (SmallEntry C),
        ((alg34ToFeedbackProtoAux hC π₀ m rem hist).execFrom E x y (hist.map Prod.snd)).1 =
          hist ++ suf ∧
        suf.length = rem
  | 0, hist, _ => ⟨[], by simp [alg34ToFeedbackProtoAux, FeedbackProto.execFrom], rfl⟩
  | rem + 1, hist, hlen => by
      dsimp only [alg34ToFeedbackProtoAux]
      cases hnx : alg34RepNext m hist
      · dsimp only [FeedbackProto.execFrom]
        let sent := alg34PartySend hC π₀ .alice (π₀.aliceBit x) hist
        cases he : E (hist.map Prod.snd) with
        | none =>
            rcases alg34ToFeedbackProtoAux_length hC π₀ m E x y rem
                (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.alice, sent)])
                (by simp; omega) with ⟨suf, hsuf, hslen⟩
            simp only [List.map_append, List.map_cons, List.map_nil] at hsuf
            exact ⟨(BEGY19BlockchainFeedbackCodingCore.Party.alice, sent) :: suf,
              by simpa [List.append_assoc] using hsuf, by simp [hslen]⟩
        | some σ' =>
            rcases alg34ToFeedbackProtoAux_length hC π₀ m E x y rem
                (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.alice, σ')])
                (by simp; omega) with ⟨suf, hsuf, hslen⟩
            simp only [List.map_append, List.map_cons, List.map_nil] at hsuf
            exact ⟨(BEGY19BlockchainFeedbackCodingCore.Party.alice, σ') :: suf,
              by simpa [List.append_assoc] using hsuf, by simp [hslen]⟩
      · dsimp only [FeedbackProto.execFrom]
        let sent := alg34PartySend hC π₀ .bob (π₀.bobBit y) hist
        cases he : E (hist.map Prod.snd) with
        | none =>
            rcases alg34ToFeedbackProtoAux_length hC π₀ m E x y rem
                (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.bob, sent)])
                (by simp; omega) with ⟨suf, hsuf, hslen⟩
            simp only [List.map_append, List.map_cons, List.map_nil] at hsuf
            exact ⟨(BEGY19BlockchainFeedbackCodingCore.Party.bob, sent) :: suf,
              by simpa [List.append_assoc] using hsuf, by simp [hslen]⟩
        | some σ' =>
            rcases alg34ToFeedbackProtoAux_length hC π₀ m E x y rem
                (hist ++ [(BEGY19BlockchainFeedbackCodingCore.Party.bob, σ')])
                (by simp; omega) with ⟨suf, hsuf, hslen⟩
            simp only [List.map_append, List.map_cons, List.map_nil] at hsuf
            exact ⟨(BEGY19BlockchainFeedbackCodingCore.Party.bob, σ') :: suf,
              by simpa [List.append_assoc] using hsuf, by simp [hslen]⟩

private theorem alg34ToFeedbackProtoAux_exec_spec {C : Nat} (hC : 4 ≤ C) {X Y Out : Type}
    (π₀ : BinAltProto X Y Out) (m : Nat) (E : NoisePattern (SmallMsg C)) (x : X) (y : Y) :
    ∀ rem (hist : List (SmallEntry C)), hist.length + rem = 5 * m →
      ∀ (out : List (SmallEntry C)) (hno : out.length ≤ 5 * m),
      out = ((alg34ToFeedbackProtoAux hC π₀ m rem hist).execFrom E x y (hist.map Prod.snd)).1 →
      let res := (alg34ToFeedbackProtoAux hC π₀ m rem hist).execFrom E x y (hist.map Prod.snd)
      out.length = 5 * m ∧
      (∀ k, hist.length ≤ k → k < 5 * m →
        speakerAt? (smallToLarge (5 * m) out hno) (k + 1) =
          some (alg1RepNext m ((smallToLarge (5 * m) out hno).take k))) ∧
      (∀ who ownNext,
        (who = .alice → ownNext = π₀.aliceBit x) →
        (who = .bob → ownNext = π₀.bobBit y) →
        countPredBetween (corOf π₀ x y (smallToLarge (5 * m) out hno) who) hist.length (5 * m) ≤
          (if who = .alice then res.2.2.1 else res.2.2.2) +
            ((smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
              (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc)) := by
  intro rem
  induction rem with
  | zero =>
      intro hist hlen out hno hout
      rw [alg34ToFeedbackProtoAux, FeedbackProto.execFrom] at hout
      have hl : hist.length = 5 * m := by omega
      have hlen_out : out.length = 5 * m := by rw [hout]; exact hl
      refine ⟨hlen_out, fun k hk1 hk2 => by omega, fun who ownNext _ _ => ?_⟩
      simp [countPredBetween, hl]
  | succ rem ih =>
      intro hist hlen out hno hout
      have hbetween_step : ∀ (P : Nat → Bool) (a b : Nat), a < b →
          countPredBetween P a b = (if P (a + 1) then 1 else 0) + countPredBetween P (a + 1) b := by
        intro P a b hab
        have h1 := countPredUp_eq_add_between P (by omega : a ≤ b)
        have h2 := countPredUp_eq_add_between P (by omega : a + 1 ≤ b)
        dsimp only [countPredUp] at h2
        omega
      have hstep_lemma : ∀ (who_nx : Party) (σ : SmallMsg C),
          alg34RepNext m hist = who_nx →
          out = ((alg34ToFeedbackProtoAux hC π₀ m rem (hist ++ [(who_nx, σ)])).execFrom E x y
            ((hist ++ [(who_nx, σ)]).map Prod.snd)).1 →
          let res1 := (alg34ToFeedbackProtoAux hC π₀ m rem (hist ++ [(who_nx, σ)])).execFrom
            E x y ((hist ++ [(who_nx, σ)]).map Prod.snd)
          out.length = 5 * m ∧
          (∀ k, hist.length ≤ k → k < 5 * m →
            speakerAt? (smallToLarge (5 * m) out hno) (k + 1) =
              some (alg1RepNext m ((smallToLarge (5 * m) out hno).take k))) ∧
          (∀ who ownNext,
            (who = .alice → ownNext = π₀.aliceBit x) →
            (who = .bob → ownNext = π₀.bobBit y) →
            countPredBetween (corOf π₀ x y (smallToLarge (5 * m) out hno) who)
              hist.length (5 * m) ≤
              (if who = who_nx ∧ σ ≠ alg34PartySend hC π₀ who_nx
                  (if who_nx = .alice then π₀.aliceBit x else π₀.bobBit y) hist
               then 1 else 0) +
              (if who = .alice then res1.2.2.1 else res1.2.2.2) +
              ((smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc)) := by
        intro who_nx σ hnx hout1 res1
        let hist1 := hist ++ [(who_nx, σ)]
        have hl1 : hist1.length + rem = 5 * m := by simp [hist1]; omega
        rcases alg34ToFeedbackProtoAux_length hC π₀ m E x y rem hist1 hl1 with
          ⟨suf1, hsuf1, hslen1⟩
        have ih1 := ih hist1 hl1 out hno hout1
        rcases ih1 with ⟨hout_len1, hfol1, hcor1⟩
        have hlen1 : hist1.length = hist.length + 1 := by simp [hist1]
        have hout_eq : out = hist ++ ((who_nx, σ) :: suf1) := by
          simpa [hist1, List.append_assoc] using hout1.trans hsuf1
        refine ⟨hout_len1, fun k hk1 hk2 => ?_, fun who ownNext hownA hownB => ?_⟩
        · by_cases hkeq : k = hist.length
          · subst hkeq
            have hk_bd : 0 < hist.length + 1 ∧ hist.length + 1 ≤ out.length :=
              ⟨Nat.succ_pos _, by omega⟩
            rw [speakerAt_smallToLarge, speakerAtS?]
            simp only [hk_bd, and_self, ↓reduceDIte]
            have hget : out[hist.length + 1 - 1]'(by omega) = (who_nx, σ) := by
              subst hout_eq
              simp
            rw [hget]
            have heq_rep : alg1RepNext m ((smallToLarge (5 * m) out hno).take hist.length) =
                alg34RepNext m hist := by
              dsimp only [alg34RepNext]
              have hno' : (hist ++ (who_nx, σ) :: suf1).length ≤ 5 * m := by
                rw [← hout_eq]; exact hno
              have hpr := smallToLarge_take_prefix_equiv (5 * m) hist ((who_nx, σ) :: suf1) hno'
              have hsm : smallToLarge (5 * m) out hno =
                  smallToLarge (5 * m) (hist ++ (who_nx, σ) :: suf1) hno' := by
                subst hout_eq; rfl
              rw [hsm]
              exact (alg1RepNext_eq_of_prefix m _ _ hpr.1 hpr.2.2).symm
            rw [heq_rep, hnx]
          · exact hfol1 k (by rw [hlen1]; omega) hk2
        · have hc_sub := hcor1 who ownNext hownA hownB
          dsimp only [hist1] at hc_sub
          simp only [List.length_append, List.length_singleton] at hc_sub
          have hst_app1 : smallPartyStateAux hC π₀ who ownNext (hist ++ [(who_nx, σ)])
                (hist.length + 1) =
              smallPartyStateAux hC π₀ who ownNext out (hist.length + 1) := by
            rw [hout_eq]
            simpa [List.append_assoc, hlen1] using
              (smallPartyStateAux_append_left hC π₀ who ownNext (hist ++ [(who_nx, σ)]) suf1
                (hist ++ [(who_nx, σ)]).length le_rfl).symm
          rw [hst_app1] at hc_sub
          have hbw := hbetween_step (corOf π₀ x y (smallToLarge (5 * m) out hno) who)
            hist.length (5 * m) (by omega)
          have hst_app : smallPartyStateAux hC π₀ who ownNext out hist.length =
              smallPartyStateAux hC π₀ who ownNext hist hist.length := by
            rw [hout_eq]; exact smallPartyStateAux_append_left hC π₀ who ownNext hist _ _ le_rfl
          have hunc_mono1 : (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc ≤
              (smallPartyStateAux hC π₀ who ownNext out (hist.length + 1)).uncEnc := by
            rw [← hst_app]
            exact smallPartyStateAux_uncEnc_mono hC π₀ who ownNext out _ _ (Nat.le_succ _)
          have hunc_mono2 : (smallPartyStateAux hC π₀ who ownNext out (hist.length + 1)).uncEnc ≤
              (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc :=
            smallPartyStateAux_uncEnc_mono hC π₀ who ownNext out _ _ (by omega)
          by_cases hwho : who = who_nx
          · subst hwho
            have hown_nx : ownNext = (if who = .alice then π₀.aliceBit x else π₀.bobBit y) := by
              cases who
              · exact hownA rfl
              · exact hownB rfl
            by_cases hcor_sig : σ = alg34PartySend hC π₀ who ownNext hist
            · have hsp_out : speakerAtS? out (hist.length + 1) = some who := by
                rw [hout_eq, speakerAtS?]
                have hc : 0 < hist.length + 1 ∧
                    hist.length + 1 ≤ (hist ++ (who, σ) :: suf1).length :=
                  ⟨Nat.succ_pos _, by simp⟩
                simp [hc]
              have hmsg_out : msgAtS? out (hist.length + 1) =
                  some (alg4PartyExpected hC π₀ who ownNext out
                    (smallPartyStateAux hC π₀ who ownNext out hist.length) hist.length).1 := by
                have hm1 : msgAtS? out (hist.length + 1) = some σ := by
                  rw [hout_eq, msgAtS?]
                  have hc : 0 < hist.length + 1 ∧
                      hist.length + 1 ≤ (hist ++ (who, σ) :: suf1).length :=
                    ⟨Nat.succ_pos _, by simp⟩
                  simp [hc]
                have hexp_app : alg4PartyExpected hC π₀ who ownNext out
                      (smallPartyStateAux hC π₀ who ownNext out hist.length) hist.length =
                    alg4PartyExpected hC π₀ who ownNext hist
                      (smallPartyStateAux hC π₀ who ownNext hist hist.length) hist.length := by
                  rw [hst_app, hout_eq]
                  dsimp only [alg4PartyExpected]
                  rw [parseSmallChain_append_left hist ((who, σ) :: suf1) who.other hist.length le_rfl,
                    tempTranscriptSmallOf_append_left hist ((who, σ) :: suf1) _ hist.length le_rfl]
                rw [hm1, hexp_app, hcor_sig]
                rfl
              have hacc := alg4PartyExpected_step_accepted hC π₀ who ownNext out hist.length
                (by omega) hsp_out hmsg_out
              by_cases hisEnc : (alg4PartyExpected hC π₀ who ownNext out
                  (smallPartyStateAux hC π₀ who ownNext out hist.length) hist.length).2.2 = true
              · have henc1 := (hacc.1 hisEnc).1
                rw [hst_app] at henc1
                have hle_b : (if corOf π₀ x y (smallToLarge (5 * m) out hno) who
                    (hist.length + 1) then 1 else 0) ≤ 1 := by split_ifs <;> omega
                have hsub_eq :
                    1 + ((smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                      (smallPartyStateAux hC π₀ who ownNext out (hist.length + 1)).uncEnc) ≤
                    (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                      (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc := by
                  have hge : (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc + 1 ≤
                      (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc := by
                    rw [← henc1]; exact hunc_mono2
                  rw [henc1]
                  exact Nat.le_of_eq (by omega)
                rw [hbw]
                dsimp only [res1]
                omega
              · have hisEncF : (alg4PartyExpected hC π₀ who ownNext out
                    (smallPartyStateAux hC π₀ who ownNext out hist.length) hist.length).2.2 =
                    false := Bool.eq_false_of_not_eq_true hisEnc
                have hstd1 := (hacc.2 hisEncF).2
                have htr_eq := (smallPartyStateAux_eq_partyTraceAux hC π₀ who ownNext (5 * m) out
                  hno (hist.length + 1) (by omega)).1 (hist.length + 1)
                have hmon := partyTraceAux_mono π₀ who ownNext (smallToLarge (5 * m) out hno)
                  (5 * m) (hist.length + 1) (hist.length + 1) (by omega) le_rfl
                have hunc_true : (partyTraceAux π₀ who ownNext (smallToLarge (5 * m) out hno)
                    (5 * m)).1 (hist.length + 1) = true := by
                  rw [hmon, ← htr_eq]; exact hstd1
                have hcor_false : corOf π₀ x y (smallToLarge (5 * m) out hno) who
                    (hist.length + 1) = false := by
                  have hsp_L : speakerAt? (smallToLarge (5 * m) out hno) (hist.length + 1) =
                      some who := by rw [speakerAt_smallToLarge]; exact hsp_out
                  have hunc_eq : uncOf π₀ x y (smallToLarge (5 * m) out hno) who
                      (hist.length + 1) = true := by
                    cases who
                    · dsimp only [uncOf, isUncorruptedAlice, alg1AliceTraceAux]
                      simp only [↓reduceIte]
                      rw [← hownA rfl, show (smallToLarge (5 * m) out hno).length = 5 * m by
                        rw [smallToLarge_length]; exact hout_len1]
                      exact hunc_true
                    · dsimp only [uncOf, isUncorruptedBob, alg1BobTraceAux]
                      simp only [reduceCtorEq, ↓reduceIte]
                      rw [← hownB rfl, show (smallToLarge (5 * m) out hno).length = 5 * m by
                        rw [smallToLarge_length]; exact hout_len1]
                      exact hunc_true
                  dsimp only [corOf]
                  rw [hsp_L, hunc_eq]
                  simp
                have hsub_le : (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                    (smallPartyStateAux hC π₀ who ownNext out (hist.length + 1)).uncEnc ≤
                    (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                      (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc :=
                  Nat.sub_le_sub_left hunc_mono1 _
                rw [hbw, hcor_false]
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                dsimp only [res1]
                omega
            · have hne_sig : σ ≠ alg34PartySend hC π₀ who
                  (if who = .alice then π₀.aliceBit x else π₀.bobBit y) hist := by
                rw [← hown_nx]; exact hcor_sig
              have hle_b : (if corOf π₀ x y (smallToLarge (5 * m) out hno) who
                  (hist.length + 1) then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have hsub_le : (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                  (smallPartyStateAux hC π₀ who ownNext out (hist.length + 1)).uncEnc ≤
                  (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                    (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc :=
                Nat.sub_le_sub_left hunc_mono1 _
              have hif1 : (if who = who ∧ σ ≠ alg34PartySend hC π₀ who
                    (if who = .alice then π₀.aliceBit x else π₀.bobBit y) hist
                  then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h => absurd ⟨rfl, hne_sig⟩ h
              rw [hbw, hif1]
              dsimp only [res1]
              omega
          · have hsp_L : speakerAt? (smallToLarge (5 * m) out hno) (hist.length + 1) =
                some who_nx := by
              rw [speakerAt_smallToLarge, hout_eq, speakerAtS?]
              have hc : 0 < hist.length + 1 ∧
                  hist.length + 1 ≤ (hist ++ (who_nx, σ) :: suf1).length :=
                ⟨Nat.succ_pos _, by simp⟩
              simp [hc]
            have hcor_false : corOf π₀ x y (smallToLarge (5 * m) out hno) who
                (hist.length + 1) = false := by
              dsimp only [corOf]
              rw [hsp_L]
              simp [Ne.symm hwho]
            have hsub_le : (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                (smallPartyStateAux hC π₀ who ownNext out (hist.length + 1)).uncEnc ≤
                (smallPartyStateAux hC π₀ who ownNext out (5 * m)).uncEnc -
                  (smallPartyStateAux hC π₀ who ownNext hist hist.length).uncEnc :=
              Nat.sub_le_sub_left hunc_mono1 _
            rw [hbw, hcor_false]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            dsimp only [res1]
            omega
      dsimp only
      dsimp only [alg34ToFeedbackProtoAux] at hout ⊢
      cases hnx : alg34RepNext m hist
      · rw [hnx] at hout
        dsimp only [FeedbackProto.execFrom] at hout ⊢
        let sent := alg34PartySend hC π₀ .alice (π₀.aliceBit x) hist
        cases he : E (hist.map Prod.snd) with
        | none =>
            rw [he] at hout
            have hs := hstep_lemma .alice sent hnx (by simpa [List.map_append] using hout)
            refine ⟨hs.1, hs.2.1, fun who ownNext hA hB => ?_⟩
            have hsub := hs.2.2 who ownNext hA hB
            have hno_l : ¬ (who = .alice ∧ sent ≠ alg34PartySend hC π₀ .alice
                (if BEGY19BlockchainFeedbackCodingCore.Party.alice = .alice then π₀.aliceBit x
                  else π₀.bobBit y) hist) := fun ⟨_, hne⟩ => hne rfl
            simp only [hno_l, ↓reduceIte, Nat.zero_add] at hsub
            simpa [List.map_append, sent] using hsub
        | some σ' =>
            rw [he] at hout
            have hs := hstep_lemma .alice σ' hnx (by simpa [List.map_append] using hout)
            refine ⟨hs.1, hs.2.1, fun who ownNext hA hB => ?_⟩
            have hsub := hs.2.2 who ownNext hA hB
            cases who <;> simpa [List.map_append, sent] using hsub
      · rw [hnx] at hout
        dsimp only [FeedbackProto.execFrom] at hout ⊢
        let sent := alg34PartySend hC π₀ .bob (π₀.bobBit y) hist
        cases he : E (hist.map Prod.snd) with
        | none =>
            rw [he] at hout
            have hs := hstep_lemma .bob sent hnx (by simpa [List.map_append] using hout)
            refine ⟨hs.1, hs.2.1, fun who ownNext hA hB => ?_⟩
            have hsub := hs.2.2 who ownNext hA hB
            have hno_l : ¬ (who = .bob ∧ sent ≠ alg34PartySend hC π₀ .bob
                (if BEGY19BlockchainFeedbackCodingCore.Party.bob = .alice then π₀.aliceBit x
                  else π₀.bobBit y) hist) := fun ⟨_, hne⟩ => hne rfl
            simp only [hno_l, ↓reduceIte, Nat.zero_add] at hsub
            simpa [List.map_append, sent] using hsub
        | some σ' =>
            rw [he] at hout
            have hs := hstep_lemma .bob σ' hnx (by simpa [List.map_append] using hout)
            refine ⟨hs.1, hs.2.1, fun who ownNext hA hB => ?_⟩
            have hsub := hs.2.2 who ownNext hA hB
            cases who <;> simpa [List.map_append, sent] using hsub

/-- **`Theorem 5.3` (`BEGY '19`, Constant-Alphabet Resilience):**
For every `C ≥ 4`, binary alternating protocol `π₀`, and `m ≥ max π₀.len 1`, the compiled
constant-alphabet protocol `alg34ToFeedbackProto hC π₀ m` has alphabet `SmallMsg C` of cardinality
`(C + 1) * 4 * (C + 3)`, exact depth `5 * m`, and solves `sharedDecodeSmall` (`π₀.run x y`)
against every `(cA, cB)`-corruption with `cA + 10 * m / C + max π₀.len 1 ≤ m` and
`cB + 10 * m / C + max π₀.len 1 ≤ m`. -/
theorem begy_theorem_5_3 {C : Nat} (hC : 4 ≤ C) {X Y Out : Type} (π₀ : BinAltProto X Y Out)
    (m : Nat) (hm1 : max π₀.len 1 ≤ m) (cA cB : Nat)
    (hcA : cA + 10 * m / C + max π₀.len 1 ≤ m)
    (hcB : cB + 10 * m / C + max π₀.len 1 ≤ m) :
    Fintype.card (SmallMsg C) = (C + 1) * 4 * (C + 3) ∧
    (alg34ToFeedbackProto hC π₀ m).depth = 5 * m ∧
    (alg34ToFeedbackProto hC π₀ m).SolvesRelDespite
      (fun x y hist => sharedDecodeSmall hC π₀ x y hist = (π₀.run x y, π₀.run x y))
      cA cB := by
  refine ⟨fintype_card_smallMsg C, alg34ToFeedbackProto_depth hC π₀ m,
    FeedbackProto.solvesRelExecDespite_implies_solvesRelDespite fun x y E hA hB => ?_⟩
  let out := ((alg34ToFeedbackProto hC π₀ m).run E x y)
  have hno : out.length ≤ 5 * m := by
    rcases alg34ToFeedbackProtoAux_length hC π₀ m E x y (5 * m) [] (by simp) with
      ⟨suf, hsuf, hslen⟩
    simp only [List.map_nil] at hsuf
    dsimp only [out, FeedbackProto.run, alg34ToFeedbackProto]
    rw [hsuf, List.length_append, hslen]
    simp
  have hsp := alg34ToFeedbackProtoAux_exec_spec hC π₀ m E x y (5 * m) [] (by simp) out hno rfl
  rcases hsp with ⟨hlen, hfol, hcor⟩
  have hfol' : HistFollowsRepNext m (smallToLarge (5 * m) out hno) := by
    intro k hk
    rw [smallToLarge_length, hlen] at hk
    exact hfol k (Nat.zero_le k) hk
  have hcorA := hcor .alice (π₀.aliceBit x) (fun _ => rfl) (fun h => by cases h)
  have hcorB := hcor .bob (π₀.bobBit y) (fun h => by cases h) (fun _ => rfl)
  simp only [List.length_nil, List.map_nil, countPredBetween, countPredUp, Nat.sub_zero,
    ↓reduceIte, reduceCtorEq] at hcorA hcorB
  have h0A : (smallPartyStateAux hC π₀ .alice (π₀.aliceBit x) [] 0).uncEnc = 0 := rfl
  have h0B : (smallPartyStateAux hC π₀ .bob (π₀.bobBit y) [] 0).uncEnc = 0 := rfl
  rw [h0A, Nat.sub_zero] at hcorA
  rw [h0B, Nat.sub_zero] at hcorB
  have hencA := begy_lemma_5_2_uncEnc_bound hC π₀ .alice (π₀.aliceBit x) out
  have hencB := begy_lemma_5_2_uncEnc_bound hC π₀ .bob (π₀.bobBit y) out
  rw [hlen] at hencA hencB
  have h25 : 2 * (5 * m) / C = 10 * m / C := by congr 1; ring
  rw [h25] at hencA hencB
  have hchA : ((alg34ToFeedbackProtoAux hC π₀ m (5 * m) []).execFrom E x y []).2.2.1 ≤ cA := by
    simpa [FeedbackProto.run, FeedbackProto.aliceCorruptions, alg34ToFeedbackProto] using hA
  have hchB : ((alg34ToFeedbackProtoAux hC π₀ m (5 * m) []).execFrom E x y []).2.2.2 ≤ cB := by
    simpa [FeedbackProto.run, FeedbackProto.bobCorruptions, alg34ToFeedbackProto] using hB
  have hcA_eff : countPredUp (corOf π₀ x y (smallToLarge (5 * m) out hno) .alice) (5 * m) ≤
      m - max π₀.len 1 := by omega
  have hcB_eff : countPredUp (corOf π₀ x y (smallToLarge (5 * m) out hno) .bob) (5 * m) ≤
      m - max π₀.len 1 := by omega
  rw [sharedDecodeSmall_eq_sharedDecode hC π₀ x y (5 * m) out hno]
  exact begy_theorem_4_7_eps π₀ x y m (smallToLarge (5 * m) out hno)
    (by rw [smallToLarge_length]; exact hno) (by rw [smallToLarge_length]; exact hlen)
    hfol' hm1 hcA_eff hcB_eff

/-- **`Theorem 5.3` (`ε = a / b` Form, `[BEGY-E2]`):**
With `C = chooseSmallC a b` (`1 ≤ a`, `10 * a ≤ b`), `alg34ToFeedbackProto` achieves full
`(1/5 - 2ε)`-resilience (`cA ≤ (b - 10 * a) * m / b`, `cB ≤ (b - 10 * a) * m / b`) whenever
`max π₀.len 1 ≤ 5 * a * m / b`. -/
theorem begy_theorem_5_3_eps {a b : Nat} (ha : 1 ≤ a) (hab : 10 * a ≤ b)
    {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat)
    (hpm : max π₀.len 1 ≤ 5 * a * m / b) (cA cB : Nat)
    (hcA : cA ≤ (b - 10 * a) * m / b)
    (hcB : cB ≤ (b - 10 * a) * m / b) :
    let C := chooseSmallC a b
    let hC := chooseSmallC_ge_four a b
    Fintype.card (SmallMsg C) = (C + 1) * 4 * (C + 3) ∧
    (alg34ToFeedbackProto hC π₀ m).depth = 5 * m ∧
    (alg34ToFeedbackProto hC π₀ m).SolvesRelDespite
      (fun x y hist => sharedDecodeSmall hC π₀ x y hist = (π₀.run x y, π₀.run x y))
      cA cB := by
  intro C hC
  have hCmul : 4 * b ≤ a * C := chooseSmallC_mul_bound ha
  have h4b : 4 * (b * (10 * m / C)) ≤ 10 * a * m := by
    calc 4 * (b * (10 * m / C))
        = (4 * b) * (10 * m / C) := by ring
      _ ≤ (a * C) * (10 * m / C) := Nat.mul_le_mul_right _ hCmul
      _ = a * (C * (10 * m / C)) := by ring
      _ ≤ a * (10 * m) := Nat.mul_le_mul_left a (Nat.mul_div_le (10 * m) C)
      _ = 10 * a * m := by ring
  have h2n : 10 * a * m = 2 * (5 * a * m) := by ring
  have hb_enc : b * (10 * m / C) ≤ 5 * a * m := by omega
  have hb_cA : b * cA ≤ (b - 10 * a) * m := by
    have h1 := Nat.mul_le_mul_left b hcA
    exact le_trans h1 (Nat.mul_div_le _ b)
  have hb_cB : b * cB ≤ (b - 10 * a) * m := by
    have h1 := Nat.mul_le_mul_left b hcB
    exact le_trans h1 (Nat.mul_div_le _ b)
  have hb_pm : b * max π₀.len 1 ≤ 5 * a * m := by
    have h1 := Nat.mul_le_mul_left b hpm
    exact le_trans h1 (Nat.mul_div_le _ b)
  have hb_pos : 0 < b := by omega
  have hcA' : cA + 10 * m / C + max π₀.len 1 ≤ m := by
    have hmul : b * (cA + 10 * m / C + max π₀.len 1) ≤ b * m := by
      calc b * (cA + 10 * m / C + max π₀.len 1)
          = b * cA + b * (10 * m / C) + b * max π₀.len 1 := by ring
        _ ≤ (b - 10 * a) * m + 5 * a * m + 5 * a * m := by omega
        _ = ((b - 10 * a) + 10 * a) * m := by ring
        _ = b * m := by rw [Nat.sub_add_cancel hab]
    exact Nat.le_of_mul_le_mul_left hmul hb_pos
  have hcB' : cB + 10 * m / C + max π₀.len 1 ≤ m := by
    have hmul : b * (cB + 10 * m / C + max π₀.len 1) ≤ b * m := by
      calc b * (cB + 10 * m / C + max π₀.len 1)
          = b * cB + b * (10 * m / C) + b * max π₀.len 1 := by ring
        _ ≤ (b - 10 * a) * m + 5 * a * m + 5 * a * m := by omega
        _ = ((b - 10 * a) + 10 * a) * m := by ring
        _ = b * m := by rw [Nat.sub_add_cancel hab]
    exact Nat.le_of_mul_le_mul_left hmul hb_pos
  have hm1 : max π₀.len 1 ≤ m := by
    have hmul : b * max π₀.len 1 ≤ b * m := by
      calc b * max π₀.len 1
          ≤ 5 * a * m := hb_pm
        _ ≤ b * m := Nat.mul_le_mul_right m (by omega)
    exact Nat.le_of_mul_le_mul_left hmul hb_pos
  exact begy_theorem_5_3 hC π₀ m hm1 cA cB hcA' hcB'

end PNP.BEGY19ConstAlphabetCodingTheorem

