/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DvorakKoucky21CardModelCore
import PNP.DvorakKoucky21BarringtonSimTheorem
import PNP.DvorakKoucky21TMSimAndEncodingsTheorem
import PNP.DvorakKoucky21SpaceAndRWTheorem
import PNP.DvorakKoucky21RWConstAuxTheorem
import PNP.DvorakKoucky21OneCardAndRefutationTheorem
import PNP.DvorakKoucky21Theorem11RW1CardTheorem

/-!
# Dvořák–Koucký (STACS 2021): Complexity of Card-Based Protocols Master Atlas

Zero-Mathlib top-level certification atlas packaging the complete formalization of Pavel Dvořák
and Michal Koucký, *"Barrington Plays Cards: The Complexity of Card-Based Protocols"*,
*STACS 2021*, LIPIcs Vol. 187, Art. 26, pp. 26:1–26:17
(`doi:10.4230/LIPIcs.STACS.2021.26`, `arXiv:2010.08445v1`), importing zero `Mathlib.*` modules
directly and certifying strictly on top of the seven `DvorakKoucky21*` modules:

1. **`CardPrimitivesSuite`:** Active-robust double cyclic shuffles, `NOT` and `discard2`,
   **Theorem 3** (8-card oblivious copy with exact `ℚ` committed-output security and `100%`
   wrong-suit cheat detection), and **Theorem 4** (generalized `L`-card oblivious conditional
   swap with active-cheating robustness).
2. **`BarringtonAndReadOnlySuite`:** **Theorem 1** (`PB = NC¹ = 5-PBP`), **Theorem 6**
   (`5-PBP ⊆ SP` with `15` auxiliary cards), **Theorem 7** (`SP ⊆ PB`), **Theorem 2**
   (`SP = NC¹`), **Theorem 8** (`SPACE-TIME(s, t)` card simulation), and **Theorem 9**
   (`O(log n)-SP = BP-size(poly)`).
3. **`ReadWriteAndOneCardSuite`:** **Theorem 10** (read-write `24`-aux-card protocol under
   `[DK21-E6]`), **Section 5.1** 1-card extension security, read-only lift, exact `ℚ` `1 / m`
   suit-picking, `4`-card `{♡, ♡, ♣, ♣}` `1 / 12` uniformity, and `6`-card cyclic blind
   pair-extension security, and **Theorem 11** (`24`-aux-card read-write 1-card protocol with
   `[DK21-P2-2]` `c = 0` input restoration and exact `ℚ` two-party `ExtendSecure`).
4. **`RefutationsAndBridgesSuite`:** All adversarial negative controls and formal refutations
   (`[DK21-E1]`–`[DK21-E5]` plus the Section 5.2 `[DK21-P2-1]` `half_card_parity_leak` refutation
   with exact `1 / 2` per-bit marginals and `TVD = 1`), together with exact semantic anchor bridges
   to `DetBP`, `B2Form`, and `CF91` `A₅` commutator / bit-codec helpers.
-/

set_option autoImplicit false

namespace PNP.DvorakKoucky21BarringtonCardsAtlas

open PNP.DvorakKoucky21CardModelCore
open PNP.DvorakKoucky21BarringtonSimTheorem
open PNP.DvorakKoucky21TMSimAndEncodingsTheorem
open PNP.DvorakKoucky21SpaceAndRWTheorem
open PNP.DvorakKoucky21RWConstAuxTheorem
open PNP.DvorakKoucky21OneCardAndRefutationTheorem
open PNP.DvorakKoucky21Theorem11RW1CardTheorem
open PNP.CF91A5CommutatorAndSafeStorageCore

/-! ## Section 1: Packaged Verification Suites -/

/-- Suite 1: Card-model primitives, active-robust shuffles, Theorem 3 (8-card copy), and
Theorem 4 (generalized conditional swap). -/
structure CardPrimitivesSuite : Prop where
  -- Double cyclic shuffles preserve exact `ℚ` visible traces against an active adversary shift.
  doubleCyclic_robust :
    ∀ {c inSlots w m : ℕ} (hm : 0 < m) (emb : Fin m ↪ Fin w) (rest : SubProto c inSlots w)
      (st : TableState c inSlots w) (rAdv : Fin m),
      (∀ r : Fin m, (st.permWork (liftPerm emb (cyclicShiftPerm m r))).vis = st.vis) →
      FinDist.Equiv
        ((FinDist.uniformFin m).bind fun rHonest =>
          let rNet : Fin m := FinDist.finAddPerm m rAdv rHonest
          ((runSubProto rest (st.permWork (liftPerm emb (cyclicShiftPerm m rNet)))).map Prod.snd).map
            fun tr => st.vis :: st.vis :: tr)
        ((runSubProto ((doubleCyclicSubProto hm emb).seq rest) st).map Prod.snd)
  -- 1-step oblivious negation correctness and exact `ℚ` committed-output security.
  not2_spec :
    (∀ (b : Bool) (st : TableState 2 0 2),
      ReachableAt not2SubProto (bit2Init b) 1 st → st = bit2Init (!b)) ∧
    FinDist.Equiv ((runSubProto not2SubProto (bit2Init false)).map Prod.snd)
      ((runSubProto not2SubProto (bit2Init true)).map Prod.snd)
  -- 5-step bit-recycling correctness, exact `ℚ` security, and wrong-suit cheat detection.
  discard2_spec :
    (∀ (b : Bool) (st : TableState 2 0 2),
      ReachableAt discard2SubProto (bit2Init b) 5 st → st = discard2Final) ∧
    FinDist.Equiv ((runSubProto discard2SubProto (bit2Init false)).map Prod.snd)
      ((runSubProto discard2SubProto (bit2Init true)).map Prod.snd) ∧
    (∀ (s : Fin 2) (st : TableState 2 0 2),
      ReachableAt discard2SubProto ⟨Fin.elim0, fun _ => faceDownSlot s⟩ 4 st →
      st.vis.workVis 0 = .faceUp s ∧ st.vis.workVis 1 = .faceUp s)
  -- Theorem 3: 8-card oblivious copy correctness, exact `ℚ` security, and 100% cheat detection.
  theorem3_copy8 :
    (∀ (b : Bool) (st : TableState 2 0 8),
      ReachableAt copy8SubProto (copy8Init b) 15 st → st = copy8Final b) ∧
    FinDist.Equiv ((runSubProto copy8SubProto (copy8Init false)).map Prod.snd)
      ((runSubProto copy8SubProto (copy8Init true)).map Prod.snd) ∧
    (∀ (b : Bool) (st : TableState 2 0 8),
      ReachableAt copy8SubProto (copy8Init b) 14 st → countFirst4Hearts st.vis = 2) ∧
    (∀ (s : Fin 2) (st : TableState 2 0 8),
      ReachableAt copy8SubProto (copy8CheatInit s) 14 st → countFirst4Hearts st.vis ≠ 2)
  -- Theorem 4: `L`-card conditional swap correctness, exact `ℚ` security, and active robustness.
  theorem4_condSwap :
    (∀ (L : ℕ), 1 ≤ L → ∀ (b : Bool) (α β : Fin L → Fin 2) (st : TableState 2 0 (2 * L + 4)),
      ReachableAt (condSwapSubProto L) (condSwapInit L b α β) 5 st →
      st = condSwapFinal L b α β) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ (b₁ b₂ : Bool) (α₁ β₁ α₂ β₂ : Fin L → Fin 2),
      FinDist.Equiv ((runSubProto (condSwapSubProto L) (condSwapInit L b₁ α₁ β₁)).map Prod.snd)
        ((runSubProto (condSwapSubProto L) (condSwapInit L b₂ α₂ β₂)).map Prod.snd)) ∧
    (∀ (L : ℕ) (b : Bool) (α β : Fin L → Fin 2) (rAdv : Fin (2 * L + 4)),
      FinDist.Equiv
        ((FinDist.uniformFin (2 * L + 4)).bind fun rHonest =>
          let s₂ := condSwapShifted L b α β (FinDist.finAddPerm (2 * L + 4) rAdv rHonest)
          ((runSubProto (condSwapRevealRot L) s₂).map Prod.snd).map fun tr => s₂.vis :: tr)
        ((FinDist.uniformFin (2 * L + 4)).bind fun rNet =>
          let s₂ := condSwapShifted L b α β rNet
          ((runSubProto (condSwapRevealRot L) s₂).map Prod.snd).map fun tr => s₂.vis :: tr))

/-- Certificate for `CardPrimitivesSuite`. -/
theorem cardPrimitivesSuite_cert : CardPrimitivesSuite where
  doubleCyclic_robust := doubleCyclic_active_robust
  not2_spec := ⟨not2SubProto_correct, not2SubProto_secure⟩
  discard2_spec := ⟨discard2SubProto_correct, discard2SubProto_secure, discard2SubProto_cheat_detected⟩
  theorem3_copy8 :=
    ⟨theorem3_copy8_correct, theorem3_copy8_secure,
     theorem3_copy8_cheat_detected.1, theorem3_copy8_cheat_detected.2⟩
  theorem4_condSwap :=
    ⟨theorem4_condSwap_correct, theorem4_condSwap_secure, theorem4_condSwap_active_robust⟩

/-- Suite 2: Barrington's theorem and read-only card-protocol complexity characterizations
(Theorems 1, 2, 6, 7, 8, and 9). -/
structure BarringtonAndReadOnlySuite : Prop where
  -- Theorem 1: inline Barrington equivalence `PB = NC¹ = 5-PBP`.
  theorem1 : ∀ L : BoolLang, (InPB L → InNC1 L) ∧ (InNC1 L → In5PBP L) ∧ (In5PBP L → InPB L)
  -- Theorem 6: `5-PBP ⊆ SP` with strictly `15` auxiliary cards.
  theorem6 : ∀ {L : BoolLang}, In5PBP L → InCardSP (fun _ => 15) L
  -- Theorem 7: `SP ⊆ PB` for schedule-oblivious read-only constant-aux-card protocols.
  theorem7 : ∀ {L : BoolLang}, InCardSPConst L → InPB L
  -- Theorem 2: `SP = NC¹` (with `15` auxiliary cards already sufficient).
  theorem2 : ∀ L : BoolLang, (InCardSPConst L ↔ InNC1 L) ∧ (InCardSP (fun _ => 15) L ↔ InNC1 L)
  -- Theorem 8 (non-asymptotic): read-only committed-secure simulation of a `SpaceTM`.
  theorem8_nonasymp :
    ∀ (M : SpaceTM) (n S t : ℕ) (hS : 1 ≤ S),
      let auxCards := tmMinRegs M n S + 8
      auxCards ≤ 3 * S + 2 * Nat.clog 2 (n + 2) + (2 * Nat.clog 2 (M.states + 1) + 19) ∧
      ∃ proto : ObliviousProtocol 2 (2 * n) (2 * auxCards),
        proto.steps ≤ 100 * tmSimLenBound M n S t ∧
        Computes proto encodeInput2Card (tmDecides hS M t) ∧
        CommittedSecure proto encodeInput2Card ∧ IsReadOnly proto encodeInput2Card ∧
        InputScheduleOblivious proto encodeInput2Card ∧ WorkOutputOnly proto
  -- Theorem 8 (time-parameterized and polynomial-length): `SPACE-TIME(s, t)` card simulation.
  theorem8_classes :
    (∀ {s t : ℕ → ℕ} {L : BoolLang}, InSpaceTime s t L →
      ∃ (C : ℕ) (M : SpaceTM), InCardSPTime (fun n => 3 * s n + 2 * Nat.clog 2 (n + 2) + C)
        (fun n => 100 * tmSimLenBound M n (s n) (t n)) L) ∧
    (∀ {s t : ℕ → ℕ} {L : BoolLang}, InSpaceTime s t L → PolyBounded s → PolyBounded t →
      (∃ C : ℕ, InCardSP (fun n => 3 * s n + 2 * Nat.clog 2 (n + 2) + C) L) ∧
      ((∀ n, Nat.clog 2 (n + 2) ≤ s n) → ∃ C : ℕ, InCardSP (fun n => C * s n) L))
  -- Theorem 9: `O(log n)-SP = BP-size(poly)`.
  theorem9 : ∀ L : BoolLang, InLogSP L ↔ InBPSizePoly L

/-- Certificate for `BarringtonAndReadOnlySuite`. -/
theorem barringtonAndReadOnlySuite_cert : BarringtonAndReadOnlySuite where
  theorem1 := theorem1_barrington
  theorem6 := theorem6_pbp5_subset_sp
  theorem7 := theorem7_sp_subset_pb
  theorem2 := theorem2_sp_eq_nc1
  theorem8_nonasymp := theorem8_tm_to_cardProto
  theorem8_classes := ⟨theorem8_space_subset_sp_time, theorem8_spacetime_subset_sp⟩
  theorem9 := theorem9_log_sp_eq_bp_poly

/-- Suite 3: Read-write constant-auxiliary-card protocols (Theorem 10), Section 5.1 1-card
extension security, and Theorem 11 (read-write 1-card constant-aux protocols). -/
structure ReadWriteAndOneCardSuite : Prop where
  -- Theorem 10 (time-parameterized): strictly `24` auxiliary cards under `[DK21-E6]`.
  theorem10_time :
    ∀ {B s t : ℕ → ℕ} (hB : ∀ n, B n ≤ n) {g h : BoolLang} (P : ∀ n, RestrictedPBP n 5),
      (∀ n x, (P n).eval x = g n x) →
      ∀ (M : SpaceTM) (hS : ∀ n, 1 ≤ s n),
      (∀ n x, tmDecides (hS n) M (t n) x = h n x) →
      (∀ n, 3 * s (n - B n) + 2 * Nat.clog 2 (n + 2) + 2 * Nat.clog 2 (M.states + 1) ≤ B n) →
      InRWCardSPTime (fun _ => 24)
        (fun n => 100 * thm10LenBound (P n) M (B n) (s (n - B n)) (t (n - B n)))
        (thm10Lang B hB g h)
  -- Theorem 10 (polynomial-length): `g ∈ NC¹`, `h ∈ SPACE-TIME(s, t)` into `InRWCardSPConst`.
  theorem10_const :
    ∀ {s t : ℕ → ℕ} {g h : BoolLang}, InNC1 g → InSpaceTime s t h →
      PolyBounded s → PolyBounded t →
      ∃ C : ℕ, ∀ (B : ℕ → ℕ) (hB : ∀ n, B n ≤ n),
        (∀ n, 3 * s (n - B n) + 2 * Nat.clog 2 (n + 2) + C ≤ B n) →
        InRWCardSPConst (thm10Lang B hB g h)
  -- Section 5.1: active cheat detection, read-only 1-card lift, `1 / m` pick, `1 / 12` deck,
  -- and 6-card cyclic blind pair-extension security.
  sec51_oneCard_gadgets :
    ((∀ (b : Bool) (st : TableState 2 0 8),
        ReachableAt copy8SubProto (copy8Init b) 14 st → countFirst4Hearts st.vis = 2) ∧
      (∀ (b : Bool) (st : TableState 2 0 8),
        ReachableAt copy8SubProto (copy8CheatInit (bitSuit b)) 14 st →
        countFirst4Hearts st.vis ≠ 2)) ∧
    (∀ {n w : ℕ} (owner : Fin n → Player) (proto : ObliviousProtocol 2 (2 * n) w)
        (f : (Fin n → Bool) → Bool),
      Computes proto encodeInput2Card f → CommittedSecure proto encodeInput2Card →
      ∃ ext : ExtendProtocol (2 * n) (w + 2 * n),
        ext.steps = n + proto.steps ∧ ExtendComputes ext encodeInput1CardSparse f ∧
        ExtendSecure owner ext encodeInput1CardSparse) ∧
    (∀ (m : ℕ) (k : Fin m),
      (seqUniformPick m).prob k = (1 : ℚ) / (m : ℚ) ∧
      (FinDist.uniformFin m).prob k = (1 : ℚ) / (m : ℚ)) ∧
    (∀ (γ₁ γ₂ : Fin 2) (e₁ e₂ : Fin 4),
      (pairExtend4DeckDist γ₁ γ₂).prob (e₁, e₂) = if e₁ = e₂ then 0 else (1 : ℚ) / 12) ∧
    (FinDist.Equiv (blindPairExtend6Dist heartSuit clubSuit)
        (blindPairExtend6Dist clubSuit heartSuit) ∧
      ∀ α₁ β₁ α₂ β₂ : Fin 2,
        FinDist.Equiv ((blindPairExtend6Dist α₁ β₁).map Prod.fst)
          ((blindPairExtend6Dist α₂ β₂).map Prod.fst))
  -- Theorem 11 (non-asymptotic): `24` aux cards, `[DK21-P2-2]` `0101...01` restoration, `ExtendSecure`.
  theorem11_nonasymp :
    ∀ {n B S : ℕ} (hB : 2 * B ≤ n) (hS : 1 ≤ S) (owner : Fin n → Player)
      (P : RestrictedPBP n 5) (M : SpaceTM) (hBud : vTMMinSlots M (n - 2 * B) S ≤ B) (t : ℕ),
      let proto := thm11ExtendProto hB owner P M hBud t
      proto.steps ≤ thm11LenBound P M B S t ∧
      ExtendComputes proto encodeInput1Card (fun x =>
        if !(altZeroOneSuffix B hB x) then P.eval x
        else tmDecides hS M t (prefixBits (2 * B) hB x)) ∧
      ExtendSecure owner proto encodeInput1Card ∧
      ExtendInputRestoring proto encodeInput1Card ∧ ExtendWorkOutputOnly proto
  -- Theorem 11 (polynomial-length): `thm11Lang B hB g h ∈ InRW1CardSPConst` under `[DK21-E6]`.
  theorem11_const :
    ∀ {s t : ℕ → ℕ} {g h : BoolLang}, InNC1 g → InSpaceTime s t h →
      PolyBounded s → PolyBounded t →
      ∃ C : ℕ, ∀ (B : ℕ → ℕ) (hB : ∀ n, 2 * B n ≤ n),
        (∀ n, 3 * s (n - 2 * B n) + 2 * Nat.clog 2 (n + 2) + C ≤ B n) →
        InRW1CardSPConst (thm11Lang B hB g h)

/-- Certificate for `ReadWriteAndOneCardSuite`. -/
theorem readWriteAndOneCardSuite_cert : ReadWriteAndOneCardSuite where
  theorem10_time := theorem10_rw_constant_aux_time
  theorem10_const := theorem10_rw_constant_aux
  sec51_oneCard_gadgets :=
    ⟨oneCard_extend_cheat_detected, oneCard_readOnly_lift, uniformSuitPick_exact,
     pairExtend4Deck_uniform, blindPairExtend6_alice_view_equiv⟩
  theorem11_nonasymp := thm11ExtendProto_spec
  theorem11_const := theorem11_oneCard_rw_sound_restoring_secure

/-- Suite 4: Formal refutations (`[DK21-E1]`–`[DK21-E5]`, Section 5.2 `[DK21-P2-1]` parity leak)
and semantic anchor bridges (`DetBP`, `B2Form`, and `CF91` `A₅` commutator / bit codecs). -/
structure RefutationsAndBridgesSuite : Prop where
  -- `[DK21-E1]`: Theorem 4 Step 3 unswapped diagram refutation.
  e1_swap_diagram :
    let α : Fin 1 → Fin 2 := fun _ => heartSuit; let β : Fin 1 → Fin 2 := fun _ => clubSuit
    (condSwapFinal 1 true α β).work 2 = faceDownSlot clubSuit ∧
    (condSwapFinal 1 true α β).work 5 = faceDownSlot heartSuit ∧
    (condSwapFinal 1 false α β).work 2 = faceDownSlot heartSuit ∧
    (condSwapFinal 1 true α β).work 2 ≠ (condSwapFinal 1 false α β).work 2
  -- `[DK21-E2]`: read-only protocol violating `InputScheduleOblivious`.
  e2_schedule_oblivious :
    ∃ proto : ObliviousProtocol 2 2 2,
      IsReadOnly proto (encodeInput2Card (m := 1)) ∧
      ¬ InputScheduleOblivious proto (encodeInput2Card (m := 1))
  -- `[DK21-E3]`: empty variable domain when `n = 0`.
  e3_empty_vars : IsEmpty (Fin 0)
  -- `[DK21-E4]`: Theorem 8 `SEL` polarity inversion refutation and repair.
  e4_sel_inversion :
    let muxBad (x : Fin 3 → Bool) (p : Fin 3) : Bool :=
      (List.finRange 3).foldl (fun acc j => selBool (decide (p = j)) acc (x j)) false
    let muxGood (x : Fin 3 → Bool) (p : Fin 3) : Bool :=
      (List.finRange 3).foldl (fun acc j => selBool (decide (p = j)) (x j) acc) false
    let x₁ : Fin 3 → Bool := fun i => decide (i.val = 0)
    let x₂ : Fin 3 → Bool := fun i => decide (i.val = 1)
    muxBad x₁ 0 ≠ x₁ 0 ∧ muxBad x₂ 1 ≠ x₂ 1 ∧
    ∀ (x : Fin 3 → Bool) (p : Fin 3), muxGood x p = x p
  -- `[DK21-E5]`: Theorem 10 / 11 `SEL(c, a, d)` and `SEL(c, h, g)` inversion refutation.
  e5_thm10_sel_inversion :
    let x₁ : Fin 6 → Bool := fun i => decide (i.val < 3 ∨ i.val = 4)
    let x₂ : Fin 6 → Bool := fun i => decide (i.val < 3)
    let c₁ := suffixOr 3 (by decide) x₁; let c₂ := suffixOr 3 (by decide) x₂
    let d := x₁ ⟨3, by decide⟩; let a := true; let gVal := true; let hVal := false
    c₁ = true ∧ c₂ = false ∧ selBool c₁ a d ≠ d ∧ selBool c₁ d a = d ∧
    selBool c₁ hVal gVal ≠ gVal ∧ selBool c₂ hVal gVal ≠ hVal ∧
    (∀ c d' a', selBool c d' a' = if c then d' else a') ∧
    (∀ c g' h', selBool c g' h' = if c then g' else h')
  -- `[DK21-P2-1]`: Section 5.2 1/2-card commitment has exact `1 / 2` per-bit marginals yet
  -- leaks global parity deterministically (`TVD = 1`, refuting `CommittedSecure` for all `m ≥ 1`).
  p2_1_half_card_refutation :
    (∀ (m : ℕ) (x : Fin (2 * m) → Bool) (i : Fin (2 * m)) (b : Bool),
      ((halfCardDist m x).map fun v => v i).prob b = (1 : ℚ) / 2) ∧
    (∀ {m : ℕ} (x₀ x₁ : Fin (2 * m) → Bool), xorAll x₀ ≠ xorAll x₁ →
      (∀ v : Fin (2 * m) → Bool,
        (halfCardDist m x₀).prob v = 0 ∨ (halfCardDist m x₁).prob v = 0) ∧
      tvdBoolVec (halfCardDist m x₀) (halfCardDist m x₁) = 1 ∧
      ¬ FinDist.Equiv (halfCardDist m x₀) (halfCardDist m x₁)) ∧
    (∀ {m w : ℕ}, 1 ≤ m → ∀ proto : ObliviousProtocol 2 (4 * m) w,
      let x₀ : Fin (2 * m) → Bool := fun _ => false
      let x₁ : Fin (2 * m) → Bool := fun i => decide (i.val = 0)
      (∀ i b, ((halfCardDist m x₀).map fun v => v i).prob b = (1 : ℚ) / 2) ∧
      (∀ i b, ((halfCardDist m x₁).map fun v => v i).prob b = (1 : ℚ) / 2) ∧
      tvdBoolVec (halfCardDist m x₀) (halfCardDist m x₁) = 1 ∧
      ¬ FinDist.Equiv
          (((FinDist.uniform (balancedMasksList m)).bind fun H =>
              runProtocol proto (encodeHalfCard x₀ H)).map Prod.snd)
          (((FinDist.uniform (balancedMasksList m)).bind fun H =>
              runProtocol proto (encodeHalfCard x₁ H)).map Prod.snd))
  -- Exact anchor bridges (`DetBP`, `B2Form`, and `CF91` `A₅` commutator / bit codecs).
  anchor_bridges :
    (∀ {n w : ℕ} (B : LayeredBP n w) (hw : 0 < w),
      (B.toDetBP hw).size = (B.len + 1) * w ∧ ∀ x, (B.toDetBP hw).eval x = B.eval x) ∧
    (∀ {n : ℕ} (φ : NC1Formula n) (x : Fin n → Bool), φ.toB2Form.eval x = φ.eval x) ∧
    (gcomm alpha5 beta5 = gamma5 ∧
      ∀ (c : Equiv.Perm (Fin 5)), IsFiveCycle c →
        fiveCycleConjFromGamma c * gamma5 * (fiveCycleConjFromGamma c)⁻¹ = c) ∧
    ((∀ (w v k : ℕ) (hk : k < w), (natToBits w v)[k]'(by simp [hk]) = bitOfNat v k) ∧
      ∀ {w v₁ v₂ : ℕ}, v₁ < 2 ^ w → v₂ < 2 ^ w →
        ((∀ k : Fin w, bitOfNat v₁ k.val = bitOfNat v₂ k.val) ↔ v₁ = v₂))

/-- Certificate for `RefutationsAndBridgesSuite`. -/
theorem refutationsAndBridgesSuite_cert : RefutationsAndBridgesSuite where
  e1_swap_diagram := dk21_e1_swap_diagram_refutation
  e2_schedule_oblivious := dk21_e2_non_schedule_oblivious_counterexample
  e3_empty_vars := dk21_e3_n_zero_empty_vars
  e4_sel_inversion := dk21_e4_sel_inversion_refutation
  e5_thm10_sel_inversion := dk21_e5_thm10_sel_inversion_refutation
  p2_1_half_card_refutation :=
    ⟨halfCardDist_marginal_half, halfCardDist_disjoint_and_tvd_one, half_card_parity_leak⟩
  anchor_bridges :=
    ⟨fun B hw => ⟨B.toDetBP_size hw, B.toDetBP_eval hw⟩, NC1Formula.toB2Form_eval,
     ⟨alpha5_beta5_comm_eq_gamma5, fiveCycleConjFromGamma_spec⟩,
     ⟨natToBits_getElem_eq_bitOfNat, eq_iff_bitOfNat_eq⟩⟩

/-! ## Section 2: Master Atlas Package and Entry-Point Certificate -/

/-- Master bundled certification package combining all four suites for Dvořák and Koucký (2021). -/
structure DvorakKoucky21BarringtonCardsPackage : Prop where
  -- Card primitives, active-robust shuffles, Theorem 3 (8-card copy), and Theorem 4 (condSwap).
  primitives : CardPrimitivesSuite
  -- Barrington (Theorem 1), `SP = NC¹` (Theorems 2, 6, 7), TM simulation (Theorem 8), and Theorem 9.
  barringtonAndReadOnly : BarringtonAndReadOnlySuite
  -- Theorem 10, Section 5.1 1-card extension gadgets, and Theorem 11 (read-write 1-card).
  readWriteAndOneCard : ReadWriteAndOneCardSuite
  -- All adversarial negative controls (`[DK21-E1..E5]`), Section 5.2 `[DK21-P2-1]` refutation,
  -- and exact `DetBP` / `B2Form` / `CF91` anchor bridges.
  refutationsAndBridges : RefutationsAndBridgesSuite

/-- **Master Atlas Certificate (`dvorakKoucky21_barrington_cards_atlas`):** certifies the complete
zero-Mathlib formalization of Dvořák and Koucký (STACS 2021) — Theorems 1–11, Section 5.1 1-card
extension security, the Section 5.2 `[DK21-P2-1]` parity-leak refutation, all `[DK21-E1..E6, P2-2]`
repairs, and all anchor bridges. -/
theorem dvorakKoucky21_barrington_cards_atlas : DvorakKoucky21BarringtonCardsPackage where
  primitives := cardPrimitivesSuite_cert
  barringtonAndReadOnly := barringtonAndReadOnlySuite_cert
  readWriteAndOneCard := readWriteAndOneCardSuite_cert
  refutationsAndBridges := refutationsAndBridgesSuite_cert

end PNP.DvorakKoucky21BarringtonCardsAtlas
