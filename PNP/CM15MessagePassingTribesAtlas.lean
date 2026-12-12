/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM15MessagePassingTribesTheorem
import PNP.KPW21CleanProtocolDisjointnessCore
import PNP.KPW21MostlyDisjStreamingAtlas
import PNP.RandomizedQueryAndCommCore
import PNP.HeytingFPBinaryBridge
import PNP.GrandBarrierSynthesis

/-!
# Chattopadhyay--Mukhopadhyay Message-Passing `Tribes` Simulation & Unifying Atlas (`CM15`)

Completes the arbitrary `k`-node point-to-point simulation and synthesizes the full mechanization of
Arkadev Chattopadhyay and Sagnik Mukhopadhyay, *"Tribes Is Hard in the Message Passing Model"*,
*STACS 2015* (`https://doi.org/10.4230/LIPIcs.STACS.2015.224`) / `arXiv:1602.06079v1`
(`https://doi.org/10.48550/arXiv.1602.06079`), with **zero direct `import Mathlib.*` imports** and
standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

1. **Arbitrary `k`-Node Point-to-Point Simulation & `Theorem 1` (`Section 1`):**
   defines `P2PPrivProto`, constructs the `(⌈log_2 k⌉ + 2)`-factor pure coordinator simulator
   `simP2PInCoord` with exact pointwise output equivalence `simP2PInCoord_evalOut_eq`, and proves
   `theorem1_tribes_p2p_lb_one_third` (`2⁻¹⁸ m (ℓ - 1) k / (⌈log_2 k⌉ + 2) ≤ M`) for all
   `k ≥ 2, m ≥ 1, ℓ ≥ 2`.
2. **Peano-Free `CM15` Lower-Bound & Direct-Sum Atlas (`Section 2`):**
   `cm15_tribes_and_disj_master_atlas` packages `Theorem 1` (coordinator `δ = 1/3`, general
   `δ ∈ [0, 1/2)`, single-block `Disj_{ℓ,k}`, and point-to-point), `Theorem 6` / `Lemma 8`,
   `Theorem 9` / `Observation 10` / `Lemma 11`, `Theorem 12`, `Lemmas 16–19`, `Claim 20`, and the
   Cold-P2 concave--Jensen geometric entropy sum bound.
3. **Complete `[CM15-E1..E6]` + Cold-P2 Falsification & Repair Ledger (`Section 3`):**
   `cm15_falsification_and_repair_ledger` packages every mechanized counterexample witness and its
   repaired theorem (`E1` `Fact 15`, `E3` `Lemma 19` `ē_i`, `E4` `Eq. (52)` at `k = 16, 64` and
   all `k ≥ 3`, `E5` unplanted `1`-column gap, and `E6b` cyclic `Eq. (39)`).
4. **Kernel `by decide` Witnesses & Constructive `Type 0` `BMPolyTimeFn` Evaluators (`Section 4`):**
   finite `by decide` sanity witnesses plus clocked `BinaryMachine` polynomial-time word evaluators
   for `cm15Disj 2 2` and `cm15Tribes 2 2 2` via `HeytingFPBinaryBridge` (zero `OracleRAM`, zero
   `native_decide`).
5. **Live Peano-Free Cross-Corpus Bridges (`Section 5`) & Isolated `Peano` Capstone (`Section 6`):**
   wires `Dinur23`, `KPW21CleanProtocolDisjointnessCore`, `RandomizedQueryAndCommCore` (Yao minimax
   on 2-party `Tribes` / `Disj`), Peano-free circuit-barrier anchors, and the unique declaration
   carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.CM15MessagePassingTribesAtlas

open PNP.IK10MomentMethodChernoffCore
open PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.CM15PlantingAndPICDirectSumCore
open PNP.CM15CoordHellingerDisj2Core
open PNP.CM15MessagePassingTribesTheorem
open PNP.KPW21CleanProtocolDisjointnessCore
open PNP.KPW21MostlyDisjDirectSumCore
open PNP.KPW21MostlyDisjStreamingAtlas
open PNP.RandomizedQueryAndCommCore
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Arbitrary `k`-Node Point-to-Point Simulation & `Ω(m ℓ k / log_2 k)` Bound -/

section P2PSimulation

/-- **Clocked `M`-Hop Arbitrary `k`-Node Point-to-Point Message-Passing Protocol (`P2PPrivProto`):** at hop `s : Fin M`,
`sender s` sends `1` bit directly to a chosen peer `dest : Fin k`; final hop bit is output. -/
structure P2PPrivProto (k M : Nat) (α : Type) : Type 1 where
  PrivCoin : Fin k → Type
  [coinFintype : ∀ i, Fintype (PrivCoin i)]
  [coinNonempty : ∀ i, Nonempty (PrivCoin i)]
  coinDist : ∀ i, ProbDist (PrivCoin i)
  defaultNode : Fin k
  sender : Fin M → Fin k
  hop : (i : Fin k) → α → PrivCoin i → List Bool → Fin k × Bool
attribute [instance] P2PPrivProto.coinFintype P2PPrivProto.coinNonempty
/-- Execute the first `m ≤ M` point-to-point hops, returning `(inboxes, lastBit)`. -/
def P2PPrivProto.runHops {k M : Nat} {α : Type} (P : P2PPrivProto k M α)
    (x : Fin k → α) (r : ∀ i, P.PrivCoin i) : (m : Nat) → m ≤ M → ((Fin k → List Bool) × Bool)
  | 0, _ => (fun _ => [], false)
  | m + 1, hm =>
      let (inb, _) := P.runHops x r m (Nat.le_of_succ_le hm); let u := P.sender ⟨m, hm⟩
      let (dest, b) := P.hop u (x u) (r u) (inb u)
      (fun p => if p = dest then inb p ++ [b] else inb p, b)
/-- Output distribution of `P : P2PPrivProto k M α` on input `x`. -/
noncomputable def P2PPrivProto.outDist {k M : Nat} {α : Type} (P : P2PPrivProto k M α)
    (x : Fin k → α) : ProbDist Bool :=
  mapProbDist (fun r => (P.runHops x r M le_rfl).2) (piProbDist P.PrivCoin P.coinDist)
/-- Worst-case `δ`-error correctness of `P : P2PPrivProto k M α` on `f`. -/
def P2PPrivProto.ComputesWithinErr {k M : Nat} {α : Type} (P : P2PPrivProto k M α)
    (f : (Fin k → α) → Bool) (δ : ℝ) : Prop :=
  ∀ x : Fin k → α, probEvent (P.outDist x) (fun y => y ≠ f x) ≤ δ
/-- Extract received `(false, b)` bits from a coordinator `LocalView` list. -/
def extractIncomingBits (v : List (Bool × Bool)) : List Bool :=
  v.filterMap fun db => if db.1 = false then some db.2 else none
/-- Count outgoing `(true, _)` replies in a coordinator `LocalView` list. -/
def countOutgoingBits (v : List (Bool × Bool)) : Nat := (v.filter fun db => db.1 = true).length
/-- Extract the answered bit of an `askedFrom` event (`false` otherwise). -/
def eventAskedBit {k : Nat} : RoundEvent k → Bool | .askedFrom _ b => b | _ => false
/-- `extractIncomingBits` distributes over list concatenation. -/
theorem extractIncomingBits_append (u v : List (Bool × Bool)) :
    extractIncomingBits (u ++ v) = extractIncomingBits u ++ extractIncomingBits v :=
  List.filterMap_append
/-- `countOutgoingBits` adds across list concatenation. -/
theorem countOutgoingBits_append (u v : List (Bool × Bool)) :
    countOutgoingBits (u ++ v) = countOutgoingBits u + countOutgoingBits v := by
  simp [countOutgoingBits, List.filter_append]
/-- **Constructive `(⌈log_2 k⌉ + 2)`-Factor Coordinator Simulation (`simP2PInCoord`):** simulates each point-to-point
hop `(u → dest, b)` in `W = Nat.clog 2 k + 2` pure coordinator rounds. -/
noncomputable def simP2PInCoord {k M : Nat} {α : Type} (P : P2PPrivProto k M α) :
    CoordPrivProto k ((Nat.clog 2 k + 2) * M) α Bool where
  PrivCoord := Unit
  PrivCoin := P.PrivCoin
  Hdr := fun _ => Unit
  coordCoinDist := diracProbDist ()
  coinDist := P.coinDist
  initHdr := fun _ _ => ()
  coordStep := fun t _ prev =>
    let L := Nat.clog 2 k; let W := L + 2; let s := t.1 / W; let off := t.1 % W
    if hs : s < M then if off < L + 1 then .askFrom (P.sender ⟨s, hs⟩)
      else .sendTo (decodeNodeBits P.defaultNode ((List.range L).map fun j =>
          if hj : W * s + j < t.1 then eventAskedBit (prev ⟨W * s + j, hj⟩) else false))
        (if hp : W * s + L < t.1 then eventAskedBit (prev ⟨W * s + L, hp⟩) else false)
    else .halt
  playerStep := fun i x_i r_i _ v =>
    let L := Nat.clog 2 k; let idx := countOutgoingBits v % (L + 1)
    let (dest, b) := P.hop i x_i r_i (extractIncomingBits v)
    if idx < L then (natToBitsLE L dest.val).getD idx false else b
  output := fun _ τ =>
    let L := Nat.clog 2 k; let W := L + 2
    if 0 < M then if hlt : W * (M - 1) + L < W * M then eventAskedBit (τ ⟨W * (M - 1) + L, hlt⟩) else false else false
/-- `simP2PInCoord P` is always a pure (`IsPure`) coordinator protocol. -/
theorem simP2PInCoord_isPure {k M : Nat} {α : Type} (P : P2PPrivProto k M α) :
    (simP2PInCoord P).IsPure := fun _ => ⟨fun _ _ => rfl⟩
/-- Prefix-restriction stability of `CoordPrivProto.evalPrefix`. -/
theorem evalPrefix_castLE {k R : Nat} {α β : Type} (prot : CoordPrivProto k R α β)
    (x : Fin k → α) (r₀ : prot.PrivCoord) (r : ∀ i, prot.PrivCoin i) :
    ∀ {m₁ m₂ : Nat} (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ R) (j : Fin m₁),
      prot.evalPrefix x r₀ r m₂ h2 ⟨j.1, lt_of_lt_of_le j.2 h12⟩ = prot.evalPrefix x r₀ r m₁ (le_trans h12 h2) j := by
  intro m₁ m₂; induction m₂ with
  | zero => intro h12 _ j; have := j.2; omega
  | succ m₂ ih =>
      intro h12 h2 j; rcases Nat.eq_or_lt_of_le h12 with rfl | hlt; · rfl
      · have hle : m₁ ≤ m₂ := Nat.le_of_lt_succ hlt; conv_lhs => unfold CoordPrivProto.evalPrefix
        have hcast : (⟨j.1, lt_of_lt_of_le j.2 h12⟩ : Fin (m₂ + 1)) =
            (⟨j.1, lt_of_lt_of_le j.2 hle⟩ : Fin m₂).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc (α := fun _ => RoundEvent k)]
        exact ih hle (Nat.le_of_succ_le h2) j
/-- Exact pointwise output equivalence between `simP2PInCoord P` and `P.runHops`. -/
theorem simP2PInCoord_evalOut_eq {k M : Nat} {α : Type} (P : P2PPrivProto k M α)
    (x : Fin k → α) (r : ∀ i, P.PrivCoin i) :
    (simP2PInCoord P).evalOut x () r = (P.runHops x r M le_rfl).2 := by
  let L := Nat.clog 2 k; let W := L + 2; let S := simP2PInCoord P; have hWpos : 0 < W := by omega
  have hinv : ∀ (m : Nat) (hm : m ≤ M),
      let τ := S.evalPrefix x () r (W * m) (Nat.mul_le_mul_left W hm)
      (∀ p : Fin k, extractIncomingBits (rawProjView p τ) = (P.runHops x r m hm).1 p) ∧
      (∀ p : Fin k, countOutgoingBits (rawProjView p τ) % (L + 1) = 0) ∧
      (∀ hm0 : 0 < m, eventAskedBit (τ ⟨W * (m - 1) + L, by
        have : W * (m - 1) + W = W * m := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
        omega⟩) = (P.runHops x r m hm).2) := by
    intro m; induction m with
    | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl, fun hm0 => absurd hm0 (Nat.lt_irrefl 0)⟩
    | succ m ihm =>
        intro hm; have hmLt : m < M := Nat.lt_of_succ_le hm
        have hm' : m ≤ M := Nat.le_of_succ_le hm; obtain ⟨hinb, hout, _⟩ := ihm hm'; let u := P.sender ⟨m, hmLt⟩
        let dest := (P.hop u (x u) (r u) ((P.runHops x r m hm').1 u)).1
        let b := (P.hop u (x u) (r u) ((P.runHops x r m hm').1 u)).2
        have hWm1 : W * m + W ≤ W * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left W hm
        have hWsucc : W * (m + 1) = W * m + (L + 1) + 1 := by rw [Nat.mul_succ]; omega
        have hsub : ∀ (j : Nat) (hj : j ≤ L + 1), let hle : W * m + j ≤ W * M := by omega
            let τ := S.evalPrefix x () r (W * m + j) hle
            (∀ p : Fin k, extractIncomingBits (rawProjView p τ) = (P.runHops x r m hm').1 p) ∧
            (∀ p : Fin k, countOutgoingBits (rawProjView p τ) =
              countOutgoingBits (rawProjView p (S.evalPrefix x () r (W * m)
                (Nat.mul_le_mul_left W hm'))) + if p = u then j else 0) ∧
            (∀ (q : Nat) (hq : q < j), eventAskedBit (τ ⟨W * m + q, by omega⟩) =
                if q < L then (natToBitsLE L dest.val).getD q false else b) := by
          intro j; induction j with
          | zero => intro _; exact ⟨hinb, fun p => by split_ifs <;> simp, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩
          | succ j ihj =>
              intro hj; obtain ⟨hi, ho, hqprev⟩ := ihj (Nat.le_of_succ_le hj)
              have hdiv : (W * m + j) / W = m := by
                rw [Nat.add_comm, Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt (by omega), zero_add]
              have hmod : (W * m + j) % W = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              have hltM : W * m + j < (Nat.clog 2 k + 2) * M := by change W * m + j < W * M; omega
              have hleM : W * m + j ≤ (Nat.clog 2 k + 2) * M := Nat.le_of_lt hltM
              have hleM1 : W * m + (j + 1) ≤ (Nat.clog 2 k + 2) * M := by
                change W * m + (j + 1) ≤ W * M; omega
              let τj := S.evalPrefix x () r (W * m + j) hleM
              have hcnt : countOutgoingBits (rawProjView u τj) % (L + 1) = j := by
                rw [ho u]; simp only [↓reduceIte, Nat.add_mod, hout u, zero_add,
                  Nat.mod_eq_of_lt (by omega : j < L + 1)]
              have hstep : S.stepEvent x () r ⟨W * m + j, hltM⟩ τj =
                  .askedFrom u (if j < L then (natToBitsLE L dest.val).getD j false else b) := by
                have hcstep : S.coordStep ⟨W * m + j, hltM⟩ () τj = .askFrom u := by
                  dsimp only [S, simP2PInCoord]
                  simp only [show Nat.clog 2 k = L from rfl, show L + 2 = W from rfl, hdiv, hmod,
                    hmLt, ↓reduceDIte, show j < L + 1 by omega, ↓reduceIte]; rfl
                unfold CoordPrivProto.stepEvent; rw [hcstep]
                change RoundEvent.askedFrom u (let idx := countOutgoingBits (rawProjView u τj) % (L + 1)
                   let db := P.hop u (x u) (r u) (extractIncomingBits (rawProjView u τj))
                   if idx < L then (natToBitsLE L db.1.val).getD idx false else db.2) = _
                rw [hcnt, hi u]
              have hsnoc : S.evalPrefix x () r (W * m + (j + 1)) hleM1 = Fin.snoc (α := fun _ => RoundEvent k) τj
                    (.askedFrom u (if j < L then (natToBitsLE L dest.val).getD j false else b)) := by
                rw [← hstep]; rfl
              refine ⟨fun p => ?_, fun p => ?_, fun q hq => ?_⟩
              · rw [hsnoc, rawProjView_snoc, extractIncomingBits_append, hi p]
                dsimp only [eventViewPiece]; by_cases hp : u = p <;> simp [hp, extractIncomingBits]
              · rw [hsnoc, rawProjView_snoc, countOutgoingBits_append, ho p]
                dsimp only [eventViewPiece]
                by_cases hp : p = u <;>
                  [ (rw [hp]; simp [countOutgoingBits]; omega); simp [hp, Ne.symm hp, countOutgoingBits] ]
              · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hqlt | hqeq
                · have hcast : (⟨W * m + q, by omega⟩ : Fin (W * m + (j + 1))) =
                      (⟨W * m + q, by omega⟩ : Fin (W * m + j)).castSucc := rfl
                  rw [hsnoc, hcast, Fin.snoc_castSucc (α := fun _ => RoundEvent k)]
                  exact hqprev q hqlt
                · subst hqeq
                  have hlast : (⟨W * m + q, by omega⟩ : Fin (W * m + (q + 1))) = Fin.last (W * m + q) := rfl
                  rw [hsnoc, hlast, Fin.snoc_last (α := fun _ => RoundEvent k)]; rfl
        obtain ⟨hiL, hoL, hqL⟩ := hsub (L + 1) le_rfl
        have hltL : W * m + (L + 1) < (Nat.clog 2 k + 2) * M := by
          change W * m + (L + 1) < W * M; omega
        have hleL : W * m + (L + 1) ≤ (Nat.clog 2 k + 2) * M := Nat.le_of_lt hltL
        have hleL1 : W * m + (L + 1) + 1 ≤ (Nat.clog 2 k + 2) * M := by
          change W * m + (L + 1) + 1 ≤ W * M; omega
        let τL := S.evalPrefix x () r (W * m + (L + 1)) hleL
        have hdiv : (W * m + (L + 1)) / W = m := by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt (by omega), zero_add]
        have hmod : (W * m + (L + 1)) % W = L + 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have haddr : ((List.range L).map fun j => if hj : W * m + j < W * m + (L + 1) then
            eventAskedBit (τL ⟨W * m + j, hj⟩) else false) = natToBitsLE L dest.val := by
          refine List.ext_getElem (by simp [natToBitsLE_length]) fun j hj₁ _ => ?_
          have hjL : j < L := by simpa using hj₁
          have hqj := hqL j (by omega); simp only [hjL, ↓reduceIte] at hqj
          rw [List.getElem_map, List.getElem_range]; dsimp only [τL]
          simp only [show W * m + j < W * m + (L + 1) by omega, ↓reduceDIte, hqj, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem (by rw [natToBitsLE_length]; exact hjL)]; rfl
        have hpay : eventAskedBit (τL ⟨W * m + L, by omega⟩) = b := by simpa using hqL L (by omega)
        have hstepF : S.stepEvent x () r ⟨W * m + (L + 1), hltL⟩ τL = .sentTo dest b := by
          have hcstepF : S.coordStep ⟨W * m + (L + 1), hltL⟩ () τL = .sendTo dest b := by
            change (if hs : (W * m + (L + 1)) / W < M then
              if (W * m + (L + 1)) % W < L + 1 then CoordCmd.askFrom (P.sender ⟨_, hs⟩)
              else CoordCmd.sendTo (decodeNodeBits P.defaultNode ((List.range L).map fun j =>
                if hj : W * ((W * m + (L + 1)) / W) + j < W * m + (L + 1) then eventAskedBit (τL ⟨_, hj⟩) else false))
                (if hp : W * ((W * m + (L + 1)) / W) + L < W * m + (L + 1) then eventAskedBit (τL ⟨_, hp⟩) else false)
              else CoordCmd.halt) = CoordCmd.sendTo dest b
            simp only [hdiv, hmod, hmLt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte,
              show W * m + L < W * m + (L + 1) by omega]
            rw [haddr, decodeNodeBits_natToBitsLE, hpay]
          unfold CoordPrivProto.stepEvent; rw [hcstepF]
        have hsnocF : S.evalPrefix x () r (W * m + (L + 1) + 1) hleL1 =
            Fin.snoc (α := fun _ => RoundEvent k) τL (.sentTo dest b) := by rw [← hstepF]; rfl
        have hcastEq : S.evalPrefix x () r (W * (m + 1)) (Nat.mul_le_mul_left W hm) = fun t =>
            Fin.snoc (α := fun _ => RoundEvent k) τL (.sentTo dest b) (Fin.cast hWsucc t) := by
          funext t; rw [← hsnocF]; exact (evalPrefix_castLE S x () r (le_of_eq hWsucc) hleL1 t).symm
        have hraw : ∀ p : Fin k, rawProjView p (S.evalPrefix x () r (W * (m + 1)) (Nat.mul_le_mul_left W hm)) =
              rawProjView p τL ++ if dest = p then [(false, b)] else [] := fun p => by
          have hcong : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (f : Fin n₁ → RoundEvent k)
              (g : Fin n₂ → RoundEvent k), (∀ j : Fin n₁, f j = g ⟨j.1, hn ▸ j.2⟩) →
              rawProjView p f = rawProjView p g := by
            intro n₁ n₂ hn; subst hn; intro f g h; congr 1; funext j; exact h j
          rw [hcong hWsucc _ (Fin.snoc (α := fun _ => RoundEvent k) τL (.sentTo dest b))
            (fun j => by rw [hcastEq]; rfl), rawProjView_snoc]; rfl
        refine ⟨fun p => ?_, fun p => ?_, fun _ => ?_⟩
        · rw [hraw p, extractIncomingBits_append, hiL p]
          change (P.runHops x r m hm').1 p ++ extractIncomingBits (if dest = p then [(false, b)] else []) =
            if p = dest then (P.runHops x r m hm').1 p ++ [b] else (P.runHops x r m hm').1 p
          by_cases hp : p = dest <;>
            [ (rw [hp]; simp [extractIncomingBits]); simp [hp, Ne.symm hp, extractIncomingBits] ]
        · rw [hraw p, countOutgoingBits_append, hoL p,
            show countOutgoingBits (if dest = p then [(false, b)] else []) = 0 by
              by_cases h : dest = p <;> simp [h, countOutgoingBits], add_zero]
          by_cases hpu : p = u <;> [ (rw [hpu]; simp [Nat.add_mod_right, hout u]); simp [hpu, hout p] ]
        · rw [hcastEq]; dsimp only [Fin.cast, P2PPrivProto.runHops, u, dest, b]
          have hcast : (⟨W * (m + 1 - 1) + L, by simp only [Nat.add_sub_cancel]; omega⟩ :
              Fin (W * m + (L + 1) + 1)) = (⟨W * m + L, by omega⟩ : Fin (W * m + (L + 1))).castSucc := by
            ext; simp
          rw [hcast, Fin.snoc_castSucc (α := fun _ => RoundEvent k), hpay]
  cases M with
  | zero => rfl
  | succ M' =>
      have h3 := (hinv (M' + 1) le_rfl).2.2 (Nat.succ_pos M')
      dsimp only [CoordPrivProto.evalOut, CoordPrivProto.evalTranscript, simP2PInCoord]
      have hltF : W * (M' + 1 - 1) + L < W * (M' + 1) := by
        simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ]; omega
      simp only [show Nat.clog 2 k = L from rfl, show L + 2 = W from rfl,
        Nat.succ_pos M', ↓reduceIte, hltF, ↓reduceDIte]; exact h3
/-- `simP2PInCoord P` preserves exact output distributions and worst-case `δ`-error correctness. -/
theorem simP2PInCoord_correct {k M : Nat} {α : Type} (P : P2PPrivProto k M α)
    (f : (Fin k → α) → Bool) {δ : ℝ} (hP : P.ComputesWithinErr f δ) :
    (simP2PInCoord P).ComputesWithinErr f δ := by
  intro x
  have hout : (simP2PInCoord P).outDist x = P.outDist x := by
    ext b; unfold CoordPrivProto.outDist P2PPrivProto.outDist mapProbDist CoordPrivProto.allCoinsDist
    change (∑ c : Unit × (∀ i, P.PrivCoin i), if (simP2PInCoord P).evalOut x c.1 c.2 = b
      then (diracProbDist ()).p c.1 * (piProbDist P.PrivCoin P.coinDist).p c.2 else 0) = _
    rw [Fintype.sum_prod_type, show ∀ g : Unit → ℝ, (∑ u : Unit, g u) = g () from fun g => by simp]
    exact Finset.sum_congr rfl fun r _ => by rw [simP2PInCoord_evalOut_eq, diracProbDist]; simp
  rw [hout]; exact hP x
/-- **`Theorem 1` (`CM15`, Arbitrary `k`-Node Point-to-Point Model, `δ = 1/3`):** every `1/3`-error `M`-hop `k`-node
point-to-point protocol for `Tribes_{m,ℓ,k}` satisfies `2⁻¹⁸ m (ℓ - 1) k / (⌈log_2 k⌉ + 2) ≤ M` (`Ω(m ℓ k / log_2 k)`)
for all `k ≥ 2, m ≥ 1, ℓ ≥ 2`. -/
theorem theorem1_tribes_p2p_lb_one_third {k m ℓ M : Nat} [NeZero k] [NeZero m] [NeZero ℓ]
    (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (P : P2PPrivProto k M (Fin m → Fin ℓ → Bool))
    (hP : P.ComputesWithinErr (cm15Tribes k m ℓ) (1 / 3)) :
    (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) / ((Nat.clog 2 k + 2 : Nat) : ℝ) ≤ (M : ℝ) := by
  have hcoord := (theorem1_tribes_coord_lb_one_third hk hℓ (simP2PInCoord P)
    (simP2PInCoord_isPure P) (simP2PInCoord_correct P _ hP)).2
  have hpos : (0 : ℝ) < ((Nat.clog 2 k + 2 : Nat) : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.clog 2 k + 2)
  rw [div_le_iff₀ hpos]; simpa only [Nat.cast_mul, mul_comm (M : ℝ)] using hcoord

end P2PSimulation

/-! ## Section 2: Peano-Free `CM15` Lower-Bound & Direct-Sum Master Atlas -/

section MasterAtlas

/-- **Peano-Free `CM15` Master Synthesis (`cm15_tribes_and_disj_master_atlas`):** unites every core
direct-sum, Hellinger, Gibbs--Jensen, and unconditional communication complexity lower bound of
Chattopadhyay--Mukhopadhyay (`STACS 2015`):
1. `Theorem 1` coordinator `δ = 1/3` (`2⁻¹⁸ m (ℓ - 1) k`), general `δ ∈ [0, 1/2)`
   (`((1 - 2δ)⁴ / 2¹⁶) m (ℓ - 1) k`), `Disj_{ℓ,k}` corollary, and arbitrary `k`-node P2P bound;
2. `Theorem 6` + `Lemma 8` (`Tribes → Disj` direct sum `m · PIC ≤ IC`) and `Observation 10` +
   `Theorem 9` / `Lemma 11` (`Disj_ℓ → Disj_2` direct sum `(ℓ - 1) · PIC_{ζ_2} ≤ PIC_{ζ_ℓ}`);
3. `Theorem 12` (`((k - 1) / 192) (1 - 2δ)² ≤ PIC_{ζ_2}`), `Lemmas 16–19`, `Claim 20`, and the
   exact Cold-P2 concave--Jensen geometric entropy upper bound `∑_i H_2(P i) ≤ 2 R + k g(R/k)`. -/
theorem cm15_tribes_and_disj_master_atlas :
    (∀ {k m ℓ R : Nat} [NeZero k] [NeZero m] [NeZero ℓ], 2 ≤ k → 2 ≤ ℓ →
      ∀ (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool), prot.IsPure →
        prot.ComputesWithinErr (cm15Tribes k m ℓ) (1 / 3) →
        (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤
          expectedMsgCost prot (zetaTribesInputDist k m ℓ) ∧
        (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ (R : ℝ)) ∧
    (∀ {k m ℓ R : Nat} [NeZero k] [NeZero m] [NeZero ℓ], 2 ≤ k → 2 ≤ ℓ →
      ∀ (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool), prot.IsPure →
        ∀ {δ : ℝ}, 0 ≤ δ → δ < 1 / 2 → prot.ComputesWithinErr (cm15Tribes k m ℓ) δ →
        ((1 - 2 * δ) ^ 4 / 2 ^ 16 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤
          expectedMsgCost prot (zetaTribesInputDist k m ℓ) ∧
        ((1 - 2 * δ) ^ 4 / 2 ^ 16 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ (R : ℝ)) ∧
    (∀ {k ℓ R : Nat} [NeZero k] [NeZero ℓ], 2 ≤ k → 2 ≤ ℓ →
      ∀ (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool), prot.IsPure →
        prot.ComputesWithinErr (cm15Disj k ℓ) (1 / 3) →
        (1 / 2 ^ 18 : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ expectedMsgCost prot (zetaInputDist k ℓ) ∧
        (1 / 2 ^ 18 : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ (R : ℝ)) ∧
    (∀ {k m ℓ M : Nat} [NeZero k] [NeZero m] [NeZero ℓ], 2 ≤ k → 2 ≤ ℓ →
      ∀ (P : P2PPrivProto k M (Fin m → Fin ℓ → Bool)),
        P.ComputesWithinErr (cm15Tribes k m ℓ) (1 / 3) →
        (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) /
          ((Nat.clog 2 k + 2 : Nat) : ℝ) ≤ (M : ℝ)) ∧
    (∀ {k m ℓ R : Nat} [NeZero k] [NeZero m] [NeZero ℓ]
      (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool),
      (m : ℝ) * partialIC (tribesToDisjProto prot) ≤ switchedIC prot) ∧
    (∀ {k ℓ R : Nat} [NeZero k] [NeZero ℓ] (hℓ : 2 ≤ ℓ)
      (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool),
      ((ℓ - 1 : Nat) : ℝ) * partialIC (disjToDisj2Proto hℓ prot) ≤ partialIC prot) ∧
    (∀ {k R : Nat} [NeZero k], 2 ≤ k →
      ∀ (prot : CoordPrivProto k R (Fin 2 → Bool) Bool) {δ : ℝ}, δ ≤ 1 / 2 →
        prot.ComputesWithinErr (cm15Disj k 2) δ →
        ((k - 1 : ℝ) / 192) * (1 - 2 * δ) ^ 2 ≤ partialIC prot) ∧
    (∀ {k R : Nat} [NeZero k] (P : Fin k → ProbDist (LocalView R)),
      let R_exp := ∑ i : Fin k, ∑ v : LocalView R, (P i).p v * (v.1.length : ℝ)
      ∑ i : Fin k, entropy2 (P i) ≤ 2 * R_exp + (k : ℝ) * geomEnt (R_exp / (k : ℝ))) :=
  ⟨fun hk hℓ prot hp hc => theorem1_tribes_coord_lb_one_third hk hℓ prot hp hc,
   @theorem1_tribes_coord_lb_general,
   fun hk hℓ prot hp hc => corollary_disj_coord_lb_one_third hk hℓ prot hp hc,
   fun hk hℓ P hP => theorem1_tribes_p2p_lb_one_third hk hℓ P hP,
   fun prot => lemma8_tribes_to_disj_direct_sum prot,
   fun hℓ prot => theorem9_pic_disj_direct_sum hℓ prot,
   @theorem12_pic_disj2_lower_bound,
   fun P => cold_p2_concave_jensen_entropy_sum_bound P⟩

end MasterAtlas

/-! ## Section 3: Complete `[CM15-E1..E6]` + Cold-P2 Falsification & Repair Ledger -/

section FalsificationLedger

/-- **Complete `CM15` Falsification & Repair Ledger (`cm15_falsification_and_repair_ledger`):**
packages every mechanized counterexample to published intermediate claims alongside its repaired
theorem:
1. **`[CM15-E1]`:** refutes published `Fact 15` (`(1 - δ)/√2`) at `δ = 1/3` and supplies repaired
   `h²(Π(x), Π(y)) ≥ (1 - 2δ)² / 2` for all `δ ≤ 1/2`;
2. **`[CM15-E3]`:** refutes published `Lemma 19` `Eq. (38)` with `ē_i` (`1 ≠ 0` on `k = 2`) and
   supplies the repaired `e_j` global-to-local equality `lemma19_eq38_repaired_disj2`;
3. **`[CM15-E4]`:** refutes published `Eq. (52)` (`∑_i H_2(Π^i) ≤ (log_2 3) R`) at `k = 16`
   (`5 > 2 > log_2 3`), `k = 64` (`7 > 2 > log_2 3`), and all `k ≥ 3` (`log_2 k + 1 < ∑_i H_2`);
4. **`[CM15-E5]`:** proves unplanted `ipSample` columns always evaluate `Disj = false` while
   explicit `1`-planted `zetaDist` is supported on `Disj = true` (`Observation 7`, `Theorem 6`);
5. **`[CM15-E6b]`:** refutes cyclic `Eq. (39)` (`1/3 ≠ 4/9`) on a 6-state protocol while proving
   the interventional message-driven transition kernel factorization `lemma19_global_to_local_abstract`. -/
theorem cm15_falsification_and_repair_ledger :
    -- [CM15-E1] Published Fact 15 refutation at δ = 1/3 + repaired Fact 15:
    ((∃ (prot : CoordPrivProto 1 1 Bool Bool) (x y : Fin 1 → Bool),
        prot.IsPure ∧ prot.ComputesWithinErr (fun z => z 0) (1 / 3 : ℝ) ∧ x 0 ≠ y 0 ∧
        hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) <
          ((1 - (1 / 3 : ℝ)) / Real.sqrt 2) ^ 2) ∧
     (∀ {k R : Nat} {α β : Type} [Fintype β] [DecidableEq β] (prot : CoordPrivProto k R α β)
        (f : (Fin k → α) → β) {δ : ℝ}, δ ≤ 1 / 2 → prot.ComputesWithinErr f δ →
        ∀ {x y : Fin k → α}, f x ≠ f y →
          (1 - 2 * δ) ^ 2 / 2 ≤ hellingerSq (prot.transcriptDist x) (prot.transcriptDist y))) ∧
    -- [CM15-E3] Lemma 19 Eq. (38) ē_i refutation + repaired e_j equality:
    ((∃ (prot : CoordPrivProto 2 1 (Fin 2 → Bool) Bool),
        let xA := twoColInput (zeroAtTwoCol (0 : Fin 2) 1) (allOnesCol 2)
        let xB := twoColInput (zeroAtCol (0 : Fin 2)) (allOnesCol 2)
        hellingerSq (prot.transcriptDist xA) (prot.transcriptDist xB) = 1 ∧
        hellingerSq (pushDist (localViewOf prot 0) (prot.transcriptDist xA))
          (pushDist (localViewOf prot 0) (prot.transcriptDist xB)) = 0) ∧
     (∀ {k R : Nat} (prot : CoordPrivProto k R (Fin 2 → Bool) Bool) (w : Fin 2) {i j : Fin k},
        i ≠ j →
        hellingerSq (pushDist (localViewOf prot i) (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j))))
          (pushDist (localViewOf prot i) (prot.transcriptDist (plantedColInput w (zeroAtCol j)))) =
        hellingerSq (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j)))
          (prot.transcriptDist (plantedColInput w (zeroAtCol j))))) ∧
    -- [CM15-E4] Eq. (52) refutations at k = 16, k = 64, and all k ≥ 3:
    (((e4WitnessProto 16).IsPure ∧
        expectedMsgCost (e4WitnessProto 16) (diracProbDist fun _ => ()) = 1 ∧
        Real.logb 2 3 < 2 ∧ (5 : ℝ) < ∑ i : Fin 16, rvEnt (e4WitnessProto 16).allCoinsDist
          (fun c => projView i ((e4WitnessProto 16).evalTranscript (fun _ => ()) c.1 c.2))) ∧
     ((e4WitnessProto 64).IsPure ∧
        expectedMsgCost (e4WitnessProto 64) (diracProbDist fun _ => ()) = 1 ∧
        Real.logb 2 3 < 2 ∧ (7 : ℝ) < ∑ i : Fin 64, rvEnt (e4WitnessProto 64).allCoinsDist
          (fun c => projView i ((e4WitnessProto 64).evalTranscript (fun _ => ()) c.1 c.2))) ∧
     (∀ (k : Nat) [NeZero k], 3 ≤ k →
        Real.logb 2 (k : ℝ) + 1 < ∑ i : Fin k, rvEnt (e4WitnessProto k).allCoinsDist
          (fun c => projView i ((e4WitnessProto k).evalTranscript (fun _ => ()) c.1 c.2)))) ∧
    -- [CM15-E5] Unplanted ipSample always false vs. 1-planted zetaDist support:
    ((∀ (k ℓ : Nat) [NeZero k],
        probEvent (ipSampleBlockDist k ℓ) (fun t => cm15Disj k ℓ t.2.2 = true) = 0) ∧
     (∀ (k ℓ : Nat) [NeZero k] [NeZero ℓ] (s : ZetaSample k ℓ),
        0 < (zetaDist k ℓ).p s → cm15Disj k ℓ s.2.2.2 = true)) ∧
    -- [CM15-E6b] Cyclic Eq. (39) refutation (1/3 ≠ 4/9) + interventional kernel equality:
    ((∃ (prot : CoordPrivProto 1 2 Unit Bool)
        (τ : (∀ i : Fin 1, prot.Hdr i) × (Fin 2 → RoundEvent 1)),
        let D := prot.transcriptDist (fun _ => ())
        let pJoint := D.p τ
        let pIn := probEvent D (fun hτ => hτ.2 0 = .sentTo 0 true)
        let pOut := probEvent D (fun hτ => hτ.2 1 = .askedFrom 0 true)
        pJoint = 1 / 3 ∧ (pJoint / pIn) * (pJoint / pOut) = 4 / 9 ∧
        playerViewProb prot 0 () (localViewOf prot 0 τ) * coordProb prot τ = pJoint) ∧
     (∀ {k R : Nat} {α β : Type} [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k)
        (a₀ a₁ : α) (ν : ProbDist (Fin k → α)),
        hellingerSq (localMix prot i a₀ ν) (localMix prot i a₁ ν) =
          hellingerSq (globalMix prot i a₀ ν) (globalMix prot i a₁ ν))) := by
  refine ⟨⟨e1_refute_fact15_published_at_one_third, @fact15_repaired_hellinger_ge⟩,
    ⟨?_, @lemma19_eq38_repaired_disj2⟩,
    ⟨e4_refute_eq52_k16, e4_refute_eq52_k64, fun k _ hk => (e4_refute_eq52_general k hk).2.2⟩,
    ⟨fun k ℓ _ => (e5_unplanted_ipSample_always_zero k ℓ).2,
      fun k ℓ _ _ s hs => obs7_zetaDist_supported_on_ones k ℓ s hs⟩,
    ⟨?_, fun prot i a₀ a₁ ν => lemma19_global_to_local_abstract prot i a₀ a₁ ν⟩⟩
  · obtain ⟨prot, h1, h0, _⟩ := e3_refute_lemma19_eq38_with_ei
    exact ⟨prot, h1, h0⟩
  · obtain ⟨prot, τ, hJ, _, _, h49, _, hker⟩ := e6b_refute_cyclic_eq39
    exact ⟨prot, τ, hJ, h49, hker⟩

end FalsificationLedger

/-! ## Section 4: Kernel `by decide` Witnesses & Constructive `Type 0` `BMPolyTimeFn` Evaluators -/

section ConstructiveBMWitnesses

/-- Concrete kernel-checked (`by decide`) finite witnesses for `cm15Disj 2 2`, `cm15Tribes 2 2 2`,
`ipBit`, and `decodeNodeBits_natToBitsLE` at `k = 8` and `k = 16`. -/
theorem cm15_finite_kernel_witnesses :
    cm15Disj 2 2 (fun _ r => r = 1) = true ∧
    cm15Disj 2 2 (fun i r => i.1 = r.1) = false ∧
    cm15Tribes 2 2 2 (fun _ _ r => r = 0) = true ∧
    cm15Tribes 2 2 2 (fun i t r => t.1 = 0 ∧ r.1 = 0 ∨ i.1 = r.1) = false ∧
    (∀ (z : Fin 4) (b : Bool), ipBit false z z b = false ∧ ipBit true z z b = false) ∧
    decodeNodeBits (k := 8) ⟨0, by omega⟩ (natToBitsLE (Nat.clog 2 8) 5) = ⟨5, by omega⟩ ∧
    decodeNodeBits (k := 16) ⟨0, by omega⟩ (natToBitsLE (Nat.clog 2 16) 13) = ⟨13, by omega⟩ := by
  decide

/-- Extract the `n`-th bit of a `List Bool` word as a singleton word (or `[]` past end). -/
def bitAtW : Nat → List Bool → List Bool
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | n + 1, w => bitAtW n w.tail

/-- Every fixed-index projection `bitAtW n` is computable by a physical clocked `BinaryMachine`
transducer (`BMPolyTimeFn`). -/
theorem bmPolyTimeFn_bitAtW : ∀ n : Nat, BMPolyTimeFn (bitAtW n)
  | 0 => bmPolyTimeFn_headBit
  | n + 1 => (bmPolyTimeFn_comp (bmPolyTimeFn_bitAtW n) bmPolyTimeFn_tailW).of_eq fun _ => rfl

/-- Boolean predicate reading the `n`-th bit of a `List Bool` word (`false` past end). -/
def bitAtBool (n : Nat) (w : List Bool) : Bool := (bitAtW n w) == [true]

/-- Every fixed-index Boolean bit test `bitAtBool n` lies in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_bitAtBool (n : Nat) : BMPolyTimeFn (fun w => [bitAtBool n w]) :=
  bmPolyTimeFn_eq (bmPolyTimeFn_bitAtW n) (bmPolyTimeFn_const [true])

/-- Constructive `Type 0` word evaluator for `cm15Disj 2 2` on 4-bit row-major encodings
`[x 0 0, x 0 1, x 1 0, x 1 1]`. -/
def cm15Disj22WordEval (w : List Bool) : List Bool :=
  if bitAtBool 0 w then
    if bitAtBool 2 w then [true]
    else if bitAtBool 1 w then if bitAtBool 3 w then [true] else [false] else [false]
  else if bitAtBool 1 w then if bitAtBool 3 w then [true] else [false] else [false]

/-- `cm15Disj22WordEval` is computable by a clocked `BinaryMachine` transducer (`BMPolyTimeFn`,
zero `OracleRAM`). -/
theorem cm15Disj22WordEval_bmPolyTimeFn : BMPolyTimeFn cm15Disj22WordEval :=
  have hc13 : BMPolyTimeFn (fun w => if bitAtBool 1 w then if bitAtBool 3 w then [true] else [false] else [false]) :=
    bmPolyTimeFn_iteBool (bmPolyTimeFn_bitAtBool 1)
      (bmPolyTimeFn_iteBool (bmPolyTimeFn_bitAtBool 3) (bmPolyTimeFn_const [true]) (bmPolyTimeFn_const [false]))
      (bmPolyTimeFn_const [false])
  bmPolyTimeFn_iteBool (bmPolyTimeFn_bitAtBool 0)
    (bmPolyTimeFn_iteBool (bmPolyTimeFn_bitAtBool 2) (bmPolyTimeFn_const [true]) hc13) hc13

/-- Exact semantic agreement between `cm15Disj22WordEval` and `cm15Disj 2 2` on all `16` inputs. -/
theorem cm15Disj22WordEval_eq (x : Fin 2 → Fin 2 → Bool) :
    cm15Disj22WordEval [x 0 0, x 0 1, x 1 0, x 1 1] = [cm15Disj 2 2 x] := by
  have hd : cm15Disj 2 2 x = ((x 0 0 && x 1 0) || (x 0 1 && x 1 1)) := by
    rw [Bool.eq_iff_iff, cm15Disj_eq_true_iff, Fin.exists_fin_two]; simp [Fin.forall_fin_two]
  rw [hd]; dsimp only [cm15Disj22WordEval, bitAtBool, bitAtW]
  cases x 0 0 <;> cases x 0 1 <;> cases x 1 0 <;> cases x 1 1 <;> rfl

/-- Constructive `Type 0` word evaluator for `cm15Tribes 2 2 2` on 8-bit encodings
`[x 0 0 0, x 0 0 1, x 1 0 0, x 1 0 1, x 0 1 0, x 0 1 1, x 1 1 0, x 1 1 1]`. -/
def cm15Tribes222WordEval (w : List Bool) : List Bool :=
  if cm15Disj22WordEval w == [true] then
    cm15Disj22WordEval w.tail.tail.tail.tail
  else [false]

/-- `cm15Tribes222WordEval` is computable by a clocked `BinaryMachine` transducer (`BMPolyTimeFn`,
zero `OracleRAM`). -/
theorem cm15Tribes222WordEval_bmPolyTimeFn : BMPolyTimeFn cm15Tribes222WordEval := by
  have htail4 : BMPolyTimeFn (fun w : List Bool => w.tail.tail.tail.tail) :=
    bmPolyTimeFn_comp bmPolyTimeFn_tailW
      (bmPolyTimeFn_comp bmPolyTimeFn_tailW (bmPolyTimeFn_comp bmPolyTimeFn_tailW bmPolyTimeFn_tailW))
  exact bmPolyTimeFn_iteBool
    (bmPolyTimeFn_eq cm15Disj22WordEval_bmPolyTimeFn (bmPolyTimeFn_const [true]))
    (bmPolyTimeFn_comp cm15Disj22WordEval_bmPolyTimeFn htail4)
    (bmPolyTimeFn_const [false])

/-- Exact semantic agreement between `cm15Tribes222WordEval` and `cm15Tribes 2 2 2` on all `256`
inputs. -/
theorem cm15Tribes222WordEval_eq (x : Fin 2 → Fin 2 → Fin 2 → Bool) :
    cm15Tribes222WordEval [x 0 0 0, x 0 0 1, x 1 0 0, x 1 0 1, x 0 1 0, x 0 1 1, x 1 1 0, x 1 1 1] =
      [cm15Tribes 2 2 2 x] := by
  have h0 : cm15Disj22WordEval
      [x 0 0 0, x 0 0 1, x 1 0 0, x 1 0 1, x 0 1 0, x 0 1 1, x 1 1 0, x 1 1 1] =
      [cm15Disj 2 2 (fun p r => x p 0 r)] := by
    have heq := cm15Disj22WordEval_eq (fun p r => x p 0 r)
    simpa [cm15Disj22WordEval, bitAtBool, bitAtW] using heq
  have h1 := cm15Disj22WordEval_eq (fun p r => x p 1 r)
  unfold cm15Tribes222WordEval; rw [h0]
  change (if ([cm15Disj 2 2 fun p r => x p 0 r] == [true]) = true
    then cm15Disj22WordEval [x 0 1 0, x 0 1 1, x 1 1 0, x 1 1 1] else [false]) = _
  rw [h1]
  have hT : cm15Tribes 2 2 2 x =
      (cm15Disj 2 2 (fun p r => x p 0 r) && cm15Disj 2 2 (fun p r => x p 1 r)) := by
    rw [Bool.eq_iff_iff]; unfold cm15Tribes; rw [List.all_eq_true]; simp [Fin.forall_fin_two]
  rw [hT]; cases cm15Disj 2 2 (fun p r => x p 0 r) <;> cases cm15Disj 2 2 (fun p r => x p 1 r) <;> rfl

end ConstructiveBMWitnesses

/-! ## Section 5: Live Peano-Free Cross-Corpus Bridges (`Dinur23`, `KPW21`, Yao Minimax, 4-Barriers) -/

section CrossCorpusBridges

/-- **Live Peano-Free Cross-Corpus Bridges (`cm15_dinur23_kpw21_and_comm_bridges`):** connects
`CM15` directly to four Peano-free pillars across the repository:
1. **`Dinur23HellingerAndMissingElementCore`:** Hellinger--TV, data processing, and binary-mixture
   mutual-information bounds underpinning `CM15` `Lemmas 16–19` and `Claim 20`;
2. **`KPW21CleanProtocolDisjointnessCore` & `KPW21MostlyDisjStreamingAtlas`:** simultaneous clean
   simulation (`Lemma 14`), observation = TV (`Lemma 15`), and multiparty `MostlyDISJ` bounds;
3. **`RandomizedQueryAndCommCore`:** two-party Yao minimax (`R_ε^{cc} ↔ D_{ν,ε}^{cc}`) specialized
   directly to two-party `cm15Tribes 2 m ℓ` alongside `CM15`'s `k = 2` coordinator lower bound;
4. **Constructive Choice-Free Circuit Barriers (`GrandBarrierSynthesis`):** Shannon diagonal
   non-uniform separation and constructive infinitely-often circuit lower bounds. -/
theorem cm15_dinur23_kpw21_and_comm_bridges :
    -- (1) Dinur23 Hellinger & mutual-information engine:
    ((∀ {Ω : Type} [Fintype Ω] (P Q : ProbDist Ω),
        tvDist P Q ^ 2 ≤ 2 * hellingerSq P Q ∧
        hellingerSq P Q ≤ mutualInfo2 (binaryMixtureJoint P Q)) ∧
     (∀ {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (P Q : ProbDist Ω) (K : Ω → ProbDist Ω'),
        hellingerSq (bindProbDist P K) (bindProbDist Q K) ≤ hellingerSq P Q)) ∧
    -- (2) KPW21 clean simulation & multiparty MostlyDISJ companion:
    ((∀ {k : Nat} (prot : PrivCoinProtocol k Bool) (x : Fin k → Bool),
        mapProbDist Prod.fst (cleanSimDist prot x) = prot.transcriptDist x) ∧
     (∀ {k : Nat} (P : PubCoinProtocol k Bool) (i : Fin k),
        pubObsProb P i =
          PNP.AGGM25LocalCouplingCore.tvDist
            (fullTranscriptDist P (zeroInput k)) (fullTranscriptDist P (basisInput i)))) ∧
    -- (3) RandomizedQueryAndCommCore two-party Yao minimax on Tribes_{m,ℓ,2}:
    (∀ (m ℓ c : Nat) (ε : ℝ),
      let F : (Fin m → Fin ℓ → Bool) → (Fin m → Fin ℓ → Bool) → Bool :=
        fun x y => cm15Tribes 2 m ℓ (Fin.cases x fun _ => y)
      HasRandCCCost F ε c ↔ ∀ ν : InputDist ((Fin m → Fin ℓ → Bool) × (Fin m → Fin ℓ → Bool)),
        HasDistCCCost F ν ε c) ∧
    -- (4) Peano-free constructive circuit-separation anchors & clocked BM evaluators:
    (BMPolyTimeFn cm15Disj22WordEval ∧ BMPolyTimeFn cm15Tribes222WordEval ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c k N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k)) :=
  ⟨⟨fun P Q => ⟨tvDist_sq_le_two_mul_hellingerSq P Q, prop3_hellinger_le_mutualInfo2 P Q⟩,
    fun P Q K => hellingerSq_bindProbDist_le P Q K⟩,
   ⟨fun prot x => kpw21_lemma14_simultaneous_clean_sim prot x,
    fun P i => kpw21_lemma15_pub_obs_eq_tv P i⟩,
   fun m ℓ c ε => minimax_randCC_iff_distCC
     (fun x y => cm15Tribes 2 m ℓ (Fin.cases x fun _ => y)) ε c,
   ⟨cm15Disj22WordEval_bmPolyTimeFn, cm15Tribes222WordEval_bmPolyTimeFn,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    fun c k N₀ => (PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.2 c k).2 N₀⟩⟩

end CrossCorpusBridges

/-! ## Section 6: Single Isolated `Peano`-Consistency Capstone -/

section PeanoConsistencyCapstone

/-- **`CM15` Message-Passing `Tribes` & Four-Barrier Capstone:**
the unique declaration across all four `CM15` modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free `CM15`
coordinator and point-to-point `Tribes_{m,ℓ,k}` lower bounds and falsification-repair ledger with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (Relativization, Natural Proofs,
Indirect-Diagonalization, and Williams/Meta-Complexity barriers). -/
theorem cm15_message_passing_tribes_and_four_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {k m ℓ R : Nat} [NeZero k] [NeZero m] [NeZero ℓ], 2 ≤ k → 2 ≤ ℓ →
        ∀ (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool), prot.IsPure →
          prot.ComputesWithinErr (cm15Tribes k m ℓ) (1 / 3) →
          (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) ≤ (R : ℝ)) ∧
     (∀ {k m ℓ M : Nat} [NeZero k] [NeZero m] [NeZero ℓ], 2 ≤ k → 2 ≤ ℓ →
        ∀ (P : P2PPrivProto k M (Fin m → Fin ℓ → Bool)),
          P.ComputesWithinErr (cm15Tribes k m ℓ) (1 / 3) →
          (1 / 2 ^ 18 : ℝ) * (m : ℝ) * ((ℓ - 1 : Nat) : ℝ) * (k : ℝ) /
            ((Nat.clog 2 k + 2 : Nat) : ℝ) ≤ (M : ℝ)) ∧
     BMPolyTimeFn cm15Tribes222WordEval) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hk hℓ prot hp hc => (theorem1_tribes_coord_lb_one_third hk hℓ prot hp hc).2,
    fun hk hℓ P hP => theorem1_tribes_p2p_lb_one_third hk hℓ P hP,
    cm15Tribes222WordEval_bmPolyTimeFn⟩,
    ⟨⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩,
     cm15_dinur23_kpw21_and_comm_bridges.2.2.2.2.2.1⟩⟩

end PeanoConsistencyCapstone

end PNP.CM15MessagePassingTribesAtlas
