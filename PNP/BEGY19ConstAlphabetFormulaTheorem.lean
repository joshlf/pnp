/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KRWBlockCompositionCore
import PNP.BEGY19ParityKWConverseCore
import PNP.BEGY19ConstAlphabetCodingTheorem
import PNP.BEGY19ConstAlphabetFormulaCore

/-!
# Reverse KLR, Appendix A `Reach`, & Main Optimal `(1/5 - 2ε)` Formula Theorem (`BEGY '19 §6` & `App. A`)

This module completes Section 6 and Appendix A of Mark Braverman, Klim Efremenko, Ran Gelles,
and Michael A. Yitayew, *Optimal Short-Circuit Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137,
pp. 10:1–10:22, `https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`):

1. **Reverse KLR Transform (`Prop 6.9`, `Lem 6.10`) & `CommProtocol → BinAltProto`:**
   - Converts any binary `CommProtocol` of depth `d` into a strictly alternating `BinAltProto`
     of length `2 * d` (`commToBinAlt`), and compiles any `(a, b)`-resilient `FeedbackProto` for
     `KW(f)` (with or without leaf local decoders) into a constant-fan-in `(a, b)`-resilient
     `KFormula n` (`begy_prop_6_9_and_lemma_6_10`).
2. **Appendix A `Reach(Φ, p, a, b)` (`Claim A.2`, `Thm A.3`, `P07`) & Main `Theorem 6.11` / `Theorem 1.1`:**
   - Formalizes operational reachability `ExecReaches` and computable DP `Reach`, proves exact
     soundness/completeness (`begy_claim_A_2`, `begy_theorem_A_3`), certifies the `AND₂` `P07`
     witness by `decide`, and unites `SpiraFormulaBalancing` + `begy_theorem_5_3_eps` + reverse
     KLR into **`begy_theorem_6_11` / `begy_theorem_1_1`**.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19ConstAlphabetFormulaTheorem

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula CommProtocol SolvesKW mem_allAssignments spira_deMorgan_balance
   deMorganToKW deMorganToKW_depth deMorganToKW_solves)
open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore (Party BinAltProto)
open PNP.BEGY19ConstAlphabetCodingTheorem
  (SmallMsg SmallEntry fintype_card_smallMsg ceilDiv chooseSmallC chooseSmallC_ge_four
   chooseSmallC_mul_bound sharedDecodeSmall alg34ToFeedbackProto begy_theorem_5_3_eps)
open PNP.BEGY19ConstAlphabetFormulaCore

/-! ## Section 3: Reverse KLR Transform (`Prop 6.9`, `Lem 6.10`) & `CommProtocol → BinAltProto` -/

private def commStep {X Y Out : Type} :
    CommProtocol X Y Out → List Bool → CommProtocol X Y Out
  | p, [] => p
  | p, [_] => p
  | .leaf o, _ :: _ :: _ => .leaf o
  | .alice _ onF onT, bA :: _ :: rest => commStep (if bA then onT else onF) rest
  | .bob _ onF onT, _ :: bB :: rest => commStep (if bB then onT else onF) rest

@[simp] private theorem commStep_leaf {X Y Out : Type} (o : Out) :
    ∀ s : List Bool, commStep (.leaf o : CommProtocol X Y Out) s = .leaf o
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

private theorem commStep_append_even {X Y Out : Type} :
    ∀ (base : List Bool) (π : CommProtocol X Y Out) (suf : List Bool),
      base.length % 2 = 0 →
      commStep π (base ++ suf) = commStep (commStep π base) suf
  | [], _, _, _ => rfl
  | [_], _, _, hev => by simp at hev
  | bA :: bB :: rest, π, suf, hev => by
      have hrest : rest.length % 2 = 0 := by simp at hev; omega
      cases π with
      | leaf o => simp
      | alice _ onF onT =>
          simpa [List.cons_append, commStep] using
            commStep_append_even rest (if bA then onT else onF) suf hrest
      | bob _ onF onT =>
          simpa [List.cons_append, commStep] using
            commStep_append_even rest (if bB then onT else onF) suf hrest

private def commLeafOut {X Y Out : Type} : CommProtocol X Y Out → Out
  | .leaf o => o
  | .alice _ onF _ => commLeafOut onF
  | .bob _ onF _ => commLeafOut onF

/-- Compile a standard binary `CommProtocol` of depth `d` into a strictly alternating
`BinAltProto` of length `2 * d`. -/
def commToBinAlt {X Y Out : Type} (π : CommProtocol X Y Out) : BinAltProto X Y Out where
  len := 2 * π.depth
  aliceBit x t := match commStep π t with | .alice bit _ _ => bit x | _ => false
  bobBit y t := match commStep π t with | .bob bit _ _ => bit y | _ => false
  decode t := commLeafOut (commStep π t)

private theorem commToBinAlt_walk {X Y Out : Type} (π : CommProtocol X Y Out)
    (x : X) (y : Y) :
    ∀ (u : CommProtocol X Y Out) (k : Nat),
      k + u.depth ≤ π.depth →
      commStep π ((commToBinAlt π).transcriptPrefix x y (2 * k)) = u →
      commStep π ((commToBinAlt π).transcriptPrefix x y (2 * π.depth)) = .leaf (u.run x y)
  | .leaf o, k, hk, hbase => by
      have hk2 : 2 * k ≤ (commToBinAlt π).len := by dsimp [commToBinAlt]; omega
      have htake := BinAltProto.transcriptPrefix_take (commToBinAlt π) x y hk2
      have hmin : min (2 * k) (commToBinAlt π).len = 2 * k := Nat.min_eq_left hk2
      rw [hmin] at htake
      let full := (commToBinAlt π).transcriptPrefix x y (2 * π.depth)
      have hfull_eq : full = (commToBinAlt π).transcriptPrefix x y (2 * k) ++ full.drop (2 * k) := by
        dsimp only [full]
        rw [htake]
        exact (List.take_append_drop (2 * k) full).symm
      have hlen : ((commToBinAlt π).transcriptPrefix x y (2 * k)).length = 2 * k := by
        rw [BinAltProto.transcriptPrefix_length]; dsimp [commToBinAlt]; omega
      dsimp only [full] at hfull_eq
      rw [hfull_eq, commStep_append_even _ π _ (by rw [hlen]; omega), hbase, commStep_leaf]
      rfl
  | .alice bit onF onT, k, hk, hbase => by
      have hk_lt : k < π.depth := by dsimp [CommProtocol.depth] at hk; omega
      let π₀ := commToBinAlt π
      let t0 := π₀.transcriptPrefix x y (2 * k)
      have hlen0 : t0.length = 2 * k := by
        dsimp only [t0]
        rw [BinAltProto.transcriptPrefix_length]
        dsimp [π₀, commToBinAlt]
        omega
      have hlt0 : t0.length < π₀.len := by dsimp [π₀, commToBinAlt]; omega
      have hev0' : (t0.length % 2 == 0) = true := decide_eq_true (by omega)
      have ht1 : π₀.transcriptPrefix x y (2 * k + 1) = t0 ++ [bit x] := by
        dsimp only [BinAltProto.transcriptPrefix, BinAltProto.stepTranscript]
        change (if t0.length < π₀.len then
            if (t0.length % 2 == 0) then t0 ++ [π₀.aliceBit x t0] else t0 ++ [π₀.bobBit y t0]
          else t0) = t0 ++ [bit x]
        simp only [hlt0, hev0', ↓reduceIte]
        have hal : π₀.aliceBit x t0 = bit x := by
          change (match commStep π t0 with | .alice b _ _ => b x | _ => false) = bit x
          rw [hbase]
        rw [hal]
      let t1 := π₀.transcriptPrefix x y (2 * k + 1)
      have hlen1 : t1.length = 2 * k + 1 := by
        dsimp only [t1]
        rw [ht1, List.length_append, List.length_singleton, hlen0]
      have hlt1 : t1.length < π₀.len := by
        rw [hlen1]; dsimp [π₀, commToBinAlt]; omega
      have hstep1 : commStep π t1 = .alice bit onF onT := by
        dsimp only [t1]
        rw [ht1, commStep_append_even t0 π [bit x] (by omega), hbase]
        rfl
      have hodd : (t1.length % 2 == 0) = false := decide_eq_false (by omega)
      have ht2 : π₀.transcriptPrefix x y (2 * (k + 1)) = t0 ++ [bit x, false] := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        dsimp only [BinAltProto.transcriptPrefix, BinAltProto.stepTranscript]
        change (if t1.length < π₀.len then
            if (t1.length % 2 == 0) then t1 ++ [π₀.aliceBit x t1] else t1 ++ [π₀.bobBit y t1]
          else t1) = t0 ++ [bit x, false]
        simp only [hlt1, hodd, Bool.false_eq_true, ↓reduceIte]
        have hbob : π₀.bobBit y t1 = false := by
          change (match commStep π t1 with | .bob b _ _ => b y | _ => false) = false
          rw [hstep1]
        rw [hbob]
        dsimp only [t1]
        rw [ht1, List.append_assoc]
        rfl
      have hbase2 : commStep π (π₀.transcriptPrefix x y (2 * (k + 1))) =
          (if bit x then onT else onF) := by
        rw [ht2, commStep_append_even t0 π [bit x, false] (by omega), hbase]
        rfl
      cases hbx : bit x <;> rw [hbx] at hbase2
      · have hk' : (k + 1) + onF.depth ≤ π.depth := by dsimp [CommProtocol.depth] at hk; omega
        simpa [CommProtocol.run, hbx] using
          commToBinAlt_walk π x y onF (k + 1) hk' (by simpa using hbase2)
      · have hk' : (k + 1) + onT.depth ≤ π.depth := by dsimp [CommProtocol.depth] at hk; omega
        simpa [CommProtocol.run, hbx] using
          commToBinAlt_walk π x y onT (k + 1) hk' (by simpa using hbase2)
  | .bob bit onF onT, k, hk, hbase => by
      have hk_lt : k < π.depth := by dsimp [CommProtocol.depth] at hk; omega
      let π₀ := commToBinAlt π
      let t0 := π₀.transcriptPrefix x y (2 * k)
      have hlen0 : t0.length = 2 * k := by
        dsimp only [t0]
        rw [BinAltProto.transcriptPrefix_length]
        dsimp [π₀, commToBinAlt]
        omega
      have hlt0 : t0.length < π₀.len := by dsimp [π₀, commToBinAlt]; omega
      have hev0' : (t0.length % 2 == 0) = true := decide_eq_true (by omega)
      have ht1 : π₀.transcriptPrefix x y (2 * k + 1) = t0 ++ [false] := by
        dsimp only [BinAltProto.transcriptPrefix, BinAltProto.stepTranscript]
        change (if t0.length < π₀.len then
            if (t0.length % 2 == 0) then t0 ++ [π₀.aliceBit x t0] else t0 ++ [π₀.bobBit y t0]
          else t0) = t0 ++ [false]
        simp only [hlt0, hev0', ↓reduceIte]
        have hal : π₀.aliceBit x t0 = false := by
          change (match commStep π t0 with | .alice b _ _ => b x | _ => false) = false
          rw [hbase]
        rw [hal]
      let t1 := π₀.transcriptPrefix x y (2 * k + 1)
      have hlen1 : t1.length = 2 * k + 1 := by
        dsimp only [t1]
        rw [ht1, List.length_append, List.length_singleton, hlen0]
      have hlt1 : t1.length < π₀.len := by
        rw [hlen1]; dsimp [π₀, commToBinAlt]; omega
      have hstep1 : commStep π t1 = .bob bit onF onT := by
        dsimp only [t1]
        rw [ht1, commStep_append_even t0 π [false] (by omega), hbase]
        rfl
      have hodd : (t1.length % 2 == 0) = false := decide_eq_false (by omega)
      have ht2 : π₀.transcriptPrefix x y (2 * (k + 1)) = t0 ++ [false, bit y] := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        dsimp only [BinAltProto.transcriptPrefix, BinAltProto.stepTranscript]
        change (if t1.length < π₀.len then
            if (t1.length % 2 == 0) then t1 ++ [π₀.aliceBit x t1] else t1 ++ [π₀.bobBit y t1]
          else t1) = t0 ++ [false, bit y]
        simp only [hlt1, hodd, Bool.false_eq_true, ↓reduceIte]
        have hbob : π₀.bobBit y t1 = bit y := by
          change (match commStep π t1 with | .bob b _ _ => b y | _ => false) = bit y
          rw [hstep1]
        rw [hbob]
        dsimp only [t1]
        rw [ht1, List.append_assoc]
        rfl
      have hbase2 : commStep π (π₀.transcriptPrefix x y (2 * (k + 1))) =
          (if bit y then onT else onF) := by
        rw [ht2, commStep_append_even t0 π [false, bit y] (by omega), hbase]
        rfl
      cases hby : bit y <;> rw [hby] at hbase2
      · have hk' : (k + 1) + onF.depth ≤ π.depth := by dsimp [CommProtocol.depth] at hk; omega
        simpa [CommProtocol.run, hby] using
          commToBinAlt_walk π x y onF (k + 1) hk' (by simpa using hbase2)
      · have hk' : (k + 1) + onT.depth ≤ π.depth := by dsimp [CommProtocol.depth] at hk; omega
        simpa [CommProtocol.run, hby] using
          commToBinAlt_walk π x y onT (k + 1) hk' (by simpa using hbase2)

/-- `commToBinAlt π` computes `(commToBinAlt π).run x y = π.run x y` in exact length `2 * π.depth`. -/
theorem commToBinAlt_spec {X Y Out : Type} (π : CommProtocol X Y Out) :
    (commToBinAlt π).len = 2 * π.depth ∧
    ∀ (x : X) (y : Y), (commToBinAlt π).run x y = π.run x y := by
  refine ⟨rfl, fun x y => ?_⟩
  dsimp only [BinAltProto.run, BinAltProto.transcript, commToBinAlt]
  change commLeafOut (commStep π ((commToBinAlt π).transcriptPrefix x y (2 * π.depth))) = π.run x y
  rw [commToBinAlt_walk π x y π 0 (by omega) rfl]
  rfl

private def firstTrue? {n : Nat} (P : Assignment n → Bool) : Option (Assignment n) :=
  (allAssignments n).find? P

private theorem firstTrue?_none {n : Nat} {P : Assignment n → Bool}
    (h : firstTrue? P = none) (x : Assignment n) : P x = false :=
  Bool.eq_false_iff.mpr (List.find?_eq_none.mp h x (mem_allAssignments x))

private theorem firstTrue?_some {n : Nat} {P : Assignment n → Bool}
    {x₀ : Assignment n} (h : firstTrue? P = some x₀) : P x₀ = true :=
  List.find?_some h

private theorem execFrom_congr_eq {X Y Sigma Out : Type} [DecidableEq Sigma] :
    ∀ (u : FeedbackProto X Y Sigma Out) (E₁ E₂ : NoisePattern Sigma) (x : X) (y : Y)
      (hist : List Sigma) (a b : Nat),
      (∀ q : List Sigma, q.take hist.length = hist → E₁ q = E₂ q) →
      u.execFrom E₁ x y hist = u.execFrom E₂ x y hist ∧
      (u.IsPathABBudget E₁ a b hist ↔ u.IsPathABBudget E₂ a b hist)
  | .leaf _, _, _, _, _, _, _, _, _ => ⟨rfl, Iff.rfl⟩
  | .alice send next, E₁, E₂, x, y, hist, a, b, hcongr => by
      have h0 : E₁ hist = E₂ hist := hcongr hist (List.take_length)
      have hstep : ∀ σ (a' b' : Nat),
          (next σ).execFrom E₁ x y (hist ++ [σ]) = (next σ).execFrom E₂ x y (hist ++ [σ]) ∧
          ((next σ).IsPathABBudget E₁ a' b' (hist ++ [σ]) ↔
            (next σ).IsPathABBudget E₂ a' b' (hist ++ [σ])) := by
        intro σ a' b'
        refine execFrom_congr_eq (next σ) E₁ E₂ x y (hist ++ [σ]) a' b' fun q hq => ?_
        apply hcongr q
        have htk := congrArg (List.take hist.length) hq
        rw [List.take_take, List.length_append, List.length_singleton,
          Nat.min_eq_left (Nat.le_succ _), List.take_left] at htk
        exact htk
      constructor
      · dsimp only [FeedbackProto.execFrom]
        rw [h0]
        cases E₂ hist with
        | none => rw [(hstep (send x) a b).1]
        | some σ' => rw [(hstep σ' a b).1]
      · simp only [FeedbackProto.IsPathABBudget, h0]
        cases E₂ hist with
        | none => exact forall_congr' fun σ => (hstep σ a b).2
        | some σ' =>
            dsimp only
            exact and_congr Iff.rfl (and_congr (hstep σ' (a - 1) b).2
              (forall_congr' fun σ => imp_congr_right fun _ => (hstep σ a b).2))
  | .bob send next, E₁, E₂, x, y, hist, a, b, hcongr => by
      have h0 : E₁ hist = E₂ hist := hcongr hist (List.take_length)
      have hstep : ∀ σ (a' b' : Nat),
          (next σ).execFrom E₁ x y (hist ++ [σ]) = (next σ).execFrom E₂ x y (hist ++ [σ]) ∧
          ((next σ).IsPathABBudget E₁ a' b' (hist ++ [σ]) ↔
            (next σ).IsPathABBudget E₂ a' b' (hist ++ [σ])) := by
        intro σ a' b'
        refine execFrom_congr_eq (next σ) E₁ E₂ x y (hist ++ [σ]) a' b' fun q hq => ?_
        apply hcongr q
        have htk := congrArg (List.take hist.length) hq
        rw [List.take_take, List.length_append, List.length_singleton,
          Nat.min_eq_left (Nat.le_succ _), List.take_left] at htk
        exact htk
      constructor
      · dsimp only [FeedbackProto.execFrom]
        rw [h0]
        cases E₂ hist with
        | none => rw [(hstep (send y) a b).1]
        | some σ' => rw [(hstep σ' a b).1]
      · simp only [FeedbackProto.IsPathABBudget, h0]
        cases E₂ hist with
        | none => exact forall_congr' fun σ => (hstep σ a b).2
        | some σ' =>
            dsimp only
            exact and_congr Iff.rfl (and_congr (hstep σ' a (b - 1)).2
              (forall_congr' fun σ => imp_congr_right fun _ => (hstep σ a b).2))

private theorem isPathABBudget_of_none_all {X Y Sigma Out : Type} [DecidableEq Sigma] :
    ∀ (u : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (a b : Nat) (hist : List Sigma),
      (∀ q : List Sigma, q.take hist.length = hist → E q = none) →
      u.IsPathABBudget E a b hist
  | .leaf _, _, _, _, _, _ => trivial
  | .alice _ next, E, a, b, hist, hnone => by
      have h0 : E hist = none := hnone hist List.take_length
      simp only [FeedbackProto.IsPathABBudget, h0]
      intro σ
      refine isPathABBudget_of_none_all (next σ) E a b (hist ++ [σ]) fun q hq => hnone q ?_
      have htk := congrArg (List.take hist.length) hq
      rw [List.take_take, List.length_append, List.length_singleton,
        Nat.min_eq_left (Nat.le_succ _), List.take_left] at htk
      exact htk
  | .bob _ next, E, a, b, hist, hnone => by
      have h0 : E hist = none := hnone hist List.take_length
      simp only [FeedbackProto.IsPathABBudget, h0]
      intro σ
      refine isPathABBudget_of_none_all (next σ) E a b (hist ++ [σ]) fun q hq => hnone q ?_
      have htk := congrArg (List.take hist.length) hq
      rw [List.take_take, List.length_append, List.length_singleton,
        Nat.min_eq_left (Nat.le_succ _), List.take_left] at htk
      exact htk

private theorem isPathABBudget_noNoise {X Y Sigma Out : Type} [DecidableEq Sigma]
    (u : FeedbackProto X Y Sigma Out) (a b : Nat) (hist : List Sigma) :
    u.IsPathABBudget (noNoise Sigma) a b hist :=
  isPathABBudget_of_none_all u (noNoise Sigma) a b hist (fun _ _ => rfl)

private theorem isPathABBudget_mono {X Y Sigma Out : Type} :
    ∀ {u : FeedbackProto X Y Sigma Out} {E : NoisePattern Sigma}
      {a₁ a₂ b₁ b₂ : Nat} {hist : List Sigma},
      u.IsPathABBudget E a₁ b₁ hist → a₁ ≤ a₂ → b₁ ≤ b₂ → u.IsPathABBudget E a₂ b₂ hist
  | .leaf _, _, _, _, _, _, _, _, _, _ => trivial
  | .alice _ next, E, a₁, a₂, b₁, b₂, hist, h, ha, hb => by
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h ⊢
          intro σ
          exact isPathABBudget_mono (h σ) ha hb
      | some σ' =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h ⊢
          refine ⟨by omega, isPathABBudget_mono h.2.1 (by omega) hb, fun σ hne =>
            isPathABBudget_mono (h.2.2 σ hne) ha hb⟩
  | .bob _ next, E, a₁, a₂, b₁, b₂, hist, h, ha, hb => by
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h ⊢
          intro σ
          exact isPathABBudget_mono (h σ) ha hb
      | some σ' =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h ⊢
          refine ⟨by omega, isPathABBudget_mono h.2.1 ha (by omega), fun σ hne =>
            isPathABBudget_mono (h.2.2 σ hne) ha hb⟩

private def ProtoReachable {X Y Sigma Out : Type} [DecidableEq Sigma]
    (root : FeedbackProto X Y Sigma Out) (hist : List Sigma)
    (u : FeedbackProto X Y Sigma Out) (costA : X → Nat) (costB : Y → Nat) : Prop :=
  ∀ (x : X) (y : Y) (Ec : NoisePattern Sigma) (remA remB : Nat),
    u.IsPathABBudget Ec remA remB hist →
    ∃ E : NoisePattern Sigma,
      root.IsPathABBudget E (costA x + remA) (costB y + remB) [] ∧
      (root.execFrom E x y []).1 = (u.execFrom Ec x y hist).1

private theorem protoReachable_root {X Y Sigma Out : Type} [DecidableEq Sigma]
    (root : FeedbackProto X Y Sigma Out) :
    ProtoReachable root [] root (fun _ => 0) (fun _ => 0) := by
  intro x y Ec remA remB hbud
  exact ⟨Ec, by simpa using hbud, rfl⟩

private theorem protoReachable_alice_step {X Y Sigma Out : Type} [DecidableEq Sigma]
    {root : FeedbackProto X Y Sigma Out} {hist : List Sigma}
    {send : X → Sigma} {next : Sigma → FeedbackProto X Y Sigma Out}
    {costA : X → Nat} {costB : Y → Nat}
    (hreach : ProtoReachable root hist (.alice send next) costA costB) (σ : Sigma) :
    ProtoReachable root (hist ++ [σ]) (next σ)
      (fun x => if send x = σ then costA x else costA x + 1) costB := by
  intro x y Ec remA remB hEc
  let E_u : NoisePattern Sigma := fun q =>
    if q = hist then (if send x = σ then none else some σ)
    else if q.take (hist.length + 1) = hist ++ [σ] then Ec q else none
  have hExt : ∀ q, q.take (hist ++ [σ]).length = hist ++ [σ] → E_u q = Ec q := by
    intro q hq
    have hqlen : q.length ≥ hist.length + 1 := by
      have := congrArg List.length hq
      rw [List.length_take, List.length_append, List.length_singleton] at this
      omega
    have hne : q ≠ hist := by intro hqh; rw [hqh] at hqlen; omega
    dsimp only [E_u]
    simp only [hne, ↓reduceIte]
    rw [List.length_append, List.length_singleton] at hq
    simp only [hq, ↓reduceIte]
  have hExtOff : ∀ τ, τ ≠ σ → ∀ q, q.take (hist ++ [τ]).length = hist ++ [τ] →
      E_u q = none := by
    intro τ hne q hq
    have hqlen : q.length ≥ hist.length + 1 := by
      have := congrArg List.length hq
      rw [List.length_take, List.length_append, List.length_singleton] at this
      omega
    have hqne : q ≠ hist := by intro hqh; rw [hqh] at hqlen; omega
    have hqne2 : q.take (hist.length + 1) ≠ hist ++ [σ] := by
      intro heq
      rw [List.length_append, List.length_singleton] at hq
      rw [hq] at heq
      have hlast := List.append_cancel_left heq
      cases hlast
      exact hne rfl
    dsimp only [E_u]
    simp [hqne, hqne2]
  have hcon := execFrom_congr_eq (next σ) E_u Ec x y (hist ++ [σ]) remA remB hExt
  have hBud_u : (FeedbackProto.alice send next).IsPathABBudget E_u
      ((if send x = σ then 0 else 1) + remA) remB hist := by
    by_cases hs : send x = σ
    · have h0 : E_u hist = none := by simp [E_u, hs]
      simp only [FeedbackProto.IsPathABBudget, h0]
      intro τ
      by_cases hτ : τ = σ
      · subst hτ; simp only [hs, ↓reduceIte, Nat.zero_add]; exact hcon.2.mpr hEc
      · exact isPathABBudget_of_none_all (next τ) E_u _ remB _ (hExtOff τ hτ)
    · have h0 : E_u hist = some σ := by simp [E_u, hs]
      simp only [FeedbackProto.IsPathABBudget, h0]
      refine ⟨by simp [hs], ?_, ?_⟩
      · have hsub : (if send x = σ then 0 else 1) + remA - 1 = remA := by simp [hs]
        rw [hsub]
        exact hcon.2.mpr hEc
      · intro τ hτ
        exact isPathABBudget_of_none_all (next τ) E_u _ remB _ (hExtOff τ hτ)
  obtain ⟨E, hEbud, hErun⟩ := hreach x y E_u ((if send x = σ then 0 else 1) + remA) remB hBud_u
  have hsum : costA x + ((if send x = σ then 0 else 1) + remA) =
      (if send x = σ then costA x else costA x + 1) + remA := by
    split_ifs <;> omega
  rw [hsum] at hEbud
  refine ⟨E, hEbud, ?_⟩
  rw [hErun]
  dsimp only [FeedbackProto.execFrom]
  by_cases hs : send x = σ
  · have h0 : E_u hist = none := by simp [E_u, hs]
    rw [h0, hs]
    rw [hcon.1]
  · have h0 : E_u hist = some σ := by simp [E_u, hs]
    rw [h0]
    rw [hcon.1]

private theorem protoReachable_bob_step {X Y Sigma Out : Type} [DecidableEq Sigma]
    {root : FeedbackProto X Y Sigma Out} {hist : List Sigma}
    {send : Y → Sigma} {next : Sigma → FeedbackProto X Y Sigma Out}
    {costA : X → Nat} {costB : Y → Nat}
    (hreach : ProtoReachable root hist (.bob send next) costA costB) (σ : Sigma) :
    ProtoReachable root (hist ++ [σ]) (next σ)
      costA (fun y => if send y = σ then costB y else costB y + 1) := by
  intro x y Ec remA remB hEc
  let E_u : NoisePattern Sigma := fun q =>
    if q = hist then (if send y = σ then none else some σ)
    else if q.take (hist.length + 1) = hist ++ [σ] then Ec q else none
  have hExt : ∀ q, q.take (hist ++ [σ]).length = hist ++ [σ] → E_u q = Ec q := by
    intro q hq
    have hqlen : q.length ≥ hist.length + 1 := by
      have := congrArg List.length hq
      rw [List.length_take, List.length_append, List.length_singleton] at this
      omega
    have hne : q ≠ hist := by intro hqh; rw [hqh] at hqlen; omega
    dsimp only [E_u]
    simp only [hne, ↓reduceIte]
    rw [List.length_append, List.length_singleton] at hq
    simp only [hq, ↓reduceIte]
  have hExtOff : ∀ τ, τ ≠ σ → ∀ q, q.take (hist ++ [τ]).length = hist ++ [τ] →
      E_u q = none := by
    intro τ hne q hq
    have hqlen : q.length ≥ hist.length + 1 := by
      have := congrArg List.length hq
      rw [List.length_take, List.length_append, List.length_singleton] at this
      omega
    have hqne : q ≠ hist := by intro hqh; rw [hqh] at hqlen; omega
    have hqne2 : q.take (hist.length + 1) ≠ hist ++ [σ] := by
      intro heq
      rw [List.length_append, List.length_singleton] at hq
      rw [hq] at heq
      have hlast := List.append_cancel_left heq
      cases hlast
      exact hne rfl
    dsimp only [E_u]
    simp [hqne, hqne2]
  have hcon := execFrom_congr_eq (next σ) E_u Ec x y (hist ++ [σ]) remA remB hExt
  have hBud_u : (FeedbackProto.bob send next).IsPathABBudget E_u
      remA ((if send y = σ then 0 else 1) + remB) hist := by
    by_cases hs : send y = σ
    · have h0 : E_u hist = none := by simp [E_u, hs]
      simp only [FeedbackProto.IsPathABBudget, h0]
      intro τ
      by_cases hτ : τ = σ
      · subst hτ; simp only [hs, ↓reduceIte, Nat.zero_add]; exact hcon.2.mpr hEc
      · exact isPathABBudget_of_none_all (next τ) E_u remA _ _ (hExtOff τ hτ)
    · have h0 : E_u hist = some σ := by simp [E_u, hs]
      simp only [FeedbackProto.IsPathABBudget, h0]
      refine ⟨by simp [hs], ?_, ?_⟩
      · have hsub : (if send y = σ then 0 else 1) + remB - 1 = remB := by simp [hs]
        rw [hsub]
        exact hcon.2.mpr hEc
      · intro τ hτ
        exact isPathABBudget_of_none_all (next τ) E_u remA _ _ (hExtOff τ hτ)
  obtain ⟨E, hEbud, hErun⟩ := hreach x y E_u remA ((if send y = σ then 0 else 1) + remB) hBud_u
  have hsum : costB y + ((if send y = σ then 0 else 1) + remB) =
      (if send y = σ then costB y else costB y + 1) + remB := by
    split_ifs <;> omega
  rw [hsum] at hEbud
  refine ⟨E, hEbud, ?_⟩
  rw [hErun]
  dsimp only [FeedbackProto.execFrom]
  by_cases hs : send y = σ
  · have h0 : E_u hist = none := by simp [E_u, hs]
    rw [h0, hs]
    rw [hcon.1]
  · have h0 : E_u hist = some σ := by simp [E_u, hs]
    rw [h0]
    rw [hcon.1]

/-- Reverse KLR transform parameterized by local leaf decoder `decA` and alphabet list `sigList`. -/
def localDecodeProtoToKFormula {n : Nat} {Sigma Out : Type} [DecidableEq Sigma]
    (sigList : List Sigma) (f : Assignment n → Bool) (a b : Nat)
    (decA : Out → Assignment n → Fin n)
    (costA : Assignment n → Nat) (costB : Assignment n → Nat) :
    FeedbackProto (Assignment n) (Assignment n) Sigma Out → KFormula n
  | .leaf out =>
      let Xv : Assignment n → Bool := fun x => f x && decide (costA x ≤ a)
      let Yv : Assignment n → Bool := fun y => !f y && decide (costB y ≤ b)
      match firstTrue? Xv with
      | none => .const false
      | some x₀ =>
          match firstTrue? Yv with
          | none => .const true
          | some _ => .atom (decA out x₀) (x₀ (decA out x₀))
  | .alice send next =>
      .or (sigList.map fun σ =>
        localDecodeProtoToKFormula sigList f a b decA
          (fun x => if send x = σ then costA x else costA x + 1) costB (next σ))
  | .bob send next =>
      .and (sigList.map fun σ =>
        localDecodeProtoToKFormula sigList f a b decA
          costA (fun y => if send y = σ then costB y else costB y + 1) (next σ))

private theorem depthList_map_le {n : Nat} {α : Type} (l : List α) (g : α → KFormula n)
    (d : Nat) (h : ∀ x ∈ l, (g x).depth ≤ d) :
    KFormula.depthList (l.map g) ≤ d := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
      simp only [List.map_cons, KFormula.depthList]
      exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem leafSizeList_map_le {n : Nat} {α : Type} (l : List α) (g : α → KFormula n)
    (B : Nat) (h : ∀ x ∈ l, (g x).leafSize ≤ B) :
    KFormula.leafSizeList (l.map g) ≤ l.length * B := by
  induction l with
  | nil => simp [KFormula.leafSizeList]
  | cons a t ih =>
      have ha := h a List.mem_cons_self
      have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      dsimp only [List.map_cons, KFormula.leafSizeList, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_le_add ha ht

private theorem maxFanInList_map_le {n : Nat} {α : Type} (l : List α) (g : α → KFormula n)
    (M : Nat) (h : ∀ x ∈ l, (g x).maxFanIn ≤ M) :
    KFormula.maxFanInList (l.map g) ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
      simp only [List.map_cons, KFormula.maxFanInList]
      exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem nonDegenerateList_map {n : Nat} {α : Type} (l : List α) (g : α → KFormula n)
    (h : ∀ x ∈ l, (g x).NonDegenerate) :
    KFormula.NonDegenerateList (l.map g) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
      exact ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem localDecodeProtoToKFormula_bounds {n : Nat} {Sigma Out : Type}
    [DecidableEq Sigma] [Fintype Sigma]
    (sigList : List Sigma) (hne : 0 < sigList.length)
    (f : Assignment n → Bool) (a b : Nat) (decA : Out → Assignment n → Fin n) :
    ∀ (π : FeedbackProto (Assignment n) (Assignment n) Sigma Out)
      (costA costB : Assignment n → Nat),
      let Φ := localDecodeProtoToKFormula sigList f a b decA costA costB π
      Φ.depth ≤ π.depth ∧
      Φ.leafSize ≤ sigList.length ^ π.depth ∧
      Φ.maxFanIn ≤ sigList.length ∧
      (2 ≤ sigList.length → Φ.NonDegenerate)
  | .leaf out, costA, costB => by
      dsimp only [localDecodeProtoToKFormula, FeedbackProto.depth]
      cases firstTrue? (fun x => f x && decide (costA x ≤ a)) with
      | none =>
          refine ⟨le_rfl, by simp [KFormula.leafSize], Nat.zero_le _, fun _ => trivial⟩
      | some x₀ =>
          cases firstTrue? (fun y => !f y && decide (costB y ≤ b)) with
          | none =>
              refine ⟨le_rfl, by simp [KFormula.leafSize], Nat.zero_le _, fun _ => trivial⟩
          | some _ =>
              refine ⟨le_rfl, by simp [KFormula.leafSize], Nat.zero_le _, fun _ => trivial⟩
  | .alice send next, costA, costB => by
      have ih : ∀ σ : Sigma,
          let Φσ := localDecodeProtoToKFormula sigList f a b decA
            (fun x => if send x = σ then costA x else costA x + 1) costB (next σ)
          Φσ.depth ≤ (next σ).depth ∧
          Φσ.leafSize ≤ sigList.length ^ (next σ).depth ∧
          Φσ.maxFanIn ≤ sigList.length ∧
          (2 ≤ sigList.length → Φσ.NonDegenerate) :=
        fun σ => localDecodeProtoToKFormula_bounds sigList hne f a b decA (next σ) _ costB
      have hne_map : (sigList.map fun σ => localDecodeProtoToKFormula sigList f a b decA
          (fun x => if send x = σ then costA x else costA x + 1) costB (next σ)).isEmpty =
          false := by
        cases sigList with
        | nil => simp at hne
        | cons _ _ => rfl
      let d := Finset.univ.sup (fun σ : Sigma => (next σ).depth)
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [localDecodeProtoToKFormula, KFormula.depth, FeedbackProto.depth]
        rw [hne_map]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsup := depthList_map_le sigList _ d fun σ _ =>
          le_trans (ih σ).1 (Finset.le_sup (f := fun σ : Sigma => (next σ).depth) (Finset.mem_univ σ))
        exact Nat.add_le_add_right hsup 1
      · dsimp only [localDecodeProtoToKFormula, KFormula.leafSize, FeedbackProto.depth]
        have hls := leafSizeList_map_le sigList _ (sigList.length ^ d) fun σ _ =>
          le_trans (ih σ).2.1
            (Nat.pow_le_pow_right hne
              (Finset.le_sup (f := fun σ : Sigma => (next σ).depth) (Finset.mem_univ σ)))
        change KFormula.leafSizeList (sigList.map _) ≤ sigList.length ^ (d + 1)
        rw [Nat.pow_succ, Nat.mul_comm]
        exact hls
      · dsimp only [localDecodeProtoToKFormula, KFormula.maxFanIn]
        rw [List.length_map]
        exact max_le le_rfl (maxFanInList_map_le sigList _ sigList.length fun σ _ => (ih σ).2.2.1)
      · intro h2
        dsimp only [localDecodeProtoToKFormula, KFormula.NonDegenerate]
        rw [List.length_map]
        exact ⟨h2, nonDegenerateList_map sigList _ fun σ _ => (ih σ).2.2.2 h2⟩
  | .bob send next, costA, costB => by
      have ih : ∀ σ : Sigma,
          let Φσ := localDecodeProtoToKFormula sigList f a b decA
            costA (fun y => if send y = σ then costB y else costB y + 1) (next σ)
          Φσ.depth ≤ (next σ).depth ∧
          Φσ.leafSize ≤ sigList.length ^ (next σ).depth ∧
          Φσ.maxFanIn ≤ sigList.length ∧
          (2 ≤ sigList.length → Φσ.NonDegenerate) :=
        fun σ => localDecodeProtoToKFormula_bounds sigList hne f a b decA (next σ) costA _
      have hne_map : (sigList.map fun σ => localDecodeProtoToKFormula sigList f a b decA
          costA (fun y => if send y = σ then costB y else costB y + 1) (next σ)).isEmpty =
          false := by
        cases sigList with
        | nil => simp at hne
        | cons _ _ => rfl
      let d := Finset.univ.sup (fun σ : Sigma => (next σ).depth)
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [localDecodeProtoToKFormula, KFormula.depth, FeedbackProto.depth]
        rw [hne_map]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsup := depthList_map_le sigList _ d fun σ _ =>
          le_trans (ih σ).1 (Finset.le_sup (f := fun σ : Sigma => (next σ).depth) (Finset.mem_univ σ))
        exact Nat.add_le_add_right hsup 1
      · dsimp only [localDecodeProtoToKFormula, KFormula.leafSize, FeedbackProto.depth]
        have hls := leafSizeList_map_le sigList _ (sigList.length ^ d) fun σ _ =>
          le_trans (ih σ).2.1
            (Nat.pow_le_pow_right hne
              (Finset.le_sup (f := fun σ : Sigma => (next σ).depth) (Finset.mem_univ σ)))
        change KFormula.leafSizeList (sigList.map _) ≤ sigList.length ^ (d + 1)
        rw [Nat.pow_succ, Nat.mul_comm]
        exact hls
      · dsimp only [localDecodeProtoToKFormula, KFormula.maxFanIn]
        rw [List.length_map]
        exact max_le le_rfl (maxFanInList_map_le sigList _ sigList.length fun σ _ => (ih σ).2.2.1)
      · intro h2
        dsimp only [localDecodeProtoToKFormula, KFormula.NonDegenerate]
        rw [List.length_map]
        exact ⟨h2, nonDegenerateList_map sigList _ fun σ _ => (ih σ).2.2.2 h2⟩

private theorem localDecodeProtoToKFormula_eval_true {n : Nat} {Sigma Out : Type} [DecidableEq Sigma]
    (sigList : List Sigma) (hsig : ∀ σ : Sigma, σ ∈ sigList) (f : Assignment n → Bool) (a b : Nat)
    (decA : Out → Assignment n → Fin n) (decB : Out → Assignment n → Fin n)
    (root : FeedbackProto (Assignment n) (Assignment n) Sigma Out)
    (hsep : ∀ (x y : Assignment n) (out : Out) (E : NoisePattern Sigma),
      f x = true → f y = false → root.IsPathABBudget E a b [] → root.run E x y = out →
      decA out x = decB out y ∧ x (decA out x) ≠ y (decA out x)) :
    ∀ (u : FeedbackProto (Assignment n) (Assignment n) Sigma Out)
      (hist : List Sigma) (costA : Assignment n → Nat) (costB : Assignment n → Nat)
      (_hreach : ProtoReachable root hist u costA costB)
      (E : KNoise) (x : Assignment n) (remA B_any : Nat),
      f x = true →
      remA + costA x ≤ a →
      (localDecodeProtoToKFormula sigList f a b decA costA costB u).IsBudget E remA B_any →
      (localDecodeProtoToKFormula sigList f a b decA costA costB u).evalErr E x = true
  | .leaf out, hist, costA, costB, hreach, E, x, remA, B_any, hx, hcost, _ => by
      unfold localDecodeProtoToKFormula
      dsimp only
      let Xv : Assignment n → Bool := fun x' => f x' && decide (costA x' ≤ a)
      let Yv : Assignment n → Bool := fun y' => !f y' && decide (costB y' ≤ b)
      have hXv : Xv x = true := by
        dsimp only [Xv]
        rw [hx, Bool.true_and, decide_eq_true_eq]
        omega
      cases hX0 : firstTrue? Xv with
      | none =>
          have hf := firstTrue?_none hX0 x
          change Xv x = false at hf
          rw [hXv] at hf
          cases hf
      | some x₀ =>
          have hx₀ := firstTrue?_some hX0
          dsimp only [Xv] at hx₀ hX0
          have ⟨hx₀_f, hx₀_c⟩ := Bool.and_eq_true_iff.mp hx₀
          have hx₀_le : costA x₀ ≤ a := decide_eq_true_eq.mp hx₀_c
          cases hY0 : firstTrue? Yv with
          | none =>
              dsimp only [KFormula.evalErr]
          | some y₀ =>
              dsimp only
              have hy₀ := firstTrue?_some hY0
              dsimp only [Yv] at hy₀
              have ⟨hy₀_f, hy₀_c⟩ := Bool.and_eq_true_iff.mp hy₀
              have hy₀_ff : f y₀ = false := by cases h : f y₀ <;> simp_all
              have hy₀_le : costB y₀ ≤ b := decide_eq_true_eq.mp hy₀_c
              obtain ⟨Ex, hEx_bud, hEx_run⟩ :=
                hreach x y₀ (noNoise Sigma) 0 0 (isPathABBudget_noNoise _ _ _ _)
              obtain ⟨E0, hE0_bud, hE0_run⟩ :=
                hreach x₀ y₀ (noNoise Sigma) 0 0 (isPathABBudget_noNoise _ _ _ _)
              dsimp only [FeedbackProto.execFrom] at hEx_run hE0_run
              have hEx_a : costA x + 0 ≤ a := by omega
              have hEx_b : costB y₀ + 0 ≤ b := by omega
              have hE0_a : costA x₀ + 0 ≤ a := by omega
              have hsep_x := hsep x y₀ out Ex hx hy₀_ff
                (isPathABBudget_mono hEx_bud hEx_a hEx_b)
                (by simpa [FeedbackProto.run] using hEx_run)
              have hsep_0 := hsep x₀ y₀ out E0 hx₀_f hy₀_ff
                (isPathABBudget_mono hE0_bud hE0_a hEx_b)
                (by simpa [FeedbackProto.run] using hE0_run)
              have hidx : decA out x = decA out x₀ := hsep_x.1.trans hsep_0.1.symm
              have h1 : x (decA out x₀) ≠ y₀ (decA out x₀) := by rw [← hidx]; exact hsep_x.2
              have h2 : x₀ (decA out x₀) ≠ y₀ (decA out x₀) := hsep_0.2
              have heq : x (decA out x₀) = x₀ (decA out x₀) := by
                cases hxv : x (decA out x₀) <;>
                cases hx0v : x₀ (decA out x₀) <;>
                cases hyv : y₀ (decA out x₀) <;>
                simp_all
              dsimp only [KFormula.evalErr]
              exact beq_iff_eq.mpr heq
  | .alice send next, hist, costA, costB, hreach, E, x, remA, B_any, hx, hcost, hbud => by
      unfold localDecodeProtoToKFormula at hbud ⊢
      dsimp only [KFormula.IsBudget] at hbud
      rw [List.length_map] at hbud
      dsimp only [KFormula.evalErr]
      rw [List.length_map]
      cases hs : E.shortAt sigList.length with
      | none =>
          rw [hs] at hbud
          dsimp only at hbud ⊢
          rcases List.mem_iff_getElem.mp (hsig (send x)) with ⟨idx, hidx, hget⟩
          refine evalErrAny_of_exists E 0 _ x idx (by rw [List.length_map]; exact hidx) ?_
          have hsub_bud := isBudgetList_getElem hbud idx (by rw [List.length_map]; exact hidx)
          rw [List.getElem_map, hget] at hsub_bud
          rw [List.getElem_map, hget]
          rw [Nat.zero_add] at hsub_bud ⊢
          have hreach' := protoReachable_alice_step hreach (send x)
          have hcost' : remA + (if send x = send x then costA x else costA x + 1) ≤ a := by
            simpa using hcost
          exact localDecodeProtoToKFormula_eval_true sigList hsig f a b decA decB root hsep
            (next (send x)) (hist ++ [send x]) _ costB hreach' (E.childAt idx) x remA B_any
            hx hcost' hsub_bud
      | some idx =>
          rw [hs] at hbud
          dsimp only at hbud ⊢
          have hlt := shortAt_lt hs
          rw [evalErrNth_eq_getElem idx _ (E.childAt idx) false x (by rw [List.length_map]; exact hlt)]
          rw [List.getElem_map]
          have hsub_bud := isBudgetList_getElem hbud.2 idx (by rw [List.length_map]; exact hlt)
          rw [List.getElem_map] at hsub_bud
          rw [Nat.zero_add] at hsub_bud
          let σ := sigList[idx]'hlt
          have hreach' := protoReachable_alice_step hreach σ
          have hcost' : (remA - 1) + (if send x = σ then costA x else costA x + 1) ≤ a := by
            have hrem1 : 1 ≤ remA := hbud.1
            split_ifs <;> omega
          exact localDecodeProtoToKFormula_eval_true sigList hsig f a b decA decB root hsep
            (next σ) (hist ++ [σ]) _ costB hreach' (E.childAt idx) x (remA - 1) B_any
            hx hcost' hsub_bud
  | .bob send next, hist, costA, costB, hreach, E, x, remA, B_any, hx, hcost, hbud => by
      unfold localDecodeProtoToKFormula at hbud ⊢
      dsimp only [KFormula.IsBudget] at hbud
      rw [List.length_map] at hbud
      dsimp only [KFormula.evalErr]
      rw [List.length_map]
      cases hs : E.shortAt sigList.length with
      | none =>
          rw [hs] at hbud
          dsimp only at hbud ⊢
          refine evalErrAll_of_forall E 0 _ x fun idx hidx => ?_
          have hidx' : idx < sigList.length := by rw [List.length_map] at hidx; exact hidx
          have hsub_bud := isBudgetList_getElem hbud idx hidx
          rw [List.getElem_map] at hsub_bud ⊢
          rw [Nat.zero_add] at hsub_bud ⊢
          let σ := sigList[idx]'hidx'
          have hreach' := protoReachable_bob_step hreach σ
          exact localDecodeProtoToKFormula_eval_true sigList hsig f a b decA decB root hsep
            (next σ) (hist ++ [σ]) costA _ hreach' (E.childAt idx) x remA B_any
            hx hcost hsub_bud
      | some idx =>
          rw [hs] at hbud
          dsimp only at hbud ⊢
          have hlt := shortAt_lt hs
          rw [evalErrNth_eq_getElem idx _ (E.childAt idx) true x (by rw [List.length_map]; exact hlt)]
          rw [List.getElem_map]
          have hsub_bud := isBudgetList_getElem hbud.2 idx (by rw [List.length_map]; exact hlt)
          rw [List.getElem_map] at hsub_bud
          rw [Nat.zero_add] at hsub_bud
          let σ := sigList[idx]'hlt
          have hreach' := protoReachable_bob_step hreach σ
          exact localDecodeProtoToKFormula_eval_true sigList hsig f a b decA decB root hsep
            (next σ) (hist ++ [σ]) costA _ hreach' (E.childAt idx) x remA (B_any - 1)
            hx hcost hsub_bud

private theorem localDecodeProtoToKFormula_eval_false {n : Nat} {Sigma Out : Type} [DecidableEq Sigma]
    (sigList : List Sigma) (hsig : ∀ σ : Sigma, σ ∈ sigList) (f : Assignment n → Bool) (a b : Nat)
    (decA : Out → Assignment n → Fin n) (decB : Out → Assignment n → Fin n)
    (root : FeedbackProto (Assignment n) (Assignment n) Sigma Out)
    (hsep : ∀ (x y : Assignment n) (out : Out) (E : NoisePattern Sigma),
      f x = true → f y = false → root.IsPathABBudget E a b [] → root.run E x y = out →
      decA out x = decB out y ∧ x (decA out x) ≠ y (decA out x)) :
    ∀ (u : FeedbackProto (Assignment n) (Assignment n) Sigma Out)
      (hist : List Sigma) (costA : Assignment n → Nat) (costB : Assignment n → Nat)
      (_hreach : ProtoReachable root hist u costA costB)
      (E : KNoise) (y : Assignment n) (A_any remB : Nat),
      f y = false →
      remB + costB y ≤ b →
      (localDecodeProtoToKFormula sigList f a b decA costA costB u).IsBudget E A_any remB →
      (localDecodeProtoToKFormula sigList f a b decA costA costB u).evalErr E y = false
  | .leaf out, hist, costA, costB, hreach, E, y, A_any, remB, hy, hcost, _ => by
      unfold localDecodeProtoToKFormula
      dsimp only
      let Xv : Assignment n → Bool := fun x' => f x' && decide (costA x' ≤ a)
      let Yv : Assignment n → Bool := fun y' => !f y' && decide (costB y' ≤ b)
      have hYv : Yv y = true := by
        dsimp only [Yv]
        rw [hy]
        simp only [Bool.not_false, Bool.true_and, decide_eq_true_eq]
        omega
      cases hX0 : firstTrue? Xv with
      | none =>
          dsimp only [KFormula.evalErr]
      | some x₀ =>
          have hx₀ := firstTrue?_some hX0
          dsimp only [Xv] at hx₀
          have ⟨hx₀_f, hx₀_c⟩ := Bool.and_eq_true_iff.mp hx₀
          have hx₀_le : costA x₀ ≤ a := decide_eq_true_eq.mp hx₀_c
          cases hY0 : firstTrue? Yv with
          | none =>
              have hf := firstTrue?_none hY0 y
              change Yv y = false at hf
              rw [hYv] at hf
              cases hf
          | some _ =>
              dsimp only
              obtain ⟨E0y, hE0y_bud, hE0y_run⟩ :=
                hreach x₀ y (noNoise Sigma) 0 0 (isPathABBudget_noNoise _ _ _ _)
              dsimp only [FeedbackProto.execFrom] at hE0y_run
              have h0_a : costA x₀ + 0 ≤ a := by omega
              have hy_b : costB y + 0 ≤ b := by omega
              have hsep_0y := hsep x₀ y out E0y hx₀_f hy
                (isPathABBudget_mono hE0y_bud h0_a hy_b)
                (by simpa [FeedbackProto.run] using hE0y_run)
              dsimp only [KFormula.evalErr]
              exact beq_false_of_ne hsep_0y.2.symm
  | .bob send next, hist, costA, costB, hreach, E, y, A_any, remB, hy, hcost, hbud => by
      unfold localDecodeProtoToKFormula at hbud ⊢
      dsimp only [KFormula.IsBudget] at hbud
      rw [List.length_map] at hbud
      dsimp only [KFormula.evalErr]
      rw [List.length_map]
      cases hs : E.shortAt sigList.length with
      | none =>
          rw [hs] at hbud
          dsimp only at hbud ⊢
          rcases List.mem_iff_getElem.mp (hsig (send y)) with ⟨idx, hidx, hget⟩
          by_contra htr
          have htrue : KFormula.evalErrAll E 0
              (sigList.map fun σ => localDecodeProtoToKFormula sigList f a b decA costA
                (fun y => if send y = σ then costB y else costB y + 1) (next σ)) y = true :=
            Bool.eq_true_of_not_eq_false htr
          have hmem := evalErrAll_mem_of_true E 0 _ y idx (by rw [List.length_map]; exact hidx) htrue
          have hsub_bud := isBudgetList_getElem hbud idx (by rw [List.length_map]; exact hidx)
          rw [List.getElem_map, hget] at hsub_bud hmem
          rw [Nat.zero_add] at hsub_bud hmem
          have hreach' := protoReachable_bob_step hreach (send y)
          have hcost' : remB + (if send y = send y then costB y else costB y + 1) ≤ b := by
            simpa using hcost
          have hf := localDecodeProtoToKFormula_eval_false sigList hsig f a b decA decB root hsep
            (next (send y)) (hist ++ [send y]) costA _ hreach' (E.childAt idx) y A_any remB
            hy hcost' hsub_bud
          rw [hf] at hmem
          cases hmem
      | some idx =>
          rw [hs] at hbud
          dsimp only at hbud ⊢
          have hlt := shortAt_lt hs
          rw [evalErrNth_eq_getElem idx _ (E.childAt idx) true y (by rw [List.length_map]; exact hlt)]
          rw [List.getElem_map]
          have hsub_bud := isBudgetList_getElem hbud.2 idx (by rw [List.length_map]; exact hlt)
          rw [List.getElem_map] at hsub_bud
          rw [Nat.zero_add] at hsub_bud
          let σ := sigList[idx]'hlt
          have hreach' := protoReachable_bob_step hreach σ
          have hcost' : (remB - 1) + (if send y = σ then costB y else costB y + 1) ≤ b := by
            have hrem1 : 1 ≤ remB := hbud.1
            split_ifs <;> omega
          exact localDecodeProtoToKFormula_eval_false sigList hsig f a b decA decB root hsep
            (next σ) (hist ++ [σ]) costA _ hreach' (E.childAt idx) y A_any (remB - 1)
            hy hcost' hsub_bud
  | .alice send next, hist, costA, costB, hreach, E, y, A_any, remB, hy, hcost, hbud => by
      unfold localDecodeProtoToKFormula at hbud ⊢
      dsimp only [KFormula.IsBudget] at hbud
      rw [List.length_map] at hbud
      dsimp only [KFormula.evalErr]
      rw [List.length_map]
      cases hs : E.shortAt sigList.length with
      | none =>
          rw [hs] at hbud
          dsimp only at hbud ⊢
          by_contra htr
          have htrue : KFormula.evalErrAny E 0
              (sigList.map fun σ => localDecodeProtoToKFormula sigList f a b decA
                (fun x => if send x = σ then costA x else costA x + 1) costB (next σ)) y = true :=
            Bool.eq_true_of_not_eq_false htr
          rcases exists_of_evalErrAny E 0 _ y htrue with ⟨idx, hidx, hmem⟩
          have hidx' : idx < sigList.length := by rw [List.length_map] at hidx; exact hidx
          have hsub_bud := isBudgetList_getElem hbud idx hidx
          rw [List.getElem_map] at hsub_bud hmem
          rw [Nat.zero_add] at hsub_bud hmem
          let σ := sigList[idx]'hidx'
          have hreach' := protoReachable_alice_step hreach σ
          have hf := localDecodeProtoToKFormula_eval_false sigList hsig f a b decA decB root hsep
            (next σ) (hist ++ [σ]) _ costB hreach' (E.childAt idx) y A_any remB
            hy hcost hsub_bud
          rw [hf] at hmem
          cases hmem
      | some idx =>
          rw [hs] at hbud
          dsimp only at hbud ⊢
          have hlt := shortAt_lt hs
          rw [evalErrNth_eq_getElem idx _ (E.childAt idx) false y (by rw [List.length_map]; exact hlt)]
          rw [List.getElem_map]
          have hsub_bud := isBudgetList_getElem hbud.2 idx (by rw [List.length_map]; exact hlt)
          rw [List.getElem_map] at hsub_bud
          rw [Nat.zero_add] at hsub_bud
          let σ := sigList[idx]'hlt
          have hreach' := protoReachable_alice_step hreach σ
          exact localDecodeProtoToKFormula_eval_false sigList hsig f a b decA decB root hsep
            (next σ) (hist ++ [σ]) _ costB hreach' (E.childAt idx) y (A_any - 1) remB
            hy hcost hsub_bud

private theorem localDecodeProtoToKFormula_computesDespite {n : Nat} {Sigma Out : Type}
    [DecidableEq Sigma]
    (sigList : List Sigma) (hsig : ∀ σ : Sigma, σ ∈ sigList) (f : Assignment n → Bool) (a b : Nat)
    (decA : Out → Assignment n → Fin n) (decB : Out → Assignment n → Fin n)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma Out)
    (hsep : ∀ (x y : Assignment n) (out : Out) (E : NoisePattern Sigma),
      f x = true → f y = false → π.IsPathABBudget E a b [] → π.run E x y = out →
      decA out x = decB out y ∧ x (decA out x) ≠ y (decA out x)) :
    (localDecodeProtoToKFormula sigList f a b decA (fun _ => 0) (fun _ => 0) π).ComputesDespite
      f a b := by
  intro x E hbud
  cases hx : f x
  · rw [localDecodeProtoToKFormula_eval_false sigList hsig f a b decA decB π hsep
      π [] _ _ (protoReachable_root π) E x a b hx (by simp) hbud]
  · rw [localDecodeProtoToKFormula_eval_true sigList hsig f a b decA decB π hsep
      π [] _ _ (protoReachable_root π) E x a b hx (by simp) hbud]

/-- Compile any finite-alphabet `FeedbackProto` solving `(a, b)`-resilient `KW(f)` into a
`KFormula n` (`Proposition 6.9` / `Lemma 6.10`). -/
noncomputable def feedbackProtoToKFormula {n : Nat} {Sigma : Type} [DecidableEq Sigma]
    [Fintype Sigma] (f : Assignment n → Bool) (a b : Nat)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n)) : KFormula n :=
  localDecodeProtoToKFormula (Finset.univ : Finset Sigma).toList f a b
    (fun out _ => out) (fun _ => 0) (fun _ => 0) π

/-- **`Proposition 6.9` & `Lemma 6.10` (`BEGY '19`, Reverse KLR Transform):**
Every `Σ`-alphabet `FeedbackProto` of depth `d` solving `KW(f)` against `(a, b)`-channel
corruptions compiles into a fan-in-`|Σ|` `KFormula n` of depth `≤ d`, leaf size `≤ |Σ|^d`,
computing `f` despite `(a, b)`-short-circuit errors (and `NonDegenerate` when `2 ≤ |Σ|`). -/
theorem begy_prop_6_9_and_lemma_6_10 {n : Nat} {Sigma : Type} [DecidableEq Sigma]
    [Fintype Sigma] [Nonempty Sigma]
    (f : Assignment n → Bool) (a b : Nat)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n))
    (hsol : π.SolvesRelDespite (kwFuncRel f) a b) :
    let Φ := feedbackProtoToKFormula f a b π
    Φ.depth ≤ π.depth ∧
    Φ.leafSize ≤ (Fintype.card Sigma) ^ π.depth ∧
    Φ.maxFanIn ≤ Fintype.card Sigma ∧
    (2 ≤ Fintype.card Sigma → Φ.NonDegenerate) ∧
    Φ.ComputesDespite f a b := by
  have hsig : ∀ σ : Sigma, σ ∈ (Finset.univ : Finset Sigma).toList := fun σ =>
    Finset.mem_toList.mpr (Finset.mem_univ σ)
  have hlen : (Finset.univ : Finset Sigma).toList.length = Fintype.card Sigma :=
    Finset.length_toList _
  have hpos : 0 < (Finset.univ : Finset Sigma).toList.length := by
    rw [hlen]
    exact Fintype.card_pos
  have hb := localDecodeProtoToKFormula_bounds (Finset.univ : Finset Sigma).toList hpos
    f a b (fun out _ => out) π (fun _ => 0) (fun _ => 0)
  rw [hlen] at hb
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ?_⟩
  refine localDecodeProtoToKFormula_computesDespite (Finset.univ : Finset Sigma).toList hsig
    f a b (fun out _ => out) (fun out _ => out) π ?_
  intro x y out E hx hy hbud hrun
  have hkw := hsol x y E hbud hx hy
  rw [hrun] at hkw
  exact ⟨rfl, hkw⟩

/-! ## Section 4: Appendix A `Reach(Φ, p, a, b)`, `P07` (`AND₂`), & Main `Theorem 6.11` / `Theorem 1.1` -/

/-- Root-to-node path of 0-based child indices in a `KFormula n` tree. -/
abbrev GatePath := List Nat

end PNP.BEGY19ConstAlphabetFormulaTheorem

namespace PNP.BEGY19ConstAlphabetFormulaCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.BEGY19ConstAlphabetFormulaTheorem (GatePath)

/-- Operational witness reachability (`BEGY '19 Appendix A`): under noise `E` and input `x`,
path `p` is traversed during `(a, b)`-short-circuit evaluation of `Φ` (`none` at `∨` requires the
branch `ch[i]` to witness `true`; `some j` requires the short-circuit to target `j = i`). -/
def KFormula.ExecReaches {n : Nat} : KFormula n → KNoise → Assignment n → GatePath → Prop
  | _, _, _, [] => True
  | .and ch, E, x, i :: rest =>
      if h : i < ch.length then
        match E.shortAt ch.length with
        | some j => j = i ∧ (ch[i]).ExecReaches (E.childAt i) x rest
        | none => (ch[i]).ExecReaches (E.childAt i) x rest
      else False
  | .or ch, E, x, i :: rest =>
      if h : i < ch.length then
        match E.shortAt ch.length with
        | some j => j = i ∧ (ch[i]).ExecReaches (E.childAt i) x rest
        | none => (ch[i]).evalErr (E.childAt i) x = true ∧
            (ch[i]).ExecReaches (E.childAt i) x rest
      else False
  | _, _, _, _ :: _ => False

mutual
/-- Computable DP deciding whether some `(a, b)`-budget noise makes `Φ_E(x) = true`. -/
def KFormula.canEvalTrue {n : Nat} : KFormula n → Assignment n → Nat → Nat → Bool
  | .const b, _, _, _ => b
  | .atom v pos, x, _, _ => x v == pos
  | .and ch, x, a, b =>
      KFormula.canEvalTrueAll ch x a b ||
        (decide (0 < b) && KFormula.canEvalTrueAny ch x a (b - 1))
  | .or ch, x, a, b =>
      KFormula.canEvalTrueAny ch x a b ||
        (decide (0 < a) && KFormula.canEvalTrueAny ch x (a - 1) b)

/-- Conjunction helper for `KFormula.canEvalTrue`. -/
def KFormula.canEvalTrueAll {n : Nat} : List (KFormula n) → Assignment n → Nat → Nat → Bool
  | [], _, _, _ => true
  | c :: t, x, a, b => c.canEvalTrue x a b && KFormula.canEvalTrueAll t x a b

/-- Disjunction helper for `KFormula.canEvalTrue`. -/
def KFormula.canEvalTrueAny {n : Nat} : List (KFormula n) → Assignment n → Nat → Nat → Bool
  | [], _, _, _ => false
  | c :: t, x, a, b => c.canEvalTrue x a b || KFormula.canEvalTrueAny t x a b
end

private def allExceptCanEvalTrue {n : Nat} :
    Nat → Nat → List (KFormula n) → Assignment n → Nat → Nat → Bool
  | _, _, [], _, _, _ => true
  | idx, k, c :: t, x, a, b =>
      (decide (k = idx) || c.canEvalTrue x a b) &&
        allExceptCanEvalTrue idx (k + 1) t x a b

private def reachTrueAux {n : Nat} :
    GatePath → KFormula n → Assignment n → Nat → Nat → Bool
  | [], Φ, x, a, b => Φ.canEvalTrue x a b
  | i :: rest, .and ch, x, a, b =>
      match ch[i]? with
      | none => false
      | some ci =>
          (allExceptCanEvalTrue i 0 ch x a b && reachTrueAux rest ci x a b) ||
            (decide (0 < b) && reachTrueAux rest ci x a (b - 1))
  | i :: rest, .or ch, x, a, b =>
      match ch[i]? with
      | none => false
      | some ci =>
          reachTrueAux rest ci x a b ||
            (decide (0 < a) && reachTrueAux rest ci x (a - 1) b)
  | _ :: _, _, _, _, _ => false

/-- Computable `Appendix A` DP `ReachTrue(Φ, x, a, b, p)`: whether an `(a, b)`-budget noise
forces both `Φ_E(x) = true` and execution traversal along path `p`. -/
def KFormula.ReachTrue {n : Nat} (Φ : KFormula n) (x : Assignment n) (a b : Nat)
    (p : GatePath) : Bool :=
  reachTrueAux p Φ x a b

private def reachAux {n : Nat} :
    GatePath → KFormula n → Assignment n → Nat → Nat → Bool
  | [], _, _, _, _ => true
  | i :: rest, .and ch, x, a, b =>
      match ch[i]? with
      | none => false
      | some ci =>
          reachAux rest ci x a b ||
            (decide (0 < b) && reachAux rest ci x a (b - 1))
  | i :: rest, .or ch, x, a, b =>
      match ch[i]? with
      | none => false
      | some ci =>
          reachTrueAux rest ci x a b ||
            (decide (0 < a) && reachAux rest ci x (a - 1) b)
  | _ :: _, _, _, _, _ => false

/-- Computable `Appendix A` DP `Reach(Φ, x, a, b, p)`: whether an `(a, b)`-budget noise
causes short-circuit evaluation on `x` to reach path `p`. -/
def KFormula.Reach {n : Nat} (Φ : KFormula n) (x : Assignment n) (a b : Nat)
    (p : GatePath) : Bool :=
  reachAux p Φ x a b

/-- Existential path reachability `∃ x, Reach(Φ, x, a, b, p)` over all `2^n` inputs. -/
def KFormula.ReachAny {n : Nat} (Φ : KFormula n) (a b : Nat) (p : GatePath) : Bool :=
  (allAssignments n).any fun x => Φ.Reach x a b p

mutual
/-- Prune every subformula of `u` whose root path `p` is unreachable on all inputs under `(a, b)`
errors by replacing it with `.const false`. -/
def KFormula.pruneUnreachableAux {n : Nat} (root : KFormula n) (a b : Nat)
    (p : GatePath) : KFormula n → KFormula n
  | .const c => .const c
  | .atom v pos => .atom v pos
  | .and ch =>
      if root.ReachAny a b p then
        .and (KFormula.pruneUnreachableList root a b p 0 ch)
      else .const false
  | .or ch =>
      if root.ReachAny a b p then
        .or (KFormula.pruneUnreachableList root a b p 0 ch)
      else .const false

/-- Child-list helper for `KFormula.pruneUnreachableAux`. -/
def KFormula.pruneUnreachableList {n : Nat} (root : KFormula n) (a b : Nat)
    (p : GatePath) (k : Nat) : List (KFormula n) → List (KFormula n)
  | [] => []
  | c :: t => KFormula.pruneUnreachableAux root a b (p ++ [k]) c ::
      KFormula.pruneUnreachableList root a b p (k + 1) t
end

/-- `BEGY '19 Appendix A` unreachable-subformula pruning transform `Φ ↦ Φ'`. -/
def KFormula.pruneUnreachable {n : Nat} (Φ : KFormula n) (a b : Nat) : KFormula n :=
  KFormula.pruneUnreachableAux Φ a b [] Φ

end PNP.BEGY19ConstAlphabetFormulaCore

namespace PNP.BEGY19ConstAlphabetFormulaTheorem

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula CommProtocol SolvesKW mem_allAssignments spira_deMorgan_balance
   deMorganToKW deMorganToKW_depth deMorganToKW_solves)
open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore (Party BinAltProto)
open PNP.BEGY19ConstAlphabetCodingTheorem
  (SmallMsg SmallEntry fintype_card_smallMsg ceilDiv chooseSmallC chooseSmallC_ge_four
   chooseSmallC_mul_bound sharedDecodeSmall alg34ToFeedbackProto begy_theorem_5_3_eps)
open PNP.BEGY19ConstAlphabetFormulaCore

private theorem canEvalTrueAll_iff_forall {n : Nat} :
    ∀ (ch : List (KFormula n)) (x : Assignment n) (a b : Nat),
      KFormula.canEvalTrueAll ch x a b = true ↔
        ∀ i (hi : i < ch.length), (ch[i]).canEvalTrue x a b = true
  | [], _, _, _ => ⟨fun _ _ hi => by simp at hi, fun _ => rfl⟩
  | c :: t, x, a, b => by
      dsimp only [KFormula.canEvalTrueAll]
      rw [Bool.and_eq_true_iff, canEvalTrueAll_iff_forall t x a b]
      constructor
      · rintro ⟨hc, ht⟩ i hi
        cases i with
        | zero => exact hc
        | succ j => exact ht j (by simp at hi; omega)
      · intro h
        exact ⟨h 0 (by simp), fun j hj => h (j + 1) (by simp; omega)⟩

private theorem canEvalTrueAny_iff_exists {n : Nat} :
    ∀ (ch : List (KFormula n)) (x : Assignment n) (a b : Nat),
      KFormula.canEvalTrueAny ch x a b = true ↔
        ∃ i, ∃ (_ : i < ch.length), (ch[i]).canEvalTrue x a b = true
  | [], _, _, _ => ⟨fun h => (by cases h), fun ⟨_, hi, _⟩ => (by simp at hi)⟩
  | c :: t, x, a, b => by
      dsimp only [KFormula.canEvalTrueAny]
      rw [Bool.or_eq_true, canEvalTrueAny_iff_exists t x a b]
      constructor
      · rintro (hc | ⟨i, hi, ht⟩)
        · exact ⟨0, by simp, hc⟩
        · exact ⟨i + 1, by simp; omega, ht⟩
      · rintro ⟨i, hi, h⟩
        cases i with
        | zero => exact Or.inl h
        | succ j => exact Or.inr ⟨j, by simp at hi; omega, h⟩

private theorem allExceptCanEvalTrue_iff {n : Nat} :
    ∀ (idx k : Nat) (ch : List (KFormula n)) (x : Assignment n) (a b : Nat),
      allExceptCanEvalTrue idx k ch x a b = true ↔
        ∀ j (hj : j < ch.length), k + j ≠ idx → (ch[j]).canEvalTrue x a b = true
  | _, _, [], _, _, _ => ⟨fun _ _ hj _ => by simp at hj, fun _ => rfl⟩
  | idx, k, c :: t, x, a, b => by
      dsimp only [allExceptCanEvalTrue]
      rw [Bool.and_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq,
        allExceptCanEvalTrue_iff idx (k + 1) t x a b]
      constructor
      · rintro ⟨hk | hc, ht⟩ j hj hne
        · cases j with
          | zero => exact absurd (by omega) hne
          | succ m => exact ht m (by simp at hj; omega) (by omega)
        · cases j with
          | zero => exact hc
          | succ m => exact ht m (by simp at hj; omega) (by omega)
      · intro h
        refine ⟨?_, fun m hm hne => h (m + 1) (by simp; omega) (by omega)⟩
        by_cases heq : k = idx
        · exact Or.inl heq
        · exact Or.inr (h 0 (by simp) (by omega))

private theorem canEvalTrue_iff_aux {n : Nat} :
    ∀ (d : Nat) (Φ : KFormula n) (x : Assignment n) (a b : Nat),
      sizeOf Φ ≤ d →
      (Φ.canEvalTrue x a b = true ↔ ∃ E : KNoise, Φ.IsBudget E a b ∧ Φ.evalErr E x = true)
  | 0, Φ, _, _, _, hsz => by
      have hpos : 0 < sizeOf Φ := by cases Φ <;> simp +arith
      omega
  | _ + 1, .const c, _, _, _, _ => by
      cases c <;> constructor
      · intro h; cases h
      · rintro ⟨E, _, hE⟩; dsimp only [KFormula.evalErr] at hE; exact hE
      · intro _; exact ⟨.leaf, KFormula.isBudget_leaf _ _ _, rfl⟩
      · intro _; rfl
  | _ + 1, .atom v pos, x, a, b, _ => by
      constructor
      · intro h; exact ⟨.leaf, KFormula.isBudget_leaf _ _ _, h⟩
      · rintro ⟨_, _, hE⟩; exact hE
  | d + 1, .and ch, x, a, b, hsz => by
      dsimp only [KFormula.canEvalTrue]
      rw [Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq,
        canEvalTrueAll_iff_forall, canEvalTrueAny_iff_exists]
      have hch_lt : ∀ i (hi : i < ch.length), sizeOf (ch[i]) ≤ d := fun i hi => by
        have h1 : sizeOf (ch[i]) < sizeOf (KFormula.and ch) :=
          Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hi)) (by simp +arith)
        omega
      constructor
      · rintro (hall | ⟨hb, i, hi, hci⟩)
        · have hl : ∃ l : List KNoise, ∀ i (hi : i < ch.length),
              (ch[i]).IsBudget (l.getD i .leaf) a b ∧ (ch[i]).evalErr (l.getD i .leaf) x = true := by
            let f : Nat → KNoise := fun i =>
              if hi : i < ch.length then
                ((canEvalTrue_iff_aux d (ch[i]) x a b (hch_lt i hi)).mp (hall i hi)).choose
              else .leaf
            refine ⟨mkNoiseList ch.length 0 f, fun i hi => ?_⟩
            rw [getD_mkNoiseList ch.length 0 i f hi, Nat.zero_add]
            dsimp only [f]
            simp only [hi, ↓reduceDIte]
            exact Classical.choose_spec
              ((canEvalTrue_iff_aux d (ch[i]) x a b (hch_lt i hi)).mp (hall i hi))
          rcases hl with ⟨l, hl⟩
          refine ⟨.gate none l, ?_, ?_⟩
          · dsimp only [KFormula.IsBudget]
            rw [show (KNoise.gate none l).shortAt ch.length = none from rfl]
            exact isBudgetList_of_forall ch (.gate none l) 0 a b fun i hi => by
              dsimp only [KNoise.childAt]; rw [Nat.zero_add]; exact (hl i hi).1
          · dsimp only [KFormula.evalErr]
            rw [show (KNoise.gate none l).shortAt ch.length = none from rfl]
            exact evalErrAll_of_forall (.gate none l) 0 ch x fun i hi => by
              dsimp only [KNoise.childAt]; rw [Nat.zero_add]; exact (hl i hi).2
        · obtain ⟨Ei, hEi_bud, hEi_ev⟩ :=
            (canEvalTrue_iff_aux d (ch[i]) x a (b - 1) (hch_lt i hi)).mp hci
          let E : KNoise := .gate (some i) (mkNoiseList ch.length 0 fun j =>
            if j = i then Ei else .leaf)
          have hs : E.shortAt ch.length = some i := by simp [E, KNoise.shortAt, hi]
          refine ⟨E, ?_, ?_⟩
          · dsimp only [KFormula.IsBudget]; rw [hs]
            refine ⟨hb, isBudgetList_of_forall ch E 0 a (b - 1) fun j hj => ?_⟩
            dsimp only [E, KNoise.childAt]
            rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
            by_cases hji : j = i
            · subst hji; simpa using hEi_bud
            · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
          · dsimp only [KFormula.evalErr]; rw [hs]; dsimp only
            rw [evalErrNth_eq_getElem i ch (E.childAt i) true x hi]
            dsimp only [E, KNoise.childAt]
            rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
            simpa using hEi_ev
      · rintro ⟨E, hbud, hev⟩
        dsimp only [KFormula.IsBudget] at hbud
        dsimp only [KFormula.evalErr] at hev
        cases hs : E.shortAt ch.length with
        | none =>
            rw [hs] at hbud hev
            refine Or.inl fun i hi =>
              (canEvalTrue_iff_aux d (ch[i]) x a b (hch_lt i hi)).mpr ?_
            exact ⟨E.childAt i, by simpa [Nat.zero_add] using isBudgetList_getElem hbud i hi,
              by simpa [Nat.zero_add] using evalErrAll_mem_of_true E 0 ch x i hi hev⟩
        | some idx =>
            rw [hs] at hbud hev
            have hlt := shortAt_lt hs
            dsimp only at hev
            rw [evalErrNth_eq_getElem idx ch (E.childAt idx) true x hlt] at hev
            refine Or.inr ⟨hbud.1, idx, hlt,
              (canEvalTrue_iff_aux d (ch[idx]) x a (b - 1) (hch_lt idx hlt)).mpr ?_⟩
            exact ⟨E.childAt idx,
              by simpa [Nat.zero_add] using isBudgetList_getElem hbud.2 idx hlt, hev⟩
  | d + 1, .or ch, x, a, b, hsz => by
      dsimp only [KFormula.canEvalTrue]
      rw [Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq,
        canEvalTrueAny_iff_exists, canEvalTrueAny_iff_exists]
      have hch_lt : ∀ i (hi : i < ch.length), sizeOf (ch[i]) ≤ d := fun i hi => by
        have h1 : sizeOf (ch[i]) < sizeOf (KFormula.or ch) :=
          Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hi)) (by simp +arith)
        omega
      constructor
      · rintro (⟨i, hi, hci⟩ | ⟨ha, i, hi, hci⟩)
        · obtain ⟨Ei, hEi_bud, hEi_ev⟩ :=
            (canEvalTrue_iff_aux d (ch[i]) x a b (hch_lt i hi)).mp hci
          let E : KNoise := .gate none (mkNoiseList ch.length 0 fun j =>
            if j = i then Ei else .leaf)
          have hs : E.shortAt ch.length = none := rfl
          refine ⟨E, ?_, ?_⟩
          · dsimp only [KFormula.IsBudget]; rw [hs]
            refine isBudgetList_of_forall ch E 0 a b fun j hj => ?_
            dsimp only [E, KNoise.childAt]
            rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
            by_cases hji : j = i
            · subst hji; simpa using hEi_bud
            · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
          · dsimp only [KFormula.evalErr]; rw [hs]
            refine evalErrAny_of_exists E 0 ch x i hi ?_
            dsimp only [E, KNoise.childAt]
            rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
            simpa using hEi_ev
        · obtain ⟨Ei, hEi_bud, hEi_ev⟩ :=
            (canEvalTrue_iff_aux d (ch[i]) x (a - 1) b (hch_lt i hi)).mp hci
          let E : KNoise := .gate (some i) (mkNoiseList ch.length 0 fun j =>
            if j = i then Ei else .leaf)
          have hs : E.shortAt ch.length = some i := by simp [E, KNoise.shortAt, hi]
          refine ⟨E, ?_, ?_⟩
          · dsimp only [KFormula.IsBudget]; rw [hs]
            refine ⟨ha, isBudgetList_of_forall ch E 0 (a - 1) b fun j hj => ?_⟩
            dsimp only [E, KNoise.childAt]
            rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
            by_cases hji : j = i
            · subst hji; simpa using hEi_bud
            · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
          · dsimp only [KFormula.evalErr]; rw [hs]; dsimp only
            rw [evalErrNth_eq_getElem i ch (E.childAt i) false x hi]
            dsimp only [E, KNoise.childAt]
            rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
            simpa using hEi_ev
      · rintro ⟨E, hbud, hev⟩
        dsimp only [KFormula.IsBudget] at hbud
        dsimp only [KFormula.evalErr] at hev
        cases hs : E.shortAt ch.length with
        | none =>
            rw [hs] at hbud hev
            rcases exists_of_evalErrAny E 0 ch x hev with ⟨i, hi, hci⟩
            refine Or.inl ⟨i, hi, (canEvalTrue_iff_aux d (ch[i]) x a b (hch_lt i hi)).mpr ?_⟩
            exact ⟨E.childAt i, by simpa [Nat.zero_add] using isBudgetList_getElem hbud i hi,
              by simpa [Nat.zero_add] using hci⟩
        | some idx =>
            rw [hs] at hbud hev
            have hlt := shortAt_lt hs
            dsimp only at hev
            rw [evalErrNth_eq_getElem idx ch (E.childAt idx) false x hlt] at hev
            refine Or.inr ⟨hbud.1, idx, hlt,
              (canEvalTrue_iff_aux d (ch[idx]) x (a - 1) b (hch_lt idx hlt)).mpr ?_⟩
            exact ⟨E.childAt idx,
              by simpa [Nat.zero_add] using isBudgetList_getElem hbud.2 idx hlt, hev⟩

private theorem canEvalTrue_iff {n : Nat} (Φ : KFormula n) (x : Assignment n) (a b : Nat) :
    Φ.canEvalTrue x a b = true ↔ ∃ E : KNoise, Φ.IsBudget E a b ∧ Φ.evalErr E x = true :=
  canEvalTrue_iff_aux (sizeOf Φ) Φ x a b le_rfl

private theorem reach_and_reachTrue_iff_aux {n : Nat} :
    ∀ (p : GatePath) (Φ : KFormula n) (x : Assignment n) (a b : Nat),
      (reachTrueAux p Φ x a b = true ↔
        ∃ E : KNoise, Φ.IsBudget E a b ∧ Φ.evalErr E x = true ∧ Φ.ExecReaches E x p) ∧
      (reachAux p Φ x a b = true ↔
        ∃ E : KNoise, Φ.IsBudget E a b ∧ Φ.ExecReaches E x p)
  | [], Φ, x, a, b => by
      dsimp only [reachTrueAux, reachAux]
      constructor
      · simpa [KFormula.ExecReaches] using canEvalTrue_iff Φ x a b
      · exact ⟨fun _ => ⟨.leaf, KFormula.isBudget_leaf _ _ _, trivial⟩, fun _ => rfl⟩
  | i :: rest, .const _, _, _, _ =>
      ⟨⟨fun h => (by cases h), fun ⟨_, _, _, hr⟩ => (by cases hr)⟩,
       ⟨fun h => (by cases h), fun ⟨_, _, hr⟩ => (by cases hr)⟩⟩
  | i :: rest, .atom _ _, _, _, _ =>
      ⟨⟨fun h => (by cases h), fun ⟨_, _, _, hr⟩ => (by cases hr)⟩,
       ⟨fun h => (by cases h), fun ⟨_, _, hr⟩ => (by cases hr)⟩⟩
  | i :: rest, .and ch, x, a, b => by
      dsimp only [reachTrueAux, reachAux]
      by_cases hi : i < ch.length
      · rw [List.getElem?_eq_getElem hi]
        dsimp only
        have ih1 := reach_and_reachTrue_iff_aux rest (ch[i]) x a b
        have ih2 := reach_and_reachTrue_iff_aux rest (ch[i]) x a (b - 1)
        constructor
        · rw [Bool.or_eq_true, Bool.and_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq,
            allExceptCanEvalTrue_iff]
          constructor
          · rintro (⟨hall, hrt⟩ | ⟨hb, hrt⟩)
            · obtain ⟨Ei, hEi_bud, hEi_ev, hEi_r⟩ := ih1.1.mp hrt
              let f : Nat → KNoise := fun j =>
                if hj : j < ch.length then
                  if hji : j = i then Ei
                  else ((canEvalTrue_iff (ch[j]) x a b).mp
                    (hall j hj (by simpa using hji))).choose
                else .leaf
              let E : KNoise := .gate none (mkNoiseList ch.length 0 f)
              refine ⟨E, ?_, ?_, ?_⟩
              · dsimp only [KFormula.IsBudget]
                rw [show E.shortAt ch.length = none from rfl]
                refine isBudgetList_of_forall ch E 0 a b fun j hj => ?_
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j f hj, Nat.zero_add]
                dsimp only [f]; simp only [hj, ↓reduceDIte]
                by_cases hji : j = i
                · subst hji; simp [hEi_bud]
                · simp only [hji, ↓reduceDIte]
                  exact (Classical.choose_spec ((canEvalTrue_iff (ch[j]) x a b).mp
                    (hall j hj (by simpa using hji)))).1
              · dsimp only [KFormula.evalErr]
                rw [show E.shortAt ch.length = none from rfl]
                refine evalErrAll_of_forall E 0 ch x fun j hj => ?_
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j f hj, Nat.zero_add]
                dsimp only [f]; simp only [hj, ↓reduceDIte]
                by_cases hji : j = i
                · subst hji; simp [hEi_ev]
                · simp only [hji, ↓reduceDIte]
                  exact (Classical.choose_spec ((canEvalTrue_iff (ch[j]) x a b).mp
                    (hall j hj (by simpa using hji)))).2
              · dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]
                rw [show E.shortAt ch.length = none from rfl]
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i f hi, Nat.zero_add]
                dsimp only [f]; simp [hi, hEi_r]
            · obtain ⟨Ei, hEi_bud, hEi_ev, hEi_r⟩ := ih2.1.mp hrt
              let E : KNoise := .gate (some i) (mkNoiseList ch.length 0 fun j =>
                if j = i then Ei else .leaf)
              have hs : E.shortAt ch.length = some i := by simp [E, KNoise.shortAt, hi]
              refine ⟨E, ?_, ?_, ?_⟩
              · dsimp only [KFormula.IsBudget]; rw [hs]
                refine ⟨hb, isBudgetList_of_forall ch E 0 a (b - 1) fun j hj => ?_⟩
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
                by_cases hji : j = i
                · subst hji; simpa using hEi_bud
                · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
              · dsimp only [KFormula.evalErr]; rw [hs]; dsimp only
                rw [evalErrNth_eq_getElem i ch (E.childAt i) true x hi]
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using hEi_ev
              · dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]; rw [hs]
                refine ⟨rfl, ?_⟩
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using hEi_r
          · rintro ⟨E, hbud, hev, hr⟩
            dsimp only [KFormula.IsBudget] at hbud
            dsimp only [KFormula.evalErr] at hev
            dsimp only [KFormula.ExecReaches] at hr
            simp only [hi, ↓reduceDIte] at hr
            cases hs : E.shortAt ch.length with
            | none =>
                rw [hs] at hbud hev hr
                refine Or.inl ⟨fun j hj _ => (canEvalTrue_iff (ch[j]) x a b).mpr ?_,
                  ih1.1.mpr ?_⟩
                · exact ⟨E.childAt j,
                    by simpa [Nat.zero_add] using isBudgetList_getElem hbud j hj,
                    by simpa [Nat.zero_add] using evalErrAll_mem_of_true E 0 ch x j hj hev⟩
                · exact ⟨E.childAt i,
                    by simpa [Nat.zero_add] using isBudgetList_getElem hbud i hi,
                    by simpa [Nat.zero_add] using evalErrAll_mem_of_true E 0 ch x i hi hev, hr⟩
            | some j =>
                rw [hs] at hbud hev hr
                rcases hr with ⟨rfl, hr'⟩
                dsimp only at hev
                rw [evalErrNth_eq_getElem j ch (E.childAt j) true x hi] at hev
                exact Or.inr ⟨hbud.1, ih2.1.mpr
                  ⟨E.childAt j, by simpa [Nat.zero_add] using isBudgetList_getElem hbud.2 j hi,
                    hev, hr'⟩⟩
        · rw [Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq]
          constructor
          · rintro (hr | ⟨hb, hr⟩)
            · obtain ⟨Ei, hEi_bud, hEi_r⟩ := ih1.2.mp hr
              let E : KNoise := .gate none (mkNoiseList ch.length 0 fun j =>
                if j = i then Ei else .leaf)
              refine ⟨E, ?_, ?_⟩
              · dsimp only [KFormula.IsBudget]
                rw [show E.shortAt ch.length = none from rfl]
                refine isBudgetList_of_forall ch E 0 a b fun j hj => ?_
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
                by_cases hji : j = i
                · subst hji; simpa using hEi_bud
                · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
              · dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]
                rw [show E.shortAt ch.length = none from rfl]
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using hEi_r
            · obtain ⟨Ei, hEi_bud, hEi_r⟩ := ih2.2.mp hr
              let E : KNoise := .gate (some i) (mkNoiseList ch.length 0 fun j =>
                if j = i then Ei else .leaf)
              have hs : E.shortAt ch.length = some i := by simp [E, KNoise.shortAt, hi]
              refine ⟨E, ?_, ?_⟩
              · dsimp only [KFormula.IsBudget]; rw [hs]
                refine ⟨hb, isBudgetList_of_forall ch E 0 a (b - 1) fun j hj => ?_⟩
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
                by_cases hji : j = i
                · subst hji; simpa using hEi_bud
                · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
              · dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]; rw [hs]
                refine ⟨rfl, ?_⟩
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using hEi_r
          · rintro ⟨E, hbud, hr⟩
            dsimp only [KFormula.IsBudget] at hbud
            dsimp only [KFormula.ExecReaches] at hr
            simp only [hi, ↓reduceDIte] at hr
            cases hs : E.shortAt ch.length with
            | none =>
                rw [hs] at hbud hr
                exact Or.inl (ih1.2.mpr
                  ⟨E.childAt i, by simpa [Nat.zero_add] using isBudgetList_getElem hbud i hi, hr⟩)
            | some j =>
                rw [hs] at hbud hr
                rcases hr with ⟨rfl, hr'⟩
                exact Or.inr ⟨hbud.1, ih2.2.mpr
                  ⟨E.childAt j, by simpa [Nat.zero_add] using isBudgetList_getElem hbud.2 j hi,
                    hr'⟩⟩
      · have hnone : ch[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
        rw [hnone]
        constructor
        · constructor
          · intro h; cases h
          · rintro ⟨_, _, _, hr⟩; dsimp only [KFormula.ExecReaches] at hr; simp [hi] at hr
        · constructor
          · intro h; cases h
          · rintro ⟨_, _, hr⟩; dsimp only [KFormula.ExecReaches] at hr; simp [hi] at hr
  | i :: rest, .or ch, x, a, b => by
      dsimp only [reachTrueAux, reachAux]
      by_cases hi : i < ch.length
      · rw [List.getElem?_eq_getElem hi]
        dsimp only
        have ih1 := reach_and_reachTrue_iff_aux rest (ch[i]) x a b
        have ih2 := reach_and_reachTrue_iff_aux rest (ch[i]) x (a - 1) b
        constructor
        · rw [Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq]
          constructor
          · rintro (hrt | ⟨ha, hrt⟩)
            · obtain ⟨Ei, hEi_bud, hEi_ev, hEi_r⟩ := ih1.1.mp hrt
              let E : KNoise := .gate none (mkNoiseList ch.length 0 fun j =>
                if j = i then Ei else .leaf)
              refine ⟨E, ?_, ?_, ?_⟩
              · dsimp only [KFormula.IsBudget]
                rw [show E.shortAt ch.length = none from rfl]
                refine isBudgetList_of_forall ch E 0 a b fun j hj => ?_
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
                by_cases hji : j = i
                · subst hji; simpa using hEi_bud
                · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
              · dsimp only [KFormula.evalErr]
                rw [show E.shortAt ch.length = none from rfl]
                refine evalErrAny_of_exists E 0 ch x i hi ?_
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using hEi_ev
              · dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]
                rw [show E.shortAt ch.length = none from rfl]
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using ⟨hEi_ev, hEi_r⟩
            · obtain ⟨Ei, hEi_bud, hEi_ev, hEi_r⟩ := ih2.1.mp hrt
              let E : KNoise := .gate (some i) (mkNoiseList ch.length 0 fun j =>
                if j = i then Ei else .leaf)
              have hs : E.shortAt ch.length = some i := by simp [E, KNoise.shortAt, hi]
              refine ⟨E, ?_, ?_, ?_⟩
              · dsimp only [KFormula.IsBudget]; rw [hs]
                refine ⟨ha, isBudgetList_of_forall ch E 0 (a - 1) b fun j hj => ?_⟩
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
                by_cases hji : j = i
                · subst hji; simpa using hEi_bud
                · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
              · dsimp only [KFormula.evalErr]; rw [hs]; dsimp only
                rw [evalErrNth_eq_getElem i ch (E.childAt i) false x hi]
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using hEi_ev
              · dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]; rw [hs]
                refine ⟨rfl, ?_⟩
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using hEi_r
          · rintro ⟨E, hbud, hev, hr⟩
            dsimp only [KFormula.IsBudget] at hbud
            dsimp only [KFormula.evalErr] at hev
            dsimp only [KFormula.ExecReaches] at hr
            simp only [hi, ↓reduceDIte] at hr
            cases hs : E.shortAt ch.length with
            | none =>
                rw [hs] at hbud hr
                exact Or.inl (ih1.1.mpr
                  ⟨E.childAt i, by simpa [Nat.zero_add] using isBudgetList_getElem hbud i hi,
                    hr.1, hr.2⟩)
            | some j =>
                rw [hs] at hbud hev hr
                rcases hr with ⟨rfl, hr'⟩
                dsimp only at hev
                rw [evalErrNth_eq_getElem j ch (E.childAt j) false x hi] at hev
                exact Or.inr ⟨hbud.1, ih2.1.mpr
                  ⟨E.childAt j, by simpa [Nat.zero_add] using isBudgetList_getElem hbud.2 j hi,
                    hev, hr'⟩⟩
        · rw [Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq]
          constructor
          · rintro (hrt | ⟨ha, hr⟩)
            · obtain ⟨Ei, hEi_bud, hEi_ev, hEi_r⟩ := ih1.1.mp hrt
              let E : KNoise := .gate none (mkNoiseList ch.length 0 fun j =>
                if j = i then Ei else .leaf)
              refine ⟨E, ?_, ?_⟩
              · dsimp only [KFormula.IsBudget]
                rw [show E.shortAt ch.length = none from rfl]
                refine isBudgetList_of_forall ch E 0 a b fun j hj => ?_
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
                by_cases hji : j = i
                · subst hji; simpa using hEi_bud
                · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
              · dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]
                rw [show E.shortAt ch.length = none from rfl]
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using ⟨hEi_ev, hEi_r⟩
            · obtain ⟨Ei, hEi_bud, hEi_r⟩ := ih2.2.mp hr
              let E : KNoise := .gate (some i) (mkNoiseList ch.length 0 fun j =>
                if j = i then Ei else .leaf)
              have hs : E.shortAt ch.length = some i := by simp [E, KNoise.shortAt, hi]
              refine ⟨E, ?_, ?_⟩
              · dsimp only [KFormula.IsBudget]; rw [hs]
                refine ⟨ha, isBudgetList_of_forall ch E 0 (a - 1) b fun j hj => ?_⟩
                dsimp only [E, KNoise.childAt]
                rw [Nat.zero_add, getD_mkNoiseList ch.length 0 j _ hj, Nat.zero_add]
                by_cases hji : j = i
                · subst hji; simpa using hEi_bud
                · simp only [hji, ↓reduceIte]; exact KFormula.isBudget_leaf _ _ _
              · dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]; rw [hs]
                refine ⟨rfl, ?_⟩
                dsimp only [E, KNoise.childAt]
                rw [getD_mkNoiseList ch.length 0 i _ hi, Nat.zero_add]
                simpa using hEi_r
          · rintro ⟨E, hbud, hr⟩
            dsimp only [KFormula.IsBudget] at hbud
            dsimp only [KFormula.ExecReaches] at hr
            simp only [hi, ↓reduceDIte] at hr
            cases hs : E.shortAt ch.length with
            | none =>
                rw [hs] at hbud hr
                exact Or.inl (ih1.1.mpr
                  ⟨E.childAt i, by simpa [Nat.zero_add] using isBudgetList_getElem hbud i hi,
                    hr.1, hr.2⟩)
            | some j =>
                rw [hs] at hbud hr
                rcases hr with ⟨rfl, hr'⟩
                exact Or.inr ⟨hbud.1, ih2.2.mpr
                  ⟨E.childAt j, by simpa [Nat.zero_add] using isBudgetList_getElem hbud.2 j hi,
                    hr'⟩⟩
      · have hnone : ch[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
        rw [hnone]
        constructor
        · constructor
          · intro h; cases h
          · rintro ⟨_, _, _, hr⟩; dsimp only [KFormula.ExecReaches] at hr; simp [hi] at hr
        · constructor
          · intro h; cases h
          · rintro ⟨_, _, hr⟩; dsimp only [KFormula.ExecReaches] at hr; simp [hi] at hr

/-- **`Claim A.2` (`BEGY '19 Appendix A`):**
Computable dynamic programming `Φ.Reach x a b p` holds iff there exists an `(a, b)`-budget
short-circuit noise `E` under which `Φ` traverses path `p` on input `x`. -/
theorem begy_claim_A_2 {n : Nat} (Φ : KFormula n) (x : Assignment n) (a b : Nat) (p : GatePath) :
    Φ.Reach x a b p = true ↔
      ∃ E : KNoise, Φ.IsBudget E a b ∧ Φ.ExecReaches E x p :=
  (reach_and_reachTrue_iff_aux p Φ x a b).2

private theorem length_pruneUnreachableList {n : Nat} (root : KFormula n) (a b : Nat)
    (p : GatePath) : ∀ (k : Nat) (ch : List (KFormula n)),
      (KFormula.pruneUnreachableList root a b p k ch).length = ch.length
  | _, [] => rfl
  | k, _ :: t => congrArg Nat.succ (length_pruneUnreachableList root a b p (k + 1) t)

private theorem getElem_pruneUnreachableList {n : Nat} (root : KFormula n) (a b : Nat)
    (p : GatePath) : ∀ (k i : Nat) (ch : List (KFormula n)) (hi : i < ch.length),
      GetElem.getElem (KFormula.pruneUnreachableList root a b p k ch) i
          (by rw [length_pruneUnreachableList]; exact hi) =
        KFormula.pruneUnreachableAux root a b (p ++ [k + i]) (ch[i]'hi)
  | _, _, [], hi => by simp at hi
  | k, 0, c :: _, _ => by simp [KFormula.pruneUnreachableList]
  | k, i + 1, _ :: t, hi => by
      have hi1 : i < t.length := by simp at hi; omega
      have ih := getElem_pruneUnreachableList root a b p (k + 1) i t hi1
      have heq : k + 1 + i = k + (i + 1) := by omega
      simpa [KFormula.pruneUnreachableList, heq] using ih

private theorem prune_evalErr_le_aux {n : Nat} (root : KFormula n) (a b : Nat) :
    ∀ (d : Nat) (u : KFormula n) (p : GatePath) (E : KNoise) (x : Assignment n),
      sizeOf u ≤ d →
      (KFormula.pruneUnreachableAux root a b p u).evalErr E x = true → u.evalErr E x = true
  | 0, u, _, _, _, hsz, _ => by
      have hpos : 0 < sizeOf u := by cases u <;> simp +arith
      omega
  | _ + 1, .const c, _, _, _, _, h => h
  | _ + 1, .atom _ _, _, _, _, _, h => h
  | d + 1, .and ch, p, E, x, hsz, h => by
      dsimp only [KFormula.pruneUnreachableAux] at h
      split_ifs at h
      · dsimp only [KFormula.evalErr] at h ⊢
        rw [length_pruneUnreachableList] at h
        have hch_lt : ∀ i (hi : i < ch.length), sizeOf (ch[i]) ≤ d := fun i hi => by
          have h1 : sizeOf (ch[i]) < sizeOf (KFormula.and ch) :=
            Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hi)) (by simp +arith)
          omega
        cases hs : E.shortAt ch.length with
        | none =>
            rw [hs] at h
            dsimp only at h ⊢
            refine evalErrAll_of_forall E 0 ch x fun i hi => ?_
            have h1 := evalErrAll_mem_of_true E 0 _ x i
              (by rw [length_pruneUnreachableList]; exact hi) h
            rw [getElem_pruneUnreachableList root a b p 0 i ch hi, Nat.zero_add] at h1
            simpa [Nat.zero_add] using prune_evalErr_le_aux root a b d (ch[i]) (p ++ [i])
              (E.childAt i) x (hch_lt i hi) h1
        | some idx =>
            rw [hs] at h
            dsimp only at h ⊢
            have hlt := shortAt_lt hs
            rw [evalErrNth_eq_getElem idx ch (E.childAt idx) true x hlt]
            rw [evalErrNth_eq_getElem idx _ (E.childAt idx) true x
              (by rw [length_pruneUnreachableList]; exact hlt)] at h
            rw [getElem_pruneUnreachableList root a b p 0 idx ch hlt, Nat.zero_add] at h
            exact prune_evalErr_le_aux root a b d (ch[idx]) (p ++ [idx]) (E.childAt idx) x
              (hch_lt idx hlt) h
      · dsimp only [KFormula.evalErr] at h; cases h
  | d + 1, .or ch, p, E, x, hsz, h => by
      dsimp only [KFormula.pruneUnreachableAux] at h
      split_ifs at h
      · dsimp only [KFormula.evalErr] at h ⊢
        rw [length_pruneUnreachableList] at h
        have hch_lt : ∀ i (hi : i < ch.length), sizeOf (ch[i]) ≤ d := fun i hi => by
          have h1 : sizeOf (ch[i]) < sizeOf (KFormula.or ch) :=
            Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hi)) (by simp +arith)
          omega
        cases hs : E.shortAt ch.length with
        | none =>
            rw [hs] at h
            dsimp only at h ⊢
            rcases exists_of_evalErrAny E 0 _ x h with ⟨i, hi, h1⟩
            have hi' : i < ch.length := by rw [length_pruneUnreachableList] at hi; exact hi
            rw [getElem_pruneUnreachableList root a b p 0 i ch hi', Nat.zero_add] at h1
            refine evalErrAny_of_exists E 0 ch x i hi' ?_
            simpa [Nat.zero_add] using prune_evalErr_le_aux root a b d (ch[i]) (p ++ [i])
              (E.childAt i) x (hch_lt i hi') h1
        | some idx =>
            rw [hs] at h
            dsimp only at h ⊢
            have hlt := shortAt_lt hs
            rw [evalErrNth_eq_getElem idx ch (E.childAt idx) false x hlt]
            rw [evalErrNth_eq_getElem idx _ (E.childAt idx) false x
              (by rw [length_pruneUnreachableList]; exact hlt)] at h
            rw [getElem_pruneUnreachableList root a b p 0 idx ch hlt, Nat.zero_add] at h
            exact prune_evalErr_le_aux root a b d (ch[idx]) (p ++ [idx]) (E.childAt idx) x
              (hch_lt idx hlt) h
      · dsimp only [KFormula.evalErr] at h; cases h

private theorem evalErr_le_prune_aux {n : Nat} (root : KFormula n) (a b : Nat) :
    ∀ (d : Nat) (u : KFormula n) (p : GatePath) (E : KNoise) (x : Assignment n),
      sizeOf u ≤ d →
      (∀ q : GatePath, u.ExecReaches E x q → root.Reach x a b (p ++ q) = true) →
      u.evalErr E x = true →
      (KFormula.pruneUnreachableAux root a b p u).evalErr E x = true
  | 0, u, _, _, _, hsz, _, _ => by
      have hpos : 0 < sizeOf u := by cases u <;> simp +arith
      omega
  | _ + 1, .const c, _, _, _, _, _, h => h
  | _ + 1, .atom _ _, _, _, _, _, _, h => h
  | d + 1, .and ch, p, E, x, hsz, himp, hev => by
      have hp : root.ReachAny a b p = true := by
        dsimp only [KFormula.ReachAny]
        exact List.any_eq_true.mpr ⟨x, mem_allAssignments x, by simpa using himp [] trivial⟩
      dsimp only [KFormula.pruneUnreachableAux]
      simp only [hp, ↓reduceIte]
      dsimp only [KFormula.evalErr] at hev ⊢
      rw [length_pruneUnreachableList]
      have hch_lt : ∀ i (hi : i < ch.length), sizeOf (ch[i]) ≤ d := fun i hi => by
        have h1 : sizeOf (ch[i]) < sizeOf (KFormula.and ch) :=
          Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hi)) (by simp +arith)
        omega
      cases hs : E.shortAt ch.length with
      | none =>
          rw [hs] at hev
          dsimp only at hev ⊢
          refine evalErrAll_of_forall E 0 _ x fun i hi => ?_
          have hi' : i < ch.length := by rw [length_pruneUnreachableList] at hi; exact hi
          rw [getElem_pruneUnreachableList root a b p 0 i ch hi', Nat.zero_add]
          refine evalErr_le_prune_aux root a b d (ch[i]) (p ++ [i]) (E.childAt i) x (hch_lt i hi') ?_
            (by simpa [Nat.zero_add] using evalErrAll_mem_of_true E 0 ch x i hi' hev)
          intro q hq
          have hr : (KFormula.and ch).ExecReaches E x (i :: q) := by
            dsimp only [KFormula.ExecReaches]; simp only [hi', ↓reduceDIte]; rw [hs]; exact hq
          simpa [List.append_assoc] using himp (i :: q) hr
      | some idx =>
          rw [hs] at hev
          dsimp only at hev ⊢
          have hlt := shortAt_lt hs
          rw [evalErrNth_eq_getElem idx _ (E.childAt idx) true x
            (by rw [length_pruneUnreachableList]; exact hlt)]
          rw [evalErrNth_eq_getElem idx ch (E.childAt idx) true x hlt] at hev
          rw [getElem_pruneUnreachableList root a b p 0 idx ch hlt, Nat.zero_add]
          refine evalErr_le_prune_aux root a b d (ch[idx]) (p ++ [idx]) (E.childAt idx) x
            (hch_lt idx hlt) ?_ hev
          intro q hq
          have hr : (KFormula.and ch).ExecReaches E x (idx :: q) := by
            dsimp only [KFormula.ExecReaches]; simp only [hlt, ↓reduceDIte]; rw [hs]; exact ⟨rfl, hq⟩
          simpa [List.append_assoc] using himp (idx :: q) hr
  | d + 1, .or ch, p, E, x, hsz, himp, hev => by
      have hp : root.ReachAny a b p = true := by
        dsimp only [KFormula.ReachAny]
        exact List.any_eq_true.mpr ⟨x, mem_allAssignments x, by simpa using himp [] trivial⟩
      dsimp only [KFormula.pruneUnreachableAux]
      simp only [hp, ↓reduceIte]
      dsimp only [KFormula.evalErr] at hev ⊢
      rw [length_pruneUnreachableList]
      have hch_lt : ∀ i (hi : i < ch.length), sizeOf (ch[i]) ≤ d := fun i hi => by
        have h1 : sizeOf (ch[i]) < sizeOf (KFormula.or ch) :=
          Nat.lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hi)) (by simp +arith)
        omega
      cases hs : E.shortAt ch.length with
      | none =>
          rw [hs] at hev
          dsimp only at hev ⊢
          rcases exists_of_evalErrAny E 0 ch x hev with ⟨i, hi, hci⟩
          refine evalErrAny_of_exists E 0 _ x i (by rw [length_pruneUnreachableList]; exact hi) ?_
          rw [getElem_pruneUnreachableList root a b p 0 i ch hi, Nat.zero_add]
          rw [Nat.zero_add] at hci
          refine evalErr_le_prune_aux root a b d (ch[i]) (p ++ [i]) (E.childAt i) x
            (hch_lt i hi) ?_ hci
          intro q hq
          have hr : (KFormula.or ch).ExecReaches E x (i :: q) := by
            dsimp only [KFormula.ExecReaches]; simp only [hi, ↓reduceDIte]; rw [hs]; exact ⟨hci, hq⟩
          simpa [List.append_assoc] using himp (i :: q) hr
      | some idx =>
          rw [hs] at hev
          dsimp only at hev ⊢
          have hlt := shortAt_lt hs
          rw [evalErrNth_eq_getElem idx _ (E.childAt idx) false x
            (by rw [length_pruneUnreachableList]; exact hlt)]
          rw [evalErrNth_eq_getElem idx ch (E.childAt idx) false x hlt] at hev
          rw [getElem_pruneUnreachableList root a b p 0 idx ch hlt, Nat.zero_add]
          refine evalErr_le_prune_aux root a b d (ch[idx]) (p ++ [idx]) (E.childAt idx) x
            (hch_lt idx hlt) ?_ hev
          intro q hq
          have hr : (KFormula.or ch).ExecReaches E x (idx :: q) := by
            dsimp only [KFormula.ExecReaches]; simp only [hlt, ↓reduceDIte]; rw [hs]; exact ⟨rfl, hq⟩
          simpa [List.append_assoc] using himp (idx :: q) hr

/-- **`Theorem A.3` (`BEGY '19 Appendix A`):**
1. `Φ.ReachAny a b p = true ↔ ∃ x E, Φ.IsBudget E a b ∧ Φ.ExecReaches E x p`.
2. Pruning all unreachable subformulas (`Φ.pruneUnreachable a b`) preserves `Φ.evalErr E x`
   identically under every `(a, b)`-budget short-circuit error pattern `E` and every input `x`. -/
theorem begy_theorem_A_3 {n : Nat} (Φ : KFormula n) (a b : Nat) :
    (∀ p : GatePath, Φ.ReachAny a b p = true ↔
      ∃ (x : Assignment n) (E : KNoise), Φ.IsBudget E a b ∧ Φ.ExecReaches E x p) ∧
    (∀ (E : KNoise) (x : Assignment n), Φ.IsBudget E a b →
      (Φ.pruneUnreachable a b).evalErr E x = Φ.evalErr E x) := by
  constructor
  · intro p
    dsimp only [KFormula.ReachAny]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, _, hrx⟩
      obtain ⟨E, hbud, hr⟩ := (begy_claim_A_2 Φ x a b p).mp hrx
      exact ⟨x, E, hbud, hr⟩
    · rintro ⟨x, E, hbud, hr⟩
      exact ⟨x, mem_allAssignments x, (begy_claim_A_2 Φ x a b p).mpr ⟨E, hbud, hr⟩⟩
  · intro E x hbud
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact prune_evalErr_le_aux Φ a b (sizeOf Φ) Φ [] E x le_rfl
    · exact evalErr_le_prune_aux Φ a b (sizeOf Φ) Φ [] E x le_rfl fun q hq =>
        (begy_claim_A_2 Φ x a b ([] ++ q)).mpr ⟨E, hbud, hq⟩

/-- Concrete `AND₂` formula `(false ∨ x₀) ∧ (false ∨ x₁)` used for `P07`. -/
def and2Formula : KFormula 2 :=
  .and [.or [.const false, .atom ⟨0, by decide⟩ true],
        .or [.const false, .atom ⟨1, by decide⟩ true]]

/-- **`P07` (`AND₂` Unreachable-Subformula DP Certificate):**
At `(a = 0, b = 0)` only leaves `[0, 1]` and `[1, 1]` are reachable, whereas at `(a = 1, b = 0)`
short-circuiting one `∨`-gate renders all four leaves reachable (`by decide`). -/
theorem begy_p07_reach_and2_witness :
    and2Formula.ReachAny 0 0 [0, 0] = false ∧
    and2Formula.ReachAny 0 0 [0, 1] = true ∧
    and2Formula.ReachAny 0 0 [1, 0] = false ∧
    and2Formula.ReachAny 0 0 [1, 1] = true ∧
    and2Formula.ReachAny 1 0 [0, 0] = true ∧
    and2Formula.ReachAny 1 0 [0, 1] = true ∧
    and2Formula.ReachAny 1 0 [1, 0] = true ∧
    and2Formula.ReachAny 1 0 [1, 1] = true := by
  decide

private theorem nat_div_mul_le_res {b m k : Nat} :
    ((b * k) * m) / b ≤ ((b * k) * m) / b := le_rfl

/-- **`Theorem 6.11` & `Theorem 1.1` (`BEGY '19`, Main Constant-Fan-In `(1/5 - 2ε)` Construction):**
For every rational `ε = a / b` (`1 ≤ a`, `10 * a ≤ b`), there exist constants `A_eps, E_eps` and
alphabet bound `k_eps = (C + 1) * 4 * (C + 3)` (`C = chooseSmallC a b`) depending ONLY on `(a, b)`
such that every binary De Morgan formula `F₀` over `n` variables compiles into a non-degenerate
`KFormula n` `Φ` satisfying:
- constant fan-in `Φ.maxFanIn ≤ k_eps`,
- logarithmic depth `Φ.depth ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) / a + 5`,
- polynomial leaf size `Φ.leafSize ≤ A_eps * (3 * F₀.leafSize + 2) ^ E_eps`, and
- `(⌊(1/5 - 2ε) · Φ.depth⌋, ⌊(1/5 - 2ε) · Φ.depth⌋)`-short-circuit resilience computing `F₀.eval`. -/
theorem begy_theorem_6_11 {a b : Nat} (ha : 1 ≤ a) (hab : 10 * a ≤ b) :
    let C := chooseSmallC a b
    let k_eps := (C + 1) * 4 * (C + 3)
    ∃ A_eps E_eps : Nat,
      ∀ {n : Nat} (F₀ : DeMorganFormula n),
        ∃ Φ : KFormula n,
          Φ.NonDegenerate ∧
          Φ.maxFanIn ≤ k_eps ∧
          Φ.depth ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) / a + 5 ∧
          Φ.leafSize ≤ A_eps * (3 * F₀.leafSize + 2) ^ E_eps ∧
          Φ.ComputesDespite F₀.eval (((b - 10 * a) * Φ.depth) / (5 * b))
            (((b - 10 * a) * Φ.depth) / (5 * b)) := by
  intro C k_eps
  have hC : 4 ≤ C := chooseSmallC_ge_four a b
  let S := Fintype.card (SmallMsg C)
  let sLog := Nat.log2 S + 1
  refine ⟨2 ^ (sLog * (8 * b + 5)), 12 * b * sLog, fun {n} F₀ => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    let Φ : KFormula 0 := .const (F₀.eval fun i => i.elim0)
    refine ⟨Φ, trivial, Nat.zero_le _, Nat.zero_le _, ?_, fun x E _ => ?_⟩
    · have hp : 1 ≤ (3 * F₀.leafSize + 2) ^ (12 * b * sLog) := Nat.pow_pos (by omega)
      have ha_pos : 1 ≤ 2 ^ (sLog * (8 * b + 5)) := Nat.pow_pos (by omega)
      have hmul : 1 * 1 ≤ 2 ^ (sLog * (8 * b + 5)) * (3 * F₀.leafSize + 2) ^ (12 * b * sLog) :=
        Nat.mul_le_mul ha_pos hp
      simpa [Φ, KFormula.leafSize] using hmul
    · have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hx]
      rfl
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨Fbal, hFbal_d, _, hFbal_ev⟩ := spira_deMorgan_balance F₀
    let π_kw := deMorganToKW hn Fbal
    let π₀ := commToBinAlt π_kw
    have hπ₀_spec := commToBinAlt_spec π_kw
    have hπ₀_len : π₀.len ≤ 12 * Nat.log2 (3 * F₀.leafSize + 2) + 8 := by
      dsimp only [π₀]
      rw [hπ₀_spec.1, deMorganToKW_depth]
      omega
    have hmax_len : max π₀.len 1 ≤ 12 * Nat.log2 (3 * F₀.leafSize + 2) + 8 :=
      max_le hπ₀_len (by omega)
    let M := max π₀.len 1
    let m := ceilDiv (b * M) (5 * a)
    have hb_pos : 0 < b := by omega
    have h5a_pos : 0 < 5 * a := by omega
    have hbm_le : b * M ≤ 5 * a * m := by
      have hlt := Nat.lt_div_mul_add (a := b * M + 5 * a - 1) (b := 5 * a) h5a_pos
      have hm_eq : m = (b * M + 5 * a - 1) / (5 * a) := rfl
      rw [← hm_eq] at hlt
      rw [Nat.mul_comm (5 * a) m]
      omega
    have hpm : max π₀.len 1 ≤ 5 * a * m / b :=
      (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [Nat.mul_comm]; exact hbm_le)
    have h5am_ub : 5 * a * m ≤ b * M + 5 * a := by
      have hmul := Nat.div_mul_le_self (b * M + 5 * a - 1) (5 * a)
      have hm_eq : m = (b * M + 5 * a - 1) / (5 * a) := rfl
      rw [← hm_eq] at hmul
      rw [Nat.mul_comm (5 * a) m]
      omega
    have h5m_ub : 5 * m ≤ (b * M) / a + 5 := by
      by_contra hgt
      have hge : (b * M) / a + 6 ≤ 5 * m := by omega
      have hmul := Nat.mul_le_mul_left a hge
      have hmod := Nat.div_add_mod (b * M) a
      have hmod_lt := Nat.mod_lt (b * M) ha
      have ha5 : a * (5 * m) = 5 * a * m := by ring
      have hexp : a * ((b * M) / a + 6) = a * ((b * M) / a) + 5 * a + a := by ring
      rw [ha5] at hmul
      rw [hexp] at hmul
      omega
    let r := (b - 10 * a) * m / b
    have h53 := begy_theorem_5_3_eps ha hab π₀ m hpm r r le_rfl le_rfl
    let proto := alg34ToFeedbackProto hC π₀ m
    let sigList := (Finset.univ : Finset (SmallMsg C)).toList
    have hsig : ∀ σ : SmallMsg C, σ ∈ sigList := fun σ => Finset.mem_toList.mpr (Finset.mem_univ σ)
    let decA : List (SmallEntry C) → Assignment n → Fin n :=
      fun out x => (sharedDecodeSmall hC π₀ x (fun _ => false) out).1
    let Φ := localDecodeProtoToKFormula sigList F₀.eval r r decA (fun _ => 0) (fun _ => 0) proto
    have hcard : S = k_eps := h53.1
    have hlen_sig : sigList.length = k_eps := by
      dsimp only [sigList]
      rw [Finset.length_toList]
      exact h53.1
    have hsig2 : 2 ≤ sigList.length := by
      rw [hlen_sig]
      dsimp only [k_eps]
      have hge1 : 5 ≤ C + 1 := by omega
      have hge2 : 7 ≤ C + 3 := by omega
      nlinarith
    have hsig_pos : 0 < sigList.length := by omega
    have hbnds := localDecodeProtoToKFormula_bounds sigList hsig_pos F₀.eval r r decA
      proto (fun _ => 0) (fun _ => 0)
    have hproto_d : proto.depth = 5 * m := h53.2.1
    have hΦ_d_5m : Φ.depth ≤ 5 * m := by
      simpa [Φ, hproto_d] using hbnds.1
    have hΦ_d_log : Φ.depth ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) / a + 5 := by
      have hmul_M : b * M ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) :=
        Nat.mul_le_mul_left b hmax_len
      have hdiv_M : (b * M) / a ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) / a :=
        Nat.div_le_div_right hmul_M
      omega
    let L := 3 * F₀.leafSize + 2
    have hL_pos : 0 < L := by dsimp [L]; omega
    have hS_pos : 0 < S := by rw [hcard]; dsimp [k_eps]; nlinarith
    have hS_lt : S < 2 ^ sLog := by
      by_contra hge
      have hle : Nat.log2 S + 1 ≤ Nat.log2 S :=
        (Nat.le_log2 (by omega)).mpr (Nat.not_lt.mp hge)
      omega
    have hS_le : sigList.length ≤ 2 ^ sLog := by
      rw [hlen_sig, ← hcard]; exact Nat.le_of_lt hS_lt
    have h5m_bnd : 5 * m ≤ 12 * b * Nat.log2 L + (8 * b + 5) := by
      have hdiv_le : (b * M) / a ≤ b * M := Nat.div_le_self (b * M) a
      have hbm : b * M ≤ b * (12 * Nat.log2 L + 8) := Nat.mul_le_mul_left b hmax_len
      have hexp : b * (12 * Nat.log2 L + 8) + 5 = 12 * b * Nat.log2 L + (8 * b + 5) := by ring
      omega
    have hL_pow : 2 ^ Nat.log2 L ≤ L := (Nat.le_log2 (by omega)).mp le_rfl
    have hΦ_sz : Φ.leafSize ≤ 2 ^ (sLog * (8 * b + 5)) * L ^ (12 * b * sLog) := by
      calc Φ.leafSize
          ≤ sigList.length ^ proto.depth := hbnds.2.1
        _ = sigList.length ^ (5 * m) := by rw [hproto_d]
        _ ≤ (2 ^ sLog) ^ (5 * m) := Nat.pow_le_pow_left hS_le _
        _ ≤ (2 ^ sLog) ^ (12 * b * Nat.log2 L + (8 * b + 5)) :=
            Nat.pow_le_pow_right (Nat.pow_pos (by omega)) h5m_bnd
        _ = (2 ^ sLog) ^ (8 * b + 5) * (2 ^ sLog) ^ (12 * b * Nat.log2 L) := by
            rw [Nat.pow_add, Nat.mul_comm]
        _ = 2 ^ (sLog * (8 * b + 5)) * (2 ^ Nat.log2 L) ^ (12 * b * sLog) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]
            congr 2; ring
        _ ≤ 2 ^ (sLog * (8 * b + 5)) * L ^ (12 * b * sLog) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_pow _)
    have hr_ge : ((b - 10 * a) * Φ.depth) / (5 * b) ≤ r := by
      calc ((b - 10 * a) * Φ.depth) / (5 * b)
          ≤ ((b - 10 * a) * (5 * m)) / (5 * b) :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ hΦ_d_5m)
        _ = (5 * ((b - 10 * a) * m)) / (5 * b) := by congr 1; ring
        _ = ((b - 10 * a) * m) / b := Nat.mul_div_mul_left _ _ (by omega)
    have hcomp_r : Φ.ComputesDespite F₀.eval r r := by
      refine localDecodeProtoToKFormula_computesDespite sigList hsig F₀.eval r r decA
        (fun out y => (sharedDecodeSmall hC π₀ (fun _ => false) y out).2) proto ?_
      intro x y out E hx hy hbud hrun
      have hdec := h53.2.2 x y E hbud
      rw [hrun] at hdec
      have hd1 : decA out x = π₀.run x y := by
        change (sharedDecodeSmall hC π₀ x (fun _ => false) out).1 = π₀.run x y
        simpa [sharedDecodeSmall] using congrArg Prod.fst hdec
      have hd2 : (sharedDecodeSmall hC π₀ (fun _ => false) y out).2 = π₀.run x y := by
        simpa [sharedDecodeSmall] using congrArg Prod.snd hdec
      have hsol := deMorganToKW_solves hn Fbal x y (by rw [hFbal_ev]; exact hx)
        (by simp [hFbal_ev, hy])
      rw [← hπ₀_spec.2 x y] at hsol
      exact ⟨hd1.trans hd2.symm, by rw [hd1]; exact hsol⟩
    refine ⟨Φ, hbnds.2.2.2 hsig2, by simpa [hlen_sig] using hbnds.2.2.1, hΦ_d_log, hΦ_sz, ?_⟩
    exact fun x E hbud => hcomp_r x E (KFormula.isBudget_mono hr_ge hr_ge hbud)

/-- **`Theorem 1.1` (`BEGY '19` Canonical Headline Form):**
For every `k` (`ε = 1 / (10 * (k + 1))`), every binary De Morgan formula `F₀` has an equivalent
constant-fan-in `KFormula n` resilient to a `(1/5 - 1/(5(k+1)))`-fraction of short-circuit gate
errors along every path, with `O(log |F₀|)` depth and `poly(|F₀|)` leaf size. -/
theorem begy_theorem_1_1 (k : Nat) :
    let a := 1
    let b := 10 * (k + 1)
    let C := chooseSmallC a b
    ∃ A_k E_k : Nat,
      ∀ {n : Nat} (F₀ : DeMorganFormula n),
        ∃ Φ : KFormula n,
          Φ.NonDegenerate ∧
          Φ.maxFanIn ≤ (C + 1) * 4 * (C + 3) ∧
          Φ.depth ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) + 5 ∧
          Φ.leafSize ≤ A_k * (3 * F₀.leafSize + 2) ^ E_k ∧
          Φ.ComputesDespite F₀.eval (((b - 10) * Φ.depth) / (5 * b))
            (((b - 10) * Φ.depth) / (5 * b)) := by
  simpa using begy_theorem_6_11 (a := 1) (b := 10 * (k + 1)) le_rfl (by omega)

end PNP.BEGY19ConstAlphabetFormulaTheorem
