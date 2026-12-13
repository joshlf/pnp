/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DHP22DetCommAndAUY83Core
import PNP.DHP22RationalRankAndNW95Core
import PNP.DHP22PubZeroErrorTheorem
import PNP.MNSW98AsymmetricCommCore

/-!
# DHP22 Public-Coin Zero-Error Bridge Atlas (`MNSW98AsymmetricCommCore` Integration)

This module bridges the standalone `DHP22` zero-error quartic communication complexity
formalization (`DHP22DetCommAndAUY83Core`, `DHP22RationalRankAndNW95Core`,
`DHP22PubZeroErrorTheorem`) to the asymmetric total deterministic and randomized protocol models
of `PNP.MNSW98AsymmetricCommCore` (`AsymTotalDetProto`, `AsymTotalRandProto`) with **zero**
direct Mathlib imports:

1. **Deterministic Protocol Bridges (`detCommToAsymTotalDet`, `asymTotalDetToDetComm`):**
   - Embeds any `DetCommProtocol X Y α` of depth `ccCost ≤ c` into `AsymTotalDetProto X Y α c c`
     while preserving pointwise evaluation `eval` and `ComputesFn`.
   - Extracts any `AsymTotalDetProto X Y α a b` into `DetCommProtocol X Y α` with preserved
     evaluation and worst-case depth `ccCost ≤ a + b`.
2. **Truncated Zero-Error Public-Coin Bridge (`pubZeroErrorTruncatedToAsymRand`):**
   - Compiles any `PubZeroErrorProto X Y Bool` truncated at budget `k = (2 * p) / q` into an
     `AsymTotalRandProto X Y (Option Bool) k k R.coins` that never outputs the wrong Boolean value
     (`some (¬ f x y)`) and satisfies `errCount * 2 ≤ R.coins` with respect to `fun x y => some (f x y)`.
3. **Lifted Quartic Lower Bounds (`dhp22_asymTotalDet_upper`, `dhp22_asymTotalDet_quartic_bound`):**
   - Lifts `dhp22_det_protocol_quartic_bound` and `dhp22_quartic_lower_bound` directly to
     `AsymTotalDetProto`.

## References

- Davis–Hatami–Pires–Tao–Usmani (*ECCC TR21-123*, *Information Processing Letters* **177**
  (2022), 106293).
-/

set_option autoImplicit false

namespace PNP.DHP22PubZeroErrorAtlas

open PNP.DHP22DetCommAndAUY83Core
open PNP.DHP22RationalRankAndNW95Core
open PNP.DHP22PubZeroErrorTheorem
open PNP.MNSW98AsymmetricCommCore

/-! ## Section 1: Deterministic Protocol Bridges -/

/-- Embed any `DetCommProtocol X Y α` of depth `P.ccCost ≤ c` into an asymmetric deterministic
protocol `AsymTotalDetProto X Y α c c` with symmetric budget `c`. -/
def detCommToAsymTotalDet {X Y α : Type} :
    ∀ (c : Nat) (P : DetCommProtocol X Y α), P.ccCost ≤ c → AsymTotalDetProto X Y α c c
  | c, .leaf out, _ => .leaf out
  | 0, .alice _ _, hc => by
      simp [DetCommProtocol.ccCost] at hc
  | c + 1, .alice send next, hc =>
      let hF : (next false).ccCost ≤ c := by
        dsimp only [DetCommProtocol.ccCost] at hc
        omega
      let hT : (next true).ccCost ≤ c := by
        dsimp only [DetCommProtocol.ccCost] at hc
        omega
      let P' : AsymTotalDetProto X Y α (c + 1) c :=
        .aliceBit send fun b =>
          if hb : b then detCommToAsymTotalDet c (next true) hT
          else detCommToAsymTotalDet c (next false) hF
      P'.weaken (Nat.le_refl (c + 1)) (Nat.le_succ c)
  | 0, .bob _ _, hc => by
      simp [DetCommProtocol.ccCost] at hc
  | c + 1, .bob send next, hc =>
      let hF : (next false).ccCost ≤ c := by
        dsimp only [DetCommProtocol.ccCost] at hc
        omega
      let hT : (next true).ccCost ≤ c := by
        dsimp only [DetCommProtocol.ccCost] at hc
        omega
      let P' : AsymTotalDetProto X Y α c (c + 1) :=
        .bobBit send fun b =>
          if hb : b then detCommToAsymTotalDet c (next true) hT
          else detCommToAsymTotalDet c (next false) hF
      P'.weaken (Nat.le_succ c) (Nat.le_refl (c + 1))

/-- Pointwise evaluation is preserved by `detCommToAsymTotalDet`. -/
@[simp]
theorem detCommToAsymTotalDet_eval {X Y α : Type} :
    ∀ (c : Nat) (P : DetCommProtocol X Y α) (hc : P.ccCost ≤ c) (x : X) (y : Y),
      (detCommToAsymTotalDet c P hc).eval x y = P.eval x y
  | _, .leaf _, _, _, _ => by simp [detCommToAsymTotalDet, AsymTotalDetProto.eval, DetCommProtocol.eval]
  | 0, .alice _ _, hc, _, _ => by
      simp [DetCommProtocol.ccCost] at hc
  | c + 1, .alice send next, hc, x, y => by
      dsimp only [detCommToAsymTotalDet]
      rw [AsymTotalDetProto.weaken_eval]
      change (if hb : send x then detCommToAsymTotalDet c (next true) _
        else detCommToAsymTotalDet c (next false) _).eval x y = (next (send x)).eval x y
      cases hx : send x
      · simp [detCommToAsymTotalDet_eval c (next false) _ x y]
      · simp [detCommToAsymTotalDet_eval c (next true) _ x y]
  | 0, .bob _ _, hc, _, _ => by
      simp [DetCommProtocol.ccCost] at hc
  | c + 1, .bob send next, hc, x, y => by
      dsimp only [detCommToAsymTotalDet]
      rw [AsymTotalDetProto.weaken_eval]
      change (if hb : send y then detCommToAsymTotalDet c (next true) _
        else detCommToAsymTotalDet c (next false) _).eval x y = (next (send y)).eval x y
      cases hy : send y
      · simp [detCommToAsymTotalDet_eval c (next false) _ x y]
      · simp [detCommToAsymTotalDet_eval c (next true) _ x y]

/-- `detCommToAsymTotalDet` preserves `ComputesFn`. -/
theorem detCommToAsymTotalDet_computesFn {X Y α : Type} {f : X → Y → α}
    (c : Nat) (P : DetCommProtocol X Y α) (hc : P.ccCost ≤ c) (hcomp : P.ComputesFn f) :
    (detCommToAsymTotalDet c P hc).ComputesFn f := by
  intro x y
  rw [detCommToAsymTotalDet_eval]
  exact hcomp x y

/-- Convert an `AsymTotalDetProto X Y α a b` back into a binary `DetCommProtocol X Y α`. -/
def asymTotalDetToDetComm {X Y α : Type} :
    ∀ {a b : Nat}, AsymTotalDetProto X Y α a b → DetCommProtocol X Y α
  | _, _, .leaf out => .leaf out
  | _, _, .aliceBit send next => .alice send fun b => asymTotalDetToDetComm (next b)
  | _, _, .bobBit send next => .bob send fun b => asymTotalDetToDetComm (next b)

/-- Pointwise evaluation is preserved by `asymTotalDetToDetComm`. -/
@[simp]
theorem asymTotalDetToDetComm_eval {X Y α : Type} :
    ∀ {a b : Nat} (P : AsymTotalDetProto X Y α a b) (x : X) (y : Y),
      (asymTotalDetToDetComm P).eval x y = P.eval x y
  | _, _, .leaf _, _, _ => rfl
  | _, _, .aliceBit send next, x, y => asymTotalDetToDetComm_eval (next (send x)) x y
  | _, _, .bobBit send next, x, y => asymTotalDetToDetComm_eval (next (send y)) x y

/-- `asymTotalDetToDetComm` preserves `ComputesFn`. -/
theorem asymTotalDetToDetComm_computesFn {X Y α : Type} {f : X → Y → α}
    {a b : Nat} (P : AsymTotalDetProto X Y α a b) (hcomp : P.ComputesFn f) :
    (asymTotalDetToDetComm P).ComputesFn f := by
  intro x y
  rw [asymTotalDetToDetComm_eval]
  exact hcomp x y

/-- Any `AsymTotalDetProto X Y α a b` converts to a `DetCommProtocol` of depth at most `a + b`. -/
theorem asymTotalDetToDetComm_ccCost_le {X Y α : Type} :
    ∀ {a b : Nat} (P : AsymTotalDetProto X Y α a b), (asymTotalDetToDetComm P).ccCost ≤ a + b
  | a, b, .leaf _ => by simp [asymTotalDetToDetComm, DetCommProtocol.ccCost]
  | a + 1, b, .aliceBit _ next => by
      dsimp only [asymTotalDetToDetComm, DetCommProtocol.ccCost]
      have hF := asymTotalDetToDetComm_ccCost_le (next false)
      have hT := asymTotalDetToDetComm_ccCost_le (next true)
      omega
  | a, b + 1, .bobBit _ next => by
      dsimp only [asymTotalDetToDetComm, DetCommProtocol.ccCost]
      have hF := asymTotalDetToDetComm_ccCost_le (next false)
      have hT := asymTotalDetToDetComm_ccCost_le (next true)
      omega

/-! ## Section 2: Truncated Zero-Error Public-Coin Bridge -/

/-- Compile a `PubZeroErrorProto X Y Bool` truncated at depth budget `k` into an
`AsymTotalRandProto X Y (Option Bool) k k R.coins`. -/
def pubZeroErrorTruncatedToAsymRand {X Y : Type} (R : PubZeroErrorProto X Y Bool)
    (k : Nat) : AsymTotalRandProto X Y (Option Bool) k k R.coins where
  hR := R.hCoins
  proto r := detCommToAsymTotalDet k (R.truncProto k r) (R.truncProto_ccCost_le k r)

/-- Zero-error soundness of `pubZeroErrorTruncatedToAsymRand`: it never outputs a wrong Boolean
value (`some v` implies `v = f x y`). -/
theorem pubZeroErrorTruncatedToAsymRand_sound {X Y : Type} {f : X → Y → Bool}
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f) (k : Nat)
    (r : Fin R.coins) (x : X) (y : Y) (v : Bool)
    (hev : ((pubZeroErrorTruncatedToAsymRand R k).proto r).eval x y = some v) :
    v = f x y := by
  dsimp only [pubZeroErrorTruncatedToAsymRand] at hev
  rw [detCommToAsymTotalDet_eval] at hev
  exact R.truncProto_sound hcomp k r x y v hev

/-- At truncation budget `k = (2 * p) / q`, `pubZeroErrorTruncatedToAsymRand` aborts (`≠ some (f x y)`)
on at most half of the public coins: `errCount * 2 ≤ R.coins`. -/
theorem pubZeroErrorTruncatedToAsymRand_errCount_le_half {X Y : Type} {f : X → Y → Bool}
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) (x : X) (y : Y) :
    (pubZeroErrorTruncatedToAsymRand R ((2 * p) / q)).errCount
      (fun x' y' => some (f x' y')) x y * 2 ≤ R.coins := by
  let k := (2 * p) / q
  have hsub :
      (Finset.univ.filter fun r : Fin R.coins =>
        ((pubZeroErrorTruncatedToAsymRand R k).proto r).eval x y ≠ some (f x y)) ⊆
      (Finset.univ.filter fun r : Fin R.coins =>
        (R.truncProto k r).eval x y = none) := by
    intro r hr
    have hne := (Finset.mem_filter.mp hr).2
    dsimp only [pubZeroErrorTruncatedToAsymRand] at hne
    rw [detCommToAsymTotalDet_eval] at hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
    cases ho : (R.truncProto k r).eval x y with
    | none => rfl
    | some v =>
        have hv : v = f x y := R.truncProto_sound hcomp k r x y v ho
        exact absurd (congrArg some hv) (by simpa [ho] using hne)
  have hcard :
      (pubZeroErrorTruncatedToAsymRand R k).errCount (fun x' y' => some (f x' y')) x y ≤
        (Finset.univ.filter fun r : Fin R.coins => (R.truncProto k r).eval x y = none).card :=
    Finset.card_le_card hsub
  have hhalf := markov_trunc_abort_le_half R hcomp hcost x y
  dsimp only [k] at hcard
  omega

/-! ## Section 3: Lifted DHP22 Quartic Lower Bounds on `AsymTotalDetProto` -/

/-- **Lifted Constructive DHP22 Bound:** Any Boolean function computed by a public-coin
zero-error protocol of expected cost `≤ p / q` (`0 < q`) admits an `AsymTotalDetProto X Y Bool c c`
computing `f` with `c * q ^ 4 ≤ 16777216 * p ^ 4`. -/
theorem dhp22_asymTotalDet_upper {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    ∃ (c : Nat) (Q : AsymTotalDetProto X Y Bool c c),
      Q.ComputesFn f ∧ c * q ^ 4 ≤ 16777216 * p ^ 4 := by
  obtain ⟨P, hP, hbound⟩ := dhp22_det_protocol_quartic_bound f R hcomp hcost
  exact ⟨P.ccCost, detCommToAsymTotalDet P.ccCost P (Nat.le_refl P.ccCost),
    detCommToAsymTotalDet_computesFn P.ccCost P (Nat.le_refl P.ccCost) hP, hbound⟩

/-- **Lifted DHP22 Quartic Lower Bound on `AsymTotalDetProto`:** Any asymmetric deterministic
lower bound `d` on `f` (`∀ a b (Q : AsymTotalDetProto X Y Bool a b), Q.ComputesFn f → d ≤ a + b`)
satisfies `d * q ^ 4 ≤ 33554432 * p ^ 4` whenever `R_0^{pub}(f) ≤ p / q`. -/
theorem dhp22_asymTotalDet_quartic_bound {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) (d : Nat)
    (hd : ∀ (a b : Nat) (Q : AsymTotalDetProto X Y Bool a b), Q.ComputesFn f → d ≤ a + b)
    (R : PubZeroErrorProto X Y Bool) (hcomp : R.ComputesFn f)
    {p q : Nat} (hcost : R.HasExpectedCostLe p q) :
    d * q ^ 4 ≤ 33554432 * p ^ 4 := by
  obtain ⟨c, Q, hQ, hbound⟩ := dhp22_asymTotalDet_upper f R hcomp hcost
  have hdc : d ≤ 2 * c := by
    have := hd c c Q hQ
    omega
  calc d * q ^ 4 ≤ (2 * c) * q ^ 4 := Nat.mul_le_mul_right _ hdc
    _ = 2 * (c * q ^ 4) := Nat.mul_assoc 2 c (q ^ 4)
    _ ≤ 2 * (16777216 * p ^ 4) := Nat.mul_le_mul_left 2 hbound
    _ = 33554432 * p ^ 4 := by
        rw [← Nat.mul_assoc]

end PNP.DHP22PubZeroErrorAtlas
