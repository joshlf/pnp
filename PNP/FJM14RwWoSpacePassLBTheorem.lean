/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FJM14TwoStreamSpacePassLBsTheorem

/-!
# FJM '14 Repaired `RW/WO` `Ω(n / p²)` Lower Bound (`Theorem 12` & `[FJM14-P2-E6]` Counterexamples)

This module proves the repaired randomized `RW/WO` reversal lower bound (`Theorem 12`) from
Nathanaël François, Rahul Jain, and Frédéric Magniez, *"Unidirectional Input/Output Streaming
Complexity of Reversal and Sorting"*, *APPROX/RANDOM 2014*, LIPIcs Vol. 28, pp. 654–668
(`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.654`), together with explicit finite
counterexamples demonstrating both `[FJM14-P2-E6]` repairs:
1. Conditioning on the independent coin tape `R` (`fjm14_theorem12_unconditioned_coin_counterexample`);
2. Applying `Fact 11` a second time to uncondition `X^{≤ p}_{-i} → X^0_{-i}`, turning the paper's
   unproved `3 k s` bound into the rigorous `5 k s` bound
   (`fjm14_theorem12_rw_wo_5ks_telescope`, `fjm14_theorem12_3ks_telescoping_counterexample`).

All bounds hold for arbitrary input stream expansion `lenX ≥ n` (`λ ≥ 1`) by bottlenecking at
`X`-block exit (`hy ≤ n`), without `IsWriteOnce`, and unconditionally via `S_eff = max s ⌈log₂(n + 1)⌉`.
-/

set_option autoImplicit false

namespace PNP.FJM14RwWoSpacePassLBTheorem

open scoped BigOperators
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.FJM14TwoStreamInfoLowerBoundsCore
open PNP.FJM14TwoStreamSpacePassLBsTheorem

/-! ## Section 1: Repaired `Theorem 12` (`RW/WO` `Ω(n / p²)`, `5 k s` Telescoping & Counterexamples) -/

/-- Exact write-only pass update law (holds WITHOUT `IsWriteOnce`, matching `FJM '14` Section 3.2):
after pass `t`, every cell `v` holds `y_prev v` if already written, else `passRawWrite P x r t v`. -/
theorem wo_pass_yTape_eq_or {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (v : Fin lenY) :
    (runPasses P x r (t.val + 1) t.isLt).2.2 v =
      match (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2 v with
      | some b => some b
      | none => passRawWrite P x r t v := by
  have h1 : ∀ (k : ℕ) (st : PassState lenX lenY s),
      st.hx ≤ lenX → st.hy ≤ lenY →
      st.yTape v = none → st.wCmd v = none →
      (execSteps P t r k st).yTape v = (execSteps P t r k st).wCmd v := by
    intro k
    induction k with
    | zero => intro _ _ _ hy hw; dsimp only [execSteps]; rw [hy, hw]
    | succ k ih =>
        intro st hxle hyle hy0 hw0
        have hm := microStep_heads P t r st hxle hyle
        have hstepY : ∀ (hY : st.hy < lenY),
            ((stepY P t r st hY).yTape v = none ∧ (stepY P t r st hY).wCmd v = none) ∨
            (∃ b, (stepY P t r st hY).yTape v = some b ∧ (stepY P t r st hY).wCmd v = some b ∧
              ∀ hy (hhy : hy < lenY), (stepY P t r st hY).hy ≤ hy →
                yCellOf n lenY P.hlenY hy hhy ≠ v) := by
          intro hY
          unfold stepY
          simp only [↓reduceIte]
          by_cases hv : v = yCellOf n lenY P.hlenY st.hy hY
          · subst hv
            rw [hy0]
            cases hw : (P.transY_WO t st.mem r).2 with
            | none => left; exact ⟨hy0, by simp [tapeSet]⟩
            | some b =>
                right
                refine ⟨b, by simp [tapeSet], by simp [tapeSet], ?_⟩
                intro hy hhy hge heq
                have hbij := (reverseRelabelEquiv n lenY P.hlenY).injective
                  (show reverseRelabelEquiv n lenY P.hlenY ⟨hy, hhy⟩ =
                      reverseRelabelEquiv n lenY P.hlenY ⟨st.hy, hY⟩ from heq)
                have hval : hy = st.hy := congrArg Fin.val hbij
                dsimp only at hge; omega
          · left
            cases st.yTape (yCellOf n lenY P.hlenY st.hy hY) <;>
              cases (P.transY_WO t st.mem r).2 <;> simp [tapeSet, hv, hy0, hw0]
        have hstep :
            ((microStep P t r st).yTape v = none ∧ (microStep P t r st).wCmd v = none) ∨
            (∃ b, (microStep P t r st).yTape v = some b ∧ (microStep P t r st).wCmd v = some b ∧
              ∀ hy (hhy : hy < lenY), (microStep P t r st).hy ≤ hy →
                yCellOf n lenY P.hlenY hy hhy ≠ v) := by
          unfold microStep
          by_cases hX : st.hx < lenX
          · by_cases hY : st.hy < lenY
            · by_cases hdec : P.decideMove t st.mem r
              · left; simp [hX, hY, hdec, stepX, hy0, hw0]
              · simp only [hX, hY, hdec, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
                exact hstepY hY
            · left; simp [hX, hY, stepX, hy0, hw0]
          · by_cases hY : st.hy < lenY
            · simp only [hX, hY, ↓reduceDIte]
              exact hstepY hY
            · left; simp [hX, hY, hy0, hw0]
        rcases hstep with ⟨hy0', hw0'⟩ | ⟨b, hyb, hwb, hno⟩
        · exact ih (microStep P t r st) hm.1 hm.2.1 hy0' hw0'
        · have hy_end := ((execSteps_WO_preserve P t r v k (microStep P t r st)).1 b hyb).1
          have hw_end := execSteps_wCmd_unchanged_outside P t r k (microStep P t r st)
            hm.1 hm.2.1 v (fun hy hhy hge _ => hno hy hhy hge)
          dsimp only [execSteps]
          rw [hy_end, hw_end, hwb]
  cases hprev : (runPasses P x r t.val (Nat.le_of_lt t.isLt)).2.2 v with
  | some b =>
      exact ((execSteps_WO_preserve P t r v (lenX + lenY) (initPassState P x r t)).1 b hprev).1
  | none =>
      exact h1 (lenX + lenY) (initPassState P x r t) (Nat.zero_le _) (Nat.zero_le _) hprev rfl

/-- First step where `hx` reaches target `target ≤ lenX` during pass `t`. -/
def hitXStep {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (target : ℕ) : ℕ :=
  firstHit (lenX + lenY) (fun τ => decide (target ≤ (passTrace P x r t τ).hx))

/-- Exact hitting properties of `hitXStep`: reaches `target` exactly at `τ ≤ lenX + lenY`. -/
theorem hitXStep_spec {inMode outMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) {target : ℕ} (ht : target ≤ lenX) :
    hitXStep P x r t target ≤ lenX + lenY ∧
    (passTrace P x r t (hitXStep P x r t target)).hx = target ∧
    ∀ τ ≤ lenX + lenY, target ≤ (passTrace P x r t τ).hx → hitXStep P x r t target ≤ τ := by
  let pred : ℕ → Bool := fun τ => decide (target ≤ (passTrace P x r t τ).hx)
  have hfn : (passTrace P x r t (lenX + lenY)).hx = lenX := (passTrace_end_heads P x r t).1
  have hM : pred (lenX + lenY) = true := by simp [pred, hfn, ht]
  have hspec := firstHit_spec (lenX + lenY) pred hM
  have hstep : ∀ τ, τ < lenX + lenY →
      (passTrace P x r t (τ + 1)).hx ≤ (passTrace P x r t τ).hx + 1 := by
    intro τ _
    have hha := passTrace_head_sum P x r t τ
    have hm := microStep_heads P t r (passTrace P x r t τ) hha.1 hha.2.1
    have hsucc : passTrace P x r t (τ + 1) = microStep P t r (passTrace P x r t τ) := by
      unfold passTrace; rw [execSteps_add]; rfl
    rw [hsucc]; omega
  have hge_hit : target ≤ (passTrace P x r t (hitXStep P x r t target)).hx :=
    of_decide_eq_true hspec.2.1
  have hle_hit : (passTrace P x r t (hitXStep P x r t target)).hx ≤ target := by
    cases h0 : hitXStep P x r t target with
    | zero =>
        have : (passTrace P x r t 0).hx = 0 := rfl
        omega
    | succ m =>
        have hlt : m < hitXStep P x r t target := by omega
        have hfalse : pred m = false := hspec.2.2 m hlt
        have hmlt : (passTrace P x r t m).hx < target := by
          have : ¬ (target ≤ (passTrace P x r t m).hx) := of_decide_eq_false hfalse
          omega
        have hle_m : m + 1 ≤ lenX + lenY := by
          have h1 : hitXStep P x r t target ≤ lenX + lenY := hspec.1
          omega
        have hs := hstep m (by omega)
        omega
  refine ⟨hspec.1, le_antisymm hle_hit hge_hit, fun τ _ hge => ?_⟩
  by_contra hlt
  have hlt' : τ < hitXStep P x r t target := not_le.mp hlt
  have hfalse : pred τ = false := hspec.2.2 τ hlt'
  have : ¬ (target ≤ (passTrace P x r t τ).hx) := of_decide_eq_false hfalse
  exact this hge

/-- Block index on an expanded `RW` input stream `Fin lenX` (extra cells `[n, lenX)` belong to
the final block `k - 1`, matching `FJM '14` Section 3.2). -/
def xBlockOf (n lenX k : ℕ) (hk : 0 < k) (u : Fin lenX) : Fin k :=
  if h : u.val < n then ⟨blockOf n k u.val, blockOf_lt hk h⟩ else ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩

/-- Input stream contents outside block `i` (`X^t_{-i}`), masking cells of block `i` to `none`. -/
def xOtherTape (n lenX k : ℕ) (hk : 0 < k) (i : Fin k) (xTape : Fin lenX → Option Bool) :
    Fin lenX → Option Bool :=
  fun u => if xBlockOf n lenX k hk u = i then none else xTape u

/-- Full history `X^{≤ m}_{-i}` of non-`i` input blocks across passes `0 .. m`. -/
def xHist {inMode outMode : AccessMode} {n lenX lenY p s k : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode outMode n lenX lenY p s Rand) (hk : 0 < k)
    (i : Fin k) (m : ℕ) (hm : m ≤ p) (ω : (Fin n → Bool) × Rand) :
    Fin (m + 1) → (Fin lenX → Option Bool) :=
  fun j => xOtherTape n lenX k hk i (runPasses P ω.1 ω.2 j.val (le_trans (Nat.le_of_lt_succ j.isLt) hm)).2.1

/-- Expansion-independent `RW/WO` bottleneck state `Fin (2 ^ s) × Fin (n + 1)` for `Y^t_i`:
- when `i < L_t`: `(M, hy)` at `X`-block exit `hitXStep (blockStart (i + 1))` (always `hy ≤ n`!);
- when `L_t < i`: `(M, min n hx)` at `Y`-block entry `hitYStep (yBlockStart i)` (always `hx ≤ n`!). -/
def rwWoState {n lenX p s k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RW .WO n lenX n p s Rand) (hk : 0 < k)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (i : Fin k) : Fin (2 ^ s) × Fin (n + 1) :=
  if i.val < (crossBlock P hk x r t).val then
    let τ := hitXStep P x r t (blockStart n k (i.val + 1))
    ((passTrace P x r t τ).mem, ⟨(passTrace P x r t τ).hy, Nat.lt_succ_of_le (passTrace_head_sum P x r t τ).2.1⟩)
  else
    let τ := hitYStep P x r t (yBlockStart n k i)
    ((passTrace P x r t τ).mem, ⟨min n (passTrace P x r t τ).hx, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩)

/-- Helper: in `.WO` mode, `wCmd` on cells outside `Y`-positions already visited before `τ` does not
depend on earlier `wCmd` values (`wCmd` has no feedback into `(mem, hx, hy, xTape)`). -/
theorem execSteps_WO_wCmd_reset_congr {inMode : AccessMode} {n lenX lenY p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto inMode .WO n lenX lenY p s Rand) (t : Fin p) (r : Rand) :
    ∀ (steps : ℕ) (a b : PassState lenX lenY s) (v : Fin lenY),
      a.hx ≤ lenX → a.hy ≤ lenY →
      a.mem = b.mem → a.hx = b.hx → a.hy = b.hy →
      (∀ u : Fin lenX, a.hx ≤ u.val → u.val < (execSteps P t r steps a).hx → a.xTape u = b.xTape u) →
      a.wCmd v = b.wCmd v →
      (execSteps P t r steps a).wCmd v = (execSteps P t r steps b).wCmd v
  | 0, _, _, _, _, _, _, _, _, _, hw => hw
  | steps + 1, a, b, v, hxa, hya, hmem, hhx, hhy, hXag, hw => by
      have hma := microStep_heads P t r a hxa hya
      have hloc := execSteps_local_congr P t r (fun _ => False) (steps + 1) a b hxa hya
        hmem hhx hhy hXag (fun h => absurd rfl h) (fun _ hf => False.elim hf)
      have hloc1 := execSteps_local_congr P t r (fun _ => False) 1 a b hxa hya
        hmem hhx hhy (fun u hu1 hu2 => hXag u hu1 (lt_of_lt_of_le hu2
          (execSteps_head_sum P t r (microStep P t r a) hma.1 hma.2.1 steps).2.2.1))
        (fun h => absurd rfl h) (fun _ hf => False.elim hf)
      have hX_next : ∀ u : Fin lenX, (microStep P t r a).hx ≤ u.val →
          u.val < (execSteps P t r steps (microStep P t r a)).hx →
          (microStep P t r a).xTape u = (microStep P t r b).xTape u := by
        intro u hu1 hu2
        have hstep_same : (microStep P t r a).xTape u = a.xTape u ∧
            (microStep P t r b).xTape u = b.xTape u := by
          have h1 := (execSteps_unchanged_outside P t r 1 a hxa hya).1 u (Or.inr hu1)
          have h2 := (execSteps_unchanged_outside P t r 1 b (hhx ▸ hxa) (hhy ▸ hya)).1 u
            (Or.inr (hloc1.2.1 ▸ hu1))
          exact ⟨h1, h2⟩
        rw [hstep_same.1, hstep_same.2]
        exact hXag u (le_trans hma.2.2.1 hu1) hu2
      have hw_next : (microStep P t r a).wCmd v = (microStep P t r b).wCmd v := by
        have hsy : ∀ (hYa : a.hy < lenY) (hYb : b.hy < lenY),
            (stepY P t r a hYa).wCmd v = (stepY P t r b hYb).wCmd v := fun hYa hYb => by
          have hpos : yCellOf n lenY P.hlenY a.hy hYa = yCellOf n lenY P.hlenY b.hy hYb := by congr 1
          have h1 : ∀ (st : PassState lenX lenY s) (hY : st.hy < lenY),
              (stepY P t r st hY).wCmd =
                tapeSet st.wCmd (yCellOf n lenY P.hlenY st.hy hY) (P.transY_WO t st.mem r).2 := by
            intro st hY; unfold stepY; simp only [↓reduceIte]
            cases st.yTape (yCellOf n lenY P.hlenY st.hy hY) <;>
              cases (P.transY_WO t st.mem r).2 <;> rfl
          rw [h1 a hYa, h1 b hYb, hpos, hmem]
          unfold tapeSet; split_ifs <;> [rfl; exact hw]
        unfold microStep
        by_cases hXa : a.hx < lenX
        · have hXb : b.hx < lenX := hhx ▸ hXa
          by_cases hYa : a.hy < lenY
          · have hYb : b.hy < lenY := hhy ▸ hYa
            by_cases hdec : P.decideMove t a.mem r
            · have hdecb : P.decideMove t b.mem r = true := hmem ▸ hdec
              simp [hXa, hXb, hYa, hYb, hdec, hdecb, stepX, hw]
            · have hdecb : ¬ (P.decideMove t b.mem r = true) := hmem ▸ hdec
              simp only [hXa, hXb, hYa, hYb, hdec, hdecb, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
              exact hsy hYa hYb
          · have hYb : ¬ (b.hy < lenY) := hhy ▸ hYa
            simp [hXa, hXb, hYa, hYb, stepX, hw]
        · have hXb : ¬ (b.hx < lenX) := hhx ▸ hXa
          by_cases hYa : a.hy < lenY
          · have hYb : b.hy < lenY := hhy ▸ hYa
            simp only [hXa, hXb, hYa, hYb, ↓reduceDIte]
            exact hsy hYa hYb
          · have hYb : ¬ (b.hy < lenY) := hhy ▸ hYa
            simp [hXa, hXb, hYa, hYb, hw]
      exact execSteps_WO_wCmd_reset_congr P t r steps (microStep P t r a) (microStep P t r b) v
        hma.1 hma.2.1 hloc1.1 hloc1.2.1 hloc1.2.2.1 hX_next hw_next

/-- **`RW/WO` Block Causal Locality (`rwWo_block_causal_dep`):**
for any non-crossing block `i ≠ crossBlock`, `Y^t_i` is uniquely determined by
`(rwWoState, Y^{t-1}_i, X^{t-1}_{-i}, L_t, R)` independently of arbitrary input expansion `lenX ≥ n`
and without `IsWriteOnce`. -/
theorem rwWo_block_causal_dep {n lenX p s k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RW .WO n lenX n p s Rand) (hk : 0 < k)
    (t : Fin p) (i : Fin k)
    {x₁ x₂ : Fin n → Bool} {r : Rand}
    (hL₁ : crossBlock P hk x₁ r t ≠ i)
    (hL_eq : crossBlock P hk x₁ r t = crossBlock P hk x₂ r t)
    (hstate : rwWoState P hk x₁ r t i = rwWoState P hk x₂ r t i)
    (hYprev : yBlockSlice n n k hk i (runPasses P x₁ r t.val (Nat.le_of_lt t.isLt)).2.2 =
      yBlockSlice n n k hk i (runPasses P x₂ r t.val (Nat.le_of_lt t.isLt)).2.2)
    (hXother : xOtherTape n lenX k hk i (runPasses P x₁ r t.val (Nat.le_of_lt t.isLt)).2.1 =
      xOtherTape n lenX k hk i (runPasses P x₂ r t.val (Nat.le_of_lt t.isLt)).2.1) :
    yBlockSlice n n k hk i (runPasses P x₁ r (t.val + 1) t.isLt).2.2 =
      yBlockSlice n n k hk i (runPasses P x₂ r (t.val + 1) t.isLt).2.2 := by
  have hmono_hy : ∀ (x : Fin n → Bool) a b, a ≤ b →
      (passTrace P x r t a).hy ≤ (passTrace P x r t b).hy := by
    intro x a b hab
    rw [show b = a + (b - a) by omega]
    unfold passTrace; rw [execSteps_add]
    have hha := passTrace_head_sum P x r t a
    exact (execSteps_head_sum P t r (passTrace P x r t a) hha.1 hha.2.1 (b - a)).2.2.2.1
  have hmono_hx : ∀ (x : Fin n → Bool) a b, a ≤ b →
      (passTrace P x r t a).hx ≤ (passTrace P x r t b).hx := by
    intro x a b hab
    rw [show b = a + (b - a) by omega]
    unfold passTrace; rw [execSteps_add]
    have hha := passTrace_head_sum P x r t a
    exact (execSteps_head_sum P t r (passTrace P x r t a) hha.1 hha.2.1 (b - a)).2.2.1
  -- By wo_pass_yTape_eq_or, it suffices to show passRawWrite agrees on every v in Y-block i!
  have hraw : ∀ v : Fin n, yBlockOf n n k hk v = i →
      passRawWrite P x₁ r t v = passRawWrite P x₂ r t v := by
    intro v hv
    by_cases hilt : i.val < (crossBlock P hk x₁ r t).val
    · -- Case 1 (i < L_t): bottleneck at X-block exit τ = hitXStep (blockStart n k (i + 1))!
      have hilt2 : i.val < (crossBlock P hk x₂ r t).val := hL_eq ▸ hilt
      have hstate' : ((passTrace P x₁ r t (hitXStep P x₁ r t (blockStart n k (i.val + 1)))).mem,
          (passTrace P x₁ r t (hitXStep P x₁ r t (blockStart n k (i.val + 1)))).hy) =
          ((passTrace P x₂ r t (hitXStep P x₂ r t (blockStart n k (i.val + 1)))).mem,
          (passTrace P x₂ r t (hitXStep P x₂ r t (blockStart n k (i.val + 1)))).hy) := by
        unfold rwWoState at hstate
        simp only [hilt, hilt2, ↓reduceIte] at hstate
        exact Prod.ext (congrArg (fun q => q.1) hstate) (congrArg (fun q => q.2.val) hstate)
      set tgt := blockStart n k (i.val + 1)
      have htgt_le_n : tgt ≤ n := blockStart_le_n hk (show i.val + 1 ≤ k from i.isLt)
      have htgt_le : tgt ≤ lenX := le_trans htgt_le_n P.hlenX
      set τ₁ := hitXStep P x₁ r t tgt
      set τ₂ := hitXStep P x₂ r t tgt
      have hx1 := hitXStep_spec P x₁ r t htgt_le
      have hx2 := hitXStep_spec P x₂ r t htgt_le
      have hmem : (passTrace P x₁ r t τ₁).mem = (passTrace P x₂ r t τ₂).mem := congrArg Prod.fst hstate'
      have hhx : (passTrace P x₁ r t τ₁).hx = (passTrace P x₂ r t τ₂).hx := by rw [hx1.2.1, hx2.2.1]
      have hhy : (passTrace P x₁ r t τ₁).hy = (passTrace P x₂ r t τ₂).hy := congrArg Prod.snd hstate'
      have hτ_eq : τ₁ = τ₂ := by
        have s1 := (passTrace_head_sum P x₁ r t τ₁).2.2
        have s2 := (passTrace_head_sum P x₂ r t τ₂).2.2
        have := hx1.1; have := hx2.1; omega
      -- Before τ₁, hy ≤ yBlockStart i so wCmd v = none on BOTH sides!
      have hw0 : ∀ x : Fin n → Bool, i.val < (crossBlock P hk x r t).val →
          (passTrace P x r t (hitXStep P x r t tgt)).wCmd v = none := by
        intro x hiltx
        have hnsum := passTrace_n_head_sum P x r t
        have hc_ge : tgt ≤ (passTrace P x r t n).hx := by
          unfold crossBlock at hiltx; dsimp only at hiltx
          split_ifs at hiltx with hcn
          · exact le_trans (blockStart_mono hiltx) ((blockOf_eq_iff hk hcn).mp rfl).1
          · have := (passTrace_head_sum P x r t n).1; omega
        have hτ_le_n : hitXStep P x r t tgt ≤ n :=
          (hitXStep_spec P x r t htgt_le).2.2 n (by have := P.hlenX; omega) hc_ge
        have hhy_le : (passTrace P x r t (hitXStep P x r t tgt)).hy ≤ yBlockStart n k i := by
          have := hmono_hy x _ _ hτ_le_n; unfold yBlockStart; omega
        unfold passTrace
        refine execSteps_wCmd_unchanged_outside P t r (hitXStep P x r t tgt)
          (initPassState P x r t) (Nat.zero_le _) (Nat.zero_le _) v ?_
        intro hy hhy _ hlt heq_cell
        change hy < (passTrace P x r t (hitXStep P x r t tgt)).hy at hlt
        have hin := (yCellOf_in_yBlock_iff hk P.hlenY i hy hhy).mpr (heq_cell ▸ hv)
        omega
      -- After τ₁ (= τ₂), xTape on u ≥ tgt agrees with X^{t-1}_{-i} (unchanged before τ₁, and u ∉ X-block i!)
      have hX_ag : ∀ u : Fin lenX, (passTrace P x₁ r t τ₁).hx ≤ u.val →
          u.val < (execSteps P t r (lenX + n - τ₁) (passTrace P x₁ r t τ₁)).hx →
          (passTrace P x₁ r t τ₁).xTape u = (passTrace P x₂ r t τ₂).xTape u := by
        intro u hu1 _
        have hu_ge : tgt ≤ u.val := by rw [← hx1.2.1]; exact hu1
        have hunc1 : (passTrace P x₁ r t τ₁).xTape u =
            (runPasses P x₁ r t.val (Nat.le_of_lt t.isLt)).2.1 u :=
          (execSteps_unchanged_outside P t r τ₁ (initPassState P x₁ r t) (Nat.zero_le _) (Nat.zero_le _)).1
            u (Or.inr (by change (passTrace P x₁ r t τ₁).hx ≤ u.val; omega))
        have hunc2 : (passTrace P x₂ r t τ₂).xTape u =
            (runPasses P x₂ r t.val (Nat.le_of_lt t.isLt)).2.1 u :=
          (execSteps_unchanged_outside P t r τ₂ (initPassState P x₂ r t) (Nat.zero_le _) (Nat.zero_le _)).1
            u (Or.inr (by change (passTrace P x₂ r t τ₂).hx ≤ u.val; omega))
        have hne_blk : xBlockOf n lenX k hk u ≠ i := by
          unfold xBlockOf
          by_cases hun : u.val < n
          · simp only [hun, ↓reduceDIte, ne_eq, Fin.ext_iff]
            intro heq; have := ((blockOf_eq_iff hk hun).mp heq).2; omega
          · simp only [hun, ↓reduceDIte, ne_eq, Fin.ext_iff]
            have := (crossBlock P hk x₁ r t).isLt; omega
        rw [hunc1, hunc2]
        have hpt := congrFun hXother u
        simpa [xOtherTape, hne_blk] using hpt
      have hsplit : lenX + n = τ₁ + (lenX + n - τ₁) := by have := hx1.1; omega
      have h1 : passRawWrite P x₁ r t v =
          (execSteps P t r (lenX + n - τ₁) (passTrace P x₁ r t τ₁)).wCmd v := by
        unfold passRawWrite
        conv_lhs => unfold passTrace; rw [hsplit, execSteps_add]
        rfl
      have h2 : passRawWrite P x₂ r t v =
          (execSteps P t r (lenX + n - τ₁) (passTrace P x₂ r t τ₂)).wCmd v := by
        have hsplit2 : lenX + n = τ₂ + (lenX + n - τ₁) := by omega
        unfold passRawWrite
        conv_lhs => unfold passTrace; rw [hsplit2, execSteps_add]
        rfl
      rw [h1, h2]
      exact execSteps_WO_wCmd_reset_congr P t r (lenX + n - τ₁)
        (passTrace P x₁ r t τ₁) (passTrace P x₂ r t τ₂) v
        (passTrace_head_sum P x₁ r t τ₁).1 (passTrace_head_sum P x₁ r t τ₁).2.1
        hmem hhx hhy hX_ag (by rw [hw0 x₁ hilt, hw0 x₂ hilt2])
    · -- Case 2 (L_t < i): bottleneck at Y-block entry τs = hitYStep (yBlockStart i)!
      have hilt2 : ¬ (i.val < (crossBlock P hk x₂ r t).val) := hL_eq ▸ hilt
      have hLlt : (crossBlock P hk x₁ r t).val < i.val := by
        have hne : (crossBlock P hk x₁ r t).val ≠ i.val := fun h => hL₁ (Fin.ext h)
        omega
      have hLlt2 : (crossBlock P hk x₂ r t).val < i.val := hL_eq ▸ hLlt
      have hyS_le : yBlockStart n k i ≤ n := Nat.sub_le _ _
      have hyE_le : yBlockEnd n n k i ≤ n := by unfold yBlockEnd; split_ifs; exact le_rfl; exact Nat.sub_le _ _
      have hi_pos : i.val ≠ 0 := by omega
      have hprops : ∀ x : Fin n → Bool, (crossBlock P hk x r t).val < i.val →
          let τs := hitYStep P x r t (yBlockStart n k i)
          let τe := hitYStep P x r t (yBlockEnd n n k i)
          τs ≤ τe ∧ τe ≤ n ∧
          (passTrace P x r t τe).hx < blockStart n k i.val ∧
          (passTrace P x r t τs).hx ≤ n ∧
          (passTrace P x r t τs).wCmd v = none ∧
          passRawWrite P x r t v = (passTrace P x r t τe).wCmd v := by
        intro x hLlt_x
        have hhs := hitYStep_spec P x r t hyS_le
        have hhe := hitYStep_spec P x r t hyE_le
        have hnsum := passTrace_n_head_sum P x r t
        have hc_lt : (passTrace P x r t n).hx < blockStart n k i.val := by
          unfold crossBlock at hLlt_x; dsimp only at hLlt_x
          split_ifs at hLlt_x with hcn
          · exact lt_of_lt_of_le ((blockOf_eq_iff hk hcn).mp rfl).2 (blockStart_mono hLlt_x)
          · dsimp only at hLlt_x; have := i.isLt; omega
        have hbs_le : blockStart n k i.val ≤ n := blockStart_le_n hk (Nat.le_of_lt i.isLt)
        have hny_gt : yBlockEnd n n k i < (passTrace P x r t n).hy := by
          unfold yBlockEnd; simp only [hi_pos, ↓reduceIte]; omega
        have hhe_le_n : hitYStep P x r t (yBlockEnd n n k i) ≤ n :=
          hhe.2.2 n (by have := P.hlenX; omega) (le_of_lt hny_gt)
        have hyS_le_E : yBlockStart n k i ≤ yBlockEnd n n k i := by
          unfold yBlockStart yBlockEnd; simp only [hi_pos, ↓reduceIte]
          exact Nat.sub_le_sub_left (blockStart_mono (Nat.le_succ _)) n
        have hhs_le_he : hitYStep P x r t (yBlockStart n k i) ≤ hitYStep P x r t (yBlockEnd n n k i) :=
          hhs.2.2 _ hhe.1 (by rw [hhe.2.1]; exact hyS_le_E)
        have hle_c : (passTrace P x r t (hitYStep P x r t (yBlockEnd n n k i))).hx ≤
            (passTrace P x r t n).hx := hmono_hx x _ _ hhe_le_n
        have hxs_le : (passTrace P x r t (hitYStep P x r t (yBlockStart n k i))).hx ≤ n := by
          have := hmono_hx x _ _ hhs_le_he; omega
        have hw_s : (passTrace P x r t (hitYStep P x r t (yBlockStart n k i))).wCmd v = none := by
          unfold passTrace
          refine execSteps_wCmd_unchanged_outside P t r _ (initPassState P x r t)
            (Nat.zero_le _) (Nat.zero_le _) v ?_
          intro hy hhy _ hlt heq_cell
          change hy < (passTrace P x r t (hitYStep P x r t (yBlockStart n k i))).hy at hlt
          rw [hhs.2.1] at hlt
          have hin := (yCellOf_in_yBlock_iff hk P.hlenY i hy hhy).mpr (heq_cell ▸ hv)
          omega
        have hw_e : passRawWrite P x r t v =
            (passTrace P x r t (hitYStep P x r t (yBlockEnd n n k i))).wCmd v := by
          unfold passRawWrite passTrace
          have hsplit : lenX + n = hitYStep P x r t (yBlockEnd n n k i) +
              (lenX + n - hitYStep P x r t (yBlockEnd n n k i)) := by have := hhe.1; omega
          rw [hsplit, execSteps_add]
          have hhe_s := passTrace_head_sum P x r t (hitYStep P x r t (yBlockEnd n n k i))
          refine execSteps_wCmd_unchanged_outside P t r _ _ hhe_s.1 hhe_s.2.1 v ?_
          intro hy hhy hge _ heq_cell
          change (passTrace P x r t (hitYStep P x r t (yBlockEnd n n k i))).hy ≤ hy at hge
          rw [hhe.2.1] at hge
          have hin := (yCellOf_in_yBlock_iff hk P.hlenY i hy hhy).mpr (heq_cell ▸ hv)
          omega
        exact ⟨hhs_le_he, hhe_le_n, lt_of_le_of_lt hle_c hc_lt, hxs_le, hw_s, hw_e⟩
      have hp1 := hprops x₁ hLlt
      have hp2 := hprops x₂ hLlt2
      set τs₁ := hitYStep P x₁ r t (yBlockStart n k i)
      set τs₂ := hitYStep P x₂ r t (yBlockStart n k i)
      set τe₁ := hitYStep P x₁ r t (yBlockEnd n n k i)
      have hmem : (passTrace P x₁ r t τs₁).mem = (passTrace P x₂ r t τs₂).mem := by
        unfold rwWoState at hstate; simp only [hilt, hilt2, ↓reduceIte] at hstate
        exact congrArg Prod.fst hstate
      have hhx : (passTrace P x₁ r t τs₁).hx = (passTrace P x₂ r t τs₂).hx := by
        unfold rwWoState at hstate; simp only [hilt, hilt2, ↓reduceIte] at hstate
        have hmin := congrArg (fun p => p.2.val) hstate
        dsimp only at hmin
        rw [Nat.min_eq_right hp1.2.2.2.1, Nat.min_eq_right hp2.2.2.2.1] at hmin
        exact hmin
      have hhy : (passTrace P x₁ r t τs₁).hy = (passTrace P x₂ r t τs₂).hy := by
        rw [(hitYStep_spec P x₁ r t hyS_le).2.1, (hitYStep_spec P x₂ r t hyS_le).2.1]
      have hτs_eq : τs₁ = τs₂ := by
        have s1 := (passTrace_head_sum P x₁ r t τs₁).2.2
        have s2 := (passTrace_head_sum P x₂ r t τs₂).2.2
        have h1 : τs₁ ≤ lenX + n := (hitYStep_spec P x₁ r t hyS_le).1
        have h2 : τs₂ ≤ lenX + n := (hitYStep_spec P x₂ r t hyS_le).1
        omega
      set δ := τe₁ - τs₁
      have hτe_eq : τs₁ + δ = τe₁ := by omega
      have hX_ag : ∀ u : Fin lenX, (passTrace P x₁ r t τs₁).hx ≤ u.val →
          u.val < (execSteps P t r δ (passTrace P x₁ r t τs₁)).hx →
          (passTrace P x₁ r t τs₁).xTape u = (passTrace P x₂ r t τs₂).xTape u := by
        intro u hu1 hu2
        have hu2' : u.val < (passTrace P x₁ r t τe₁).hx := by
          simpa [passTrace, ← execSteps_add, hτe_eq] using hu2
        have hunc1 : (passTrace P x₁ r t τs₁).xTape u =
            (runPasses P x₁ r t.val (Nat.le_of_lt t.isLt)).2.1 u :=
          (execSteps_unchanged_outside P t r τs₁ (initPassState P x₁ r t) (Nat.zero_le _) (Nat.zero_le _)).1
            u (Or.inr (by change (passTrace P x₁ r t τs₁).hx ≤ u.val; omega))
        have hunc2 : (passTrace P x₂ r t τs₂).xTape u =
            (runPasses P x₂ r t.val (Nat.le_of_lt t.isLt)).2.1 u :=
          (execSteps_unchanged_outside P t r τs₂ (initPassState P x₂ r t) (Nat.zero_le _) (Nat.zero_le _)).1
            u (Or.inr (by change (passTrace P x₂ r t τs₂).hx ≤ u.val; omega))
        have hne_blk : xBlockOf n lenX k hk u ≠ i := by
          have hu_lt_bs : u.val < blockStart n k i.val := lt_trans hu2' hp1.2.2.1
          have hun : u.val < n := lt_of_lt_of_le hu_lt_bs (blockStart_le_n hk (Nat.le_of_lt i.isLt))
          unfold xBlockOf; simp only [hun, ↓reduceDIte, ne_eq, Fin.ext_iff]
          intro heq; have := ((blockOf_eq_iff hk hun).mp heq).1; omega
        rw [hunc1, hunc2]
        have hpt := congrFun hXother u
        simpa [xOtherTape, hne_blk] using hpt
      have hloc := execSteps_local_congr P t r (fun _ => False) δ
        (passTrace P x₁ r t τs₁) (passTrace P x₂ r t τs₂)
        (passTrace_head_sum P x₁ r t τs₁).1 (passTrace_head_sum P x₁ r t τs₁).2.1
        hmem hhx hhy hX_ag (fun h => absurd rfl h) (fun _ hf => False.elim hf)
      have hw_eq := execSteps_WO_wCmd_reset_congr P t r δ
        (passTrace P x₁ r t τs₁) (passTrace P x₂ r t τs₂) v
        (passTrace_head_sum P x₁ r t τs₁).1 (passTrace_head_sum P x₁ r t τs₁).2.1
        hmem hhx hhy hX_ag (by rw [hp1.2.2.2.2.1, hp2.2.2.2.2.1])
      have hhy2_e : (passTrace P x₂ r t τe₁).hy = yBlockEnd n n k i := by
        have h1 : passTrace P x₂ r t τe₁ = execSteps P t r δ (passTrace P x₂ r t τs₂) := by
          unfold passTrace; rw [← hτs_eq, ← execSteps_add, hτe_eq]
        have h2 : passTrace P x₁ r t τe₁ = execSteps P t r δ (passTrace P x₁ r t τs₁) := by
          unfold passTrace; rw [← execSteps_add, hτe_eq]
        rw [h1, ← hloc.2.2.1, ← h2]
        exact (hitYStep_spec P x₁ r t hyE_le).2.1
      have hw2_e : passRawWrite P x₂ r t v = (passTrace P x₂ r t τe₁).wCmd v := by
        unfold passRawWrite passTrace
        have hsplit : lenX + n = τe₁ + (lenX + n - τe₁) := by
          have := (hitYStep_spec P x₁ r t hyE_le).1; omega
        rw [hsplit, execSteps_add]
        have hhe_s := passTrace_head_sum P x₂ r t τe₁
        refine execSteps_wCmd_unchanged_outside P t r _ _ hhe_s.1 hhe_s.2.1 v ?_
        intro hy hhy hge _ heq_cell
        change (passTrace P x₂ r t τe₁).hy ≤ hy at hge
        rw [hhy2_e] at hge
        have hin := (yCellOf_in_yBlock_iff hk P.hlenY i hy hhy).mpr (heq_cell ▸ hv)
        omega
      rw [hp1.2.2.2.2.2, hw2_e]
      have h1 : passTrace P x₁ r t τe₁ = execSteps P t r δ (passTrace P x₁ r t τs₁) := by
        unfold passTrace; rw [← execSteps_add, hτe_eq]
      have h2 : passTrace P x₂ r t τe₁ = execSteps P t r δ (passTrace P x₂ r t τs₂) := by
        unfold passTrace; rw [← hτs_eq, ← execSteps_add, hτe_eq]
      rw [h1, h2]
      exact hw_eq
  funext v
  unfold yBlockSlice
  by_cases hv : yBlockOf n n k hk v = i
  · simp only [hv, ↓reduceIte]
    rw [wo_pass_yTape_eq_or, wo_pass_yTape_eq_or]
    have hprev_v : (runPasses P x₁ r t.val (Nat.le_of_lt t.isLt)).2.2 v =
        (runPasses P x₂ r t.val (Nat.le_of_lt t.isLt)).2.2 v := by
      have hpt := congrFun hYprev v; simpa [yBlockSlice, hv] using hpt
    rw [hprev_v, hraw v hv]
  · simp [hv]

/-- Bottleneck state `(M^t_start, M_exitX(i), hy_exitX(i)) ∈ Fin (2^s) × Fin (2^s) × Fin (n + 1)`
determining `X^t_{-i}` from `(X^{t-1}_{-i}, R)` in `RW/WO` (independently of `lenX`!). -/
def rwWoXState {n lenX p s k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RW .WO n lenX n p s Rand)
    (x : Fin n → Bool) (r : Rand) (t : Fin p) (i : Fin k) :
    Fin (2 ^ s) × Fin (2 ^ s) × Fin (n + 1) :=
  let τ := if i.val + 1 < k then hitXStep P x r t (blockStart n k (i.val + 1)) else lenX + n
  (startMem P x r t, (passTrace P x r t τ).mem,
   ⟨(passTrace P x r t τ).hy, Nat.lt_succ_of_le (passTrace_head_sum P x r t τ).2.1⟩)

/-- **`RW/WO` Non-`i` Input-Stream Causal Locality (`rwWo_xOther_causal_dep`):**
because `Y` is write-only (unreadable), `X^t_{-i}` is uniquely determined by
`(rwWoXState, X^{t-1}_{-i}, R)` (using at most `2 * s + log₂(n + 1)` bottleneck bits!). -/
theorem rwWo_xOther_causal_dep {n lenX p s k : ℕ} {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RW .WO n lenX n p s Rand) (hk : 0 < k)
    (t : Fin p) (i : Fin k)
    {x₁ x₂ : Fin n → Bool} {r : Rand}
    (hstate : rwWoXState P x₁ r t i = rwWoXState P x₂ r t i)
    (hXother : xOtherTape n lenX k hk i (runPasses P x₁ r t.val (Nat.le_of_lt t.isLt)).2.1 =
      xOtherTape n lenX k hk i (runPasses P x₂ r t.val (Nat.le_of_lt t.isLt)).2.1) :
    xOtherTape n lenX k hk i (runPasses P x₁ r (t.val + 1) t.isLt).2.1 =
      xOtherTape n lenX k hk i (runPasses P x₂ r (t.val + 1) t.isLt).2.1 := by
  have hmem0 : startMem P x₁ r t = startMem P x₂ r t := congrArg (fun q => q.1) hstate
  funext u
  unfold xOtherTape
  by_cases hu : xBlockOf n lenX k hk u = i
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    by_cases hlt_pre : u.val < blockStart n k i.val
    · -- Prefix u < blockStart i: determined by (startMem, X^{t-1}_{< i}, R) up to hitXStep (blockStart i)!
      set tgt := blockStart n k i.val
      have htgt_le : tgt ≤ lenX := le_trans (blockStart_le_n hk (Nat.le_of_lt i.isLt)) P.hlenX
      set τ₁ := hitXStep P x₁ r t tgt
      have hx1 := hitXStep_spec P x₁ r t htgt_le
      have hx1_eq : (passTrace P x₁ r t τ₁).hx = tgt := hx1.2.1
      have hloc := execSteps_local_congr P t r (fun _ => False) τ₁
        (initPassState P x₁ r t) (initPassState P x₂ r t) (Nat.zero_le _) (Nat.zero_le _)
        hmem0 rfl rfl
        (fun w _ hw2 => by
          have hw_lt : w.val < tgt := by change w.val < (passTrace P x₁ r t τ₁).hx at hw2; omega
          have hwn : w.val < n := lt_of_lt_of_le hw_lt (blockStart_le_n hk (Nat.le_of_lt i.isLt))
          have hne_blk : xBlockOf n lenX k hk w ≠ i := by
            unfold xBlockOf; simp only [hwn, ↓reduceDIte, ne_eq, Fin.ext_iff]
            intro heq; have := ((blockOf_eq_iff hk hwn).mp heq).1; omega
          have hpt := congrFun hXother w
          simpa [initPassState, xOtherTape, hne_blk] using hpt)
        (fun h => absurd rfl h) (fun _ hf => False.elim hf)
      have hfin1 : (runPasses P x₁ r (t.val + 1) t.isLt).2.1 u = (passTrace P x₁ r t τ₁).xTape u := by
        change (passTrace P x₁ r t (lenX + n)).xTape u = _
        have hsplit : lenX + n = τ₁ + (lenX + n - τ₁) := by have := hx1.1; omega
        unfold passTrace; rw [hsplit, execSteps_add]
        have hh1 := passTrace_head_sum P x₁ r t τ₁
        exact (execSteps_unchanged_outside P t r (lenX + n - τ₁) (passTrace P x₁ r t τ₁)
          hh1.1 hh1.2.1).1 u (Or.inl (by omega))
      have hfin2 : (runPasses P x₂ r (t.val + 1) t.isLt).2.1 u = (passTrace P x₂ r t τ₁).xTape u := by
        change (passTrace P x₂ r t (lenX + n)).xTape u = _
        have hsplit : lenX + n = τ₁ + (lenX + n - τ₁) := by have := hx1.1; omega
        unfold passTrace; rw [hsplit, execSteps_add]
        have hh2 := passTrace_head_sum P x₂ r t τ₁
        have hhx2 : (passTrace P x₂ r t τ₁).hx = tgt := by
          have := hloc.2.1; change (passTrace P x₁ r t τ₁).hx = (passTrace P x₂ r t τ₁).hx at this
          omega
        exact (execSteps_unchanged_outside P t r (lenX + n - τ₁) (passTrace P x₂ r t τ₁)
          hh2.1 hh2.2.1).1 u (Or.inl (by omega))
      rw [hfin1, hfin2]
      exact hloc.2.2.2.1 u (Nat.zero_le _) (by change u.val < (passTrace P x₁ r t τ₁).hx; omega)
    · -- Suffix u ≥ blockStart (i + 1): requires i + 1 < k (otherwise u ∈ X-block (k - 1) = i!)
      have hi_lt : i.val + 1 < k := by
        by_contra hge
        have hi_last : i.val = k - 1 := by omega
        apply hu
        unfold xBlockOf
        by_cases hun : u.val < n
        · simp only [hun, ↓reduceDIte, Fin.ext_iff]
          have hhi : blockStart n k (k - 1 + 1) = n := by rw [show k - 1 + 1 = k by omega]; exact blockStart_self hk
          exact (blockOf_eq_iff hk hun).mpr ⟨by omega, by rw [hi_last, hhi]; exact hun⟩
        · simp only [hun, ↓reduceDIte, Fin.ext_iff]; omega
      have hu_ge : blockStart n k (i.val + 1) ≤ u.val := by
        by_cases hun : u.val < n
        · by_contra hlt
          apply hu
          unfold xBlockOf; simp only [hun, ↓reduceDIte, Fin.ext_iff]
          exact (blockOf_eq_iff hk hun).mpr ⟨not_lt.mp hlt_pre, not_le.mp hlt⟩
        · exact le_trans (blockStart_le_n hk (show i.val + 1 ≤ k from i.isLt)) (not_lt.mp hun)
      set tgt := blockStart n k (i.val + 1)
      have htgt_le : tgt ≤ lenX := le_trans (blockStart_le_n hk (show i.val + 1 ≤ k from i.isLt)) P.hlenX
      set τ₁ := hitXStep P x₁ r t tgt
      set τ₂ := hitXStep P x₂ r t tgt
      have hx1 := hitXStep_spec P x₁ r t htgt_le
      have hx2 := hitXStep_spec P x₂ r t htgt_le
      have hmem1 : (passTrace P x₁ r t τ₁).mem = (passTrace P x₂ r t τ₂).mem := by
        unfold rwWoXState at hstate; simp only [hi_lt, ↓reduceIte] at hstate
        exact congrArg (fun p => p.2.1) hstate
      have hhy1 : (passTrace P x₁ r t τ₁).hy = (passTrace P x₂ r t τ₂).hy := by
        unfold rwWoXState at hstate; simp only [hi_lt, ↓reduceIte] at hstate
        exact congrArg (fun p => p.2.2.val) hstate
      have hhx1 : (passTrace P x₁ r t τ₁).hx = (passTrace P x₂ r t τ₂).hx := by rw [hx1.2.1, hx2.2.1]
      have hτ_eq : τ₁ = τ₂ := by
        have s1 := (passTrace_head_sum P x₁ r t τ₁).2.2
        have s2 := (passTrace_head_sum P x₂ r t τ₂).2.2
        have := hx1.1; have := hx2.1; omega
      have hsplit : lenX + n = τ₁ + (lenX + n - τ₁) := by have := hx1.1; omega
      have hloc := execSteps_local_congr P t r (fun _ => False) (lenX + n - τ₁)
        (passTrace P x₁ r t τ₁) (passTrace P x₂ r t τ₂)
        (passTrace_head_sum P x₁ r t τ₁).1 (passTrace_head_sum P x₁ r t τ₁).2.1
        hmem1 hhx1 hhy1
        (fun w hw1 _ => by
          have hw_ge : tgt ≤ w.val := by rw [← hx1.2.1]; exact hw1
          have hunc1 : (passTrace P x₁ r t τ₁).xTape w =
              (runPasses P x₁ r t.val (Nat.le_of_lt t.isLt)).2.1 w :=
            (execSteps_unchanged_outside P t r τ₁ (initPassState P x₁ r t) (Nat.zero_le _) (Nat.zero_le _)).1
              w (Or.inr (by change (passTrace P x₁ r t τ₁).hx ≤ w.val; omega))
          have hunc2 : (passTrace P x₂ r t τ₂).xTape w =
              (runPasses P x₂ r t.val (Nat.le_of_lt t.isLt)).2.1 w :=
            (execSteps_unchanged_outside P t r τ₂ (initPassState P x₂ r t) (Nat.zero_le _) (Nat.zero_le _)).1
              w (Or.inr (by change (passTrace P x₂ r t τ₂).hx ≤ w.val; omega))
          have hne_blk : xBlockOf n lenX k hk w ≠ i := by
            unfold xBlockOf
            by_cases hwn : w.val < n
            · simp only [hwn, ↓reduceDIte, ne_eq, Fin.ext_iff]
              intro heq; have := ((blockOf_eq_iff hk hwn).mp heq).2; omega
            · simp only [hwn, ↓reduceDIte, ne_eq, Fin.ext_iff]; omega
          rw [hunc1, hunc2]
          have hpt := congrFun hXother w
          simpa [xOtherTape, hne_blk] using hpt)
        (fun h => absurd rfl h) (fun _ hf => False.elim hf)
      have hfin_end : (execSteps P t r (lenX + n - τ₁) (passTrace P x₁ r t τ₁)).hx = lenX := by
        have : execSteps P t r (lenX + n - τ₁) (passTrace P x₁ r t τ₁) = passTrace P x₁ r t (lenX + n) := by
          unfold passTrace; rw [← execSteps_add, ← hsplit]
        rw [this]; exact (passTrace_end_heads P x₁ r t).1
      change (passTrace P x₁ r t (lenX + n)).xTape u = (passTrace P x₂ r t (lenX + n)).xTape u
      have h1 : passTrace P x₁ r t (lenX + n) = execSteps P t r (lenX + n - τ₁) (passTrace P x₁ r t τ₁) := by
        unfold passTrace; rw [← execSteps_add, ← hsplit]
      have h2 : passTrace P x₂ r t (lenX + n) = execSteps P t r (lenX + n - τ₁) (passTrace P x₂ r t τ₂) := by
        unfold passTrace; rw [← hτ_eq, ← execSteps_add, ← hsplit]
      rw [h1, h2]
      exact hloc.2.2.2.1 u (by have := hx1.2.1; change (passTrace P x₁ r t τ₁).hx = tgt at this; omega)
        (by rw [hfin_end]; exact u.isLt)

/-- **Repaired `[FJM14-P2-E6]` Double-`Fact 11` `5 k s` Telescoping Theorem
(`fjm14_theorem12_rw_wo_5ks_telescope`):**
proves BOTH halves of the repaired `Theorem 12` telescoping argument in abstract form:
1. After telescoping `p` passes on the evolving history `X_hist t i` (`X^{≤ t}_{-i}`),
   `∑_i I[X_i : Y^p_i | X_hist p i, R] ≤ p * (B + k * (s_step + s_x))` (for `s_step = s + 2 log k,
   s_x = 2 s`, this yields the `3 k s` bound on `X^{≤ p}_{-i}`, NOT on `X_{-i}`!);
2. Applying `Fact 11` a **second** time to uncondition `X_hist p i → X_hist 0 i` (`X^{≤ p}_{-i} → X_{-i}`)
   adds a second `p * k * s_x`, turning `3 k s` into **`5 k s`**:
   `∑_i I[X_i : Y^p_i | X_hist 0 i, R] ≤ p * (B + k * (s_step + 2 * s_x))`. -/
theorem fjm14_theorem12_rw_wo_5ks_telescope {Ω α β Rand : Type}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype Rand]
    [DecidableEq α] [DecidableEq β] [DecidableEq Rand]
    {p k : ℕ} (γ : Fin (p + 1) → Type) [∀ t, Fintype (γ t)] [∀ t, DecidableEq (γ t)]
    (μ : FinDist Ω) (R : Ω → Rand)
    (X : Fin k → Ω → α) (Y : Fin (p + 1) → Fin k → Ω → β)
    (Xhist : (t : Fin (p + 1)) → Fin k → Ω → γ t)
    (B s_step s_x : ℝ)
    (hinit : ∀ i : Fin k, condMutualInfo μ (X i) (Y 0 i) (fun ω => (Xhist 0 i ω, R ω)) = 0)
    (hmono : ∀ (t : Fin p) (i : Fin k),
      ∃ proj : γ t.succ → γ t.castSucc, ∀ ω, Xhist t.castSucc i ω = proj (Xhist t.succ i ω))
    (hgain : ∀ t : Fin p,
      ∑ i : Fin k,
        (condMutualInfo μ (X i) (Y t.succ i) (fun ω => (Xhist t.castSucc i ω, R ω)) -
          condMutualInfo μ (X i) (Y t.castSucc i) (fun ω => (Xhist t.castSucc i ω, R ω))) ≤
        B + (k : ℝ) * s_step)
    (hxent : ∀ (t : Fin p) (i : Fin k),
      condEntropy μ (Xhist t.succ i) (fun ω => (Xhist t.castSucc i ω, R ω)) ≤ s_x) :
    (∑ i : Fin k,
      condMutualInfo μ (X i) (Y (Fin.last p) i) (fun ω => (Xhist (Fin.last p) i ω, R ω)) ≤
      (p : ℝ) * (B + (k : ℝ) * (s_step + s_x))) ∧
    (∑ i : Fin k,
      condMutualInfo μ (X i) (Y (Fin.last p) i) (fun ω => (Xhist 0 i ω, R ω)) ≤
      (p : ℝ) * (B + (k : ℝ) * (s_step + 2 * s_x))) := by
  -- Helper: if A = proj B, then conditioning on (B, R) equals conditioning on (B, (A, R))
  have hcond_eq : ∀ {δ₁ δ₂ : Type} [Fintype δ₁] [Fintype δ₂] [DecidableEq δ₁] [DecidableEq δ₂]
      (A : Ω → δ₁) (B_var : Ω → δ₂) (proj : δ₂ → δ₁) (hproj : ∀ ω, A ω = proj (B_var ω))
      (U : Ω → α) (V : Ω → β),
      condMutualInfo μ U V (fun ω => (B_var ω, R ω)) =
        condMutualInfo μ U V (fun ω => (B_var ω, (A ω, R ω))) := by
    intro δ₁ δ₂ _ _ _ _ A B_var proj hproj U V
    have hce_eq : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (W : Ω → τ),
        condEntropy μ U (fun ω => (W ω, (B_var ω, R ω))) =
          condEntropy μ U (fun ω => (W ω, (B_var ω, (A ω, R ω)))) := by
      intro τ _ _ W
      exact le_antisymm
        (condEntropy_le_of_det μ U _ _ ⟨fun q => (q.1, (q.2.1, (proj q.2.1, q.2.2))),
          fun ω _ => by simp [hproj ω]⟩)
        (condEntropy_le_of_det μ U _ _ ⟨fun q => (q.1, (q.2.1, q.2.2.2)), fun _ _ => rfl⟩)
    have hce0 : condEntropy μ U (fun ω => (B_var ω, R ω)) =
        condEntropy μ U (fun ω => (B_var ω, (A ω, R ω))) :=
      le_antisymm
        (condEntropy_le_of_det μ U _ _ ⟨fun q => (q.1, (proj q.1, q.2)),
          fun ω _ => by simp [hproj ω]⟩)
        (condEntropy_le_of_det μ U _ _ ⟨fun q => (q.1, q.2.2), fun _ _ => rfl⟩)
    unfold condMutualInfo
    dsimp only
    rw [hce0, hce_eq V]
  -- Part 1: Telescope over m = 0 .. p!
  have hpart1 : ∀ (m : ℕ) (hm : m ≤ p),
      ∑ i : Fin k,
        condMutualInfo μ (X i) (Y ⟨m, Nat.lt_succ_of_le hm⟩ i)
          (fun ω => (Xhist ⟨m, Nat.lt_succ_of_le hm⟩ i ω, R ω)) ≤
      (m : ℝ) * (B + (k : ℝ) * (s_step + s_x)) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hsum0 : ∑ i : Fin k,
            condMutualInfo μ (X i) (Y 0 i) (fun ω => (Xhist 0 i ω, R ω)) = 0 :=
          Finset.sum_eq_zero fun i _ => hinit i
        change (∑ i : Fin k,
            condMutualInfo μ (X i) (Y 0 i) (fun ω => (Xhist 0 i ω, R ω))) ≤ _
        simp [hsum0]
    | succ m ih =>
        intro hm
        let t : Fin p := ⟨m, hm⟩
        have hstep_i : ∀ i : Fin k,
            condMutualInfo μ (X i) (Y t.succ i) (fun ω => (Xhist t.succ i ω, R ω)) ≤
              condMutualInfo μ (X i) (Y t.succ i) (fun ω => (Xhist t.castSucc i ω, R ω)) + s_x := by
          intro i
          rcases hmono t i with ⟨proj, hproj⟩
          rw [hcond_eq (Xhist t.castSucc i) (Xhist t.succ i) proj hproj]
          have hf11 := (fact11_condMutualInfo_bounds μ (X i) (Y t.succ i)
            (Xhist t.succ i) (fun ω => (Xhist t.castSucc i ω, R ω))).2
          linarith [hxent t i]
        have hsum_x := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hstep_i i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum_x
        have hg := hgain t
        rw [Finset.sum_sub_distrib] at hg
        have ihm := ih (Nat.le_of_lt hm)
        have hcast : ((m + 1 : ℕ) : ℝ) * (B + (k : ℝ) * (s_step + s_x)) =
            (m : ℝ) * (B + (k : ℝ) * (s_step + s_x)) + (B + (k : ℝ) * s_step) + (k : ℝ) * s_x := by
          push_cast; ring
        change (∑ i : Fin k,
            condMutualInfo μ (X i) (Y t.succ i) (fun ω => (Xhist t.succ i ω, R ω))) ≤ _
        change (∑ i : Fin k,
            condMutualInfo μ (X i) (Y t.castSucc i) (fun ω => (Xhist t.castSucc i ω, R ω))) ≤ _ at ihm
        linarith
  -- Part 2: Chain rule on H[Xhist m i | Xhist 0 i, R] ≤ m * s_x + second Fact 11!
  have hhist_ent : ∀ (m : ℕ) (hm : m ≤ p) (i : Fin k),
      (∃ proj0 : γ ⟨m, Nat.lt_succ_of_le hm⟩ → γ 0,
        ∀ ω, Xhist 0 i ω = proj0 (Xhist ⟨m, Nat.lt_succ_of_le hm⟩ i ω)) ∧
      condEntropy μ (Xhist ⟨m, Nat.lt_succ_of_le hm⟩ i) (fun ω => (Xhist 0 i ω, R ω)) ≤
        (m : ℝ) * s_x := by
    intro m
    induction m with
    | zero =>
        intro _ i
        refine ⟨⟨id, fun _ => rfl⟩, ?_⟩
        have hz : condEntropy μ (Xhist 0 i) (fun ω => (Xhist 0 i ω, R ω)) = 0 :=
          condEntropy_eq_zero_of_det μ _ _ ⟨Prod.fst, fun _ _ => rfl⟩
        change condEntropy μ (Xhist 0 i) (fun ω => (Xhist 0 i ω, R ω)) ≤ _
        simp [hz]
    | succ m ih =>
        intro hm i
        let t : Fin p := ⟨m, hm⟩
        rcases ih (Nat.le_of_lt hm) i with ⟨⟨proj0, hproj0⟩, hle_m⟩
        rcases hmono t i with ⟨proj_step, hproj_step⟩
        refine ⟨⟨proj0 ∘ proj_step, fun ω => by
          change Xhist 0 i ω = proj0 (proj_step (Xhist t.succ i ω))
          rw [← hproj_step ω]; exact hproj0 ω⟩, ?_⟩
        -- H[Xhist (m+1) | Xhist 0, R] = H[(Xhist (m+1), Xhist m) | Xhist 0, R]
        --   = H[Xhist m | Xhist 0, R] + H[Xhist (m+1) | Xhist m, (Xhist 0, R)]
        --   ≤ m * s_x + H[Xhist (m+1) | Xhist m, R] ≤ (m + 1) * s_x!
        have hpair_eq : condEntropy μ (Xhist t.succ i) (fun ω => (Xhist 0 i ω, R ω)) =
            condEntropy μ (fun ω => (Xhist t.succ i ω, Xhist t.castSucc i ω))
              (fun ω => (Xhist 0 i ω, R ω)) := by
          have hch := condEntropy_pair_eq_add μ (Xhist t.castSucc i) (Xhist t.succ i)
            (fun ω => (Xhist 0 i ω, R ω))
          have hz : condEntropy μ (Xhist t.castSucc i)
              (fun ω => (Xhist t.succ i ω, (Xhist 0 i ω, R ω))) = 0 :=
            condEntropy_eq_zero_of_det μ _ _ ⟨fun q => proj_step q.1, fun ω _ => hproj_step ω⟩
          have hcomm : condEntropy μ (fun ω => (Xhist t.succ i ω, Xhist t.castSucc i ω))
              (fun ω => (Xhist 0 i ω, R ω)) =
              condEntropy μ (fun ω => (Xhist t.castSucc i ω, Xhist t.succ i ω))
                (fun ω => (Xhist 0 i ω, R ω)) := by
            have hfun : (fun ω => (Xhist t.castSucc i ω, Xhist t.succ i ω)) =
                Equiv.prodComm _ _ ∘ fun ω => (Xhist t.succ i ω, Xhist t.castSucc i ω) := rfl
            rw [hfun, condEntropy_comp_equiv_left]
          linarith
        have hch2 := condEntropy_pair_eq_add μ (Xhist t.succ i) (Xhist t.castSucc i)
          (fun ω => (Xhist 0 i ω, R ω))
        have hdrop : condEntropy μ (Xhist t.succ i)
            (fun ω => (Xhist t.castSucc i ω, (Xhist 0 i ω, R ω))) ≤
            condEntropy μ (Xhist t.succ i) (fun ω => (Xhist t.castSucc i ω, R ω)) :=
          condEntropy_le_of_det μ _ _ _ ⟨fun q => (q.1, q.2.2), fun _ _ => rfl⟩
        have hcast : ((m + 1 : ℕ) : ℝ) * s_x = (m : ℝ) * s_x + s_x := by push_cast; ring
        change condEntropy μ (Xhist t.succ i) (fun ω => (Xhist 0 i ω, R ω)) ≤ _
        change condEntropy μ (Xhist t.castSucc i) (fun ω => (Xhist 0 i ω, R ω)) ≤ _ at hle_m
        linarith [hxent t i]
  have hp1 := hpart1 p le_rfl
  refine ⟨hp1, ?_⟩
  have huncond : ∀ i : Fin k,
      condMutualInfo μ (X i) (Y (Fin.last p) i) (fun ω => (Xhist 0 i ω, R ω)) ≤
        condMutualInfo μ (X i) (Y (Fin.last p) i) (fun ω => (Xhist (Fin.last p) i ω, R ω)) +
          (p : ℝ) * s_x := by
    intro i
    rcases hhist_ent p le_rfl i with ⟨⟨proj0, hproj0⟩, hle_p⟩
    change ∀ ω, Xhist 0 i ω = proj0 (Xhist (Fin.last p) i ω) at hproj0
    change condEntropy μ (Xhist (Fin.last p) i) (fun ω => (Xhist 0 i ω, R ω)) ≤ (p : ℝ) * s_x at hle_p
    have hf11 := (fact11_condMutualInfo_bounds μ (X i) (Y (Fin.last p) i)
      (Xhist (Fin.last p) i) (fun ω => (Xhist 0 i ω, R ω))).1
    rw [← hcond_eq (Xhist 0 i) (Xhist (Fin.last p) i) proj0 hproj0] at hf11
    linarith
  have hsum2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => huncond i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum2
  have hring : (p : ℝ) * (B + (k : ℝ) * (s_step + 2 * s_x)) =
      (p : ℝ) * (B + (k : ℝ) * (s_step + s_x)) + (k : ℝ) * ((p : ℝ) * s_x) := by ring
  change (∑ i : Fin k,
      condMutualInfo μ (X i) (Y (Fin.last p) i) (fun ω => (Xhist (Fin.last p) i ω, R ω))) ≤ _ at hp1
  linarith

/-- **FJM '14 Repaired Unconditional `Theorem 12` (`RW/WO` `Ω(n / p²)` Lower Bound,
`fjm14_theorem12_rw_wo_lb`):**
for EVERY `p`-pass (`p ≥ 1`) randomized `RW/WO` reversal protocol with arbitrary input expansion
`lenX ≥ n` (and WITHOUT `IsWriteOnce`, matching `FJM '14` L807) and per-bit error `≤ ε ≤ 1 / 3`:
1. Exact block bound (`1 ≤ k ≤ n`):
   `(1 - H₂(ε)) * n ≤ p * (maxBlockLen n k + 5 * k * s + 3 * k * log₂(n + 1) + 2 * k * log₂ k)`
   (incorporating the repaired `5 k s` double-`Fact 11` factor);
2. Unconditional space-pass bound with `S_eff = max s ⌈log₂(n + 1)⌉`:
   `n ≤ 81000 * p² * S_eff` (no `s ≥ log₂ n` assumption required!). -/
theorem fjm14_theorem12_rw_wo_lb {n lenX p s : ℕ}
    {Rand : Type} [Fintype Rand] [DecidableEq Rand]
    (P : IOStreamProto .RW .WO n lenX n p s Rand) (hp : 1 ≤ p) (μR : FinDist Rand)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3)
    (herr : ∀ u : Fin n,
      (protoDist n μR).probEvent (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2 u ≠ some (ω.1 u)) ≤ ε) :
    (∀ k : ℕ, 0 < k → k ≤ n →
      (1 - binEntropy ε) * (n : ℝ) ≤
        (p : ℝ) * ((maxBlockLen n k : ℝ) + 5 * (k : ℝ) * (s : ℝ) +
          3 * (k : ℝ) * log2 ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ) * log2 (k : ℝ))) ∧
    (n : ℝ) ≤ 81000 * (p : ℝ) ^ 2 * (max s (Nat.clog 2 (n + 1)) : ℝ) := by
  let μ := protoDist n μR
  have hblk_bound : ∀ k : ℕ, 0 < k → k ≤ n →
      (1 - binEntropy ε) * (n : ℝ) ≤
        (p : ℝ) * ((maxBlockLen n k : ℝ) + 5 * (k : ℝ) * (s : ℝ) +
          3 * (k : ℝ) * log2 ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ) * log2 (k : ℝ)) := by
    intro k hk hkn
    -- Use fixed type `Fin n → Option Bool` for block slice `X_i` so
    -- `fjm14_theorem12_rw_wo_5ks_telescope` applies directly.
    let Xblk : Fin k → ((Fin n → Bool) × Rand) → (Fin n → Option Bool) :=
      fun i ω u => if blockOf n k u.val = i.val then some (ω.1 u) else none
    let Yblk : Fin (p + 1) → Fin k → ((Fin n → Bool) × Rand) → (Fin n → Option Bool) :=
      fun t i ω => yBlockSlice n n k hk i (runPasses P ω.1 ω.2 t.val (Nat.le_of_lt_succ t.isLt)).2.2
    let γ : Fin (p + 1) → Type := fun t => Fin (t.val + 1) → (Fin lenX → Option Bool)
    let Xh : (t : Fin (p + 1)) → Fin k → ((Fin n → Bool) × Rand) → γ t :=
      fun t i ω => xHist P hk i t.val (Nat.le_of_lt_succ t.isLt) ω
    -- Equivalence between Xblk i and blockSlice i (for mutual info / entropy transfer)
    have hX_det : ∀ i : Fin k,
        (∃ f : (Fin (blockLen n k i.val) → Bool) → (Fin n → Option Bool),
          ∀ ω, Xblk i ω = f (blockSlice n k hk i ω.1)) ∧
        (∃ g : (Fin n → Option Bool) → (Fin (blockLen n k i.val) → Bool),
          ∀ ω, blockSlice n k hk i ω.1 = g (Xblk i ω)) := by
      intro i
      refine ⟨⟨fun b u => if h : blockOf n k u.val = i.val then
          some (b ⟨u.val - blockStart n k i.val, by
            have := (blockOf_eq_iff hk u.isLt).mp h; unfold blockLen; omega⟩) else none,
        fun ω => funext fun u => by
          by_cases h : blockOf n k u.val = i.val
          · simp only [Xblk, h, ↓reduceIte, ↓reduceDIte, blockSlice]
            exact congrArg (fun z => some (ω.1 z))
              (Fin.ext (by dsimp only; have := (blockOf_eq_iff hk u.isLt).mp h; omega))
          · simp [Xblk, h]⟩,
        ⟨fun f j => (f ⟨blockStart n k i.val + j.val, by
          have hle := blockStart_le_n (n := n) hk (show i.val + 1 ≤ k from i.isLt)
          have hj := j.isLt; unfold blockLen at hj; omega⟩).getD false,
        fun ω => funext fun j => by
          have hle := blockStart_le_n (n := n) hk (show i.val + 1 ≤ k from i.isLt)
          have hj := j.isLt; unfold blockLen at hj
          have hbo : blockOf n k (blockStart n k i.val + j.val) = i.val :=
            (blockOf_eq_iff hk (by omega)).mpr ⟨Nat.le_add_right _ _, by omega⟩
          simp [blockSlice, Xblk, hbo]⟩⟩
    have htele := fjm14_theorem12_rw_wo_5ks_telescope γ μ Prod.snd Xblk Yblk Xh
      (maxBlockLen n k : ℝ) ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ) + 2 * log2 (k : ℝ))
      (2 * (s : ℝ) + log2 ((n + 1 : ℕ) : ℝ))
      -- (1) Init at t = 0: Y^0 is constant none
      (fun i => by
        have hle := condMutualInfo_le_entropy_right μ (Xblk i) (Yblk 0 i) (fun ω => (Xh 0 i ω, ω.2))
        have h0 : entropy μ (Yblk 0 i) = 0 := by
          have h1 := entropy_le_log2_card μ (Yblk 0 i)
            ({fun _ : Fin n => (none : Option Bool)} : Finset (Fin n → Option Bool))
            (Finset.singleton_nonempty _)
            (fun ω _ => Finset.mem_singleton.mpr (by funext u; simp [Yblk, yBlockSlice, runPasses]))
          simp only [Finset.card_singleton, Nat.cast_one, log2_one] at h1
          exact le_antisymm h1 (entropy_nonneg _ _)
        exact le_antisymm (by linarith) (condMutualInfo_nonneg _ _ _ _))
      -- (2) Monotone history projection Xh (t+1) ↦ Xh t
      (fun t i => ⟨fun h j => h j.castSucc, fun _ => rfl⟩)
      -- (3) Per-pass gain ≤ maxBlockLen + k * (s + log₂(n + 1) + 2 log₂ k)
      (fun t => by
        let L : (Fin n → Bool) × Rand → Fin k := fun ω => crossBlock P hk ω.1 ω.2 t
        have hstep_i : ∀ i : Fin k,
            condMutualInfo μ (Xblk i) (Yblk t.succ i) (fun ω => (Xh t.castSucc i ω, ω.2)) -
              condMutualInfo μ (Xblk i) (Yblk t.castSucc i) (fun ω => (Xh t.castSucc i ω, ω.2)) ≤
            condEntropy μ (fun ω => if L ω = i then some (blockSlice n k hk i ω.1) else none) L +
              ((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ) + 2 * log2 (k : ℝ)) := by
          intro i
          let D := fun ω : (Fin n → Bool) × Rand => (L ω, (Xh t.castSucc i ω, ω.2))
          let Mask : (Fin n → Bool) × Rand → Option (Fin (blockLen n k i.val) → Bool) :=
            fun ω => if L ω = i then some (blockSlice n k hk i ω.1) else none
          let State : (Fin n → Bool) × Rand → Fin (2 ^ s) × Fin (n + 1) :=
            fun ω => rwWoState P hk ω.1 ω.2 t i
          have hfac := exists_factor_of_congr (fun _ => True)
            (fun ω => (((Mask ω, State ω), Yblk t.castSucc i ω), D ω)) (Yblk t.succ i) (by
              intro ω₁ ω₂ _ _ heq
              have hM : Mask ω₁ = Mask ω₂ := congrArg (fun p => p.1.1.1) heq
              have hS : State ω₁ = State ω₂ := congrArg (fun p => p.1.1.2) heq
              have hYo : Yblk t.castSucc i ω₁ = Yblk t.castSucc i ω₂ := congrArg (fun p => p.1.2) heq
              have hL : L ω₁ = L ω₂ := congrArg (fun p => p.2.1) heq
              have hXh : Xh t.castSucc i ω₁ = Xh t.castSucc i ω₂ := congrArg (fun p => p.2.2.1) heq
              have hr : ω₁.2 = ω₂.2 := congrArg (fun p => p.2.2.2) heq
              by_cases hLi : L ω₁ = i
              · have hLi2 : L ω₂ = i := hL.symm.trans hLi
                simp only [Mask, hLi, hLi2, ↓reduceIte] at hM
                have hbx := Option.some.inj hM
                have hXo : otherBlocks n k i ω₁.1 = otherBlocks n k i ω₂.1 := by
                  funext u
                  have h0 := congrFun (congrFun hXh ⟨0, Nat.zero_lt_succ _⟩) ⟨u.val, lt_of_lt_of_le u.isLt P.hlenX⟩
                  simp only [Xh, xHist, xOtherTape, runPasses, initXTape, xBlockOf, u.isLt, ↓reduceDIte] at h0
                  unfold otherBlocks
                  by_cases hbi : blockOf n k u.val = i.val
                  · simp [hbi]
                  · have hne : (⟨blockOf n k u.val, blockOf_lt hk u.isLt⟩ : Fin k) ≠ i :=
                      fun h => hbi (congrArg Fin.val h)
                    simp only [hne, ↓reduceIte] at h0
                    simp only [hbi, ↓reduceIte]
                    exact h0
                have hx := eq_of_blockSlice_otherBlocks_eq hk i hbx hXo
                rw [Prod.ext hx hr]
              · rcases ω₁ with ⟨x₁, r₁⟩; rcases ω₂ with ⟨x₂, r₂⟩
                dsimp only at hr; subst hr
                have hXlast : xOtherTape n lenX k hk i (runPasses P x₁ r₁ t.val (Nat.le_of_lt t.isLt)).2.1 =
                    xOtherTape n lenX k hk i (runPasses P x₂ r₁ t.val (Nat.le_of_lt t.isLt)).2.1 :=
                  congrFun hXh (Fin.last t.val)
                exact rwWo_block_causal_dep P hk t i hLi hL hS hYo hXlast)
          rcases hfac with ⟨f, hf⟩
          have hgain_i := condMutualInfo_factor_step_le μ (Xblk i)
            (Yblk t.succ i) (Yblk t.castSucc i) Mask State D ⟨f, fun ω _ => hf ω trivial⟩
          have hmask_le : condEntropy μ Mask D ≤ condEntropy μ Mask L := by
            rw [show D = fun ω => (L ω, (Xh t.castSucc i ω, ω.2)) from rfl,
              condEntropy_pair_comm_right]
            exact condEntropy_pair_right_le μ Mask _ L
          have hstate_le : entropy μ State ≤ (s : ℝ) + log2 ((n + 1 : ℕ) : ℝ) := by
            have hc := entropy_le_log2_card μ State Finset.univ Finset.univ_nonempty
              (fun _ _ => Finset.mem_univ _)
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
            have hpos1 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
            have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hmul : log2 (((2 ^ s * (n + 1) : ℕ) : ℝ)) = (s : ℝ) + log2 ((n + 1 : ℕ) : ℝ) := by
              have h1 : ((2 ^ s * (n + 1) : ℕ) : ℝ) = (2 : ℝ) ^ s * ((n : ℝ) + 1) := by push_cast; ring
              have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
              rw [h1, h2, log2_mul (ne_of_gt hpos1) (ne_of_gt hpos2), log2_pow, log2_two, mul_one]
            linarith
          have hf11_new := (fact11_condMutualInfo_bounds μ (Xblk i) (Yblk t.succ i) L
            (fun ω => (Xh t.castSucc i ω, ω.2))).1
          have hf11_old := (fact11_condMutualInfo_bounds μ (Xblk i) (Yblk t.castSucc i) L
            (fun ω => (Xh t.castSucc i ω, ω.2))).2
          have hHL : condEntropy μ L (fun ω => (Xh t.castSucc i ω, ω.2)) ≤ log2 (k : ℝ) := by
            refine le_trans (condEntropy_le_entropy μ L _) ?_
            have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
            have hc := entropy_le_log2_card μ L Finset.univ Finset.univ_nonempty
              (fun _ _ => Finset.mem_univ _)
            simpa [Finset.card_univ, Fintype.card_fin] using hc
          linarith
        have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hstep_i i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum_i
        have hind := condEntropy_indicator_block_sum (M := 2 ^ maxBlockLen n k)
          (Nat.one_le_pow _ _ (by norm_num))
          (fun i => Fin (blockLen n k i.val) → Bool) μ L
          (fun i ω => blockSlice n k hk i ω.1)
          (fun i => by
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            exact Nat.pow_le_pow_right (by norm_num) (blockLen_le_maxBlockLen hk i.val))
        have hlogM : log2 ((2 ^ maxBlockLen n k : ℕ) : ℝ) = (maxBlockLen n k : ℝ) := by
          push_cast; rw [log2_pow, log2_two, mul_one]
        rw [hlogM] at hind
        linarith)
      -- (4) History entropy H[Xh (t+1) i | Xh t i, R] ≤ 2 s + log₂(n + 1)
      (fun t i => by
        let XState : (Fin n → Bool) × Rand → Fin (2 ^ s) × Fin (2 ^ s) × Fin (n + 1) :=
          fun ω => rwWoXState P ω.1 ω.2 t i
        have hfac := exists_factor_of_congr (fun _ => True)
          (fun ω => (XState ω, (Xh t.castSucc i ω, ω.2))) (Xh t.succ i) (by
            intro ω₁ ω₂ _ _ heq
            have hS : XState ω₁ = XState ω₂ := congrArg Prod.fst heq
            have hH : Xh t.castSucc i ω₁ = Xh t.castSucc i ω₂ := congrArg (fun p => p.2.1) heq
            have hr : ω₁.2 = ω₂.2 := congrArg (fun p => p.2.2) heq
            rcases ω₁ with ⟨x₁, r₁⟩; rcases ω₂ with ⟨x₂, r₂⟩
            dsimp only at hr; subst hr
            funext j
            by_cases hlast : j.val = t.val + 1
            · have hXlast : xOtherTape n lenX k hk i (runPasses P x₁ r₁ t.val (Nat.le_of_lt t.isLt)).2.1 =
                  xOtherTape n lenX k hk i (runPasses P x₂ r₁ t.val (Nat.le_of_lt t.isLt)).2.1 :=
                congrFun hH (Fin.last t.val)
              have hnext := rwWo_xOther_causal_dep P hk t i hS hXlast
              simpa [Xh, xHist, hlast] using hnext
            · have hjlt : j.val < t.val + 1 := by
                have := j.isLt; simp only [Fin.val_succ] at this; omega
              exact congrFun hH ⟨j.val, hjlt⟩)
        rcases hfac with ⟨f, hf⟩
        have hdet : condEntropy μ (Xh t.succ i) (fun ω => (Xh t.castSucc i ω, ω.2)) ≤
            condEntropy μ XState (fun ω => (Xh t.castSucc i ω, ω.2)) := by
          have hch := condEntropy_pair_eq_add μ (Xh t.succ i) XState (fun ω => (Xh t.castSucc i ω, ω.2))
          have hz : condEntropy μ (Xh t.succ i) (fun ω => (XState ω, (Xh t.castSucc i ω, ω.2))) = 0 :=
            condEntropy_eq_zero_of_det μ _ _ ⟨f, fun ω _ => hf ω trivial⟩
          have hch2 := condEntropy_pair_eq_add μ XState (Xh t.succ i) (fun ω => (Xh t.castSucc i ω, ω.2))
          have hcomm : condEntropy μ (fun ω => (Xh t.succ i ω, XState ω))
              (fun ω => (Xh t.castSucc i ω, ω.2)) =
              condEntropy μ (fun ω => (XState ω, Xh t.succ i ω))
                (fun ω => (Xh t.castSucc i ω, ω.2)) := by
            have hfun : (fun ω => (XState ω, Xh t.succ i ω)) =
                Equiv.prodComm _ _ ∘ fun ω => (Xh t.succ i ω, XState ω) := rfl
            rw [hfun, condEntropy_comp_equiv_left]
          have hnn := condEntropy_nonneg μ XState (fun ω => (Xh t.succ i ω, (Xh t.castSucc i ω, ω.2)))
          linarith
        have hle_ent := le_trans hdet (condEntropy_le_entropy μ XState _)
        have hc := entropy_le_log2_card μ XState Finset.univ Finset.univ_nonempty
          (fun _ _ => Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
        have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmul : log2 (((2 ^ s * (2 ^ s * (n + 1)) : ℕ) : ℝ)) =
            2 * (s : ℝ) + log2 ((n + 1 : ℕ) : ℝ) := by
          have h1 : ((2 ^ s * (2 ^ s * (n + 1)) : ℕ) : ℝ) =
              (2 : ℝ) ^ s * ((2 : ℝ) ^ s * ((n : ℝ) + 1)) := by push_cast; ring
          have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [h1, h2, log2_mul (ne_of_gt hpos1) (by positivity),
            log2_mul (ne_of_gt hpos1) (ne_of_gt hpos2), log2_pow, log2_two, mul_one]
          ring
        linarith)
    -- Transfer bottom bound from block_fano_sum_lb (Xblk i ↔ blockSlice i and Xh 0 i ↔ otherBlocks i)!
    have hbot := block_fano_sum_lb hk (le_refl n) μR
      (fun ω => (runPasses P ω.1 ω.2 p le_rfl).2.2) hε0 (by linarith) herr
    have hmatch : ∀ i : Fin k,
        condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
          (fun ω => yBlockSlice n n k hk i (runPasses P ω.1 ω.2 p le_rfl).2.2)
          (fun ω => (otherBlocks n k i ω.1, ω.2)) =
        condMutualInfo μ (Xblk i) (Yblk (Fin.last p) i) (fun ω => (Xh 0 i ω, ω.2)) := by
      intro i
      -- Step A: Xh 0 i ↔ otherBlocks i bijectively!
      have hcond_swap : ∀ {α' β' : Type} [Fintype α'] [Fintype β'] [DecidableEq α'] [DecidableEq β']
          (U : ((Fin n → Bool) × Rand) → α') (V : ((Fin n → Bool) × Rand) → β'),
          condMutualInfo μ U V (fun ω => (otherBlocks n k i ω.1, ω.2)) =
            condMutualInfo μ U V (fun ω => (Xh 0 i ω, ω.2)) := by
        intro α' β' _ _ _ _ U V
        have hto : ∃ g1 : ((Fin n → Option Bool) × Rand) → (γ 0 × Rand),
            ∀ ω, (Xh 0 i ω, ω.2) = g1 (otherBlocks n k i ω.1, ω.2) :=
          ⟨fun q => (fun _ u => if h : u.val < n then q.1 ⟨u.val, h⟩ else none, q.2),
            fun ω => Prod.ext (funext fun j => funext fun u => by
              have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
              simp only [Xh, xHist, hj0, xOtherTape, runPasses, initXTape, xBlockOf, otherBlocks]
              by_cases hun : u.val < n
              · simp only [hun, ↓reduceDIte]
                by_cases hbi : blockOf n k u.val = i.val
                · simp only [hbi, ↓reduceIte]
                · have hne : (⟨blockOf n k u.val, blockOf_lt hk hun⟩ : Fin k) ≠ i :=
                    fun h => hbi (congrArg Fin.val h)
                  simp only [hbi, hne, ↓reduceIte]
              · simp only [hun, ↓reduceDIte]
                split_ifs <;> rfl) rfl⟩
        have hfrom : ∃ g2 : (γ 0 × Rand) → ((Fin n → Option Bool) × Rand),
            ∀ ω, (otherBlocks n k i ω.1, ω.2) = g2 (Xh 0 i ω, ω.2) :=
          ⟨fun q => (fun u => q.1 0 ⟨u.val, lt_of_lt_of_le u.isLt P.hlenX⟩, q.2),
            fun ω => Prod.ext (funext fun u => by
              have h00 : (0 : Fin ((0 : Fin (p + 1)).val + 1)).val = 0 := rfl
              simp only [Xh, xHist, h00, xOtherTape, runPasses, initXTape, xBlockOf, otherBlocks,
                u.isLt, ↓reduceDIte]
              by_cases hbi : blockOf n k u.val = i.val
              · simp only [hbi, ↓reduceIte]
              · have hne : (⟨blockOf n k u.val, blockOf_lt hk u.isLt⟩ : Fin k) ≠ i :=
                  fun h => hbi (congrArg Fin.val h)
                simp only [hbi, hne, ↓reduceIte]) rfl⟩
        rcases hto with ⟨g1, hg1⟩; rcases hfrom with ⟨g2, hg2⟩
        have h1 : condEntropy μ U (fun ω => (otherBlocks n k i ω.1, ω.2)) =
            condEntropy μ U (fun ω => (Xh 0 i ω, ω.2)) :=
          le_antisymm
            (condEntropy_le_of_det μ U _ _ ⟨g1, fun ω _ => hg1 ω⟩)
            (condEntropy_le_of_det μ U _ _ ⟨g2, fun ω _ => hg2 ω⟩)
        have h2 : condEntropy μ U (fun ω => (V ω, (otherBlocks n k i ω.1, ω.2))) =
            condEntropy μ U (fun ω => (V ω, (Xh 0 i ω, ω.2))) :=
          le_antisymm
            (condEntropy_le_of_det μ U _ _ ⟨fun q => (q.1, g1 q.2), fun ω _ => Prod.ext rfl (hg1 ω)⟩)
            (condEntropy_le_of_det μ U _ _ ⟨fun q => (q.1, g2 q.2), fun ω _ => Prod.ext rfl (hg2 ω)⟩)
        unfold condMutualInfo; rw [h1, h2]
      rw [hcond_swap]
      -- Step B: blockSlice i ↔ Xblk i bijectively!
      rcases hX_det i with ⟨⟨f1, hf1⟩, ⟨f2, hf2⟩⟩
      rw [condMutualInfo_symm μ (fun ω => blockSlice n k hk i ω.1),
        condMutualInfo_symm μ (Xblk i)]
      exact le_antisymm
        (fact5_det_mutualInfo_le μ _ (Xblk i) _ _ ⟨fun q => f2 q.1, fun ω _ => hf2 ω⟩)
        (fact5_det_mutualInfo_le μ _ (fun ω => blockSlice n k hk i ω.1) _ _
          ⟨fun q => f1 q.1, fun ω _ => hf1 ω⟩)
    have hsum_eq : ∑ i : Fin k,
          condMutualInfo μ (fun ω => blockSlice n k hk i ω.1)
            (fun ω => yBlockSlice n n k hk i (runPasses P ω.1 ω.2 p le_rfl).2.2)
            (fun ω => (otherBlocks n k i ω.1, ω.2)) =
        ∑ i : Fin k,
          condMutualInfo μ (Xblk i) (Yblk (Fin.last p) i) (fun ω => (Xh 0 i ω, ω.2)) :=
      Finset.sum_congr rfl fun i _ => hmatch i
    have htop := htele.2
    have hring : (p : ℝ) * ((maxBlockLen n k : ℝ) +
          (k : ℝ) * (((s : ℝ) + log2 ((n + 1 : ℕ) : ℝ) + 2 * log2 (k : ℝ)) +
            2 * (2 * (s : ℝ) + log2 ((n + 1 : ℕ) : ℝ)))) =
        (p : ℝ) * ((maxBlockLen n k : ℝ) + 5 * (k : ℝ) * (s : ℝ) +
          3 * (k : ℝ) * log2 ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ) * log2 (k : ℝ)) := by ring
    linarith
  refine ⟨hblk_bound, ?_⟩
  -- Unconditional Nat.sqrt optimization with S_eff = max s ⌈log₂(n + 1)⌉ (d = 10 * S_eff)
  set S_eff : ℕ := max s (Nat.clog 2 (n + 1))
  rw [← Nat.cast_max]
  change (n : ℝ) ≤ 81000 * (p : ℝ) ^ 2 * (S_eff : ℝ)
  by_cases hS0 : S_eff = 0
  · have hcl : Nat.clog 2 (n + 1) = 0 := by omega
    have hn1 : n + 1 ≤ 1 := by
      have := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1); rw [hcl] at this; simpa using this
    have hn0 : n = 0 := by omega
    simp only [hn0, Nat.cast_zero]; positivity
  · have hS_pos : 1 ≤ S_eff := Nat.pos_of_ne_zero hS0
    by_cases hbig : n ≤ 10 * S_eff
    · have h1 : (n : ℝ) ≤ 10 * (S_eff : ℝ) := by exact_mod_cast hbig
      have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        nlinarith
      have hS_nn : (0 : ℝ) ≤ (S_eff : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hlt : 10 * S_eff < n := not_le.mp hbig
      set d : ℕ := 10 * S_eff
      have hd_pos : 0 < d := by omega
      have hq_pos : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
      set k : ℕ := Nat.sqrt (n / d)
      have hk_pos : 1 ≤ k := Nat.le_sqrt.mpr (show 1 * 1 ≤ n / d by omega)
      have hk_sq_le : k * k ≤ n / d := Nat.sqrt_le (n / d)
      have hk_sq_gt : n / d < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n / d)
      have h10k_sq : 10 * k * k * S_eff ≤ n := by
        have hmul := Nat.mul_le_mul_right d hk_sq_le
        have hdiv := Nat.div_mul_le_self n d
        have : 10 * k * k * S_eff = k * k * d := by dsimp only [d]; ring
        omega
      have hn_lt_40 : n < 40 * k * k * S_eff := by
        have h1 : (k + 1) * (k + 1) ≤ 4 * k * k := by nlinarith
        have hq_lt : n / d < 4 * k * k := lt_of_lt_of_le hk_sq_gt h1
        have hdiv := Nat.div_add_mod n d
        have hmod := Nat.mod_lt n hd_pos
        have h2 : (n / d + 1) * d ≤ 4 * k * k * d := Nat.mul_le_mul_right d hq_lt
        have h3 : 4 * k * k * d = 40 * k * k * S_eff := by dsimp only [d]; ring
        nlinarith
      have hkn : k ≤ n := by nlinarith
      have hblk := hblk_bound k hk_pos hkn
      have hH : binEntropy ε ≤ 14 / 15 :=
        le_trans (binEntropy_mono_on_Icc hε0 hε1 (by norm_num)) binEntropy_one_third_le
      have hlog_n1 : log2 ((n + 1 : ℕ) : ℝ) ≤ (S_eff : ℝ) := by
        have hpow : (n + 1 : ℕ) ≤ 2 ^ Nat.clog 2 (n + 1) :=
          Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)
        have hpowR : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by exact_mod_cast hpow
        have hl := log2_le_log2 (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hpowR
        rw [log2_pow, log2_two, mul_one] at hl
        have hle : (Nat.clog 2 (n + 1) : ℝ) ≤ (S_eff : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
        linarith
      have hlog_k : log2 (k : ℝ) ≤ (S_eff : ℝ) := by
        have hle : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ n + 1 by omega)
        exact le_trans (log2_le_log2 (Nat.cast_pos.mpr hk_pos) hle) hlog_n1
      have hs_le : (s : ℝ) ≤ (S_eff : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have hmax_le := maxBlockLen_cast_le (n := n) hk_pos
      have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1_le_nk : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_posR).mpr (Nat.cast_le.mpr hkn)
      have h10kS_le : 10 * (k : ℝ) * (S_eff : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_posR]
        have : (10 * (k : ℝ) * (S_eff : ℝ)) * (k : ℝ) = (10 * k * k * S_eff : ℕ) := by push_cast; ring
        rw [this]; exact_mod_cast h10k_sq
      have hrhs_in : (maxBlockLen n k : ℝ) + 5 * (k : ℝ) * (s : ℝ) +
          3 * (k : ℝ) * log2 ((n + 1 : ℕ) : ℝ) + 2 * (k : ℝ) * log2 (k : ℝ) ≤
          3 * ((n : ℝ) / (k : ℝ)) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := le_of_lt hk_posR
        nlinarith
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hcomb : (1 / 15 : ℝ) * (n : ℝ) ≤ (p : ℝ) * (3 * ((n : ℝ) / (k : ℝ))) := by
        have hbot : (1 / 15 : ℝ) * (n : ℝ) ≤ (1 - binEntropy ε) * (n : ℝ) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hrhs_in hp_nn
        linarith
      have hk_le_45p : (k : ℝ) ≤ 45 * (p : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hk_posR)
        have hcancel : (p : ℝ) * (3 * ((n : ℝ) / (k : ℝ))) * (k : ℝ) = 3 * (p : ℝ) * (n : ℝ) := by
          field_simp [ne_of_gt hk_posR]
        rw [hcancel] at hmul
        nlinarith
      have hn_le_40R : (n : ℝ) ≤ 40 * (k : ℝ) ^ 2 * (S_eff : ℝ) := by
        have : (n : ℝ) ≤ ((40 * k * k * S_eff : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hn_lt_40)
        push_cast at this; linarith
      have hk_sq_le_p : (k : ℝ) ^ 2 ≤ 2025 * (p : ℝ) ^ 2 := by nlinarith [le_of_lt hk_posR]
      have hS_nn : (0 : ℝ) ≤ (S_eff : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- **Cold-P2 Counterexample 1 for `[FJM14-P2-E6]` (`fjm14_theorem12_unconditioned_coin_counterexample`):**
a 0-space (`s = 0`) 1-pass randomized `RW/WO` protocol (`IOStreamProto .RW .WO 2 2 2 1 0 Bool`)
that overwrites block `1` (`X^1[1]`) with its fresh uniform random coin `r : Bool`. Without
conditioning on the coin tape `R`, `H[X^1_{-0} | X^0_{-0}] = 1 > 0 = 2 * s`, refuting the
unconditioned `H(X^t_{-i} | X^{≤ t-1}_{-i}) ≤ 2 s` claim in `FJM '14` (`Theorem 12`), whereas
conditioning on `R` restores `H[X^1_{-0} | X^0_{-0}, R] = 0 ≤ 2 * s`. -/
theorem fjm14_theorem12_unconditioned_coin_counterexample :
    ∃ (P : IOStreamProto .RW .WO 2 2 2 1 0 Bool) (μR : FinDist Bool),
      let μ := protoDist 2 μR
      let X0_neg : ((Fin 2 → Bool) × Bool) → (Fin 2 → Option Bool) :=
        fun ω => xOtherTape 2 2 2 (by norm_num) ⟨0, by norm_num⟩ (initXTape ω.1)
      let X1_neg : ((Fin 2 → Bool) × Bool) → (Fin 2 → Option Bool) :=
        fun ω => xOtherTape 2 2 2 (by norm_num) ⟨0, by norm_num⟩ (runPasses P ω.1 ω.2 1 le_rfl).2.1
      condEntropy μ X1_neg X0_neg = 1 ∧ (2 * (0 : ℝ) < condEntropy μ X1_neg X0_neg) ∧
      condEntropy μ X1_neg (fun ω => (X0_neg ω, ω.2)) = 0 := by
  let P : IOStreamProto .RW .WO 2 2 2 1 0 Bool :=
    { hn := by norm_num
      hlenX := le_rfl
      hlenY := le_rfl
      inMode_valid := by decide
      outMode_valid := by decide
      ro_lenX := fun h => by cases h
      wo_lenY := fun _ => rfl
      initMem := ⟨0, by norm_num⟩
      decideMove := fun _ _ _ => true
      transX := fun _ m r _ => (m, some r)
      transY_WO := fun _ m _ => (m, none)
      transY_RW := fun _ m _ _ => (m, none) }
  let μR : FinDist Bool := FinDist.uniform Finset.univ Finset.univ_nonempty
  refine ⟨P, μR, ?_⟩
  dsimp only
  let μ := protoDist 2 μR
  let X0_neg : ((Fin 2 → Bool) × Bool) → (Fin 2 → Option Bool) :=
    fun ω => xOtherTape 2 2 2 (by norm_num) ⟨0, by norm_num⟩ (initXTape ω.1)
  let X1_neg : ((Fin 2 → Bool) × Bool) → (Fin 2 → Option Bool) :=
    fun ω => xOtherTape 2 2 2 (by norm_num) ⟨0, by norm_num⟩ (runPasses P ω.1 ω.2 1 le_rfl).2.1
  -- Direct evaluation: after 1 pass, `(runPasses P x r 1).2.1 1 = some r`,
  -- so `X1_neg ω = fun u => if u = 1 then some ω.2 else none`.
  have hX1_eval : ∀ ω : (Fin 2 → Bool) × Bool,
      X1_neg ω = fun u : Fin 2 => if u = 1 then some ω.2 else none := by
    intro ⟨x, r⟩
    funext u
    fin_cases u <;> cases r <;> rfl
  have hX1_eq_R : condEntropy μ X1_neg X0_neg = condEntropy μ Prod.snd X0_neg := by
    have h1 : condEntropy μ X1_neg X0_neg ≤ condEntropy μ Prod.snd X0_neg := by
      have hch := condEntropy_pair_eq_add μ X1_neg Prod.snd X0_neg
      have hz : condEntropy μ X1_neg (fun ω => (ω.2, X0_neg ω)) = 0 :=
        condEntropy_eq_zero_of_det μ _ _ ⟨fun q u => if u = 1 then some q.1 else none,
          fun ω _ => hX1_eval ω⟩
      have hch2 := condEntropy_pair_eq_add μ Prod.snd X1_neg X0_neg
      have hcomm : condEntropy μ (fun ω => (X1_neg ω, ω.2)) X0_neg =
          condEntropy μ (fun ω => (ω.2, X1_neg ω)) X0_neg := by
        have hfun : (fun ω => (ω.2, X1_neg ω)) = Equiv.prodComm _ _ ∘ fun ω => (X1_neg ω, ω.2) := rfl
        rw [hfun, condEntropy_comp_equiv_left]
      linarith [condEntropy_nonneg μ Prod.snd (fun ω => (X1_neg ω, X0_neg ω))]
    have h2 : condEntropy μ Prod.snd X0_neg ≤ condEntropy μ X1_neg X0_neg := by
      have hch := condEntropy_pair_eq_add μ Prod.snd X1_neg X0_neg
      have hz : condEntropy μ Prod.snd (fun ω => (X1_neg ω, X0_neg ω)) = 0 :=
        condEntropy_eq_zero_of_det μ _ _ ⟨fun q => (q.1 1).getD false, fun ω _ => by
          rw [hX1_eval ω]; simp⟩
      have hch2 := condEntropy_pair_eq_add μ X1_neg Prod.snd X0_neg
      have hcomm : condEntropy μ (fun ω => (ω.2, X1_neg ω)) X0_neg =
          condEntropy μ (fun ω => (X1_neg ω, ω.2)) X0_neg := by
        have hfun : (fun ω => (X1_neg ω, ω.2)) = Equiv.prodComm _ _ ∘ fun ω => (ω.2, X1_neg ω) := rfl
        rw [hfun, condEntropy_comp_equiv_left]
      linarith [condEntropy_nonneg μ X1_neg (fun ω => (ω.2, X0_neg ω))]
    exact le_antisymm h1 h2
  have hind : IsIndep μ Prod.snd X0_neg := by
    -- X0_neg depends only on ω.1, Prod.snd is ω.2, independent under protoDist!
    have hprod := FinDist.prod_isIndep (FinDist.uniform (Finset.univ : Finset (Fin 2 → Bool)) Finset.univ_nonempty) μR
    intro r v
    have hfst : ∀ b : Bool, (μ.map Prod.snd).prob b = μR.prob b := by
      intro b
      have := hprod (fun _ => false) b
      simp only [FinDist.map, μ, protoDist, FinDist.prod]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have h1 : ∀ b' : Bool,
          (∑ x : Fin 2 → Bool, if b' = b then
            (FinDist.uniform Finset.univ Finset.univ_nonempty).prob x * μR.prob b' else 0) =
          if b' = b then μR.prob b' else 0 := fun b' => by
        by_cases hb : b' = b
        · simp only [hb, ↓reduceIte, ← Finset.sum_mul,
            (FinDist.uniform (Finset.univ : Finset (Fin 2 → Bool)) Finset.univ_nonempty).sum_one,
            one_mul]
        · simp [hb]
      simp_rw [h1]; simp
    have hX0_marg : (μ.map X0_neg).prob v =
        ∑ x : Fin 2 → Bool,
          if xOtherTape 2 2 2 (by norm_num) 0 (initXTape x) = v then
            (FinDist.uniform Finset.univ Finset.univ_nonempty).prob x else 0 := by
      simp only [FinDist.map, μ, protoDist, FinDist.prod, X0_neg]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : xOtherTape 2 2 2 (by norm_num) 0 (initXTape x) = v
      · have hx' : xOtherTape 2 2 2 (by norm_num) ⟨0, by norm_num⟩ (initXTape x) = v := hx
        simp only [hx, hx', ↓reduceIte, ← Finset.mul_sum, μR.sum_one, mul_one]
      · simp [hx]
    rw [hfst r, hX0_marg]
    simp only [FinDist.map, μ, protoDist, FinDist.prod, X0_neg]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : xOtherTape 2 2 2 (by norm_num) 0 (initXTape x) = v
    · have hx' : xOtherTape 2 2 2 (by norm_num) ⟨0, by norm_num⟩ (initXTape x) = v := hx
      simp only [hx, hx', ↓reduceIte]
      have hpt : ∀ r' : Bool,
          (if (r', v) = (r, v) then
            (FinDist.uniform Finset.univ Finset.univ_nonempty).prob x * μR.prob r' else 0) =
          if r' = r then
            μR.prob r * (FinDist.uniform Finset.univ Finset.univ_nonempty).prob x else 0 := fun r' => by
        by_cases hr' : r' = r
        · subst hr'; simp [mul_comm]
        · simp [hr']
      simp_rw [hpt]; simp
    · simp only [hx, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun r' _ => by
        simp only [ite_eq_right_iff]
        intro heq
        exact absurd (congrArg Prod.snd heq) hx
  have hH_R : entropy μ Prod.snd = 1 := by
    have hmap : μ.map Prod.snd = μR := by
      ext b
      simp only [FinDist.map, μ, protoDist, FinDist.prod]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have h1 : ∀ b' : Bool,
          (∑ x : Fin 2 → Bool, if b' = b then
            (FinDist.uniform Finset.univ Finset.univ_nonempty).prob x * μR.prob b' else 0) =
          if b' = b then μR.prob b' else 0 := fun b' => by
        by_cases hb : b' = b
        · simp only [hb, ↓reduceIte, ← Finset.sum_mul,
            (FinDist.uniform (Finset.univ : Finset (Fin 2 → Bool)) Finset.univ_nonempty).sum_one,
            one_mul]
        · simp [hb]
      simp_rw [h1]; simp
    unfold entropy; rw [hmap]
    rw [entropyOf_uniform]
    simp [log2_two]
  have hcond_1 : condEntropy μ X1_neg X0_neg = 1 := by
    rw [hX1_eq_R, condEntropy_eq_of_isIndep μ _ _ hind, hH_R]
  have hcond_0 : condEntropy μ X1_neg (fun ω => (X0_neg ω, ω.2)) = 0 :=
    condEntropy_eq_zero_of_det μ _ _ ⟨fun q u => if u = 1 then some q.2 else none,
      fun ω _ => hX1_eval ω⟩
  exact ⟨hcond_1, by linarith, hcond_0⟩

/-- **Cold-P2 Counterexample 2 for `[FJM14-P2-E6]` (`fjm14_theorem12_3ks_telescoping_counterexample`):**
a 2-bit (`s = 2`) 1-pass deterministic `RW/WO` protocol (`IOStreamProto .RW .WO 2 2 2 1 2 Unit`)
that reads `X[0]` into its internal memory, overwrites `X^1[1]` (`X^1_{-0}`!) with `X[0]`, and writes
`X[0]` onto `Y^1[0]`. Consequently:
`I[X_0 : Y^1_0 | X^{≤ 1}_{-0}, R] = 0 < 1 = I[X_0 : Y^1_0 | X^0_{-0}, R]`,
strictly refuting `FJM '14` `Theorem 12`'s silent identification of `X^{≤ p}_{-i}` with `X_{-i}`
and confirming the necessity of the second `Fact 11` step (`3 k s → 5 k s`). -/
theorem fjm14_theorem12_3ks_telescoping_counterexample :
    ∃ (P : IOStreamProto .RW .WO 2 2 2 1 2 Unit) (μR : FinDist Unit),
      let μ := protoDist 2 μR
      let X_0 : ((Fin 2 → Bool) × Unit) → Bool := fun ω => ω.1 0
      let Y_0 : ((Fin 2 → Bool) × Unit) → Option Bool := fun ω => (runPasses P ω.1 ω.2 1 le_rfl).2.2 0
      let Xhist0 : ((Fin 2 → Bool) × Unit) → (Fin 1 → (Fin 2 → Option Bool)) :=
        xHist (k := 2) P (by norm_num) ⟨0, by norm_num⟩ 0 (Nat.zero_le 1)
      let Xhist1 : ((Fin 2 → Bool) × Unit) → (Fin 2 → (Fin 2 → Option Bool)) :=
        xHist (k := 2) P (by norm_num) ⟨0, by norm_num⟩ 1 le_rfl
      condMutualInfo μ X_0 Y_0 (fun ω => (Xhist1 ω, ω.2)) = 0 ∧
      condMutualInfo μ X_0 Y_0 (fun ω => (Xhist0 ω, ω.2)) = 1 ∧
      condMutualInfo μ X_0 Y_0 (fun ω => (Xhist1 ω, ω.2)) <
        condMutualInfo μ X_0 Y_0 (fun ω => (Xhist0 ω, ω.2)) := by
  let P : IOStreamProto .RW .WO 2 2 2 1 2 Unit :=
    { hn := by norm_num
      hlenX := le_rfl
      hlenY := le_rfl
      inMode_valid := by decide
      outMode_valid := by decide
      ro_lenX := fun h => by cases h
      wo_lenY := fun _ => rfl
      initMem := ⟨0, by norm_num⟩
      decideMove := fun _ _ _ => true
      transX := fun _ m _ sym =>
        if m.val = 0 then
          (if sym = some true then ⟨3, by norm_num⟩ else ⟨2, by norm_num⟩, sym)
        else (m, some (m.val = 3))
      transY_WO := fun _ m _ => (m, some (m.val = 3))
      transY_RW := fun _ m _ _ => (m, none) }
  let μR : FinDist Unit := FinDist.uniform Finset.univ Finset.univ_nonempty
  refine ⟨P, μR, ?_⟩
  dsimp only
  let μ := protoDist 2 μR
  let X_0 : ((Fin 2 → Bool) × Unit) → Bool := fun ω => ω.1 0
  let Y_0 : ((Fin 2 → Bool) × Unit) → Option Bool := fun ω => (runPasses P ω.1 ω.2 1 le_rfl).2.2 0
  let Xhist0 : ((Fin 2 → Bool) × Unit) → (Fin 1 → (Fin 2 → Option Bool)) :=
    xHist (k := 2) P (by norm_num) ⟨0, by norm_num⟩ 0 (Nat.zero_le 1)
  let Xhist1 : ((Fin 2 → Bool) × Unit) → (Fin 2 → (Fin 2 → Option Bool)) :=
    xHist (k := 2) P (by norm_num) ⟨0, by norm_num⟩ 1 le_rfl
  -- Direct finite evaluation on all 4 inputs x : Fin 2 → Bool!
  have heval : ∀ ω : (Fin 2 → Bool) × Unit,
      Y_0 ω = some (ω.1 0) ∧ Xhist1 ω 1 1 = some (ω.1 0) := by
    intro ⟨x, r⟩
    cases r
    have hx : x = fun i : Fin 2 => if i = 0 then x 0 else x 1 := by
      funext i; fin_cases i <;> rfl
    rw [hx]
    cases x 0 <;> cases x 1 <;> exact ⟨rfl, rfl⟩
  -- Part 1: X_0 is determined by Xhist1 (via cell 1 of pass 1), so I[X_0 : Y_0 | Xhist1, R] = 0!
  have hI1 : condMutualInfo μ X_0 Y_0 (fun ω => (Xhist1 ω, ω.2)) = 0 := by
    have hH0 : condEntropy μ X_0 (fun ω => (Xhist1 ω, ω.2)) = 0 :=
      condEntropy_eq_zero_of_det μ _ _ ⟨fun q => (q.1 1 1).getD false, fun ω _ => by
        dsimp only; rw [(heval ω).2]; rfl⟩
    exact le_antisymm
      (le_trans (condMutualInfo_le_condEntropy_left μ X_0 Y_0 _) (le_of_eq hH0))
      (condMutualInfo_nonneg _ _ _ _)
  -- Part 2: H[X_0 | Y_0, Xhist0, R] = 0 and H[X_0 | Xhist0, R] = 1, so I[X_0 : Y_0 | Xhist0, R] = 1!
  have hHY : condEntropy μ X_0 (fun ω => (Y_0 ω, (Xhist0 ω, ω.2))) = 0 :=
    condEntropy_eq_zero_of_det μ _ _ ⟨fun q => q.1.getD false, fun ω _ => by
      dsimp only; rw [(heval ω).1]; rfl⟩
  have hH_blk := protoDist_blockSlice_condEntropy (n := 2) (k := 2) (by norm_num) μR ⟨0, by norm_num⟩
  have hbl0 : blockLen 2 2 0 = 1 := by decide
  have hH_X0 : condEntropy μ X_0 (fun ω => (Xhist0 ω, ω.2)) = 1 := by
    have h1 : condEntropy μ X_0 (fun ω => (Xhist0 ω, ω.2)) =
        condEntropy μ (fun ω => blockSlice 2 2 (by norm_num) ⟨0, by norm_num⟩ ω.1)
          (fun ω => (otherBlocks 2 2 ⟨0, by norm_num⟩ ω.1, ω.2)) := by
      have hswap_cond : condEntropy μ X_0 (fun ω => (Xhist0 ω, ω.2)) =
          condEntropy μ X_0 (fun ω => (otherBlocks 2 2 ⟨0, by norm_num⟩ ω.1, ω.2)) :=
        le_antisymm
          (condEntropy_le_of_det μ X_0 _ _ ⟨fun q => (q.1 0, q.2), fun ω _ => by
            refine Prod.ext (funext fun u => ?_) rfl
            fin_cases u <;> rfl⟩)
          (condEntropy_le_of_det μ X_0 _ _ ⟨fun q => (fun _ => q.1, q.2), fun ω _ => by
            refine Prod.ext (funext fun j => funext fun u => ?_) rfl
            fin_cases j; fin_cases u <;> rfl⟩)
      rw [hswap_cond]
      let eB : Bool ≃ (Fin (blockLen 2 2 0) → Bool) :=
        { toFun := fun b _ => b
          invFun := fun f => f ⟨0, by rw [hbl0]; norm_num⟩
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun j => by
            have hj : j = ⟨0, by rw [hbl0]; norm_num⟩ := by ext; have := j.isLt; omega
            rw [hj] }
      have hfun : (fun ω : (Fin 2 → Bool) × Unit =>
            blockSlice 2 2 (by norm_num) ⟨0, by norm_num⟩ ω.1) = eB ∘ X_0 := by
        funext ω j
        have hlt : j.val < blockLen 2 2 0 := j.isLt
        have hj : j.val = 0 := by omega
        show ω.1 ⟨blockStart 2 2 0 + j.val, _⟩ = ω.1 0
        exact congrArg ω.1 (Fin.ext (by simp [blockStart, hj]))
      rw [hfun, condEntropy_comp_equiv_left]
    rw [h1, hH_blk, hbl0]
    norm_num
  have hI0 : condMutualInfo μ X_0 Y_0 (fun ω => (Xhist0 ω, ω.2)) = 1 := by
    unfold condMutualInfo; rw [hH_X0, hHY]; ring
  exact ⟨hI1, hI0, by linarith⟩

end PNP.FJM14RwWoSpacePassLBTheorem
