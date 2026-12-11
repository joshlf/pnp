/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.C20SmallClauseAndGreedyElimCore
import PNP.AKS87ExpanderWalkHittingCore
import PNP.AKS87ExpanderChernoffCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Depth Monotone `AC⁰` Upper Bounds for Promise Majority (`Cook '20`, §5 Core)

This module formalizes the foundational monotone low-depth circuit upper-bound machinery of Joshua
Cook, *Size Bounds on Low Depth Circuits for Promise Majority*, **FSTTCS 2020**, LIPIcs Vol. 182,
pp. 19:1–19:14 (`https://doi.org/10.4230/LIPIcs.FSTTCS.2020.19`), together with the machine-checked
repair of `[Cook20-E6]` (companion module `C20PromiseMajorityDivideAndExpanderUBCore` builds
`Lemma 23`, `Theorem 6`, `[Cook20-E7]`, and cross-model compilers on top of this core):

1. **Layered Monotone Circuits & Alternation-Collapsing Composition (`Section 1`):**
   - Defines multi-output layered alternating monotone circuits `LayeredMonoChain` and
     single-output circuits `LayeredMono n d topIsAnd`, proving monotonicity, De Morgan duality
     `LayeredMonoChain.dual`, and exact-depth seam-collapsing composition `composeChain`.
2. **Repaired `[Cook20-E6]` Algebraic & Hockey-Stick Bounds (`Section 2`):**
   - Refutes `1 - 1 / k ≥ e^{-4/(3k)}` at `k = 2`, proves `(1 - 1 / k)^k ≥ 1 / 4` directly for
     all `k ≥ 2`, establishes `3 n e^{-n} < 2^{-n}` (`n ≥ 12`, refuted at `n = 11`), and proves
     the binomial hockey-stick identity.
3. **Ajtai Probabilistic Depth-3 Bounds (`Section 3`, `Theorem 20` & `Corollary 21`):**
   - Proves a finite counting lemma `prob_ajtai_depth3_of_map` for `AND-OR-AND` circuits over an
     arbitrary amplification map `amp : BoolVec n → BoolVec M`, yielding `Theorem 20` and
     `Corollary 21` (`O(n²)` when `γ = O(ln ln n / ln n)`).
4. **Wrap-Padding, Expander Amplification (`Lemma 22`), & Depth-4 `Theorem 5` (`Section 4`):**
   - Proves wrap-padding density bounds (`wrapEquiv_density_le`), the `cubeExpander` depth-2
     amplifier (`expander_amp_depth2_theorem`), `Lemma 22` at depth `3`, and `Theorem 5`
     (`exact depth 4`, `O(n²)` gates for constant-promise majority).
-/

set_option autoImplicit false

namespace PNP.C20PromiseMajorityLowDepthUBCore

open scoped BigOperators
open PNP.C20SmallClauseAndGreedyElimCore

/-! ## Section 1: Layered Alternating Monotone Circuits & Seam-Collapsing Composition -/

section LayeredCircuits

/-- A single layer of unbounded-fan-in monotone gates over `inWidth` input wires. Each entry
specifies the fan-in wire list of one gate in the layer. -/
abbrev MonoLayer (inWidth : ℕ) : Type := List (List (Fin inWidth))

/-- Sum of fan-ins across all gates in a `MonoLayer`. -/
def MonoLayer.wireCount {w : ℕ} (L : MonoLayer w) : ℕ :=
  (L.map List.length).sum

/-- Evaluate a single gate of polarity `isAnd` (`true` = `AND`, `false` = `OR`) over `vals`. -/
def evalMonoGateList {w : ℕ} (isAnd : Bool) (vals : Fin w → Bool) (gs : List (Fin w)) : Bool :=
  if isAnd then gs.all (fun u => vals u) else gs.any (fun u => vals u)

/-- Evaluating a concatenated gate list distributes over `&&` (`isAnd = true`) or `||` (`false`). -/
theorem evalMonoGateList_flatMap {w m : ℕ} (isAnd : Bool) (vals : Fin w → Bool)
    (sub : Fin m → List (Fin w)) (outer : List (Fin m)) :
    evalMonoGateList isAnd vals (outer.flatMap sub) =
      evalMonoGateList isAnd (fun j => evalMonoGateList isAnd vals (sub j)) outer := by
  cases isAnd
  · simp only [evalMonoGateList, Bool.false_eq_true, ↓reduceIte, List.any_flatMap]
  · simp only [evalMonoGateList, ↓reduceIte, List.all_flatMap]

/-- Evaluate `L : MonoLayer w` of polarity `isAnd` on wire vector `vals`. -/
def MonoLayer.eval {w : ℕ} (isAnd : Bool) (L : MonoLayer w) (vals : Fin w → Bool) :
    Fin L.length → Bool :=
  fun i => evalMonoGateList isAnd vals (L[i.val])

/-- Monotonicity of single-gate list evaluation. -/
theorem evalMonoGateList_monotone {w : ℕ} (isAnd : Bool) {u v : Fin w → Bool}
    (huv : ∀ i : Fin w, u i = true → v i = true) (gs : List (Fin w)) :
    evalMonoGateList isAnd u gs = true → evalMonoGateList isAnd v gs = true := by
  cases isAnd
  · simp only [evalMonoGateList, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
    rintro ⟨i, hi, hui⟩
    exact ⟨i, hi, huv i hui⟩
  · simp only [evalMonoGateList, ↓reduceIte, List.all_eq_true]
    intro h i hi
    exact huv i (h i hi)

/-- Multi-output layered alternating monotone circuit over `n` Boolean inputs, of alternating
depth `d`, top-layer polarity `topIsAnd` (`true` = `AND`, `false` = `OR`), producing `outW`
output wires. -/
inductive LayeredMonoChain : ℕ → ℕ → Bool → ℕ → Type where
  -- Depth-`0` base layer exposing the `n` input wires directly.
  | base (n : ℕ) (topIsAnd : Bool) : LayeredMonoChain n 0 topIsAnd n
  -- Append a top layer of polarity `pol` over the `w` outputs of a depth-`d` subchain of
  -- opposite polarity `!pol`.
  | step {n d w : ℕ} {pol : Bool} (sub : LayeredMonoChain n d (!pol) w) (layer : MonoLayer w) :
      LayeredMonoChain n (d + 1) pol layer.length

/-- Polarity of the bottom-most gate layer (`depth 1`) in a depth-`d` chain with top polarity
`topPol`. -/
def chainBottomPol (d : ℕ) (topPol : Bool) : Bool :=
  if d % 2 == 1 then topPol else !topPol

/-- `chainBottomPol` shifts by negation when incrementing depth by `1`. -/
theorem chainBottomPol_succ (d : ℕ) (pol : Bool) :
    chainBottomPol (d + 1) pol = chainBottomPol d (!pol) := by
  unfold chainBottomPol
  by_cases h : d % 2 = 1
  · have h1 : (d + 1) % 2 ≠ 1 := by omega
    simp [h, h1]
  · have h1 : (d + 1) % 2 = 1 := by omega
    have h0 : ¬(d % 2 == 1) := by simp [h]
    simp [h1, h0]

/-- Total internal gate count across all layers `1..d` of a `LayeredMonoChain`. -/
def LayeredMonoChain.gateCount : {n d : ℕ} → {pol : Bool} → {w : ℕ} →
    LayeredMonoChain n d pol w → ℕ
  | _, 0, _, _, .base _ _ => 0
  | _, _ + 1, _, _, .step sub layer => sub.gateCount + layer.length

/-- Any positive-depth `LayeredMonoChain` produces at most `gateCount` output wires. -/
theorem LayeredMonoChain.outWidth_le_gateCount :
    ∀ {n d : ℕ} {pol : Bool} {w : ℕ} (C : LayeredMonoChain n (d + 1) pol w),
      w ≤ C.gateCount
  | _, _, _, _, .step _ layer => Nat.le_add_left layer.length _

/-- Total incoming wire-edge count across all layers `1..d` of a `LayeredMonoChain`. -/
def LayeredMonoChain.wireCount : {n d : ℕ} → {pol : Bool} → {w : ℕ} →
    LayeredMonoChain n d pol w → ℕ
  | _, 0, _, _, .base _ _ => 0
  | _, _ + 1, _, _, .step sub layer => sub.wireCount + layer.wireCount

/-- Evaluate every output wire of `C : LayeredMonoChain n d pol w` on `x : BoolVec n`. -/
def LayeredMonoChain.eval : {n d : ℕ} → {pol : Bool} → {w : ℕ} →
    LayeredMonoChain n d pol w → BoolVec n → Fin w → Bool
  | _, 0, _, _, .base _ _ => fun x i => x i
  | _, _ + 1, pol, _, .step sub layer => fun x i =>
      evalMonoGateList pol (sub.eval x) (layer[i.val])

/-- Every `LayeredMonoChain` is monotone in its input bits. -/
theorem LayeredMonoChain.monotone :
    ∀ {n d : ℕ} {pol : Bool} {w : ℕ} (C : LayeredMonoChain n d pol w)
      {x y : BoolVec n}, (∀ i : Fin n, x i = true → y i = true) →
      ∀ j : Fin w, C.eval x j = true → C.eval y j = true
  | _, 0, _, _, .base _ _, _, _, hxy, j, h => hxy j h
  | _, _ + 1, pol, _, .step sub layer, _, _, hxy, j, h =>
      evalMonoGateList_monotone pol
        (fun i hi => LayeredMonoChain.monotone sub hxy i hi)
        (layer[j.val]) h

/-- De Morgan dual of a `LayeredMonoChain`: flips gate polarities at every layer while preserving
gate counts and wire counts. -/
def LayeredMonoChain.dual : {n d : ℕ} → {pol : Bool} → {w : ℕ} →
    LayeredMonoChain n d pol w → LayeredMonoChain n d (!pol) w
  | n, 0, pol, _, .base _ _ => .base n (!pol)
  | _, _ + 1, false, _, .step sub layer => .step sub.dual layer
  | _, _ + 1, true, _, .step sub layer => .step sub.dual layer

/-- Dualization preserves total gate count. -/
theorem LayeredMonoChain.dual_gateCount :
    ∀ {n d : ℕ} {pol : Bool} {w : ℕ} (C : LayeredMonoChain n d pol w),
      C.dual.gateCount = C.gateCount
  | _, 0, _, _, .base _ _ => rfl
  | _, _ + 1, false, _, .step sub _ => by simp [LayeredMonoChain.dual, LayeredMonoChain.gateCount, sub.dual_gateCount]
  | _, _ + 1, true, _, .step sub _ => by simp [LayeredMonoChain.dual, LayeredMonoChain.gateCount, sub.dual_gateCount]

private theorem evalMonoGateList_not_eq {w : ℕ} (isAnd : Bool) (vals : Fin w → Bool)
    (gs : List (Fin w)) :
    evalMonoGateList (!isAnd) (fun i => !(vals i)) gs = !(evalMonoGateList isAnd vals gs) := by
  cases isAnd
  · simp only [evalMonoGateList, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    induction gs with
    | nil => rfl
    | cons a rest ih => simp [List.all_cons, List.any_cons, ih]
  · simp only [evalMonoGateList, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    induction gs with
    | nil => rfl
    | cons a rest ih => simp [List.all_cons, List.any_cons, ih]

/-- Evaluating `C.dual` on complemented input `!x` equals negating `C.eval x`. -/
theorem LayeredMonoChain.dual_eval :
    ∀ {n d : ℕ} {pol : Bool} {w : ℕ} (C : LayeredMonoChain n d pol w)
      (x : BoolVec n) (j : Fin w),
      C.dual.eval (fun i => !(x i)) j = !(C.eval x j)
  | _, 0, _, _, .base _ _, _, _ => rfl
  | _, _ + 1, false, _, .step sub layer, x, j => by
      simp only [LayeredMonoChain.dual, LayeredMonoChain.eval]
      have hs : sub.dual.eval (fun i => !(x i)) = fun i => !(sub.eval x i) :=
        funext (fun i => sub.dual_eval x i)
      rw [hs]
      exact evalMonoGateList_not_eq false (sub.eval x) (layer[j.val])
  | _, _ + 1, true, _, .step sub layer, x, j => by
      simp only [LayeredMonoChain.dual, LayeredMonoChain.eval]
      have hs : sub.dual.eval (fun i => !(x i)) = fun i => !(sub.eval x i) :=
        funext (fun i => sub.dual_eval x i)
      rw [hs]
      exact evalMonoGateList_not_eq true (sub.eval x) (layer[j.val])

/-- Merge two adjacent layers of identical polarity `pol`: `outer` (`MonoLayer inner.length`)
over `inner` (`MonoLayer w`), producing `outer.length` gates directly over `Fin w`. -/
def mergeMonoLayers {w : ℕ} (inner : MonoLayer w) (outer : MonoLayer inner.length) :
    MonoLayer w :=
  outer.map (fun g => g.flatMap (fun j => inner[j.val]))

/-- `mergeMonoLayers` preserves the number of output gates. -/
@[simp] theorem mergeMonoLayers_length {w : ℕ} (inner : MonoLayer w)
    (outer : MonoLayer inner.length) :
    (mergeMonoLayers inner outer).length = outer.length := by
  simp [mergeMonoLayers]

/-- `mergeMonoLayers` evaluates identically to composing `outer` over `inner` at polarity `pol`. -/
theorem mergeMonoLayers_eval {w : ℕ} (pol : Bool) (vals : Fin w → Bool)
    (inner : MonoLayer w) (outer : MonoLayer inner.length) (i : Fin outer.length) :
    let L := mergeMonoLayers inner outer
    evalMonoGateList pol vals (L[i.val]'(by simp [L])) =
      evalMonoGateList pol (fun j : Fin inner.length => evalMonoGateList pol vals (inner[j.val]))
        (outer[i.val]) := by
  intro L
  have hget : L[i.val]'(by simp [L]) = (outer[i.val]).flatMap (fun j => inner[j.val]) := by
    simp [L, mergeMonoLayers]
  rw [hget]
  exact evalMonoGateList_flatMap pol vals (fun j => inner[j.val]) (outer[i.val])

/-- Auxiliary output width accessor for recursive `composeChain`. -/
def chainOutW {n d : ℕ} {pol : Bool} {w : ℕ} (_ : LayeredMonoChain n d pol w) : ℕ := w

/-- **Seam-Collapsing Composition (`composeChain`):** Given an outer chain of depth `d_out + 1`
(`m` inputs) whose bottom layer polarity matches the top polarity `pol_in` of an inner chain of
depth `d_in + 1` (`n` inputs, `m` outputs), substitutes the inner chain into the bottom layer of
the outer chain and merges the matching-polarity seam, yielding exact depth `d_in + d_out + 1`. -/
def composeChain :
    {n m d_out d_in : ℕ} → {topOut pol_in : Bool} → {w_out : ℕ} →
    (outer : LayeredMonoChain m (d_out + 1) topOut w_out) →
    (inner : LayeredMonoChain n (d_in + 1) pol_in m) →
    (hmatch : chainBottomPol (d_out + 1) topOut = pol_in) →
    Σ w' : ℕ, { res : LayeredMonoChain n (d_in + d_out + 1) topOut w' //
      w' = w_out ∧
      res.gateCount ≤ inner.gateCount + outer.gateCount ∧
      ∀ (x : BoolVec n) (i : Fin w_out) (hi : i.val < w'),
        res.eval x ⟨i.val, hi⟩ = outer.eval (inner.eval x) i }
  | _, _, 0, _, topOut, pol_in, _, outer, inner, hmatch => by
    cases outer with
    | step subOut layerOut =>
      cases subOut with
      | base =>
        cases inner with
        | step subIn layerIn =>
          have hpol : topOut = pol_in := by simpa [chainBottomPol] using hmatch
          subst hpol
          refine ⟨(mergeMonoLayers layerIn layerOut).length,
            ⟨.step subIn (mergeMonoLayers layerIn layerOut), ?_, ?_, ?_⟩⟩
          · exact mergeMonoLayers_length layerIn layerOut
          · simp only [LayeredMonoChain.gateCount, mergeMonoLayers_length]
            omega
          · intro x i _
            exact mergeMonoLayers_eval topOut (subIn.eval x) layerIn layerOut i
  | _, _, d' + 1, _, topOut, pol_in, _, .step (w := wSub) subOut layerOut, inner, hmatch => by
    have hmatch' : chainBottomPol (d' + 1) (!topOut) = pol_in := by
      simpa [chainBottomPol_succ] using hmatch
    obtain ⟨w', res, hw', hgc, hev⟩ := composeChain subOut inner hmatch'
    let layerOut' : MonoLayer w' :=
      layerOut.map (List.map fun j : Fin wSub => ⟨j.val, hw'.symm ▸ j.isLt⟩)
    refine ⟨layerOut'.length, ⟨.step res layerOut', ?_, ?_, ?_⟩⟩
    · simp [layerOut']
    · simp only [LayeredMonoChain.gateCount, layerOut', List.length_map]
      omega
    · intro x i _
      change evalMonoGateList topOut (res.eval x) (layerOut'[i.val]'(by simp [layerOut'])) =
        evalMonoGateList topOut (subOut.eval (inner.eval x)) (layerOut[i.val])
      dsimp only [layerOut']
      rw [List.getElem_map]
      cases topOut
      · simp only [evalMonoGateList, Bool.false_eq_true, ↓reduceIte, List.any_map]
        apply congrArg (fun p => (layerOut[i.val]).any p)
        funext j
        exact hev x j (hw'.symm ▸ j.isLt)
      · simp only [evalMonoGateList, ↓reduceIte, List.all_map]
        apply congrArg (fun p => (layerOut[i.val]).all p)
        funext j
        exact hev x j (hw'.symm ▸ j.isLt)

/-- Single-output layered alternating monotone circuit over `n` variables of depth `d` and
top polarity `topIsAnd`. -/
structure LayeredMono (n d : ℕ) (topIsAnd : Bool) where
  -- Number of wires in the top-most layer.
  outWidth : ℕ
  -- Alternating layered chain over `n` inputs.
  chain : LayeredMonoChain n d topIsAnd outWidth
  -- Selected output wire in `Fin outWidth`.
  outWire : Fin outWidth

/-- Evaluate a `LayeredMono` circuit on `x : BoolVec n`. -/
def LayeredMono.eval {n d : ℕ} {topIsAnd : Bool} (C : LayeredMono n d topIsAnd)
    (x : BoolVec n) : Bool :=
  C.chain.eval x C.outWire

/-- Total gate count of a `LayeredMono` circuit. -/
def LayeredMono.gateCount {n d : ℕ} {topIsAnd : Bool} (C : LayeredMono n d topIsAnd) : ℕ :=
  C.chain.gateCount

/-- Total wire count of a `LayeredMono` circuit. -/
def LayeredMono.wireCount {n d : ℕ} {topIsAnd : Bool} (C : LayeredMono n d topIsAnd) : ℕ :=
  C.chain.wireCount

/-- Monotonicity of `LayeredMono`. -/
theorem LayeredMono.monotone {n d : ℕ} {topIsAnd : Bool} (C : LayeredMono n d topIsAnd)
    {x y : BoolVec n} (hxy : ∀ i : Fin n, x i = true → y i = true) :
    C.eval x = true → C.eval y = true :=
  C.chain.monotone hxy C.outWire

/-- Compose a single-output outer `LayeredMono m (d_out + 1) topOut` over a multi-output inner
`LayeredMonoChain n (d_in + 1) pol_in m` with matching seam polarity (`depth = d_in + d_out + 1`). -/
def LayeredMono.compose {n m d_out d_in : ℕ} {topOut pol_in : Bool}
    (outer : LayeredMono m (d_out + 1) topOut)
    (inner : LayeredMonoChain n (d_in + 1) pol_in m)
    (hmatch : chainBottomPol (d_out + 1) topOut = pol_in) :
    { C : LayeredMono n (d_in + d_out + 1) topOut //
      C.gateCount ≤ inner.gateCount + outer.gateCount ∧
      ∀ x : BoolVec n, C.eval x = outer.eval (inner.eval x) } :=
  let ⟨w', res, hw', hgc, hev⟩ := composeChain outer.chain inner hmatch
  ⟨{ outWidth := w', chain := res, outWire := ⟨outer.outWire.val, hw'.symm ▸ outer.outWire.isLt⟩ },
   ⟨hgc, fun x => hev x outer.outWire (hw'.symm ▸ outer.outWire.isLt)⟩⟩

end LayeredCircuits

/-! ## Section 2: Repaired `[Cook20-E6]` Algebraic & Hockey-Stick Bounds -/

section AlgebraicE6

/-- **`[Cook20-E6]` Counterexample (`k = 2`):**
Refutes the published `Lemma 25` claim `1 - 1 / k ≥ exp(-4 / (3 k))` at `k = 2`, because
`1 - 1/2 = 1/2 < 0.5134... < exp(-2/3)` (since `exp(2) < 2.72^2 < 8`). -/
theorem e6_lemma25_exponential_refutation :
    ¬ ((1 : ℝ) - 1 / (2 : ℝ) ≥ Real.exp (-(4 : ℝ) / (3 * 2))) := by
  intro h
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 8 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith only [he1, hpos]
  have he23_pos : 0 < Real.exp ((2 : ℝ) / 3) := Real.exp_pos _
  have he23_cubed : (Real.exp ((2 : ℝ) / 3)) ^ 3 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt_two : Real.exp ((2 : ℝ) / 3) < 2 := by
    by_contra hge
    push Not at hge
    have hc : (2 : ℝ) ^ 3 ≤ (Real.exp ((2 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    rw [he23_cubed] at hc
    linarith only [he2, hc]
  have hneg : Real.exp (-(4 : ℝ) / (3 * 2)) = (Real.exp ((2 : ℝ) / 3))⁻¹ := by
    rw [show -(4 : ℝ) / (3 * 2) = -((2 : ℝ) / 3) by ring, Real.exp_neg]
  have hhalf_lt : (1 / 2 : ℝ) < (Real.exp ((2 : ℝ) / 3))⁻¹ := by
    rw [one_div]
    exact (inv_strictAnti₀ he23_pos) hlt_two
  linarith only [h, hneg, hhalf_lt]

/-- **`[Cook20-E6]` Direct Repair (`(1 - 1 / k)^k ≥ 1 / 4` for all `k ≥ 2`):**
Bypasses `exp(-4/(3k))` entirely with an elementary bound valid for all `k ≥ 2`:
exact calculation at `k = 2, 3`, and `(k / (k - 1))^k ≤ exp(k / (k - 1)) ≤ exp(4 / 3) < 4`
for `k ≥ 4`. -/
theorem e6_one_sub_inv_pow_ge_quarter {k : ℕ} (hk : 2 ≤ k) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ k := by
  by_cases hk2 : k = 2
  · subst hk2; norm_num
  · by_cases hk3 : k = 3
    · subst hk3; norm_num
    · have hk4 : 4 ≤ k := by omega
      have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hsub_pos : (0 : ℝ) < 1 - 1 / (k : ℝ) := by
        rw [sub_pos, div_lt_one (by linarith only [hk_r])]
        linarith only [hk_r]
      have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk_r]
      have hinv_eq : (1 - 1 / (k : ℝ))⁻¹ = 1 + 1 / ((k : ℝ) - 1) := by
        have hk_ne : (k : ℝ) ≠ 0 := by linarith only [hk_r]
        field_simp [hk_ne, hkm1_pos.ne']
        ring
      have hle_exp1 : (1 - 1 / (k : ℝ))⁻¹ ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
        rw [hinv_eq]
        simpa [add_comm] using Real.add_one_le_exp (1 / ((k : ℝ) - 1))
      have hpow_exp : ((1 - 1 / (k : ℝ))⁻¹) ^ k ≤ Real.exp ((k : ℝ) / ((k : ℝ) - 1)) := by
        calc ((1 - 1 / (k : ℝ))⁻¹) ^ k
            ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ k := pow_le_pow_left₀ (by positivity) hle_exp1 k
          _ = Real.exp ((k : ℝ) * (1 / ((k : ℝ) - 1))) := (Real.exp_nat_mul _ k).symm
          _ = Real.exp ((k : ℝ) / ((k : ℝ) - 1)) := by ring_nf
      have hfrac_le : (k : ℝ) / ((k : ℝ) - 1) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ hkm1_pos (by norm_num)]
        linarith only [hk_r]
      have hexp43_lt : Real.exp ((4 : ℝ) / 3) < 4 := by
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he4 : Real.exp 4 < 64 := by
          have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [h4]
          have hpos : 0 < Real.exp 1 := Real.exp_pos 1
          have hsq : (Real.exp 1) ^ 2 < 2.72 ^ 2 := pow_lt_pow_left₀ he1 hpos.le (by norm_num)
          have hq : ((Real.exp 1) ^ 2) ^ 2 < (2.72 ^ 2) ^ 2 :=
            pow_lt_pow_left₀ hsq (by positivity) (by norm_num)
          calc (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
            _ < (2.72 ^ 2) ^ 2 := hq
            _ < 64 := by norm_num
        have he43_cube : (Real.exp ((4 : ℝ) / 3)) ^ 3 = Real.exp 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        by_contra hge
        push Not at hge
        have hc : (4 : ℝ) ^ 3 ≤ (Real.exp ((4 : ℝ) / 3)) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hge 3
        rw [he43_cube] at hc
        linarith only [he4, hc]
      have hpow_le4 : ((1 - 1 / (k : ℝ))⁻¹) ^ k ≤ 4 :=
        hpow_exp.trans ((Real.exp_le_exp.mpr hfrac_le).trans hexp43_lt.le)
      have hinv_pow : ((1 - 1 / (k : ℝ)) ^ k)⁻¹ ≤ 4 := by
        simpa [inv_pow] using hpow_le4
      have hpow_pos : 0 < (1 - 1 / (k : ℝ)) ^ k := pow_pos hsub_pos k
      rw [one_div, inv_le_iff_one_le_mul₀ (by norm_num : (0 : ℝ) < 4)]
      have hm := mul_le_mul_of_nonneg_left hinv_pow hpow_pos.le
      rw [mul_inv_cancel₀ hpow_pos.ne'] at hm
      linarith only [hm]

/-- **`[Cook20-E6]` Exact Threshold Crossing (`n = 12`):**
For every `n ≥ 12`, `3 n e^{-n} < 2^{-n}` (equivalently `3 n (2 / e)^n < 1`). -/
theorem e6_three_mul_exp_neg_lt_two_neg {n : ℕ} (hn : 12 ≤ n) :
    3 * (n : ℝ) * Real.exp (-(n : ℝ)) < (2 : ℝ) ^ (-(n : ℤ)) := by
  have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_pos : 0 < Real.exp 1 := by linarith only [he_gt]
  have hmain : ∀ m : ℕ, 12 ≤ m → 3 * (m : ℝ) * (2 / Real.exp 1) ^ m < 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hnum : (3 * 12 : ℝ) * (2 : ℝ) ^ 12 < (2.718 : ℝ) ^ 12 := by norm_num
      have hpow : (2.718 : ℝ) ^ 12 < (Real.exp 1) ^ 12 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
      have hexp_pos : 0 < (Real.exp 1) ^ 12 := pow_pos he_pos 12
      rw [div_pow, show (3 : ℝ) * (12 : ℕ) * ((2 : ℝ) ^ 12 / (Real.exp 1) ^ 12) =
          ((3 * 12 : ℝ) * (2 : ℝ) ^ 12) / (Real.exp 1) ^ 12 by ring, div_lt_one hexp_pos]
      exact hnum.trans hpow
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk_r : (12 : ℝ) ≤ k := by exact_mod_cast hk
      have hstep_fac : ((k + 1 : ℕ) : ℝ) / (k : ℝ) * (2 / Real.exp 1) < 1 := by
        have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 13 / 12 := by
          push_cast
          rw [div_le_div_iff₀ hk_pos (by norm_num)]
          linarith only [hk_r]
        have h2 : 2 / Real.exp 1 < 2 / 2.718 :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) he_gt
        have hmul : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (2 / Real.exp 1) < (13 / 12) * (2 / 2.718) :=
          (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_lt
            (mul_lt_mul_of_pos_left h2 (by positivity))
        linarith only [hmul, (by norm_num : (13 / 12 : ℝ) * (2 / 2.718) < 1)]
      have hprev_nonneg : 0 ≤ 3 * (k : ℝ) * (2 / Real.exp 1) ^ k := by positivity
      have hrew : 3 * ((k + 1 : ℕ) : ℝ) * (2 / Real.exp 1) ^ (k + 1) =
          (3 * (k : ℝ) * (2 / Real.exp 1) ^ k) *
            (((k + 1 : ℕ) : ℝ) / (k : ℝ) * (2 / Real.exp 1)) := by
        rw [pow_succ']
        field_simp [hk_pos.ne']
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left hstep_fac.le hprev_nonneg).trans_lt (by linarith only [ih])
  have h1 := hmain n hn
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hexp_eq : Real.exp (-(n : ℝ)) = ((Real.exp 1)⁻¹) ^ n := by
    conv_lhs => rw [Real.exp_neg, ← mul_one (n : ℝ), Real.exp_nat_mul, ← inv_pow]
  have hzpow_eq : (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hexp_eq, hzpow_eq, inv_eq_one_div ((2 : ℝ) ^ n), lt_div_iff₀ h2pow_pos]
  have hr : 3 * (n : ℝ) * (Real.exp 1)⁻¹ ^ n * (2 : ℝ) ^ n = 3 * (n : ℝ) * (2 / Real.exp 1) ^ n := by
    rw [inv_pow, div_pow]; ring
  exact hr ▸ h1

/-- **`[Cook20-E6]` Threshold Refutation at `n = 11`:**
Proves `3 * 11 * e^{-11} < 2^{-11}` is strictly false (`n = 12` is minimal). -/
theorem e6_three_mul_exp_neg_refutation_at_11 :
    ¬ (3 * (11 : ℝ) * Real.exp (-(11 : ℝ)) < (2 : ℝ) ^ (-(11 : ℤ))) := by
  intro h
  have he_lt : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow : (Real.exp 1) ^ 11 < (2.719 : ℝ) ^ 11 :=
    pow_lt_pow_left₀ he_lt he_pos.le (by decide)
  have hnum : (2.719 : ℝ) ^ 11 < 3 * 11 * (2 : ℝ) ^ 11 := by norm_num
  have hexp_eq : Real.exp (-(11 : ℝ)) = ((Real.exp 1) ^ 11)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  have hzpow_eq : (2 : ℝ) ^ (-(11 : ℤ)) = ((2 : ℝ) ^ 11)⁻¹ := by norm_num
  rw [hexp_eq, hzpow_eq] at h
  have h11 : (Real.exp 1) ^ 11 < 3 * 11 * (2 : ℝ) ^ 11 := hpow.trans hnum
  have hcross := mul_lt_mul_of_pos_right h (by positivity : 0 < (Real.exp 1) ^ 11 * (2 : ℝ) ^ 11)
  have hlhs : 3 * (11 : ℝ) * ((Real.exp 1) ^ 11)⁻¹ * ((Real.exp 1) ^ 11 * (2 : ℝ) ^ 11) =
      3 * 11 * (2 : ℝ) ^ 11 := by
    field_simp [(pow_pos he_pos 11).ne']
  have hrhs : ((2 : ℝ) ^ 11)⁻¹ * ((Real.exp 1) ^ 11 * (2 : ℝ) ^ 11) = (Real.exp 1) ^ 11 := by
    field_simp
  rw [hlhs, hrhs] at hcross
  linarith only [h11, hcross]

/-- **Hockey-Stick Identity (`∑_{i=0}^k C(n + i, i) = C(n + k + 1, k)`):**
Used in Ajtai's `Theorem 20` upper bound analysis over promise slices. -/
theorem hockey_stick_sum_eq (n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (n + i).choose i = (n + k + 1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc n k 1]
    exact (Nat.choose_succ_succ (n + k + 1) k).symm

end AlgebraicE6

/-! ## Section 3: Ajtai Probabilistic Depth-3 Bounds (`Theorem 20` & `Corollary 21`) -/

section AjtaiProbabilistic

/-- Explicit `AND-OR-AND` (`topIsAnd = true`, depth `3`) template parameterized by fan-in table
`c : Fin T → Fin S → Fin W → Fin M` over `M` input wires. -/
def ajtaiTemplate {M T S W : ℕ} (c : Fin T → Fin S → Fin W → Fin M) :
    LayeredMono M 3 true :=
  let layer1 : MonoLayer M :=
    (List.finRange (T * S)).map fun k =>
      (List.finRange W).map fun r =>
        c ⟨k.val / S, by
            exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm T S))⟩
          ⟨k.val % S, by
            have hk := k.isLt
            exact Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hk))⟩ r
  let layer2 : MonoLayer layer1.length :=
    (List.finRange T).map fun i =>
      (List.finRange S).map fun j =>
        ⟨i.val * S + j.val, by
          simp only [layer1, List.length_map, List.length_finRange]
          have hi := i.isLt; have hj := j.isLt
          nlinarith only [hi, hj]⟩
  let layer3 : MonoLayer layer2.length :=
    [(List.finRange T).map fun i =>
      ⟨i.val, by simp only [layer2, List.length_map, List.length_finRange]; exact i.isLt⟩]
  { outWidth := layer3.length
    chain := .step (.step (.step (.base M false) layer1) layer2) layer3
    outWire := ⟨0, by simp [layer3]⟩ }

/-- Exact gate count of `ajtaiTemplate c`: `1 + T + T * S`. -/
theorem ajtaiTemplate_gateCount {M T S W : ℕ} (c : Fin T → Fin S → Fin W → Fin M) :
    (ajtaiTemplate c).gateCount = 1 + T + T * S := by
  simp only [ajtaiTemplate, LayeredMono.gateCount, LayeredMonoChain.gateCount,
    List.length_map, List.length_finRange, List.length_singleton]
  omega

/-- Exact wire count of `ajtaiTemplate c`: `T + T * S + T * S * W`. -/
theorem ajtaiTemplate_wireCount {M T S W : ℕ} (c : Fin T → Fin S → Fin W → Fin M) :
    (ajtaiTemplate c).wireCount = T + T * S + T * S * W := by
  simp only [ajtaiTemplate, LayeredMono.wireCount, LayeredMonoChain.wireCount, MonoLayer.wireCount,
    List.map_map, List.map_singleton, List.sum_singleton, List.length_map, List.length_finRange]
  have h1 : (List.finRange (T * S)).map (fun (_ : Fin (T * S)) => W) =
      List.replicate (T * S) W := by
    apply List.ext_getElem <;> simp
  have h2 : (List.finRange T).map (fun (_ : Fin T) => S) = List.replicate T S := by
    apply List.ext_getElem <;> simp
  simp only [Function.comp_def, List.length_map, List.length_finRange, h1, h2, List.sum_replicate,
    smul_eq_mul]
  omega

/-- Exact Boolean characterization of `(ajtaiTemplate c).eval z = true`. -/
theorem ajtaiTemplate_eval_eq_true {M T S W : ℕ} (hS : 0 < S)
    (c : Fin T → Fin S → Fin W → Fin M) (z : BoolVec M) :
    (ajtaiTemplate c).eval z = true ↔
      ∀ i : Fin T, ∃ j : Fin S, ∀ r : Fin W, z (c i j r) = true := by
  simp only [ajtaiTemplate, LayeredMono.eval, LayeredMonoChain.eval,
    evalMonoGateList, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    List.getElem_singleton, List.all_map, List.all_eq_true, List.mem_finRange,
    Function.comp_def, true_implies, List.getElem_map, List.getElem_finRange]
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · have hi := h i
    rw [List.any_map, List.any_eq_true] at hi
    rcases hi with ⟨j, _, hj⟩
    dsimp only [Function.comp_def, Fin.val_cast] at hj
    rw [List.all_eq_true] at hj
    refine ⟨j, fun r => ?_⟩
    have hr := hj r (List.mem_finRange r)
    have hdiv : (i.val * S + j.val) / S = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * S + j.val) % S = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have h1 : (⟨((i.val * S + j.val) / S), by
        have := i.isLt; have := j.isLt
        exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by nlinarith) (Nat.mul_comm T S))⟩ :
        Fin T) = i := Fin.ext hdiv
    have h2 : (⟨(i.val * S + j.val) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext hmod
    simpa only [Fin.cast_mk, h1, h2] using hr
  · rcases h i with ⟨j, hj⟩
    rw [List.any_map, List.any_eq_true]
    refine ⟨j, List.mem_finRange j, ?_⟩
    dsimp only [Function.comp_def, Fin.val_cast]
    rw [List.all_eq_true]
    intro r _
    have hdiv : (i.val * S + j.val) / S = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hS, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * S + j.val) % S = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have h1 : (⟨((i.val * S + j.val) / S), by
        have := i.isLt; have := j.isLt
        exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by nlinarith) (Nat.mul_comm T S))⟩ :
        Fin T) = i := Fin.ext hdiv
    have h2 : (⟨(i.val * S + j.val) % S, Nat.mod_lt _ hS⟩ : Fin S) = j := Fin.ext hmod
    simpa only [Fin.cast_mk, h1, h2] using hj r

private theorem sum_pi_prod_fin {α : Type*} [Fintype α] (k : ℕ) (f : α → ℝ) :
    ∑ c : Fin k → α, (∏ i : Fin k, f (c i)) = (∑ a : α, f a) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      { toFun := fun c => (c 0, fun i => c i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun c => by funext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun p => by ext <;> rfl }
    rw [Fintype.sum_equiv e _ (fun p => f p.1 * ∏ i : Fin k, f (p.2 i))]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ih]
      rw [← Finset.sum_mul, pow_succ']
    · intro c
      exact Fin.prod_univ_succ (fun i => f (c i))

private theorem sum_pi_single_coord {α : Type*} [Fintype α] {k : ℕ} (j : Fin k) (f : α → ℝ) :
    ∑ c : Fin k → α, f (c j) = (Fintype.card α : ℝ) ^ (k - 1) * ∑ a : α, f a := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ k' =>
    let e : (Fin (k' + 1) → α) ≃ α × (Fin k' → α) :=
      (Fin.insertNthEquiv (fun _ : Fin (k' + 1) => α) j).symm
    rw [Fintype.sum_equiv e _ (fun p => f p.1)]
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.succ_sub_one]
      rw [← Finset.mul_sum]
    · intro c
      simp [e, Fin.insertNthEquiv]

private theorem sum_pi_forall_ind {α : Type*} [Fintype α] (k : ℕ) (P : α → Prop)
    [DecidablePred P] :
    ∑ c : Fin k → α, (if (∀ i : Fin k, P (c i)) then (1 : ℝ) else 0) =
      (∑ a : α, if P a then (1 : ℝ) else 0) ^ k := by
  have heq : ∀ c : Fin k → α,
      (if (∀ i : Fin k, P (c i)) then (1 : ℝ) else 0) =
        ∏ i : Fin k, (if P (c i) then (1 : ℝ) else 0) := by
    intro c
    by_cases h : ∀ i : Fin k, P (c i)
    · have hp : (∏ i : Fin k, (if P (c i) then (1 : ℝ) else 0)) = 1 :=
        Finset.prod_eq_one (fun i _ => by simp [h i])
      have hi : (if (∀ i : Fin k, P (c i)) then (1 : ℝ) else 0) = 1 := by
        split_ifs
        rfl
      rw [hi, hp]
    · push Not at h
      rcases h with ⟨i₀, hi₀⟩
      have hp : (∏ i : Fin k, (if P (c i) then (1 : ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      have hi : (if (∀ i : Fin k, P (c i)) then (1 : ℝ) else 0) = 0 := by
        split_ifs with ha
        · exact False.elim (hi₀ (ha i₀))
        · rfl
      rw [hi, hp]
  simp_rw [heq]
  exact sum_pi_prod_fin k (fun a => if P a then (1 : ℝ) else 0)

private theorem sum_pi_exists_ind_le {α : Type*} [Fintype α] (k : ℕ) (P : α → Prop)
    [DecidablePred P] :
    ∑ c : Fin k → α, (if (∃ i : Fin k, P (c i)) then (1 : ℝ) else 0) ≤
      (k : ℝ) * (Fintype.card α : ℝ) ^ (k - 1) * ∑ a : α, if P a then (1 : ℝ) else 0 := by
  have hpt : ∀ c : Fin k → α,
      (if (∃ i : Fin k, P (c i)) then (1 : ℝ) else 0) ≤
        ∑ i : Fin k, if P (c i) then (1 : ℝ) else 0 := by
    intro c
    by_cases h : ∃ i : Fin k, P (c i)
    · rcases h with ⟨i₀, hi₀⟩
      simp only [show ∃ i : Fin k, P (c i) from ⟨i₀, hi₀⟩, ↓reduceIte]
      have hle := Finset.single_le_sum
        (fun i _ => by split_ifs <;> norm_num : ∀ i ∈ Finset.univ, 0 ≤ if P (c i) then (1 : ℝ) else 0)
        (Finset.mem_univ i₀)
      simpa [hi₀] using hle
    · simp only [h, ↓reduceIte]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  calc ∑ c : Fin k → α, (if (∃ i : Fin k, P (c i)) then (1 : ℝ) else 0)
      ≤ ∑ c : Fin k → α, ∑ i : Fin k, (if P (c i) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun c _ => hpt c)
    _ = ∑ i : Fin k, ∑ c : Fin k → α, (if P (c i) then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ _i : Fin k, (Fintype.card α : ℝ) ^ (k - 1) * ∑ a : α, (if P a then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun i _ =>
          sum_pi_single_coord i (fun a => if P a then (1 : ℝ) else 0))
    _ = (k : ℝ) * (Fintype.card α : ℝ) ^ (k - 1) * ∑ a : α, if P a then (1 : ℝ) else 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Finite counting existence lemma for Ajtai's `AND-OR-AND` depth-3 architecture over any map
`amp : BoolVec n → BoolVec M`: whenever `γ`-promise holds on `amp` and the probabilistic union
bound sum is `< 1`, there exists `C : LayeredMono M 3 true` with `1 + T + T * S` gates deciding
`MajZero` vs `MajOne` through `amp`. -/
theorem prob_ajtai_depth3_of_map {n M T S W : ℕ} (hM : 0 < M) (hT : 0 < T) (hS : 0 < S)
    {eps γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (amp : BoolVec n → BoolVec M)
    (h0 : ∀ x : BoolVec n, MajZero n eps x → (hamWeight (amp x) : ℝ) ≤ γ * (M : ℝ))
    (h1 : ∀ x : BoolVec n, MajOne n eps x → ((M - hamWeight (amp x) : ℕ) : ℝ) ≤ γ * (M : ℝ))
    (hub : (2 : ℝ) ^ n * ((S : ℝ) * γ ^ W) ^ T +
      (2 : ℝ) ^ n * (T : ℝ) * (1 - (1 - γ) ^ W) ^ S < 1) :
    ∃ C : LayeredMono M 3 true, C.gateCount = 1 + T + T * S ∧
      C.wireCount = T + T * S + T * S * W ∧
      (∀ x : BoolVec n, MajZero n eps x → C.eval (amp x) = false) ∧
      (∀ x : BoolVec n, MajOne n eps x → C.eval (amp x) = true) := by
  classical
  let L1 := Fin W → Fin M
  let L2 := Fin S → L1
  let Ω := Fin T → L2
  let dL1 : L1 := fun _ => ⟨0, hM⟩
  let dL2 : L2 := fun _ => dL1
  let dΩ : Ω := fun _ => dL2
  have _ : Nonempty L1 := ⟨dL1⟩
  have _ : Nonempty L2 := ⟨dL2⟩
  have _ : Nonempty Ω := ⟨dΩ⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have h1m_nn : 0 ≤ 1 - (1 - γ) ^ W := sub_nonneg.mpr (pow_le_one₀ h1γ_nn (sub_le_self 1 hγ0))
  have hcardL1 : (Fintype.card L1 : ℝ) = (M : ℝ) ^ W := by
    simp [L1]
  have hcardL2 : (Fintype.card L2 : ℝ) = ((M : ℝ) ^ W) ^ S := by
    simp [L2, hcardL1]
  have hcardΩ : (Fintype.card Ω : ℝ) = (((M : ℝ) ^ W) ^ S) ^ T := by
    simp [Ω, hcardL2]
  let fail (x : BoolVec n) (c : Ω) : Prop :=
    (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true) ∨
    (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false)
  have hcount_x0 : ∀ x : BoolVec n, MajZero n eps x →
      ∑ c : Ω, (if (ajtaiTemplate c).eval (amp x) = true then (1 : ℝ) else 0) ≤
        ((S : ℝ) * γ ^ W) ^ T * (Fintype.card Ω : ℝ) := by
    intro x hx
    have heq : ∀ c : Ω, ((ajtaiTemplate c).eval (amp x) = true) ↔
        ∀ i : Fin T, ∃ j : Fin S, ∀ r : Fin W, amp x (c i j r) = true :=
      fun c => ajtaiTemplate_eval_eq_true hS c (amp x)
    simp_rw [heq]
    rw [sum_pi_forall_ind T (fun l2 : L2 => ∃ j : Fin S, ∀ r : Fin W, amp x (l2 j r) = true)]
    have hL2 := sum_pi_exists_ind_le S (fun l1 : L1 => ∀ r : Fin W, amp x (l1 r) = true)
    have hL1 : ∑ l1 : L1, (if (∀ r : Fin W, amp x (l1 r) = true) then (1 : ℝ) else 0) =
        (hamWeight (amp x) : ℝ) ^ W := by
      rw [sum_pi_forall_ind W (fun m : Fin M => amp x m = true)]
      congr 1
      unfold hamWeight
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases hm : amp x m = true <;> simp [hm]
    have hw_le : (hamWeight (amp x) : ℝ) ^ W ≤ γ ^ W * (M : ℝ) ^ W := by
      calc (hamWeight (amp x) : ℝ) ^ W
          ≤ (γ * (M : ℝ)) ^ W := pow_le_pow_left₀ (Nat.cast_nonneg _) (h0 x hx) W
        _ = γ ^ W * (M : ℝ) ^ W := mul_pow _ _ _
    have hS_step : (∑ l2 : L2, if (∃ j : Fin S, ∀ r : Fin W, amp x (l2 j r) = true) then (1 : ℝ)
        else 0) ≤ ((S : ℝ) * γ ^ W) * (Fintype.card L2 : ℝ) := by
      calc ∑ l2 : L2, (if (∃ j : Fin S, ∀ r : Fin W, amp x (l2 j r) = true) then (1 : ℝ) else 0)
          ≤ (S : ℝ) * (Fintype.card L1 : ℝ) ^ (S - 1) * (hamWeight (amp x) : ℝ) ^ W := by
            rw [← hL1]; exact hL2
        _ ≤ (S : ℝ) * ((M : ℝ) ^ W) ^ (S - 1) * (γ ^ W * (M : ℝ) ^ W) := by
            rw [hcardL1]
            exact mul_le_mul_of_nonneg_left hw_le (by positivity)
        _ = ((S : ℝ) * γ ^ W) * (((M : ℝ) ^ W) ^ (S - 1) * (M : ℝ) ^ W) := by ring
        _ = ((S : ℝ) * γ ^ W) * (Fintype.card L2 : ℝ) := by
            rw [hcardL2, ← pow_succ, Nat.sub_add_cancel hS]
    calc (∑ l2 : L2, if (∃ j : Fin S, ∀ r : Fin W, amp x (l2 j r) = true) then (1 : ℝ) else 0) ^ T
        ≤ (((S : ℝ) * γ ^ W) * (Fintype.card L2 : ℝ)) ^ T :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS_step T
      _ = ((S : ℝ) * γ ^ W) ^ T * (Fintype.card Ω : ℝ) := by
          rw [mul_pow, hcardΩ, hcardL2]
  have hcount_x1 : ∀ x : BoolVec n, MajOne n eps x →
      ∑ c : Ω, (if (ajtaiTemplate c).eval (amp x) = false then (1 : ℝ) else 0) ≤
        (T : ℝ) * (1 - (1 - γ) ^ W) ^ S * (Fintype.card Ω : ℝ) := by
    intro x hx
    have heq : ∀ c : Ω, ((ajtaiTemplate c).eval (amp x) = false) ↔
        ∃ i : Fin T, ∀ j : Fin S, ¬ (∀ r : Fin W, amp x (c i j r) = true) := by
      intro c
      have ht := ajtaiTemplate_eval_eq_true hS c (amp x)
      rw [← Bool.not_eq_true]
      simp only [ht, not_forall, not_exists]
    simp_rw [heq]
    have hT_le := sum_pi_exists_ind_le T (fun l2 : L2 => ∀ j : Fin S,
      ¬ (∀ r : Fin W, amp x (l2 j r) = true))
    have hL2_eq := sum_pi_forall_ind S (fun l1 : L1 => ¬ (∀ r : Fin W, amp x (l1 r) = true))
    have hL1_pos : (1 - γ) ^ W * (M : ℝ) ^ W ≤
        ∑ l1 : L1, (if (∀ r : Fin W, amp x (l1 r) = true) then (1 : ℝ) else 0) := by
      rw [sum_pi_forall_ind W (fun m : Fin M => amp x m = true)]
      have hcard_one : ((1 - γ) * (M : ℝ)) ≤ (hamWeight (amp x) : ℝ) := by
        have hle := h1 x hx
        have hwm : hamWeight (amp x) ≤ M := hamWeight_le (amp x)
        have hcast : ((M - hamWeight (amp x) : ℕ) : ℝ) = (M : ℝ) - (hamWeight (amp x) : ℝ) :=
          Nat.cast_sub hwm
        linarith only [hle, hcast]
      have hsum_eq : (∑ m : Fin M, if amp x m = true then (1 : ℝ) else 0) =
          (hamWeight (amp x) : ℝ) := by
        unfold hamWeight
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl (fun m _ => by by_cases hm : amp x m = true <;> simp [hm])
      rw [hsum_eq, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg h1γ_nn hM_pos.le) hcard_one W
    have hL1_neg : ∑ l1 : L1, (if ¬ (∀ r : Fin W, amp x (l1 r) = true) then (1 : ℝ) else 0) ≤
        (1 - (1 - γ) ^ W) * (M : ℝ) ^ W := by
      have hadd : (∑ l1 : L1, if ¬ (∀ r : Fin W, amp x (l1 r) = true) then (1 : ℝ) else 0) +
          (∑ l1 : L1, if (∀ r : Fin W, amp x (l1 r) = true) then (1 : ℝ) else 0) =
          (Fintype.card L1 : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have he : ∀ l1 : L1, (if ¬ (∀ r : Fin W, amp x (l1 r) = true) then (1 : ℝ) else 0) +
            (if (∀ r : Fin W, amp x (l1 r) = true) then (1 : ℝ) else 0) = 1 := fun l1 => by
          by_cases h : ∀ r : Fin W, amp x (l1 r) = true <;> simp [h]
        simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hcardL1] at hadd
      linarith only [hadd, hL1_pos]
    have hL2_le : ∑ l2 : L2, (if ∀ j : Fin S, ¬ (∀ r : Fin W, amp x (l2 j r) = true) then (1 : ℝ)
        else 0) ≤ (1 - (1 - γ) ^ W) ^ S * (Fintype.card L2 : ℝ) := by
      rw [hL2_eq]
      calc (∑ l1 : L1, if ¬ (∀ r : Fin W, amp x (l1 r) = true) then (1 : ℝ) else 0) ^ S
          ≤ ((1 - (1 - γ) ^ W) * (M : ℝ) ^ W) ^ S :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hL1_neg S
        _ = (1 - (1 - γ) ^ W) ^ S * (Fintype.card L2 : ℝ) := by rw [mul_pow, hcardL2]
    calc ∑ c : Ω, (if (∃ i : Fin T, ∀ j : Fin S, ¬ (∀ r : Fin W, amp x (c i j r) = true))
          then (1 : ℝ) else 0)
        ≤ (T : ℝ) * (Fintype.card L2 : ℝ) ^ (T - 1) *
            ∑ l2 : L2, (if ∀ j : Fin S, ¬ (∀ r : Fin W, amp x (l2 j r) = true) then (1 : ℝ) else 0) :=
          hT_le
      _ ≤ (T : ℝ) * (Fintype.card L2 : ℝ) ^ (T - 1) *
            ((1 - (1 - γ) ^ W) ^ S * (Fintype.card L2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hL2_le (by positivity)
      _ = (T : ℝ) * (1 - (1 - γ) ^ W) ^ S * (Fintype.card Ω : ℝ) := by
          have hmul : (Fintype.card L2 : ℝ) ^ (T - 1) * (Fintype.card L2 : ℝ) =
              (Fintype.card Ω : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hT, hcardΩ, hcardL2]
          calc (T : ℝ) * (Fintype.card L2 : ℝ) ^ (T - 1) *
                ((1 - (1 - γ) ^ W) ^ S * (Fintype.card L2 : ℝ))
              = (T : ℝ) * (1 - (1 - γ) ^ W) ^ S *
                  ((Fintype.card L2 : ℝ) ^ (T - 1) * (Fintype.card L2 : ℝ)) := by ring
            _ = (T : ℝ) * (1 - (1 - γ) ^ W) ^ S * (Fintype.card Ω : ℝ) := by rw [hmul]
  have hsum_fail : ∑ c : Ω, (if (∃ x : BoolVec n, fail x c) then (1 : ℝ) else 0) <
      (Fintype.card Ω : ℝ) := by
    have hpt : ∀ c : Ω, (if (∃ x : BoolVec n, fail x c) then (1 : ℝ) else 0) ≤
        ∑ x : BoolVec n, ((if (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true) then (1 : ℝ)
          else 0) + (if (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false) then (1 : ℝ)
          else 0)) := by
      intro c
      by_cases h : ∃ x : BoolVec n, fail x c
      · rcases h with ⟨x₀, hx₀⟩
        simp only [show ∃ x : BoolVec n, fail x c from ⟨x₀, hx₀⟩, ↓reduceIte]
        have hle := Finset.single_le_sum
          (fun x _ => by split_ifs <;> norm_num : ∀ x ∈ (Finset.univ : Finset (BoolVec n)),
            0 ≤ (if (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true) then (1 : ℝ) else 0) +
              (if (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false) then (1 : ℝ) else 0))
          (Finset.mem_univ x₀)
        rcases hx₀ with ⟨hx0a, hx0b⟩ | ⟨hx1a, hx1b⟩
        · have h1 : 1 ≤ (if (MajZero n eps x₀ ∧ (ajtaiTemplate c).eval (amp x₀) = true) then (1 : ℝ)
              else 0) + (if (MajOne n eps x₀ ∧ (ajtaiTemplate c).eval (amp x₀) = false) then (1 : ℝ)
              else 0) := by
            simp only [hx0a, hx0b, and_self, ↓reduceIte]; split_ifs <;> norm_num
          exact h1.trans hle
        · have h1 : 1 ≤ (if (MajZero n eps x₀ ∧ (ajtaiTemplate c).eval (amp x₀) = true) then (1 : ℝ)
              else 0) + (if (MajOne n eps x₀ ∧ (ajtaiTemplate c).eval (amp x₀) = false) then (1 : ℝ)
              else 0) := by
            simp only [hx1a, hx1b, and_self, ↓reduceIte]; split_ifs <;> norm_num
          exact h1.trans hle
      · simp only [h, ↓reduceIte]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hcardBool : (Fintype.card (BoolVec n) : ℝ) = (2 : ℝ) ^ n := by
      simp [BoolVec]
    have hΩ_pos : 0 < (Fintype.card Ω : ℝ) := by
      rw [hcardΩ]; positivity
    have hsplit : ∑ x : BoolVec n, ∑ c : Ω,
        ((if (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true) then (1 : ℝ) else 0) +
         (if (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false) then (1 : ℝ) else 0)) ≤
        ((2 : ℝ) ^ n * ((S : ℝ) * γ ^ W) ^ T +
          (2 : ℝ) ^ n * (T : ℝ) * (1 - (1 - γ) ^ W) ^ S) * (Fintype.card Ω : ℝ) := by
      have hterm : ∀ x : BoolVec n,
          ∑ c : Ω,
            ((if (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true) then (1 : ℝ) else 0) +
             (if (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false) then (1 : ℝ) else 0)) ≤
            (((S : ℝ) * γ ^ W) ^ T + (T : ℝ) * (1 - (1 - γ) ^ W) ^ S) * (Fintype.card Ω : ℝ) := by
        intro x
        rw [Finset.sum_add_distrib]
        have ha : ∑ c : Ω, (if (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true)
            then (1 : ℝ) else 0) ≤ ((S : ℝ) * γ ^ W) ^ T * (Fintype.card Ω : ℝ) := by
          by_cases hx : MajZero n eps x
          · simpa [hx] using hcount_x0 x hx
          · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
            exact mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0 _)) _)
              hΩ_pos.le
        have hb : ∑ c : Ω, (if (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false)
            then (1 : ℝ) else 0) ≤ (T : ℝ) * (1 - (1 - γ) ^ W) ^ S * (Fintype.card Ω : ℝ) := by
          by_cases hx : MajOne n eps x
          · simpa [hx] using hcount_x1 x hx
          · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1m_nn _)) hΩ_pos.le
        linarith only [ha, hb]
      calc ∑ x : BoolVec n, ∑ c : Ω,
              ((if (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true) then (1 : ℝ) else 0) +
               (if (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false) then (1 : ℝ) else 0))
          ≤ ∑ _x : BoolVec n,
              (((S : ℝ) * γ ^ W) ^ T + (T : ℝ) * (1 - (1 - γ) ^ W) ^ S) * (Fintype.card Ω : ℝ) :=
            Finset.sum_le_sum (fun x _ => hterm x)
        _ = (2 : ℝ) ^ n *
              ((((S : ℝ) * γ ^ W) ^ T + (T : ℝ) * (1 - (1 - γ) ^ W) ^ S) * (Fintype.card Ω : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardBool]
        _ = ((2 : ℝ) ^ n * ((S : ℝ) * γ ^ W) ^ T +
              (2 : ℝ) ^ n * (T : ℝ) * (1 - (1 - γ) ^ W) ^ S) * (Fintype.card Ω : ℝ) := by ring
    calc ∑ c : Ω, (if (∃ x : BoolVec n, fail x c) then (1 : ℝ) else 0)
        ≤ ∑ c : Ω, ∑ x : BoolVec n,
            ((if (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true) then (1 : ℝ) else 0) +
             (if (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false) then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun c _ => hpt c)
      _ = ∑ x : BoolVec n, ∑ c : Ω,
            ((if (MajZero n eps x ∧ (ajtaiTemplate c).eval (amp x) = true) then (1 : ℝ) else 0) +
             (if (MajOne n eps x ∧ (ajtaiTemplate c).eval (amp x) = false) then (1 : ℝ) else 0)) :=
          Finset.sum_comm
      _ ≤ ((2 : ℝ) ^ n * ((S : ℝ) * γ ^ W) ^ T +
            (2 : ℝ) ^ n * (T : ℝ) * (1 - (1 - γ) ^ W) ^ S) * (Fintype.card Ω : ℝ) := hsplit
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hub hΩ_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  have hsum_lt : ∑ c ∈ (Finset.univ : Finset Ω), (if (∃ x : BoolVec n, fail x c) then (1 : ℝ) else 0) <
      ∑ _c ∈ (Finset.univ : Finset Ω), (1 : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_fail
  obtain ⟨c, _, hc_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hno_fail : ¬ (∃ x : BoolVec n, fail x c) := by
    intro hf
    simp [hf] at hc_lt
  refine ⟨ajtaiTemplate c, ajtaiTemplate_gateCount c, ajtaiTemplate_wireCount c, ?_, ?_⟩
  · intro x hx
    by_contra hnt
    have ht : (ajtaiTemplate c).eval (amp x) = true := Bool.eq_true_of_not_eq_false hnt
    exact hno_fail ⟨x, Or.inl ⟨hx, ht⟩⟩
  · intro x hx
    by_contra hnt
    have hf : (ajtaiTemplate c).eval (amp x) = false := Bool.eq_false_of_not_eq_true hnt
    exact hno_fail ⟨x, Or.inr ⟨hx, hf⟩⟩

/-- Canonical parameter calibration `(T, S, W)` for `prob_ajtai_depth3_of_map` valid for every
`n ≥ 1` and every `γ ∈ (0, 1/2)`. -/
theorem ajtai_depth3_params_valid {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2) :
    let W := Nat.ceil (Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ))
    let S := Nat.ceil (4 * (n : ℝ) / (1 - γ) ^ W)
    let T := 2 * n
    1 ≤ W ∧ 1 ≤ S ∧ 1 ≤ T ∧
    (W : ℝ) < Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ) + 1 ∧
    (S : ℝ) < 4 * (n : ℝ) / (1 - γ) ^ W + 1 ∧
    (2 : ℝ) ^ n * ((S : ℝ) * γ ^ W) ^ T +
      (2 : ℝ) ^ n * (T : ℝ) * (1 - (1 - γ) ^ W) ^ S < 1 := by
  intro W S T
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1γ_pos : 0 < 1 - γ := by linarith only [hγ_half]
  have hratio_gt1 : 1 < (1 - γ) / γ := by
    rw [one_lt_div hγ0]; linarith only [hγ_half]
  have hlog_ratio_pos : 0 < Real.log ((1 - γ) / γ) := Real.log_pos hratio_gt1
  have h100n_gt1 : 1 < 100 * (n : ℝ) := by linarith only [hn_r]
  have hlog100_pos : 0 < Real.log (100 * (n : ℝ)) := Real.log_pos h100n_gt1
  have hargW_pos : 0 < Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ) :=
    div_pos hlog100_pos hlog_ratio_pos
  have hW_ge1 : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ) ≤ 0 := by
      have := Nat.le_ceil (Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ))
      change _ ≤ (W : ℝ) at this
      rw [h0] at this
      exact_mod_cast this
    linarith only [hargW_pos, hle])
  have hS_pos_arg : 0 < 4 * (n : ℝ) / (1 - γ) ^ W := by positivity
  have hS_ge1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : 4 * (n : ℝ) / (1 - γ) ^ W ≤ 0 := by
      have := Nat.le_ceil (4 * (n : ℝ) / (1 - γ) ^ W)
      change _ ≤ (S : ℝ) at this
      rw [h0] at this
      exact_mod_cast this
    linarith only [hS_pos_arg, hle])
  have hW_ub : (W : ℝ) < Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ) + 1 :=
    Nat.ceil_lt_add_one hargW_pos.le
  have hS_ub : (S : ℝ) < 4 * (n : ℝ) / (1 - γ) ^ W + 1 :=
    Nat.ceil_lt_add_one hS_pos_arg.le
  have hW_lb : Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ) ≤ (W : ℝ) := Nat.le_ceil _
  have hpow_ratio : 100 * (n : ℝ) ≤ ((1 - γ) / γ) ^ W := by
    have hmul := mul_le_mul_of_nonneg_right hW_lb hlog_ratio_pos.le
    rw [div_mul_cancel₀ _ hlog_ratio_pos.ne'] at hmul
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by linarith only [h100n_gt1]), Real.exp_nat_mul,
      Real.exp_log (by positivity)] at hexp
    exact hexp
  have hinv_ratio : (γ / (1 - γ)) ^ W ≤ 1 / (100 * (n : ℝ)) := by
    have heq : (γ / (1 - γ)) ^ W = (((1 - γ) / γ) ^ W)⁻¹ := by
      rw [div_pow, div_pow, inv_div]
    rw [heq, one_div]
    exact inv_anti₀ (by linarith only [h100n_gt1]) hpow_ratio
  have hSγ_ub : (S : ℝ) * γ ^ W ≤ 29 / 100 := by
    have h1 : (S : ℝ) * γ ^ W ≤ (4 * (n : ℝ) / (1 - γ) ^ W + 1) * γ ^ W :=
      mul_le_mul_of_nonneg_right hS_ub.le (by positivity)
    have h2 : (4 * (n : ℝ) / (1 - γ) ^ W + 1) * γ ^ W =
        4 * (n : ℝ) * (γ / (1 - γ)) ^ W + γ ^ W := by
      rw [div_pow]; ring
    have h3 : 4 * (n : ℝ) * (γ / (1 - γ)) ^ W ≤ 1 / 25 := by
      calc 4 * (n : ℝ) * (γ / (1 - γ)) ^ W
          ≤ 4 * (n : ℝ) * (1 / (100 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_ratio (by positivity)
        _ = 1 / 25 := by field_simp [(by linarith only [hn_r] : (n : ℝ) ≠ 0)]; ring
    have hγW_le : γ ^ W ≤ 1 / 4 := by
      by_cases hW1 : W = 1
      · rw [hW1, pow_one] at hinv_ratio ⊢
        have h100 : γ / (1 - γ) ≤ 1 / 100 :=
          hinv_ratio.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            (by linarith only [hn_r]))
        have hγ_le : γ ≤ 1 / 100 := by
          have := (div_le_div_iff₀ h1γ_pos (by norm_num)).mp h100
          linarith only [this, hγ0]
        linarith only [hγ_le]
      · have hW2 : 2 ≤ W := by omega
        have hpow_mono : ∀ m : ℕ, 2 ≤ m → γ ^ m ≤ γ ^ 2 := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact le_rfl
          | succ k _ ih =>
            calc γ ^ (k + 1) = γ ^ k * γ := pow_succ _ _
              _ ≤ γ ^ k * 1 := mul_le_mul_of_nonneg_left (by linarith only [hγ_half]) (by positivity)
              _ ≤ γ ^ 2 := by linarith only [ih]
        have hsq : γ ^ W ≤ γ ^ 2 := hpow_mono W hW2
        have hq : γ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ hγ0.le (by linarith only [hγ_half]) 2
        linarith only [hsq, hq, (by norm_num : (1 / 2 : ℝ) ^ 2 = 1 / 4)]
    linarith only [h1, h2, h3, hγW_le]
  have hterm1 : (2 : ℝ) ^ n * ((S : ℝ) * γ ^ W) ^ T < 1 / 5 := by
    have hbase : ((S : ℝ) * γ ^ W) ^ T ≤ (29 / 100 : ℝ) ^ (2 * n) :=
      pow_le_pow_left₀ (by positivity) hSγ_ub (2 * n)
    have hmul : (2 : ℝ) ^ n * ((S : ℝ) * γ ^ W) ^ T ≤ (2 * (29 / 100 : ℝ) ^ 2) ^ n := by
      calc (2 : ℝ) ^ n * ((S : ℝ) * γ ^ W) ^ T
          ≤ (2 : ℝ) ^ n * (29 / 100 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = (2 * (29 / 100 : ℝ) ^ 2) ^ n := by rw [pow_mul, ← mul_pow]
    have hpow1 : ∀ m : ℕ, 1 ≤ m → (2 * (29 / 100 : ℝ) ^ 2) ^ m ≤ 2 * (29 / 100 : ℝ) ^ 2 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k _ ih =>
        calc (2 * (29 / 100 : ℝ) ^ 2) ^ (k + 1) = (2 * (29 / 100 : ℝ) ^ 2) ^ k * (2 * (29 / 100 : ℝ) ^ 2) :=
            pow_succ _ _
          _ ≤ (2 * (29 / 100 : ℝ) ^ 2) ^ k * 1 :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ ≤ 2 * (29 / 100 : ℝ) ^ 2 := by linarith only [ih]
    linarith only [hmul, hpow1 n hn, (by norm_num : 2 * (29 / 100 : ℝ) ^ 2 < 1 / 5)]
  have hterm2 : (2 : ℝ) ^ n * (T : ℝ) * (1 - (1 - γ) ^ W) ^ S < 1 / 5 := by
    have hS_lb : 4 * (n : ℝ) ≤ (S : ℝ) * (1 - γ) ^ W :=
      (div_le_iff₀ (by positivity : 0 < (1 - γ) ^ W)).mp
        (Nat.le_ceil (4 * (n : ℝ) / (1 - γ) ^ W))
    have hle_exp : 1 - (1 - γ) ^ W ≤ Real.exp (-((1 - γ) ^ W)) := by
      linarith only [Real.add_one_le_exp (-((1 - γ) ^ W))]
    have hpow_exp : (1 - (1 - γ) ^ W) ^ S ≤ Real.exp (-(4 * (n : ℝ))) := by
      have h0_sub : 0 ≤ 1 - (1 - γ) ^ W := by
        have h1pow : (1 - γ) ^ W ≤ 1 := pow_le_one₀ h1γ_pos.le (by linarith only [hγ0])
        linarith only [h1pow]
      calc (1 - (1 - γ) ^ W) ^ S
          ≤ (Real.exp (-((1 - γ) ^ W))) ^ S := pow_le_pow_left₀ h0_sub hle_exp S
        _ = Real.exp (-((S : ℝ) * (1 - γ) ^ W)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(4 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hS_lb])
    have he4_gt : (50 : ℝ) < Real.exp 4 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      exact lt_trans (by norm_num) h4
    have hbound_n : ∀ m : ℕ, 1 ≤ m → (2 : ℝ) ^ m * (2 * (m : ℝ)) * Real.exp (-(4 * (m : ℝ))) < 1 / 5 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have hexp4 : Real.exp (-(4 * ((1 : ℕ) : ℝ))) = (Real.exp 4)⁻¹ := by
          simp [Real.exp_neg]
        rw [hexp4]
        push_cast
        have h1 : (2 : ℝ) * 2 * (Real.exp 4)⁻¹ < 4 * (1 / 50 : ℝ) := by
          have := inv_strictAnti₀ (by norm_num) he4_gt
          linarith only [this]
        linarith only [h1]
      | succ k hk ih =>
        have hk_pos : (0 : ℝ) < k := by positivity
        have hexp_step : Real.exp (-(4 * ((k + 1 : ℕ) : ℝ))) =
            Real.exp (-(4 * (k : ℝ))) * (Real.exp 4)⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
        have hfac : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) / (k : ℝ) * (Real.exp 4)⁻¹ < 1 := by
          have hk1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 2 := by
            push_cast; rw [div_le_iff₀ hk_pos]; linarith only [hk_pos, (by exact_mod_cast hk : (1 : ℝ) ≤ k)]
          have hi4 : (Real.exp 4)⁻¹ < 1 / 50 := by
            simpa [one_div] using inv_strictAnti₀ (by norm_num) he4_gt
          have h12 : 2 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 4 := by linarith only [hk1]
          have hm := (mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ (Real.exp 4)⁻¹)).trans_lt
            (mul_lt_mul_of_pos_left hi4 (by norm_num))
          have hr : 2 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (Real.exp 4)⁻¹ =
              2 * ((k + 1 : ℕ) : ℝ) / (k : ℝ) * (Real.exp 4)⁻¹ := by ring
          linarith only [hm, hr, (by norm_num : (4 : ℝ) * (1 / 50) < 1)]
        have hrew : (2 : ℝ) ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℝ)) * Real.exp (-(4 * ((k + 1 : ℕ) : ℝ))) =
            ((2 : ℝ) ^ k * (2 * (k : ℝ)) * Real.exp (-(4 * (k : ℝ)))) *
              (2 * ((k + 1 : ℕ) : ℝ) / (k : ℝ) * (Real.exp 4)⁻¹) := by
          rw [hexp_step, pow_succ']
          field_simp [hk_pos.ne']
        rw [hrew]
        have hprev_nn : 0 ≤ (2 : ℝ) ^ k * (2 * (k : ℝ)) * Real.exp (-(4 * (k : ℝ))) := by positivity
        exact (mul_le_mul_of_nonneg_left hfac.le hprev_nn).trans_lt (by linarith only [ih])
    have hmul := mul_le_mul_of_nonneg_left hpow_exp (by positivity : 0 ≤ (2 : ℝ) ^ n * (T : ℝ))
    have ht_r : (T : ℝ) = 2 * (n : ℝ) := by dsimp [T]; push_cast; ring
    have hmul2 : (2 : ℝ) ^ n * (T : ℝ) * (1 - (1 - γ) ^ W) ^ S ≤
        (2 : ℝ) ^ n * (2 * (n : ℝ)) * Real.exp (-(4 * (n : ℝ))) := by
      simpa [ht_r] using hmul
    exact hmul2.trans_lt (hbound_n n hn)
  exact ⟨hW_ge1, hS_ge1, by omega, hW_ub, hS_ub, by linarith only [hterm1, hterm2]⟩

/-- Ajtai depth-3 upper bound exponent `2 + ln(1 - ε) / (ln ε - ln(1 - ε))`. -/
noncomputable def ajtaiUBExp (eps : ℝ) : ℝ :=
  2 + Real.log (1 - eps) / (Real.log eps - Real.log (1 - eps))

/-- **`Theorem 20` (`Cook '20`, Sharpened Ajtai Depth-3 Upper Bound):**
For every `ε ∈ (0, 1/2)`, there exists a constant `K_ε > 0` such that for all `n ≥ 1`, there is
a monotone depth-3 `AND-OR-AND` circuit solving `ε`-promise majority with gate count at most
`K_ε * (ln(1/ε))² * n ^ (2 + ln(1 - ε)/(ln ε - ln(1 - ε)))`. -/
theorem ajtai_theorem_20 {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ C : LayeredMono n 3 true,
        ComputesPromiseMaj n eps C.eval ∧
        (C.gateCount : ℝ) ≤
          K * (Real.log (1 / eps)) ^ 2 * (n : ℝ) ^ ajtaiUBExp eps := by
  have h1e_pos : 0 < 1 - eps := by linarith only [heps_half]
  have hratio_gt1 : 1 < (1 - eps) / eps := by rw [one_lt_div heps0]; linarith only [heps_half]
  have hlog_ratio_pos : 0 < Real.log (1 - eps) - Real.log eps := by
    rw [← Real.log_div h1e_pos.ne' heps0.ne']
    exact Real.log_pos hratio_gt1
  have hlog1e_neg : Real.log (1 - eps) < 0 := Real.log_neg h1e_pos (by linarith only [heps0])
  have hα_pos : 0 < Real.log (1 - eps) / (Real.log eps - Real.log (1 - eps)) := by
    have hden_neg : Real.log eps - Real.log (1 - eps) < 0 := by linarith only [hlog_ratio_pos]
    exact div_pos_of_neg_of_neg hlog1e_neg hden_neg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1eps_ge : Real.log 2 ≤ Real.log (1 / eps) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ heps0]; linarith only [heps_half])
  let α : ℝ := Real.log (1 - eps) / (Real.log eps - Real.log (1 - eps))
  let C₀ : ℝ := 2 + 24 * ((100 : ℝ) ^ α) / (1 - eps)
  let K : ℝ := C₀ / (Real.log 2) ^ 2
  have hC0_pos : 0 < C₀ := by positivity
  refine ⟨K, by positivity, fun n hn => ?_⟩
  have hparams := ajtai_depth3_params_valid hn heps0 heps_half
  set W := Nat.ceil (Real.log (100 * (n : ℝ)) / Real.log ((1 - eps) / eps))
  set S := Nat.ceil (4 * (n : ℝ) / (1 - eps) ^ W)
  set T := 2 * n
  rcases hparams with ⟨hW1, hS1, hT1, hW_ub, hS_ub, hub⟩
  have h0_id : ∀ x : BoolVec n, MajZero n eps x → (hamWeight x : ℝ) ≤ eps * (n : ℝ) :=
    fun _ hx => hx
  have h1_id : ∀ x : BoolVec n, MajOne n eps x → ((n - hamWeight x : ℕ) : ℝ) ≤ eps * (n : ℝ) :=
    fun x hx => (majOne_iff_zeros_le x).mp hx
  obtain ⟨C, hgc, _, hm0, hm1⟩ :=
    prob_ajtai_depth3_of_map hn hT1 hS1 heps0.le (by linarith only [heps_half]) id h0_id h1_id hub
  refine ⟨C, ⟨hm0, hm1⟩, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_eq : Real.log ((1 - eps) / eps) = Real.log (1 - eps) - Real.log eps :=
    Real.log_div h1e_pos.ne' heps0.ne'
  have hinvW_le : ((1 - eps) ^ W)⁻¹ ≤ (1 - eps)⁻¹ * (100 * (n : ℝ)) ^ α := by
    have hexp_inv : ((1 - eps) ^ W)⁻¹ = Real.exp ((W : ℝ) * (-Real.log (1 - eps))) := by
      conv_lhs =>
        rw [← Real.exp_log h1e_pos, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; ring
    have hmul_w : (W : ℝ) * (-Real.log (1 - eps)) ≤
        (Real.log (100 * (n : ℝ)) / (Real.log (1 - eps) - Real.log eps) + 1) *
          (-Real.log (1 - eps)) := by
      have hWu : (W : ℝ) ≤ Real.log (100 * (n : ℝ)) / (Real.log (1 - eps) - Real.log eps) + 1 := by
        rw [← hlog_eq]; exact hW_ub.le
      exact mul_le_mul_of_nonneg_right hWu (by linarith only [hlog1e_neg])
    have hrhs_eq : (Real.log (100 * (n : ℝ)) / (Real.log (1 - eps) - Real.log eps) + 1) *
        (-Real.log (1 - eps)) =
        (-Real.log (1 - eps)) + α * Real.log (100 * (n : ℝ)) := by
      have hden_ne : Real.log eps - Real.log (1 - eps) ≠ 0 := by linarith only [hlog_ratio_pos]
      dsimp [α]
      field_simp [hlog_ratio_pos.ne', hden_ne]
      ring
    rw [hexp_inv]
    calc Real.exp ((W : ℝ) * (-Real.log (1 - eps)))
        ≤ Real.exp ((-Real.log (1 - eps)) + α * Real.log (100 * (n : ℝ))) := by
          rw [← hrhs_eq]; exact Real.exp_le_exp.mpr hmul_w
      _ = Real.exp (-Real.log (1 - eps)) * Real.exp (α * Real.log (100 * (n : ℝ))) :=
          Real.exp_add _ _
      _ = (1 - eps)⁻¹ * (100 * (n : ℝ)) ^ α := by
          rw [Real.exp_neg, Real.exp_log h1e_pos, mul_comm α, Real.rpow_def_of_pos (by positivity)]
  have h100_split : (100 * (n : ℝ)) ^ α = (100 : ℝ) ^ α * (n : ℝ) ^ α :=
    Real.mul_rpow (by norm_num) hn_pos.le
  have hn_pow2 : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ ajtaiUBExp eps := by
    have heq : ((n : ℝ) ^ (2 : ℝ)) ≤ (n : ℝ) ^ (2 + α) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hα_pos])
    simpa [ajtaiUBExp, α] using heq
  have hn_2α : (n : ℝ) * (n : ℝ) * (n : ℝ) ^ α = (n : ℝ) ^ ajtaiUBExp eps := by
    rw [ajtaiUBExp]
    change (n : ℝ) * (n : ℝ) * (n : ℝ) ^ α = (n : ℝ) ^ (2 + α)
    rw [Real.rpow_add hn_pos, Real.rpow_two]; ring
  have hS_r : (S : ℝ) ≤ 5 * (n : ℝ) * ((1 - eps) ^ W)⁻¹ := by
    have hpow1 : (1 - eps) ^ W ≤ 1 := pow_le_one₀ h1e_pos.le (by linarith only [heps0])
    have h1_le : 1 ≤ (n : ℝ) * ((1 - eps) ^ W)⁻¹ := by
      have hposW : 0 < (1 - eps) ^ W := by positivity
      calc (1 : ℝ) ≤ (n : ℝ) := hn_ge1
        _ ≤ (n : ℝ) * ((1 - eps) ^ W)⁻¹ :=
          le_mul_of_one_le_right hn_pos.le ((one_le_inv₀ hposW).mpr hpow1)
    have hSub : (S : ℝ) ≤ 4 * (n : ℝ) * ((1 - eps) ^ W)⁻¹ + 1 := by
      simpa [S, div_eq_mul_inv] using hS_ub.le
    linarith only [hSub, h1_le]
  have hgc_le : (C.gateCount : ℝ) ≤ C₀ * (n : ℝ) ^ ajtaiUBExp eps := by
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) ^ ajtaiUBExp eps := by
      have h12 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith only [hn_ge1]
      exact h12.trans hn_pow2
    have hS_bound : (S : ℝ) ≤ 5 * (100 : ℝ) ^ α / (1 - eps) * ((n : ℝ) * (n : ℝ) ^ α) := by
      calc (S : ℝ) ≤ 5 * (n : ℝ) * ((1 - eps) ^ W)⁻¹ := hS_r
        _ ≤ 5 * (n : ℝ) * ((1 - eps)⁻¹ * (100 * (n : ℝ)) ^ α) :=
            mul_le_mul_of_nonneg_left hinvW_le (by positivity)
        _ = 5 * (100 : ℝ) ^ α / (1 - eps) * ((n : ℝ) * (n : ℝ) ^ α) := by
            rw [h100_split]; ring
    have hTS_bound : (2 : ℝ) * (n : ℝ) * (S : ℝ) ≤
        10 * (100 : ℝ) ^ α / (1 - eps) * (n : ℝ) ^ ajtaiUBExp eps := by
      calc (2 : ℝ) * (n : ℝ) * (S : ℝ)
          ≤ (2 : ℝ) * (n : ℝ) * (5 * (100 : ℝ) ^ α / (1 - eps) * ((n : ℝ) * (n : ℝ) ^ α)) :=
            mul_le_mul_of_nonneg_left hS_bound (by positivity)
        _ = 10 * (100 : ℝ) ^ α / (1 - eps) * ((n : ℝ) * (n : ℝ) * (n : ℝ) ^ α) := by ring
        _ = 10 * (100 : ℝ) ^ α / (1 - eps) * (n : ℝ) ^ ajtaiUBExp eps := by rw [hn_2α]
    have hn_le_p2 : (n : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith only [hn_ge1]
    have h2n_le : 1 + 2 * (n : ℝ) ≤ 3 * (n : ℝ) ^ ajtaiUBExp eps := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ajtaiUBExp eps := h1_le_n
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ ajtaiUBExp eps := hn_le_p2.trans hn_pow2
      linarith only [h1, h2]
    have hgc_r : (C.gateCount : ℝ) = 1 + 2 * (n : ℝ) + (2 * (n : ℝ)) * (S : ℝ) := by
      rw [hgc]; dsimp [T]; push_cast; ring
    have hsum : (C.gateCount : ℝ) ≤ (3 + 10 * (100 : ℝ) ^ α / (1 - eps)) * (n : ℝ) ^ ajtaiUBExp eps := by
      linarith only [hgc_r, h2n_le, hTS_bound]
    have hcoef : 3 + 10 * (100 : ℝ) ^ α / (1 - eps) ≤ C₀ := by
      have h100ge : (1 : ℝ) ≤ (100 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα_pos.le
      have h1ed : 1 ≤ 1 / (1 - eps) := (one_le_div h1e_pos).mpr (by linarith only [heps0])
      have hmul : 1 ≤ (100 : ℝ) ^ α / (1 - eps) := by
        rw [← mul_one_div]; exact one_le_mul_of_one_le_of_one_le h100ge h1ed
      have hlin : 3 + 10 * ((100 : ℝ) ^ α / (1 - eps)) ≤ 2 + 24 * ((100 : ℝ) ^ α / (1 - eps)) := by
        linarith only [hmul]
      dsimp [C₀]
      linarith only [hlin,
        show 10 * (100 : ℝ) ^ α / (1 - eps) = 10 * ((100 : ℝ) ^ α / (1 - eps)) by ring,
        show 24 * (100 : ℝ) ^ α / (1 - eps) = 24 * ((100 : ℝ) ^ α / (1 - eps)) by ring]
    exact hsum.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
  have hlogsq : (Real.log 2) ^ 2 ≤ (Real.log (1 / eps)) ^ 2 :=
    pow_le_pow_left₀ hlog2_pos.le hlog1eps_ge 2
  calc (C.gateCount : ℝ)
      ≤ C₀ * (n : ℝ) ^ ajtaiUBExp eps := hgc_le
    _ = K * (Real.log 2) ^ 2 * (n : ℝ) ^ ajtaiUBExp eps := by
        dsimp [K]; field_simp [hlog2_pos.ne']
    _ ≤ K * (Real.log (1 / eps)) ^ 2 * (n : ℝ) ^ ajtaiUBExp eps := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogsq (by positivity)) (by positivity)

/-- **`Corollary 21` (Amplified-Map Version):** For every `c > 0`, there exist `N₀ ≥ 3` and
`K > 0` such that for all `n ≥ N₀`, `γ ∈ (0, 1/2)` with `γ ≤ c * ln(ln n) / ln n`, and any map
`amp : BoolVec n → BoolVec M` compressing `MajZero n eps` and `MajOne n eps` within `γ`,
there is a monotone depth-3 `AND-OR-AND` circuit `C` over `M` wires with `C.gateCount ≤ K * n ^ 2`
separating `MajZero n eps` from `MajOne n eps` through `amp`. -/
theorem ajtai_corollary_21_of_map {c : ℝ} (hc : 0 < c) :
    ∃ (N₀ : ℕ) (K : ℝ), 3 ≤ N₀ ∧ 0 < K ∧
      ∀ (n M : ℕ) (eps γ : ℝ) (amp : BoolVec n → BoolVec M),
        N₀ ≤ n → 0 < M → 0 < γ → γ < 1 / 2 →
        γ ≤ c * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) →
        (∀ x : BoolVec n, MajZero n eps x → (hamWeight (amp x) : ℝ) ≤ γ * (M : ℝ)) →
        (∀ x : BoolVec n, MajOne n eps x → ((M - hamWeight (amp x) : ℕ) : ℝ) ≤ γ * (M : ℝ)) →
        ∃ C : LayeredMono M 3 true,
          (∀ x : BoolVec n, MajZero n eps x → C.eval (amp x) = false) ∧
          (∀ x : BoolVec n, MajOne n eps x → C.eval (amp x) = true) ∧
          (C.gateCount : ℝ) ≤ K * (n : ℝ) ^ 2 := by
  let L0 : ℝ := max (Real.exp 2) (max (100 * c) 4)
  let N₀ : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp L0)))
  let K : ℝ := 3 + 10 * Real.exp (max 6 (8 * c + 1))
  refine ⟨N₀, K, le_trans (by decide : 3 ≤ 16) (le_max_left _ _), by positivity, ?_⟩
  intro n M eps γ amp hn hM hγ0 hγ_half hγ_ub h0_amp h1_amp
  have h16_le : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hceil_le : Nat.ceil (Real.exp (Real.exp L0)) ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_exp_le : Real.exp (Real.exp L0) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hexp_le_log : Real.exp L0 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (Real.exp L0)) hexp_exp_le
    rwa [Real.log_exp] at h
  let u : ℝ := Real.log (Real.log (n : ℝ))
  have hL0_le_u : L0 ≤ u := by
    have h := Real.log_le_log (Real.exp_pos L0) hexp_le_log
    rwa [Real.log_exp] at h
  have hu_ge4 : 4 ≤ u := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL0_le_u
  have hu_ge_100c : 100 * c ≤ u := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL0_le_u
  have hu_ge_e2 : Real.exp 2 ≤ u := (le_max_left _ _).trans hL0_le_u
  have hu_pos : 0 < u := by linarith only [hu_ge4]
  have hL0_ge4 : 4 ≤ L0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlogn_ge_eu : Real.exp u ≤ Real.log (n : ℝ) := by
    have h1 : 1 < Real.log (n : ℝ) := by
      have hlt14 : Real.exp 1 < Real.exp L0 := Real.exp_lt_exp.mpr (by linarith only [hL0_ge4])
      have he1_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hle_logn : Real.exp 1 < Real.log (n : ℝ) := lt_of_lt_of_le hlt14 hexp_le_log
      linarith only [he1_gt2, hle_logn]
    have hexpu : Real.exp u = Real.log (n : ℝ) := Real.exp_log (by linarith only [h1])
    exact hexpu.le
  have hlogn_ge_sq : u ^ 2 / 2 ≤ Real.log (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hsum
    have hsq : u ^ 2 / 2 ≤ 1 + u + u ^ 2 / 2 := by linarith only [hu_pos]
    exact (hsq.trans hsum).trans hlogn_ge_eu
  have hlogn_ge50 : 50 ≤ Real.log (n : ℝ) := by
    have he4_gt50 : (50 : ℝ) < Real.exp 4 := by
      have h27 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h27
      norm_num at h27 ⊢
      exact lt_trans (by norm_num) h27
    have he4_le : Real.exp 4 ≤ Real.exp L0 := Real.exp_le_exp.mpr hL0_ge4
    linarith only [he4_gt50, he4_le, hexp_le_log]
  have hlog100_lt : Real.log 100 ≤ Real.log (n : ℝ) := by
    have he5 : (100 : ℝ) < Real.exp 5 := by
      have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at h5
      norm_num at h5 ⊢
      exact lt_trans (by norm_num) h5
    have h5_le_logn : 5 ≤ Real.log (n : ℝ) := by linarith only [hlogn_ge50]
    exact (Real.log_le_log (by norm_num) he5.le).trans (by rwa [Real.log_exp])
  have hlog100n_le : Real.log (100 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    linarith only [hlog100_lt]
  have hparams := ajtai_depth3_params_valid hn1 hγ0 hγ_half
  set W := Nat.ceil (Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ))
  set S := Nat.ceil (4 * (n : ℝ) / (1 - γ) ^ W)
  set T := 2 * n
  rcases hparams with ⟨hW1, hS1, hT1, hW_ub, hS_ub, hub⟩
  have h0_id : ∀ x : BoolVec n, MajZero n eps x → (hamWeight (amp x) : ℝ) ≤ γ * (M : ℝ) := h0_amp
  have h1_id : ∀ x : BoolVec n, MajOne n eps x → ((M - hamWeight (amp x) : ℕ) : ℝ) ≤ γ * (M : ℝ) :=
    h1_amp
  obtain ⟨C, hgc, _, hm0, hm1⟩ :=
    prob_ajtai_depth3_of_map hM hT1 hS1 hγ0.le (by linarith only [hγ_half]) amp h0_id h1_id hub
  refine ⟨C, hm0, hm1, ?_⟩
  have h1γ_pos : 0 < 1 - γ := by linarith only [hγ_half]
  have h1γ_half : (1 / 2 : ℝ) ≤ 1 - γ := by linarith only [hγ_half]
  have hinv_le_exp : (1 - γ)⁻¹ ≤ Real.exp (2 * γ) := by
    have h1 : (1 - γ)⁻¹ ≤ 1 + 2 * γ := by
      rw [inv_le_iff_one_le_mul₀ h1γ_pos]
      nlinarith only [hγ0, hγ_half, show (1 - γ) * (1 + 2 * γ) = 1 + γ * (1 - 2 * γ) by ring]
    exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp (2 * γ))
  have hγW_bound : 2 * γ * (W : ℝ) ≤ max 6 (8 * c + 1) := by
    by_cases hsmall : γ ≤ 1 / Real.log (n : ℝ)
    · have hratio_ge : (25 : ℝ) ≤ (1 - γ) / γ := by
        have h1 : (1 / 2 : ℝ) / (1 / Real.log (n : ℝ)) ≤ (1 - γ) / γ :=
          div_le_div₀ (by positivity) h1γ_half hγ0 hsmall
        have h2 : (1 / 2 : ℝ) / (1 / Real.log (n : ℝ)) = Real.log (n : ℝ) / 2 := by
          field_simp
        linarith only [h1, h2, hlogn_ge50]
      have hlog_ge1 : 1 ≤ Real.log ((1 - γ) / γ) := by
        have he1 : Real.exp 1 ≤ (1 - γ) / γ :=
          (lt_trans Real.exp_one_lt_d9 (by norm_num)).le.trans hratio_ge
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1
      have hW_le : (W : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
        have hnum_nn : 0 ≤ Real.log (100 * (n : ℝ)) :=
          Real.log_nonneg (by linarith only [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n)])
        have hdiv : Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ) ≤ 2 * Real.log (n : ℝ) := by
          calc Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ)
              ≤ Real.log (100 * (n : ℝ)) / 1 :=
                div_le_div_of_nonneg_left hnum_nn (by norm_num) hlog_ge1
            _ ≤ 2 * Real.log (n : ℝ) := by simpa using hlog100n_le
        linarith only [hW_ub, hdiv]
      have hmul : 2 * γ * (W : ℝ) ≤ 2 * (1 / Real.log (n : ℝ)) * (2 * Real.log (n : ℝ) + 1) :=
        mul_le_mul (by linarith only [hsmall]) hW_le (by positivity) (by positivity)
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := by linarith only [hlogn_ge50]
      have hsimp : 2 * (1 / Real.log (n : ℝ)) * (2 * Real.log (n : ℝ) + 1) =
          4 + 2 / Real.log (n : ℝ) := by
        field_simp [hlogn_ne]; ring
      have h2div : 2 / Real.log (n : ℝ) ≤ 2 :=
        (div_le_iff₀ (by linarith only [hlogn_ge50])).mpr (by linarith only [hlogn_ge50])
      exact (hmul.trans (by linarith only [hsimp, h2div])).trans (le_max_left _ _)
    · push Not at hsmall
      have hratio_ge : Real.exp (u / 2) ≤ (1 - γ) / γ := by
        have hu2_pos : 0 < u / 2 := by linarith only [hu_pos]
        have hsum2 := Real.sum_le_exp_of_nonneg hu2_pos.le 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          div_one] at hsum2
        have hcu : 2 * c * u ≤ Real.exp (u / 2) := by
          have h8 : u ^ 2 / 8 ≤ 1 + u / 2 + (u / 2) ^ 2 / 2 := by
            linarith only [hu_pos]
          have h100 : 2 * c * u ≤ u ^ 2 / 8 := by nlinarith only [hu_ge_100c, hu_pos]
          exact h100.trans (h8.trans hsum2)
        have h1 : (1 - γ) / γ ≥ (1 / 2) / (c * u / Real.log (n : ℝ)) :=
          div_le_div₀ (by positivity) h1γ_half hγ0 hγ_ub
        have h2 : (1 / 2 : ℝ) / (c * u / Real.log (n : ℝ)) = Real.log (n : ℝ) / (2 * c * u) := by
          field_simp [(by positivity : 0 < c * u), (by linarith only [hlogn_ge50] : Real.log (n : ℝ) ≠ 0)]
        have h3 : Real.exp (u / 2) * (2 * c * u) ≤ Real.exp u := by
          calc Real.exp (u / 2) * (2 * c * u)
              ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
                mul_le_mul_of_nonneg_left hcu (Real.exp_pos _).le
            _ = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
        have h4 : Real.exp (u / 2) ≤ Real.log (n : ℝ) / (2 * c * u) := by
          rw [le_div_iff₀ (by positivity)]
          exact h3.trans hlogn_ge_eu
        linarith only [h1, h2, h4]
      have hlog_ge_u2 : u / 2 ≤ Real.log ((1 - γ) / γ) := by
        have h := Real.log_le_log (Real.exp_pos (u / 2)) hratio_ge
        rwa [Real.log_exp] at h
      have hW_le : (W : ℝ) ≤ 4 * Real.log (n : ℝ) / u + 1 := by
        have hnum_nn : 0 ≤ 2 * Real.log (n : ℝ) := by linarith only [hlogn_ge50]
        have hdiv : Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ) ≤ 4 * Real.log (n : ℝ) / u := by
          calc Real.log (100 * (n : ℝ)) / Real.log ((1 - γ) / γ)
              ≤ (2 * Real.log (n : ℝ)) / (u / 2) :=
                div_le_div₀ hnum_nn hlog100n_le (by positivity) hlog_ge_u2
            _ = 4 * Real.log (n : ℝ) / u := by ring
        linarith only [hW_ub, hdiv]
      have hmul : 2 * γ * (W : ℝ) ≤ 2 * (c * u / Real.log (n : ℝ)) * (4 * Real.log (n : ℝ) / u + 1) :=
        mul_le_mul (by linarith only [hγ_ub]) hW_le (by positivity) (by positivity)
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := by linarith only [hlogn_ge50]
      have hsimp : 2 * (c * u / Real.log (n : ℝ)) * (4 * Real.log (n : ℝ) / u + 1) =
          8 * c + 2 * (c * u / Real.log (n : ℝ)) := by
        field_simp [hu_pos.ne', hlogn_ne]
        ring
      have hlast : c * u / Real.log (n : ℝ) ≤ 1 / 2 := by
        calc c * u / Real.log (n : ℝ) ≤ c * u / (u ^ 2 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hlogn_ge_sq
          _ = 2 * c / u := by field_simp [hu_pos.ne']
          _ ≤ 2 * c / (100 * c) := div_le_div_of_nonneg_left (by positivity) (by positivity) hu_ge_100c
          _ ≤ 1 / 2 := by
              rw [show 2 * c / (100 * c) = 1 / 50 by field_simp [hc.ne']; norm_num]
              norm_num
      exact (hmul.trans (by linarith only [hsimp, hlast])).trans (le_max_right _ _)
  have hinvW_le : ((1 - γ) ^ W)⁻¹ ≤ Real.exp (max 6 (8 * c + 1)) := by
    have hpow : ((1 - γ) ^ W)⁻¹ ≤ (Real.exp (2 * γ)) ^ W := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hinv_le_exp W
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    linarith only [hγW_bound, show (W : ℝ) * (2 * γ) = 2 * γ * (W : ℝ) by ring]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h1_le_invW : 1 ≤ ((1 - γ) ^ W)⁻¹ :=
    (one_le_inv₀ (by positivity : 0 < (1 - γ) ^ W)).mpr
      (pow_le_one₀ h1γ_pos.le (by linarith only [hγ0]))
  have hS_le : (S : ℝ) ≤ 5 * (n : ℝ) * Real.exp (max 6 (8 * c + 1)) := by
    have h1 : (S : ℝ) ≤ 4 * (n : ℝ) * ((1 - γ) ^ W)⁻¹ + 1 := by
      simpa [S, div_eq_mul_inv] using hS_ub.le
    have h2 : 1 ≤ (n : ℝ) * ((1 - γ) ^ W)⁻¹ := one_le_mul_of_one_le_of_one_le hn_ge1 h1_le_invW
    calc (S : ℝ) ≤ 5 * (n : ℝ) * ((1 - γ) ^ W)⁻¹ := by linarith only [h1, h2]
      _ ≤ 5 * (n : ℝ) * Real.exp (max 6 (8 * c + 1)) :=
          mul_le_mul_of_nonneg_left hinvW_le (by positivity)
  have hgc_r : (C.gateCount : ℝ) = 1 + 2 * (n : ℝ) + 2 * (n : ℝ) * (S : ℝ) := by
    rw [hgc]; dsimp [T]; push_cast; ring
  have hTS : 2 * (n : ℝ) * (S : ℝ) ≤ 10 * Real.exp (max 6 (8 * c + 1)) * (n : ℝ) ^ 2 := by
    calc 2 * (n : ℝ) * (S : ℝ)
        ≤ 2 * (n : ℝ) * (5 * (n : ℝ) * Real.exp (max 6 (8 * c + 1))) :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
      _ = 10 * Real.exp (max 6 (8 * c + 1)) * (n : ℝ) ^ 2 := by ring
  have hsq_ge1 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge1]
  have hsq_gen : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge1]
  rw [hgc_r]
  dsimp [K]
  linarith only [hTS, hsq_ge1, hsq_gen]

/-- **`Corollary 21` (`Cook '20`, Quadratic Depth-3 Bound for `γ = O(ln ln n / ln n)`):**
For every `c > 0`, there exist `N₀ ≥ 3` and `K > 0` such that for all `n ≥ N₀` and any
`γ ∈ (0, 1/2)` with `γ ≤ c * Real.log (Real.log n) / Real.log n`, there is a monotone depth-3
`AND-OR-AND` circuit solving `γ`-promise majority with at most `K * n ^ 2` gates. -/
theorem ajtai_corollary_21 {c : ℝ} (hc : 0 < c) :
    ∃ (N₀ : ℕ) (K : ℝ), 3 ≤ N₀ ∧ 0 < K ∧
      ∀ (n : ℕ) (γ : ℝ), N₀ ≤ n → 0 < γ → γ < 1 / 2 →
        γ ≤ c * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) →
        ∃ C : LayeredMono n 3 true,
          ComputesPromiseMaj n γ C.eval ∧
          (C.gateCount : ℝ) ≤ K * (n : ℝ) ^ 2 := by
  obtain ⟨N₀, K, hN, hK, hmain⟩ := ajtai_corollary_21_of_map hc
  refine ⟨N₀, K, hN, hK, fun n γ hn hγ0 hγ_half hγ_ub => ?_⟩
  have hn_pos : 0 < n := by omega
  obtain ⟨C, h0, h1, hgc⟩ := hmain n n γ γ id hn hn_pos hγ0 hγ_half hγ_ub
    (fun _ hx => hx) (fun x hx => (majOne_iff_zeros_le x).mp hx)
  exact ⟨C, ⟨h0, h1⟩, hgc⟩

end AjtaiProbabilistic

/-! ## Section 4: Wrap-Padding, Expander Amplification (`Lemma 22`), `Theorem 5`, & `Lemma 23` / `Theorem 6` -/

section ExpanderAmpAndDivideConquer

/-- Wrap-around index mapping `Fin N` into `Fin n` (`v ↦ v % n`). -/
def wrapIdx {n N : ℕ} (hn : 0 < n) (v : Fin N) : Fin n :=
  ⟨v.val % n, Nat.mod_lt _ hn⟩

/-- **Fiber-Counting Bound for Wrap-Padding (`wrap_filter_card_le`):**
For any `0 < n`, `N : ℕ`, and predicate `P : Fin n → Prop`, at most `(N / n + 1) * |{i | P i}|`
elements of `Fin N` satisfy `P (v % n)`. -/
theorem wrap_filter_card_le {n N : ℕ} (hn : 0 < n) (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun v : Fin N => P (wrapIdx hn v))).card ≤
      (N / n + 1) * (Finset.univ.filter P).card := by
  let f : Fin N → Fin (N / n + 1) × Fin n := fun v =>
    (⟨v.val / n, by
      have hlt : v.val < (N / n + 1) * n := by
        have hv : v.val < N := v.isLt
        have hdiv : N = n * (N / n) + N % n := (Nat.div_add_mod N n).symm
        have hmod : N % n < n := Nat.mod_lt N hn
        nlinarith only [hv, hdiv, hmod]
      exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (Nat.mul_comm (N / n + 1) n))⟩,
     wrapIdx hn v)
  have hinj : Set.InjOn f (Finset.univ.filter (fun v : Fin N => P (wrapIdx hn v))) := by
    intro v₁ _ v₂ _ hfv
    have hq : v₁.val / n = v₂.val / n := congrArg (fun p => p.1.val) hfv
    have hr : v₁.val % n = v₂.val % n := congrArg (fun p => p.2.val) hfv
    apply Fin.ext
    have he1 := (Nat.div_add_mod v₁.val n).symm
    have he2 := (Nat.div_add_mod v₂.val n).symm
    rw [he1, he2, hq, hr]
  have hsub : Set.MapsTo f (Finset.univ.filter (fun v : Fin N => P (wrapIdx hn v)))
      (((Finset.univ : Finset (Fin (N / n + 1))) ×ˢ (Finset.univ.filter P) :
        Finset (Fin (N / n + 1) × Fin n)) : Set (Fin (N / n + 1) × Fin n)) := by
    intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
  have hcard := Finset.card_le_card_of_injOn f hsub hinj
  exact hcard.trans_eq (by simp [Finset.card_product])

/-- **Wrap-Padding Density Bound (`wrapEquiv_density_le`):**
For any equivalence `e : V ≃ Fin N` with `q * n ≤ N` (`1 ≤ q`), lifting `x : BoolVec n` along
`wrapIdx hn ∘ e` scales the fractional weight of `{i | x i = b}` by at most `1 + 1 / q`. -/
theorem wrapEquiv_density_le {V : Type*} [Fintype V] [DecidableEq V] {n N q : ℕ}
    (hn : 0 < n) (hq : 1 ≤ q) (hqN : q * n ≤ N) (e : V ≃ Fin N) (x : BoolVec n) (b : Bool) :
    AKS87ExpanderWalkHittingCore.density
        (Finset.univ.filter fun v : V => x (wrapIdx hn (e v)) = b) ≤
      (1 + 1 / (q : ℝ)) *
        (((Finset.univ.filter fun i : Fin n => x i = b).card : ℝ) / (n : ℝ)) := by
  have hcardV : Fintype.card V = N := by simpa using Fintype.card_congr e
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := lt_of_lt_of_le (Nat.mul_pos hq hn) hqN
    exact_mod_cast this
  have hqn_le_r : (q : ℝ) * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
  have hdiv_le : N / n ≤ N / n := le_rfl
  have hNdiv_ge : q ≤ N / n := (Nat.le_div_iff_mul_le hn).mpr hqN
  have hf_card : (Finset.univ.filter fun v : V => x (wrapIdx hn (e v)) = b).card =
      (Finset.univ.filter fun k : Fin N => x (wrapIdx hn k) = b).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simpa using hv
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro k hk
      refine ⟨e.symm k, by simpa using hk, by simp⟩
  have hle_nat := wrap_filter_card_le (N := N) hn (fun i : Fin n => x i = b)
  have hmul_div : ((N / n + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (1 + 1 / (q : ℝ)) / (n : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hNdiv_pos : (0 : ℝ) < ((N / n : ℕ) : ℝ) :=
      lt_of_lt_of_le hq_pos (by exact_mod_cast hNdiv_ge)
    have hNmul : ((N / n : ℕ) : ℝ) * (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N n
    calc ((N / n + 1 : ℕ) : ℝ) / (N : ℝ)
        ≤ (((N / n : ℕ) : ℝ) + 1) / (((N / n : ℕ) : ℝ) * (n : ℝ)) := by
          push_cast; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hNmul
      _ = (1 + 1 / ((N / n : ℕ) : ℝ)) / (n : ℝ) := by
          field_simp [hNdiv_pos.ne', hn_pos.ne']
      _ ≤ (1 + 1 / (q : ℝ)) / (n : ℝ) := by
          have hinv : 1 / ((N / n : ℕ) : ℝ) ≤ 1 / (q : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hq_pos (by exact_mod_cast hNdiv_ge)
          exact div_le_div_of_nonneg_right (by linarith only [hinv]) hn_pos.le
  rw [AKS87ExpanderWalkHittingCore.density_eq_card, hcardV, hf_card]
  have hle_r : ((Finset.univ.filter fun k : Fin N => x (wrapIdx hn k) = b).card : ℝ) ≤
      ((N / n + 1 : ℕ) : ℝ) * ((Finset.univ.filter fun i : Fin n => x i = b).card : ℝ) := by
    exact_mod_cast hle_nat
  calc ((Finset.univ.filter fun k : Fin N => x (wrapIdx hn k) = b).card : ℝ) / (N : ℝ)
      ≤ (((N / n + 1 : ℕ) : ℝ) *
          ((Finset.univ.filter fun i : Fin n => x i = b).card : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hle_r hN_pos.le
    _ = (((N / n + 1 : ℕ) : ℝ) / (N : ℝ)) *
          ((Finset.univ.filter fun i : Fin n => x i = b).card : ℝ) := by ring
    _ ≤ ((1 + 1 / (q : ℝ)) / (n : ℝ)) *
          ((Finset.univ.filter fun i : Fin n => x i = b).card : ℝ) :=
        mul_le_mul_of_nonneg_right hmul_div (Nat.cast_nonneg _)
    _ = (1 + 1 / (q : ℝ)) *
          (((Finset.univ.filter fun i : Fin n => x i = b).card : ℝ) / (n : ℝ)) := by ring

/-- Exact depth-`2` `OR`-clause list for `(r + 1)`-threshold majority on `2 * r + 1` variables:
every `(r + 1)`-subset gives one `OR` clause. -/
noncomputable def majCNFClauses (r : ℕ) : MonoLayer (2 * r + 1) :=
  ((Finset.univ : Finset (Fin (2 * r + 1))).powersetCard (r + 1)).toList.map Finset.toList

/-- `majCNFClauses r` is always nonempty and has at most `2 ^ (2 * r + 1)` clauses. -/
theorem majCNFClauses_card_bounds (r : ℕ) :
    1 ≤ (majCNFClauses r).length ∧ (majCNFClauses r).length ≤ 2 ^ (2 * r + 1) := by
  have hlen : (majCNFClauses r).length = (2 * r + 1).choose (r + 1) := by
    simp [majCNFClauses, Finset.card_powersetCard]
  rw [hlen]
  exact ⟨Nat.choose_pos (by omega), Nat.choose_le_two_pow _ _⟩

/-- Exact semantics of `majCNFClauses r`: every `(r + 1)`-subset contains a `true` coordinate iff
`z : BoolVec (2 * r + 1)` has Hamming weight at least `r + 1`. -/
theorem majCNFClauses_eval_eq_true (r : ℕ) (z : BoolVec (2 * r + 1)) :
    (∀ cl ∈ majCNFClauses r, evalMonoGateList false z cl = true) ↔
      r + 1 ≤ (Finset.univ.filter fun i : Fin (2 * r + 1) => z i = true).card := by
  have hset : (∀ cl ∈ majCNFClauses r, evalMonoGateList false z cl = true) ↔
      ∀ S ∈ (Finset.univ : Finset (Fin (2 * r + 1))).powersetCard (r + 1),
        ∃ i ∈ S, z i = true := by
    simp only [majCNFClauses, List.mem_map, Finset.mem_toList]
    constructor
    · intro h S hS
      obtain ⟨i, hi, hzi⟩ := (h S.toList ⟨S, hS, rfl⟩ |> fun ht => by
        simpa [evalMonoGateList] using ht)
      exact ⟨i, hi, hzi⟩
    · intro h cl ⟨S, hS, hcl⟩
      subst hcl
      simp only [evalMonoGateList, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
        Finset.mem_toList]
      exact h S hS
  rw [hset]
  let ones := Finset.univ.filter (fun i : Fin (2 * r + 1) => z i = true)
  let zeros := Finset.univ.filter (fun i : Fin (2 * r + 1) => z i = false)
  have hpart : ones.card + zeros.card = 2 * r + 1 := by
    have hu : ones ∪ zeros = Finset.univ := by
      ext i; cases h : z i <;> simp [ones, zeros, h]
    have hd : Disjoint ones zeros := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [ones, zeros, Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro h
    by_contra hlt
    change ¬ r + 1 ≤ ones.card at hlt
    have hz_ge : r + 1 ≤ zeros.card := by omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hz_ge
    have hS_pow : S ∈ (Finset.univ : Finset (Fin (2 * r + 1))).powersetCard (r + 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩
    obtain ⟨i, hiS, hzi⟩ := h S hS_pow
    have hzf : z i = false := by
      have hi_mem := hS_sub hiS
      simpa [zeros] using hi_mem
    rw [hzi] at hzf
    cases hzf
  · intro h1 S hS
    change r + 1 ≤ ones.card at h1
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hSc⟩
    have hz_le : zeros.card ≤ r := by omega
    by_contra hnone
    push Not at hnone
    have hsub : S ⊆ zeros := by
      intro i hiS
      simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Bool.eq_false_of_not_eq_true (hnone i hiS)
    have hcard_le := Finset.card_le_card hsub
    omega

/-- Canonical enumeration of vertices in `AKS87ExpanderWalkHittingCore.Cube m`. -/
noncomputable def cubeIdxEquiv (m : ℕ) : AKS87ExpanderWalkHittingCore.Cube m ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (AKS87ExpanderWalkHittingCore.card_cube (m := m))

/-- Sample point of a `(2 * r)`-step expander walk on `cubeExpander m (labelBits m s)`. -/
abbrev WalkTuple (m s r : ℕ) : Type :=
  AKS87ExpanderWalkHittingCore.Cube m ×
    (Fin (2 * r) →
      AKS87ExpanderWalkHittingCore.GF2 (AKS87ExpanderWalkHittingCore.labelBits m s) ×
        AKS87ExpanderWalkHittingCore.GF2 (AKS87ExpanderWalkHittingCore.labelBits m s))

/-- Canonical enumeration of `(2 * r)`-step walk tuples `WalkTuple m s r`. -/
noncomputable def walkTupleEquiv (m s r : ℕ) :
    WalkTuple m s r ≃ Fin (Fintype.card (WalkTuple m s r)) :=
  Fintype.equivFin (WalkTuple m s r)

/-- Multi-output depth-`2` (`AND-OR`) expander-walk majority amplifier built on `cubeExpander m
(labelBits m s)` with `2 * r + 1` walk vertices (`2 * r` steps) over wrap-padded input `n`. -/
noncomputable def expanderWalkAmpChain {n : ℕ} (hn : 0 < n) (m s r : ℕ) :
    Σ M_w : ℕ, LayeredMonoChain n 2 true M_w :=
  let ℓ := AKS87ExpanderWalkHittingCore.labelBits m s
  let G := AKS87ExpanderWalkHittingCore.cubeExpander m ℓ
  let M_w := Fintype.card (WalkTuple m s r)
  let eW := walkTupleEquiv m s r
  let eC := cubeIdxEquiv m
  let cls := majCNFClauses r
  let C_num := cls.length
  let hC_pos : 0 < C_num := lt_of_lt_of_le (by decide) (majCNFClauses_card_bounds r).1
  let layer1 : MonoLayer n :=
    (List.finRange (M_w * C_num)).map fun k =>
      let w : Fin M_w := ⟨k.val / C_num,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm M_w C_num))⟩
      let c : Fin C_num := ⟨k.val % C_num, Nat.mod_lt _ hC_pos⟩
      let p := eW.symm w
      (cls[c.val]).map fun idx =>
        wrapIdx hn (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2 idx))
  let layer2 : MonoLayer layer1.length :=
    (List.finRange M_w).map fun w =>
      (List.finRange C_num).map fun c =>
        ⟨w.val * C_num + c.val, by
          simp only [layer1, List.length_map, List.length_finRange]
          have hw := w.isLt; have hc := c.isLt
          nlinarith only [hw, hc]⟩
  ⟨layer2.length, .step (.step (.base n true) layer1) layer2⟩

/-- Output width of `expanderWalkAmpChain` equals the cardinality of the walk sample space. -/
theorem expanderWalkAmpChain_outW {n : ℕ} (hn : 0 < n) (m s r : ℕ) :
    (expanderWalkAmpChain hn m s r).1 = Fintype.card (WalkTuple m s r) := by
  simp [expanderWalkAmpChain]

/-- Gate-count bound and walk-majority evaluation spec of `expanderWalkAmpChain`. -/
theorem expanderWalkAmpChain_spec {n : ℕ} (hn : 0 < n) (m s r : ℕ) :
    let res := expanderWalkAmpChain hn m s r
    let ℓ := AKS87ExpanderWalkHittingCore.labelBits m s
    let G := AKS87ExpanderWalkHittingCore.cubeExpander m ℓ
    let M_w := Fintype.card (WalkTuple m s r)
    res.1 = M_w ∧
    res.2.gateCount ≤ M_w * (2 ^ (2 * r + 1) + 1) ∧
    ∀ (x : BoolVec n) (w : Fin res.1),
      res.2.eval x w = true ↔
        r + 1 ≤ (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
          x (wrapIdx hn (cubeIdxEquiv m (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
            ((walkTupleEquiv m s r).symm ⟨w.val,
              (expanderWalkAmpChain_outW hn m s r) ▸ w.isLt⟩).1
            ((walkTupleEquiv m s r).symm ⟨w.val,
              (expanderWalkAmpChain_outW hn m s r) ▸ w.isLt⟩).2 idx))) = true).card := by
  intro res ℓ G M_w
  have hC_bounds := majCNFClauses_card_bounds r
  have hC_pos : 0 < (majCNFClauses r).length := lt_of_lt_of_le (by decide) hC_bounds.1
  have hM : res.1 = M_w := expanderWalkAmpChain_outW hn m s r
  have hgc : res.2.gateCount ≤ M_w * (2 ^ (2 * r + 1) + 1) := by
    have hcls : (majCNFClauses r).length ≤ 2 ^ (2 * r + 1) := hC_bounds.2
    have hgc_eq : res.2.gateCount = M_w * (majCNFClauses r).length + M_w := by
      simp only [res, expanderWalkAmpChain, LayeredMonoChain.gateCount,
        List.length_map, List.length_finRange]
      ring
    rw [hgc_eq, mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcls) _
  refine ⟨hM, hgc, fun x w => ?_⟩
  let wF : Fin M_w := ⟨w.val, by rw [← hM]; exact w.isLt⟩
  let z : BoolVec (2 * r + 1) := fun idx =>
    x (wrapIdx hn (cubeIdxEquiv m (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
      ((walkTupleEquiv m s r).symm wF).1 ((walkTupleEquiv m s r).symm wF).2 idx)))
  have hdiv : ∀ c : Fin (majCNFClauses r).length,
      (w.val * (majCNFClauses r).length + c.val) / (majCNFClauses r).length = w.val := by
    intro c
    rw [Nat.mul_comm, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : ∀ c : Fin (majCNFClauses r).length,
      (w.val * (majCNFClauses r).length + c.val) % (majCNFClauses r).length = c.val := by
    intro c
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have hcl_mem : (res.2.eval x w = true) ↔
      ∀ cl ∈ majCNFClauses r, evalMonoGateList false z cl = true := by
    let cls := majCNFClauses r
    let C_num := cls.length
    let layer1 : MonoLayer n :=
      (List.finRange (M_w * C_num)).map fun k =>
        let wk : Fin M_w := ⟨k.val / C_num,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm M_w C_num))⟩
        let ck : Fin C_num := ⟨k.val % C_num, Nat.mod_lt _ hC_pos⟩
        let p := (walkTupleEquiv m s r).symm wk
        (cls[ck.val]).map fun idx =>
          wrapIdx hn (cubeIdxEquiv m (AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2 idx))
    let layer2 : MonoLayer layer1.length :=
      (List.finRange M_w).map fun wk =>
        (List.finRange C_num).map fun ck =>
          ⟨wk.val * C_num + ck.val, by
            simp only [layer1, List.length_map, List.length_finRange]
            have hw := wk.isLt; have hc := ck.isLt
            nlinarith only [hw, hc]⟩
    have hlayer2_get : layer2[w.val]'(by simp [layer2]; exact wF.isLt) =
        (List.finRange C_num).map fun ck =>
          ⟨w.val * C_num + ck.val, by
            simp only [layer1, List.length_map, List.length_finRange]
            have hw := wF.isLt; have hc := ck.isLt
            nlinarith only [hw, hc]⟩ := by
      dsimp [layer2]
      rw [List.getElem_map, List.getElem_finRange]
      rfl
    have hlayer1_get : ∀ c : Fin C_num,
        (layer1[w.val * C_num + c.val]'(by
          simp only [layer1, List.length_map, List.length_finRange]
          have hw := wF.isLt; have hc := c.isLt
          nlinarith only [hw, hc])) =
          (cls[c.val]).map fun idx =>
            wrapIdx hn (cubeIdxEquiv m (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
              ((walkTupleEquiv m s r).symm wF).1
              ((walkTupleEquiv m s r).symm wF).2 idx)) := by
      intro c
      dsimp [layer1]
      rw [List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk]
      have h1 : (⟨(w.val * C_num + c.val) / C_num,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by
            have hw := wF.isLt; have hc := c.isLt
            nlinarith only [hw, hc]) (Nat.mul_comm M_w C_num))⟩ : Fin M_w) = wF :=
        Fin.ext (hdiv c)
      rw [h1]
      exact congrArg (List.map _) (by congr 1; exact hmod c)
    have heval_rw : (res.2.eval x w = true) ↔
        ∀ c : Fin C_num, evalMonoGateList false z (cls[c.val]) = true := by
      change (evalMonoGateList true
          (LayeredMonoChain.eval (.step (pol := false) (.base n true) layer1) x)
          (layer2[w.val]'(by simp [layer2]; exact wF.isLt)) = true) ↔ _
      rw [hlayer2_get]
      simp only [evalMonoGateList, ↓reduceIte, List.all_map, List.all_eq_true, List.mem_finRange,
        Function.comp_def, true_implies]
      refine ⟨fun h c => ?_, fun h c => ?_⟩
      · have hc := h c
        simp only [LayeredMonoChain.eval, evalMonoGateList, Bool.false_eq_true, ↓reduceIte] at hc
        rw [hlayer1_get c] at hc
        simpa [evalMonoGateList, List.any_map, Function.comp_def, z] using hc
      · simp only [LayeredMonoChain.eval, evalMonoGateList, Bool.false_eq_true, ↓reduceIte]
        rw [hlayer1_get c]
        simpa [evalMonoGateList, List.any_map, Function.comp_def, z] using h c
    rw [heval_rw]
    constructor
    · intro h cl hcl
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcl
      exact h ⟨i, hi⟩
    · intro h c
      exact h (cls[c.val]) (List.getElem_mem _)
  convert hcl_mem.trans (majCNFClauses_eval_eq_true r z)

/-- Technical polylogarithmic expander-walk size bound: for fixed `K_rep, s, C₀` and parameters
`2 ^ m ≤ 2 * K_rep * n` (`m = Nat.clog 2 (K_rep * n)`) and `r ≤ A * ln (ln n) + B`, the
walk count `2^m * (2^(2 * labelBits m s))^(2*r) * (2^(2*r+1) + 1)` is bounded by
`C * n * (Real.log n)^(D * Real.log (Real.log n))` and also `≤ n ^ (1 + delta)` for large `n`. -/
theorem expander_walk_size_bounds (K_rep s : ℕ) (hK : 1 ≤ K_rep) {A B C₀ : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hC0 : 0 < C₀) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ (N₀ : ℕ) (C_fac D_exp : ℝ), 16 ≤ N₀ ∧ 0 < C_fac ∧ 0 ≤ D_exp ∧
      ∀ n r : ℕ, N₀ ≤ n → (r : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) + B →
        let m := Nat.clog 2 (K_rep * n)
        let M_w := Fintype.card (AKS87ExpanderWalkHittingCore.Cube m ×
          (Fin (2 * r) → AKS87ExpanderWalkHittingCore.GF2 (AKS87ExpanderWalkHittingCore.labelBits m s) ×
            AKS87ExpanderWalkHittingCore.GF2 (AKS87ExpanderWalkHittingCore.labelBits m s)))
        (M_w : ℝ) * ((2 : ℝ) ^ (2 * r + 1) + 1) ≤
          C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ))) ∧
        C₀ * ((M_w : ℝ) * ((2 : ℝ) ^ (2 * r + 1) + 1)) ≤ (n : ℝ) ^ (1 + delta) := by
  let C₁ : ℝ := 128 * (2 : ℝ) ^ (2 * s)
  have hC1_ge1 : (1 : ℝ) ≤ C₁ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s) := one_le_pow₀ (by norm_num)
    dsimp [C₁]; linarith only [this]
  let D_exp : ℝ := 4 * A + 1
  let C_fac : ℝ := 6 * (K_rep : ℝ) * Real.exp (2 * B * Real.log C₁)
  have hCfac_pos : 0 < C_fac := by
    have hKp : (0 : ℝ) < (K_rep : ℝ) := by exact_mod_cast hK
    positivity
  let L_thr : ℝ := max 16
    (max (2 * A * Real.log C₁ + 4 * B + 1)
      (max (12 * D_exp / delta + 1) (max (Real.log (2 * (K_rep : ℝ)) + 16)
        (2 * (Real.log (C₀ * C_fac) + 1) / delta + 1))))
  let N₀ : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp L_thr)))
  refine ⟨N₀, C_fac, D_exp, le_max_left _ _, hCfac_pos, by positivity, ?_⟩
  intro n r hn hr_ub m M_w
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hceil_le : Nat.ceil (Real.exp (Real.exp L_thr)) ≤ n := le_trans (le_max_right _ _) hn
  have hexp2_le : Real.exp (Real.exp L_thr) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hlogn_ge_expL : Real.exp L_thr ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp2_le
    rwa [Real.log_exp] at h
  have hL_ge16 : 16 ≤ L_thr := le_max_left _ _
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h1 : Real.exp 1 < Real.exp L_thr := Real.exp_lt_exp.mpr (by linarith only [hL_ge16])
    have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    linarith only [h1, h2, hlogn_ge_expL]
  let u := Real.log (Real.log (n : ℝ))
  have hLthr_le_u : L_thr ≤ u := by
    have h := Real.log_le_log (Real.exp_pos _) hlogn_ge_expL
    rwa [Real.log_exp] at h
  have hu_ge16 : 16 ≤ u := hL_ge16.trans hLthr_le_u
  have hu_pos : 0 < u := by linarith only [hu_ge16]
  have hlogn_eq_expu : Real.exp u = Real.log (n : ℝ) := Real.exp_log (by positivity)
  have hlogn_ge_u3 : u ^ 3 / 6 ≤ Real.log (n : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hsum
    have h3 : (3 : ℕ).factorial = 6 := by decide
    rw [h3] at hsum
    push_cast at hsum
    have h1 : u ^ 3 / 6 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
      have hsq : 0 ≤ u ^ 2 / 2 := by positivity
      linarith only [hu_pos, hsq]
    exact (h1.trans hsum).trans hlogn_eq_expu.le
  have hm_pow_le : (2 ^ m : ℝ) ≤ 2 * (K_rep : ℝ) * (n : ℝ) := by
    have hm_nat : 2 ^ m ≤ 2 * (K_rep * n) := by
      dsimp [m]
      cases hcl : Nat.clog 2 (K_rep * n) with
      | zero => simp; nlinarith only [hK, hn16]
      | succ t =>
        have hlt : t < Nat.clog 2 (K_rep * n) := by omega
        have hpow_lt : 2 ^ t < K_rep * n := by
          by_contra hge
          push Not at hge
          have hle := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
          omega
        rw [pow_succ']
        omega
    exact_mod_cast (by simpa [mul_assoc] using hm_nat : (2 ^ m : ℕ) ≤ 2 * K_rep * n)
  have hm_ge1 : 1 ≤ m := by
    dsimp [m]
    have hgt1 : 1 < K_rep * n := by nlinarith only [hK, hn16]
    by_contra hm0
    have hm_zero : Nat.clog 2 (K_rep * n) = 0 := by omega
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) (K_rep * n)
    rw [hm_zero, pow_zero] at hpow
    omega
  have hm_le_4logn : (m : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have he1_gt2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
      have h2e : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        by_contra hge
        push Not at hge
        have hc : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hge 2
        rw [hsq] at hc
        linarith only [Real.exp_one_lt_d9, hc]
      have h := Real.log_le_log (Real.exp_pos _) h2e.le
      rwa [Real.log_exp] at h
    have hlog2m : (m : ℝ) * Real.log 2 ≤ Real.log (2 * (K_rep : ℝ) * (n : ℝ)) := by
      have hpow_le : Real.exp ((m : ℝ) * Real.log 2) ≤ 2 * (K_rep : ℝ) * (n : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        exact hm_pow_le
      have h := Real.log_le_log (Real.exp_pos _) hpow_le
      rwa [Real.log_exp] at h
    have hlog2Kn : Real.log (2 * (K_rep : ℝ) * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have hKp : (0 : ℝ) < (K_rep : ℝ) := by exact_mod_cast hK
      rw [Real.log_mul (by positivity) hn_pos.ne']
      have hL2K : Real.log (2 * (K_rep : ℝ)) + 16 ≤ u :=
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hLthr_le_u
      have hu_le_logn : u ≤ Real.log (n : ℝ) := by
        have h1 : Real.log (n : ℝ) ≥ 1 := hlogn_gt1.le
        have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log (n : ℝ))
        linarith only [hsub]
      linarith only [hL2K, hu_le_logn]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hmul : (m : ℝ) * (1 / 2) ≤ (m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge hm_nn
    linarith only [hmul, hlog2m, hlog2Kn]
  have hcard_eq : (M_w : ℝ) = (2 ^ m : ℝ) * ((2 : ℝ) ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s)) ^ (2 * r) := by
    have hc := (AKS87ExpanderWalkHittingCore.aks87_cube_walk_hitting m s (2 * r) Finset.univ).2
    have hMw : M_w = 2 ^ m * (2 ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s)) ^ (2 * r) := by
      simpa [M_w, pow_add, pow_mul, mul_assoc] using hc
    exact_mod_cast hMw
  have hstep_base_le : (2 : ℝ) ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s) ≤
      64 * (2 : ℝ) ^ (2 * s) * (Real.log (n : ℝ)) ^ 2 := by
    have h2mlog : (2 ^ (Nat.log 2 m + 1) : ℕ) ≤ 2 * m := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have h2mlog_r : (2 : ℝ) ^ (Nat.log 2 m + 1) ≤ 8 * Real.log (n : ℝ) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 m + 1) ≤ 2 * (m : ℝ) := by exact_mod_cast h2mlog
      linarith only [h1, hm_le_4logn]
    have hsplit : (2 : ℝ) ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s) =
        ((2 : ℝ) ^ (Nat.log 2 m + 1) * (2 : ℝ) ^ s) ^ 2 := by
      unfold AKS87ExpanderWalkHittingCore.labelBits
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; omega
    rw [hsplit]
    have hmul : (2 : ℝ) ^ (Nat.log 2 m + 1) * (2 : ℝ) ^ s ≤ 8 * Real.log (n : ℝ) * (2 : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right h2mlog_r (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    calc ((2 : ℝ) ^ (Nat.log 2 m + 1) * (2 : ℝ) ^ s) ^ 2
        ≤ (8 * Real.log (n : ℝ) * (2 : ℝ) ^ s) ^ 2 := hsq
      _ = 64 * (2 : ℝ) ^ (2 * s) * (Real.log (n : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm s 2]; ring
  have h2pow_le : (2 : ℝ) ^ (2 * r + 1) + 1 ≤ 3 * (2 : ℝ) ^ (2 * r) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := one_le_pow₀ (by norm_num)
    rw [pow_succ']
    linarith only [h1]
  have hprod_le : (M_w : ℝ) * ((2 : ℝ) ^ (2 * r + 1) + 1) ≤
      6 * (K_rep : ℝ) * (n : ℝ) * (C₁ * (Real.log (n : ℝ)) ^ 2) ^ (2 * r) := by
    rw [hcard_eq]
    have hstep2 : (2 : ℝ) ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s) * 2 ≤
        C₁ * (Real.log (n : ℝ)) ^ 2 := by
      dsimp [C₁]; linarith only [hstep_base_le]
    have hpow2r : ((2 : ℝ) ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s)) ^ (2 * r) * (2 : ℝ) ^ (2 * r) ≤
        (C₁ * (Real.log (n : ℝ)) ^ 2) ^ (2 * r) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hstep2 (2 * r)
    calc (2 ^ m : ℝ) * ((2 : ℝ) ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s)) ^ (2 * r) *
          ((2 : ℝ) ^ (2 * r + 1) + 1)
        ≤ (2 * (K_rep : ℝ) * (n : ℝ)) *
            ((2 : ℝ) ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s)) ^ (2 * r) *
            (3 * (2 : ℝ) ^ (2 * r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hm_pow_le (by positivity)) h2pow_le (by positivity)
            (by positivity)
      _ = 6 * (K_rep : ℝ) * (n : ℝ) *
            (((2 : ℝ) ^ (2 * AKS87ExpanderWalkHittingCore.labelBits m s)) ^ (2 * r) * (2 : ℝ) ^ (2 * r)) := by
          ring
      _ ≤ 6 * (K_rep : ℝ) * (n : ℝ) * (C₁ * (Real.log (n : ℝ)) ^ 2) ^ (2 * r) :=
          mul_le_mul_of_nonneg_left hpow2r (by positivity)
  have hpowC_eq : (C₁ * (Real.log (n : ℝ)) ^ 2) ^ (2 * r) =
      Real.exp ((2 * (r : ℝ)) * (Real.log C₁ + 2 * u)) := by
    have hlog_pos : 0 < C₁ * (Real.log (n : ℝ)) ^ 2 := by positivity
    rw [← Real.exp_log hlog_pos, ← Real.exp_nat_mul]
    congr 1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hC1_log_nn : 0 ≤ Real.log C₁ := Real.log_nonneg hC1_ge1
  have hexp_arg_le : (2 * (r : ℝ)) * (Real.log C₁ + 2 * u) ≤
      2 * B * Real.log C₁ + (D_exp * u) * u := by
    have h2r : (2 * (r : ℝ)) ≤ 2 * A * u + 2 * B := by linarith only [hr_ub]
    have hlin : (2 * A * u + 2 * B) * (Real.log C₁ + 2 * u) =
        2 * B * Real.log C₁ + (4 * A * u + (2 * A * Real.log C₁ + 4 * B)) * u := by ring
    have hcoef_u : 2 * A * Real.log C₁ + 4 * B ≤ u := by
      have h1 : 2 * A * Real.log C₁ + 4 * B + 1 ≤ u :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hLthr_le_u
      linarith only [h1]
    have hprod_mul := mul_le_mul_of_nonneg_right h2r (by positivity : 0 ≤ Real.log C₁ + 2 * u)
    have hrhs_le : (4 * A * u + (2 * A * Real.log C₁ + 4 * B)) * u ≤ (4 * A * u + u) * u :=
      mul_le_mul_of_nonneg_right (by linarith only [hcoef_u]) hu_pos.le
    have hDe : (4 * A * u + u) * u = (D_exp * u) * u := by dsimp [D_exp]; ring
    linarith only [hprod_mul, hlin, hrhs_le, hDe]
  have hpowC_le : (C₁ * (Real.log (n : ℝ)) ^ 2) ^ (2 * r) ≤
      Real.exp (2 * B * Real.log C₁) * (Real.log (n : ℝ)) ^ (D_exp * u) := by
    rw [hpowC_eq]
    calc Real.exp ((2 * (r : ℝ)) * (Real.log C₁ + 2 * u))
        ≤ Real.exp (2 * B * Real.log C₁ + (D_exp * u) * u) := Real.exp_le_exp.mpr hexp_arg_le
      _ = Real.exp (2 * B * Real.log C₁) * Real.exp ((D_exp * u) * u) := Real.exp_add _ _
      _ = Real.exp (2 * B * Real.log C₁) * (Real.log (n : ℝ)) ^ (D_exp * u) := by
          congr 1; rw [Real.rpow_def_of_pos (by positivity), mul_comm u (D_exp * u)]
  have hfirst : (M_w : ℝ) * ((2 : ℝ) ^ (2 * r + 1) + 1) ≤
      C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * u) := by
    calc (M_w : ℝ) * ((2 : ℝ) ^ (2 * r + 1) + 1)
        ≤ 6 * (K_rep : ℝ) * (n : ℝ) * (C₁ * (Real.log (n : ℝ)) ^ 2) ^ (2 * r) := hprod_le
      _ ≤ 6 * (K_rep : ℝ) * (n : ℝ) *
            (Real.exp (2 * B * Real.log C₁) * (Real.log (n : ℝ)) ^ (D_exp * u)) :=
          mul_le_mul_of_nonneg_left hpowC_le (by positivity)
      _ = C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * u) := by dsimp [C_fac]; ring
  refine ⟨hfirst, ?_⟩
  have hDe_part : D_exp * u * u ≤ (delta / 2) * Real.log (n : ℝ) := by
    have hLDe : 12 * D_exp / delta + 1 ≤ u :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hLthr_le_u
    have h12 : 12 * D_exp ≤ delta * u := by
      have h1 : 12 * D_exp / delta ≤ u := by linarith only [hLDe]
      have h2 := (div_le_iff₀ hdelta).mp h1
      linarith only [h2, show u * delta = delta * u by ring]
    have h6 : 6 * D_exp * u ^ 2 ≤ (delta / 2) * u ^ 3 := by
      have := mul_le_mul_of_nonneg_right h12 (sq_nonneg u)
      linarith only [this]
    have hlog6 : (delta / 2) * (u ^ 3 / 6) ≤ (delta / 2) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlogn_ge_u3 (by positivity)
    linarith only [h6, hlog6]
  have hC0_part : Real.log (C₀ * C_fac) ≤ (delta / 2) * Real.log (n : ℝ) := by
    have hLC : 2 * (Real.log (C₀ * C_fac) + 1) / delta + 1 ≤ u :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hLthr_le_u
    have h1 : 2 * (Real.log (C₀ * C_fac) + 1) ≤ delta * u := by
      have hdiv : 2 * (Real.log (C₀ * C_fac) + 1) / delta ≤ u := by linarith only [hLC]
      have h2 := (div_le_iff₀ hdelta).mp hdiv
      linarith only [h2, show u * delta = delta * u by ring]
    have hu_le_logn : u ≤ Real.log (n : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log (n : ℝ))
      linarith only [hsub]
    have hmul : delta * u ≤ delta * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hu_le_logn hdelta.le
    linarith only [h1, hmul]
  have hsum_exp : Real.log (C₀ * C_fac) + D_exp * u * u ≤ delta * Real.log (n : ℝ) := by
    linarith only [hDe_part, hC0_part]
  calc C₀ * ((M_w : ℝ) * ((2 : ℝ) ^ (2 * r + 1) + 1))
      ≤ C₀ * (C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * u)) :=
        mul_le_mul_of_nonneg_left hfirst hC0.le
    _ = (n : ℝ) * Real.exp (Real.log (C₀ * C_fac) + D_exp * u * u) := by
        rw [Real.exp_add, Real.exp_log (mul_pos hC0 hCfac_pos),
          Real.rpow_def_of_pos (by positivity), mul_comm u (D_exp * u)]; ring
    _ ≤ (n : ℝ) * Real.exp (delta * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_exp) hn_pos.le
    _ = (n : ℝ) ^ (1 + delta) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_def_of_pos hn_pos, mul_comm delta]

/-- **Depth-2 Expander-Walk Amplifier Theorem (`expander_amp_depth2_theorem`):**
For constant `ε ∈ (0, 1/2)`, `k ≥ 1`, and `δ > 0`, constructs uniform-style depth-2 `AND-OR`
multi-output chains `C : LayeredMonoChain n 2 true M_w` amplifying `MajZero n eps` to
`MajZero M_w (1 / (ln n)^k)` and `MajOne n eps` to `MajOne M_w (1 / (ln n)^k)`, with both
polylogarithmic `Õ(n)` and `n^{1 + δ}` gate-count bounds. -/
theorem expander_amp_depth2_theorem {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) (delta : ℝ) (hdelta : 0 < delta) :
    ∃ (N₀ : ℕ) (C_fac D_exp : ℝ), 16 ≤ N₀ ∧ 0 < C_fac ∧ 0 ≤ D_exp ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (M_w : ℕ) (C : LayeredMonoChain n 2 true M_w),
          0 < M_w ∧
          (C.gateCount : ℝ) ≤
            C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ))) ∧
          (C.gateCount : ℝ) ≤ (n : ℝ) ^ (1 + delta) ∧
          (M_w : ℝ) ≤ (n : ℝ) ^ (1 + delta) ∧
          (∀ x : BoolVec n, MajZero n eps x →
            MajZero M_w (1 / (Real.log (n : ℝ)) ^ k) (C.eval x)) ∧
          (∀ x : BoolVec n, MajOne n eps x →
            MajOne M_w (1 / (Real.log (n : ℝ)) ^ k) (C.eval x)) := by
  let gap : ℝ := 1 / 2 - eps
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith only [heps_half]
  let K_rep : ℕ := Nat.ceil (1 / gap) + 1
  have hK_ge1 : 1 ≤ K_rep := by omega
  let s : ℕ := Nat.clog 2 (Nat.ceil (4 / gap)) + 1
  let lam : ℝ := 1 / (2 : ℝ) ^ s
  have hlam_pos : 0 < lam := by positivity
  have hlam_le_gap4 : lam ≤ gap / 4 := by
    have h4gap : 4 / gap ≤ (Nat.ceil (4 / gap) : ℝ) := Nat.le_ceil _
    have hpow : Nat.ceil (4 / gap) ≤ 2 ^ s := by
      have h1 : Nat.ceil (4 / gap) ≤ 2 ^ Nat.clog 2 (Nat.ceil (4 / gap)) :=
        Nat.le_pow_clog (by decide) _
      have h2 : 2 ^ Nat.clog 2 (Nat.ceil (4 / gap)) ≤ 2 ^ s :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact h1.trans h2
    have hpow_r : 4 / gap ≤ (2 : ℝ) ^ s := h4gap.trans (by exact_mod_cast hpow)
    dsimp [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul := (div_le_iff₀ hgap_pos).mp h4gap
    have h4g : 4 ≤ (2 : ℝ) ^ s * gap := (div_le_iff₀ hgap_pos).mp hpow_r
    linarith only [h4g, show (2 : ℝ) ^ s * gap = gap * (2 : ℝ) ^ s by ring]
  have hlam_lt1 : lam < 1 := by
    have : gap / 4 < 1 := by dsimp [gap]; linarith only [heps0]
    linarith only [hlam_le_gap4, this]
  let eps_ch : ℝ := gap / 4
  have heps_ch_pos : 0 < eps_ch := by dsimp [eps_ch]; linarith only [hgap_pos]
  have heps_ch_le1 : eps_ch ≤ 1 := by dsimp [eps_ch, gap]; linarith only [heps0]
  let denom : ℝ := (1 - (1 / 2 - gap / 4)) * eps_ch ^ 2
  have hgap_le_half : gap ≤ 1 / 2 := by dsimp [gap]; linarith only [heps0]
  have hdenom_pos : 0 < denom := by
    have h1 : 0 < 1 - (1 / 2 - gap / 4) := by linarith only [hgap_pos]
    dsimp [denom]
    exact mul_pos h1 (pow_pos heps_ch_pos 2)
  let A : ℝ := (k : ℝ) / denom
  let B : ℝ := Real.log 2 / denom + 1
  obtain ⟨N₀, C_fac, D_exp, hN16, hCfac_pos, hD_nn, hsz⟩ :=
    expander_walk_size_bounds K_rep s hK_ge1 (A := A) (B := B) (C₀ := 1)
      (by positivity) (by positivity) one_pos delta hdelta
  refine ⟨N₀, C_fac, D_exp, hN16, hCfac_pos, hD_nn, fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hN16 hn)
    have he2 : Real.exp 2 < 16 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith only [h1, Real.exp_pos 1]
    have h := Real.log_le_log (Real.exp_pos 2) (he2.le.trans hn16)
    rw [Real.log_exp] at h
    linarith only [h]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_gt1]
  have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn_gt1.le
  let r : ℕ := Nat.ceil ((k : ℝ) * Real.log (Real.log (n : ℝ)) / denom)
  have hr_ub : (r : ℝ) ≤ A * Real.log (Real.log (n : ℝ)) + B := by
    have harg_nn : 0 ≤ (k : ℝ) * Real.log (Real.log (n : ℝ)) / denom := by positivity
    have hc := Nat.ceil_lt_add_one harg_nn
    have hB1 : 1 ≤ B := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hdiv_nn : 0 ≤ Real.log 2 / denom := div_nonneg hlog2_nn hdenom_pos.le
      dsimp [B]; linarith only [hdiv_nn]
    dsimp [A]; linarith only [hc, hB1, show (k : ℝ) * Real.log (Real.log (n : ℝ)) / denom =
      (k : ℝ) / denom * Real.log (Real.log (n : ℝ)) by ring]
  let m : ℕ := Nat.clog 2 (K_rep * n)
  let res := expanderWalkAmpChain hn_pos m s r
  have hspec := expanderWalkAmpChain_spec hn_pos m s r
  let ℓ := AKS87ExpanderWalkHittingCore.labelBits m s
  let G := AKS87ExpanderWalkHittingCore.cubeExpander m ℓ
  let W := WalkTuple m s r
  let eW := walkTupleEquiv m s r
  let eC := cubeIdxEquiv m
  have hM_eq : res.1 = Fintype.card W := hspec.1
  have hMw_pos : 0 < res.1 := by
    rw [hM_eq]
    have hc := (AKS87ExpanderWalkHittingCore.aks87_cube_walk_hitting m s (2 * r) Finset.univ).2
    have hcw : Fintype.card W = 2 ^ (m + 2 * ℓ * (2 * r)) := by
      simpa [W, ℓ] using hc
    rw [hcw]; positivity
  obtain ⟨hsz1, hsz2⟩ := hsz n r hn hr_ub
  have hgc_le : (res.2.gateCount : ℝ) ≤ (Fintype.card W : ℝ) * ((2 : ℝ) ^ (2 * r + 1) + 1) := by
    exact_mod_cast hspec.2.1
  have hM_le_gc : (res.1 : ℝ) ≤ (res.2.gateCount : ℝ) :=
    by exact_mod_cast res.2.outWidth_le_gateCount
  have hsz2' : (res.2.gateCount : ℝ) ≤ (n : ℝ) ^ (1 + delta) := by
    dsimp [W, ℓ] at hgc_le
    linarith only [hgc_le, hsz2]
  refine ⟨res.1, res.2, hMw_pos, hgc_le.trans hsz1, hsz2', hM_le_gc.trans hsz2', ?_, ?_⟩
  · -- Soundness on `MajZero`:
    intro x hx
    let B₀ : Finset (AKS87ExpanderWalkHittingCore.Cube m) :=
      Finset.univ.filter (fun v => x (wrapIdx hn_pos (eC v)) = true)
    have hK_dens : (1 + 1 / (K_rep : ℝ)) * (((Finset.univ.filter fun i : Fin n => x i = true).card : ℝ) / (n : ℝ)) ≤
        1 / 2 - gap / 2 := by
      have hcnt : ((Finset.univ.filter fun i : Fin n => x i = true).card : ℝ) / (n : ℝ) ≤ eps := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        simpa [MajZero, hamWeight] using hx
      have hK_gt : 1 / gap ≤ (K_rep : ℝ) := by
        have := Nat.le_ceil (1 / gap)
        have hlt : (Nat.ceil (1 / gap) : ℝ) ≤ (K_rep : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / gap) ≤ K_rep)
        exact this.trans hlt
      have h1K : 1 / (K_rep : ℝ) ≤ gap := by
        rw [div_le_iff₀ (by exact_mod_cast hK_ge1 : (0 : ℝ) < K_rep)]
        have := (div_le_iff₀ hgap_pos).mp hK_gt
        linarith only [this]
      have h1 : (1 + 1 / (K_rep : ℝ)) * eps ≤ eps + gap / 2 := by
        have hmul : (1 / (K_rep : ℝ)) * eps ≤ gap * (1 / 2) :=
          mul_le_mul h1K heps_half.le heps0.le hgap_pos.le
        linarith only [hmul]
      have hprod := mul_le_mul_of_nonneg_left hcnt (by positivity : 0 ≤ 1 + 1 / (K_rep : ℝ))
      dsimp [gap] at h1 ⊢
      linarith only [hprod, h1]
    have hKN : K_rep * n ≤ 2 ^ m := Nat.le_pow_clog (by decide) _
    have hdens_le : AKS87ExpanderWalkHittingCore.density B₀ ≤ 1 / 2 - gap / 2 := by
      have hwr := wrapEquiv_density_le hn_pos hK_ge1 hKN eC x true
      exact hwr.trans hK_dens
    have hG_spec := (AKS87ExpanderWalkHittingCore.cubeExpander_small_lambda m s).1
    have hch := AKS87ExpanderChernoffCore.aks87_expander_chernoff hG_spec hlam_lt1.le (2 * r)
      (fun _ => B₀) (fun _ => hdens_le) heps_ch_pos.le heps_ch_le1
    have hexp_bound : Real.exp (-((1 - ((1 / 2 - gap / 2) + lam)) * eps_ch ^ 2 * ((2 * r : ℕ) + 1))) ≤
        1 / (Real.log (n : ℝ)) ^ k := by
      have hβlam : (1 / 2 - gap / 2) + lam ≤ 1 / 2 - gap / 4 := by
        dsimp [lam]; linarith only [hlam_le_gap4]
      have hcomp1 : denom ≤ (1 - ((1 / 2 - gap / 2) + lam)) * eps_ch ^ 2 := by
        have h1 : 1 - (1 / 2 - gap / 4) ≤ 1 - ((1 / 2 - gap / 2) + lam) := by linarith only [hβlam]
        dsimp [denom]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hr_lb : (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤ denom * ((2 * r : ℕ) + 1) := by
        have h1 : (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (r : ℝ) * denom :=
          (div_le_iff₀ hdenom_pos).mp (Nat.le_ceil ((k : ℝ) * Real.log (Real.log (n : ℝ)) / denom))
        have h2 : (r : ℝ) ≤ ((2 * r : ℕ) : ℝ) + 1 := by
          push_cast; linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
        have h1' : (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤ denom * (r : ℝ) := by
          linarith only [h1, show (r : ℝ) * denom = denom * (r : ℝ) by ring]
        exact h1'.trans (mul_le_mul_of_nonneg_left h2 hdenom_pos.le)
      have harg_ge : (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          (1 - ((1 / 2 - gap / 2) + lam)) * eps_ch ^ 2 * ((2 * r : ℕ) + 1) := by
        calc (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤ denom * ((2 * r : ℕ) + 1) := hr_lb
          _ ≤ (1 - ((1 / 2 - gap / 2) + lam)) * eps_ch ^ 2 * ((2 * r : ℕ) + 1) :=
              mul_le_mul_of_nonneg_right hcomp1 (by positivity)
      have hexp_le := Real.exp_le_exp.mpr (neg_le_neg harg_ge)
      have hrhs : Real.exp (-((k : ℝ) * Real.log (Real.log (n : ℝ)))) = 1 / (Real.log (n : ℝ)) ^ k := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith only [hlogn_gt1]), one_div]
      exact hexp_le.trans_eq hrhs
    have hthr_le : AKS87ExpanderChernoffCore.thresholdProb G (2 * r) (fun _ => B₀)
        (((1 / 2 - gap / 2) + lam + eps_ch) * ((2 * r : ℕ) + 1)) ≤
        1 / (Real.log (n : ℝ)) ^ k :=
      hch.trans hexp_bound
    have havg_le : AKS87ExpanderWalkHittingCore.avg (fun p : W =>
        if res.2.eval x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩ = true
        then (1 : ℝ) else 0) ≤
        AKS87ExpanderChernoffCore.thresholdProb G (2 * r) (fun _ => B₀)
          (((1 / 2 - gap / 2) + lam + eps_ch) * ((2 * r : ℕ) + 1)) := by
      unfold AKS87ExpanderChernoffCore.thresholdProb
      apply AKS87ExpanderWalkHittingCore.avg_mono
      intro p
      split_ifs with hp1 hp2 hp2
      · exact le_rfl
      · exfalso
        have hev := (hspec.2.2 x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩).mp
          (by simpa using hp1)
        have hfin : (⟨(eW p).val, Nat.lt_of_lt_of_eq
            (Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm)
            (expanderWalkAmpChain_outW hn_pos m s r)⟩ : Fin (Fintype.card W)) = eW p :=
          Fin.ext rfl
        have hep : (walkTupleEquiv m s r).symm ⟨(eW p).val, Nat.lt_of_lt_of_eq
            (Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm)
            (expanderWalkAmpChain_outW hn_pos m s r)⟩ = p := by
          rw [hfin, eW.symm_apply_apply]
        have hh : ((2 * r : ℕ) + 1 : ℝ) / 2 ≤
            AKS87ExpanderChernoffCore.hitSum (fun _ => B₀)
              (AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2) := by
          rw [AKS87ExpanderChernoffCore.hitSum_eq_card]
          have hcard_eq : (Finset.univ.filter fun i : Fin (2 * r + 1) =>
              AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2 i ∈ B₀).card =
              (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
                x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
                  p.1 p.2 idx))) = true).card := by
            congr 1; ext idx; simp [B₀]
          rw [hcard_eq]
          rw [hep] at hev
          have hcast : ((r + 1 : ℕ) : ℝ) ≤
              ((Finset.univ.filter fun idx : Fin (2 * r + 1) =>
                x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
                  p.1 p.2 idx))) = true).card : ℝ) := by
            exact_mod_cast hev
          push_cast at hcast ⊢
          linarith only [hcast]
        have hth : ((1 / 2 - gap / 2) + lam + eps_ch) * ((2 * r : ℕ) + 1) ≤
            ((2 * r : ℕ) + 1 : ℝ) / 2 := by
          have hcoef : (1 / 2 - gap / 2) + lam + eps_ch ≤ 1 / 2 := by
            dsimp [eps_ch]; linarith only [hlam_le_gap4]
          have h1 := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ (2 * r : ℕ) + 1)
          linarith only [h1]
        exact hp2 (hth.trans hh)
      · norm_num
      · exact le_rfl
    have hhw_eq : (hamWeight (res.2.eval x) : ℝ) / (res.1 : ℝ) =
        AKS87ExpanderWalkHittingCore.avg (fun p : W =>
          if res.2.eval x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩ = true
          then (1 : ℝ) else 0) := by
      unfold AKS87ExpanderWalkHittingCore.avg hamWeight
      have hcard_num : (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = true).card =
          (Finset.univ.filter fun p : W =>
            res.2.eval x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩ = true).card := by
        refine Finset.card_bij
          (fun w _ => eW.symm ⟨w.val, Nat.lt_of_lt_of_eq w.isLt hM_eq⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have heq : (⟨(eW (eW.symm ⟨w.val, Nat.lt_of_lt_of_eq w.isLt hM_eq⟩)).val,
              Nat.lt_of_lt_of_eq (eW _).isLt hM_eq.symm⟩ : Fin res.1) = w := by
            apply Fin.ext; simp [eW.apply_symm_apply]
          rwa [heq]
        · intro w₁ _ w₂ _ h
          have h' := congrArg eW h
          simp only [eW.apply_symm_apply] at h'
          exact Fin.ext (congrArg (fun u : Fin (Fintype.card W) => u.val) h')
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ?_⟩
          have hfin : (⟨(eW p).val, Nat.lt_of_lt_of_eq
              (Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm) hM_eq⟩ : Fin (Fintype.card W)) =
              eW p := Fin.ext rfl
          rw [hfin, eW.symm_apply_apply]
      rw [hcard_num, Finset.sum_boole]
      congr 1
      exact_mod_cast hM_eq
    unfold MajZero
    rw [← div_le_iff₀ (by exact_mod_cast hMw_pos : (0 : ℝ) < (res.1 : ℝ))]
    exact hhw_eq ▸ havg_le.trans hthr_le
  · -- Soundness on `MajOne`:
    intro x hx
    let B₁ : Finset (AKS87ExpanderWalkHittingCore.Cube m) :=
      Finset.univ.filter (fun v => x (wrapIdx hn_pos (eC v)) = false)
    have hK_dens : (1 + 1 / (K_rep : ℝ)) * (((Finset.univ.filter fun i : Fin n => x i = false).card : ℝ) / (n : ℝ)) ≤
        1 / 2 - gap / 2 := by
      have hzeros : ((n - hamWeight x : ℕ) : ℝ) ≤ eps * (n : ℝ) := (majOne_iff_zeros_le x).mp hx
      have hcard_f : (Finset.univ.filter fun i : Fin n => x i = false).card = n - hamWeight x := by
        unfold hamWeight
        have hpart : (Finset.univ.filter fun i : Fin n => x i = true).card +
            (Finset.univ.filter fun i : Fin n => x i = false).card = n := by
          have hu : (Finset.univ.filter fun i : Fin n => x i = true) ∪
              (Finset.univ.filter fun i : Fin n => x i = false) = Finset.univ := by
            ext i; cases h : x i <;> simp [h]
          have hd : Disjoint (Finset.univ.filter fun i : Fin n => x i = true)
              (Finset.univ.filter fun i : Fin n => x i = false) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        omega
      have hcnt : ((Finset.univ.filter fun i : Fin n => x i = false).card : ℝ) / (n : ℝ) ≤ eps := by
        rw [hcard_f, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        exact hzeros
      have hK_gt : 1 / gap ≤ (K_rep : ℝ) := by
        have := Nat.le_ceil (1 / gap)
        have hlt : (Nat.ceil (1 / gap) : ℝ) ≤ (K_rep : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / gap) ≤ K_rep)
        exact this.trans hlt
      have h1K : 1 / (K_rep : ℝ) ≤ gap := by
        rw [div_le_iff₀ (by exact_mod_cast hK_ge1 : (0 : ℝ) < K_rep)]
        have := (div_le_iff₀ hgap_pos).mp hK_gt
        linarith only [this]
      have h1 : (1 + 1 / (K_rep : ℝ)) * eps ≤ eps + gap / 2 := by
        have hmul : (1 / (K_rep : ℝ)) * eps ≤ gap * (1 / 2) :=
          mul_le_mul h1K heps_half.le heps0.le hgap_pos.le
        linarith only [hmul]
      have hprod := mul_le_mul_of_nonneg_left hcnt (by positivity : 0 ≤ 1 + 1 / (K_rep : ℝ))
      dsimp [gap] at h1 ⊢
      linarith only [hprod, h1]
    have hKN : K_rep * n ≤ 2 ^ m := Nat.le_pow_clog (by decide) _
    have hdens_le : AKS87ExpanderWalkHittingCore.density B₁ ≤ 1 / 2 - gap / 2 :=
      (wrapEquiv_density_le hn_pos hK_ge1 hKN eC x false).trans hK_dens
    have hG_spec := (AKS87ExpanderWalkHittingCore.cubeExpander_small_lambda m s).1
    have hch := AKS87ExpanderChernoffCore.aks87_expander_chernoff hG_spec hlam_lt1.le (2 * r)
      (fun _ => B₁) (fun _ => hdens_le) heps_ch_pos.le heps_ch_le1
    have hexp_bound : Real.exp (-((1 - ((1 / 2 - gap / 2) + lam)) * eps_ch ^ 2 * ((2 * r : ℕ) + 1))) ≤
        1 / (Real.log (n : ℝ)) ^ k := by
      have hβlam : (1 / 2 - gap / 2) + lam ≤ 1 / 2 - gap / 4 := by
        dsimp [lam]; linarith only [hlam_le_gap4]
      have hcomp1 : denom ≤ (1 - ((1 / 2 - gap / 2) + lam)) * eps_ch ^ 2 := by
        have h1 : 1 - (1 / 2 - gap / 4) ≤ 1 - ((1 / 2 - gap / 2) + lam) := by linarith only [hβlam]
        dsimp [denom]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have hr_lb : (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤ denom * ((2 * r : ℕ) + 1) := by
        have h1 : (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (r : ℝ) * denom :=
          (div_le_iff₀ hdenom_pos).mp (Nat.le_ceil ((k : ℝ) * Real.log (Real.log (n : ℝ)) / denom))
        have h2 : (r : ℝ) ≤ ((2 * r : ℕ) : ℝ) + 1 := by
          push_cast; linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
        have h1' : (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤ denom * (r : ℝ) := by
          linarith only [h1, show (r : ℝ) * denom = denom * (r : ℝ) by ring]
        exact h1'.trans (mul_le_mul_of_nonneg_left h2 hdenom_pos.le)
      have harg_ge : (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          (1 - ((1 / 2 - gap / 2) + lam)) * eps_ch ^ 2 * ((2 * r : ℕ) + 1) := by
        calc (k : ℝ) * Real.log (Real.log (n : ℝ)) ≤ denom * ((2 * r : ℕ) + 1) := hr_lb
          _ ≤ (1 - ((1 / 2 - gap / 2) + lam)) * eps_ch ^ 2 * ((2 * r : ℕ) + 1) :=
              mul_le_mul_of_nonneg_right hcomp1 (by positivity)
      have hexp_le := Real.exp_le_exp.mpr (neg_le_neg harg_ge)
      have hrhs : Real.exp (-((k : ℝ) * Real.log (Real.log (n : ℝ)))) = 1 / (Real.log (n : ℝ)) ^ k := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith only [hlogn_gt1]), one_div]
      exact hexp_le.trans_eq hrhs
    have hthr_le : AKS87ExpanderChernoffCore.thresholdProb G (2 * r) (fun _ => B₁)
        (((1 / 2 - gap / 2) + lam + eps_ch) * ((2 * r : ℕ) + 1)) ≤
        1 / (Real.log (n : ℝ)) ^ k :=
      hch.trans hexp_bound
    have havg_le : AKS87ExpanderWalkHittingCore.avg (fun p : W =>
        if res.2.eval x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩ = false
        then (1 : ℝ) else 0) ≤
        AKS87ExpanderChernoffCore.thresholdProb G (2 * r) (fun _ => B₁)
          (((1 / 2 - gap / 2) + lam + eps_ch) * ((2 * r : ℕ) + 1)) := by
      unfold AKS87ExpanderChernoffCore.thresholdProb
      apply AKS87ExpanderWalkHittingCore.avg_mono
      intro p
      split_ifs with hp1 hp2 hp2
      · exact le_rfl
      · exfalso
        have hnt : ¬ res.2.eval x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩ =
            true := by
          rw [hp1]; decide
        have hev_not : ¬ r + 1 ≤ (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
            x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
              p.1 p.2 idx))) = true).card := by
          intro hle
          have hfin : (⟨(eW p).val, Nat.lt_of_lt_of_eq
              (Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm)
              (expanderWalkAmpChain_outW hn_pos m s r)⟩ : Fin (Fintype.card W)) = eW p :=
            Fin.ext rfl
          have hep : (walkTupleEquiv m s r).symm ⟨(eW p).val, Nat.lt_of_lt_of_eq
              (Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm)
              (expanderWalkAmpChain_outW hn_pos m s r)⟩ = p := by
            rw [hfin, eW.symm_apply_apply]
          have hspec_p := hspec.2.2 x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩
          rw [hep] at hspec_p
          exact hnt (hspec_p.mpr hle)
        have hpart : (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
            x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
              p.1 p.2 idx))) = true).card +
            (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
              AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2 idx ∈ B₁).card = 2 * r + 1 := by
          have hrew : (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
              AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2 idx ∈ B₁) =
              Finset.univ.filter fun idx : Fin (2 * r + 1) =>
                x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
                  p.1 p.2 idx))) = false := by
            ext idx; simp [B₁]
          rw [hrew]
          have hu : (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
              x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
                p.1 p.2 idx))) = true) ∪
              (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
                x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
                  p.1 p.2 idx))) = false) = Finset.univ := by
            ext idx; cases h : x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
              p.1 p.2 idx))) <;> simp [h]
          have hd : Disjoint (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
              x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
                p.1 p.2 idx))) = true)
              (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
                x (wrapIdx hn_pos (eC (AKS87ExpanderWalkHittingCore.walkPath G (2 * r)
                  p.1 p.2 idx))) = false) := by
            rw [Finset.disjoint_left]; intro idx h1 h2
            simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have hz_ge : r + 1 ≤ (Finset.univ.filter fun idx : Fin (2 * r + 1) =>
            AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2 idx ∈ B₁).card := by omega
        have hh : ((2 * r : ℕ) + 1 : ℝ) / 2 ≤
            AKS87ExpanderChernoffCore.hitSum (fun _ => B₁)
              (AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2) := by
          rw [AKS87ExpanderChernoffCore.hitSum_eq_card]
          have hcast : ((r + 1 : ℕ) : ℝ) ≤
              ((Finset.univ.filter fun idx : Fin (2 * r + 1) =>
                AKS87ExpanderWalkHittingCore.walkPath G (2 * r) p.1 p.2 idx ∈ B₁).card : ℝ) := by
            exact_mod_cast hz_ge
          push_cast at hcast ⊢
          linarith only [hcast]
        have hth : ((1 / 2 - gap / 2) + lam + eps_ch) * ((2 * r : ℕ) + 1) ≤
            ((2 * r : ℕ) + 1 : ℝ) / 2 := by
          have hcoef : (1 / 2 - gap / 2) + lam + eps_ch ≤ 1 / 2 := by
            dsimp [eps_ch]; linarith only [hlam_le_gap4]
          have h1 := mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℝ) ≤ (2 * r : ℕ) + 1)
          linarith only [h1]
        exact hp2 (hth.trans hh)
      · norm_num
      · exact le_rfl
    have hhw_eq : ((res.1 - hamWeight (res.2.eval x) : ℕ) : ℝ) / (res.1 : ℝ) =
        AKS87ExpanderWalkHittingCore.avg (fun p : W =>
          if res.2.eval x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩ = false
          then (1 : ℝ) else 0) := by
      have hcard_f : (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = false).card =
          res.1 - hamWeight (res.2.eval x) := by
        unfold hamWeight
        have hpart : (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = true).card +
            (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = false).card = res.1 := by
          have hu : (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = true) ∪
              (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = false) = Finset.univ := by
            ext w; cases h : res.2.eval x w <;> simp [h]
          have hd : Disjoint (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = true)
              (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = false) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hcard_f]
      unfold AKS87ExpanderWalkHittingCore.avg
      have hcard_num : (Finset.univ.filter fun w : Fin res.1 => res.2.eval x w = false).card =
          (Finset.univ.filter fun p : W =>
            res.2.eval x ⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩ = false).card := by
        refine Finset.card_bij
          (fun w _ => eW.symm ⟨w.val, Nat.lt_of_lt_of_eq w.isLt hM_eq⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have heq : (⟨(eW (eW.symm ⟨w.val, Nat.lt_of_lt_of_eq w.isLt hM_eq⟩)).val,
              Nat.lt_of_lt_of_eq (eW _).isLt hM_eq.symm⟩ : Fin res.1) = w := by
            apply Fin.ext; simp [eW.apply_symm_apply]
          rwa [heq]
        · intro w₁ _ w₂ _ h
          have h' := congrArg eW h
          simp only [eW.apply_symm_apply] at h'
          exact Fin.ext (congrArg (fun u : Fin (Fintype.card W) => u.val) h')
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨⟨(eW p).val, Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ?_⟩
          have hfin : (⟨(eW p).val, Nat.lt_of_lt_of_eq
              (Nat.lt_of_lt_of_eq (eW p).isLt hM_eq.symm) hM_eq⟩ : Fin (Fintype.card W)) =
              eW p := Fin.ext rfl
          rw [hfin, eW.symm_apply_apply]
      rw [hcard_num, Finset.sum_boole]
      congr 1
      exact_mod_cast hM_eq
    rw [majOne_iff_zeros_le, ← div_le_iff₀ (by exact_mod_cast hMw_pos : (0 : ℝ) < (res.1 : ℝ))]
    exact hhw_eq ▸ havg_le.trans hthr_le

/-- **`Lemma 22` (`Cook '20`, Expander-Walk Promise Amplification at Depth `≤ 3`):**
Lifts `expander_amp_depth2_theorem` cleanly to depth `3` (by adding a trivial top `OR` projection
layer) with `Õ(n)` gates amplifying `MajZero n eps` to `MajZero M (1 / (ln n)^k)` and
`MajOne n eps` to `MajOne M (1 / (ln n)^k)`. -/
theorem lemma_22_expander_amplification {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (N₀ : ℕ) (C_fac D_exp : ℝ), 16 ≤ N₀ ∧ 0 < C_fac ∧ 0 ≤ D_exp ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (M_w : ℕ) (C : LayeredMonoChain n 3 false M_w),
          0 < M_w ∧
          (C.gateCount : ℝ) ≤
            C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ))) ∧
          (∀ x : BoolVec n, MajZero n eps x →
            MajZero M_w (1 / (Real.log (n : ℝ)) ^ k) (C.eval x)) ∧
          (∀ x : BoolVec n, MajOne n eps x →
            MajOne M_w (1 / (Real.log (n : ℝ)) ^ k) (C.eval x)) := by
  obtain ⟨N₀, C_fac, D_exp, hN16, hC_pos, hD_nn, hamp⟩ :=
    expander_amp_depth2_theorem heps0 heps_half k hk (1 / 2) (by norm_num)
  refine ⟨N₀, 2 * C_fac, D_exp, hN16, by positivity, hD_nn, fun n hn => ?_⟩
  obtain ⟨M_w, C₂, hM_pos, hgc2, _, _, hm0, hm1⟩ := hamp n hn
  let idLayer : MonoLayer M_w := (List.finRange M_w).map (fun i => [i])
  let C₃ : LayeredMonoChain n 3 false idLayer.length :=
    .step (pol := false) (C₂ : LayeredMonoChain n 2 (!false) M_w) idLayer
  have hid_len : idLayer.length = M_w := by simp [idLayer]
  have hev_eq : ∀ (x : BoolVec n) (i : Fin M_w),
      C₃.eval x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hid_len.symm⟩ = C₂.eval x i := by
    intro x i
    simp [C₃, idLayer, LayeredMonoChain.eval, evalMonoGateList]
  have hM_le_gc : (M_w : ℝ) ≤ (C₂.gateCount : ℝ) := by
    exact_mod_cast C₂.outWidth_le_gateCount
  have hgc3 : (C₃.gateCount : ℝ) ≤
      2 * C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ))) := by
    have hsum : (C₃.gateCount : ℝ) = (C₂.gateCount : ℝ) + (M_w : ℝ) := by
      simp [C₃, LayeredMonoChain.gateCount, hid_len]
    rw [hsum]
    linarith only [hM_le_gc, hgc2]
  have hw_congr : ∀ (x : BoolVec n),
      hamWeight (C₃.eval x) = hamWeight (C₂.eval x) := by
    intro x
    unfold hamWeight
    let e : Fin idLayer.length ≃ Fin M_w :=
      { toFun := fun i => ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hid_len⟩
        invFun := fun j => ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hid_len.symm⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hi' : (⟨(e i).val, Nat.lt_of_lt_of_eq (e i).isLt hid_len.symm⟩ :
          Fin idLayer.length) = i := Fin.ext rfl
      rw [← hi', hev_eq x (e i)] at hi
      exact hi
    · intro i₁ _ i₂ _ h; exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val, Nat.lt_of_lt_of_eq j.isLt hid_len.symm⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hev_eq x j).trans hj
  refine ⟨idLayer.length, C₃, by rw [hid_len]; exact hM_pos, hgc3, ?_, ?_⟩
  · intro x hx
    unfold MajZero
    rw [hw_congr x, hid_len]
    exact hm0 x hx
  · intro x hx
    unfold MajOne
    rw [hw_congr x, hid_len]
    exact hm1 x hx

/-- **`Theorem 5` (`Cook '20`, Non-Uniform Monotone Depth-4 `O(n²)` Promise Majority):**
Composes `expander_amp_depth2_theorem` (`k = 2`, depth-2 `AND-OR`, size `O(n^{3/2})`) with
`ajtai_corollary_21_of_map` (`depth-3` `AND-OR-AND`, size `O(n²)`) via seam-collapsing
`LayeredMono.compose` (`depth 3 + 2 - 1 = 4`), obtaining **exact depth `4`** monotone circuits of
size `O(n²)` solving `ε`-promise majority for all `n ≥ N_ε`. -/
theorem cook20_theorem_5 {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps < 1 / 2) :
    ∃ (N₀ : ℕ) (K : ℝ), 12 ≤ N₀ ∧ 0 < K ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ C : LayeredMono n 4 true,
          ComputesPromiseMaj n eps C.eval ∧
          (C.gateCount : ℝ) ≤ K * (n : ℝ) ^ 2 := by
  obtain ⟨N₁, C₁, D₁, hN₁16, hC1_pos, hD1_nn, hamp⟩ :=
    expander_amp_depth2_theorem heps0 heps_half 2 (by decide) (1 / 2) (by norm_num)
  obtain ⟨N₂, K₂, hN2_3, hK2_pos, hajt⟩ := ajtai_corollary_21_of_map (c := 1) (by norm_num)
  let N₀ := max N₁ (max N₂ 32)
  refine ⟨N₀, K₂ + 1, by omega, by positivity, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn32 : 32 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  obtain ⟨M_w, C_amp, hMw_pos, _, hgc_sub, _, hm0_amp, hm1_amp⟩ := hamp n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_gt3 : 3 < Real.log (n : ℝ) := by
    have he3 : Real.exp 3 < 32 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
      rw [← h3] at hpow
      linarith only [hpow]
    have h := Real.log_lt_log (Real.exp_pos 3)
      (lt_of_lt_of_le he3 (by exact_mod_cast hn32 : (32 : ℝ) ≤ n))
    rwa [Real.log_exp] at h
  have hloglog_gt1 : 1 < Real.log (Real.log (n : ℝ)) := by
    have he1 : Real.exp 1 < Real.log (n : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      linarith only [h1, hlogn_gt3]
    have h := Real.log_lt_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at h
  let γ : ℝ := 1 / (Real.log (n : ℝ)) ^ 2
  have hγ_pos : 0 < γ := by positivity
  have hγ_half : γ < 1 / 2 := by
    dsimp [γ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hlogn_gt3]
  have hγ_ub : γ ≤ 1 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    dsimp [γ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod1 : 1 ≤ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      nlinarith only [hlogn_gt3, hloglog_gt1]
    nlinarith only [hprod1, hlogn_gt3, hloglog_gt1]
  have hm1_zeros : ∀ x : BoolVec n, MajOne n eps x →
      ((M_w - hamWeight (C_amp.eval x) : ℕ) : ℝ) ≤ γ * (M_w : ℝ) :=
    fun x hx => (majOne_iff_zeros_le (C_amp.eval x)).mp (hm1_amp x hx)
  obtain ⟨C_ajtai, h0_aj, h1_aj, hgc_aj⟩ :=
    hajt n M_w eps γ C_amp.eval hn2 hMw_pos hγ_pos hγ_half hγ_ub hm0_amp hm1_zeros
  obtain ⟨C, hgc_comp, hev_comp⟩ := C_ajtai.compose C_amp rfl
  refine ⟨C, ⟨fun x hx => by rw [hev_comp]; exact h0_aj x hx,
    fun x hx => by rw [hev_comp]; exact h1_aj x hx⟩, ?_⟩
  have h_sub_sq : (n : ℝ) ^ ((1 : ℝ) + 1 / 2) ≤ (n : ℝ) ^ (2 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
    norm_num
  have h_sub_sq' : (C_amp.gateCount : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc (C_amp.gateCount : ℝ) ≤ (n : ℝ) ^ (1 + 1 / 2 : ℝ) := hgc_sub
      _ ≤ (n : ℝ) ^ (2 : ℝ) := h_sub_sq
      _ = (n : ℝ) ^ 2 := Real.rpow_two (n : ℝ)
  have hgc_r : (C.gateCount : ℝ) ≤ (C_amp.gateCount : ℝ) + (C_ajtai.gateCount : ℝ) := by
    exact_mod_cast hgc_comp
  linarith only [hgc_r, h_sub_sq', hgc_aj]

end ExpanderAmpAndDivideConquer

end PNP.C20PromiseMajorityLowDepthUBCore
