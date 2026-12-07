/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SW86RandomizedAlphaBetaUBCore

/-!
# Saks–Wigderson (1986) Exact Matching Lower Bound and Santha (1995) Bounded-Error Extension

This module proves the matching randomized query complexity lower bound of Saks and Wigderson
(*27th IEEE FOCS*, 1986, pp. 29–38, `doi:10.1109/SFCS.1986.44`) for depth-`h` uniform binary
`NAND` game trees together with Santha's (*SIAM J. Comput.* 24(1):165–173, 1995) lossless
bounded-error extension:

1. **Bottom-Up Gate Collapse and Input Lifting (`collapseBottom`, `liftInput`):**
   - Pairs adjacent bottom-level leaves `(2 * i, 2 * i + 1)` into the `2 ^ h` height-1 `NAND`
     gates of `NAND_{h+1}` (`pair0`, `pair1`, `pairIdx`, `gateOf`, `sideOf`, `pairEquiv`).
   - Proves `nandEval_succ_eq_collapseBottom` (`nandEval (h + 1) x = nandEval h (collapseBottom x)`)
     and defines the bottom-up coin lifting `liftInput u σ`, satisfying
     `collapseBottom (liftInput u σ) = u` and `nandEval (h + 1) (liftInput u σ) = nandEval h u`.
2. **Saks–Wigderson Reluctant Hard Distributions (`reluctantDist h b`):**
   - Constructs the recursive reluctant distributions `D_h^0` and `D_h^1` (`D_{h+1}^0 = D_h^1 × D_h^1`,
     `D_{h+1}^1 = (1/2)(D_h^0 × D_h^1) + (1/2)(D_h^1 × D_h^0)`), verifies their support values,
     and proves the exact bottom-up expectation identity `reluctantDist_succ_expect`.
3. **Weighted Query Cost, Tree Simulation, and Pointwise Bottom-Up Coupling:**
   - Defines weighted distinct-query cost `wCost w₀ w₁ t x` and the coin-conditioned simulator
     `simTree σ t : DetTree (2 ^ h)`, proving `(simTree σ t).eval u = t.eval (liftInput u σ)` and
     `i ∈ (simTree σ t).queriedSet u ↔ pairIdx i (σ i) ∈ t.queriedSet (liftInput u σ)`.
   - Proves the common-prefix trichotomy `queriedSet_pair_trichotomy` and the **Pointwise Coupling
     Lemma (`pointwise_coupling_ineq`)**: for every deterministic tree `t`, every `u`, and every
     `w₀, w₁ ≥ 0`, averaging over `σ` satisfies
     `∑ σ, wCost w₀ w₁ t (liftInput u σ) ≥ ∑ σ, wCost (2 * w₁) (w₀ + w₁ / 2) (simTree σ t) u`.
4. **Main Lower Bound Theorems (Saks–Wigderson 1986 & Santha 1995):**
   - Proves by induction on `h` (`det_reluctant_weighted_lb`) that for every deterministic tree `t`
     (with arbitrary distributional errors `ε₀, ε₁` on `D_h^0, D_h^1`), expected weighted cost on
     `D_h^0` and `D_h^1` is at least `(1 - ε₀ - ε₁) * A_h` and `(1 - ε₀ - ε₁) * B_h`, matching the
     exact coupled upper-bound recurrence `(swCost0, swCost1)` with zero constant loss.
   - Deduces `sw86_zero_error_nand_lower_bound` (`R_0(NAND_h) ≥ swCost0 h ≥ ((1 + √33)/4)^h`),
     exact Las Vegas optimality `sw86_exact_zero_error_optimality`
     (`(randEval h).worstExpCost = swCost0 h`), and Santha's bounded-error theorem
     `sw86_bounded_error_nand_lb` (`R_ε(NAND_h) ≥ (1 - 2 * ε) * swCost0 h ≥ (1 - 2 * ε) * α^h`),
     including the `ε = 1 / 3` corollary `R_{1/3}(NAND_h) ≥ (1 / 3) * ((1 + √33)/4)^h`.

## References

- Michael Saks and Avi Wigderson (1986), *Probabilistic Boolean decision trees and the complexity
  of evaluating game trees*, 27th IEEE FOCS, pp. 29–38, `doi:10.1109/SFCS.1986.44`.
- Miklos Santha (1995), *On the Monte Carlo Boolean decision tree complexity of read-once
  formulae*, Random Struct. Alg. 6(1):75–87, `doi:10.1002/rsa.3240060108`.
-/

namespace PNP.SW86GameTreeLowerBoundTheorem

open Finset
open PNP.SW86GameTreeDecisionCore
open PNP.SW86RandomizedAlphaBetaUBCore

/-! ## Section 1: Bottom-Up Pair Indexing, Tree Collapse, and Input Lifting -/

/-- First (even) leaf index `2 * i` of height-1 `NAND` gate `i`. -/
def pair0 {h : ℕ} (i : Fin (2 ^ h)) : Fin (2 ^ (h + 1)) :=
  ⟨2 * i.val, by
    have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
    have hi : i.val < 2 ^ h := i.isLt
    omega⟩

/-- Second (odd) leaf index `2 * i + 1` of height-1 `NAND` gate `i`. -/
def pair1 {h : ℕ} (i : Fin (2 ^ h)) : Fin (2 ^ (h + 1)) :=
  ⟨2 * i.val + 1, by
    have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
    have hi : i.val < 2 ^ h := i.isLt
    omega⟩

/-- Leaf index of height-1 gate `i` on side `side` (`false ↦ pair0 i`, `true ↦ pair1 i`). -/
def pairIdx {h : ℕ} (i : Fin (2 ^ h)) (side : Bool) : Fin (2 ^ (h + 1)) :=
  if side then pair1 i else pair0 i

/-- Height-1 gate index `idx / 2` owning leaf `idx`. -/
def gateOf {h : ℕ} (idx : Fin (2 ^ (h + 1))) : Fin (2 ^ h) :=
  ⟨idx.val / 2, by
    have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
    have hi : idx.val < 2 ^ (h + 1) := idx.isLt
    omega⟩

/-- Side bit (`false` for even, `true` for odd) of leaf `idx` within its height-1 gate. -/
def sideOf {h : ℕ} (idx : Fin (2 ^ (h + 1))) : Bool :=
  idx.val % 2 == 1

/-- Reconstructing leaf `idx` from its gate and side. -/
@[simp] theorem pairIdx_gateOf_sideOf {h : ℕ} (idx : Fin (2 ^ (h + 1))) :
    pairIdx (gateOf idx) (sideOf idx) = idx := by
  apply Fin.ext
  unfold pairIdx gateOf sideOf pair0 pair1
  by_cases hmod : idx.val % 2 = 1
  · simp only [hmod, beq_self_eq_true, ↓reduceIte]
    omega
  · have hmod0 : idx.val % 2 = 0 := by omega
    simp only [hmod0, beq_iff_eq, show ¬ ((0 : ℕ) = 1) by decide, ↓reduceIte]
    omega

/-- Gate index of `pairIdx i side` is `i`. -/
@[simp] theorem gateOf_pairIdx {h : ℕ} (i : Fin (2 ^ h)) (side : Bool) :
    gateOf (pairIdx i side) = i := by
  apply Fin.ext
  cases side
  · simp [pairIdx, gateOf, pair0]
  · simp [pairIdx, gateOf, pair1]
    omega

/-- Side bit of `pairIdx i side` is `side`. -/
@[simp] theorem sideOf_pairIdx {h : ℕ} (i : Fin (2 ^ h)) (side : Bool) :
    sideOf (pairIdx i side) = side := by
  cases side <;> simp [pairIdx, sideOf, pair0, pair1]

/-- Even and odd leaves are always distinct. -/
theorem pair0_ne_pair1 {h : ℕ} (i j : Fin (2 ^ h)) : pair0 i ≠ pair1 j := by
  intro heq
  have hval : (pair0 i).val = (pair1 j).val := congrArg Fin.val heq
  dsimp [pair0, pair1] at hval
  omega

/-- `pairIdx` is injective in both arguments. -/
theorem pairIdx_injective {h : ℕ} {i₁ i₂ : Fin (2 ^ h)} {s₁ s₂ : Bool}
    (heq : pairIdx i₁ s₁ = pairIdx i₂ s₂) : i₁ = i₂ ∧ s₁ = s₂ := by
  have hg := congrArg gateOf heq
  have hs := congrArg sideOf heq
  simp only [gateOf_pairIdx, sideOf_pairIdx] at hg hs
  exact ⟨hg, hs⟩

/-- Equivalence between `Fin (2 ^ h) × Bool` and `Fin (2 ^ (h + 1))` via height-1 gate pairing. -/
def pairEquiv (h : ℕ) : Fin (2 ^ h) × Bool ≃ Fin (2 ^ (h + 1)) where
  toFun p := pairIdx p.1 p.2
  invFun idx := (gateOf idx, sideOf idx)
  left_inv p := by simp
  right_inv idx := pairIdx_gateOf_sideOf idx

/-- Left-half embedding commutes with `pair0`. -/
theorem leftIdx_pair0 {h : ℕ} (i : Fin (2 ^ h)) :
    leftIdx (pair0 i) = pair0 (leftIdx i) := by
  apply Fin.ext; rfl

/-- Left-half embedding commutes with `pair1`. -/
theorem leftIdx_pair1 {h : ℕ} (i : Fin (2 ^ h)) :
    leftIdx (pair1 i) = pair1 (leftIdx i) := by
  apply Fin.ext; rfl

/-- Right-half embedding commutes with `pair0`. -/
theorem rightIdx_pair0 {h : ℕ} (i : Fin (2 ^ h)) :
    rightIdx (pair0 i) = pair0 (rightIdx i) := by
  apply Fin.ext
  dsimp [rightIdx, pair0]
  rw [Nat.pow_succ]
  omega

/-- Right-half embedding commutes with `pair1`. -/
theorem rightIdx_pair1 {h : ℕ} (i : Fin (2 ^ h)) :
    rightIdx (pair1 i) = pair1 (rightIdx i) := by
  apply Fin.ext
  dsimp [rightIdx, pair1]
  rw [Nat.pow_succ]
  omega

/-- Evaluate every height-1 `NAND` gate to collapse a `2 ^ (h + 1)`-leaf assignment into a
`2 ^ h`-leaf assignment. -/
def collapseBottom {h : ℕ} (x : Assignment (2 ^ (h + 1))) : Assignment (2 ^ h) :=
  fun i => !(x (pair0 i) && x (pair1 i))

/-- `leftHalf` commutes with `collapseBottom`. -/
theorem leftHalf_collapseBottom {h : ℕ} (x : Assignment (2 ^ (h + 2))) :
    leftHalf (collapseBottom x) = collapseBottom (leftHalf x) := by
  funext i
  simp only [leftHalf, collapseBottom, leftIdx_pair0, leftIdx_pair1]

/-- `rightHalf` commutes with `collapseBottom`. -/
theorem rightHalf_collapseBottom {h : ℕ} (x : Assignment (2 ^ (h + 2))) :
    rightHalf (collapseBottom x) = collapseBottom (rightHalf x) := by
  funext i
  simp only [rightHalf, collapseBottom, rightIdx_pair0, rightIdx_pair1]

/-- Collapsing the bottom layer of `NAND_{h+1}` preserves the tree output identically. -/
theorem nandEval_succ_eq_collapseBottom :
    ∀ (h : ℕ) (x : Assignment (2 ^ (h + 1))),
      nandEval (h + 1) x = nandEval h (collapseBottom x)
  | 0, x => by
    simp only [nandEval, collapseBottom, leftHalf, rightHalf, leftIdx, rightIdx, pair0, pair1]
    rfl
  | h + 1, x => by
    change (!(nandEval (h + 1) (leftHalf x) && nandEval (h + 1) (rightHalf x))) =
      (!(nandEval h (leftHalf (collapseBottom x)) && nandEval h (rightHalf (collapseBottom x))))
    rw [nandEval_succ_eq_collapseBottom h (leftHalf x),
        nandEval_succ_eq_collapseBottom h (rightHalf x),
        ← leftHalf_collapseBottom x, ← rightHalf_collapseBottom x]

/-- Bottom-up Saks–Wigderson input lifting: given gate outputs `u : Assignment (2 ^ h)` and
coin vector `σ : Assignment (2 ^ h)` selecting the critical side of each gate, set the
critical leaf `pairIdx i (σ i)` to `!u i` and the non-critical leaf `pairIdx i (!σ i)` to `true`. -/
def liftInput {h : ℕ} (u σ : Assignment (2 ^ h)) : Assignment (2 ^ (h + 1)) :=
  fun idx => if sideOf idx == σ (gateOf idx) then !u (gateOf idx) else true

/-- Value of `liftInput` at `pairIdx i side`. -/
@[simp] theorem liftInput_pairIdx {h : ℕ} (u σ : Assignment (2 ^ h))
    (i : Fin (2 ^ h)) (side : Bool) :
    liftInput u σ (pairIdx i side) = if side == σ i then !u i else true := by
  simp [liftInput]

/-- Value of `liftInput` at the critical leaf `pairIdx i (σ i)` is `!u i`. -/
@[simp] theorem liftInput_critical {h : ℕ} (u σ : Assignment (2 ^ h)) (i : Fin (2 ^ h)) :
    liftInput u σ (pairIdx i (σ i)) = !u i := by
  simp [liftInput]

/-- Value of `liftInput` at the non-critical leaf `pairIdx i (!σ i)` is always `true`. -/
@[simp] theorem liftInput_noncritical {h : ℕ} (u σ : Assignment (2 ^ h)) (i : Fin (2 ^ h)) :
    liftInput u σ (pairIdx i (!σ i)) = true := by
  cases hσ : σ i <;> simp [liftInput, hσ]

/-- Collapsing `liftInput u σ` recovers `u` identically for all `u` and `σ`. -/
@[simp] theorem collapseBottom_liftInput {h : ℕ} (u σ : Assignment (2 ^ h)) :
    collapseBottom (liftInput u σ) = u := by
  funext i
  have h0 : pair0 i = pairIdx i false := rfl
  have h1 : pair1 i = pairIdx i true := rfl
  simp only [collapseBottom, h0, h1, liftInput_pairIdx]
  cases σ i <;> cases u i <;> rfl

/-- `nandEval` is invariant under `liftInput`. -/
@[simp] theorem nandEval_liftInput {h : ℕ} (u σ : Assignment (2 ^ h)) :
    nandEval (h + 1) (liftInput u σ) = nandEval h u := by
  rw [nandEval_succ_eq_collapseBottom, collapseBottom_liftInput]

/-- `leftHalf` commutes with `liftInput`. -/
theorem leftHalf_liftInput {h : ℕ} (u σ : Assignment (2 ^ (h + 1))) :
    leftHalf (liftInput u σ) = liftInput (leftHalf u) (leftHalf σ) := by
  funext idx
  rcases (pairEquiv h).surjective idx with ⟨⟨i, s⟩, rfl⟩
  dsimp [pairEquiv]
  cases s with
  | false =>
    change liftInput u σ (leftIdx (pair0 i)) = _
    rw [leftIdx_pair0]
    change liftInput u σ (pairIdx (leftIdx i) false) = _
    simp [leftHalf]
  | true =>
    change liftInput u σ (leftIdx (pair1 i)) = _
    rw [leftIdx_pair1]
    change liftInput u σ (pairIdx (leftIdx i) true) = _
    simp [leftHalf]

/-- `rightHalf` commutes with `liftInput`. -/
theorem rightHalf_liftInput {h : ℕ} (u σ : Assignment (2 ^ (h + 1))) :
    rightHalf (liftInput u σ) = liftInput (rightHalf u) (rightHalf σ) := by
  funext idx
  rcases (pairEquiv h).surjective idx with ⟨⟨i, s⟩, rfl⟩
  dsimp [pairEquiv]
  cases s with
  | false =>
    change liftInput u σ (rightIdx (pair0 i)) = _
    rw [rightIdx_pair0]
    change liftInput u σ (pairIdx (rightIdx i) false) = _
    simp [rightHalf]
  | true =>
    change liftInput u σ (rightIdx (pair1 i)) = _
    rw [rightIdx_pair1]
    change liftInput u σ (pairIdx (rightIdx i) true) = _
    simp [rightHalf]

/-- `combineHalves` commutes with `liftInput`. -/
theorem combineHalves_liftInput {h : ℕ} (uL uR σL σR : Assignment (2 ^ h)) :
    combineHalves (liftInput uL σL) (liftInput uR σR) =
    liftInput (combineHalves uL uR) (combineHalves σL σR) := by
  apply (halvesEquiv (h + 1)).injective
  simp [halvesEquiv, leftHalf_liftInput, rightHalf_liftInput]

/-! ## Section 2: Saks–Wigderson Reluctant Distributions `D_h^0` and `D_h^1` -/

/-- Probability mass function of the Saks–Wigderson reluctant distribution `D_h^b`:
at a `0`-node both children follow `D_{h-1}^1`; at a `1`-node one uniformly random child follows
`D_{h-1}^0` and the other follows `D_{h-1}^1`. -/
noncomputable def reluctantProb : ∀ h : ℕ, Bool → Assignment (2 ^ h) → ℝ
  | 0, b, x => if x ⟨0, by decide⟩ = b then 1 else 0
  | h + 1, false, x => reluctantProb h true (leftHalf x) * reluctantProb h true (rightHalf x)
  | h + 1, true, x =>
      (1 / 2 : ℝ) *
        (reluctantProb h false (leftHalf x) * reluctantProb h true (rightHalf x) +
         reluctantProb h true (leftHalf x) * reluctantProb h false (rightHalf x))

/-- Nonnegativity of `reluctantProb`. -/
theorem reluctantProb_nonneg : ∀ (h : ℕ) (b : Bool) (x : Assignment (2 ^ h)),
    0 ≤ reluctantProb h b x
  | 0, b, x => by unfold reluctantProb; split_ifs <;> norm_num
  | h + 1, false, x =>
    mul_nonneg (reluctantProb_nonneg h true (leftHalf x))
      (reluctantProb_nonneg h true (rightHalf x))
  | h + 1, true, x => by
    unfold reluctantProb
    have h1 := mul_nonneg (reluctantProb_nonneg h false (leftHalf x))
      (reluctantProb_nonneg h true (rightHalf x))
    have h2 := mul_nonneg (reluctantProb_nonneg h true (leftHalf x))
      (reluctantProb_nonneg h false (rightHalf x))
    linarith

/-- Equivalence between `Assignment (2 ^ 0)` and `Bool`. -/
def assignZeroEquiv : Assignment (2 ^ 0) ≃ Bool where
  toFun x := x ⟨0, by decide⟩
  invFun b := fun _ => b
  left_inv x := by
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    rw [hi]
  right_inv _ := rfl

/-- Total mass of `reluctantProb h b` equals `1`. -/
theorem reluctantProb_sum_one : ∀ (h : ℕ) (b : Bool),
    ∑ x : Assignment (2 ^ h), reluctantProb h b x = 1
  | 0, b => by
    rw [← Equiv.sum_comp assignZeroEquiv.symm]
    rw [Fintype.sum_bool]
    cases b <;> simp [assignZeroEquiv, reluctantProb]
  | h + 1, false => by
    rw [← Equiv.sum_comp (halvesEquiv h).symm]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ xL : Assignment (2 ^ h),
        ∑ xR : Assignment (2 ^ h),
          reluctantProb (h + 1) false (combineHalves xL xR) =
        reluctantProb h true xL := by
      intro xL
      simp only [reluctantProb, leftHalf_combineHalves, rightHalf_combineHalves,
        ← Finset.mul_sum, reluctantProb_sum_one h true, mul_one]
    simp_rw [halvesEquiv]
    change ∑ xL : Assignment (2 ^ h), ∑ xR : Assignment (2 ^ h),
      reluctantProb (h + 1) false (combineHalves xL xR) = 1
    simp_rw [hstep]
    exact reluctantProb_sum_one h true
  | h + 1, true => by
    rw [← Equiv.sum_comp (halvesEquiv h).symm]
    rw [Fintype.sum_prod_type]
    change ∑ xL : Assignment (2 ^ h), ∑ xR : Assignment (2 ^ h),
      reluctantProb (h + 1) true (combineHalves xL xR) = 1
    have hstep : ∀ xL : Assignment (2 ^ h),
        ∑ xR : Assignment (2 ^ h),
          reluctantProb (h + 1) true (combineHalves xL xR) =
        (1 / 2 : ℝ) * (reluctantProb h false xL + reluctantProb h true xL) := by
      intro xL
      simp only [reluctantProb, leftHalf_combineHalves, rightHalf_combineHalves]
      calc ∑ xR : Assignment (2 ^ h),
            (1 / 2 : ℝ) * (reluctantProb h false xL * reluctantProb h true xR +
              reluctantProb h true xL * reluctantProb h false xR)
          = (1 / 2 : ℝ) * ∑ xR : Assignment (2 ^ h),
              (reluctantProb h false xL * reluctantProb h true xR +
               reluctantProb h true xL * reluctantProb h false xR) := by rw [← Finset.mul_sum]
        _ = (1 / 2 : ℝ) *
              ((reluctantProb h false xL * ∑ xR, reluctantProb h true xR) +
               (reluctantProb h true xL * ∑ xR, reluctantProb h false xR)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 / 2 : ℝ) * (reluctantProb h false xL + reluctantProb h true xL) := by
            rw [reluctantProb_sum_one h true, reluctantProb_sum_one h false, mul_one, mul_one]
    simp_rw [hstep]
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
        reluctantProb_sum_one h false, reluctantProb_sum_one h true]
    norm_num

/-- The Saks–Wigderson reluctant distribution `D_h^b` packaged as an `InputDist (2 ^ h)`. -/
noncomputable def reluctantDist (h : ℕ) (b : Bool) : InputDist (2 ^ h) where
  prob := reluctantProb h b
  nonneg := reluctantProb_nonneg h b
  sum_one := reluctantProb_sum_one h b

/-- Every input in the support of `reluctantDist h b` evaluates to `b` under `nandEval h`. -/
theorem reluctantDist_support_eval : ∀ (h : ℕ) (b : Bool) (x : Assignment (2 ^ h)),
    0 < (reluctantDist h b).prob x → nandEval h x = b
  | 0, b, x, hpos => by
    dsimp [reluctantDist, reluctantProb] at hpos
    by_contra hne
    simp [nandEval_zero] at hne
    simp [hne] at hpos
  | h + 1, false, x, hpos => by
    dsimp [reluctantDist, reluctantProb] at hpos
    have hLnn := reluctantProb_nonneg h true (leftHalf x)
    have hRnn := reluctantProb_nonneg h true (rightHalf x)
    have hLpos : 0 < reluctantProb h true (leftHalf x) := by
      by_contra hle; have h0 := le_antisymm (not_lt.mp hle) hLnn; simp [h0] at hpos
    have hRpos : 0 < reluctantProb h true (rightHalf x) := by
      by_contra hle; have h0 := le_antisymm (not_lt.mp hle) hRnn; simp [h0] at hpos
    have hvL := reluctantDist_support_eval h true (leftHalf x) hLpos
    have hvR := reluctantDist_support_eval h true (rightHalf x) hRpos
    simp [nandEval, hvL, hvR]
  | h + 1, true, x, hpos => by
    dsimp [reluctantDist, reluctantProb] at hpos
    have hsum : 0 < reluctantProb h false (leftHalf x) * reluctantProb h true (rightHalf x) +
        reluctantProb h true (leftHalf x) * reluctantProb h false (rightHalf x) := by linarith
    by_cases h1 : 0 < reluctantProb h false (leftHalf x) * reluctantProb h true (rightHalf x)
    · have hLpos : 0 < reluctantProb h false (leftHalf x) := by
        by_contra hle
        have h0 := le_antisymm (not_lt.mp hle) (reluctantProb_nonneg h false (leftHalf x))
        simp [h0] at h1
      have hvL := reluctantDist_support_eval h false (leftHalf x) hLpos
      simp [nandEval, hvL]
    · have h2 : 0 < reluctantProb h true (leftHalf x) * reluctantProb h false (rightHalf x) := by
        linarith
      have hRpos : 0 < reluctantProb h false (rightHalf x) := by
        by_contra hle
        have h0 := le_antisymm (not_lt.mp hle) (reluctantProb_nonneg h false (rightHalf x))
        simp [h0] at h2
      have hvR := reluctantDist_support_eval h false (rightHalf x) hRpos
      simp [nandEval, hvR]

/-- **Exact Bottom-Up Expectation Coupling Identity for `reluctantDist`:**
Drawing `x ~ D_{h+1}^b` has the exact same distribution as drawing `u ~ D_h^b` and an independent
uniform coin vector `σ : Assignment (2 ^ h)` and forming `liftInput u σ`. -/
theorem reluctantDist_succ_expect :
    ∀ (h : ℕ) (b : Bool) (g : Assignment (2 ^ (h + 1)) → ℝ),
      ∑ x : Assignment (2 ^ (h + 1)), (reluctantDist (h + 1) b).prob x * g x =
      ((1 / 2 : ℝ) ^ (2 ^ h)) *
        ∑ u : Assignment (2 ^ h), (reluctantDist h b).prob u *
          ∑ σ : Assignment (2 ^ h), g (liftInput u σ)
  | 0, b, g => by
    have hhalves :
        ∑ x : Assignment (2 ^ 1), (reluctantDist 1 b).prob x * g x =
        ∑ p : Bool × Bool,
          (reluctantDist 1 b).prob (combineHalves (assignZeroEquiv.symm p.1)
            (assignZeroEquiv.symm p.2)) *
          g (combineHalves (assignZeroEquiv.symm p.1) (assignZeroEquiv.symm p.2)) := by
      rw [← Equiv.sum_comp ((Equiv.prodCongr assignZeroEquiv.symm assignZeroEquiv.symm).trans
        (halvesEquiv 0).symm)]
      rfl
    have hrhs :
        ((1 / 2 : ℝ) ^ (2 ^ 0)) *
          ∑ u : Assignment (2 ^ 0), (reluctantDist 0 b).prob u *
            ∑ σ : Assignment (2 ^ 0), g (liftInput u σ) =
        (1 / 2 : ℝ) *
          ∑ u : Bool, (reluctantDist 0 b).prob (assignZeroEquiv.symm u) *
            ∑ σ : Bool, g (liftInput (assignZeroEquiv.symm u) (assignZeroEquiv.symm σ)) := by
      simp only [pow_zero, pow_one]
      congr 1
      rw [← Equiv.sum_comp assignZeroEquiv.symm]
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      rw [← Equiv.sum_comp assignZeroEquiv.symm]
    rw [hhalves, hrhs]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hTT : combineHalves (assignZeroEquiv.symm true) (assignZeroEquiv.symm true) =
        liftInput (assignZeroEquiv.symm false) (assignZeroEquiv.symm false) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hTT' : combineHalves (assignZeroEquiv.symm true) (assignZeroEquiv.symm true) =
        liftInput (assignZeroEquiv.symm false) (assignZeroEquiv.symm true) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hFT : combineHalves (assignZeroEquiv.symm false) (assignZeroEquiv.symm true) =
        liftInput (assignZeroEquiv.symm true) (assignZeroEquiv.symm false) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have hTF : combineHalves (assignZeroEquiv.symm true) (assignZeroEquiv.symm false) =
        liftInput (assignZeroEquiv.symm true) (assignZeroEquiv.symm true) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    cases b with
    | false =>
      rw [← hTT, ← hTT']
      simp only [reluctantDist, reluctantProb, leftHalf_combineHalves, rightHalf_combineHalves,
        assignZeroEquiv, Equiv.coe_fn_symm_mk]
      norm_num
      ring
    | true =>
      rw [← hFT, ← hTF]
      simp only [reluctantDist, reluctantProb, leftHalf_combineHalves, rightHalf_combineHalves,
        assignZeroEquiv, Equiv.coe_fn_symm_mk]
      norm_num
      ring
  | h + 1, b, g => by
    -- Helper: two-factor product expectation identity applying IH on left and right halves.
    have hprod : ∀ (bL bR : Bool),
        ∑ xL : Assignment (2 ^ (h + 1)), ∑ xR : Assignment (2 ^ (h + 1)),
          (reluctantDist (h + 1) bL).prob xL * (reluctantDist (h + 1) bR).prob xR *
            g (combineHalves xL xR) =
        ((1 / 2 : ℝ) ^ (2 ^ (h + 1))) *
          ∑ uL : Assignment (2 ^ h), ∑ uR : Assignment (2 ^ h),
            (reluctantDist h bL).prob uL * (reluctantDist h bR).prob uR *
              ∑ σL : Assignment (2 ^ h), ∑ σR : Assignment (2 ^ h),
                g (liftInput (combineHalves uL uR) (combineHalves σL σR)) := by
      intro bL bR
      have hpow : (1 / 2 : ℝ) ^ (2 ^ h) * (1 / 2 : ℝ) ^ (2 ^ h) =
          (1 / 2 : ℝ) ^ (2 ^ (h + 1)) := by
        rw [← pow_add, show 2 ^ h + 2 ^ h = 2 ^ (h + 1) by rw [Nat.pow_succ]; omega]
      have hinner : ∀ xL : Assignment (2 ^ (h + 1)),
          ∑ xR : Assignment (2 ^ (h + 1)),
            (reluctantDist (h + 1) bL).prob xL * (reluctantDist (h + 1) bR).prob xR *
              g (combineHalves xL xR) =
          (reluctantDist (h + 1) bL).prob xL *
            (((1 / 2 : ℝ) ^ (2 ^ h)) *
              ∑ uR : Assignment (2 ^ h), (reluctantDist h bR).prob uR *
                ∑ σR : Assignment (2 ^ h), g (combineHalves xL (liftInput uR σR))) := by
        intro xL
        rw [← reluctantDist_succ_expect h bR (fun xR => g (combineHalves xL xR)), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro xR _; ring
      simp_rw [hinner]
      rw [reluctantDist_succ_expect h bL (fun xL =>
        ((1 / 2 : ℝ) ^ (2 ^ h)) *
          ∑ uR : Assignment (2 ^ h), (reluctantDist h bR).prob uR *
            ∑ σR : Assignment (2 ^ h), g (combineHalves xL (liftInput uR σR)))]
      calc ((1 / 2 : ℝ) ^ (2 ^ h)) *
            ∑ uL : Assignment (2 ^ h), (reluctantDist h bL).prob uL *
              ∑ σL : Assignment (2 ^ h),
                ((1 / 2 : ℝ) ^ (2 ^ h)) *
                  ∑ uR : Assignment (2 ^ h), (reluctantDist h bR).prob uR *
                    ∑ σR : Assignment (2 ^ h),
                      g (combineHalves (liftInput uL σL) (liftInput uR σR))
          = ((1 / 2 : ℝ) ^ (2 ^ h) * (1 / 2 : ℝ) ^ (2 ^ h)) *
              ∑ uL : Assignment (2 ^ h), (reluctantDist h bL).prob uL *
                ∑ σL : Assignment (2 ^ h),
                  ∑ uR : Assignment (2 ^ h), (reluctantDist h bR).prob uR *
                    ∑ σR : Assignment (2 ^ h),
                      g (liftInput (combineHalves uL uR) (combineHalves σL σR)) := by
            simp_rw [combineHalves_liftInput]
            rw [mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro uL _
            rw [← Finset.mul_sum]
            ring
        _ = ((1 / 2 : ℝ) ^ (2 ^ (h + 1))) *
              ∑ uL : Assignment (2 ^ h), ∑ uR : Assignment (2 ^ h),
                (reluctantDist h bL).prob uL * (reluctantDist h bR).prob uR *
                  ∑ σL : Assignment (2 ^ h), ∑ σR : Assignment (2 ^ h),
                    g (liftInput (combineHalves uL uR) (combineHalves σL σR)) := by
            rw [hpow]
            congr 1
            apply Finset.sum_congr rfl
            intro uL _
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro uR _
            rw [← Finset.mul_sum, ← mul_assoc]
    have hsplitL :
        ∑ x : Assignment (2 ^ (h + 2)), (reluctantDist (h + 2) b).prob x * g x =
        ∑ xL : Assignment (2 ^ (h + 1)), ∑ xR : Assignment (2 ^ (h + 1)),
          (reluctantDist (h + 2) b).prob (combineHalves xL xR) * g (combineHalves xL xR) := by
      rw [← Equiv.sum_comp (halvesEquiv (h + 1)).symm, Fintype.sum_prod_type]
      rfl
    have hsplitR :
        ∑ u : Assignment (2 ^ (h + 1)), (reluctantDist (h + 1) b).prob u *
          ∑ σ : Assignment (2 ^ (h + 1)), g (liftInput u σ) =
        ∑ uL : Assignment (2 ^ h), ∑ uR : Assignment (2 ^ h),
          (reluctantDist (h + 1) b).prob (combineHalves uL uR) *
            ∑ σL : Assignment (2 ^ h), ∑ σR : Assignment (2 ^ h),
              g (liftInput (combineHalves uL uR) (combineHalves σL σR)) := by
      rw [← Equiv.sum_comp (halvesEquiv h).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro uL _
      apply Finset.sum_congr rfl; intro uR _
      congr 1
      rw [← Equiv.sum_comp (halvesEquiv h).symm, Fintype.sum_prod_type]
      rfl
    rw [hsplitL, hsplitR]
    cases b with
    | false =>
      simpa [reluctantDist, reluctantProb] using hprod true true
    | true =>
      have hp01 := hprod false true
      have hp10 := hprod true false
      dsimp only [reluctantDist] at hp01 hp10 ⊢
      have hLHS :
          ∑ xL : Assignment (2 ^ (h + 1)), ∑ xR : Assignment (2 ^ (h + 1)),
            (1 / 2 : ℝ) *
              (reluctantProb (h + 1) false xL * reluctantProb (h + 1) true xR +
               reluctantProb (h + 1) true xL * reluctantProb (h + 1) false xR) *
              g (combineHalves xL xR) =
          (1 / 2 : ℝ) *
            ((∑ xL, ∑ xR, reluctantProb (h + 1) false xL * reluctantProb (h + 1) true xR *
                g (combineHalves xL xR)) +
             (∑ xL, ∑ xR, reluctantProb (h + 1) true xL * reluctantProb (h + 1) false xR *
                g (combineHalves xL xR))) := by
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro xL _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro xR _
        ring
      have hRHS :
          ((1 / 2 : ℝ) ^ (2 ^ (h + 1))) *
            ∑ uL : Assignment (2 ^ h), ∑ uR : Assignment (2 ^ h),
              (1 / 2 : ℝ) *
                (reluctantProb h false uL * reluctantProb h true uR +
                 reluctantProb h true uL * reluctantProb h false uR) *
                ∑ σL : Assignment (2 ^ h), ∑ σR : Assignment (2 ^ h),
                  g (liftInput (combineHalves uL uR) (combineHalves σL σR)) =
          (1 / 2 : ℝ) *
            (((1 / 2 : ℝ) ^ (2 ^ (h + 1))) *
              (∑ uL, ∑ uR, reluctantProb h false uL * reluctantProb h true uR *
                ∑ σL, ∑ σR, g (liftInput (combineHalves uL uR) (combineHalves σL σR))) +
             ((1 / 2 : ℝ) ^ (2 ^ (h + 1))) *
              (∑ uL, ∑ uR, reluctantProb h true uL * reluctantProb h false uR *
                ∑ σL, ∑ σR, g (liftInput (combineHalves uL uR) (combineHalves σL σR)))) := by
        rw [← mul_add, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
        congr 1
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro uL _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro uR _
        ring
      change ∑ xL : Assignment (2 ^ (h + 1)), ∑ xR : Assignment (2 ^ (h + 1)),
          (1 / 2 : ℝ) *
            (reluctantProb (h + 1) false (leftHalf (combineHalves xL xR)) *
               reluctantProb (h + 1) true (rightHalf (combineHalves xL xR)) +
             reluctantProb (h + 1) true (leftHalf (combineHalves xL xR)) *
               reluctantProb (h + 1) false (rightHalf (combineHalves xL xR))) *
            g (combineHalves xL xR) =
        ((1 / 2 : ℝ) ^ (2 ^ (h + 1))) *
          ∑ uL : Assignment (2 ^ h), ∑ uR : Assignment (2 ^ h),
            (1 / 2 : ℝ) *
              (reluctantProb h false (leftHalf (combineHalves uL uR)) *
                 reluctantProb h true (rightHalf (combineHalves uL uR)) +
               reluctantProb h true (leftHalf (combineHalves uL uR)) *
                 reluctantProb h false (rightHalf (combineHalves uL uR))) *
              ∑ σL : Assignment (2 ^ h), ∑ σR : Assignment (2 ^ h),
                g (liftInput (combineHalves uL uR) (combineHalves σL σR))
      simp only [leftHalf_combineHalves, rightHalf_combineHalves]
      rw [hLHS, hp01, hp10, ← hRHS]

/-! ## Section 3: Weighted Query Cost, Simulator Tree, and Pointwise Bottom-Up Coupling -/

/-- Weighted distinct-query cost of deterministic tree `t` on input `x`, charging `w₀` for each
distinct queried leaf with value `false` and `w₁` for each distinct queried leaf with value `true`. -/
def wCost {n : ℕ} (w₀ w₁ : ℝ) (t : DetTree n) (x : Assignment n) : ℝ :=
  ∑ idx ∈ t.queriedSet x, if x idx then w₁ else w₀

/-- Unit-weighted distinct-query cost never exceeds total query count `t.cost x`. -/
theorem wCost_one_one_le_cost {n : ℕ} (t : DetTree n) (x : Assignment n) :
    wCost 1 1 t x ≤ (t.cost x : ℝ) := by
  have heq : wCost 1 1 t x = ((t.queriedSet x).card : ℝ) := by
    unfold wCost
    simp
  rw [heq]
  exact_mod_cast DetTree.card_queriedSet_le_cost t x

/-- Coin-conditioned simulator tree `simTree σ t : DetTree (2 ^ h)`: skips queries to non-critical
leaves (known to be `true`) and translates queries to critical leaves `pairIdx i (σ i)` into
negated queries to gate `i`. -/
def simTree {h : ℕ} (σ : Assignment (2 ^ h)) : DetTree (2 ^ (h + 1)) → DetTree (2 ^ h)
  | .leaf v => .leaf v
  | .query idx lo hi =>
      if sideOf idx == σ (gateOf idx) then
        .query (gateOf idx) (simTree σ hi) (simTree σ lo)
      else
        simTree σ hi

/-- Exact evaluation identity: `simTree σ t` on `u` outputs the exact same bit as `t` on
`liftInput u σ`. -/
theorem simTree_eval {h : ℕ} (σ : Assignment (2 ^ h)) :
    ∀ (t : DetTree (2 ^ (h + 1))) (u : Assignment (2 ^ h)),
      (simTree σ t).eval u = t.eval (liftInput u σ)
  | .leaf _, _ => rfl
  | .query idx lo hi, u => by
    simp only [simTree, DetTree.eval, liftInput]
    by_cases hcrit : sideOf idx == σ (gateOf idx)
    · simp only [hcrit, ↓reduceIte, DetTree.eval]
      cases hu : u (gateOf idx)
      · simp [simTree_eval σ hi u]
      · simp [simTree_eval σ lo u]
    · simp only [hcrit, Bool.false_eq_true, ↓reduceIte]
      exact simTree_eval σ hi u

/-- Exact queried-set characterization: gate `i` is queried by `simTree σ t` on `u` iff its
critical leaf `pairIdx i (σ i)` is queried by `t` on `liftInput u σ`. -/
theorem simTree_queriedSet_iff {h : ℕ} (σ : Assignment (2 ^ h)) :
    ∀ (t : DetTree (2 ^ (h + 1))) (u : Assignment (2 ^ h)) (i : Fin (2 ^ h)),
      i ∈ (simTree σ t).queriedSet u ↔ pairIdx i (σ i) ∈ t.queriedSet (liftInput u σ)
  | .leaf _, _, _ => by simp [simTree, DetTree.queriedSet]
  | .query idx lo hi, u, i => by
    simp only [simTree, DetTree.queriedSet, liftInput]
    by_cases hcrit : sideOf idx == σ (gateOf idx)
    · simp only [hcrit, ↓reduceIte, DetTree.queriedSet]
      have hidx : idx = pairIdx (gateOf idx) (σ (gateOf idx)) := by
        have hs : sideOf idx = σ (gateOf idx) := beq_iff_eq.mp hcrit
        rw [← hs, pairIdx_gateOf_sideOf]
      have hmem_eq : (i = gateOf idx) ↔ (pairIdx i (σ i) = idx) := by
        constructor
        · rintro rfl; exact hidx.symm
        · intro heq
          rw [hidx] at heq
          exact (pairIdx_injective heq).1
      cases hu : u (gateOf idx)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Finset.mem_insert,
          hmem_eq, simTree_queriedSet_iff σ hi u i]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Finset.mem_insert,
          hmem_eq, simTree_queriedSet_iff σ lo u i]
    · simp only [hcrit, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]
      have hne : pairIdx i (σ i) ≠ idx := by
        intro heq
        have h1 : sideOf idx = σ i := by rw [← heq, sideOf_pairIdx]
        have h2 : gateOf idx = i := by rw [← heq, gateOf_pairIdx]
        rw [h2] at hcrit
        simp [h1] at hcrit
      simp only [hne, false_or]
      exact simTree_queriedSet_iff σ hi u i

/-- **Common-Prefix Trichotomy:** If `xF` and `xT` agree outside `{pair0 i, pair1 i}` with
`(xF (pair0 i), xF (pair1 i)) = (false, true)` and `(xT (pair0 i), xT (pair1 i)) = (true, false)`,
then either neither critical leaf is queried, or both inputs query `pair0 i`, or both query
`pair1 i`. -/
theorem queriedSet_pair_trichotomy {h : ℕ} (i : Fin (2 ^ h)) :
    ∀ (t : DetTree (2 ^ (h + 1))) (xF xT : Assignment (2 ^ (h + 1))),
      (∀ idx, idx ≠ pair0 i → idx ≠ pair1 i → xF idx = xT idx) →
      (pair0 i ∉ t.queriedSet xF ∧ pair1 i ∉ t.queriedSet xT) ∨
      (pair0 i ∈ t.queriedSet xF ∧ pair0 i ∈ t.queriedSet xT) ∨
      (pair1 i ∈ t.queriedSet xF ∧ pair1 i ∈ t.queriedSet xT)
  | .leaf _, _, _, _ => Or.inl ⟨by simp [DetTree.queriedSet], by simp [DetTree.queriedSet]⟩
  | .query idx lo hi, xF, xT, hagree => by
    by_cases h0 : idx = pair0 i
    · subst h0
      exact Or.inr (Or.inl ⟨by simp [DetTree.queriedSet], by simp [DetTree.queriedSet]⟩)
    · by_cases h1 : idx = pair1 i
      · subst h1
        exact Or.inr (Or.inr ⟨by simp [DetTree.queriedSet], by simp [DetTree.queriedSet]⟩)
      · have hx : xF idx = xT idx := hagree idx h0 h1
        simp only [DetTree.queriedSet, hx]
        cases hxT : xT idx with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert]
          rcases queriedSet_pair_trichotomy i lo xF xT hagree with
            ⟨hn0, hn1⟩ | ⟨hp0F, hp0T⟩ | ⟨hp1F, hp1T⟩
          · exact Or.inl ⟨fun h => h.elim (fun he => h0 he.symm) hn0,
              fun h => h.elim (fun he => h1 he.symm) hn1⟩
          · exact Or.inr (Or.inl ⟨Or.inr hp0F, Or.inr hp0T⟩)
          · exact Or.inr (Or.inr ⟨Or.inr hp1F, Or.inr hp1T⟩)
        | true =>
          simp only [↓reduceIte, Finset.mem_insert]
          rcases queriedSet_pair_trichotomy i hi xF xT hagree with
            ⟨hn0, hn1⟩ | ⟨hp0F, hp0T⟩ | ⟨hp1F, hp1T⟩
          · exact Or.inl ⟨fun h => h.elim (fun he => h0 he.symm) hn0,
              fun h => h.elim (fun he => h1 he.symm) hn1⟩
          · exact Or.inr (Or.inl ⟨Or.inr hp0F, Or.inr hp0T⟩)
          · exact Or.inr (Or.inr ⟨Or.inr hp1F, Or.inr hp1T⟩)

/-- Contribution of gate `i`'s two leaves to `wCost w₀ w₁ t x`. -/
def gatePairWeight {h : ℕ} (w₀ w₁ : ℝ) (t : DetTree (2 ^ (h + 1)))
    (x : Assignment (2 ^ (h + 1))) (i : Fin (2 ^ h)) : ℝ :=
  (if pair0 i ∈ t.queriedSet x then (if x (pair0 i) then w₁ else w₀) else 0) +
  (if pair1 i ∈ t.queriedSet x then (if x (pair1 i) then w₁ else w₀) else 0)

/-- Contribution of gate `i` to the transformed weighted cost of `simTree σ t` on `u`. -/
noncomputable def gateSimWeight {h : ℕ} (w₀ w₁ : ℝ) (t : DetTree (2 ^ (h + 1)))
    (u σ : Assignment (2 ^ h)) (i : Fin (2 ^ h)) : ℝ :=
  if i ∈ (simTree σ t).queriedSet u then (if u i then w₀ + (1 / 2) * w₁ else 2 * w₁) else 0

/-- Decomposition of `wCost` over height-1 gates `Fin (2 ^ h)`. -/
theorem wCost_eq_sum_gatePairWeight {h : ℕ} (w₀ w₁ : ℝ) (t : DetTree (2 ^ (h + 1)))
    (x : Assignment (2 ^ (h + 1))) :
    wCost w₀ w₁ t x = ∑ i : Fin (2 ^ h), gatePairWeight w₀ w₁ t x i := by
  have h1 : wCost w₀ w₁ t x =
      ∑ idx : Fin (2 ^ (h + 1)),
        if idx ∈ t.queriedSet x then (if x idx then w₁ else w₀) else 0 := by
    unfold wCost
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← Equiv.sum_comp (pairEquiv h), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [pairEquiv, Equiv.coe_fn_mk, pairIdx, gatePairWeight, ↓reduceIte, Bool.false_eq_true]
  exact add_comm _ _

/-- Decomposition of simulated `wCost` over gates `Fin (2 ^ h)`. -/
theorem wCost_simTree_eq_sum_gateSimWeight {h : ℕ} (w₀ w₁ : ℝ) (t : DetTree (2 ^ (h + 1)))
    (u σ : Assignment (2 ^ h)) :
    wCost (2 * w₁) (w₀ + (1 / 2) * w₁) (simTree σ t) u =
    ∑ i : Fin (2 ^ h), gateSimWeight w₀ w₁ t u σ i := by
  unfold wCost gateSimWeight
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Two-Point Single-Gate Coupling Inequality:**
Fixing `u`, `i`, and all coins `σ_{-i}`, summing over `σ i ∈ {false, true}` gives exact equality
when `u i = false` (weight `2 * w₁`) and the tight inequality when `u i = true`
(weight `w₀ + (1 / 2) * w₁`). -/
theorem single_gate_pair_ineq {h : ℕ} (w₀ w₁ : ℝ) (hw₁ : 0 ≤ w₁)
    (t : DetTree (2 ^ (h + 1))) (u σ : Assignment (2 ^ h)) (i : Fin (2 ^ h)) :
    gateSimWeight w₀ w₁ t u (Function.update σ i false) i +
    gateSimWeight w₀ w₁ t u (Function.update σ i true) i ≤
    gatePairWeight w₀ w₁ t (liftInput u (Function.update σ i false)) i +
    gatePairWeight w₀ w₁ t (liftInput u (Function.update σ i true)) i := by
  let σF := Function.update σ i false
  let σT := Function.update σ i true
  let xF := liftInput u σF
  let xT := liftInput u σT
  have hσFi : σF i = false := Function.update_self i false σ
  have hσTi : σT i = true := Function.update_self i true σ
  have hmemF : i ∈ (simTree σF t).queriedSet u ↔ pair0 i ∈ t.queriedSet xF := by
    rw [simTree_queriedSet_iff, hσFi]; rfl
  have hmemT : i ∈ (simTree σT t).queriedSet u ↔ pair1 i ∈ t.queriedSet xT := by
    rw [simTree_queriedSet_iff, hσTi]; rfl
  have hxF0 : xF (pair0 i) = !u i := by
    change liftInput u σF (pairIdx i false) = !u i
    rw [← hσFi, liftInput_critical]
  have hxF1 : xF (pair1 i) = true := by
    have hp : pair1 i = pairIdx i (!σF i) := by rw [hσFi]; rfl
    rw [hp]; exact liftInput_noncritical u σF i
  have hxT0 : xT (pair0 i) = true := by
    have hp : pair0 i = pairIdx i (!σT i) := by rw [hσTi]; rfl
    rw [hp]; exact liftInput_noncritical u σT i
  have hxT1 : xT (pair1 i) = !u i := by
    change liftInput u σT (pairIdx i true) = !u i
    rw [← hσTi, liftInput_critical]
  cases hui : u i with
  | false =>
    have hxEq : xF = xT := by
      funext idx
      rcases (pairEquiv h).surjective idx with ⟨⟨j, s⟩, rfl⟩
      dsimp [pairEquiv]
      by_cases hji : j = i
      · subst hji
        cases s <;> simp [xF, xT, liftInput_pairIdx, hσFi, hσTi, hui]
      · simp [xF, xT, σF, σT, liftInput_pairIdx, Function.update_of_ne hji]
    change gateSimWeight w₀ w₁ t u σF i + gateSimWeight w₀ w₁ t u σT i ≤
      gatePairWeight w₀ w₁ t xF i + gatePairWeight w₀ w₁ t xT i
    simp only [gateSimWeight, gatePairWeight, hmemF, hmemT, hui, hxF0, hxF1, hxT0, hxT1,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hxEq]
    split_ifs <;> linarith
  | true =>
    have hagree : ∀ idx, idx ≠ pair0 i → idx ≠ pair1 i → xF idx = xT idx := by
      intro idx h0 h1
      have hne : gateOf idx ≠ i := by
        intro heq
        have hrec := pairIdx_gateOf_sideOf idx
        rw [heq] at hrec
        cases hs : sideOf idx
        · rw [hs] at hrec; exact h0 hrec.symm
        · rw [hs] at hrec; exact h1 hrec.symm
      simp [xF, xT, σF, σT, liftInput, Function.update_of_ne hne]
    have htri := queriedSet_pair_trichotomy i t xF xT hagree
    change gateSimWeight w₀ w₁ t u σF i + gateSimWeight w₀ w₁ t u σT i ≤
      gatePairWeight w₀ w₁ t xF i + gatePairWeight w₀ w₁ t xT i
    simp only [gateSimWeight, gatePairWeight, hmemF, hmemT, hui, hxF0, hxF1, hxT0, hxT1,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases htri with ⟨hn0, hn1⟩ | ⟨hp0F, hp0T⟩ | ⟨hp1F, hp1T⟩
    · simp only [hn0, hn1, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [hp0F, hp0T, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [hp1F, hp1T, ↓reduceIte]
      split_ifs <;> linarith

/-- Bit-flip involution on coordinate `i` of a coin vector `σ`. -/
def flipCoin {n : ℕ} (i : Fin n) : Assignment n ≃ Assignment n where
  toFun σ := Function.update σ i (!σ i)
  invFun σ := Function.update σ i (!σ i)
  left_inv σ := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  right_inv σ := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]

/-- Doubling identity via `flipCoin i`: `2 * ∑ σ, F σ = ∑ σ, (F (σ[i:=false]) + F (σ[i:=true]))`. -/
theorem two_mul_sum_eq_sum_pair_update {n : ℕ} (i : Fin n) (F : Assignment n → ℝ) :
    2 * ∑ σ : Assignment n, F σ =
    ∑ σ : Assignment n, (F (Function.update σ i false) + F (Function.update σ i true)) := by
  have hflip : ∑ σ : Assignment n, F σ = ∑ σ : Assignment n, F (flipCoin i σ) :=
    (Equiv.sum_comp (flipCoin i) F).symm
  calc 2 * ∑ σ : Assignment n, F σ
      = ∑ σ : Assignment n, F σ + ∑ σ : Assignment n, F (flipCoin i σ) := by linarith
    _ = ∑ σ : Assignment n, (F σ + F (flipCoin i σ)) := by rw [← Finset.sum_add_distrib]
    _ = ∑ σ : Assignment n, (F (Function.update σ i false) + F (Function.update σ i true)) := by
        apply Finset.sum_congr rfl
        intro σ _
        cases hσi : σ i with
        | false =>
          have h1 : Function.update σ i false = σ := by
            funext j; by_cases hji : j = i
            · subst hji; simp [hσi]
            · simp [Function.update_of_ne hji]
          have h2 : flipCoin i σ = Function.update σ i true := by
            funext j; by_cases hji : j = i
            · subst hji; simp [flipCoin, hσi]
            · simp [flipCoin, Function.update_of_ne hji]
          rw [h1, h2]
        | true =>
          have h1 : Function.update σ i true = σ := by
            funext j; by_cases hji : j = i
            · subst hji; simp [hσi]
            · simp [Function.update_of_ne hji]
          have h2 : flipCoin i σ = Function.update σ i false := by
            funext j; by_cases hji : j = i
            · subst hji; simp [flipCoin, hσi]
            · simp [flipCoin, Function.update_of_ne hji]
          rw [h1, h2, add_comm]

/-- **Golden Pointwise Bottom-Up Coupling Lemma:**
For every deterministic tree `t : DetTree (2 ^ (h + 1))`, every gate-output vector
`u : Assignment (2 ^ h)`, every `w₀ : ℝ`, and every `w₁ ≥ 0`, averaging `wCost` over all
coin vectors `σ` dominates the transformed weighted cost of `simTree σ t` on `u`. -/
theorem pointwise_coupling_ineq {h : ℕ} (w₀ w₁ : ℝ) (hw₁ : 0 ≤ w₁)
    (t : DetTree (2 ^ (h + 1))) (u : Assignment (2 ^ h)) :
    ∑ σ : Assignment (2 ^ h), wCost (2 * w₁) (w₀ + (1 / 2) * w₁) (simTree σ t) u ≤
    ∑ σ : Assignment (2 ^ h), wCost w₀ w₁ t (liftInput u σ) := by
  simp_rw [wCost_simTree_eq_sum_gateSimWeight, wCost_eq_sum_gatePairWeight]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun σ i => gatePairWeight w₀ w₁ t (liftInput u σ) i)]
  apply Finset.sum_le_sum
  intro i _
  have h2 :
      2 * ∑ σ : Assignment (2 ^ h), gateSimWeight w₀ w₁ t u σ i ≤
      2 * ∑ σ : Assignment (2 ^ h), gatePairWeight w₀ w₁ t (liftInput u σ) i := by
    rw [two_mul_sum_eq_sum_pair_update i, two_mul_sum_eq_sum_pair_update i]
    exact Finset.sum_le_sum fun σ _ => single_gate_pair_ineq w₀ w₁ hw₁ t u σ i
  linarith

/-! ## Section 4: Weighted Recurrence and Inductive Lower Bound (SW86 & Santha 1995) -/

/-- Weighted Saks–Wigderson recurrence pair `(wRec0, wRec1)` propagating leaf weights `(w₀, w₁)`
bottom-up through `h` layers via `(w₀, w₁) ↦ (2 * w₁, w₀ + (1 / 2) * w₁)`. -/
noncomputable def wRecPair : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, w₀, w₁ => (w₀, w₁)
  | h + 1, w₀, w₁ => wRecPair h (2 * w₁) (w₀ + (1 / 2) * w₁)

/-- `0`-input weighted lower bound after `h` layers. -/
noncomputable def wRec0 (w₀ w₁ : ℝ) (h : ℕ) : ℝ := (wRecPair h w₀ w₁).1

/-- `1`-input weighted lower bound after `h` layers. -/
noncomputable def wRec1 (w₀ w₁ : ℝ) (h : ℕ) : ℝ := (wRecPair h w₀ w₁).2

/-- Base case `wRec0 w₀ w₁ 0 = w₀`. -/
@[simp] theorem wRec0_zero (w₀ w₁ : ℝ) : wRec0 w₀ w₁ 0 = w₀ := rfl

/-- Base case `wRec1 w₀ w₁ 0 = w₁`. -/
@[simp] theorem wRec1_zero (w₀ w₁ : ℝ) : wRec1 w₀ w₁ 0 = w₁ := rfl

/-- Step identity `wRec0 w₀ w₁ (h + 1) = wRec0 (2 * w₁) (w₀ + (1 / 2) * w₁) h`. -/
@[simp] theorem wRec0_succ (w₀ w₁ : ℝ) (h : ℕ) :
    wRec0 w₀ w₁ (h + 1) = wRec0 (2 * w₁) (w₀ + (1 / 2) * w₁) h := rfl

/-- Step identity `wRec1 w₀ w₁ (h + 1) = wRec1 (2 * w₁) (w₀ + (1 / 2) * w₁) h`. -/
@[simp] theorem wRec1_succ (w₀ w₁ : ℝ) (h : ℕ) :
    wRec1 w₀ w₁ (h + 1) = wRec1 (2 * w₁) (w₀ + (1 / 2) * w₁) h := rfl

/-- Matrix commutativity `M^h (M v) = M (M^h v)`: advancing `(wRec0, wRec1)` by one layer yields
the exact same top-down coupled recurrence as `(swCost0, swCost1)`. -/
theorem wRec_commute : ∀ (h : ℕ) (w₀ w₁ : ℝ),
    wRec0 w₀ w₁ (h + 1) = 2 * wRec1 w₀ w₁ h ∧
    wRec1 w₀ w₁ (h + 1) = wRec0 w₀ w₁ h + (1 / 2) * wRec1 w₀ w₁ h
  | 0, _, _ => ⟨rfl, rfl⟩
  | h + 1, w₀, w₁ => wRec_commute h (2 * w₁) (w₀ + (1 / 2) * w₁)

/-- At unit leaf weights `(1, 1)`, `(wRec0 1 1 h, wRec1 1 1 h)` equals `(swCost0 h, swCost1 h)`
identically for every `h : ℕ`. -/
theorem wRec_one_one_eq_swCost : ∀ h : ℕ,
    wRec0 1 1 h = swCost0 h ∧ wRec1 1 1 h = swCost1 h
  | 0 => ⟨rfl, rfl⟩
  | h + 1 => by
    obtain ⟨ih0, ih1⟩ := wRec_one_one_eq_swCost h
    obtain ⟨hc0, hc1⟩ := wRec_commute h 1 1
    exact ⟨by rw [hc0, ih1]; rfl, by rw [hc1, ih0, ih1]; rfl⟩

/-- **Core Saks–Wigderson / Santha Inductive Lower Bound (`det_reluctant_weighted_lb`):**
For EVERY depth `h`, EVERY deterministic decision tree `t : DetTree (2 ^ h)` (with arbitrary
error probabilities `ε₀ = t.errProb D_h^0 NAND_h` and `ε₁ = t.errProb D_h^1 NAND_h`), and ALL
nonnegative weights `w₀, w₁ ≥ 0`:
1. `(1 - ε₀ - ε₁) * wRec0 w₀ w₁ h ≤ E_{D_h^0}[wCost w₀ w₁ t]`, and
2. `(1 - ε₀ - ε₁) * wRec1 w₀ w₁ h ≤ E_{D_h^1}[wCost w₀ w₁ t]`. -/
theorem det_reluctant_weighted_lb :
    ∀ (h : ℕ) (t : DetTree (2 ^ h)) (w₀ w₁ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ →
      (1 - t.errProb (reluctantDist h false) (nandEval h) -
           t.errProb (reluctantDist h true) (nandEval h)) * wRec0 w₀ w₁ h ≤
        ∑ x : Assignment (2 ^ h), (reluctantDist h false).prob x * wCost w₀ w₁ t x ∧
      (1 - t.errProb (reluctantDist h false) (nandEval h) -
           t.errProb (reluctantDist h true) (nandEval h)) * wRec1 w₀ w₁ h ≤
        ∑ x : Assignment (2 ^ h), (reluctantDist h true).prob x * wCost w₀ w₁ t x
  | 0, t, w₀, w₁, hw₀, hw₁ => by
    let x0 : Assignment (2 ^ 0) := assignZeroEquiv.symm false
    let x1 : Assignment (2 ^ 0) := assignZeroEquiv.symm true
    have hsum0 : ∀ g : Assignment (2 ^ 0) → ℝ,
        ∑ x : Assignment (2 ^ 0), (reluctantDist 0 false).prob x * g x = g x0 := by
      intro g
      rw [← Equiv.sum_comp assignZeroEquiv.symm, Fintype.sum_bool]
      simp [x0, reluctantDist, reluctantProb, assignZeroEquiv]
    have hsum1 : ∀ g : Assignment (2 ^ 0) → ℝ,
        ∑ x : Assignment (2 ^ 0), (reluctantDist 0 true).prob x * g x = g x1 := by
      intro g
      rw [← Equiv.sum_comp assignZeroEquiv.symm, Fintype.sum_bool]
      simp [x1, reluctantDist, reluctantProb, assignZeroEquiv]
    have herr0 : t.errProb (reluctantDist 0 false) (nandEval 0) =
        if t.eval x0 ≠ false then 1 else 0 := by
      unfold DetTree.errProb
      rw [← Equiv.sum_comp assignZeroEquiv.symm, Fintype.sum_bool]
      simp [x0, reluctantDist, reluctantProb, assignZeroEquiv, nandEval_zero]
    have herr1 : t.errProb (reluctantDist 0 true) (nandEval 0) =
        if t.eval x1 ≠ true then 1 else 0 := by
      unfold DetTree.errProb
      rw [← Equiv.sum_comp assignZeroEquiv.symm, Fintype.sum_bool]
      simp [x1, reluctantDist, reluctantProb, assignZeroEquiv, nandEval_zero]
    rw [hsum0, hsum1, herr0, herr1, wRec0_zero, wRec1_zero]
    cases t with
    | leaf v =>
      cases v <;> simp [DetTree.eval, wCost, DetTree.queriedSet]
    | query idx lo hi =>
      have hidx : idx = ⟨0, by decide⟩ := Fin.ext (by have := idx.isLt; omega)
      subst hidx
      have hq0 : (DetTree.query ⟨0, by decide⟩ lo hi).queriedSet x0 = {⟨0, by decide⟩} := by
        ext j
        have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
        subst hj
        simp [DetTree.queriedSet]
      have hq1 : (DetTree.query ⟨0, by decide⟩ lo hi).queriedSet x1 = {⟨0, by decide⟩} := by
        ext j
        have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
        subst hj
        simp [DetTree.queriedSet]
      have hwc0 : wCost w₀ w₁ (DetTree.query ⟨0, by decide⟩ lo hi) x0 = w₀ := by
        rw [wCost, hq0]
        simp [x0, assignZeroEquiv]
      have hwc1 : wCost w₀ w₁ (DetTree.query ⟨0, by decide⟩ lo hi) x1 = w₁ := by
        rw [wCost, hq1]
        simp [x1, assignZeroEquiv]
      rw [hwc0, hwc1]
      constructor <;> split_ifs <;> linarith
  | h + 1, t, w₀, w₁, hw₀, hw₁ => by
    let w₀' : ℝ := 2 * w₁
    let w₁' : ℝ := w₀ + (1 / 2) * w₁
    have hw₀' : 0 ≤ w₀' := by show 0 ≤ 2 * w₁; linarith
    have hw₁' : 0 ≤ w₁' := by show 0 ≤ w₀ + (1 / 2) * w₁; linarith
    have hcoeff_nn : 0 ≤ ((1 / 2 : ℝ) ^ (2 ^ h)) := by positivity
    have hcard_sigma : ((1 / 2 : ℝ) ^ (2 ^ h)) *
        ∑ _σ : Assignment (2 ^ h), (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hpow : ((2 ^ (2 ^ h) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ h) := by push_cast; rfl
      rw [hpow, ← mul_pow]
      norm_num
    have herr_lift : ∀ b : Bool,
        t.errProb (reluctantDist (h + 1) b) (nandEval (h + 1)) =
        ((1 / 2 : ℝ) ^ (2 ^ h)) *
          ∑ σ : Assignment (2 ^ h), (simTree σ t).errProb (reluctantDist h b) (nandEval h) := by
      intro b
      have hrewrite :
          t.errProb (reluctantDist (h + 1) b) (nandEval (h + 1)) =
          ∑ x : Assignment (2 ^ (h + 1)),
            (reluctantDist (h + 1) b).prob x * (if t.eval x ≠ nandEval (h + 1) x then 1 else 0) := by
        unfold DetTree.errProb
        apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
      rw [hrewrite, reluctantDist_succ_expect]
      congr 1
      have hswap :
          ∑ u : Assignment (2 ^ h), (reluctantDist h b).prob u *
            ∑ σ : Assignment (2 ^ h),
              (if t.eval (liftInput u σ) ≠ nandEval (h + 1) (liftInput u σ) then (1 : ℝ) else 0) =
          ∑ σ : Assignment (2 ^ h), ∑ u : Assignment (2 ^ h),
            (reluctantDist h b).prob u *
              (if (simTree σ t).eval u ≠ nandEval h u then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro σ _
        apply Finset.sum_congr rfl; intro u _
        rw [simTree_eval, nandEval_liftInput]
      rw [hswap]
      apply Finset.sum_congr rfl; intro σ _
      unfold DetTree.errProb
      apply Finset.sum_congr rfl; intro u _; split_ifs <;> ring
    have hstep_b : ∀ (b : Bool) (C : ℝ),
        (∀ σ : Assignment (2 ^ h),
          (1 - (simTree σ t).errProb (reluctantDist h false) (nandEval h) -
               (simTree σ t).errProb (reluctantDist h true) (nandEval h)) * C ≤
            ∑ u : Assignment (2 ^ h),
              (reluctantDist h b).prob u * wCost w₀' w₁' (simTree σ t) u) →
        (1 - t.errProb (reluctantDist (h + 1) false) (nandEval (h + 1)) -
             t.errProb (reluctantDist (h + 1) true) (nandEval (h + 1))) * C ≤
          ∑ x : Assignment (2 ^ (h + 1)), (reluctantDist (h + 1) b).prob x * wCost w₀ w₁ t x := by
      intro b C hIH
      rw [reluctantDist_succ_expect h b (fun x => wCost w₀ w₁ t x), herr_lift false, herr_lift true]
      have havg :
          (1 - ((1 / 2 : ℝ) ^ (2 ^ h)) *
                ∑ σ : Assignment (2 ^ h),
                  (simTree σ t).errProb (reluctantDist h false) (nandEval h) -
               ((1 / 2 : ℝ) ^ (2 ^ h)) *
                ∑ σ : Assignment (2 ^ h),
                  (simTree σ t).errProb (reluctantDist h true) (nandEval h)) * C =
          ((1 / 2 : ℝ) ^ (2 ^ h)) *
            ∑ σ : Assignment (2 ^ h),
              (1 - (simTree σ t).errProb (reluctantDist h false) (nandEval h) -
                   (simTree σ t).errProb (reluctantDist h true) (nandEval h)) * C := by
        calc (1 - ((1 / 2 : ℝ) ^ (2 ^ h)) *
                ∑ σ, (simTree σ t).errProb (reluctantDist h false) (nandEval h) -
              ((1 / 2 : ℝ) ^ (2 ^ h)) *
                ∑ σ, (simTree σ t).errProb (reluctantDist h true) (nandEval h)) * C
            = (((1 / 2 : ℝ) ^ (2 ^ h)) * (∑ _σ : Assignment (2 ^ h), (1 : ℝ)) -
               ((1 / 2 : ℝ) ^ (2 ^ h)) *
                ∑ σ, (simTree σ t).errProb (reluctantDist h false) (nandEval h) -
               ((1 / 2 : ℝ) ^ (2 ^ h)) *
                ∑ σ, (simTree σ t).errProb (reluctantDist h true) (nandEval h)) * C := by
              rw [hcard_sigma]
          _ = ((1 / 2 : ℝ) ^ (2 ^ h)) *
                ((∑ _σ : Assignment (2 ^ h), (1 : ℝ)) -
                 (∑ σ, (simTree σ t).errProb (reluctantDist h false) (nandEval h)) -
                 (∑ σ, (simTree σ t).errProb (reluctantDist h true) (nandEval h))) * C := by
              ring
          _ = ((1 / 2 : ℝ) ^ (2 ^ h)) *
                ∑ σ : Assignment (2 ^ h),
                  (1 - (simTree σ t).errProb (reluctantDist h false) (nandEval h) -
                       (simTree σ t).errProb (reluctantDist h true) (nandEval h)) * C := by
              rw [mul_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
      rw [havg]
      apply mul_le_mul_of_nonneg_left _ hcoeff_nn
      calc ∑ σ : Assignment (2 ^ h),
            (1 - (simTree σ t).errProb (reluctantDist h false) (nandEval h) -
                 (simTree σ t).errProb (reluctantDist h true) (nandEval h)) * C
          ≤ ∑ σ : Assignment (2 ^ h), ∑ u : Assignment (2 ^ h),
              (reluctantDist h b).prob u * wCost w₀' w₁' (simTree σ t) u :=
            Finset.sum_le_sum fun σ _ => hIH σ
        _ = ∑ u : Assignment (2 ^ h), (reluctantDist h b).prob u *
              ∑ σ : Assignment (2 ^ h), wCost w₀' w₁' (simTree σ t) u := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
        _ ≤ ∑ u : Assignment (2 ^ h), (reluctantDist h b).prob u *
              ∑ σ : Assignment (2 ^ h), wCost w₀ w₁ t (liftInput u σ) := by
            apply Finset.sum_le_sum; intro u _
            exact mul_le_mul_of_nonneg_left
              (pointwise_coupling_ineq w₀ w₁ hw₁ t u) ((reluctantDist h b).nonneg u)
    exact ⟨hstep_b false (wRec0 w₀' w₁' h) fun σ =>
             (det_reluctant_weighted_lb h (simTree σ t) w₀' w₁' hw₀' hw₁').1,
           hstep_b true (wRec1 w₀' w₁' h) fun σ =>
             (det_reluctant_weighted_lb h (simTree σ t) w₀' w₁' hw₀' hw₁').2⟩

/-- Unweighted deterministic cost lower bound on the reluctant distributions `D_h^0` and `D_h^1`
for arbitrary deterministic trees `t : DetTree (2 ^ h)`. -/
theorem det_reluctant_cost_lb (h : ℕ) (t : DetTree (2 ^ h)) :
    (1 - t.errProb (reluctantDist h false) (nandEval h) -
         t.errProb (reluctantDist h true) (nandEval h)) * swCost0 h ≤
      t.expCost (reluctantDist h false) ∧
    (1 - t.errProb (reluctantDist h false) (nandEval h) -
         t.errProb (reluctantDist h true) (nandEval h)) * swCost1 h ≤
      t.expCost (reluctantDist h true) := by
  obtain ⟨h0, h1⟩ := det_reluctant_weighted_lb h t 1 1 (by norm_num) (by norm_num)
  obtain ⟨heq0, heq1⟩ := wRec_one_one_eq_swCost h
  rw [heq0] at h0
  rw [heq1] at h1
  have hle : ∀ b : Bool,
      ∑ x : Assignment (2 ^ h), (reluctantDist h b).prob x * wCost 1 1 t x ≤
      t.expCost (reluctantDist h b) := by
    intro b
    unfold DetTree.expCost
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (wCost_one_one_le_cost t x) ((reluctantDist h b).nonneg x)
  exact ⟨h0.trans (hle false), h1.trans (hle true)⟩

/-- **Exact Deterministic Distributional Lower Bound:**
Every exact deterministic decision tree `t` computing `NAND_h` satisfies
`swCost0 h ≤ t.expCost (reluctantDist h false)` and
`swCost1 h ≤ t.expCost (reluctantDist h true)`. -/
theorem sw86_det_reluctant_lower_bound (h : ℕ) (t : DetTree (2 ^ h))
    (ht : t.Computes (nandEval h)) :
    swCost0 h ≤ t.expCost (reluctantDist h false) ∧
    swCost1 h ≤ t.expCost (reluctantDist h true) := by
  obtain ⟨h0, h1⟩ := det_reluctant_cost_lb h t
  rw [t.errProb_eq_zero_of_computes ht (reluctantDist h false),
      t.errProb_eq_zero_of_computes ht (reluctantDist h true)] at h0 h1
  simpa using And.intro h0 h1

/-- **Saks–Wigderson Main Theorem (1986) — Exact Zero-Error Lower Bound:**
Every zero-error randomized decision tree `R : RandTree (2 ^ h)` computing `NAND_h` makes at least
`swCost0 h ≥ ((1 + √33)/4)^h` expected queries in the worst case. -/
theorem sw86_zero_error_nand_lower_bound (h : ℕ) (R : RandTree (2 ^ h))
    (hR : R.IsZeroError (nandEval h)) :
    swCost0 h ≤ R.worstExpCost ∧ swAlpha ^ h ≤ R.worstExpCost := by
  have hA : swCost0 h ≤ R.worstExpCost :=
    RandTree.yao_minimax_zero_error (nandEval h) (reluctantDist h false) (swCost0 h)
      (fun t ht => (sw86_det_reluctant_lower_bound h t ht).1) R hR
  exact ⟨hA, (swAlpha_pow_le_swCost0 h).trans hA⟩

/-- **Exact Zero-Error Optimality of Randomized Alpha–Beta (`R_0(NAND_h) = swCost0 h`):**
`randEval h` achieves worst-case expected query cost identically equal to `swCost0 h`, matching
the Saks–Wigderson lower bound with zero constant gap for every `h : ℕ`. -/
theorem sw86_exact_zero_error_optimality (h : ℕ) :
    (randEval h).IsZeroError (nandEval h) ∧
    (randEval h).worstExpCost = swCost0 h ∧
    (∀ R : RandTree (2 ^ h), R.IsZeroError (nandEval h) →
      (randEval h).worstExpCost ≤ R.worstExpCost) := by
  have hzero := randEval_isZeroError h
  have hub := (randEval_worstExpCost_le h).1
  have hlb := (sw86_zero_error_nand_lower_bound h (randEval h) hzero).1
  have heq : (randEval h).worstExpCost = swCost0 h := le_antisymm hub hlb
  refine ⟨hzero, heq, fun R hR => ?_⟩
  rw [heq]
  exact (sw86_zero_error_nand_lower_bound h R hR).1

/-- **Santha (1995) Bounded-Error Lower Bound (`R_ε(NAND_h) ≥ (1 - 2ε) · swCost0 h`):**
For every `ε ≥ 0` and every `ε`-bounded-error randomized decision tree `R : RandTree (2 ^ h)`
computing `NAND_h`, `R.worstExpCost ≥ (1 - 2 * ε) * swCost0 h ≥ (1 - 2 * ε) * ((1 + √33)/4)^h`
(for `ε ≤ 1 / 2`). -/
theorem sw86_bounded_error_nand_lb (h : ℕ) (ε : ℝ) (R : RandTree (2 ^ h))
    (hR : R.HasErrorAtMost (nandEval h) ε) :
    (1 - 2 * ε) * swCost0 h ≤ R.worstExpCost ∧
    (ε ≤ 1 / 2 → (1 - 2 * ε) * swAlpha ^ h ≤ R.worstExpCost) := by
  have hApos : 0 ≤ swCost0 h := le_of_lt (swCost_pos h).1
  have hA : (1 - 2 * ε) * swCost0 h ≤ R.worstExpCost :=
    RandTree.yao_minimax_two_dist_error (nandEval h)
      (reluctantDist h false) (reluctantDist h false) (reluctantDist h true)
      (swCost0 h) ε hApos (fun t => (det_reluctant_cost_lb h t).1) R hR
  refine ⟨hA, fun hε => ?_⟩
  have hfac : 0 ≤ 1 - 2 * ε := by linarith
  exact (mul_le_mul_of_nonneg_left (swAlpha_pow_le_swCost0 h) hfac).trans hA

/-- **Standard Two-Sided Bounded-Error (`ε = 1 / 3`) Corollary:**
Every `(1 / 3)`-error randomized decision tree computing `NAND_h` satisfies
`R.worstExpCost ≥ (1 / 3) * ((1 + √33)/4)^h`, matching `randEval h` up to a constant factor. -/
theorem sw86_one_third_error_nand_lb (h : ℕ) (R : RandTree (2 ^ h))
    (hR : R.HasErrorAtMost (nandEval h) (1 / 3)) :
    (1 / 3 : ℝ) * swAlpha ^ h ≤ R.worstExpCost ∧
    (randEval h).worstExpCost ≤ (2 / swAlpha) * swAlpha ^ h := by
  have hlb := (sw86_bounded_error_nand_lb h (1 / 3) R hR).2 (by norm_num)
  have hnorm : (1 - 2 * ((1 : ℝ) / 3)) * swAlpha ^ h = (1 / 3 : ℝ) * swAlpha ^ h := by ring
  rw [hnorm] at hlb
  exact ⟨hlb, (randEval_worstExpCost_le h).2.1⟩

end PNP.SW86GameTreeLowerBoundTheorem
