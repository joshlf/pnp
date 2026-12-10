/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.GM21PromiseAbortMinimaxCore

/-!
# Balanced Distributions, `μ`-Smart Trees, Hard Side Lemma, & Leaf Lemma (`GM21` §4)

This module formalizes Section 4 of Mika Göös and Gilbert Maystre, *A Majority Lemma for
Randomised Query Complexity* (*36th CCC*, LIPIcs Vol. 200, pp. 18:1–18:15, 2021,
`https://doi.org/10.4230/LIPIcs.CCC.2021.18`):

1. **Balanced Distributions, One-Sided Noisiness, & Relative Error (`Section 1`):**
   - Formalizes balanced input distributions `μ = ½(μ⁰ + μ¹)` (`BalancedDist g`), cube mass
     `cubeMass`, one-sided `(ε, μ, b)`-noisiness (`IsNoisyCube`), and symmetric leaf relative error
     `cubeRelErr` / `leafRelErr ∈ [0, 1/2]`.
   - Proves **Claim 11** (`re(ℓ, μ) ≥ ε` implies `(ε, μ, b)`-noisiness for both `b ∈ {0, 1}`),
     the one-sided spillover bound `ℓ(μ^{1-b}) · re(ℓ, μ) ≤ ℓ(μ^b)`, and the exact error identity
     `ℓ(μ) · re(ℓ, μ) = ½ min(ℓ(μ⁰), ℓ(μ¹))`.
2. **Reached-Leaf Disintegration, `μ`-Smart Trees, & `Claims 10 & 12` (`Section 2`):**
   - Defines canonical root-to-leaf subcube extraction `reachedLeaf t x`, proves the exact
     expectation disintegration `E_{x∼ν}[F(ℓ_x^t)] = ∑_{ℓ ∈ L(t)} ℓ(ν) · F(ℓ)`, and constructs the
     depth-preserving `μ`-smart relabeling `makeSmart μ t`.
   - Proves **Claim 10** (`P_{x∼μ}[t(x) errs] = E_{x∼μ}[re(ℓ_x^t, μ)]` for `μ`-smart `t`) and
     **Claim 12** (`E_{x∼μ^b}[re(ℓ_x^t, μ)] ≤ ε` implies `P_{x∼μ}[t(x) errs] ≤ √ε`, via the
     elementary discrete variance inequality `E[X]^2 ≤ E[X^2]`).
3. **Hard Side Lemma (`Section 3`, `c_HS = 3`):**
   - For every non-constant partial function `g`, `0 < δ < 1/32`, and
     `0 < ε ≤ min(2^{-16}, δ^{48})`, proves `D = max_ν D^ν_{1-δ, ε^{1/3}}(g) ≥ 1`,
     `R̄_{ε^{1/4}}(g) > 0`, and strict rebalancing weights `λ ∈ (0, 1)`, yielding a balanced
     distribution `μ` and hard side `b ∈ {0, 1}` such that every abort-tree `t` of depth
     `≤ δ^3 · R̄_ε(g)` satisfies `P_{μ^b}[t(x) = ⊥] > 1 - δ` or `E_{μ^b}[re(ℓ_x^t, μ)] > ε`.
4. **Leaf Lemma (`Section 4`, `c_Leaf = 10`):**
   - Invokes Hard Side Lemma at `δ̇ = δ^2`, truncates deterministic tree `t` at `Nat` floor
     `B = ⌊δ̇^3 · R̄_ε(g)⌋` (giving both `depth(t') ≤ B ≤ δ̇^3 · R̄_ε(g)` and
     `P[t'(x) = ⊥] ≤ E[q(t, x)] / (B + 1) < δ̇^2`), and aborts noisy leaves `re(ℓ) ≥ ε` to prove
     that for `0 < δ ≤ 1/6` and `0 < ε ≤ δ^{96}`, every tree `t` with
     `E_{μ^i}[q(t, x)] ≤ δ^{10} · R̄_ε(g)` reaches an `(ε, μ, b)`-noisy leaf with probability
     at least `1 - δ` on both sides `i ∈ {0, 1}`.

## References

- Mika Göös and Gilbert Maystre (2021), *A Majority Lemma for Randomised Query Complexity*,
  *36th Computational Complexity Conference (CCC 2021)*, LIPIcs Vol. 200, pp. 18:1–18:15,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.18`.
-/

set_option autoImplicit false

namespace PNP.GM21HardSideAndLeafLemmaCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth Subcube)
open PNP.RandomizedQueryAndCommCore (InputDist seqDT)
open PNP.BB19ResilientPtrSeparationCore (genQueries dtQueries)
open PNP.BB19AbortMinimaxDirectSumCore (AbortQueryDT abortInd errInd dtDistAbort dtDistErrAbort
  truncateAbortDT)
open PNP.BGKW20NoisyQueryCore (PromiseBool dtLeafSubcubes)
open PNP.ConicalJuntaAndNonnegRankCore (Cube)
open PNP.GM21PromiseAbortMinimaxCore (DomSupported DomNonempty NonConstant promiseExpQueryCost
  promiseExpQueryCost_nonneg promiseExpQueryCost_antitone promiseExpQueryCost_ge_of_nonConstant
  promiseAbortRandDepth promiseAbortDistDepth promiseAbortDistDepth_le
  promiseAbortDistDepth_antitone exists_max_promiseAbortDistDepth lemma8_promise_abort_vs_exp
  lemma9_promise_abort_minimax claim7_promiseExpQueryCost)

/-! ## Section 1: Balanced Distributions, Cube Mass, Noisiness, & Relative Error -/

/-- A balanced input distribution `μ = ½(μ⁰ + μ¹)` over `g.dom`, where `μ0` is supported on
`g⁻¹(false)` and `μ1` is supported on `g⁻¹(true)`. -/
structure BalancedDist {m : Nat} (g : PromiseBool m) where
  -- Input distribution supported on `0`-inputs `g⁻¹(false)`.
  μ0 : InputDist (Assignment m)
  -- Input distribution supported on `1`-inputs `g⁻¹(true)`.
  μ1 : InputDist (Assignment m)
  -- Every input with positive `μ0`-mass lies in `g⁻¹(false)`.
  supp0 : ∀ x : Assignment m, ¬ (g.dom x ∧ g.val x = false) → μ0.prob x = 0
  -- Every input with positive `μ1`-mass lies in `g⁻¹(true)`.
  supp1 : ∀ x : Assignment m, ¬ (g.dom x ∧ g.val x = true) → μ1.prob x = 0

/-- Select side `μ^b` (`false ↦ μ0`, `true ↦ μ1`) of a balanced distribution `μ`. -/
def BalancedDist.side {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) :
    Bool → InputDist (Assignment m)
  | false => μ.μ0
  | true => μ.μ1

/-- Balanced mixture `μ.avg := ½(μ⁰ + μ¹)` over `g.dom`. -/
noncomputable def BalancedDist.avg {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) :
    InputDist (Assignment m) where
  prob x := (1 / 2 : ℝ) * μ.μ0.prob x + (1 / 2 : ℝ) * μ.μ1.prob x
  nonneg x := add_nonneg (mul_nonneg (by norm_num) (μ.μ0.nonneg x))
    (mul_nonneg (by norm_num) (μ.μ1.nonneg x))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.μ0.sum_one, μ.μ1.sum_one]
    norm_num

/-- `μ.avg` is supported on `g.dom`. -/
theorem BalancedDist.avg_domSupported {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) :
    DomSupported g μ.avg := fun x hx => by
  dsimp only [BalancedDist.avg]
  rw [μ.supp0 x (fun h => hx h.1), μ.supp1 x (fun h => hx h.1)]
  ring

/-- Expectation under `μ.avg` equals the average of the two side expectations. -/
theorem BalancedDist.avg_expect {m : Nat} {g : PromiseBool m} (μ : BalancedDist g)
    (F : Assignment m → ℝ) :
    μ.avg.expect F = (1 / 2 : ℝ) * μ.μ0.expect F + (1 / 2 : ℝ) * μ.μ1.expect F := by
  dsimp only [InputDist.expect, BalancedDist.avg]
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Side-`b` expectation decomposition: `μ.avg.expect F = ½ (μ.side b).expect F + ½ (μ.side !b).expect F`. -/
theorem BalancedDist.avg_expect_side {m : Nat} {g : PromiseBool m} (μ : BalancedDist g)
    (b : Bool) (F : Assignment m → ℝ) :
    μ.avg.expect F = (1 / 2 : ℝ) * (μ.side b).expect F + (1 / 2 : ℝ) * (μ.side (!b)).expect F := by
  cases b
  · exact μ.avg_expect F
  · simp only [BalancedDist.side, Bool.not_true, μ.avg_expect F]; ring

/-- Any input with positive `(μ.side b).prob x` lies in `g.dom` with `g.val x = b`. -/
theorem BalancedDist.side_mem_of_pos {m : Nat} {g : PromiseBool m} (μ : BalancedDist g)
    (b : Bool) {x : Assignment m} (hpos : 0 < (μ.side b).prob x) :
    g.dom x ∧ g.val x = b := by
  by_contra hnot
  cases b with
  | false => have := μ.supp0 x hnot; dsimp only [BalancedDist.side] at hpos; linarith
  | true => have := μ.supp1 x hnot; dsimp only [BalancedDist.side] at hpos; linarith

/-- Probability mass `c(ν) = P_{x ∼ ν}[c.mem x = true]` of a conjunction `c : Cube m`. -/
def cubeMass {m : Nat} (c : Cube m) (ν : InputDist (Assignment m)) : ℝ :=
  ν.expect fun x => if c.mem x then 1 else 0

/-- Probability mass `ℓ(ν)` of a decision-tree leaf subcube `ℓ : Subcube m α`. -/
def subcubeMass {m : Nat} {α : Type} (ℓ : Subcube m α) (ν : InputDist (Assignment m)) : ℝ :=
  cubeMass (Cube.ofSubcube ℓ) ν

/-- `cubeMass c ν` lies in `[0, 1]`. -/
theorem cubeMass_bounds {m : Nat} (c : Cube m) (ν : InputDist (Assignment m)) :
    0 ≤ cubeMass c ν ∧ cubeMass c ν ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (ν.nonneg x) (by dsimp only; split_ifs <;> norm_num)
  · calc cubeMass c ν ≤ ∑ x : Assignment m, ν.prob x * 1 :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (by dsimp only; split_ifs <;> norm_num) (ν.nonneg x)
      _ = 1 := by simp [ν.sum_one]

/-- `cubeMass` depends only on the indicator `c.mem`. -/
theorem cubeMass_congr {m : Nat} {c₁ c₂ : Cube m} (h : ∀ x : Assignment m, c₁.mem x = c₂.mem x)
    (ν : InputDist (Assignment m)) : cubeMass c₁ ν = cubeMass c₂ ν := by
  dsimp only [cubeMass, InputDist.expect]
  exact Finset.sum_congr rfl fun x _ => by rw [h x]

/-- One-sided `(ε, μ, b)`-noisiness of a conjunction `c : Cube m`:
`c(μ^{1-b}) ≥ ε · c(μ^b)`. -/
def IsNoisyCube {m : Nat} {g : PromiseBool m} (ε : ℝ) (μ : BalancedDist g) (b : Bool)
    (c : Cube m) : Prop :=
  ε * cubeMass c (μ.side b) ≤ cubeMass c (μ.side (!b))

/-- `{0, 1}`-valued real indicator of `IsNoisyCube ε μ b c`. -/
noncomputable def noisyInd {m : Nat} {g : PromiseBool m} (ε : ℝ) (μ : BalancedDist g) (b : Bool)
    (c : Cube m) : ℝ := by
  classical
  exact if IsNoisyCube ε μ b c then 1 else 0

/-- `IsNoisyCube` is invariant under extensional equality of cube indicators. -/
theorem isNoisyCube_congr {m : Nat} {g : PromiseBool m} {ε : ℝ} {μ : BalancedDist g} {b : Bool}
    {c₁ c₂ : Cube m} (h : ∀ x : Assignment m, c₁.mem x = c₂.mem x) :
    IsNoisyCube ε μ b c₁ ↔ IsNoisyCube ε μ b c₂ := by
  dsimp only [IsNoisyCube]
  rw [cubeMass_congr h, cubeMass_congr h]

/-- `noisyInd` is invariant under extensional equality of cube indicators. -/
theorem noisyInd_congr {m : Nat} {g : PromiseBool m} {ε : ℝ} {μ : BalancedDist g} {b : Bool}
    {c₁ c₂ : Cube m} (h : ∀ x : Assignment m, c₁.mem x = c₂.mem x) :
    noisyInd ε μ b c₁ = noisyInd ε μ b c₂ := by
  classical
  dsimp only [noisyInd]
  simp only [isNoisyCube_congr h]

/-- Symmetric relative error `re(c, μ) := min(c(μ⁰), c(μ¹)) / (c(μ⁰) + c(μ¹))` of a cube `c`. -/
noncomputable def cubeRelErr {m : Nat} {g : PromiseBool m} (c : Cube m)
    (μ : BalancedDist g) : ℝ :=
  min (cubeMass c μ.μ0) (cubeMass c μ.μ1) / (cubeMass c μ.μ0 + cubeMass c μ.μ1)

/-- Relative error `re(ℓ, μ)` of an abort-tree leaf `ℓ`: `0` on aborting leaves (`none`), and
`cubeRelErr (Cube.ofSubcube ℓ) μ` on non-aborting leaves (`some _`). -/
noncomputable def leafRelErr {m : Nat} {g : PromiseBool m} (ℓ : Subcube m (Option Bool))
    (μ : BalancedDist g) : ℝ :=
  match ℓ.val with
  | none => 0
  | some _ => cubeRelErr (Cube.ofSubcube ℓ) μ

/-- `cubeRelErr c μ` lies in `[0, 1/2]`. -/
theorem cubeRelErr_bounds {m : Nat} {g : PromiseBool m} (c : Cube m) (μ : BalancedDist g) :
    0 ≤ cubeRelErr c μ ∧ cubeRelErr c μ ≤ 1 / 2 := by
  have h0 := (cubeMass_bounds c μ.μ0).1
  have h1 := (cubeMass_bounds c μ.μ1).1
  dsimp only [cubeRelErr]
  constructor
  · exact div_nonneg (le_min h0 h1) (add_nonneg h0 h1)
  · rcases eq_or_lt_of_le (add_nonneg h0 h1) with hsum0 | hsum_pos
    · rw [← hsum0, div_zero]; norm_num
    · rw [div_le_div_iff₀ hsum_pos (by norm_num : (0 : ℝ) < 2)]
      have hm0 : min (cubeMass c μ.μ0) (cubeMass c μ.μ1) ≤ cubeMass c μ.μ0 := min_le_left _ _
      have hm1 : min (cubeMass c μ.μ0) (cubeMass c μ.μ1) ≤ cubeMass c μ.μ1 := min_le_right _ _
      linarith

/-- `leafRelErr ℓ μ` lies in `[0, 1/2]`. -/
theorem leafRelErr_bounds {m : Nat} {g : PromiseBool m} (ℓ : Subcube m (Option Bool))
    (μ : BalancedDist g) : 0 ≤ leafRelErr ℓ μ ∧ leafRelErr ℓ μ ≤ 1 / 2 := by
  dsimp only [leafRelErr]
  cases ℓ.val with
  | none => norm_num
  | some _ => exact cubeRelErr_bounds (Cube.ofSubcube ℓ) μ

/-- **Claim 11 (GM21 §4.2):**
If `re(c, μ) ≥ ε`, then `c` is `(ε, μ, b)`-noisy for both `b ∈ {false, true}`. -/
theorem claim11_relErr_implies_noisy {m : Nat} {g : PromiseBool m} {c : Cube m}
    {μ : BalancedDist g} {ε : ℝ} (hε : 0 ≤ ε) (hre : ε ≤ cubeRelErr c μ) (b : Bool) :
    IsNoisyCube ε μ b c := by
  have h0 := (cubeMass_bounds c μ.μ0).1
  have h1 := (cubeMass_bounds c μ.μ1).1
  dsimp only [IsNoisyCube]
  rcases eq_or_lt_of_le (add_nonneg h0 h1) with hsum0 | hsum_pos
  · have hm0 : cubeMass c μ.μ0 = 0 := by linarith
    have hm1 : cubeMass c μ.μ1 = 0 := by linarith
    cases b <;> simp [BalancedDist.side, hm0, hm1]
  · dsimp only [cubeRelErr] at hre
    have hmul : ε * (cubeMass c μ.μ0 + cubeMass c μ.μ1) ≤
        min (cubeMass c μ.μ0) (cubeMass c μ.μ1) := (le_div_iff₀ hsum_pos).mp hre
    cases b with
    | false =>
        simp only [BalancedDist.side, Bool.not_false]
        have hmin : min (cubeMass c μ.μ0) (cubeMass c μ.μ1) ≤ cubeMass c μ.μ1 := min_le_right _ _
        nlinarith
    | true =>
        simp only [BalancedDist.side, Bool.not_true]
        have hmin : min (cubeMass c μ.μ0) (cubeMass c μ.μ1) ≤ cubeMass c μ.μ0 := min_le_left _ _
        nlinarith

/-- One-sided spillover inequality: `c(μ^{!b}) · re(c, μ) ≤ c(μ^b)` for both `b ∈ {false, true}`. -/
theorem cubeMass_ge_mul_relErr {m : Nat} {g : PromiseBool m} (c : Cube m)
    (μ : BalancedDist g) (b : Bool) :
    cubeMass c (μ.side (!b)) * cubeRelErr c μ ≤ cubeMass c (μ.side b) := by
  have h0 := (cubeMass_bounds c μ.μ0).1
  have h1 := (cubeMass_bounds c μ.μ1).1
  dsimp only [cubeRelErr]
  rcases eq_or_lt_of_le (add_nonneg h0 h1) with hsum0 | hsum_pos
  · rw [← hsum0, div_zero, mul_zero]; exact (cubeMass_bounds c (μ.side b)).1
  · have hside_le : cubeMass c (μ.side (!b)) ≤ cubeMass c μ.μ0 + cubeMass c μ.μ1 := by
      cases b <;> simp only [BalancedDist.side, Bool.not_false, Bool.not_true] <;> linarith
    have hmin_le : min (cubeMass c μ.μ0) (cubeMass c μ.μ1) ≤ cubeMass c (μ.side b) := by
      cases b with
      | false => exact min_le_left _ _
      | true => exact min_le_right _ _
    have hfrac_le : cubeMass c (μ.side (!b)) / (cubeMass c μ.μ0 + cubeMass c μ.μ1) ≤ 1 :=
      (div_le_one hsum_pos).mpr hside_le
    have hmin_nn : 0 ≤ min (cubeMass c μ.μ0) (cubeMass c μ.μ1) := le_min h0 h1
    calc cubeMass c (μ.side (!b)) *
            (min (cubeMass c μ.μ0) (cubeMass c μ.μ1) / (cubeMass c μ.μ0 + cubeMass c μ.μ1))
        = (cubeMass c (μ.side (!b)) / (cubeMass c μ.μ0 + cubeMass c μ.μ1)) *
            min (cubeMass c μ.μ0) (cubeMass c μ.μ1) := by ring
      _ ≤ 1 * min (cubeMass c μ.μ0) (cubeMass c μ.μ1) :=
          mul_le_mul_of_nonneg_right hfrac_le hmin_nn
      _ ≤ cubeMass c (μ.side b) := by linarith

/-- Leaf spillover inequality: `ℓ(μ^{!b}) · re(ℓ, μ) ≤ ℓ(μ^b)`. -/
theorem subcubeMass_ge_mul_leafRelErr {m : Nat} {g : PromiseBool m} (ℓ : Subcube m (Option Bool))
    (μ : BalancedDist g) (b : Bool) :
    subcubeMass ℓ (μ.side (!b)) * leafRelErr ℓ μ ≤ subcubeMass ℓ (μ.side b) := by
  dsimp only [leafRelErr, subcubeMass]
  cases ℓ.val with
  | none => rw [mul_zero]; exact (cubeMass_bounds _ _).1
  | some _ => exact cubeMass_ge_mul_relErr (Cube.ofSubcube ℓ) μ b

/-- Exact balanced mass-error product identity:
`c(μ.avg) · re(c, μ) = ½ min(c(μ⁰), c(μ¹))`. -/
theorem cubeMass_avg_mul_relErr {m : Nat} {g : PromiseBool m} (c : Cube m)
    (μ : BalancedDist g) :
    cubeMass c μ.avg * cubeRelErr c μ = (1 / 2 : ℝ) * min (cubeMass c μ.μ0) (cubeMass c μ.μ1) := by
  have havg : cubeMass c μ.avg = (1 / 2 : ℝ) * cubeMass c μ.μ0 + (1 / 2 : ℝ) * cubeMass c μ.μ1 :=
    μ.avg_expect _
  have h0 := (cubeMass_bounds c μ.μ0).1
  have h1 := (cubeMass_bounds c μ.μ1).1
  rw [havg]
  dsimp only [cubeRelErr]
  rcases eq_or_lt_of_le (add_nonneg h0 h1) with hsum0 | hsum_pos
  · have hm0 : cubeMass c μ.μ0 = 0 := by linarith
    have hm1 : cubeMass c μ.μ1 = 0 := by linarith
    simp [hm0, hm1]
  · have hne : cubeMass c μ.μ0 + cubeMass c μ.μ1 ≠ 0 := ne_of_gt hsum_pos
    field_simp [hne]

/-! ## Section 2: Reached Leaf, Expectation Disintegration, `μ`-Smart Trees, & `Claims 10 & 12` -/

/-- Auxiliary root-to-leaf path extraction matching `dtLeafSubcubes` identically. -/
def reachedLeafAux {m : Nat} {α : Type} :
    QueryDT (Fin m) Bool α → (fixed : List (Fin m)) → fixed.Nodup → (Fin m → Bool) →
    Assignment m → Subcube m α
  | .leaf out, fixed, hnd, assign, _ => ⟨fixed, hnd, assign, out⟩
  | .branch v k, fixed, hnd, assign, x =>
      if hv : v ∈ fixed then
        reachedLeafAux (k (assign v)) fixed hnd assign x
      else
        reachedLeafAux (k (x v)) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
          (fun w => if w = v then x v else assign w) x

/-- Canonical leaf subcube `ℓ_x^t ∈ L(t)` reached by deterministic tree `t` on input `x`. -/
def reachedLeaf {m : Nat} {α : Type} (t : QueryDT (Fin m) Bool α) (x : Assignment m) :
    Subcube m α :=
  reachedLeafAux t [] List.nodup_nil (fun _ => false) x

private theorem reachedLeafAux_val {m : Nat} {α : Type} :
    ∀ (t : QueryDT (Fin m) Bool α) (fixed : List (Fin m)) (hnd : fixed.Nodup) (assign : Fin m → Bool)
      (x : Assignment m), (∀ u ∈ fixed, x u = assign u) →
      (reachedLeafAux t fixed hnd assign x).val = t.eval x
  | .leaf _, _, _, _, _, _ => rfl
  | .branch v k, fixed, hnd, assign, x, hag => by
      dsimp only [reachedLeafAux, QueryDT.eval]
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte]
        rw [reachedLeafAux_val (k (assign v)) fixed hnd assign x hag, ← hag v hv]
      · simp only [hv, ↓reduceDIte]
        exact reachedLeafAux_val (k (x v)) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩) _ x
          fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hus
            · simp
            · have huv : u ≠ v := fun h => hv (h ▸ hus)
              simp only [huv, ↓reduceIte]; exact hag u hus

/-- The output label of `reachedLeaf t x` equals `t.eval x`. -/
theorem reachedLeaf_val {m : Nat} {α : Type} (t : QueryDT (Fin m) Bool α) (x : Assignment m) :
    (reachedLeaf t x).val = t.eval x :=
  reachedLeafAux_val t [] List.nodup_nil (fun _ => false) x
    (fun _ h => False.elim (List.not_mem_nil h))

private def leafListAux {m : Nat} {α : Type} :
    QueryDT (Fin m) Bool α → (fixed : List (Fin m)) → fixed.Nodup → (Fin m → Bool) →
    List (Subcube m α)
  | .leaf out, fixed, hnd, assign => [⟨fixed, hnd, assign, out⟩]
  | .branch v k, fixed, hnd, assign =>
      if hv : v ∈ fixed then
        leafListAux (k (assign v)) fixed hnd assign
      else
        leafListAux (k false) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
          (fun w => if w = v then false else assign w) ++
        leafListAux (k true) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
          (fun w => if w = v then true else assign w)

/-- Explicit leaf subcube list `L(t)` matching `BGKW20NoisyQueryCore.dtLeafSubcubes` definitionally. -/
def leafList {m : Nat} {α : Type} (t : QueryDT (Fin m) Bool α) : List (Subcube m α) :=
  leafListAux t [] List.nodup_nil (fun _ => false)

private theorem leafListAux_extends {m : Nat} {α : Type} :
    ∀ (t : QueryDT (Fin m) Bool α) (fixed : List (Fin m)) (hnd : fixed.Nodup) (assign : Fin m → Bool)
      {c : Subcube m α}, c ∈ leafListAux t fixed hnd assign →
      ∀ u ∈ fixed, u ∈ c.fixed ∧ c.assign u = assign u
  | .leaf _, fixed, _, assign, c, hc => by
      rcases List.mem_singleton.mp hc with rfl
      intro u hu; exact ⟨hu, rfl⟩
  | .branch v k, fixed, hnd, assign, c, hc => by
      dsimp only [leafListAux] at hc
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte] at hc
        exact leafListAux_extends (k (assign v)) fixed hnd assign hc
      · simp only [hv, ↓reduceDIte] at hc
        rcases List.mem_append.mp hc with hL | hR
        · intro u hu
          have huv : u ≠ v := fun h => hv (h ▸ hu)
          simpa [huv] using leafListAux_extends (k false) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hL u (List.mem_cons_of_mem v hu)
        · intro u hu
          have huv : u ≠ v := fun h => hv (h ▸ hu)
          simpa [huv] using leafListAux_extends (k true) (v :: fixed)
            (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hR u (List.mem_cons_of_mem v hu)

private theorem leafListAux_sum_fun {m : Nat} {α : Type} :
    ∀ (t : QueryDT (Fin m) Bool α) (fixed : List (Fin m)) (hnd : fixed.Nodup) (assign : Fin m → Bool)
      (x : Assignment m) (F : Subcube m α → ℝ), (∀ u ∈ fixed, x u = assign u) →
      ((leafListAux t fixed hnd assign).map fun ℓ => if ℓ.mem x then F ℓ else 0).sum =
        F (reachedLeafAux t fixed hnd assign x)
  | .leaf out, fixed, hnd, assign, x, F, hag => by
      dsimp only [leafListAux, reachedLeafAux]
      have hmem : (⟨fixed, hnd, assign, out⟩ : Subcube m α).mem x = true :=
        List.all_eq_true.mpr fun u hu => beq_iff_eq.mpr (hag u hu)
      simp [hmem]
  | .branch v k, fixed, hnd, assign, x, F, hag => by
      by_cases hv : v ∈ fixed
      · simp only [leafListAux, reachedLeafAux, hv, ↓reduceDIte]
        exact leafListAux_sum_fun (k (assign v)) fixed hnd assign x F hag
      · simp only [leafListAux, reachedLeafAux, hv, ↓reduceDIte, List.map_append, List.sum_append]
        have hz_all : ∀ l : List (Subcube m α), (∀ ℓ ∈ l, ℓ.mem x = false) →
            (l.map fun ℓ => if ℓ.mem x then F ℓ else 0).sum = 0 := fun l hl => by
          induction l with
          | nil => simp
          | cons a as ih =>
              simp [hl a List.mem_cons_self, ih fun d hd => hl d (List.mem_cons_of_mem a hd)]
        cases hxv : x v with
        | false =>
            have hL := leafListAux_sum_fun (k false) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
              (fun w => if w = v then false else assign w) x F fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hus
                · simpa using hxv
                · have huv : u ≠ v := fun h => hv (h ▸ hus)
                  simp only [huv, ↓reduceIte]; exact hag u hus
            have hR0 : ((leafListAux (k true) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
                (fun w => if w = v then true else assign w)).map
                fun ℓ => if ℓ.mem x then F ℓ else 0).sum = 0 := by
              apply hz_all; intro ℓ hℓ
              obtain ⟨hv_mem, hv_eq⟩ := leafListAux_extends (k true) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hℓ v List.mem_cons_self
              by_contra hnt
              have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt) v hv_mem
              have hzv := eq_of_beq hall
              simp only [↓reduceIte] at hv_eq; rw [hxv, hv_eq] at hzv; cases hzv
            rw [hR0, add_zero]
            simpa [hxv] using hL
        | true =>
            have hR := leafListAux_sum_fun (k true) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
              (fun w => if w = v then true else assign w) x F fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hus
                · simpa using hxv
                · have huv : u ≠ v := fun h => hv (h ▸ hus)
                  simp only [huv, ↓reduceIte]; exact hag u hus
            have hL0 : ((leafListAux (k false) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
                (fun w => if w = v then false else assign w)).map
                fun ℓ => if ℓ.mem x then F ℓ else 0).sum = 0 := by
              apply hz_all; intro ℓ hℓ
              obtain ⟨hv_mem, hv_eq⟩ := leafListAux_extends (k false) (v :: fixed)
                (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hℓ v List.mem_cons_self
              by_contra hnt
              have hall := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hnt) v hv_mem
              have hzv := eq_of_beq hall
              simp only [↓reduceIte] at hv_eq; rw [hxv, hv_eq] at hzv; cases hzv
            rw [hL0, zero_add]
            simpa [hxv] using hR

/-- Pointwise partition-of-unity sum identity for `leafList t` and `reachedLeaf t x`. -/
theorem leafList_sum_fun {m : Nat} {α : Type} (t : QueryDT (Fin m) Bool α) (x : Assignment m)
    (F : Subcube m α → ℝ) :
    ((leafList t).map fun ℓ => if ℓ.mem x then F ℓ else 0).sum = F (reachedLeaf t x) :=
  leafListAux_sum_fun t [] List.nodup_nil (fun _ => false) x F
    (fun _ h => False.elim (List.not_mem_nil h))

/-- Every leaf in `leafList t` has width at most `dtDepth t`. -/
theorem leafList_width_le {m : Nat} {α : Type} (t : QueryDT (Fin m) Bool α)
    {ℓ : Subcube m α} (hℓ : ℓ ∈ leafList t) : ℓ.fixed.length ≤ dtDepth t := by
  have haux : ∀ (t : QueryDT (Fin m) Bool α) (fixed : List (Fin m)) (hnd : fixed.Nodup)
      (assign : Fin m → Bool) {c : Subcube m α}, c ∈ leafListAux t fixed hnd assign →
      c.fixed.length ≤ fixed.length + dtDepth t := by
    intro t
    induction t with
    | leaf _ =>
        intro fixed _ _ c hc; rcases List.mem_singleton.mp hc with rfl; simp [dtDepth]
    | branch v k ih =>
        intro fixed hnd assign c hc
        dsimp only [leafListAux] at hc
        by_cases hv : v ∈ fixed
        · simp only [hv, ↓reduceDIte] at hc
          have h := ih (assign v) fixed hnd assign hc
          dsimp only [dtDepth]; cases hav : assign v <;> rw [hav] at h <;> omega
        · simp only [hv, ↓reduceDIte] at hc
          dsimp only [dtDepth]
          rcases List.mem_append.mp hc with hL | hR
          · have h := ih false (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hL
            simp only [List.length_cons] at h
            have := Nat.le_max_left (dtDepth (k false)) (dtDepth (k true)); omega
          · have h := ih true (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩) _ hR
            simp only [List.length_cons] at h
            have := Nat.le_max_right (dtDepth (k false)) (dtDepth (k true)); omega
  simpa using haux t [] List.nodup_nil (fun _ => false) hℓ

/-- **Leaf Disintegration Identity:**
For any tree `t`, input distribution `ν`, and leaf observable `F : Subcube m α → ℝ`,
`E_{x ∼ ν}[F(ℓ_x^t)] = ∑_{ℓ ∈ L(t)} ℓ(ν) · F(ℓ)`. -/
theorem leafList_expect_eq {m : Nat} {α : Type} (t : QueryDT (Fin m) Bool α)
    (ν : InputDist (Assignment m)) (F : Subcube m α → ℝ) :
    ν.expect (fun x => F (reachedLeaf t x)) =
      ((leafList t).map fun ℓ => subcubeMass ℓ ν * F ℓ).sum := by
  dsimp only [InputDist.expect]
  have h1 : ∑ x : Assignment m, ν.prob x * F (reachedLeaf t x) =
      ∑ x : Assignment m, ((leafList t).map fun ℓ =>
        ν.prob x * (if ℓ.mem x then 1 else 0) * F ℓ).sum := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← leafList_sum_fun t x F]
    have hmul : ∀ L : List (Subcube m α),
        ν.prob x * (L.map fun ℓ => if ℓ.mem x then F ℓ else 0).sum =
        (L.map fun ℓ => ν.prob x * (if ℓ.mem x then 1 else 0) * F ℓ).sum := fun L => by
      induction L with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, ih]
          cases a.mem x <;> simp
    exact hmul (leafList t)
  rw [h1]
  have hswap : ∀ (L : List (Subcube m α)),
      ∑ x : Assignment m, (L.map fun ℓ => ν.prob x * (if ℓ.mem x then 1 else 0) * F ℓ).sum =
      (L.map fun ℓ => subcubeMass ℓ ν * F ℓ).sum := fun L => by
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        congr 1
        dsimp only [subcubeMass, cubeMass, InputDist.expect]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Cube.ofSubcube_mem]
  exact hswap (leafList t)

/-- Total leaf mass sums to `1` under any input distribution `ν`. -/
theorem leafList_mass_sum_one {m : Nat} {α : Type} (t : QueryDT (Fin m) Bool α)
    (ν : InputDist (Assignment m)) :
    ((leafList t).map fun ℓ => subcubeMass ℓ ν).sum = 1 := by
  have h := leafList_expect_eq t ν (fun _ => 1)
  have h1 : ν.expect (fun _ => (1 : ℝ)) = 1 := by
    dsimp only [InputDist.expect]; simp [ν.sum_one]
  rw [h1] at h
  simpa using h.symm

/-- A deterministic abort-tree `t` is `μ`-smart if every non-aborting leaf `ℓ ∈ L(t)` outputs a
Boolean value `b` maximizing `ℓ(μ^b)`. -/
def IsSmart {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) (t : AbortQueryDT m Bool) : Prop :=
  ∀ ℓ ∈ leafList t,
    (ℓ.val = some false → subcubeMass ℓ μ.μ1 ≤ subcubeMass ℓ μ.μ0) ∧
    (ℓ.val = some true → subcubeMass ℓ μ.μ0 ≤ subcubeMass ℓ μ.μ1)

/-- Relabel a non-aborting leaf subcube to its `μ`-smart output bit. -/
noncomputable def smartRelabel {m : Nat} {g : PromiseBool m} (μ : BalancedDist g)
    (ℓ : Subcube m (Option Bool)) : Subcube m (Option Bool) :=
  match ℓ.val with
  | none => ℓ
  | some _ =>
      let c : Subcube m (Option Bool) := ⟨ℓ.fixed, ℓ.fixed_nodup, ℓ.assign, none⟩
      ⟨ℓ.fixed, ℓ.fixed_nodup, ℓ.assign,
        some (if subcubeMass c μ.μ1 ≤ subcubeMass c μ.μ0 then false else true)⟩

private noncomputable def makeSmartAux {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) :
    AbortQueryDT m Bool → (fixed : List (Fin m)) → fixed.Nodup → (Fin m → Bool) →
    AbortQueryDT m Bool
  | .leaf none, _, _, _ => .leaf none
  | .leaf (some _), fixed, hnd, assign =>
      let c : Subcube m (Option Bool) := ⟨fixed, hnd, assign, none⟩
      .leaf (some (if subcubeMass c μ.μ1 ≤ subcubeMass c μ.μ0 then false else true))
  | .branch v k, fixed, hnd, assign =>
      if hv : v ∈ fixed then
        makeSmartAux μ (k (assign v)) fixed hnd assign
      else
        .branch v fun b =>
          makeSmartAux μ (k b) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
            (fun w => if w = v then b else assign w)

/-- Convert any deterministic abort-tree `t` into a `μ`-smart abort-tree without increasing depth
or changing abort behavior or relative error at any leaf. -/
noncomputable def makeSmart {m : Nat} {g : PromiseBool m} (μ : BalancedDist g)
    (t : AbortQueryDT m Bool) : AbortQueryDT m Bool :=
  makeSmartAux μ t [] List.nodup_nil (fun _ => false)

private theorem makeSmartAux_depth_le {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) :
    ∀ (t : AbortQueryDT m Bool) (fixed : List (Fin m)) (hnd : fixed.Nodup) (assign : Fin m → Bool),
      dtDepth (makeSmartAux μ t fixed hnd assign) ≤ dtDepth t
  | .leaf none, _, _, _ => Nat.le_refl 0
  | .leaf (some _), _, _, _ => Nat.le_refl 0
  | .branch v k, fixed, hnd, assign => by
      dsimp only [makeSmartAux, dtDepth]
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte]
        have h := makeSmartAux_depth_le μ (k (assign v)) fixed hnd assign
        cases hav : assign v <;> rw [hav] at h <;> omega
      · simp only [hv, ↓reduceDIte, dtDepth]
        have h0 := makeSmartAux_depth_le μ (k false) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then false else assign w)
        have h1 := makeSmartAux_depth_le μ (k true) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then true else assign w)
        omega

private theorem leafListAux_makeSmartAux {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) :
    ∀ (t : AbortQueryDT m Bool) (fixed : List (Fin m)) (hnd : fixed.Nodup) (assign : Fin m → Bool),
      leafListAux (makeSmartAux μ t fixed hnd assign) fixed hnd assign =
        (leafListAux t fixed hnd assign).map (smartRelabel μ)
  | .leaf none, fixed, hnd, assign => rfl
  | .leaf (some _), fixed, hnd, assign => rfl
  | .branch v k, fixed, hnd, assign => by
      dsimp only [makeSmartAux]
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte]
        have ih := leafListAux_makeSmartAux μ (k (assign v)) fixed hnd assign
        simpa only [leafListAux, hv, ↓reduceDIte] using ih
      · simp only [hv, ↓reduceDIte, leafListAux, List.map_append]
        have ih0 := leafListAux_makeSmartAux μ (k false) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then false else assign w)
        have ih1 := leafListAux_makeSmartAux μ (k true) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then true else assign w)
        rw [ih0, ih1]

private theorem reachedLeafAux_makeSmartAux {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) :
    ∀ (t : AbortQueryDT m Bool) (fixed : List (Fin m)) (hnd : fixed.Nodup) (assign : Fin m → Bool)
      (x : Assignment m),
      reachedLeafAux (makeSmartAux μ t fixed hnd assign) fixed hnd assign x =
        smartRelabel μ (reachedLeafAux t fixed hnd assign x)
  | .leaf none, _, _, _, _ => rfl
  | .leaf (some _), _, _, _, _ => rfl
  | .branch v k, fixed, hnd, assign, x => by
      dsimp only [makeSmartAux]
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte]
        have ih := reachedLeafAux_makeSmartAux μ (k (assign v)) fixed hnd assign x
        simpa only [reachedLeafAux, hv, ↓reduceDIte] using ih
      · simp only [hv, ↓reduceDIte, reachedLeafAux]
        exact reachedLeafAux_makeSmartAux μ (k (x v)) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then x v else assign w) x

/-- Complete specification of `makeSmart μ t`: preserves depth bound, makes `t` `μ`-smart, and
preserves `abortInd` and `leafRelErr` pointwise on every input `x`. -/
theorem makeSmart_spec {m : Nat} {g : PromiseBool m} (μ : BalancedDist g)
    (t : AbortQueryDT m Bool) :
    dtDepth (makeSmart μ t) ≤ dtDepth t ∧
    IsSmart μ (makeSmart μ t) ∧
    (∀ x : Assignment m, abortInd (makeSmart μ t) x = abortInd t x) ∧
    (∀ x : Assignment m, leafRelErr (reachedLeaf (makeSmart μ t) x) μ =
      leafRelErr (reachedLeaf t x) μ) := by
  refine ⟨makeSmartAux_depth_le μ t [] List.nodup_nil (fun _ => false), ?_, fun x => ?_, fun x => ?_⟩
  · intro ℓ hℓ
    have hmap := leafListAux_makeSmartAux μ t [] List.nodup_nil (fun _ => false)
    dsimp only [leafList, makeSmart] at hℓ
    rw [hmap] at hℓ
    obtain ⟨ℓ₀, _, rfl⟩ := List.mem_map.mp hℓ
    dsimp only [smartRelabel]
    cases hlv : ℓ₀.val with
    | none =>
        constructor <;> intro h <;> (rw [hlv] at h; cases h)
    | some _ =>
        dsimp only
        split_ifs with hle
        · exact ⟨fun _ => hle, fun h => False.elim (by cases h)⟩
        · exact ⟨fun h => False.elim (by cases h), fun _ => le_of_lt (not_le.mp hle)⟩
  · have hrl : reachedLeaf (makeSmart μ t) x = smartRelabel μ (reachedLeaf t x) :=
      reachedLeafAux_makeSmartAux μ t [] List.nodup_nil (fun _ => false) x
    have hv1 := reachedLeaf_val (makeSmart μ t) x
    have hv2 := reachedLeaf_val t x
    have hnone_iff : ∀ ℓ : Subcube m (Option Bool),
        (smartRelabel μ ℓ).val = none ↔ ℓ.val = none := fun ℓ => by
      dsimp only [smartRelabel]
      cases h : ℓ.val <;> simp [h]
    have hv_eq : (makeSmart μ t).eval x = none ↔ t.eval x = none := by
      rw [← hv1, hrl, ← hv2]; exact hnone_iff (reachedLeaf t x)
    dsimp only [abortInd]
    simp only [hv_eq]
  · have hrl : reachedLeaf (makeSmart μ t) x = smartRelabel μ (reachedLeaf t x) :=
      reachedLeafAux_makeSmartAux μ t [] List.nodup_nil (fun _ => false) x
    rw [hrl]
    dsimp only [smartRelabel, leafRelErr]
    cases hval : (reachedLeaf t x).val with
    | none => simp [hval]
    | some _ => simp [Cube.ofSubcube]

/-- **Claim 10 (GM21 §4.2):**
For every `μ`-smart abort-tree `t`, `P_{x ∼ μ}[t(x) errs] = E_{x ∼ μ}[re(ℓ_x^t, μ)]`. -/
theorem claim10_smart_err_eq_exp_relErr {m : Nat} {g : PromiseBool m} {μ : BalancedDist g}
    {t : AbortQueryDT m Bool} (hsmart : IsSmart μ t) :
    dtDistErrAbort t g.val μ.avg = μ.avg.expect fun x => leafRelErr (reachedLeaf t x) μ := by
  rw [leafList_expect_eq t μ.avg (fun ℓ => leafRelErr ℓ μ)]
  dsimp only [dtDistErrAbort]
  rw [μ.avg_expect]
  have herr0 : μ.μ0.expect (fun x => errInd t g.val x) =
      μ.μ0.expect (fun x => if (reachedLeaf t x).val = some true then (1 : ℝ) else 0) := by
    dsimp only [InputDist.expect]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases eq_or_lt_of_le (μ.μ0.nonneg x) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hg0 : g.val x = false := (μ.side_mem_of_pos false hpos).2
      dsimp only [errInd]
      rw [← reachedLeaf_val t x, hg0]
      cases (reachedLeaf t x).val with
      | none => simp
      | some b => cases b <;> simp
  have herr1 : μ.μ1.expect (fun x => errInd t g.val x) =
      μ.μ1.expect (fun x => if (reachedLeaf t x).val = some false then (1 : ℝ) else 0) := by
    dsimp only [InputDist.expect]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases eq_or_lt_of_le (μ.μ1.nonneg x) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hg1 : g.val x = true := (μ.side_mem_of_pos true hpos).2
      dsimp only [errInd]
      rw [← reachedLeaf_val t x, hg1]
      cases (reachedLeaf t x).val with
      | none => simp
      | some b => cases b <;> simp
  rw [herr0, herr1,
    leafList_expect_eq t μ.μ0 (fun ℓ => if ℓ.val = some true then (1 : ℝ) else 0),
    leafList_expect_eq t μ.μ1 (fun ℓ => if ℓ.val = some false then (1 : ℝ) else 0)]
  have hcomb : ∀ L : List (Subcube m (Option Bool)),
      (∀ ℓ ∈ L, (ℓ.val = some false → subcubeMass ℓ μ.μ1 ≤ subcubeMass ℓ μ.μ0) ∧
                (ℓ.val = some true → subcubeMass ℓ μ.μ0 ≤ subcubeMass ℓ μ.μ1)) →
      (1 / 2 : ℝ) * (L.map fun ℓ => subcubeMass ℓ μ.μ0 * if ℓ.val = some true then 1 else 0).sum +
      (1 / 2 : ℝ) * (L.map fun ℓ => subcubeMass ℓ μ.μ1 * if ℓ.val = some false then 1 else 0).sum =
      (L.map fun ℓ => subcubeMass ℓ μ.avg * leafRelErr ℓ μ).sum := fun L hL => by
    induction L with
    | nil => simp
    | cons ℓ ls ih =>
        have hhead := hL ℓ List.mem_cons_self
        have htail := ih fun c hc => hL c (List.mem_cons_of_mem ℓ hc)
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hterm : (1 / 2 : ℝ) * (subcubeMass ℓ μ.μ0 * if ℓ.val = some true then 1 else 0) +
            (1 / 2 : ℝ) * (subcubeMass ℓ μ.μ1 * if ℓ.val = some false then 1 else 0) =
            subcubeMass ℓ μ.avg * leafRelErr ℓ μ := by
          dsimp only [leafRelErr]
          cases hlv : ℓ.val with
          | none => simp
          | some b =>
              have hprod := cubeMass_avg_mul_relErr (Cube.ofSubcube ℓ) μ
              dsimp only [subcubeMass] at hhead ⊢
              rw [hprod]
              cases b with
              | false =>
                  have hle := hhead.1 hlv
                  simp only [↓reduceIte, mul_zero, zero_add, mul_one,
                    Option.some.injEq, Bool.false_eq_true]
                  rw [min_eq_right hle]
              | true =>
                  have hle := hhead.2 hlv
                  simp only [↓reduceIte, mul_one, Option.some.injEq, Bool.true_eq_false, mul_zero,
                    add_zero]
                  rw [min_eq_left hle]
        linarith
  exact hcomb (leafList t) hsmart

private theorem inputDist_sq_expect_le_expect_sq {ι : Type} [Fintype ι] (ν : InputDist ι)
    (f : ι → ℝ) : (ν.expect f) ^ 2 ≤ ν.expect (fun x => (f x) ^ 2) := by
  let m := ν.expect f
  have hvar : 0 ≤ ν.expect (fun x => (f x - m) ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (ν.nonneg x) (sq_nonneg _)
  have hexp : ν.expect (fun x => (f x - m) ^ 2) = ν.expect (fun x => (f x) ^ 2) - m ^ 2 := by
    dsimp only [InputDist.expect]
    have hrew : ∑ x : ι, ν.prob x * (f x - m) ^ 2 =
        (∑ x : ι, ν.prob x * (f x) ^ 2) - 2 * m * (∑ x : ι, ν.prob x * f x) +
          m ^ 2 * (∑ x : ι, ν.prob x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hrew, ν.sum_one]
    change (∑ x : ι, ν.prob x * (f x) ^ 2) - 2 * m * m + m ^ 2 * 1 =
      (∑ x : ι, ν.prob x * (f x) ^ 2) - m ^ 2
    ring
  linarith

/-- **Claim 12 (GM21 §4.3):**
If `t` is `μ`-smart, `0 ≤ ε ≤ 1`, and `E_{x ∼ μ^b}[re(ℓ_x^t, μ)] ≤ ε` for some side `b`,
then `P_{x ∼ μ}[t(x) errs] ≤ √ε`. -/
theorem claim12_one_sided_relErr_spillover {m : Nat} {g : PromiseBool m} {μ : BalancedDist g}
    {t : AbortQueryDT m Bool} (hsmart : IsSmart μ t) (b : Bool) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hre : (μ.side b).expect (fun x => leafRelErr (reachedLeaf t x) μ) ≤ ε) :
    dtDistErrAbort t g.val μ.avg ≤ Real.sqrt ε := by
  rw [claim10_smart_err_eq_exp_relErr hsmart, μ.avg_expect_side b]
  have hspill : (μ.side (!b)).expect (fun x => (leafRelErr (reachedLeaf t x) μ) ^ 2) ≤
      (μ.side b).expect (fun x => leafRelErr (reachedLeaf t x) μ) := by
    rw [leafList_expect_eq t (μ.side (!b)) (fun ℓ => (leafRelErr ℓ μ) ^ 2),
      leafList_expect_eq t (μ.side b) (fun ℓ => leafRelErr ℓ μ)]
    have hle : ∀ L : List (Subcube m (Option Bool)),
        (L.map fun ℓ => subcubeMass ℓ (μ.side (!b)) * (leafRelErr ℓ μ) ^ 2).sum ≤
        (L.map fun ℓ => subcubeMass ℓ (μ.side b) * leafRelErr ℓ μ).sum := fun L => by
      induction L with
      | nil => simp
      | cons ℓ ls ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : subcubeMass ℓ (μ.side (!b)) * (leafRelErr ℓ μ) ^ 2 ≤
              subcubeMass ℓ (μ.side b) * leafRelErr ℓ μ := by
            have hge := subcubeMass_ge_mul_leafRelErr ℓ μ b
            have hnn := (leafRelErr_bounds ℓ μ).1
            calc subcubeMass ℓ (μ.side (!b)) * (leafRelErr ℓ μ) ^ 2
                = (subcubeMass ℓ (μ.side (!b)) * leafRelErr ℓ μ) * leafRelErr ℓ μ := by ring
              _ ≤ subcubeMass ℓ (μ.side b) * leafRelErr ℓ μ :=
                  mul_le_mul_of_nonneg_right hge hnn
          linarith
    exact hle (leafList t)
  have hsq : ((μ.side (!b)).expect (fun x => leafRelErr (reachedLeaf t x) μ)) ^ 2 ≤ ε :=
    le_trans (inputDist_sq_expect_le_expect_sq (μ.side (!b)) _) (le_trans hspill hre)
  have hother : (μ.side (!b)).expect (fun x => leafRelErr (reachedLeaf t x) μ) ≤ Real.sqrt ε := by
    have hnn : 0 ≤ (μ.side (!b)).expect (fun x => leafRelErr (reachedLeaf t x) μ) :=
      Finset.sum_nonneg fun x _ => mul_nonneg ((μ.side (!b)).nonneg x) (leafRelErr_bounds _ μ).1
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  have hε_le_sqrt : ε ≤ Real.sqrt ε := by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0).symm
      _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-! ## Section 3: Hard Side Lemma (`[GM21-E3]`, `c_HS = 3`) -/

/-- Run `t0`; if `t0` outputs `some b`, return `some b`, otherwise run `t1`. -/
def combineAbort {m : Nat} (t0 t1 : AbortQueryDT m Bool) : AbortQueryDT m Bool :=
  seqDT t0 fun o => match o with
    | none => t1
    | some b => .leaf (some b)

private theorem seqDT_depth_le {m : Nat} {α β : Type} :
    ∀ (t : QueryDT (Fin m) Bool α) (cont : α → QueryDT (Fin m) Bool β) (d₂ : Nat),
      (∀ a, dtDepth (cont a) ≤ d₂) → dtDepth (seqDT t cont) ≤ dtDepth t + d₂
  | .leaf a, cont, d₂, hc => by simpa [seqDT, dtDepth] using hc a
  | .branch _ k, cont, d₂, hc => by
      dsimp only [seqDT, dtDepth]
      have h0 := seqDT_depth_le (k false) cont d₂ hc
      have h1 := seqDT_depth_le (k true) cont d₂ hc
      omega

private theorem seqDT_eval_eq_hs {m : Nat} {α β : Type} :
    ∀ (t : QueryDT (Fin m) Bool α) (cont : α → QueryDT (Fin m) Bool β) (x : Assignment m),
      (seqDT t cont).eval x = (cont (t.eval x)).eval x
  | .leaf _, _, _ => rfl
  | .branch _ k, cont, x => seqDT_eval_eq_hs (k (x _)) cont x

/-- Depth and evaluation bounds for `combineAbort t0 t1`. -/
theorem combineAbort_spec {m : Nat} (g : PromiseBool m) (t0 t1 : AbortQueryDT m Bool) :
    dtDepth (combineAbort t0 t1) ≤ dtDepth t0 + dtDepth t1 ∧
    (∀ x : Assignment m, abortInd (combineAbort t0 t1) x ≤ abortInd t0 x ∧
      abortInd (combineAbort t0 t1) x ≤ abortInd t1 x) ∧
    (∀ x : Assignment m, errInd (combineAbort t0 t1) g.val x ≤
      errInd t0 g.val x + errInd t1 g.val x) := by
  refine ⟨seqDT_depth_le t0 _ (dtDepth t1) (fun o => by cases o <;> simp [dtDepth]),
    fun x => ?_, fun x => ?_⟩
  · dsimp only [combineAbort, abortInd]
    rw [seqDT_eval_eq_hs]
    cases t0.eval x with
    | none =>
        cases t1.eval x <;> simp
    | some b =>
        change (if (QueryDT.leaf (some b) : AbortQueryDT m Bool).eval x = none then (1 : ℝ) else 0) ≤ _ ∧ _
        cases t1.eval x <;> simp [QueryDT.eval]
  · cases h0 : t0.eval x with
    | none =>
        have h1 : errInd (combineAbort t0 t1) g.val x = errInd t1 g.val x := by
          dsimp only [combineAbort, errInd]; rw [seqDT_eval_eq_hs, h0]
        have hnn : 0 ≤ errInd t0 g.val x := by dsimp only [errInd]; split_ifs <;> norm_num
        linarith
    | some b =>
        have h1 : errInd (combineAbort t0 t1) g.val x = errInd t0 g.val x := by
          dsimp only [combineAbort, errInd]; rw [seqDT_eval_eq_hs, h0]; rfl
        have hnn : 0 ≤ errInd t1 g.val x := by dsimp only [errInd]; split_ifs <;> norm_num
        linarith

private noncomputable def classMass {m : Nat} (g : PromiseBool m) (ν : InputDist (Assignment m))
    (b : Bool) : ℝ := by
  classical
  exact ∑ x : Assignment m, if g.dom x ∧ g.val x = b then ν.prob x else 0

private theorem classMass_nonneg {m : Nat} (g : PromiseBool m) (ν : InputDist (Assignment m))
    (b : Bool) : 0 ≤ classMass g ν b := by
  classical
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact ν.nonneg x; exact le_rfl]

private theorem classMass_sum_one {m : Nat} {g : PromiseBool m} {ν : InputDist (Assignment m)}
    (hν : DomSupported g ν) : classMass g ν false + classMass g ν true = 1 := by
  classical
  dsimp only [classMass]
  rw [← Finset.sum_add_distrib, ← ν.sum_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hd : g.dom x
  · cases g.val x <;> simp [hd]
  · simp [hd, hν x hd]

private noncomputable def condSideDist {m : Nat} (g : PromiseBool m) (ν : InputDist (Assignment m))
    (b : Bool) (hpos : 0 < classMass g ν b) : InputDist (Assignment m) where
  prob x := by classical exact if g.dom x ∧ g.val x = b then ν.prob x / classMass g ν b else 0
  nonneg x := by
    classical
    split_ifs
    · exact div_nonneg (ν.nonneg x) (le_of_lt hpos)
    · exact le_rfl
  sum_one := by
    classical
    have hrew : ∑ x : Assignment m,
        (if g.dom x ∧ g.val x = b then ν.prob x / classMass g ν b else 0) =
        (∑ x : Assignment m, if g.dom x ∧ g.val x = b then ν.prob x else 0) / classMass g ν b := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hrew]
    exact div_self (ne_of_gt hpos)

private noncomputable def rebalanceDist {m : Nat} {g : PromiseBool m} {ν : InputDist (Assignment m)}
    (h0 : 0 < classMass g ν false) (h1 : 0 < classMass g ν true) : BalancedDist g where
  μ0 := condSideDist g ν false h0
  μ1 := condSideDist g ν true h1
  supp0 x hx := by classical dsimp only [condSideDist]; simp [hx]
  supp1 x hx := by classical dsimp only [condSideDist]; simp [hx]

private theorem rebalanceDist_expect {m : Nat} {g : PromiseBool m} {ν : InputDist (Assignment m)}
    (hν : DomSupported g ν) (h0 : 0 < classMass g ν false) (h1 : 0 < classMass g ν true)
    (F : Assignment m → ℝ) :
    ν.expect F = classMass g ν false * (rebalanceDist h0 h1).μ0.expect F +
      classMass g ν true * (rebalanceDist h0 h1).μ1.expect F := by
  classical
  dsimp only [InputDist.expect, rebalanceDist, condSideDist]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hd : g.dom x
  · cases hv : g.val x with
    | false =>
        simp only [hd, and_self, ↓reduceIte, Bool.false_eq_true, and_false, zero_mul, mul_zero,
          add_zero]
        have hne : classMass g ν false ≠ 0 := ne_of_gt h0
        field_simp [hne]
    | true =>
        simp only [hd, Bool.true_eq_false, and_false, ↓reduceIte, zero_mul, mul_zero, zero_add,
          and_self]
        have hne : classMass g ν true ≠ 0 := ne_of_gt h1
        field_simp [hne]
  · simp [hd, hν x hd]

private theorem rpow_quarter_le_sixteenth {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 2 ^ 16) :
    ε ^ (1 / 4 : ℝ) ≤ 1 / 16 := by
  have hpow : (ε ^ (1 / 4 : ℝ)) ^ 4 ≤ (1 / 16 : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε0)]
    norm_num
    linarith
  have h1 : (0 : ℝ) ≤ ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hε0) _
  exact (pow_le_pow_iff_left₀ h1 (by norm_num : (0 : ℝ) ≤ 1 / 16) (by decide : 4 ≠ 0)).mp hpow

private theorem four_sqrt_le_rpow_third {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 2 ^ 16) :
    4 * Real.sqrt ε ≤ ε ^ (1 / 3 : ℝ) := by
  have hpow : (4 * Real.sqrt ε) ^ 6 ≤ (ε ^ (1 / 3 : ℝ)) ^ 6 := by
    have hL : (4 * Real.sqrt ε) ^ 6 = 4096 * ε ^ 3 := by
      rw [mul_pow, show (4 : ℝ) ^ 6 = 4096 by norm_num,
        show (6 : Nat) = 2 * 3 by decide, pow_mul, Real.sq_sqrt (le_of_lt hε0)]
    have hR : (ε ^ (1 / 3 : ℝ)) ^ 6 = ε ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε0)]
      norm_num
    rw [hL, hR]
    have h4096 : 4096 * ε ≤ 1 := by linarith
    nlinarith [sq_nonneg ε]
  have hL_nn : 0 ≤ 4 * Real.sqrt ε := by positivity
  have hR_nn : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hε0) _
  exact (pow_le_pow_iff_left₀ hL_nn hR_nn (by decide : 6 ≠ 0)).mp hpow

private theorem rpow_third_le_delta4_rpow_quarter {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hεδ : ε ≤ δ ^ 48) :
    ε ^ (1 / 3 : ℝ) ≤ δ ^ 4 * ε ^ (1 / 4 : ℝ) := by
  have hpow : (ε ^ (1 / 3 : ℝ)) ^ 12 ≤ (δ ^ 4 * ε ^ (1 / 4 : ℝ)) ^ 12 := by
    have hL : (ε ^ (1 / 3 : ℝ)) ^ 12 = ε ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε0)]; norm_num
    have hR : (δ ^ 4 * ε ^ (1 / 4 : ℝ)) ^ 12 = δ ^ 48 * ε ^ 3 := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (ε ^ (1 / 4 : ℝ)),
        ← Real.rpow_mul (le_of_lt hε0)]
      norm_num
    rw [hL, hR]
    have hε3_nn : 0 ≤ ε ^ 3 := pow_nonneg (le_of_lt hε0) 3
    calc ε ^ 4 = ε * ε ^ 3 := by ring
      _ ≤ δ ^ 48 * ε ^ 3 := mul_le_mul_of_nonneg_right hεδ hε3_nn
  have hL_nn : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hε0) _
  have hR_nn : 0 ≤ δ ^ 4 * ε ^ (1 / 4 : ℝ) :=
    mul_nonneg (pow_nonneg (le_of_lt hδ0) 4) (Real.rpow_nonneg (le_of_lt hε0) _)
  exact (pow_le_pow_iff_left₀ hL_nn hR_nn (by decide : 12 ≠ 0)).mp hpow

private theorem rpow_third_lt_half {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 2 ^ 16) :
    ε ^ (1 / 3 : ℝ) < 1 / 2 := by
  have hpow : (ε ^ (1 / 3 : ℝ)) ^ 3 < (1 / 2 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε0)]
    norm_num
    linarith
  have hL_nn : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hε0) _
  exact (pow_lt_pow_iff_left₀ hL_nn (by norm_num : (0 : ℝ) ≤ 1 / 2) (by decide : 3 ≠ 0)).mp hpow

/-- **Hard Side Lemma (`GM21` §4.2–4.3, `[GM21-E3]`, `c_HS = 3`):**
For every non-constant partial Boolean function `g : PromiseBool m`, `0 < δ < 1/32`, and
`0 < ε ≤ min(2^{-16}, δ^{48})`, there exist a balanced distribution `μ` over `g.dom` and a hard
side `b ∈ {false, true}` such that every deterministic abort-tree `t` of depth at most
`δ^3 · R̄_ε(g)` satisfies either `P_{x ∼ μ^b}[t(x) = ⊥] > 1 - δ` or
`E_{x ∼ μ^b}[re(ℓ_x^t, μ)] > ε`. -/
theorem hard_side_lemma {m : Nat} {g : PromiseBool m} (hnc : NonConstant g)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ32 : δ < 1 / 32)
    (hε0 : 0 < ε) (hε16 : ε ≤ 1 / 2 ^ 16) (hεδ : ε ≤ δ ^ 48) :
    ∃ (μ : BalancedDist g) (b : Bool),
      ∀ t : AbortQueryDT m Bool,
        (dtDepth t : ℝ) ≤ δ ^ 3 * promiseExpQueryCost g ε →
        1 - δ < dtDistAbort t (μ.side b) ∨
        ε < (μ.side b).expect (fun x => leafRelErr (reachedLeaf t x) μ) := by
  classical
  have hδ1 : δ < 1 := by linarith
  have h1md_nn : 0 ≤ 1 - δ := by linarith
  have hε3_nn : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg (le_of_lt hε0) _
  obtain ⟨ν, hν_supp, hν_max⟩ :=
    exists_max_promiseAbortDistDepth hnc.domNonempty h1md_nn hε3_nn
  let D : Nat := promiseAbortDistDepth g ν (1 - δ) (ε ^ (1 / 3 : ℝ))
  -- Prove `1 ≤ D` directly using the balanced two-point witness `½ δ_{x0} + ½ δ_{x1}`.
  have hD_ge1 : 1 ≤ D := by
    obtain ⟨⟨x0, hx0_dom, hx0_val⟩, ⟨x1, hx1_dom, hx1_val⟩⟩ := hnc
    have hne : x0 ≠ x1 := fun h => by rw [h, hx1_val] at hx0_val; cases hx0_val
    let μ₂ : InputDist (Assignment m) :=
      { prob := fun x => (if x = x0 then (1 / 2 : ℝ) else 0) + (if x = x1 then (1 / 2 : ℝ) else 0)
        nonneg := fun x => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        sum_one := by rw [Finset.sum_add_distrib]; simp; norm_num }
    have hμ₂_supp : DomSupported g μ₂ := fun x hx => by
      dsimp only [μ₂]
      have hne0 : x ≠ x0 := fun h => hx (h ▸ hx0_dom)
      have hne1 : x ≠ x1 := fun h => hx (h ▸ hx1_dom)
      simp [hne0, hne1]
    have hle_D := hν_max μ₂ hμ₂_supp
    by_contra hlt
    have hd0 : promiseAbortDistDepth g μ₂ (1 - δ) (ε ^ (1 / 3 : ℝ)) = 0 := by omega
    obtain ⟨t, htd, hta, hte⟩ :=
      PNP.GM21PromiseAbortMinimaxCore.promiseAbortDistDepth_spec g μ₂ h1md_nn hε3_nn
    rw [hd0] at htd
    cases t with
    | branch _ _ => simp [dtDepth] at htd
    | leaf o =>
        cases o with
        | none =>
            have hab1 : dtDistAbort (.leaf none : AbortQueryDT m Bool) μ₂ = 1 := by
              dsimp only [dtDistAbort, InputDist.expect, abortInd, QueryDT.eval]
              simp [μ₂.sum_one]
            linarith
        | some b =>
            have hhalf := rpow_third_lt_half hε0 hε16
            cases b with
            | false =>
                have herr_ge : (1 / 2 : ℝ) ≤
                    dtDistErrAbort (.leaf (some false) : AbortQueryDT m Bool) g.val μ₂ := by
                  dsimp only [dtDistErrAbort, InputDist.expect]
                  have hterm := Finset.single_le_sum (f := fun x =>
                    μ₂.prob x * errInd (.leaf (some false) : AbortQueryDT m Bool) g.val x)
                    (fun x _ => mul_nonneg (μ₂.nonneg x) (by dsimp only [errInd]; split_ifs <;> norm_num))
                    (Finset.mem_univ x1)
                  have hp1 : μ₂.prob x1 = 1 / 2 := by dsimp only [μ₂]; simp [hne.symm]
                  have he1 : errInd (.leaf (some false) : AbortQueryDT m Bool) g.val x1 = 1 := by
                    dsimp only [errInd, QueryDT.eval]; simp [hx1_val]
                  rw [hp1, he1, mul_one] at hterm; exact hterm
                linarith
            | true =>
                have herr_ge : (1 / 2 : ℝ) ≤
                    dtDistErrAbort (.leaf (some true) : AbortQueryDT m Bool) g.val μ₂ := by
                  dsimp only [dtDistErrAbort, InputDist.expect]
                  have hterm := Finset.single_le_sum (f := fun x =>
                    μ₂.prob x * errInd (.leaf (some true) : AbortQueryDT m Bool) g.val x)
                    (fun x _ => mul_nonneg (μ₂.nonneg x) (by dsimp only [errInd]; split_ifs <;> norm_num))
                    (Finset.mem_univ x0)
                  have hp0 : μ₂.prob x0 = 1 / 2 := by dsimp only [μ₂]; simp [hne]
                  have he0 : errInd (.leaf (some true) : AbortQueryDT m Bool) g.val x0 = 1 := by
                    dsimp only [errInd, QueryDT.eval]; simp [hx0_val]
                  rw [hp0, he0, mul_one] at hterm; exact hterm
                linarith
  -- Strict rebalancing `λ ∈ (0, 1)`: neither class mass can vanish since `D ≥ 1`.
  have hmass0 : 0 < classMass g ν false := by
    rcases eq_or_lt_of_le (classMass_nonneg g ν false) with h0 | hpos
    · exfalso
      have hD0 : D ≤ 0 := promiseAbortDistDepth_le
        ⟨(.leaf (some true) : AbortQueryDT m Bool), Nat.le_refl 0, ?_, ?_⟩
      · omega
      · dsimp only [dtDistAbort, InputDist.expect, abortInd, QueryDT.eval]; simp [h1md_nn]
      · have herr0 : dtDistErrAbort (.leaf (some true) : AbortQueryDT m Bool) g.val ν = 0 := by
          dsimp only [dtDistErrAbort, InputDist.expect]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hdom : g.dom x
          · cases hv : g.val x with
            | true =>
                have he : errInd (.leaf (some true) : AbortQueryDT m Bool) g.val x = 0 := by
                  dsimp only [errInd, QueryDT.eval]; simp [hv]
                rw [he, mul_zero]
            | false =>
                have hpx : ν.prob x ≤ classMass g ν false := by
                  dsimp only [classMass]
                  have hs := Finset.single_le_sum (f := fun y =>
                    if g.dom y ∧ g.val y = false then ν.prob y else 0)
                    (fun y _ => by split_ifs <;> [exact ν.nonneg y; exact le_rfl])
                    (Finset.mem_univ x)
                  simpa [hdom, hv] using hs
                have hpx0 : ν.prob x = 0 := le_antisymm (by linarith) (ν.nonneg x)
                rw [hpx0, zero_mul]
          · rw [hν_supp x hdom, zero_mul]
        rw [herr0]; exact hε3_nn
    · exact hpos
  have hmass1 : 0 < classMass g ν true := by
    rcases eq_or_lt_of_le (classMass_nonneg g ν true) with h0 | hpos
    · exfalso
      have hD0 : D ≤ 0 := promiseAbortDistDepth_le
        ⟨(.leaf (some false) : AbortQueryDT m Bool), Nat.le_refl 0, ?_, ?_⟩
      · omega
      · dsimp only [dtDistAbort, InputDist.expect, abortInd, QueryDT.eval]; simp [h1md_nn]
      · have herr0 : dtDistErrAbort (.leaf (some false) : AbortQueryDT m Bool) g.val ν = 0 := by
          dsimp only [dtDistErrAbort, InputDist.expect]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hdom : g.dom x
          · cases hv : g.val x with
            | false =>
                have he : errInd (.leaf (some false) : AbortQueryDT m Bool) g.val x = 0 := by
                  dsimp only [errInd, QueryDT.eval]; simp [hv]
                rw [he, mul_zero]
            | true =>
                have hpx : ν.prob x ≤ classMass g ν true := by
                  dsimp only [classMass]
                  have hs := Finset.single_le_sum (f := fun y =>
                    if g.dom y ∧ g.val y = true then ν.prob y else 0)
                    (fun y _ => by split_ifs <;> [exact ν.nonneg y; exact le_rfl])
                    (Finset.mem_univ x)
                  simpa [hdom, hv] using hs
                have hpx0 : ν.prob x = 0 := le_antisymm (by linarith) (ν.nonneg x)
                rw [hpx0, zero_mul]
          · rw [hν_supp x hdom, zero_mul]
        rw [herr0]; exact hε3_nn
    · exact hpos
  let μ : BalancedDist g := rebalanceDist hmass0 hmass1
  refine ⟨μ, ?_⟩
  by_contra hfail
  push Not at hfail
  obtain ⟨t0_raw, ht0_dep, ht0_ab, ht0_re⟩ := hfail false
  obtain ⟨t1_raw, ht1_dep, ht1_ab, ht1_re⟩ := hfail true
  let t0 := makeSmart μ t0_raw
  let t1 := makeSmart μ t1_raw
  obtain ⟨hs0_dep, hs0_smart, hs0_ab, hs0_re⟩ := makeSmart_spec μ t0_raw
  obtain ⟨hs1_dep, hs1_smart, hs1_ab, hs1_re⟩ := makeSmart_spec μ t1_raw
  have ht0_dep' : (dtDepth t0 : ℝ) ≤ δ ^ 3 * promiseExpQueryCost g ε :=
    le_trans (Nat.cast_le.mpr hs0_dep) ht0_dep
  have ht1_dep' : (dtDepth t1 : ℝ) ≤ δ ^ 3 * promiseExpQueryCost g ε :=
    le_trans (Nat.cast_le.mpr hs1_dep) ht1_dep
  have ht0_ab' : dtDistAbort t0 (μ.side false) ≤ 1 - δ := by
    have heq : dtDistAbort t0 (μ.side false) = dtDistAbort t0_raw (μ.side false) :=
      Finset.sum_congr rfl fun x _ => by dsimp only; rw [hs0_ab x]
    rw [heq]; exact ht0_ab
  have ht1_ab' : dtDistAbort t1 (μ.side true) ≤ 1 - δ := by
    have heq : dtDistAbort t1 (μ.side true) = dtDistAbort t1_raw (μ.side true) :=
      Finset.sum_congr rfl fun x _ => by dsimp only; rw [hs1_ab x]
    rw [heq]; exact ht1_ab
  have ht0_re' : (μ.side false).expect (fun x => leafRelErr (reachedLeaf t0 x) μ) ≤ ε := by
    have heq : (μ.side false).expect (fun x => leafRelErr (reachedLeaf t0 x) μ) =
        (μ.side false).expect (fun x => leafRelErr (reachedLeaf t0_raw x) μ) :=
      Finset.sum_congr rfl fun x _ => by dsimp only; rw [hs0_re x]
    rw [heq]; exact ht0_re
  have ht1_re' : (μ.side true).expect (fun x => leafRelErr (reachedLeaf t1 x) μ) ≤ ε := by
    have heq : (μ.side true).expect (fun x => leafRelErr (reachedLeaf t1 x) μ) =
        (μ.side true).expect (fun x => leafRelErr (reachedLeaf t1_raw x) μ) :=
      Finset.sum_congr rfl fun x _ => by dsimp only; rw [hs1_re x]
    rw [heq]; exact ht1_re
  let t := combineAbort t0 t1
  obtain ⟨ht_dep_add, ht_ab_le, ht_err_le⟩ := combineAbort_spec g t0 t1
  -- Chain of inequalities proving `dtDepth t < D`.
  have hε4_nn : 0 ≤ ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hε0) _
  have hε4_16 : ε ^ (1 / 4 : ℝ) ≤ 1 / 16 := rpow_quarter_le_sixteenth hε0 hε16
  have hR4_pos : 0 < promiseExpQueryCost g (ε ^ (1 / 4 : ℝ)) := by
    have hge := promiseExpQueryCost_ge_of_nonConstant hnc hε4_nn
    linarith
  have hclaim7 : promiseExpQueryCost g ε ≤ 16 * promiseExpQueryCost g (ε ^ (1 / 4 : ℝ)) := by
    have hpow4 : (ε ^ (1 / 4 : ℝ)) ^ 4 = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε0)]; norm_num
    have hc := (claim7_promiseExpQueryCost g (k := 4) (by decide) hε4_nn hε4_16).2
    rw [hpow4] at hc
    push_cast at hc
    linarith
  have hγ_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have hγ_lt1 : 1 - δ ^ 2 < 1 := by nlinarith
  have hlem8 : δ ^ 2 * promiseExpQueryCost g (ε ^ (1 / 4 : ℝ)) ≤
      (promiseAbortRandDepth g (1 - δ ^ 2) (δ ^ 2 * ε ^ (1 / 4 : ℝ)) : ℝ) := by
    have h8 := (lemma8_promise_abort_vs_exp g hγ_pos hγ_lt1 hε4_nn).2
    have h1m : 1 - (1 - δ ^ 2) = δ ^ 2 := by ring
    rw [h1m] at h8
    exact (le_div_iff₀' (sq_pos_of_pos hδ0)).mp h8
  have hlem9 : promiseAbortRandDepth g (1 - δ ^ 2) (δ ^ 2 * ε ^ (1 / 4 : ℝ)) ≤ D := by
    have h9 := (lemma9_promise_abort_minimax hnc.domNonempty (γ := 1 - δ ^ 2)
      (ε := δ ^ 2 * ε ^ (1 / 4 : ℝ)) (α := 1 - δ ^ 2) (β := δ ^ 2)
      hγ_pos (sq_pos_of_pos hδ0) (by linarith) (le_of_lt hγ_pos)
      (mul_nonneg (sq_nonneg δ) hε4_nn)).2 D
    refine h9 fun ν' hν'_supp => ?_
    have hmono : promiseAbortDistDepth g ν' ((1 - δ ^ 2) * (1 - δ ^ 2))
          (δ ^ 2 * (δ ^ 2 * ε ^ (1 / 4 : ℝ))) ≤
        promiseAbortDistDepth g ν' (1 - δ) (ε ^ (1 / 3 : ℝ)) := by
      refine promiseAbortDistDepth_antitone g ν' h1md_nn hε3_nn ?_ ?_
      · nlinarith [sq_nonneg δ]
      · have hr := rpow_third_le_delta4_rpow_quarter hδ0 hε0 hεδ
        linarith [show δ ^ 2 * (δ ^ 2 * ε ^ (1 / 4 : ℝ)) = δ ^ 4 * ε ^ (1 / 4 : ℝ) by ring]
    exact le_trans hmono (hν_max ν' hν'_supp)
  have ht_lt_D : dtDepth t < D := by
    have ht_r : (dtDepth t : ℝ) < (D : ℝ) := by
      have hdep_cast : (dtDepth t : ℝ) ≤ (dtDepth t0 : ℝ) + (dtDepth t1 : ℝ) := by
        exact_mod_cast ht_dep_add
      have h32 : 32 * δ ^ 3 * promiseExpQueryCost g (ε ^ (1 / 4 : ℝ)) <
          δ ^ 2 * promiseExpQueryCost g (ε ^ (1 / 4 : ℝ)) := by
        have h1 : 32 * δ ^ 3 < δ ^ 2 := by nlinarith [sq_pos_of_pos hδ0]
        exact mul_lt_mul_of_pos_right h1 hR4_pos
      have hD_cast : (promiseAbortRandDepth g (1 - δ ^ 2) (δ ^ 2 * ε ^ (1 / 4 : ℝ)) : ℝ) ≤
          (D : ℝ) := Nat.cast_le.mpr hlem9
      have h2_32 : 2 * (δ ^ 3 * promiseExpQueryCost g ε) ≤
          32 * δ ^ 3 * promiseExpQueryCost g (ε ^ (1 / 4 : ℝ)) := by
        have hδ3_nn : 0 ≤ δ ^ 3 := pow_nonneg (le_of_lt hδ0) 3
        nlinarith
      linarith
    exact_mod_cast ht_r
  -- Bound abort probability of `t` under `ν`: `≤ 1 - δ`.
  have ht_ab : dtDistAbort t ν ≤ 1 - δ := by
    dsimp only [dtDistAbort]
    rw [rebalanceDist_expect hν_supp hmass0 hmass1]
    have h0 : μ.μ0.expect (fun x => abortInd t x) ≤ 1 - δ :=
      le_trans (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ht_ab_le x).1 (μ.μ0.nonneg x)) ht0_ab'
    have h1 : μ.μ1.expect (fun x => abortInd t x) ≤ 1 - δ :=
      le_trans (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (ht_ab_le x).2 (μ.μ1.nonneg x)) ht1_ab'
    have hsum := classMass_sum_one hν_supp
    have hm0 := classMass_nonneg g ν false
    have hm1 := classMass_nonneg g ν true
    calc classMass g ν false * μ.μ0.expect (fun x => abortInd t x) +
          classMass g ν true * μ.μ1.expect (fun x => abortInd t x)
        ≤ classMass g ν false * (1 - δ) + classMass g ν true * (1 - δ) :=
          add_le_add (mul_le_mul_of_nonneg_left h0 hm0) (mul_le_mul_of_nonneg_left h1 hm1)
      _ = (classMass g ν false + classMass g ν true) * (1 - δ) := by ring
      _ = 1 - δ := by rw [hsum, one_mul]
  -- Bound error probability of `t` under `ν`: `≤ 4 √ε ≤ ε^{1/3}`.
  have ht_err : dtDistErrAbort t g.val ν ≤ ε ^ (1 / 3 : ℝ) := by
    have hε1 : ε ≤ 1 := by linarith
    have herr_split : dtDistErrAbort t g.val ν ≤
        dtDistErrAbort t0 g.val ν + dtDistErrAbort t1 g.val ν := by
      dsimp only [dtDistErrAbort, InputDist.expect]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ht_err_le x) (ν.nonneg x)
    have hν_le_2μ : ∀ s : AbortQueryDT m Bool,
        dtDistErrAbort s g.val ν ≤ 2 * dtDistErrAbort s g.val μ.avg := fun s => by
      dsimp only [dtDistErrAbort]
      rw [rebalanceDist_expect hν_supp hmass0 hmass1, μ.avg_expect]
      have hsum := classMass_sum_one hν_supp
      have hm0 : classMass g ν false ≤ 1 := by linarith [classMass_nonneg g ν true]
      have hm1 : classMass g ν true ≤ 1 := by linarith [classMass_nonneg g ν false]
      have he0_nn : 0 ≤ μ.μ0.expect (fun x => errInd s g.val x) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (μ.μ0.nonneg x)
          (by dsimp only [errInd]; split_ifs <;> norm_num)
      have he1_nn : 0 ≤ μ.μ1.expect (fun x => errInd s g.val x) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (μ.μ1.nonneg x)
          (by dsimp only [errInd]; split_ifs <;> norm_num)
      have hb0 := mul_le_mul_of_nonneg_right hm0 he0_nn
      have hb1 := mul_le_mul_of_nonneg_right hm1 he1_nn
      linarith
    have hc0 := claim12_one_sided_relErr_spillover hs0_smart false (le_of_lt hε0) hε1 ht0_re'
    have hc1 := claim12_one_sided_relErr_spillover hs1_smart true (le_of_lt hε0) hε1 ht1_re'
    have h4 := four_sqrt_le_rpow_third hε0 hε16
    linarith [hν_le_2μ t0, hν_le_2μ t1]
  have hD_le : D ≤ dtDepth t := promiseAbortDistDepth_le ⟨t, Nat.le_refl _, ht_ab, ht_err⟩
  omega

/-! ## Section 4: Leaf Lemma (`[GM21-E4]`, `c_Leaf = 10`, `Nat`-Floor Truncation) -/

private theorem truncateAbortDT_depth_le_leaf {m : Nat} {α : Type} :
    ∀ (B : Nat) (t : QueryDT (Fin m) Bool α), dtDepth (truncateAbortDT B t) ≤ B
  | B, .leaf _ => by cases B <;> simp [truncateAbortDT, dtDepth]
  | 0, .branch _ _ => Nat.le_refl 0
  | B + 1, .branch _ k => by
      dsimp only [truncateAbortDT, dtDepth]
      have h0 := truncateAbortDT_depth_le_leaf B (k false)
      have h1 := truncateAbortDT_depth_le_leaf B (k true)
      omega

private theorem truncateAbortDT_eval_spec_leaf {m : Nat} {α : Type} :
    ∀ (B : Nat) (t : QueryDT (Fin m) Bool α) (x : Assignment m),
      (dtQueries t x ≤ B → (truncateAbortDT B t).eval x = some (t.eval x)) ∧
      (B < dtQueries t x → (truncateAbortDT B t).eval x = none)
  | B, .leaf a, x => by
      cases B <;> simp [truncateAbortDT, QueryDT.eval, dtQueries, genQueries]
  | 0, .branch _ _, _ => ⟨fun h => by simp [dtQueries, genQueries] at h, fun _ => rfl⟩
  | B + 1, .branch v k, x => by
      have ih := truncateAbortDT_eval_spec_leaf B (k (x v)) x
      dsimp only [truncateAbortDT, QueryDT.eval, dtQueries, genQueries] at ih ⊢
      exact ⟨fun h => ih.1 (by omega), fun h => ih.2 (by omega)⟩

private theorem reachedLeafAux_truncate_eq {m : Nat} :
    ∀ (B : Nat) (t : QueryDT (Fin m) Bool Bool) (fixed : List (Fin m)) (hnd : fixed.Nodup)
      (assign : Fin m → Bool) (x : Assignment m),
      (∀ u ∈ fixed, x u = assign u) → dtQueries t x ≤ B →
      Cube.ofSubcube (reachedLeafAux (truncateAbortDT B t) fixed hnd assign x) =
        Cube.ofSubcube (reachedLeafAux t fixed hnd assign x) ∧
      (reachedLeafAux (truncateAbortDT B t) fixed hnd assign x).val = some (t.eval x)
  | B, .leaf b, fixed, hnd, assign, _, _, _ => by
      cases B <;> simp [truncateAbortDT, reachedLeafAux, Cube.ofSubcube, QueryDT.eval]
  | 0, .branch _ _, _, _, _, _, _, hq => by simp [dtQueries, genQueries] at hq
  | B + 1, .branch v k, fixed, hnd, assign, x, hag, hq => by
      have hq' : dtQueries (k (x v)) x ≤ B := by
        dsimp only [dtQueries, genQueries] at hq ⊢; omega
      dsimp only [truncateAbortDT, reachedLeafAux, QueryDT.eval]
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte]
        have hxv : assign v = x v := (hag v hv).symm
        rw [hxv]
        exact reachedLeafAux_truncate_eq B (k (x v)) fixed hnd assign x hag hq'
      · simp only [hv, ↓reduceDIte]
        exact reachedLeafAux_truncate_eq B (k (x v)) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then x v else assign w) x
          (fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hus
            · simp
            · have huv : u ≠ v := fun h => hv (h ▸ hus)
              simp only [huv, ↓reduceIte]; exact hag u hus)
          hq'

/-- Truncating `t` at `B` only lowers leaf relative error (making exceeded paths abort). -/
theorem leafRelErr_truncate_le {m : Nat} {g : PromiseBool m} (μ : BalancedDist g)
    (B : Nat) (t : QueryDT (Fin m) Bool Bool) (x : Assignment m) :
    leafRelErr (reachedLeaf (truncateAbortDT B t) x) μ ≤
      cubeRelErr (Cube.ofSubcube (reachedLeaf t x)) μ := by
  by_cases hle : dtQueries t x ≤ B
  · obtain ⟨hcube, hval⟩ := reachedLeafAux_truncate_eq B t [] List.nodup_nil
      (fun _ => false) x (fun _ h => False.elim (List.not_mem_nil h)) hle
    dsimp only [leafRelErr, reachedLeaf]
    rw [hval, hcube]
  · have hgt : B < dtQueries t x := Nat.lt_of_not_ge hle
    have hnone : (reachedLeaf (truncateAbortDT B t) x).val = none := by
      rw [reachedLeaf_val]; exact (truncateAbortDT_eval_spec_leaf B t x).2 hgt
    dsimp only [leafRelErr]
    rw [hnone]
    exact (cubeRelErr_bounds _ μ).1

private noncomputable def abortNoisyLeavesAux {m : Nat} {g : PromiseBool m} (ε : ℝ)
    (μ : BalancedDist g) :
    AbortQueryDT m Bool → (fixed : List (Fin m)) → fixed.Nodup → (Fin m → Bool) →
    AbortQueryDT m Bool
  | .leaf none, _, _, _ => .leaf none
  | .leaf (some v), fixed, hnd, assign =>
      if ε ≤ cubeRelErr ⟨fixed, hnd, assign⟩ μ then .leaf none else .leaf (some v)
  | .branch v k, fixed, hnd, assign =>
      if hv : v ∈ fixed then
        abortNoisyLeavesAux ε μ (k (assign v)) fixed hnd assign
      else
        .branch v fun b =>
          abortNoisyLeavesAux ε μ (k b) (v :: fixed) (List.nodup_cons.mpr ⟨hv, hnd⟩)
            (fun w => if w = v then b else assign w)

/-- Modify an abort-tree `t` by converting every leaf with `re(ℓ, μ) ≥ ε` into an aborting leaf. -/
noncomputable def abortNoisyLeaves {m : Nat} {g : PromiseBool m} (ε : ℝ) (μ : BalancedDist g)
    (t : AbortQueryDT m Bool) : AbortQueryDT m Bool :=
  abortNoisyLeavesAux ε μ t [] List.nodup_nil (fun _ => false)

private theorem abortNoisyLeavesAux_depth_le {m : Nat} {g : PromiseBool m} (ε : ℝ)
    (μ : BalancedDist g) :
    ∀ (t : AbortQueryDT m Bool) (fixed : List (Fin m)) (hnd : fixed.Nodup) (assign : Fin m → Bool),
      dtDepth (abortNoisyLeavesAux ε μ t fixed hnd assign) ≤ dtDepth t
  | .leaf none, _, _, _ => Nat.le_refl 0
  | .leaf (some _), _, _, _ => by dsimp only [abortNoisyLeavesAux]; split_ifs <;> simp [dtDepth]
  | .branch v k, fixed, hnd, assign => by
      dsimp only [abortNoisyLeavesAux, dtDepth]
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte]
        have h := abortNoisyLeavesAux_depth_le ε μ (k (assign v)) fixed hnd assign
        cases hav : assign v <;> rw [hav] at h <;> omega
      · simp only [hv, ↓reduceDIte, dtDepth]
        have h0 := abortNoisyLeavesAux_depth_le ε μ (k false) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then false else assign w)
        have h1 := abortNoisyLeavesAux_depth_le ε μ (k true) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then true else assign w)
        omega

private theorem reachedLeafAux_abortNoisyLeavesAux {m : Nat} {g : PromiseBool m} (ε : ℝ)
    (μ : BalancedDist g) :
    ∀ (t : AbortQueryDT m Bool) (fixed : List (Fin m)) (hnd : fixed.Nodup) (assign : Fin m → Bool)
      (x : Assignment m),
      let ℓ := reachedLeafAux t fixed hnd assign x
      reachedLeafAux (abortNoisyLeavesAux ε μ t fixed hnd assign) fixed hnd assign x =
        if ε ≤ leafRelErr ℓ μ then ⟨ℓ.fixed, ℓ.fixed_nodup, ℓ.assign, none⟩ else ℓ
  | .leaf none, fixed, hnd, assign, _ => by
      dsimp only [abortNoisyLeavesAux, reachedLeafAux, leafRelErr]
      by_cases h0 : ε ≤ 0 <;> simp [h0]
  | .leaf (some v), fixed, hnd, assign, _ => by
      dsimp only [abortNoisyLeavesAux, reachedLeafAux, leafRelErr, Cube.ofSubcube]
      by_cases hre : ε ≤ cubeRelErr ⟨fixed, hnd, assign⟩ μ
      · simp only [hre, ↓reduceIte, reachedLeafAux]
      · simp only [hre, ↓reduceIte, reachedLeafAux]
  | .branch v k, fixed, hnd, assign, x => by
      dsimp only [abortNoisyLeavesAux]
      by_cases hv : v ∈ fixed
      · simp only [hv, ↓reduceDIte]
        have ih := reachedLeafAux_abortNoisyLeavesAux ε μ (k (assign v)) fixed hnd assign x
        simpa only [reachedLeafAux, hv, ↓reduceDIte] using ih
      · simp only [hv, ↓reduceDIte, reachedLeafAux]
        exact reachedLeafAux_abortNoisyLeavesAux ε μ (k (x v)) (v :: fixed)
          (List.nodup_cons.mpr ⟨hv, hnd⟩) (fun w => if w = v then x v else assign w) x

/-- Specification of `abortNoisyLeaves ε μ t` (`0 < ε`):
1. Depth does not increase;
2. Abort indicator is bounded by `abortInd t x + 1_{re(ℓ_x^t, μ) ≥ ε}`;
3. Every leaf of `abortNoisyLeaves ε μ t` has relative error strictly less than `ε`. -/
theorem abortNoisyLeaves_spec {m : Nat} {g : PromiseBool m} {ε : ℝ} (hε0 : 0 < ε)
    (μ : BalancedDist g) (t : AbortQueryDT m Bool) :
    dtDepth (abortNoisyLeaves ε μ t) ≤ dtDepth t ∧
    (∀ x : Assignment m, abortInd (abortNoisyLeaves ε μ t) x ≤
      abortInd t x + if ε ≤ leafRelErr (reachedLeaf t x) μ then 1 else 0) ∧
    (∀ x : Assignment m, leafRelErr (reachedLeaf (abortNoisyLeaves ε μ t) x) μ < ε) := by
  refine ⟨abortNoisyLeavesAux_depth_le ε μ t [] List.nodup_nil (fun _ => false),
    fun x => ?_, fun x => ?_⟩
  · have hrl : reachedLeaf (abortNoisyLeaves ε μ t) x =
        if ε ≤ leafRelErr (reachedLeaf t x) μ then
          ⟨(reachedLeaf t x).fixed, (reachedLeaf t x).fixed_nodup, (reachedLeaf t x).assign, none⟩
        else reachedLeaf t x :=
      reachedLeafAux_abortNoisyLeavesAux ε μ t [] List.nodup_nil (fun _ => false) x
    have hv1 := reachedLeaf_val (abortNoisyLeaves ε μ t) x
    have hv2 := reachedLeaf_val t x
    have hv_eq : (abortNoisyLeaves ε μ t).eval x =
        (if ε ≤ leafRelErr (reachedLeaf t x) μ then none else t.eval x) := by
      rw [← hv1, hrl, ← hv2]
      split_ifs <;> rfl
    dsimp only [abortInd]
    rw [hv_eq]
    by_cases hre : ε ≤ leafRelErr (reachedLeaf t x) μ
    · simp only [hre, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hre, ↓reduceIte, add_zero]
      exact le_rfl
  · have hrl : reachedLeaf (abortNoisyLeaves ε μ t) x =
        if ε ≤ leafRelErr (reachedLeaf t x) μ then
          ⟨(reachedLeaf t x).fixed, (reachedLeaf t x).fixed_nodup, (reachedLeaf t x).assign, none⟩
        else reachedLeaf t x :=
      reachedLeafAux_abortNoisyLeavesAux ε μ t [] List.nodup_nil (fun _ => false) x
    rw [hrl]
    by_cases hre : ε ≤ leafRelErr (reachedLeaf t x) μ
    · simp only [hre, ↓reduceIte]; exact hε0
    · simp only [hre, ↓reduceIte]; exact lt_of_not_ge hre

/-- **Leaf Lemma (`GM21` §3.1 & §4.2, `[GM21-E3]` + `[GM21-E4]`, `c_Leaf = 10`):**
For every non-constant partial Boolean function `g : PromiseBool m`, `0 < δ ≤ 1/6`, and
`0 < ε ≤ δ^{96}`, there exist a balanced distribution `μ` over `g.dom` and a hard side
`b ∈ {false, true}` such that for every deterministic decision tree `t` and every side `i ∈ {0, 1}`,
if `E_{x ∼ μ^i}[q(t, x)] ≤ δ^{10} · R̄_ε(g)`, then `ℓ_x^t` is `(ε, μ, b)`-noisy with probability
at least `1 - δ` under `x ∼ μ^i`. -/
theorem leaf_lemma {m : Nat} {g : PromiseBool m} (hnc : NonConstant g)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ6 : δ ≤ 1 / 6) (hε0 : 0 < ε) (hεδ : ε ≤ δ ^ 96) :
    ∃ (μ : BalancedDist g) (b : Bool),
      ∀ (t : QueryDT (Fin m) Bool Bool) (i : Bool),
        (μ.side i).expect (fun x => (dtQueries t x : ℝ)) ≤ δ ^ 10 * promiseExpQueryCost g ε →
        1 - δ ≤ (μ.side i).expect (fun x =>
          noisyInd ε μ b (Cube.ofSubcube (reachedLeaf t x))) := by
  classical
  let δ' : ℝ := δ ^ 2
  have hδ'0 : 0 < δ' := sq_pos_of_pos hδ0
  have hδ'32 : δ' < 1 / 32 := by dsimp only [δ']; nlinarith
  have hε_δ'48 : ε ≤ δ' ^ 48 := by
    have hpow : δ' ^ 48 = δ ^ 96 := by dsimp only [δ']; rw [← pow_mul]
    linarith
  have hε16 : ε ≤ 1 / 2 ^ 16 := by
    have h6 : δ ^ 96 ≤ (1 / 6 : ℝ) ^ 96 := pow_le_pow_left₀ (le_of_lt hδ0) hδ6 96
    have h16 : (1 / 6 : ℝ) ^ 96 ≤ 1 / 2 ^ 16 := by
      have hsub : (1 / 6 : ℝ) ^ 96 ≤ (1 / 2 : ℝ) ^ 96 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) 96
      have hpow : (1 / 2 : ℝ) ^ 96 ≤ (1 / 2 : ℝ) ^ 16 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
      have heq : (1 / 2 : ℝ) ^ 16 = 1 / 2 ^ 16 := by norm_num
      linarith
    linarith
  have hε_le_δ : ε ≤ δ := by
    have h1 : δ ^ 96 ≤ δ ^ 1 := pow_le_pow_of_le_one (le_of_lt hδ0) (by linarith) (by decide)
    linarith [pow_one δ]
  obtain ⟨μ, b, hHS⟩ := hard_side_lemma hnc hδ'0 hδ'32 hε0 hε16 hε_δ'48
  refine ⟨μ, b, fun t i hq => ?_⟩
  by_cases hi : i = !b
  · -- Easy side `i = !b`: holds unconditionally without even using the query bound!
    subst hi
    have hbad_le : (μ.side (!b)).expect (fun x =>
          1 - noisyInd ε μ b (Cube.ofSubcube (reachedLeaf t x))) ≤ ε := by
      rw [leafList_expect_eq t (μ.side (!b)) (fun ℓ => 1 - noisyInd ε μ b (Cube.ofSubcube ℓ))]
      have hsum_le : ∀ L : List (Subcube m Bool),
          (L.map fun ℓ => subcubeMass ℓ (μ.side (!b)) *
            (1 - noisyInd ε μ b (Cube.ofSubcube ℓ))).sum ≤
          ε * (L.map fun ℓ => subcubeMass ℓ (μ.side b)).sum := fun L => by
        induction L with
        | nil => simp
        | cons ℓ ls ih =>
            simp only [List.map_cons, List.sum_cons, mul_add]
            have h1 : subcubeMass ℓ (μ.side (!b)) *
                (1 - noisyInd ε μ b (Cube.ofSubcube ℓ)) ≤
                ε * subcubeMass ℓ (μ.side b) := by
              dsimp only [noisyInd]
              by_cases hn : IsNoisyCube ε μ b (Cube.ofSubcube ℓ)
              · simp only [hn, ↓reduceIte, sub_self, mul_zero]
                exact mul_nonneg (le_of_lt hε0) (cubeMass_bounds _ _).1
              · simp only [hn, ↓reduceIte, sub_zero, mul_one]
                dsimp only [IsNoisyCube] at hn
                exact le_of_lt (not_le.mp hn)
            linarith
      exact le_trans (hsum_le (leafList t))
        (by rw [leafList_mass_sum_one t (μ.side b), mul_one])
    have hcomp : (μ.side (!b)).expect (fun x =>
          noisyInd ε μ b (Cube.ofSubcube (reachedLeaf t x))) +
        (μ.side (!b)).expect (fun x =>
          1 - noisyInd ε μ b (Cube.ofSubcube (reachedLeaf t x))) = 1 := by
      dsimp only [InputDist.expect]
      calc (∑ x : Assignment m,
              (μ.side (!b)).prob x * noisyInd ε μ b (Cube.ofSubcube (reachedLeaf t x))) +
            (∑ x : Assignment m,
              (μ.side (!b)).prob x * (1 - noisyInd ε μ b (Cube.ofSubcube (reachedLeaf t x))))
          = ∑ x : Assignment m, (μ.side (!b)).prob x := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = 1 := (μ.side (!b)).sum_one
    linarith
  · -- Hard side `i = b`: `[GM21-E4]` `Nat`-floor truncation + Hard Side Lemma.
    have hib : i = b := by cases i <;> cases b <;> simp_all
    rw [hib] at hq ⊢
    have hR_pos : 0 < promiseExpQueryCost g ε := by
      have hge := promiseExpQueryCost_ge_of_nonConstant hnc (le_of_lt hε0)
      linarith
    let B_real : ℝ := δ' ^ 3 * promiseExpQueryCost g ε
    have hB_pos : 0 < B_real := mul_pos (pow_pos hδ'0 3) hR_pos
    let B : Nat := Nat.floor B_real
    let t' : AbortQueryDT m Bool := truncateAbortDT B t
    have ht'_dep : (dtDepth t' : ℝ) ≤ B_real :=
      le_trans (Nat.cast_le.mpr (truncateAbortDT_depth_le_leaf B t)) (Nat.floor_le (le_of_lt hB_pos))
    -- Markov bound on `t'` abort probability: `P[t'(x) = ⊥] ≤ E[q(t, x)] / (B + 1) < δ'^2`.
    have ht'_ab : dtDistAbort t' (μ.side b) ≤ δ' ^ 2 := by
      have hB1_pos : (0 : ℝ) < ((B + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos B)
      have hlt_B1 : B_real < ((B + 1 : Nat) : ℝ) := by
        simpa [B, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one B_real
      have hmarkov : ((B + 1 : Nat) : ℝ) * dtDistAbort t' (μ.side b) ≤
          (μ.side b).expect (fun x => (dtQueries t x : ℝ)) := by
        dsimp only [dtDistAbort, InputDist.expect]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hpt : ((B + 1 : Nat) : ℝ) * abortInd t' x ≤ (dtQueries t x : ℝ) := by
          dsimp only [abortInd, t']
          by_cases hgt : B < dtQueries t x
          · rw [(truncateAbortDT_eval_spec_leaf B t x).2 hgt]; simp only [↓reduceIte, mul_one]
            exact_mod_cast hgt
          · have hle : dtQueries t x ≤ B := Nat.le_of_not_gt hgt
            rw [(truncateAbortDT_eval_spec_leaf B t x).1 hle]
            simp only [Option.some_ne_none, ↓reduceIte, mul_zero, Nat.cast_nonneg]
        have hm := mul_le_mul_of_nonneg_left hpt ((μ.side b).nonneg x)
        linarith
      have hδ10 : δ ^ 10 * promiseExpQueryCost g ε = δ' ^ 2 * B_real := by
        dsimp only [B_real, δ']; ring
      have hprod : ((B + 1 : Nat) : ℝ) * dtDistAbort t' (μ.side b) ≤
          ((B + 1 : Nat) : ℝ) * δ' ^ 2 := by
        have h1 : δ' ^ 2 * B_real ≤ δ' ^ 2 * ((B + 1 : Nat) : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hlt_B1) (sq_nonneg δ')
        linarith
      exact le_of_mul_le_mul_left hprod hB1_pos
    -- Show `P_{μ^b}[re(ℓ_x^{t'}, μ) ≥ ε] ≥ 1 - δ` by contradiction via `abortNoisyLeaves`.
    have hre_ge : 1 - δ ≤ (μ.side b).expect (fun x =>
        if ε ≤ leafRelErr (reachedLeaf t' x) μ then (1 : ℝ) else 0) := by
      by_contra hlt
      have hlt' := lt_of_not_ge hlt
      let tdot := abortNoisyLeaves ε μ t'
      obtain ⟨hd_dep, hd_ab, hd_re⟩ := abortNoisyLeaves_spec hε0 μ t'
      have hdot_dep : (dtDepth tdot : ℝ) ≤ δ' ^ 3 * promiseExpQueryCost g ε :=
        le_trans (Nat.cast_le.mpr hd_dep) ht'_dep
      have hdot_ab : dtDistAbort tdot (μ.side b) ≤ 1 - δ' := by
        have h1 : dtDistAbort tdot (μ.side b) ≤ dtDistAbort t' (μ.side b) +
            (μ.side b).expect (fun x =>
              if ε ≤ leafRelErr (reachedLeaf t' x) μ then (1 : ℝ) else 0) := by
          dsimp only [dtDistAbort, InputDist.expect]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hd_ab x) ((μ.side b).nonneg x)
        have hδ_ineq : δ' ^ 2 + (1 - δ) ≤ 1 - δ' := by
          dsimp only [δ']
          have h1 : δ ^ 2 ≤ (1 / 6 : ℝ) * δ := by nlinarith
          have h2 : δ ^ 4 ≤ (1 / 36 : ℝ) * δ ^ 2 := by nlinarith
          nlinarith
        linarith
      have hdot_re : (μ.side b).expect (fun x => leafRelErr (reachedLeaf tdot x) μ) ≤ ε := by
        calc (μ.side b).expect (fun x => leafRelErr (reachedLeaf tdot x) μ)
            ≤ (μ.side b).expect (fun _ => ε) :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (le_of_lt (hd_re x)) ((μ.side b).nonneg x)
          _ = ε := by dsimp only [InputDist.expect]; rw [← Finset.sum_mul, (μ.side b).sum_one, one_mul]
      rcases hHS tdot hdot_dep with hab_gt | hre_gt
      · linarith
      · linarith
    -- Lift `re(ℓ_x^{t'}, μ) ≥ ε` to `re(ℓ_x^t, μ) ≥ ε` and then via Claim 11 to noisiness.
    refine le_trans hre_ge (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ?_ ((μ.side b).nonneg x))
    dsimp only [noisyInd]
    by_cases h1 : ε ≤ leafRelErr (reachedLeaf t' x) μ
    · have h2 : ε ≤ cubeRelErr (Cube.ofSubcube (reachedLeaf t x)) μ :=
        le_trans h1 (leafRelErr_truncate_le μ B t x)
      have h3 : IsNoisyCube ε μ b (Cube.ofSubcube (reachedLeaf t x)) :=
        claim11_relErr_implies_noisy (le_of_lt hε0) h2 b
      simp [h1, h3]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num

end PNP.GM21HardSideAndLeafLemmaCore
