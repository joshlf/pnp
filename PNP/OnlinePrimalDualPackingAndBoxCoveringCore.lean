/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Primal-Dual Packing LPs & Box-Constrained Covering LPs via Dual-Capping (`BN '09`)

This module formalizes the online primal-dual packing framework and box-constrained covering
extensions of Niv Buchbinder and Joseph (Seffi) Naor, *"Online Primal-Dual Algorithms for Covering
and Packing"*, *Mathematics of Operations Research* 34(2):270–286 (2009),
`doi:10.1287/moor.1080.0363`:

1. **Weak Duality & Exponential Convexity Infrastructure (`Section 1`):**
   - Formalizes finite online packing LPs (`max c^T y` subject to `A y ≤ b`, `y ≥ 0`) and their
     covering duals (`min b^T x` subject to `A^T x ≥ c`, `x ≥ 0`), proving `bn09_packing_weak_duality`.
   - Proves the exact convexity secant bound `exp z - 1 ≤ ((exp δ - 1) / δ) * z` for `0 ≤ z ≤ δ`
     (`exp_sub_one_le_kappa_mul`) via `convexOn_exp`, together with the explicit bound
     `(exp δ - 1) / δ ≤ 2` for `0 < δ ≤ 1 / 2`.

2. **`BN '09` §3 Online Packing LPs (`O(log(d B))` & `O(log n)` Competitiveness, `Section 2`):**
   - Implements the constructive multiplicative-plus-additive dual update `bn09PackRun` where
     each arriving item `i` drives dual variables `u_j = b_j x_j` monotonically upward via
     `u'_j = u_j * exp (w_{j,i} Δ) + (exp (w_{j,i} Δ) - 1) / (d * wMax)`.
   - Proves dual monotonicity (`bn09PackRun_dual_monotone`), termination and dual feasibility
     (`bn09PackRun_dual_feasible`), the exact exponential lower bound
     `(exp (∑_i w_{j,i} z_i) - 1) / (d * wMax) ≤ u_j` (`bn09PackRun_exp_lower_bound`), the
     pre-saturation upper bound `u_j ≤ (2 * exp δ - 1) / wMin`, and the dual-to-primal potential
     invariant `∑_j u_j ≤ 2 * κ * ∑_i z_i`.
   - Establishes the general **`O(log(d B))`-competitive online packing theorem**
     (`bn09_online_packing_log_dB_competitive`), its **`O(log n)` specialization**
     (`bn09_online_packing_log_n_specialization`), and a concrete multi-item packing witness where
     naive greedy fails by an arbitrary factor while `BN '09` stays bounded (`bn09_packing_witness`).

3. **`BN '09` §4.3 Box-Constrained `0 ≤ x_j ≤ 1` Covering LPs via Dual-Capping (`Section 3`):**
   - Formalizes `0 ≤ x_j ≤ 1` (and general `0 ≤ x_j ≤ u_j`) box-constrained covering LPs together
     with the box-cap dual multipliers `z_j ≥ 0` (`max b^T y - u^T z` subject to
     `A^T y - z ≤ c`, `y, z ≥ 0`) and proves `bn09_box_covering_weak_duality`.
   - Implements the constructive dual-capping online algorithm `bn09BoxPhaseRun`: variables are
     initialized to `min u_j (M / (2 * n * c_j))` (`u_j = min 1 (M / c_j)`), updated
     multiplicatively while unsaturated (`x_j < u_j`), clamped upon hitting `u_j`, and offset
     by `Δz_j = A_{i,j} Δ` once saturated so that `∑_i A_{i,j} y_i - z_j ≤ (δ + log(2 n)) c_j`
     remains invariant forever.
   - Proves single-phase competitiveness (`bn09_box_phase_competitive`) and doubling-phase
     **`O(log n)` box-constrained covering competitiveness** (`bn09_box_doubling_competitive`).
   - Exhibits the exact separation witness (`bn09_box_eleven_vs_unconstrained_two_witness`):
     `c = (1, 10)`, `x_1 + x_2 ≥ 2` has exact box-constrained strong duality **`P_box = D_box = 11`**
     (certified by `x_box = (1, 1)` and dual-capping `y = 10, z = (9, 0)`), whereas the
     unconstrained optimum violates the box cap at **`x_1 = 2 > 1`** with `P_unc = D_unc = 2 < 11`.

## Prior-Art Credit & Scope Distinction

- Explicitly credits and builds strictly beyond the external Lean 4 formalization in
  `cslib-community/cslib-frontier` (`cslib-frontier #11977`, commit `5ccb1db8a1`):
  `https://github.com/cslib-community/cslib-frontier/tree/5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`,
  `CslibFrontier/Algorithms/Online/PrimalDualCoveringAndSetCover.lean` (2,320 lines formalizing
  unconstrained `BN '09` covering and the `H_d` fractional lower bound, explicitly omitting §3
  online packing LPs and §4.3 box-constrained dual-capping).
- Distinct from online bipartite matching (`RANKING` and `AdWords` vertex-arrival models).
-/

set_option autoImplicit false

namespace PNP.OnlinePrimalDualPackingAndBoxCoveringCore

open scoped BigOperators

/-! ## Section 1: Online Packing LPs, Covering Duals & Exponential Secant Bounds -/

/-- A finite online packing LP `max ∑_i c_i y_i` subject to `∑_i A_{j,i} y_i ≤ b_j`
(`j : Fin n`, `i : Fin k`) and `y ≥ 0`, with strictly positive capacities `b_j > 0` and
profits `c_i > 0`. -/
structure PackingLP (n k : ℕ) where
  -- Resource capacities `b_j > 0` for each constraint `j : Fin n`.
  b : Fin n → ℝ
  -- Strict positivity of capacities `b_j`.
  b_pos : ∀ j : Fin n, 0 < b j
  -- Item profits `c_i > 0` for each arriving variable `i : Fin k`.
  c : Fin k → ℝ
  -- Strict positivity of profits `c_i`.
  c_pos : ∀ i : Fin k, 0 < c i
  -- Nonnegative resource consumption matrix `A_{j,i} ≥ 0`.
  A : Fin n → Fin k → ℝ
  -- Nonnegativity of matrix entries `A_{j,i}`.
  A_nonneg : ∀ j : Fin n, ∀ i : Fin k, 0 ≤ A j i

/-- Primal packing feasibility: `y ≥ 0` and `∑_i A_{j,i} y_i ≤ b_j` for all constraints `j`. -/
def IsPackingFeasible {n k : ℕ} (lp : PackingLP n k) (y : Fin k → ℝ) : Prop :=
  (∀ i : Fin k, 0 ≤ y i) ∧ ∀ j : Fin n, ∑ i : Fin k, lp.A j i * y i ≤ lp.b j

/-- Primal packing objective `∑_i c_i y_i`. -/
def packingObj {n k : ℕ} (lp : PackingLP n k) (y : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, lp.c i * y i

/-- Dual covering feasibility for `PackingLP`: `x ≥ 0` and `c_i ≤ ∑_j A_{j,i} x_j` for all `i`. -/
def IsPackingDualFeasible {n k : ℕ} (lp : PackingLP n k) (x : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 ≤ x j) ∧ ∀ i : Fin k, lp.c i ≤ ∑ j : Fin n, lp.A j i * x j

/-- Dual covering objective `∑_j b_j x_j`. -/
def packingDualObj {n k : ℕ} (lp : PackingLP n k) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, lp.b j * x j

/-- **Weak LP Duality for Online Packing (`bn09_packing_weak_duality`):**
Every primal feasible packing `y` and dual feasible covering `x` satisfy
`packingObj lp y ≤ packingDualObj lp x`. -/
theorem bn09_packing_weak_duality {n k : ℕ} {lp : PackingLP n k}
    {y : Fin k → ℝ} {x : Fin n → ℝ}
    (hy : IsPackingFeasible lp y) (hx : IsPackingDualFeasible lp x) :
    packingObj lp y ≤ packingDualObj lp x := by
  unfold packingObj packingDualObj
  calc
    ∑ i : Fin k, lp.c i * y i
        ≤ ∑ i : Fin k, (∑ j : Fin n, lp.A j i * x j) * y i := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hx.2 i) (hy.1 i)
    _ = ∑ i : Fin k, ∑ j : Fin n, lp.A j i * x j * y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ j : Fin n, ∑ i : Fin k, lp.A j i * x j * y i := Finset.sum_comm
    _ = ∑ j : Fin n, x j * ∑ i : Fin k, lp.A j i * y i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j : Fin n, x j * lp.b j := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hy.2 j) (hx.1 j)
    _ = ∑ j : Fin n, lp.b j * x j := by
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Exponential Secant Bound (`exp_sub_one_le_kappa_mul`):**
By convexity of `Real.exp` on `[0, δ]` (`δ > 0`), for all `0 ≤ z ≤ δ`,
`Real.exp z - 1 ≤ ((Real.exp δ - 1) / δ) * z`. -/
theorem exp_sub_one_le_kappa_mul {δ z : ℝ} (hδ : 0 < δ) (hz0 : 0 ≤ z) (hzδ : z ≤ δ) :
    Real.exp z - 1 ≤ ((Real.exp δ - 1) / δ) * z := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ δ)
  have ha : 0 ≤ 1 - z / δ := by
    have : z / δ ≤ 1 := (div_le_one hδ).mpr hzδ
    linarith
  have hb : 0 ≤ z / δ := div_nonneg hz0 hδ.le
  have hab : (1 - z / δ) + z / δ = 1 := by ring
  have hineq := hconv ha hb hab
  have harg : (1 - z / δ) • (0 : ℝ) + (z / δ) • δ = z := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp
  rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hineq
  have hrhs : (1 - z / δ) * 1 + (z / δ) * Real.exp δ - 1 = ((Real.exp δ - 1) / δ) * z := by
    field_simp
    ring
  linarith

/-- Concrete rational secant bound: `Real.exp (1 / 2) ≤ 2`, hence
`(Real.exp δ - 1) / δ ≤ 2` for `δ = 1 / 2` (and more generally for all `0 < δ ≤ 1 / 2`,
`Real.exp δ ≤ 1 + 2 * δ`). -/
theorem exp_half_secant_le_two :
    Real.exp (1 / 2 : ℝ) ≤ 2 ∧ (Real.exp (1 / 2 : ℝ) - 1) / (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hle : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have h4 : (4 : ℝ) < Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by nlinarith
    linarith
  refine ⟨hle, ?_⟩
  linarith

/-- Step-factor upper bound: for `0 < δ ≤ 1 / 2`, `(Real.exp δ - 1) / δ ≤ 2`. -/
theorem kappa_le_two_of_le_half {δ : ℝ} (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    (Real.exp δ - 1) / δ ≤ 2 := by
  have hsec := exp_sub_one_le_kappa_mul (by norm_num : (0 : ℝ) < 1 / 2) hδ0.le hδh
  have h2 := exp_half_secant_le_two.2
  have hmul : Real.exp δ - 1 ≤ 2 * δ := by
    have : ((Real.exp (1 / 2 : ℝ) - 1) / (1 / 2 : ℝ)) * δ ≤ 2 * δ :=
      mul_le_mul_of_nonneg_right h2 hδ0.le
    linarith
  exact (div_le_iff₀ hδ0).mpr hmul

/-! ## Section 2: `BN '09` §3 Constructive Online Packing (`O(log(d B))` & `O(log n)`) -/

/-- Dimensionless normalized packing coefficient `w_{j,i} = A_{j,i} / (b_j * c_i)`.
In these coordinates, `∑_j w_{j,i} u_j ≥ 1` is dual constraint `i` (with `u_j = b_j x_j`)
and `∑_i w_{j,i} z_i ≤ 1` is packing constraint `j` (with `z_i = c_i y_i`). -/
noncomputable def packNormWeight {n k : ℕ} (lp : PackingLP n k) (j : Fin n) (i : Fin k) : ℝ :=
  lp.A j i / (lp.b j * lp.c i)

/-- Normalized weight `packNormWeight lp j i` is always nonnegative. -/
theorem packNormWeight_nonneg {n k : ℕ} (lp : PackingLP n k) (j : Fin n) (i : Fin k) :
    0 ≤ packNormWeight lp j i :=
  div_nonneg (lp.A_nonneg j i) (mul_pos (lp.b_pos j) (lp.c_pos i)).le

/-- `0 < lp.A j i` holds if and only if `0 < packNormWeight lp j i`. -/
theorem packNormWeight_pos_iff {n k : ℕ} (lp : PackingLP n k) (j : Fin n) (i : Fin k) :
    0 < packNormWeight lp j i ↔ 0 < lp.A j i := by
  unfold packNormWeight
  exact div_pos_iff_of_pos_right (mul_pos (lp.b_pos j) (lp.c_pos i))

/-- Structural bounding witness for `BN '09` §3 online packing:
- `d ≥ 1` bounds the column sparsity (`|{j | A_{j,i} > 0}| ≤ d`),
- every item `i` touches at least one constraint (`∃ j, 0 < A_{j,i}`), and
- every nonzero normalized entry `packNormWeight lp j i` lies in `[wMin, wMax]` with
  aspect ratio `B = wMax / wMin`. -/
structure PackingEnvelope {n k : ℕ} (lp : PackingLP n k) where
  -- Maximum number of constraints touched by any single arriving item (`d ≥ 1`).
  d : ℕ
  -- Positivity of column sparsity bound `d`.
  d_pos : 1 ≤ d
  -- Column sparsity guarantee across all items `i`.
  col_sparse : ∀ i : Fin k, (Finset.univ.filter fun j : Fin n => 0 < lp.A j i).card ≤ d
  -- Every arriving item `i` consumes at least one constraint `j`.
  item_active : ∀ i : Fin k, ∃ j : Fin n, 0 < lp.A j i
  -- Positive lower bound `wMin` on nonzero normalized coefficients.
  wMin : ℝ
  -- Strict positivity of `wMin`.
  wMin_pos : 0 < wMin
  -- Upper bound `wMax ≥ wMin` on normalized coefficients.
  wMax : ℝ
  -- Ordering `wMin ≤ wMax`.
  wMin_le_wMax : wMin ≤ wMax
  -- Every entry is either `0` or lies in `[wMin, wMax]`.
  entry_bounds : ∀ j : Fin n, ∀ i : Fin k,
    lp.A j i = 0 ∨ (wMin ≤ packNormWeight lp j i ∧ packNormWeight lp j i ≤ wMax)

/-- Aspect ratio `B = wMax / wMin ≥ 1` of a `PackingEnvelope`. -/
noncomputable def PackingEnvelope.B {n k : ℕ} {lp : PackingLP n k}
    (env : PackingEnvelope lp) : ℝ :=
  env.wMax / env.wMin

/-- `1 ≤ env.B` for every `PackingEnvelope`. -/
theorem PackingEnvelope.one_le_B {n k : ℕ} {lp : PackingLP n k}
    (env : PackingEnvelope lp) : 1 ≤ env.B :=
  (one_le_div env.wMin_pos).mpr env.wMin_le_wMax

/-- Internal state `(u, z)` of the `BN '09` §3 online packing algorithm: `u_j` tracks the
scaled dual variable `b_j x_j` and `z_i` tracks the unscaled normalized primal allocation `c_i y_i`. -/
structure PackState (n k : ℕ) where
  -- Scaled dual vector `u_j = b_j x_j ≥ 0`.
  u : Fin n → ℝ
  -- Unscaled normalized primal vector `z_i = c_i y_i ≥ 0`.
  z : Fin k → ℝ

/-- Initial zero state for `BN '09` §3 online packing. -/
def PackState.zero (n k : ℕ) : PackState n k where
  u := fun _ => 0
  z := fun _ => 0

/-- Single multiplicative-plus-additive update step for arriving item `i` with step `Δ > 0`:
for each active constraint `j` (`0 < lp.A j i`),
`u'_j = u_j * exp (w_{j,i} Δ) + (exp (w_{j,i} Δ) - 1) / (d * wMax)`,
while `z'_i = z_i + Δ`. -/
noncomputable def bn09PackStep {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (i : Fin k) (Δ : ℝ) (st : PackState n k) : PackState n k where
  u j := if 0 < lp.A j i then
      st.u j * Real.exp (packNormWeight lp j i * Δ) +
        (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax)
    else st.u j
  z i' := if i' = i then st.z i' + Δ else st.z i'

/-- Bounded-fuel online processing loop for arriving item `i` in `BN '09` §3: stops as soon as
`1 ≤ ∑ j, w_{j,i} u_j`, and otherwise executes `bn09PackStep`. -/
noncomputable def bn09PackItemLoop {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (i : Fin k) (Δ : ℝ) : ℕ → PackState n k → PackState n k
  | 0, st => st
  | fuel + 1, st =>
      if 1 ≤ ∑ j : Fin n, packNormWeight lp j i * st.u j then st
      else bn09PackItemLoop lp env i Δ fuel (bn09PackStep lp env i Δ st)

/-- Sufficient step budget guaranteeing termination of `bn09PackItemLoop` for any item `i`. -/
noncomputable def bn09PackFuel {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (δ : ℝ) : ℕ :=
  Nat.ceil ((env.B / δ) * Real.log (1 + (env.d : ℝ) * env.B)) + 1

/-- Complete online execution of `BN '09` §3 across arrivals `0, 1, ..., t - 1` (`t ≤ k`). -/
noncomputable def bn09PackPrefix {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (δ : ℝ) : ℕ → PackState n k
  | 0 => PackState.zero n k
  | t + 1 =>
      let prev := bn09PackPrefix lp env δ t
      if h : t < k then
        let Δ := δ / env.wMax
        bn09PackItemLoop lp env ⟨t, h⟩ Δ (bn09PackFuel lp env δ) prev
      else prev

/-- Full `BN '09` §3 online execution across all `k` arriving items. -/
noncomputable def bn09PackRun {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (δ : ℝ) : PackState n k :=
  bn09PackPrefix lp env δ k

/-- Core invariants maintained by `bn09PackStep` and `bn09PackItemLoop`:
nonnegativity, the exact exponential-vs-`u_j` lower bound, the pre-saturation `u_j` upper bound,
and the dual-to-primal `2 κ` potential inequality. -/
structure PackInvariant {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (δ : ℝ) (st : PackState n k) : Prop where
  -- Nonnegativity of dual variables `u_j`.
  u_nonneg : ∀ j : Fin n, 0 ≤ st.u j
  -- Nonnegativity of unscaled primal allocations `z_i`.
  z_nonneg : ∀ i : Fin k, 0 ≤ st.z i
  -- Exact exponential packing invariant for every constraint `j`.
  exp_inv : ∀ j : Fin n,
    (Real.exp (∑ i : Fin k, packNormWeight lp j i * st.z i) - 1) /
      ((env.d : ℝ) * env.wMax) ≤ st.u j
  -- Pre-saturation upper bound on every `u_j`.
  u_upper : ∀ j : Fin n, st.u j ≤ (2 * Real.exp δ - 1) / env.wMin
  -- Dual sum bounded by `2 κ` times primal sum.
  dual_le_primal : ∑ j : Fin n, st.u j ≤
    2 * ((Real.exp δ - 1) / δ) * ∑ i : Fin k, st.z i

/-- The zero state satisfies `PackInvariant` for all `δ > 0`. -/
theorem packInvariant_zero {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    {δ : ℝ} (hδ : 0 < δ) : PackInvariant lp env δ (PackState.zero n k) := by
  refine ⟨fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro j
    simp [PackState.zero]
  · intro j
    have he1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
    have hnum : 0 ≤ 2 * Real.exp δ - 1 := by linarith
    exact div_nonneg hnum env.wMin_pos.le
  · simp [PackState.zero]

/-- Single-step monotonicity: `bn09PackStep` never decreases `u_j` or `z_i`. -/
theorem bn09PackStep_monotone {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (i : Fin k) {Δ : ℝ} (hΔ : 0 ≤ Δ) (st : PackState n k) (hu : ∀ j, 0 ≤ st.u j) :
    (∀ j, st.u j ≤ (bn09PackStep lp env i Δ st).u j) ∧
      (∀ i', st.z i' ≤ (bn09PackStep lp env i Δ st).z i') := by
  constructor
  · intro j
    dsimp [bn09PackStep]
    split_ifs with hA
    · have hw : 0 ≤ packNormWeight lp j i * Δ := mul_nonneg (packNormWeight_nonneg lp j i) hΔ
      have hexp : 1 ≤ Real.exp (packNormWeight lp j i * Δ) := Real.one_le_exp hw
      have hdpos : 0 < (env.d : ℝ) * env.wMax := by
        have hd1 : (0 : ℝ) < env.d := by exact_mod_cast env.d_pos
        exact mul_pos hd1 (lt_of_lt_of_le env.wMin_pos env.wMin_le_wMax)
      have hterm : 0 ≤ (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax) :=
        div_nonneg (by linarith) hdpos.le
      nlinarith [hu j]
    · exact le_rfl
  · intro i'
    dsimp [bn09PackStep]
    split_ifs <;> linarith

/-- Helper: `bn09PackStep` preserves `PackInvariant` whenever `∑ j, w_{j,i} u_j < 1` and
`Δ = δ / wMax`. -/
theorem bn09PackStep_preserves_invariant {n k : ℕ} (lp : PackingLP n k)
    (env : PackingEnvelope lp) {δ : ℝ} (hδ : 0 < δ) (i : Fin k)
    {st : PackState n k} (hinv : PackInvariant lp env δ st)
    (huncov : ∑ j : Fin n, packNormWeight lp j i * st.u j < 1) :
    PackInvariant lp env δ (bn09PackStep lp env i (δ / env.wMax) st) := by
  let Δ := δ / env.wMax
  have hwMax_pos : 0 < env.wMax := lt_of_lt_of_le env.wMin_pos env.wMin_le_wMax
  have hΔ : 0 < Δ := div_pos hδ hwMax_pos
  have hd_pos : (0 : ℝ) < env.d := by exact_mod_cast env.d_pos
  have hdw_pos : 0 < (env.d : ℝ) * env.wMax := mul_pos hd_pos hwMax_pos
  have hmono := bn09PackStep_monotone lp env i hΔ.le st hinv.u_nonneg
  have hu_nn : ∀ j, 0 ≤ (bn09PackStep lp env i Δ st).u j :=
    fun j => le_trans (hinv.u_nonneg j) (hmono.1 j)
  have hz_nn : ∀ i', 0 ≤ (bn09PackStep lp env i Δ st).z i' :=
    fun i' => le_trans (hinv.z_nonneg i') (hmono.2 i')
  have hexp_inv : ∀ j : Fin n,
      (Real.exp (∑ r : Fin k, packNormWeight lp j r * (bn09PackStep lp env i Δ st).z r) - 1) /
        ((env.d : ℝ) * env.wMax) ≤ (bn09PackStep lp env i Δ st).u j := by
    intro j
    have hsum_z : ∑ r : Fin k, packNormWeight lp j r * (bn09PackStep lp env i Δ st).z r =
        (∑ r : Fin k, packNormWeight lp j r * st.z r) + packNormWeight lp j i * Δ := by
      have hterm : ∀ r : Fin k,
          packNormWeight lp j r * (bn09PackStep lp env i Δ st).z r =
            packNormWeight lp j r * st.z r + (if r = i then packNormWeight lp j i * Δ else 0) := by
        intro r
        dsimp [bn09PackStep]
        split_ifs with hr
        · subst hr; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsum_z]
    dsimp [bn09PackStep]
    split_ifs with hA
    · have hexp_mul := Real.exp_add (∑ r : Fin k, packNormWeight lp j r * st.z r)
        (packNormWeight lp j i * Δ)
      have hstep_pos : 0 ≤ Real.exp (packNormWeight lp j i * Δ) := (Real.exp_pos _).le
      have hprev := mul_le_mul_of_nonneg_right (hinv.exp_inv j) hstep_pos
      have hid : ((Real.exp (∑ r : Fin k, packNormWeight lp j r * st.z r) - 1) /
          ((env.d : ℝ) * env.wMax)) * Real.exp (packNormWeight lp j i * Δ) +
          (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax) =
          (Real.exp (∑ r : Fin k, packNormWeight lp j r * st.z r +
            packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax) := by
        rw [hexp_mul]
        field_simp [hdw_pos.ne']
        ring
      linarith
    · have hA0 : lp.A j i = 0 := le_antisymm (not_lt.mp hA) (lp.A_nonneg j i)
      have hw0 : packNormWeight lp j i = 0 := by simp [packNormWeight, hA0]
      rw [hw0, zero_mul, add_zero]
      exact hinv.exp_inv j
  have hu_upper : ∀ j : Fin n,
      (bn09PackStep lp env i Δ st).u j ≤ (2 * Real.exp δ - 1) / env.wMin := by
    intro j
    dsimp [bn09PackStep]
    split_ifs with hA
    · rcases env.entry_bounds j i with h0 | ⟨hwlo, hwhi⟩
      · linarith
      · have hprod_le : packNormWeight lp j i * st.u j ≤
            ∑ r : Fin n, packNormWeight lp r i * st.u r :=
          Finset.single_le_sum (fun r _ => mul_nonneg (packNormWeight_nonneg lp r i) (hinv.u_nonneg r))
            (Finset.mem_univ j)
        have hlt1 : packNormWeight lp j i * st.u j < 1 := lt_of_le_of_lt hprod_le huncov
        have hu_lt : st.u j < 1 / env.wMin := by
          have : env.wMin * st.u j ≤ packNormWeight lp j i * st.u j :=
            mul_le_mul_of_nonneg_right hwlo (hinv.u_nonneg j)
          exact (lt_div_iff₀ env.wMin_pos).mpr (by linarith)
        have hstep_le : packNormWeight lp j i * Δ ≤ δ := by
          have : packNormWeight lp j i * Δ ≤ env.wMax * Δ :=
            mul_le_mul_of_nonneg_right hwhi hΔ.le
          have hmul : env.wMax * Δ = δ := by dsimp [Δ]; field_simp
          linarith
        have hexp_le : Real.exp (packNormWeight lp j i * Δ) ≤ Real.exp δ :=
          Real.exp_le_exp.mpr hstep_le
        have hdw_ge : env.wMin ≤ (env.d : ℝ) * env.wMax := by
          have hd1 : (1 : ℝ) ≤ env.d := by exact_mod_cast env.d_pos
          nlinarith [env.wMin_pos, env.wMin_le_wMax]
        have hterm1 : st.u j * Real.exp (packNormWeight lp j i * Δ) ≤
            (1 / env.wMin) * Real.exp δ := by
          exact mul_le_mul hu_lt.le hexp_le (Real.exp_pos _).le (div_nonneg zero_le_one env.wMin_pos.le)
        have hterm2 : (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax) ≤
            (Real.exp δ - 1) / env.wMin := by
          have hnum_le : Real.exp (packNormWeight lp j i * Δ) - 1 ≤ Real.exp δ - 1 := by linarith
          have hnum_nn : 0 ≤ Real.exp (packNormWeight lp j i * Δ) - 1 := by
            have := Real.one_le_exp (mul_nonneg (packNormWeight_nonneg lp j i) hΔ.le)
            linarith
          exact div_le_div₀ (by linarith [Real.one_le_exp hδ.le]) hnum_le env.wMin_pos hdw_ge
        calc
          st.u j * Real.exp (packNormWeight lp j i * Δ) +
              (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax)
              ≤ (1 / env.wMin) * Real.exp δ + (Real.exp δ - 1) / env.wMin := add_le_add hterm1 hterm2
          _ = (2 * Real.exp δ - 1) / env.wMin := by ring
    · exact hinv.u_upper j
  have hdual : ∑ j : Fin n, (bn09PackStep lp env i Δ st).u j ≤
      2 * ((Real.exp δ - 1) / δ) * ∑ r : Fin k, (bn09PackStep lp env i Δ st).z r := by
    let κ := (Real.exp δ - 1) / δ
    have hdiff_u : ∑ j : Fin n, ((bn09PackStep lp env i Δ st).u j - st.u j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 < lp.A j i),
          (st.u j * (Real.exp (packNormWeight lp j i * Δ) - 1) +
            (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax)) := by
      calc
        ∑ j : Fin n, ((bn09PackStep lp env i Δ st).u j - st.u j)
            = ∑ j : Fin n,
                if 0 < lp.A j i then
                  (st.u j * (Real.exp (packNormWeight lp j i * Δ) - 1) +
                    (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax))
                else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [bn09PackStep]
              split_ifs <;> ring
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 < lp.A j i),
              (st.u j * (Real.exp (packNormWeight lp j i * Δ) - 1) +
                (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax)) := by
            rw [← Finset.sum_filter]
    have hterm_le : ∀ j ∈ Finset.univ.filter (fun j : Fin n => 0 < lp.A j i),
        st.u j * (Real.exp (packNormWeight lp j i * Δ) - 1) +
          (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax) ≤
        κ * Δ * (packNormWeight lp j i * st.u j) + κ * Δ / (env.d : ℝ) := by
      intro j hj
      have hA : 0 < lp.A j i := (Finset.mem_filter.mp hj).2
      rcases env.entry_bounds j i with h0 | ⟨_, hwhi⟩
      · linarith
      · have hz0 : 0 ≤ packNormWeight lp j i * Δ :=
          mul_nonneg (packNormWeight_nonneg lp j i) hΔ.le
        have hzδ : packNormWeight lp j i * Δ ≤ δ := by
          have : packNormWeight lp j i * Δ ≤ env.wMax * Δ :=
            mul_le_mul_of_nonneg_right hwhi hΔ.le
          have hmul : env.wMax * Δ = δ := by dsimp [Δ]; field_simp
          linarith
        have hsec := exp_sub_one_le_kappa_mul hδ hz0 hzδ
        have hp1 : st.u j * (Real.exp (packNormWeight lp j i * Δ) - 1) ≤
            κ * Δ * (packNormWeight lp j i * st.u j) := by
          have h1 := mul_le_mul_of_nonneg_left hsec (hinv.u_nonneg j)
          linarith
        have hp2 : (Real.exp (packNormWeight lp j i * Δ) - 1) / ((env.d : ℝ) * env.wMax) ≤
            κ * Δ / (env.d : ℝ) := by
          have hnum : Real.exp (packNormWeight lp j i * Δ) - 1 ≤ κ * (env.wMax * Δ) := by
            have hκ_nn : 0 ≤ κ := div_nonneg (by linarith [Real.one_le_exp hδ.le]) hδ.le
            have : κ * (packNormWeight lp j i * Δ) ≤ κ * (env.wMax * Δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwhi hΔ.le) hκ_nn
            linarith
          have hdiv := div_le_div_of_nonneg_right hnum hdw_pos.le
          have hrhs : κ * (env.wMax * Δ) / ((env.d : ℝ) * env.wMax) = κ * Δ / (env.d : ℝ) := by
            field_simp
          linarith
        exact add_le_add hp1 hp2
    have hsum_le := Finset.sum_le_sum hterm_le
    simp_rw [Finset.sum_add_distrib] at hsum_le
    rw [Finset.sum_add_distrib] at hdiff_u
    have hsum1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 < lp.A j i),
        κ * Δ * (packNormWeight lp j i * st.u j) ≤ κ * Δ := by
      have hκΔ_nn : 0 ≤ κ * Δ :=
        mul_nonneg (div_nonneg (by linarith [Real.one_le_exp hδ.le]) hδ.le) hΔ.le
      have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 < lp.A j i),
          packNormWeight lp j i * st.u j ≤ ∑ j : Fin n, packNormWeight lp j i * st.u j :=
        Finset.sum_le_univ_sum_of_nonneg fun j =>
          mul_nonneg (packNormWeight_nonneg lp j i) (hinv.u_nonneg j)
      rw [← Finset.mul_sum]
      nlinarith
    have hsum2 : ∑ _j ∈ Finset.univ.filter (fun j : Fin n => 0 < lp.A j i),
        κ * Δ / (env.d : ℝ) ≤ κ * Δ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun j : Fin n => 0 < lp.A j i)).card : ℝ) ≤ env.d := by
        exact_mod_cast env.col_sparse i
      have hκΔ_nn : 0 ≤ κ * Δ :=
        mul_nonneg (div_nonneg (by linarith [Real.one_le_exp hδ.le]) hδ.le) hΔ.le
      calc
        ((Finset.univ.filter (fun j : Fin n => 0 < lp.A j i)).card : ℝ) * (κ * Δ / (env.d : ℝ))
            ≤ (env.d : ℝ) * (κ * Δ / (env.d : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (div_nonneg hκΔ_nn hd_pos.le)
        _ = κ * Δ := by field_simp
    have hsum_z_step : ∑ r : Fin k, (bn09PackStep lp env i Δ st).z r =
        (∑ r : Fin k, st.z r) + Δ := by
      have hterm : ∀ r : Fin k,
          (bn09PackStep lp env i Δ st).z r = st.z r + (if r = i then Δ else 0) := by
        intro r
        dsimp [bn09PackStep]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hdiff_eq : ∑ j : Fin n, (bn09PackStep lp env i Δ st).u j - ∑ j : Fin n, st.u j =
        ∑ j : Fin n, ((bn09PackStep lp env i Δ st).u j - st.u j) := by
      rw [Finset.sum_sub_distrib]
    rw [hsum_z_step]
    have hstep_diff : ∑ j : Fin n, (bn09PackStep lp env i Δ st).u j - ∑ j : Fin n, st.u j ≤
        2 * κ * Δ := by linarith
    have hprev_dual := hinv.dual_le_primal
    change ∑ j : Fin n, st.u j ≤ 2 * κ * ∑ r : Fin k, st.z r at hprev_dual
    linarith
  exact ⟨hu_nn, hz_nn, hexp_inv, hu_upper, hdual⟩

/-- Parameterized exponential-growth invariant for `bn09PackItemLoop`: starting from any `st`
satisfying `(Real.exp r - 1) / (d * wMax) ≤ st.u j` (`r ≥ 0`) on active constraints `j`, after
`fuel` iterations either `1 ≤ ∑ j, w_{j,i} u_j` holds or `u` grows by `fuel * (δ / B)` in the
exponent. -/
theorem bn09PackItemLoop_spec_shift {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin k) :
    ∀ (fuel : ℕ) (r : ℝ), 0 ≤ r → ∀ (st : PackState n k),
      PackInvariant lp env δ st →
      (∀ j : Fin n, 0 < lp.A j i →
        (Real.exp r - 1) / ((env.d : ℝ) * env.wMax) ≤ st.u j) →
      let out := bn09PackItemLoop lp env i (δ / env.wMax) fuel st
      PackInvariant lp env δ out ∧
        (∀ j : Fin n, st.u j ≤ out.u j) ∧
        (1 ≤ ∑ j : Fin n, packNormWeight lp j i * out.u j ∨
          ∀ j : Fin n, 0 < lp.A j i →
            (Real.exp (r + (fuel : ℝ) * (δ / env.B)) - 1) / ((env.d : ℝ) * env.wMax) ≤ out.u j) := by
  intro fuel
  induction fuel with
  | zero =>
      intro r _ st hinv hlow
      simp only [bn09PackItemLoop, Nat.cast_zero, zero_mul, add_zero]
      exact ⟨hinv, fun _ => le_rfl, Or.inr hlow⟩
  | succ fuel ih =>
      intro r hr st hinv hlow
      by_cases hcov : 1 ≤ ∑ j : Fin n, packNormWeight lp j i * st.u j
      · dsimp [bn09PackItemLoop]
        split_ifs
        exact ⟨hinv, fun _ => le_rfl, Or.inl hcov⟩
      · have hlt : ∑ j : Fin n, packNormWeight lp j i * st.u j < 1 := not_le.mp hcov
        have hwMax_pos : 0 < env.wMax := lt_of_lt_of_le env.wMin_pos env.wMin_le_wMax
        have hΔ_pos : 0 < δ / env.wMax := div_pos hδ hwMax_pos
        have hd_pos : (0 : ℝ) < env.d := by exact_mod_cast env.d_pos
        have hdw_pos : 0 < (env.d : ℝ) * env.wMax := mul_pos hd_pos hwMax_pos
        let st1 := bn09PackStep lp env i (δ / env.wMax) st
        have hinv1 := bn09PackStep_preserves_invariant lp env hδ i hinv hlt
        have hmono1 := bn09PackStep_monotone lp env i hΔ_pos.le st hinv.u_nonneg
        have hr1 : 0 ≤ r + δ / env.B :=
          add_nonneg hr (div_nonneg hδ.le (lt_of_lt_of_le zero_lt_one env.one_le_B).le)
        have hlow1 : ∀ j : Fin n, 0 < lp.A j i →
            (Real.exp (r + δ / env.B) - 1) / ((env.d : ℝ) * env.wMax) ≤ st1.u j := by
          intro j hA
          rcases env.entry_bounds j i with h0 | ⟨hwlo, _⟩
          · linarith
          · have hstep_ge : δ / env.B ≤ packNormWeight lp j i * (δ / env.wMax) := by
              have heq : δ / env.B = env.wMin * (δ / env.wMax) := by
                dsimp [PackingEnvelope.B]
                field_simp [env.wMin_pos.ne', hwMax_pos.ne']
              rw [heq]
              exact mul_le_mul_of_nonneg_right hwlo hΔ_pos.le
            have hexp_ge : Real.exp (δ / env.B) ≤
                Real.exp (packNormWeight lp j i * (δ / env.wMax)) :=
              Real.exp_le_exp.mpr hstep_ge
            have hm1 : ((Real.exp r - 1) / ((env.d : ℝ) * env.wMax)) * Real.exp (δ / env.B) ≤
                st.u j * Real.exp (packNormWeight lp j i * (δ / env.wMax)) :=
              mul_le_mul (hlow j hA) hexp_ge (Real.exp_pos _).le (hinv.u_nonneg j)
            have hm2 : (Real.exp (δ / env.B) - 1) / ((env.d : ℝ) * env.wMax) ≤
                (Real.exp (packNormWeight lp j i * (δ / env.wMax)) - 1) /
                  ((env.d : ℝ) * env.wMax) :=
              div_le_div_of_nonneg_right (by linarith) hdw_pos.le
            have hid : ((Real.exp r - 1) / ((env.d : ℝ) * env.wMax)) * Real.exp (δ / env.B) +
                (Real.exp (δ / env.B) - 1) / ((env.d : ℝ) * env.wMax) =
                (Real.exp (r + δ / env.B) - 1) / ((env.d : ℝ) * env.wMax) := by
              rw [Real.exp_add]
              field_simp
              ring
            dsimp [st1, bn09PackStep]
            split_ifs
            linarith
        have hrec := ih (r + δ / env.B) hr1 st1 hinv1 hlow1
        dsimp [bn09PackItemLoop]
        split_ifs
        refine ⟨hrec.1, fun j => le_trans (hmono1.1 j) (hrec.2.1 j), ?_⟩
        rcases hrec.2.2 with hdone | hpow
        · exact Or.inl hdone
        · right
          intro j hA
          have harg : r + ((fuel + 1 : ℕ) : ℝ) * (δ / env.B) =
              r + δ / env.B + (fuel : ℝ) * (δ / env.B) := by
            push_cast
            ring
          rw [harg]
          exact hpow j hA

/-- Exact termination and invariant guarantee for `bn09PackItemLoop` with fuel
`bn09PackFuel lp env δ`. -/
theorem bn09PackItemLoop_terminates {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin k) {st : PackState n k} (hinv : PackInvariant lp env δ st) :
    let out := bn09PackItemLoop lp env i (δ / env.wMax) (bn09PackFuel lp env δ) st
    PackInvariant lp env δ out ∧
      (∀ j : Fin n, st.u j ≤ out.u j) ∧
      1 ≤ ∑ j : Fin n, packNormWeight lp j i * out.u j := by
  have hspec := bn09PackItemLoop_spec_shift lp env hδ i (bn09PackFuel lp env δ) 0 le_rfl st hinv
    (fun j _ => by simp [hinv.u_nonneg j])
  refine ⟨hspec.1, hspec.2.1, ?_⟩
  rcases hspec.2.2 with hdone | hpow
  · exact hdone
  · rcases env.item_active i with ⟨j₀, hA₀⟩
    have hj₀_pow := hpow j₀ hA₀
    rcases env.entry_bounds j₀ i with h0 | ⟨hwlo, _⟩
    · linarith
    · have hB_pos : 0 < env.B := lt_of_lt_of_le zero_lt_one env.one_le_B
      have hδB_pos : 0 < δ / env.B := div_pos hδ hB_pos
      have hd_pos : (0 : ℝ) < env.d := by exact_mod_cast env.d_pos
      have hwMax_pos : 0 < env.wMax := lt_of_lt_of_le env.wMin_pos env.wMin_le_wMax
      have hlog_le : Real.log (1 + (env.d : ℝ) * env.B) ≤
          ((bn09PackFuel lp env δ : ℝ)) * (δ / env.B) := by
        have hceil : (env.B / δ) * Real.log (1 + (env.d : ℝ) * env.B) ≤
            (Nat.ceil ((env.B / δ) * Real.log (1 + (env.d : ℝ) * env.B)) : ℝ) :=
          Nat.le_ceil _
        have hlt_fuel : (env.B / δ) * Real.log (1 + (env.d : ℝ) * env.B) ≤
            (bn09PackFuel lp env δ : ℝ) := by
          unfold bn09PackFuel
          push_cast
          linarith
        have hmul := mul_le_mul_of_nonneg_right hlt_fuel hδB_pos.le
        have hid : (env.B / δ) * Real.log (1 + (env.d : ℝ) * env.B) * (δ / env.B) =
            Real.log (1 + (env.d : ℝ) * env.B) := by
          field_simp [hB_pos.ne', hδ.ne']
        linarith
      have hexp_ge : 1 + (env.d : ℝ) * env.B ≤
          Real.exp (0 + (bn09PackFuel lp env δ : ℝ) * (δ / env.B)) := by
        rw [zero_add]
        have harg_pos : 0 < 1 + (env.d : ℝ) * env.B := by positivity
        calc
          1 + (env.d : ℝ) * env.B
              = Real.exp (Real.log (1 + (env.d : ℝ) * env.B)) := (Real.exp_log harg_pos).symm
          _ ≤ Real.exp ((bn09PackFuel lp env δ : ℝ) * (δ / env.B)) := Real.exp_le_exp.mpr hlog_le
      have hu_ge : 1 / env.wMin ≤
          (bn09PackItemLoop lp env i (δ / env.wMax) (bn09PackFuel lp env δ) st).u j₀ := by
        have hdw_pos : 0 < (env.d : ℝ) * env.wMax := mul_pos hd_pos hwMax_pos
        have hdiv : ((env.d : ℝ) * env.B) / ((env.d : ℝ) * env.wMax) ≤
            (Real.exp (0 + (bn09PackFuel lp env δ : ℝ) * (δ / env.B)) - 1) /
              ((env.d : ℝ) * env.wMax) :=
          div_le_div_of_nonneg_right (by linarith) hdw_pos.le
        have heq : ((env.d : ℝ) * env.B) / ((env.d : ℝ) * env.wMax) = 1 / env.wMin := by
          dsimp [PackingEnvelope.B]
          field_simp [hd_pos.ne', hwMax_pos.ne', env.wMin_pos.ne']
        linarith
      have hterm_ge : 1 ≤ packNormWeight lp j₀ i *
          (bn09PackItemLoop lp env i (δ / env.wMax) (bn09PackFuel lp env δ) st).u j₀ := by
        have h1 : env.wMin * (1 / env.wMin) ≤ packNormWeight lp j₀ i *
            (bn09PackItemLoop lp env i (δ / env.wMax) (bn09PackFuel lp env δ) st).u j₀ :=
          mul_le_mul hwlo hu_ge (div_nonneg zero_le_one env.wMin_pos.le)
            (packNormWeight_nonneg lp j₀ i)
        have h2 : env.wMin * (1 / env.wMin) = 1 := by field_simp [env.wMin_pos.ne']
        linarith
      exact le_trans hterm_ge
        (Finset.single_le_sum (fun j _ =>
          mul_nonneg (packNormWeight_nonneg lp j i) (hspec.1.u_nonneg j)) (Finset.mem_univ j₀))

/-- Prefix invariant and dual monotonicity of `bn09PackPrefix`:
for `t ≤ k`, `bn09PackPrefix lp env δ t` preserves `PackInvariant`, is monotonically non-decreasing
in `u_j` across steps, and satisfies dual constraint `i` (`1 ≤ ∑ j, w_{j,i} u_j`) for every
already-arrived item `i.1 < t`. -/
theorem bn09PackPrefix_invariant_and_monotone {n k : ℕ} (lp : PackingLP n k)
    (env : PackingEnvelope lp) {δ : ℝ} (hδ : 0 < δ) :
    ∀ t : ℕ, PackInvariant lp env δ (bn09PackPrefix lp env δ t) ∧
      (∀ s ≤ t, ∀ j : Fin n, (bn09PackPrefix lp env δ s).u j ≤
        (bn09PackPrefix lp env δ t).u j) ∧
      (∀ i : Fin k, i.1 < t →
        1 ≤ ∑ j : Fin n, packNormWeight lp j i * (bn09PackPrefix lp env δ t).u j) := by
  intro t
  induction t with
  | zero =>
      refine ⟨packInvariant_zero lp env hδ, ?_, ?_⟩
      · intro s hs j
        obtain rfl : s = 0 := Nat.le_zero.mp hs
        exact le_rfl
      · intro i hi
        omega
  | succ t ih =>
      by_cases htk : t < k
      · have hterm := bn09PackItemLoop_terminates lp env hδ ⟨t, htk⟩ ih.1
        have hprefix_eq : bn09PackPrefix lp env δ (t + 1) =
            bn09PackItemLoop lp env ⟨t, htk⟩ (δ / env.wMax) (bn09PackFuel lp env δ)
              (bn09PackPrefix lp env δ t) := by
          simp [bn09PackPrefix, htk]
        rw [hprefix_eq]
        refine ⟨hterm.1, ?_, ?_⟩
        · intro s hs j
          by_cases hst : s ≤ t
          · exact le_trans (ih.2.1 s hst j) (hterm.2.1 j)
          · have hseq : s = t + 1 := by omega
            subst hseq
            rw [hprefix_eq]
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hit | hieq
          · have hprev := ih.2.2 i hit
            refine le_trans hprev (Finset.sum_le_sum fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left (hterm.2.1 j) (packNormWeight_nonneg lp j i)
          · have hi_eq : i = ⟨t, htk⟩ := Fin.ext hieq
            subst hi_eq
            exact hterm.2.2
      · have hprefix_eq : bn09PackPrefix lp env δ (t + 1) = bn09PackPrefix lp env δ t := by
          simp [bn09PackPrefix, htk]
        rw [hprefix_eq]
        refine ⟨ih.1, ?_, ?_⟩
        · intro s hs j
          by_cases hst : s ≤ t
          · exact ih.2.1 s hst j
          · have hseq : s = t + 1 := by omega
            subst hseq
            rw [hprefix_eq]
        · intro i hi
          have hit : i.1 < t := by have := i.2; omega
          exact ih.2.2 i hit

/-- **Dual Monotonicity of `bn09PackRun` (`bn09PackRun_dual_monotone`):**
Across arrivals `0 ≤ s ≤ t ≤ k`, every scaled dual coordinate `u_j` (and hence `x_j = u_j / b_j`)
is monotonically non-decreasing. -/
theorem bn09PackRun_dual_monotone {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    {δ : ℝ} (hδ : 0 < δ) {s t : ℕ} (hst : s ≤ t) (j : Fin n) :
    (bn09PackPrefix lp env δ s).u j / lp.b j ≤ (bn09PackPrefix lp env δ t).u j / lp.b j :=
  div_le_div_of_nonneg_right
    ((bn09PackPrefix_invariant_and_monotone lp env hδ t).2.1 s hst j) (lp.b_pos j).le

/-- Dual vector `x_j = u_j / b_j` produced by `bn09PackRun`. -/
noncomputable def bn09PackDual {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (δ : ℝ) (j : Fin n) : ℝ :=
  (bn09PackRun lp env δ).u j / lp.b j

/-- Scaled feasible primal packing vector produced by `BN '09` §3:
`y_j = (z_i / c_i) / (δ + Real.log (2 * d * B))`. -/
noncomputable def bn09PackPrimal {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    (δ : ℝ) (i : Fin k) : ℝ :=
  ((bn09PackRun lp env δ).z i / lp.c i) / (δ + Real.log (2 * (env.d : ℝ) * env.B))

/-- **`BN '09` §3 Dual Feasibility (`bn09PackRun_dual_feasible`):**
The dual vector `bn09PackDual lp env δ` is feasible for the covering dual of `lp`. -/
theorem bn09PackRun_dual_feasible {n k : ℕ} (lp : PackingLP n k) (env : PackingEnvelope lp)
    {δ : ℝ} (hδ : 0 < δ) :
    IsPackingDualFeasible lp (bn09PackDual lp env δ) := by
  have hpre := bn09PackPrefix_invariant_and_monotone lp env hδ k
  refine ⟨fun j => div_nonneg (hpre.1.u_nonneg j) (lp.b_pos j).le, fun i => ?_⟩
  have h1 : 1 ≤ ∑ j : Fin n, packNormWeight lp j i * (bn09PackRun lp env δ).u j :=
    hpre.2.2 i i.2
  have hmul := mul_le_mul_of_nonneg_left h1 (lp.c_pos i).le
  have hsum_eq : lp.c i * ∑ j : Fin n, packNormWeight lp j i * (bn09PackRun lp env δ).u j =
      ∑ j : Fin n, lp.A j i * bn09PackDual lp env δ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [packNormWeight, bn09PackDual]
    field_simp [(lp.b_pos j).ne', (lp.c_pos i).ne']
  linarith

/-- **`BN '09` §3 Online Packing `O(log(d B))`-Competitive Theorem
(`bn09_online_packing_log_dB_competitive`):**
For every online packing LP `lp` with column sparsity `d ≥ 1` and coefficient aspect ratio
`B = wMax / wMin ≥ 1`, and every step parameter `δ > 0` (`κ = (Real.exp δ - 1) / δ`):
1. `bn09PackDual lp env δ` is monotonically generated and dual-feasible (`IsPackingDualFeasible`);
2. `bn09PackPrimal lp env δ` is **strictly primal packing feasible** (`IsPackingFeasible`);
3. For EVERY offline feasible packing `y_opt`,
   `packingObj lp y_opt ≤ 2 * ((Real.exp δ - 1) / δ) * (δ + Real.log (2 * d * B)) *
     packingObj lp (bn09PackPrimal lp env δ)`. -/
theorem bn09_online_packing_log_dB_competitive {n k : ℕ} (lp : PackingLP n k)
    (env : PackingEnvelope lp) {δ : ℝ} (hδ : 0 < δ) :
    IsPackingDualFeasible lp (bn09PackDual lp env δ) ∧
      IsPackingFeasible lp (bn09PackPrimal lp env δ) ∧
      ∀ y_opt : Fin k → ℝ, IsPackingFeasible lp y_opt →
        packingObj lp y_opt ≤
          2 * ((Real.exp δ - 1) / δ) * (δ + Real.log (2 * (env.d : ℝ) * env.B)) *
            packingObj lp (bn09PackPrimal lp env δ) := by
  have hdual_feas := bn09PackRun_dual_feasible lp env hδ
  have hinv := (bn09PackPrefix_invariant_and_monotone lp env hδ k).1
  change PackInvariant lp env δ (bn09PackRun lp env δ) at hinv
  have hd_ge1 : (1 : ℝ) ≤ env.d := by exact_mod_cast env.d_pos
  have hB_ge1 : (1 : ℝ) ≤ env.B := env.one_le_B
  have hdB_ge2 : (2 : ℝ) ≤ 2 * (env.d : ℝ) * env.B := by nlinarith
  have hlog_pos : 0 < Real.log (2 * (env.d : ℝ) * env.B) :=
    Real.log_pos (by linarith)
  have hscale_pos : 0 < δ + Real.log (2 * (env.d : ℝ) * env.B) := by linarith
  have hprimal_feas : IsPackingFeasible lp (bn09PackPrimal lp env δ) := by
    refine ⟨fun i => div_nonneg (div_nonneg (hinv.z_nonneg i) (lp.c_pos i).le) hscale_pos.le,
      fun j => ?_⟩
    have hexp_j := hinv.exp_inv j
    have hup_j := hinv.u_upper j
    have hd_pos : (0 : ℝ) < env.d := by linarith
    have hwMax_pos : 0 < env.wMax := lt_of_lt_of_le env.wMin_pos env.wMin_le_wMax
    have hdw_pos : 0 < (env.d : ℝ) * env.wMax := mul_pos hd_pos hwMax_pos
    have hbound1 : Real.exp (∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i) ≤
        1 + ((env.d : ℝ) * env.wMax) * ((2 * Real.exp δ - 1) / env.wMin) := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans hexp_j hup_j) hdw_pos.le
      have hdiv_mul : (env.d : ℝ) * env.wMax *
          ((Real.exp (∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i) - 1) /
            ((env.d : ℝ) * env.wMax)) =
          Real.exp (∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i) - 1 := by
        field_simp [hdw_pos.ne']
      linarith
    have hbound2 : 1 + ((env.d : ℝ) * env.wMax) * ((2 * Real.exp δ - 1) / env.wMin) ≤
        2 * (env.d : ℝ) * env.B * Real.exp δ := by
      have h1 : ((env.d : ℝ) * env.wMax) * ((2 * Real.exp δ - 1) / env.wMin) =
          (env.d : ℝ) * env.B * (2 * Real.exp δ - 1) := by
        dsimp [PackingEnvelope.B]
        field_simp [env.wMin_pos.ne']
      have h2 : (1 : ℝ) ≤ (env.d : ℝ) * env.B := by nlinarith
      linarith
    have hle_exp : Real.exp (∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i) ≤
        Real.exp (δ + Real.log (2 * (env.d : ℝ) * env.B)) := by
      rw [Real.exp_add, Real.exp_log (by linarith)]
      linarith [hbound1, hbound2]
    have hsum_le : ∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i ≤
        δ + Real.log (2 * (env.d : ℝ) * env.B) := Real.exp_le_exp.mp hle_exp
    have hLHS : ∑ i : Fin k, lp.A j i * bn09PackPrimal lp env δ i =
        lp.b j * ((∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i) /
          (δ + Real.log (2 * (env.d : ℝ) * env.B))) := by
      have hmul_sum : lp.b j * ((∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i) /
          (δ + Real.log (2 * (env.d : ℝ) * env.B))) =
          ∑ i : Fin k, lp.b j * ((packNormWeight lp j i * (bn09PackRun lp env δ).z i) /
            (δ + Real.log (2 * (env.d : ℝ) * env.B))) := by
        rw [mul_div_assoc', Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [packNormWeight, bn09PackPrimal]
      field_simp [(lp.b_pos j).ne', (lp.c_pos i).ne', hscale_pos.ne']
    rw [hLHS]
    have hdiv_le : (∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i) /
        (δ + Real.log (2 * (env.d : ℝ) * env.B)) ≤ 1 :=
      (div_le_one hscale_pos).mpr hsum_le
    calc
      lp.b j * ((∑ i : Fin k, packNormWeight lp j i * (bn09PackRun lp env δ).z i) /
          (δ + Real.log (2 * (env.d : ℝ) * env.B)))
          ≤ lp.b j * 1 := mul_le_mul_of_nonneg_left hdiv_le (lp.b_pos j).le
      _ = lp.b j := mul_one _
  refine ⟨hdual_feas, hprimal_feas, fun y_opt hy_opt => ?_⟩
  have hweak := bn09_packing_weak_duality hy_opt hdual_feas
  have hdual_eq : packingDualObj lp (bn09PackDual lp env δ) =
      ∑ j : Fin n, (bn09PackRun lp env δ).u j := by
    unfold packingDualObj bn09PackDual
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [(lp.b_pos j).ne']
  have hprimal_eq : ∑ i : Fin k, (bn09PackRun lp env δ).z i =
      (δ + Real.log (2 * (env.d : ℝ) * env.B)) *
        packingObj lp (bn09PackPrimal lp env δ) := by
    unfold packingObj bn09PackPrimal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [(lp.c_pos i).ne', hscale_pos.ne']
  have hdp := hinv.dual_le_primal
  rw [← hdual_eq, hprimal_eq] at hdp
  have hfinal := le_trans hweak hdp
  linarith

/-- **`BN '09` §3 `O(log n)` Specialization (`bn09_online_packing_log_n_specialization`):**
Fixing step size `δ = 1 / 2` (so `2 * κ ≤ 4`) and using `d ≤ n` yields an explicit
`4 * (1 / 2 + Real.log (2 * n * B))` competitive bound (and `4 * (1 / 2 + Real.log (2 * n))` when
`B = 1`). -/
theorem bn09_online_packing_log_n_specialization {n k : ℕ} (_hn : 1 ≤ n) (lp : PackingLP n k)
    (env : PackingEnvelope lp) (hd_le_n : env.d ≤ n) :
    IsPackingFeasible lp (bn09PackPrimal lp env (1 / 2)) ∧
      ∀ y_opt : Fin k → ℝ, IsPackingFeasible lp y_opt →
        packingObj lp y_opt ≤
          4 * (1 / 2 + Real.log (2 * (n : ℝ) * env.B)) *
            packingObj lp (bn09PackPrimal lp env (1 / 2)) := by
  have hmain := bn09_online_packing_log_dB_competitive lp env (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨hmain.2.1, fun y_opt hy_opt => ?_⟩
  have hopt := hmain.2.2 y_opt hy_opt
  have hk_le : 2 * ((Real.exp (1 / 2 : ℝ) - 1) / (1 / 2 : ℝ)) ≤ 4 := by
    linarith [exp_half_secant_le_two.2]
  have hd_pos : (0 : ℝ) < env.d := by exact_mod_cast env.d_pos
  have hB_pos : 0 < env.B := lt_of_lt_of_le zero_lt_one env.one_le_B
  have hdn : (env.d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
  have hlog_le : Real.log (2 * (env.d : ℝ) * env.B) ≤ Real.log (2 * (n : ℝ) * env.B) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hobj_nn : 0 ≤ packingObj lp (bn09PackPrimal lp env (1 / 2)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (lp.c_pos i).le (hmain.2.1.1 i)
  have hscale_pos : 0 ≤ 1 / 2 + Real.log (2 * (env.d : ℝ) * env.B) := by
    have hdB : (2 : ℝ) ≤ 2 * (env.d : ℝ) * env.B := by
      have : (1 : ℝ) ≤ env.d := by exact_mod_cast env.d_pos
      have : (1 : ℝ) ≤ env.B := env.one_le_B
      nlinarith
    have : 0 ≤ Real.log (2 * (env.d : ℝ) * env.B) := Real.log_nonneg (by linarith)
    linarith
  have hcoef_le :
      2 * ((Real.exp (1 / 2 : ℝ) - 1) / (1 / 2 : ℝ)) *
          (1 / 2 + Real.log (2 * (env.d : ℝ) * env.B)) ≤
        4 * (1 / 2 + Real.log (2 * (n : ℝ) * env.B)) := by
    have hκ_nn : 0 ≤ 2 * ((Real.exp (1 / 2 : ℝ) - 1) / (1 / 2 : ℝ)) := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2)
      positivity
    calc
      2 * ((Real.exp (1 / 2 : ℝ) - 1) / (1 / 2 : ℝ)) *
          (1 / 2 + Real.log (2 * (env.d : ℝ) * env.B))
          ≤ 4 * (1 / 2 + Real.log (2 * (env.d : ℝ) * env.B)) :=
            mul_le_mul_of_nonneg_right hk_le hscale_pos
      _ ≤ 4 * (1 / 2 + Real.log (2 * (n : ℝ) * env.B)) := by linarith
  exact le_trans hopt (mul_le_mul_of_nonneg_right hcoef_le hobj_nn)

/-- **Concrete Online Packing Greedy Collapse vs. `BN '09` Separation (`bn09_packing_witness`):**
On a `1`-constraint (`b = 1`), `2`-item online packing LP where item `0` arrives with unit profit
`c_0 = 1` and item `1` arrives with profit `c_1 = M` (`M ≥ 1`, `A = [[1, 1]]`):
- Naive irrevocable greedy sets `y_0 = 1, y_1 = 0` (`profit = 1`), suffering unbounded ratio
  `OPT / Greedy = M`;
- `BN '09` `bn09PackPrimal` achieves strict feasibility and bounded competitive ratio
  `≤ 4 * (1 / 2 + Real.log (2 * M))`! -/
theorem bn09_packing_witness (M : ℝ) (hM : 1 ≤ M) :
    let lp : PackingLP 1 2 := {
      b := ![1]
      b_pos := fun _ => by norm_num
      c := ![1, M]
      c_pos := fun i => by fin_cases i <;> dsimp <;> linarith
      A := ![ ![1, 1] ]
      A_nonneg := fun j i => by fin_cases j; fin_cases i <;> dsimp <;> norm_num
    }
    let yGreedy : Fin 2 → ℝ := ![1, 0]
    let yOpt : Fin 2 → ℝ := ![0, 1]
    IsPackingFeasible lp yGreedy ∧ IsPackingFeasible lp yOpt ∧
      packingObj lp yGreedy = 1 ∧ packingObj lp yOpt = M ∧
      ∃ env : PackingEnvelope lp,
        env.d = 1 ∧ env.B = M ∧
        IsPackingFeasible lp (bn09PackPrimal lp env (1 / 2)) ∧
        packingObj lp yOpt ≤
          4 * (1 / 2 + Real.log (2 * M)) * packingObj lp (bn09PackPrimal lp env (1 / 2)) := by
  intro lp yGreedy yOpt
  have hg : IsPackingFeasible lp yGreedy := by
    refine ⟨fun i => by fin_cases i <;> dsimp [yGreedy] <;> norm_num, fun j => ?_⟩
    fin_cases j
    simp [lp, yGreedy]
  have ho : IsPackingFeasible lp yOpt := by
    refine ⟨fun i => by fin_cases i <;> dsimp [yOpt] <;> norm_num, fun j => ?_⟩
    fin_cases j
    simp [lp, yOpt]
  have hpg : packingObj lp yGreedy = 1 := by simp [packingObj, lp, yGreedy]
  have hpo : packingObj lp yOpt = M := by simp [packingObj, lp, yOpt]
  let env : PackingEnvelope lp := {
    d := 1
    d_pos := le_rfl
    col_sparse := fun i => by
      fin_cases i <;> simp [lp]
    item_active := fun i => by
      fin_cases i
      · exact ⟨0, by simp [lp]⟩
      · exact ⟨0, by simp [lp]⟩
    wMin := 1 / M
    wMin_pos := div_pos zero_lt_one (by linarith)
    wMax := 1
    wMin_le_wMax := (div_le_one (by linarith)).mpr hM
    entry_bounds := fun j i => by
      right
      fin_cases j; fin_cases i
      · have hw : packNormWeight lp 0 0 = 1 := by simp [packNormWeight, lp]
        change 1 / M ≤ packNormWeight lp 0 0 ∧ packNormWeight lp 0 0 ≤ 1
        rw [hw]
        exact ⟨(div_le_one (by linarith)).mpr hM, le_rfl⟩
      · have hw : packNormWeight lp 0 1 = 1 / M := by
          simp [packNormWeight, lp]
        change 1 / M ≤ packNormWeight lp 0 1 ∧ packNormWeight lp 0 1 ≤ 1
        rw [hw]
        exact ⟨le_rfl, (div_le_one (by linarith)).mpr hM⟩
  }
  have hB_eq : env.B = M := by
    dsimp [PackingEnvelope.B, env]
    field_simp [(by linarith : (0 : ℝ) < M).ne']
  have hspec := bn09_online_packing_log_n_specialization (le_rfl : 1 ≤ 1) lp env le_rfl
  refine ⟨hg, ho, hpg, hpo, env, rfl, hB_eq, hspec.1, ?_⟩
  have hmain := hspec.2 yOpt ho
  have h2n : (2 : ℝ) * ((1 : ℕ) : ℝ) * env.B = 2 * M := by rw [hB_eq]; ring
  rwa [h2n] at hmain

/-! ## Section 3: `BN '09` §4.3 Box-Constrained `0 ≤ x_j ≤ 1` Covering via Dual-Capping -/

/-- A finite online covering LP `min ∑_j c_j x_j` subject to `∑_j A_{i,j} x_j ≥ b_i`
(`i : Fin m`, `j : Fin n`) and box upper bounds `0 ≤ x_j ≤ 1` (`BN '09` §4.3). -/
structure BoxCoveringLP (m n : ℕ) where
  -- Variable costs `c_j > 0`.
  c : Fin n → ℝ
  -- Strict positivity of costs `c_j`.
  c_pos : ∀ j : Fin n, 0 < c j
  -- Constraint demands `b_i ≥ 0`.
  b : Fin m → ℝ
  -- Nonnegativity of demands `b_i`.
  b_nonneg : ∀ i : Fin m, 0 ≤ b i
  -- Nonnegative constraint matrix `A_{i,j} ≥ 0`.
  A : Fin m → Fin n → ℝ
  -- Nonnegativity of matrix entries `A_{i,j}`.
  A_nonneg : ∀ i : Fin m, ∀ j : Fin n, 0 ≤ A i j

/-- Generalized `u`-box primal feasibility: `0 ≤ x_j ≤ u_j` and `∑_j A_{i,j} x_j ≥ b_i`.
Setting `u = fun _ => 1` recovers standard `[0, 1]^n` box feasibility. -/
def IsUBoxCoverPrimalFeasible {m n : ℕ} (lp : BoxCoveringLP m n) (u : Fin n → ℝ)
    (x : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 ≤ x j ∧ x j ≤ u j) ∧ ∀ i : Fin m, lp.b i ≤ ∑ j : Fin n, lp.A i j * x j

/-- Standard `[0, 1]^n` box-constrained covering LP feasibility (`0 ≤ x_j ≤ 1`). -/
abbrev IsBoxCoverPrimalFeasible {m n : ℕ} (lp : BoxCoveringLP m n) (x : Fin n → ℝ) : Prop :=
  IsUBoxCoverPrimalFeasible lp (fun _ => 1) x

/-- Primal covering objective `∑_j c_j x_j`. -/
def boxCoverObj {m n : ℕ} (lp : BoxCoveringLP m n) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, lp.c j * x j

/-- Dual feasibility for box-constrained covering (`BN '09` §4.3):
`y ≥ 0`, dual-cap variables `z ≥ 0`, and `∑_i A_{i,j} y_i - z_j ≤ c_j` for all `j`. -/
def IsBoxCoverDualFeasible {m n : ℕ} (lp : BoxCoveringLP m n)
    (y : Fin m → ℝ) (z : Fin n → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ y i) ∧ (∀ j : Fin n, 0 ≤ z j) ∧
    ∀ j : Fin n, ∑ i : Fin m, lp.A i j * y i - z j ≤ lp.c j

/-- Dual objective `∑_i b_i y_i - ∑_j u_j z_j` for generalized `u`-box covering. -/
def uBoxCoverDualObj {m n : ℕ} (lp : BoxCoveringLP m n) (u : Fin n → ℝ)
    (y : Fin m → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, lp.b i * y i - ∑ j : Fin n, u j * z j

/-- Standard `[0, 1]^n` box-constrained dual objective `∑_i b_i y_i - ∑_j z_j`. -/
abbrev boxCoverDualObj {m n : ℕ} (lp : BoxCoveringLP m n)
    (y : Fin m → ℝ) (z : Fin n → ℝ) : ℝ :=
  uBoxCoverDualObj lp (fun _ => 1) y z

/-- **Generalized Box-Constrained Weak LP Duality (`bn09_uBox_covering_weak_duality`):**
For any `u`-box primal feasible `x` (`0 ≤ x_j ≤ u_j`) and dual feasible `(y, z)` (`y, z ≥ 0`,
`A^T y - z ≤ c`), `∑_i b_i y_i - ∑_j u_j z_j ≤ ∑_j c_j x_j`. -/
theorem bn09_uBox_covering_weak_duality {m n : ℕ} {lp : BoxCoveringLP m n} {u : Fin n → ℝ}
    {x : Fin n → ℝ} {y : Fin m → ℝ} {z : Fin n → ℝ}
    (hx : IsUBoxCoverPrimalFeasible lp u x) (hdual : IsBoxCoverDualFeasible lp y z) :
    uBoxCoverDualObj lp u y z ≤ boxCoverObj lp x := by
  unfold uBoxCoverDualObj boxCoverObj
  have h1 : ∑ i : Fin m, lp.b i * y i ≤ ∑ i : Fin m, (∑ j : Fin n, lp.A i j * x j) * y i := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hx.2 i) (hdual.1 i)
  have hswap : ∑ i : Fin m, (∑ j : Fin n, lp.A i j * x j) * y i =
      ∑ j : Fin n, x j * ∑ i : Fin m, lp.A i j * y i := by
    calc
      ∑ i : Fin m, (∑ j : Fin n, lp.A i j * x j) * y i
          = ∑ i : Fin m, ∑ j : Fin n, lp.A i j * x j * y i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ j : Fin n, ∑ i : Fin m, lp.A i j * x j * y i := Finset.sum_comm
      _ = ∑ j : Fin n, x j * ∑ i : Fin m, lp.A i j * y i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ j : Fin n, x j * z j ≤ ∑ j : Fin n, u j * z j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hx.1 j).2 (hdual.2.1 j)
  have h3 : ∑ j : Fin n, x j * (∑ i : Fin m, lp.A i j * y i - z j) ≤
      ∑ j : Fin n, x j * lp.c j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdual.2.2 j) (hx.1 j).1
  have hsub : ∑ j : Fin n, x j * (∑ i : Fin m, lp.A i j * y i - z j) =
      ∑ j : Fin n, x j * ∑ i : Fin m, lp.A i j * y i - ∑ j : Fin n, x j * z j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcomm : ∑ j : Fin n, x j * lp.c j = ∑ j : Fin n, lp.c j * x j :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  linarith

/-- Standard `[0, 1]^n` Box-Constrained Weak LP Duality (`bn09_box_covering_weak_duality`):
`∑_i b_i y_i - ∑_j z_j ≤ ∑_j c_j x_j`. -/
theorem bn09_box_covering_weak_duality {m n : ℕ} {lp : BoxCoveringLP m n}
    {x : Fin n → ℝ} {y : Fin m → ℝ} {z : Fin n → ℝ}
    (hx : IsBoxCoverPrimalFeasible lp x) (hdual : IsBoxCoverDualFeasible lp y z) :
    boxCoverDualObj lp y z ≤ boxCoverObj lp x :=
  bn09_uBox_covering_weak_duality hx hdual

/-- Unconstrained covering LP feasibility (`0 ≤ x_j`, without the upper bound `x_j ≤ 1`). -/
def IsUnconstrainedCoverFeasible {m n : ℕ} (lp : BoxCoveringLP m n) (x : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 ≤ x j) ∧ ∀ i : Fin m, lp.b i ≤ ∑ j : Fin n, lp.A i j * x j

/-- Unconstrained covering dual feasibility (`y ≥ 0`, `A^T y ≤ c`, no `z_j` cap multiplier). -/
def IsUnconstrainedCoverDualFeasible {m n : ℕ} (lp : BoxCoveringLP m n) (y : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ y i) ∧ ∀ j : Fin n, ∑ i : Fin m, lp.A i j * y i ≤ lp.c j

/-- Unconstrained weak duality (`∑ b_i y_i ≤ ∑ c_j x_j`). -/
theorem bn09_unconstrained_weak_duality {m n : ℕ} {lp : BoxCoveringLP m n}
    {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : IsUnconstrainedCoverFeasible lp x) (hy : IsUnconstrainedCoverDualFeasible lp y) :
    ∑ i : Fin m, lp.b i * y i ≤ boxCoverObj lp x := by
  have hx' : IsUBoxCoverPrimalFeasible lp x x := ⟨fun j => ⟨hx.1 j, le_rfl⟩, hx.2⟩
  have hy' : IsBoxCoverDualFeasible lp y (fun _ => 0) :=
    ⟨hy.1, fun _ => le_rfl, fun j => by simpa using hy.2 j⟩
  have hw := bn09_uBox_covering_weak_duality hx' hy'
  simpa [uBoxCoverDualObj] using hw

/-- Phase cap `u_j = min 1 (M / c_j)` for a guessed cost budget `M > 0`.
Any box-feasible solution `x*` of cost `≤ M` automatically satisfies `0 ≤ x*_j ≤ u_j`. -/
noncomputable def phaseCap {m n : ℕ} (lp : BoxCoveringLP m n) (M : ℝ) (j : Fin n) : ℝ :=
  min 1 (M / lp.c j)

/-- Any box-feasible `x*` with `boxCoverObj lp x* ≤ M` satisfies `IsUBoxCoverPrimalFeasible`
with cap `phaseCap lp M`. -/
theorem boxFeasible_le_phaseCap {m n : ℕ} {lp : BoxCoveringLP m n} {M : ℝ}
    {x : Fin n → ℝ} (hx : IsBoxCoverPrimalFeasible lp x) (hcost : boxCoverObj lp x ≤ M) :
    IsUBoxCoverPrimalFeasible lp (phaseCap lp M) x := by
  refine ⟨fun j => ⟨(hx.1 j).1, le_min (hx.1 j).2 ?_⟩, hx.2⟩
  have hsingle : lp.c j * x j ≤ boxCoverObj lp x :=
    Finset.single_le_sum (fun r _ => mul_nonneg (lp.c_pos r).le (hx.1 r).1) (Finset.mem_univ j)
  exact (le_div_iff₀ (lp.c_pos j)).mpr (by linarith)

/-- Internal state `(x, y, z)` of the `BN '09` §4.3 dual-capping online box-covering phase. -/
structure BoxState (m n : ℕ) where
  -- Current primal variables `x_j ∈ [0, u_j]`.
  x : Fin n → ℝ
  -- Current dual constraint variables `y_i ≥ 0`.
  y : Fin m → ℝ
  -- Current dual-capping variables `z_j ≥ 0` offsetting saturated `x_j = u_j`.
  z : Fin n → ℝ

/-- Initial state for `BN '09` §4.3 phase with budget guess `M > 0` (`n ≥ 1`):
`x_j^{(0)} = min (phaseCap lp M j) (M / (2 * n * c_j))` and `y = 0, z = 0`. -/
noncomputable def BoxState.init {m n : ℕ} (lp : BoxCoveringLP m n) (M : ℝ) : BoxState m n where
  x j := min (phaseCap lp M j) (M / (2 * (n : ℝ) * lp.c j))
  y _ := 0
  z _ := 0

/-- Residual demand `b'_i = b_i - ∑_{j ∈ Sat} A_{i,j} u_j` after subtracting already-saturated
variables (`x_j = phaseCap lp M j`). -/
noncomputable def residualDemand {m n : ℕ} (lp : BoxCoveringLP m n) (M : ℝ)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  lp.b i - ∑ j : Fin n, if x j = phaseCap lp M j then lp.A i j * phaseCap lp M j else 0

/-- Uncovered contribution `∑_{j ∉ Sat} A_{i,j} x_j` from unsaturated variables. -/
noncomputable def unsatCover {m n : ℕ} (lp : BoxCoveringLP m n) (M : ℝ)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, if x j = phaseCap lp M j then 0 else lp.A i j * x j

/-- Total cover `∑_j A_{i,j} x_j` splits cleanly into `Sat` (`b_i - residualDemand`) plus
`unsatCover`. -/
theorem cover_eq_sat_add_unsat {m n : ℕ} (lp : BoxCoveringLP m n) (M : ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    (∑ j : Fin n, if x j = phaseCap lp M j then lp.A i j * x j else 0) +
      unsatCover lp M x i = ∑ j : Fin n, lp.A i j * x j := by
  unfold unsatCover
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- Single dual-capping update step (`bn09BoxStep`) for constraint `i` with step size `Δ > 0`:
- `y_i` increases by `Δ`;
- for saturated variables (`x_j = u_j`), `x_j` stays frozen at `u_j` while `z_j` increases by
  `A_{i,j} Δ` (exact dual-capping);
- for unsaturated variables (`x_j < u_j`), `x_j` grows multiplicatively clamped at `u_j`. -/
noncomputable def bn09BoxStep {m n : ℕ} (lp : BoxCoveringLP m n) (M : ℝ)
    (i : Fin m) (Δ : ℝ) (st : BoxState m n) : BoxState m n where
  x j := if st.x j = phaseCap lp M j then st.x j
    else min (phaseCap lp M j) (st.x j * Real.exp (lp.A i j * Δ / lp.c j))
  y i' := if i' = i then st.y i' + Δ else st.y i'
  z j := if st.x j = phaseCap lp M j then st.z j + lp.A i j * Δ else st.z j

/-- Bounded-fuel online loop for constraint `i` in `BN '09` §4.3: halts once
`residualDemand lp M st.x i ≤ unsatCover lp M st.x i`. -/
noncomputable def bn09BoxConstraintLoop {m n : ℕ} (lp : BoxCoveringLP m n) (M : ℝ)
    (i : Fin m) (Δ : ℝ) : ℕ → BoxState m n → BoxState m n
  | 0, st => st
  | fuel + 1, st =>
      if residualDemand lp M st.x i ≤ unsatCover lp M st.x i then st
      else bn09BoxConstraintLoop lp M i Δ fuel (bn09BoxStep lp M i Δ st)

/-- Per-constraint step size `Δ_i`: `δ / max_j (A_{i,j} / c_j)` when constraint `i` is
non-zero, or `1` otherwise. -/
noncomputable def bn09BoxStepSize {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    (δ : ℝ) (i : Fin m) : ℝ :=
  let maxR := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => lp.A i j / lp.c j)
  if 0 < maxR then δ / maxR else 1

/-- Positive step bound `Δ_i > 0` and uniform coordinate bound `A_{i,j} * Δ_i / c_j ≤ δ`. -/
theorem bn09BoxStepSize_spec {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin m) :
    0 < bn09BoxStepSize hn lp δ i ∧
      ∀ j : Fin n, lp.A i j * bn09BoxStepSize hn lp δ i / lp.c j ≤ δ := by
  unfold bn09BoxStepSize
  dsimp only
  set maxR := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => lp.A i j / lp.c j)
  split_ifs with hmax
  · refine ⟨div_pos hδ hmax, fun j => ?_⟩
    have hj_le : lp.A i j / lp.c j ≤ maxR := Finset.le_sup' (fun r => lp.A i r / lp.c r)
      (Finset.mem_univ j)
    have heq : lp.A i j * (δ / maxR) / lp.c j = (lp.A i j / lp.c j) * (δ / maxR) := by ring
    rw [heq]
    calc
      (lp.A i j / lp.c j) * (δ / maxR) ≤ maxR * (δ / maxR) :=
        mul_le_mul_of_nonneg_right hj_le (div_nonneg hδ.le hmax.le)
      _ = δ := by field_simp [hmax.ne']
  · refine ⟨one_pos, fun j => ?_⟩
    have hle0 : lp.A i j / lp.c j ≤ 0 := by
      have hj_le : lp.A i j / lp.c j ≤ maxR := Finset.le_sup' (fun r => lp.A i r / lp.c r)
        (Finset.mem_univ j)
      exact le_trans hj_le (not_lt.mp hmax)
    have hA0 : lp.A i j = 0 := by
      have hnn : 0 ≤ lp.A i j / lp.c j := div_nonneg (lp.A_nonneg i j) (lp.c_pos j).le
      have hdiv0 : lp.A i j / lp.c j = 0 := le_antisymm hle0 hnn
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (lp.c_pos j).ne'
    simp [hA0, hδ.le]

/-- Sufficient per-constraint fuel guaranteeing termination of `bn09BoxConstraintLoop`
whenever `M ≥ OPT_box`. -/
noncomputable def bn09BoxFuel {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    (δ : ℝ) (i : Fin m) : ℕ :=
  let Δ := bn09BoxStepSize hn lp δ i
  let minPosR := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun j : Fin n => if 0 < lp.A i j then lp.A i j / lp.c j else 1)
  Nat.ceil (Real.log (2 * (n : ℝ) + 1) / (minPosR * Δ)) + 1

/-- Complete `BN '09` §4.3 online dual-capping prefix across constraints `0, ..., t - 1`. -/
noncomputable def bn09BoxPrefix {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    (M δ : ℝ) : ℕ → BoxState m n
  | 0 => BoxState.init lp M
  | t + 1 =>
      let prev := bn09BoxPrefix hn lp M δ t
      if h : t < m then
        let i : Fin m := ⟨t, h⟩
        bn09BoxConstraintLoop lp M i (bn09BoxStepSize hn lp δ i) (bn09BoxFuel hn lp δ i) prev
      else prev

/-- Full `BN '09` §4.3 online dual-capping phase run across all `m` constraints. -/
noncomputable def bn09BoxPhaseRun {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    (M δ : ℝ) : BoxState m n :=
  bn09BoxPrefix hn lp M δ m

/-- Core invariants for the `BN '09` §4.3 dual-capping phase:
1. `0 < x_j ≤ u_j` (and `x_j` starts at `x_j^{(0)} > 0`),
2. Before hitting `u_j`, `x_j = x_j^{(0)} * exp ((∑_i A_{i,j} y_i - z_j) / c_j)` exactly,
3. Dual-capping slack bound: `∑_i A_{i,j} y_i - z_j ≤ (δ + Real.log (2 * n)) * c_j` for ALL `j`,
4. Primal cost increment bounded by `κ` times dual objective increment (`ΔP ≤ κ ΔD`). -/
structure BoxPhaseInvariant {m n : ℕ} (lp : BoxCoveringLP m n) (M δ : ℝ)
    (st : BoxState m n) : Prop where
  -- Nonnegativity of `y_i`.
  y_nonneg : ∀ i : Fin m, 0 ≤ st.y i
  -- Nonnegativity of `z_j`.
  z_nonneg : ∀ j : Fin n, 0 ≤ st.z j
  -- Lower and upper box invariants `x_j^{(0)} ≤ x_j ≤ phaseCap lp M j`.
  x_bounds : ∀ j : Fin n,
    (BoxState.init lp M).x j ≤ st.x j ∧ st.x j ≤ phaseCap lp M j
  -- Pre-saturation exponential identity when `x_j < phaseCap lp M j`.
  pre_sat_exp : ∀ j : Fin n, st.x j < phaseCap lp M j →
    st.x j = (BoxState.init lp M).x j *
      Real.exp ((∑ i : Fin m, lp.A i j * st.y i - st.z j) / lp.c j)
  -- Universal dual-capping upper bound `A^T y - z ≤ (δ + log(2 n)) * c`.
  dual_cap_bound : ∀ j : Fin n,
    ∑ i : Fin m, lp.A i j * st.y i - st.z j ≤ (δ + Real.log (2 * (n : ℝ))) * lp.c j
  -- Dual objective nonnegativity and primal-dual step potential `P - P_0 ≤ κ * D_u`.
  primal_le_dual :
    0 ≤ uBoxCoverDualObj lp (phaseCap lp M) st.y st.z ∧
    boxCoverObj lp st.x - boxCoverObj lp (BoxState.init lp M).x ≤
      ((Real.exp δ - 1) / δ) * uBoxCoverDualObj lp (phaseCap lp M) st.y st.z

/-- The initial state `BoxState.init lp M` satisfies `BoxPhaseInvariant` whenever `n ≥ 1`,
`0 < M`, and `0 < δ`. -/
theorem boxPhaseInvariant_init {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    {M δ : ℝ} (_hM : 0 < M) (hδ : 0 < δ) :
    BoxPhaseInvariant lp M δ (BoxState.init lp M) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun j => ⟨le_rfl, min_le_left _ _⟩,
    fun j _ => by simp [BoxState.init], fun j => ?_,
    ⟨by simp [uBoxCoverDualObj, BoxState.init], by simp [uBoxCoverDualObj, BoxState.init]⟩⟩
  simp only [BoxState.init, mul_zero, Finset.sum_const_zero, sub_zero]
  exact mul_nonneg (by linarith) (lp.c_pos j).le

/-- Single dual-capping step `bn09BoxStep` preserves `BoxPhaseInvariant` whenever
`unsatCover < residualDemand` and `∀ j, A_{i,j} * Δ / c_j ≤ δ`. -/
theorem bn09BoxStep_preserves_invariant {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (i : Fin m) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ j : Fin n, lp.A i j * Δ / lp.c j ≤ δ) {st : BoxState m n}
    (hinv : BoxPhaseInvariant lp M δ st)
    (huncov : unsatCover lp M st.x i < residualDemand lp M st.x i) :
    BoxPhaseInvariant lp M δ (bn09BoxStep lp M i Δ st) := by
  let st' := bn09BoxStep lp M i Δ st
  have hy_nn : ∀ r, 0 ≤ st'.y r := fun r => by
    dsimp [st', bn09BoxStep]
    split_ifs <;> linarith [hinv.y_nonneg r]
  have hz_nn : ∀ j, 0 ≤ st'.z j := fun j => by
    dsimp [st', bn09BoxStep]
    split_ifs
    · exact add_nonneg (hinv.z_nonneg j) (mul_nonneg (lp.A_nonneg i j) hΔ.le)
    · exact hinv.z_nonneg j
  have hinit_pos : ∀ j : Fin n, 0 < (BoxState.init lp M).x j := fun j => by
    dsimp [BoxState.init, phaseCap]
    have hcp : 0 < lp.c j := lp.c_pos j
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact lt_min (lt_min one_pos (div_pos hM hcp)) (div_pos hM (by positivity))
  have hx_bnd : ∀ j : Fin n, (BoxState.init lp M).x j ≤ st'.x j ∧ st'.x j ≤ phaseCap lp M j := by
    intro j
    dsimp [st', bn09BoxStep]
    split_ifs with hsat
    · exact hinv.x_bounds j
    · have hexp_ge : 1 ≤ Real.exp (lp.A i j * Δ / lp.c j) :=
        Real.one_le_exp (div_nonneg (mul_nonneg (lp.A_nonneg i j) hΔ.le) (lp.c_pos j).le)
      have hx0 : (BoxState.init lp M).x j ≤ st.x j := (hinv.x_bounds j).1
      have hxm : st.x j ≤ st.x j * Real.exp (lp.A i j * Δ / lp.c j) :=
        le_mul_of_one_le_right (le_trans (hinit_pos j).le hx0) hexp_ge
      exact ⟨le_min (le_trans hx0 (hinv.x_bounds j).2) (le_trans hx0 hxm), min_le_left _ _⟩
  have hslack_eq : ∀ j : Fin n,
      ∑ r : Fin m, lp.A r j * st'.y r - st'.z j =
        (∑ r : Fin m, lp.A r j * st.y r - st.z j) +
          if st.x j = phaseCap lp M j then 0 else lp.A i j * Δ := by
    intro j
    have hsum_y : ∑ r : Fin m, lp.A r j * st'.y r =
        (∑ r : Fin m, lp.A r j * st.y r) + lp.A i j * Δ := by
      have ht : ∀ r : Fin m,
          lp.A r j * st'.y r = lp.A r j * st.y r + (if r = i then lp.A i j * Δ else 0) := by
        intro r
        dsimp [st', bn09BoxStep]
        split_ifs with hr
        · subst hr; ring
        · ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsum_y]
    dsimp [st', bn09BoxStep]
    split_ifs <;> ring
  have hpre_sat : ∀ j : Fin n, st'.x j < phaseCap lp M j →
      st'.x j = (BoxState.init lp M).x j *
        Real.exp ((∑ r : Fin m, lp.A r j * st'.y r - st'.z j) / lp.c j) := by
    intro j hlt
    have hnsat : st.x j ≠ phaseCap lp M j := by
      intro heq
      have heq' : st'.x j = st.x j := by simp [st', bn09BoxStep, heq]
      linarith
    have hst_lt : st.x j < phaseCap lp M j :=
      lt_of_le_of_ne (hinv.x_bounds j).2 hnsat
    have hmin_lt : min (phaseCap lp M j) (st.x j * Real.exp (lp.A i j * Δ / lp.c j)) <
        phaseCap lp M j := by
      simpa [st', bn09BoxStep, hnsat] using hlt
    have hprod_lt : st.x j * Real.exp (lp.A i j * Δ / lp.c j) < phaseCap lp M j := by
      by_contra hge
      push Not at hge
      rw [min_eq_left hge] at hmin_lt
      exact lt_irrefl _ hmin_lt
    have hst'_eq : st'.x j = st.x j * Real.exp (lp.A i j * Δ / lp.c j) := by
      simp [st', bn09BoxStep, hnsat, min_eq_right hprod_lt.le]
    rw [hst'_eq, hinv.pre_sat_exp j hst_lt, hslack_eq j]
    simp [hnsat, add_div, Real.exp_add]
    ring
  have hdual_cap : ∀ j : Fin n,
      ∑ r : Fin m, lp.A r j * st'.y r - st'.z j ≤ (δ + Real.log (2 * (n : ℝ))) * lp.c j := by
    intro j
    rw [hslack_eq j]
    split_ifs with hsat
    · rw [add_zero]
      exact hinv.dual_cap_bound j
    · have hst_lt : st.x j < phaseCap lp M j := lt_of_le_of_ne (hinv.x_bounds j).2 hsat
      have hpre := hinv.pre_sat_exp j hst_lt
      have hexp_lt : Real.exp ((∑ r : Fin m, lp.A r j * st.y r - st.z j) / lp.c j) <
          phaseCap lp M j / (BoxState.init lp M).x j := by
        rw [lt_div_iff₀ (hinit_pos j)]
        linarith
      have hcap_ratio : phaseCap lp M j / (BoxState.init lp M).x j ≤ 2 * (n : ℝ) := by
        have hinit_le_cap : (BoxState.init lp M).x j ≤ phaseCap lp M j :=
          (hinv.x_bounds j).1.trans (hinv.x_bounds j).2
        by_cases hcap_eq : phaseCap lp M j ≤ M / (2 * (n : ℝ) * lp.c j)
        · have heq_init : (BoxState.init lp M).x j = phaseCap lp M j := min_eq_left hcap_eq
          rw [heq_init, div_self (lt_of_lt_of_le (hinit_pos j) hinit_le_cap).ne']
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        · push Not at hcap_eq
          have heq_init : (BoxState.init lp M).x j = M / (2 * (n : ℝ) * lp.c j) :=
            min_eq_right hcap_eq.le
          have hcap_le_M : phaseCap lp M j ≤ M / lp.c j := min_le_right _ _
          rw [heq_init]
          have hpos_den : 0 < M / (2 * (n : ℝ) * lp.c j) := by
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            exact div_pos hM (mul_pos (mul_pos two_pos hn_pos) (lp.c_pos j))
          calc
            phaseCap lp M j / (M / (2 * (n : ℝ) * lp.c j))
                ≤ (M / lp.c j) / (M / (2 * (n : ℝ) * lp.c j)) :=
                  div_le_div_of_nonneg_right hcap_le_M hpos_den.le
            _ = 2 * (n : ℝ) := by
                  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
                  field_simp [hM.ne', (lp.c_pos j).ne', hn_pos.ne']
      have hdiv_lt : (∑ r : Fin m, lp.A r j * st.y r - st.z j) / lp.c j < Real.log (2 * (n : ℝ)) := by
        have h1 : Real.exp ((∑ r : Fin m, lp.A r j * st.y r - st.z j) / lp.c j) < 2 * (n : ℝ) :=
          lt_of_lt_of_le hexp_lt hcap_ratio
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        calc
          (∑ r : Fin m, lp.A r j * st.y r - st.z j) / lp.c j
              = Real.log (Real.exp ((∑ r : Fin m, lp.A r j * st.y r - st.z j) / lp.c j)) :=
                (Real.log_exp _).symm
          _ < Real.log (2 * (n : ℝ)) := Real.log_lt_log (Real.exp_pos _) h1
      have hprev_lt : ∑ r : Fin m, lp.A r j * st.y r - st.z j <
          Real.log (2 * (n : ℝ)) * lp.c j := (div_lt_iff₀ (lp.c_pos j)).mp hdiv_lt
      have hA_le : lp.A i j * Δ ≤ δ * lp.c j := (div_le_iff₀ (lp.c_pos j)).mp (hstep j)
      linarith
  have hprimal_dual :
      0 ≤ uBoxCoverDualObj lp (phaseCap lp M) st'.y st'.z ∧
      boxCoverObj lp st'.x - boxCoverObj lp (BoxState.init lp M).x ≤
        ((Real.exp δ - 1) / δ) * uBoxCoverDualObj lp (phaseCap lp M) st'.y st'.z := by
    have hdual_diff : uBoxCoverDualObj lp (phaseCap lp M) st'.y st'.z -
        uBoxCoverDualObj lp (phaseCap lp M) st.y st.z =
        residualDemand lp M st.x i * Δ := by
      unfold uBoxCoverDualObj residualDemand
      have hsy : ∑ r : Fin m, lp.b r * st'.y r - ∑ r : Fin m, lp.b r * st.y r = lp.b i * Δ := by
        rw [← Finset.sum_sub_distrib]
        have ht : ∀ r : Fin m, lp.b r * st'.y r - lp.b r * st.y r =
            if r = i then lp.b i * Δ else 0 := by
          intro r; dsimp [st', bn09BoxStep]; split_ifs with hr
          · subst hr; ring
          · ring
        simp_rw [ht, Finset.sum_ite_eq']
        simp
      have hsz : ∑ j : Fin n, phaseCap lp M j * st'.z j -
          ∑ j : Fin n, phaseCap lp M j * st.z j =
          (∑ j : Fin n, if st.x j = phaseCap lp M j then lp.A i j * phaseCap lp M j else 0) * Δ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [st', bn09BoxStep]
        split_ifs <;> ring
      have hdist : (lp.b i - ∑ j : Fin n,
          if st.x j = phaseCap lp M j then lp.A i j * phaseCap lp M j else 0) * Δ =
          lp.b i * Δ - (∑ j : Fin n,
            if st.x j = phaseCap lp M j then lp.A i j * phaseCap lp M j else 0) * Δ := by
        ring
      linarith
    have hunsat_nn : 0 ≤ unsatCover lp M st.x i := by
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (lp.A_nonneg i j) (le_trans (hinit_pos j).le (hinv.x_bounds j).1)
    have hres_pos : 0 < residualDemand lp M st.x i := lt_of_le_of_lt hunsat_nn huncov
    have hD'_nn : 0 ≤ uBoxCoverDualObj lp (phaseCap lp M) st'.y st'.z := by
      have h1 := hinv.primal_le_dual.1
      nlinarith
    have hP_diff : boxCoverObj lp st'.x - boxCoverObj lp st.x ≤
        ((Real.exp δ - 1) / δ) * (residualDemand lp M st.x i * Δ) := by
      unfold boxCoverObj
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin n, lp.c j * st'.x j - lp.c j * st.x j ≤
          ((Real.exp δ - 1) / δ) * Δ *
            (if st.x j = phaseCap lp M j then 0 else lp.A i j * st.x j) := by
        intro j
        dsimp [st', bn09BoxStep]
        split_ifs with hsat
        · simp
        · have hz0 : 0 ≤ lp.A i j * Δ / lp.c j :=
            div_nonneg (mul_nonneg (lp.A_nonneg i j) hΔ.le) (lp.c_pos j).le
          have hsec := exp_sub_one_le_kappa_mul hδ hz0 (hstep j)
          have hx_nn : 0 ≤ st.x j := le_trans (hinit_pos j).le (hinv.x_bounds j).1
          have hmin_le : min (phaseCap lp M j) (st.x j * Real.exp (lp.A i j * Δ / lp.c j)) ≤
              st.x j * Real.exp (lp.A i j * Δ / lp.c j) := min_le_right _ _
          calc
            lp.c j * min (phaseCap lp M j) (st.x j * Real.exp (lp.A i j * Δ / lp.c j)) -
                lp.c j * st.x j
                ≤ lp.c j * (st.x j * Real.exp (lp.A i j * Δ / lp.c j)) - lp.c j * st.x j := by
                  linarith [mul_le_mul_of_nonneg_left hmin_le (lp.c_pos j).le]
            _ = lp.c j * st.x j * (Real.exp (lp.A i j * Δ / lp.c j) - 1) := by ring
            _ ≤ lp.c j * st.x j * (((Real.exp δ - 1) / δ) * (lp.A i j * Δ / lp.c j)) :=
                  mul_le_mul_of_nonneg_left hsec (mul_nonneg (lp.c_pos j).le hx_nn)
            _ = ((Real.exp δ - 1) / δ) * Δ * (lp.A i j * st.x j) := by
                  field_simp [(lp.c_pos j).ne']
      have hsum_P : ∑ j : Fin n, (lp.c j * st'.x j - lp.c j * st.x j) ≤
          ∑ j : Fin n, ((Real.exp δ - 1) / δ) * Δ *
            (if st.x j = phaseCap lp M j then 0 else lp.A i j * st.x j) :=
        Finset.sum_le_sum fun j _ => hterm j
      rw [← Finset.mul_sum] at hsum_P
      have hκΔ_nn : 0 ≤ ((Real.exp δ - 1) / δ) * Δ :=
        mul_nonneg (div_nonneg (by linarith [Real.one_le_exp hδ.le]) hδ.le) hΔ.le
      calc
        ∑ j : Fin n, (lp.c j * st'.x j - lp.c j * st.x j)
            ≤ ((Real.exp δ - 1) / δ) * Δ * unsatCover lp M st.x i := by
              unfold unsatCover
              exact hsum_P
        _ ≤ ((Real.exp δ - 1) / δ) * Δ * residualDemand lp M st.x i :=
            mul_le_mul_of_nonneg_left huncov.le hκΔ_nn
        _ = ((Real.exp δ - 1) / δ) * (residualDemand lp M st.x i * Δ) := by ring
    refine ⟨hD'_nn, ?_⟩
    have hprev := hinv.primal_le_dual.2
    have hdual_scaled_step : ((Real.exp δ - 1) / δ) * uBoxCoverDualObj lp (phaseCap lp M) st'.y st'.z =
        ((Real.exp δ - 1) / δ) * uBoxCoverDualObj lp (phaseCap lp M) st.y st.z +
          ((Real.exp δ - 1) / δ) * (residualDemand lp M st.x i * Δ) := by
      rw [← mul_add, show uBoxCoverDualObj lp (phaseCap lp M) st.y st.z +
        residualDemand lp M st.x i * Δ = uBoxCoverDualObj lp (phaseCap lp M) st'.y st'.z by linarith]
    linarith
  exact ⟨hy_nn, hz_nn, hx_bnd, hpre_sat, hdual_cap, hprimal_dual⟩

/-- Exact termination and invariant guarantee for `bn09BoxConstraintLoop` whenever a feasible
`x*` of cost `≤ M` exists. -/
theorem bn09BoxConstraintLoop_terminates {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (i : Fin m)
    {x_opt : Fin n → ℝ} (hx_opt : IsBoxCoverPrimalFeasible lp x_opt) (hopt_M : boxCoverObj lp x_opt ≤ M)
    {st : BoxState m n} (hinv : BoxPhaseInvariant lp M δ st) :
    let out := bn09BoxConstraintLoop lp M i (bn09BoxStepSize hn lp δ i) (bn09BoxFuel hn lp δ i) st
    BoxPhaseInvariant lp M δ out ∧
      (∀ j : Fin n, st.x j ≤ out.x j) ∧
      lp.b i ≤ ∑ j : Fin n, lp.A i j * out.x j := by
  have hx_u : IsUBoxCoverPrimalFeasible lp (phaseCap lp M) x_opt :=
    boxFeasible_le_phaseCap hx_opt hopt_M
  let Δ := bn09BoxStepSize hn lp δ i
  have hΔ_spec := bn09BoxStepSize_spec hn lp hδ i
  have hΔ_pos : 0 < Δ := hΔ_spec.1
  let minPosR := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun j : Fin n => if 0 < lp.A i j then lp.A i j / lp.c j else 1)
  have hminR_pos : 0 < minPosR := by
    refine (Finset.lt_inf'_iff ⟨⟨0, hn⟩, Finset.mem_univ _⟩).mpr fun j _ => ?_
    split_ifs with hA
    · exact div_pos hA (lp.c_pos j)
    · exact one_pos
  have hminR_le : ∀ j : Fin n, 0 < lp.A i j → minPosR ≤ lp.A i j / lp.c j := by
    intro j hA
    have h := Finset.inf'_le (fun r : Fin n => if 0 < lp.A i r then lp.A i r / lp.c r else 1)
      (Finset.mem_univ j)
    simpa [hA] using h
  have hloop_gen : ∀ (fuel t₀ : ℕ) (s : BoxState m n),
      BoxPhaseInvariant lp M δ s →
      (∀ j : Fin n, 0 < lp.A i j →
        s.x j = phaseCap lp M j ∨
        (BoxState.init lp M).x j * Real.exp ((t₀ : ℝ) * (minPosR * Δ)) ≤ s.x j) →
      let out := bn09BoxConstraintLoop lp M i Δ fuel s
      BoxPhaseInvariant lp M δ out ∧
        (∀ j : Fin n, s.x j ≤ out.x j) ∧
        (residualDemand lp M out.x i ≤ unsatCover lp M out.x i ∨
          ∀ j : Fin n, 0 < lp.A i j →
            out.x j = phaseCap lp M j ∨
            (BoxState.init lp M).x j *
              Real.exp (((t₀ + fuel : ℕ) : ℝ) * (minPosR * Δ)) ≤ out.x j) := by
    intro fuel
    induction fuel with
    | zero =>
        intro t₀ s hs hlow
        simp only [bn09BoxConstraintLoop, Nat.add_zero]
        exact ⟨hs, fun _ => le_rfl, Or.inr hlow⟩
    | succ fuel ih =>
        intro t₀ s hs hlow
        by_cases hcov : residualDemand lp M s.x i ≤ unsatCover lp M s.x i
        · dsimp [bn09BoxConstraintLoop]
          split_ifs
          exact ⟨hs, fun _ => le_rfl, Or.inl hcov⟩
        · have hlt : unsatCover lp M s.x i < residualDemand lp M s.x i := not_le.mp hcov
          let s1 := bn09BoxStep lp M i Δ s
          have hs1 := bn09BoxStep_preserves_invariant hn lp hM hδ i hΔ_pos hΔ_spec.2 hs hlt
          have hmono1 : ∀ j : Fin n, s.x j ≤ s1.x j := fun j => by
            dsimp [s1, bn09BoxStep]
            split_ifs with hsat
            · exact le_rfl
            · have hexp1 : 1 ≤ Real.exp (lp.A i j * Δ / lp.c j) :=
                Real.one_le_exp (div_nonneg (mul_nonneg (lp.A_nonneg i j) hΔ_pos.le) (lp.c_pos j).le)
              have hx_nn : 0 ≤ s.x j := by
                have hinit0 : 0 ≤ (BoxState.init lp M).x j := by
                  dsimp [BoxState.init, phaseCap]
                  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                  exact le_min (le_min zero_le_one (div_nonneg hM.le (lp.c_pos j).le))
                    (div_nonneg hM.le (mul_nonneg (mul_nonneg zero_le_two hn_pos.le) (lp.c_pos j).le))
                exact le_trans hinit0 (hs.x_bounds j).1
              exact le_min (hs.x_bounds j).2 (le_mul_of_one_le_right hx_nn hexp1)
          have hlow1 : ∀ j : Fin n, 0 < lp.A i j →
              s1.x j = phaseCap lp M j ∨
              (BoxState.init lp M).x j * Real.exp (((t₀ + 1 : ℕ) : ℝ) * (minPosR * Δ)) ≤ s1.x j := by
            intro j hA
            rcases hlow j hA with hsat | hpow
            · left
              dsimp [s1, bn09BoxStep]
              split_ifs
              exact hsat
            · by_cases hsat' : s.x j = phaseCap lp M j
              · left
                dsimp [s1, bn09BoxStep]
                split_ifs
                exact hsat'
              · dsimp [s1, bn09BoxStep]
                split_ifs
                rcases le_or_gt (phaseCap lp M j)
                    (s.x j * Real.exp (lp.A i j * Δ / lp.c j)) with hcap | hlt_cap
                · left; exact min_eq_left hcap
                · right
                  rw [min_eq_right hlt_cap.le]
                  have hstep_ge : minPosR * Δ ≤ lp.A i j * Δ / lp.c j := by
                    have h1 := mul_le_mul_of_nonneg_right (hminR_le j hA) hΔ_pos.le
                    linarith [show lp.A i j / lp.c j * Δ = lp.A i j * Δ / lp.c j by ring]
                  have hexp_ge : Real.exp (minPosR * Δ) ≤ Real.exp (lp.A i j * Δ / lp.c j) :=
                    Real.exp_le_exp.mpr hstep_ge
                  have hmul : (BoxState.init lp M).x j * Real.exp ((t₀ : ℝ) * (minPosR * Δ)) *
                      Real.exp (minPosR * Δ) ≤ s.x j * Real.exp (lp.A i j * Δ / lp.c j) :=
                    mul_le_mul hpow hexp_ge (Real.exp_pos _).le (by
                      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                      have hinit0 : 0 ≤ (BoxState.init lp M).x j := by
                        dsimp [BoxState.init, phaseCap]
                        exact le_min (le_min zero_le_one (div_nonneg hM.le (lp.c_pos j).le))
                          (div_nonneg hM.le (mul_nonneg (mul_nonneg zero_le_two hn_pos.le) (lp.c_pos j).le))
                      exact le_trans hinit0 (hs.x_bounds j).1)
                  have harg : (((t₀ + 1 : ℕ) : ℝ) * (minPosR * Δ)) =
                      (t₀ : ℝ) * (minPosR * Δ) + minPosR * Δ := by
                    push_cast; ring
                  rw [harg, Real.exp_add]
                  linarith
          have hrec := ih (t₀ + 1) s1 hs1 hlow1
          dsimp [bn09BoxConstraintLoop]
          split_ifs
          refine ⟨hrec.1, fun j => le_trans (hmono1 j) (hrec.2.1 j), ?_⟩
          rcases hrec.2.2 with hdone | hpow'
          · exact Or.inl hdone
          · right
            have hadd : t₀ + (fuel + 1) = t₀ + 1 + fuel := by omega
            simpa [hadd] using hpow'
  have hres := hloop_gen (bn09BoxFuel hn lp δ i) 0 st hinv (fun j _ => Or.inr (by
    simp [(hinv.x_bounds j).1]))
  refine ⟨hres.1, hres.2.1, ?_⟩
  let out := bn09BoxConstraintLoop lp M i Δ (bn09BoxFuel hn lp δ i) st
  change BoxPhaseInvariant lp M δ out ∧
    (∀ j : Fin n, st.x j ≤ out.x j) ∧
    (residualDemand lp M out.x i ≤ unsatCover lp M out.x i ∨ _) at hres
  have hfinal_res : residualDemand lp M out.x i ≤ unsatCover lp M out.x i := by
    rcases hres.2.2 with hdone | hsat_all
    · exact hdone
    · have hcap_all : ∀ j : Fin n, 0 < lp.A i j → out.x j = phaseCap lp M j := by
        intro j hA
        rcases hsat_all j hA with hsat | hexp
        · exact hsat
        · have hfuel_ge : Real.log (2 * (n : ℝ) + 1) ≤
              ((0 + bn09BoxFuel hn lp δ i : ℕ) : ℝ) * (minPosR * Δ) := by
            have hceil : Real.log (2 * (n : ℝ) + 1) / (minPosR * Δ) ≤
                (Nat.ceil (Real.log (2 * (n : ℝ) + 1) / (minPosR * Δ)) : ℝ) := Nat.le_ceil _
            have hlt : Real.log (2 * (n : ℝ) + 1) / (minPosR * Δ) ≤
                ((0 + bn09BoxFuel hn lp δ i : ℕ) : ℝ) := by
              unfold bn09BoxFuel
              simp only [zero_add, Nat.cast_add, Nat.cast_one]
              exact le_trans hceil (by linarith)
            have hmul := mul_le_mul_of_nonneg_right hlt (mul_pos hminR_pos hΔ_pos).le
            have hid : Real.log (2 * (n : ℝ) + 1) / (minPosR * Δ) * (minPosR * Δ) =
                Real.log (2 * (n : ℝ) + 1) := by
              field_simp [(mul_pos hminR_pos hΔ_pos).ne']
            linarith
          have hexp_ge : 2 * (n : ℝ) + 1 ≤
              Real.exp (((0 + bn09BoxFuel hn lp δ i : ℕ) : ℝ) * (minPosR * Δ)) := by
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            calc
              2 * (n : ℝ) + 1 = Real.exp (Real.log (2 * (n : ℝ) + 1)) :=
                (Real.exp_log (by linarith)).symm
              _ ≤ Real.exp (((0 + bn09BoxFuel hn lp δ i : ℕ) : ℝ) * (minPosR * Δ)) :=
                Real.exp_le_exp.mpr hfuel_ge
          have hinit_pos : 0 < (BoxState.init lp M).x j := by
            dsimp [BoxState.init, phaseCap]
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            exact lt_min (lt_min one_pos (div_pos hM (lp.c_pos j)))
              (div_pos hM (mul_pos (mul_pos two_pos hn_pos) (lp.c_pos j)))
          have hinit_mul : phaseCap lp M j <
              (BoxState.init lp M).x j *
                Real.exp (((0 + bn09BoxFuel hn lp δ i : ℕ) : ℝ) * (minPosR * Δ)) := by
            have hcap_le : phaseCap lp M j ≤ (BoxState.init lp M).x j * (2 * (n : ℝ)) := by
              by_cases hcap_eq : phaseCap lp M j ≤ M / (2 * (n : ℝ) * lp.c j)
              · have heq : (BoxState.init lp M).x j = phaseCap lp M j := min_eq_left hcap_eq
                rw [heq]
                have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
                have hcap_nn : 0 ≤ phaseCap lp M j := by
                  dsimp [phaseCap]; exact le_min zero_le_one (div_nonneg hM.le (lp.c_pos j).le)
                nlinarith
              · push Not at hcap_eq
                have heq : (BoxState.init lp M).x j = M / (2 * (n : ℝ) * lp.c j) :=
                  min_eq_right hcap_eq.le
                rw [heq]
                have hcap_M : phaseCap lp M j ≤ M / lp.c j := min_le_right _ _
                have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                have hid : M / (2 * (n : ℝ) * lp.c j) * (2 * (n : ℝ)) = M / lp.c j := by
                  field_simp [hn_pos.ne', (lp.c_pos j).ne']
                linarith
            nlinarith [mul_le_mul_of_nonneg_left hexp_ge hinit_pos.le]
          have hge_cap : phaseCap lp M j < out.x j := lt_of_lt_of_le hinit_mul hexp
          linarith [(hres.1.x_bounds j).2]
      have hres_le0 : residualDemand lp M out.x i ≤ 0 := by
        unfold residualDemand
        have hsum_ge : lp.b i ≤ ∑ j : Fin n,
            if out.x j = phaseCap lp M j then lp.A i j * phaseCap lp M j else 0 := by
          calc
            lp.b i ≤ ∑ j : Fin n, lp.A i j * x_opt j := hx_u.2 i
            _ ≤ ∑ j : Fin n, lp.A i j * phaseCap lp M j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx_u.1 j).2 (lp.A_nonneg i j)
            _ = ∑ j : Fin n,
                if out.x j = phaseCap lp M j then lp.A i j * phaseCap lp M j else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hA : 0 < lp.A i j
              · split_ifs with hsat
                · rfl
                · exact False.elim (hsat (hcap_all j hA))
              · have hA0 : lp.A i j = 0 := le_antisymm (not_lt.mp hA) (lp.A_nonneg i j)
                simp [hA0]
        linarith
      have hunsat_nn : 0 ≤ unsatCover lp M out.x i := by
        refine Finset.sum_nonneg fun j _ => ?_
        split_ifs
        · exact le_rfl
        · have hinit0 : 0 ≤ (BoxState.init lp M).x j := by
            dsimp [BoxState.init, phaseCap]
            have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            exact le_min (le_min zero_le_one (div_nonneg hM.le (lp.c_pos j).le))
              (div_nonneg hM.le (mul_nonneg (mul_nonneg zero_le_two hn_pos.le) (lp.c_pos j).le))
          exact mul_nonneg (lp.A_nonneg i j) (le_trans hinit0 (hres.1.x_bounds j).1)
      linarith
  have hcov_sum := cover_eq_sat_add_unsat lp M out.x i
  have hsat_eq : (∑ j : Fin n, if out.x j = phaseCap lp M j then lp.A i j * out.x j else 0) =
      ∑ j : Fin n, if out.x j = phaseCap lp M j then lp.A i j * phaseCap lp M j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hsat
    · rw [hsat]
    · rfl
  unfold residualDemand at hfinal_res
  linarith

/-- Prefix invariant for `bn09BoxPrefix`: preserves `BoxPhaseInvariant`, monotonicity of `x_j`,
and covers all constraints `i.1 < t` whenever `M ≥ OPT_box`. -/
theorem bn09BoxPrefix_invariant {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    {x_opt : Fin n → ℝ} (hx_opt : IsBoxCoverPrimalFeasible lp x_opt) (hopt_M : boxCoverObj lp x_opt ≤ M) :
    ∀ t : ℕ, BoxPhaseInvariant lp M δ (bn09BoxPrefix hn lp M δ t) ∧
      ∀ i : Fin m, i.1 < t → lp.b i ≤ ∑ j : Fin n, lp.A i j * (bn09BoxPrefix hn lp M δ t).x j := by
  intro t
  induction t with
  | zero =>
      exact ⟨boxPhaseInvariant_init hn lp hM hδ, fun i hi => by omega⟩
  | succ t ih =>
      by_cases htm : t < m
      · have hterm := bn09BoxConstraintLoop_terminates hn lp hM hδ ⟨t, htm⟩ hx_opt hopt_M ih.1
        have heq : bn09BoxPrefix hn lp M δ (t + 1) =
            bn09BoxConstraintLoop lp M ⟨t, htm⟩ (bn09BoxStepSize hn lp δ ⟨t, htm⟩)
              (bn09BoxFuel hn lp δ ⟨t, htm⟩) (bn09BoxPrefix hn lp M δ t) := by
          simp [bn09BoxPrefix, htm]
        rw [heq]
        refine ⟨hterm.1, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hit | hieq
        · refine le_trans (ih.2 i hit) (Finset.sum_le_sum fun j _ => ?_)
          exact mul_le_mul_of_nonneg_left (hterm.2.1 j) (lp.A_nonneg i j)
        · have : i = ⟨t, htm⟩ := Fin.ext hieq
          subst this
          exact hterm.2.2
      · have heq : bn09BoxPrefix hn lp M δ (t + 1) = bn09BoxPrefix hn lp M δ t := by
          simp [bn09BoxPrefix, htm]
        rw [heq]
        exact ⟨ih.1, fun i hi => ih.2 i (by have := i.2; omega)⟩

/-- **`BN '09` §4.3 Single-Phase Dual-Capping Competitive Theorem
(`bn09_box_phase_competitive`):**
Whenever `M ≥ boxCoverObj lp x_opt` for a box-feasible solution `x_opt` (`0 ≤ x_opt ≤ 1`),
`st = bn09BoxPhaseRun hn lp M δ` produces:
1. A strictly box-feasible primal vector `st.x` (`0 ≤ st.x ≤ 1`, `A st.x ≥ b`),
2. Dual-capped multipliers `(y_scaled, z_scaled)` scaled by `δ + Real.log (2 * n)` satisfying
   `IsBoxCoverDualFeasible lp y_scaled z_scaled`, and
3. Cost bound `boxCoverObj lp st.x ≤ M / 2 + ((Real.exp δ - 1) / δ) * (δ + Real.log (2 * n)) *
   boxCoverObj lp x_opt`. -/
theorem bn09_box_phase_competitive {m n : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    {x_opt : Fin n → ℝ} (hx_opt : IsBoxCoverPrimalFeasible lp x_opt)
    (hopt_M : boxCoverObj lp x_opt ≤ M) :
    let st := bn09BoxPhaseRun hn lp M δ
    let scale := δ + Real.log (2 * (n : ℝ))
    IsBoxCoverPrimalFeasible lp st.x ∧
      IsBoxCoverDualFeasible lp (fun i => st.y i / scale) (fun j => st.z j / scale) ∧
      boxCoverObj lp st.x ≤
        M / 2 + ((Real.exp δ - 1) / δ) * scale * boxCoverObj lp x_opt := by
  have hpre := bn09BoxPrefix_invariant hn lp hM hδ hx_opt hopt_M m
  change BoxPhaseInvariant lp M δ (bn09BoxPhaseRun hn lp M δ) ∧
    ∀ i : Fin m, i.1 < m → lp.b i ≤ ∑ j : Fin n, lp.A i j * (bn09BoxPhaseRun hn lp M δ).x j at hpre
  let st := bn09BoxPhaseRun hn lp M δ
  have hinv : BoxPhaseInvariant lp M δ st := hpre.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hscale_pos : 0 < δ + Real.log (2 * (n : ℝ)) := by
    have : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
    linarith
  have hprimal_feas : IsBoxCoverPrimalFeasible lp st.x := by
    refine ⟨fun j => ?_, fun i => hpre.2 i i.2⟩
    have hinit_nn : 0 ≤ (BoxState.init lp M).x j := by
      dsimp [BoxState.init, phaseCap]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      exact le_min (le_min zero_le_one (div_nonneg hM.le (lp.c_pos j).le))
        (div_nonneg hM.le (mul_nonneg (mul_nonneg zero_le_two hn_pos.le) (lp.c_pos j).le))
    exact ⟨le_trans hinit_nn (hinv.x_bounds j).1, le_trans (hinv.x_bounds j).2 (min_le_left _ _)⟩
  have hdual_feas : IsBoxCoverDualFeasible lp
      (fun i => st.y i / (δ + Real.log (2 * (n : ℝ))))
      (fun j => st.z j / (δ + Real.log (2 * (n : ℝ)))) := by
    refine ⟨fun i => div_nonneg (hinv.y_nonneg i) hscale_pos.le,
      fun j => div_nonneg (hinv.z_nonneg j) hscale_pos.le, fun j => ?_⟩
    have hsum : ∑ i : Fin m, lp.A i j * (st.y i / (δ + Real.log (2 * (n : ℝ)))) -
        st.z j / (δ + Real.log (2 * (n : ℝ))) =
        (∑ i : Fin m, lp.A i j * st.y i - st.z j) / (δ + Real.log (2 * (n : ℝ))) := by
      have hmul : ∑ i : Fin m, lp.A i j * (st.y i / (δ + Real.log (2 * (n : ℝ)))) =
          (∑ i : Fin m, lp.A i j * st.y i) / (δ + Real.log (2 * (n : ℝ))) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul, ← sub_div]
    rw [hsum]
    exact (div_le_iff₀ hscale_pos).mpr (by linarith [hinv.dual_cap_bound j])
  have hx_u : IsUBoxCoverPrimalFeasible lp (phaseCap lp M) x_opt :=
    boxFeasible_le_phaseCap hx_opt hopt_M
  have hweak := bn09_uBox_covering_weak_duality hx_u hdual_feas
  have hdual_scale : uBoxCoverDualObj lp (phaseCap lp M) st.y st.z =
      (δ + Real.log (2 * (n : ℝ))) *
        uBoxCoverDualObj lp (phaseCap lp M)
          (fun i => st.y i / (δ + Real.log (2 * (n : ℝ))))
          (fun j => st.z j / (δ + Real.log (2 * (n : ℝ)))) := by
    unfold uBoxCoverDualObj
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by field_simp [hscale_pos.ne']
    · refine Finset.sum_congr rfl fun j _ => by field_simp [hscale_pos.ne']
  have hinit_cost : boxCoverObj lp (BoxState.init lp M).x ≤ M / 2 := by
    unfold boxCoverObj
    have hterm : ∀ j : Fin n, lp.c j * (BoxState.init lp M).x j ≤ M / (2 * (n : ℝ)) := by
      intro j
      dsimp [BoxState.init]
      have hle : (BoxState.init lp M).x j ≤ M / (2 * (n : ℝ) * lp.c j) := min_le_right _ _
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      calc
        lp.c j * min (phaseCap lp M j) (M / (2 * (n : ℝ) * lp.c j))
            ≤ lp.c j * (M / (2 * (n : ℝ) * lp.c j)) :=
              mul_le_mul_of_nonneg_left hle (lp.c_pos j).le
        _ = M / (2 * (n : ℝ)) := by field_simp [(lp.c_pos j).ne', hn_pos.ne']
    have hsum : ∑ j : Fin n, lp.c j * (BoxState.init lp M).x j ≤ ∑ _j : Fin n, M / (2 * (n : ℝ)) :=
      Finset.sum_le_sum fun j _ => hterm j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hid : (n : ℝ) * (M / (2 * (n : ℝ))) = M / 2 := by field_simp [hn_pos.ne']
    linarith
  have hκ_nn : 0 ≤ (Real.exp δ - 1) / δ :=
    div_nonneg (by linarith [Real.one_le_exp hδ.le]) hδ.le
  have hbound_dual : uBoxCoverDualObj lp (phaseCap lp M) st.y st.z ≤
      (δ + Real.log (2 * (n : ℝ))) * boxCoverObj lp x_opt := by
    rw [hdual_scale]
    exact mul_le_mul_of_nonneg_left hweak hscale_pos.le
  have hpd := hinv.primal_le_dual.2
  have hmul_pd : ((Real.exp δ - 1) / δ) * uBoxCoverDualObj lp (phaseCap lp M) st.y st.z ≤
      ((Real.exp δ - 1) / δ) * ((δ + Real.log (2 * (n : ℝ))) * boxCoverObj lp x_opt) :=
    mul_le_mul_of_nonneg_left hbound_dual hκ_nn
  refine ⟨hprimal_feas, hdual_feas, by linarith⟩

/-- **`BN '09` §4.3 Doubling-Phase `O(log n)` Box-Constrained Competitiveness
(`bn09_box_doubling_competitive`):**
Running `P + 1` doubling budget guesses `M_p = M_0 * 2^p` up to `M_P ≤ 2 * boxCoverObj lp x_opt`
with `δ = 1 / 2` yields total cumulative cost across all phases at most
`4 * (1 / 2 + Real.log (2 * n) + 1 / 4) * boxCoverObj lp x_opt = O(log n) * OPT_box`. -/
theorem bn09_box_doubling_competitive {m n P : ℕ} (hn : 1 ≤ n) (lp : BoxCoveringLP m n)
    {M₀ : ℝ} (hM₀ : 0 < M₀) {x_opt : Fin n → ℝ} (hx_opt : IsBoxCoverPrimalFeasible lp x_opt)
    (hreach : boxCoverObj lp x_opt ≤ M₀ * (2 : ℝ) ^ P)
    (hupper : M₀ * (2 : ℝ) ^ P ≤ 2 * boxCoverObj lp x_opt) :
    let xFinal := (bn09BoxPhaseRun hn lp (M₀ * (2 : ℝ) ^ P) (1 / 2)).x
    IsBoxCoverPrimalFeasible lp xFinal ∧
      ∑ p ∈ Finset.range (P + 1),
        (M₀ * (2 : ℝ) ^ p / 2 +
          2 * (1 / 2 + Real.log (2 * (n : ℝ))) * (M₀ * (2 : ℝ) ^ p)) ≤
        8 * (1 / 2 + Real.log (2 * (n : ℝ)) + 1 / 4) * boxCoverObj lp x_opt := by
  have hM_pos : 0 < M₀ * (2 : ℝ) ^ P := mul_pos hM₀ (by positivity)
  have hphase := bn09_box_phase_competitive hn lp hM_pos (by norm_num : (0 : ℝ) < 1 / 2)
    hx_opt hreach
  refine ⟨hphase.1, ?_⟩
  have hgeom : ∑ p ∈ Finset.range (P + 1), (M₀ * (2 : ℝ) ^ p) =
      M₀ * ((2 : ℝ) ^ (P + 1) - 1) := by
    rw [← Finset.mul_sum]
    have hs : ∑ p ∈ Finset.range (P + 1), (2 : ℝ) ^ p = (2 : ℝ) ^ (P + 1) - 1 := by
      have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (P + 1)
      norm_num at h
      exact h
    rw [hs]
  have hsum_eq : ∑ p ∈ Finset.range (P + 1),
      (M₀ * (2 : ℝ) ^ p / 2 +
        2 * (1 / 2 + Real.log (2 * (n : ℝ))) * (M₀ * (2 : ℝ) ^ p)) =
      (1 / 2 + 2 * (1 / 2 + Real.log (2 * (n : ℝ)))) *
        ∑ p ∈ Finset.range (P + 1), (M₀ * (2 : ℝ) ^ p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum_eq, hgeom]
  have hgeom_le : M₀ * ((2 : ℝ) ^ (P + 1) - 1) ≤ 4 * boxCoverObj lp x_opt := by
    have hpow : (2 : ℝ) ^ (P + 1) = 2 * (2 : ℝ) ^ P := by rw [pow_succ']
    nlinarith [hM₀]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hcoef_nn : 0 ≤ 1 / 2 + 2 * (1 / 2 + Real.log (2 * (n : ℝ))) := by linarith
  calc
    (1 / 2 + 2 * (1 / 2 + Real.log (2 * (n : ℝ)))) * (M₀ * ((2 : ℝ) ^ (P + 1) - 1))
        ≤ (1 / 2 + 2 * (1 / 2 + Real.log (2 * (n : ℝ)))) * (4 * boxCoverObj lp x_opt) :=
          mul_le_mul_of_nonneg_left hgeom_le hcoef_nn
    _ = 8 * (1 / 2 + Real.log (2 * (n : ℝ)) + 1 / 4) * boxCoverObj lp x_opt := by ring

/-- **Exact `P_box = D_box = 11` vs. Unconstrained `x_1 = 2 > 1` Box-Duality Witness
(`bn09_box_eleven_vs_unconstrained_two_witness`):**
On `c = ![1, 10]`, constraint `x_1 + x_2 ≥ 2`:
1. **Unconstrained optimum (`x_unc = ![2, 0]`):** feasible for `x_1 + x_2 ≥ 2` with cost
   `P_unc = 2` (matched by unconstrained dual `y = ![1]`, `D_unc = 2`), YET **`x_unc 0 = 2 > 1`**
   violates the box constraint `0 ≤ x_1 ≤ 1` (`¬ IsBoxCoverPrimalFeasible`);
2. **Box-constrained optimum (`x_box = ![1, 1]`):** satisfies `0 ≤ x_j ≤ 1`, minimizes
   `boxCoverObj` across all box-feasible vectors at **`P_box = 11`**, and is certified with zero
   duality gap by dual-capping multipliers `y_box = ![10]`, `z_box = ![9, 0]` achieving
   **`D_box = 2 * 10 - (9 + 0) = 11 = P_box`**! -/
theorem bn09_box_eleven_vs_unconstrained_two_witness :
    let lp : BoxCoveringLP 1 2 := {
      c := ![1, 10]
      c_pos := fun j => by fin_cases j <;> dsimp <;> norm_num
      b := ![2]
      b_nonneg := fun _ => by norm_num
      A := ![ ![1, 1] ]
      A_nonneg := fun i j => by fin_cases i; fin_cases j <;> dsimp <;> norm_num
    }
    let xUnc : Fin 2 → ℝ := ![2, 0]
    let yUnc : Fin 1 → ℝ := ![1]
    let xBox : Fin 2 → ℝ := ![1, 1]
    let yBox : Fin 1 → ℝ := ![10]
    let zBox : Fin 2 → ℝ := ![9, 0]
    (IsUnconstrainedCoverFeasible lp xUnc ∧ IsUnconstrainedCoverDualFeasible lp yUnc ∧
      boxCoverObj lp xUnc = 2 ∧ ∑ i : Fin 1, lp.b i * yUnc i = 2 ∧
      1 < xUnc 0 ∧ ¬ IsBoxCoverPrimalFeasible lp xUnc) ∧
    (IsBoxCoverPrimalFeasible lp xBox ∧ IsBoxCoverDualFeasible lp yBox zBox ∧
      boxCoverObj lp xBox = 11 ∧ boxCoverDualObj lp yBox zBox = 11 ∧
      ∀ x' : Fin 2 → ℝ, IsBoxCoverPrimalFeasible lp x' → 11 ≤ boxCoverObj lp x') := by
  intro lp xUnc yUnc xBox yBox zBox
  have hUnc_p : IsUnconstrainedCoverFeasible lp xUnc := by
    refine ⟨fun j => by fin_cases j <;> dsimp [xUnc] <;> norm_num, fun i => ?_⟩
    fin_cases i; simp [lp, xUnc]
  have hUnc_d : IsUnconstrainedCoverDualFeasible lp yUnc := by
    refine ⟨fun i => by fin_cases i; dsimp [yUnc]; norm_num, fun j => ?_⟩
    fin_cases j <;> simp [lp, yUnc]
  have hUnc_cost : boxCoverObj lp xUnc = 2 := by
    simp [boxCoverObj, lp, xUnc]
  have hUnc_dcost : ∑ i : Fin 1, lp.b i * yUnc i = 2 := by
    simp [lp, yUnc]
  have hUnc_viol : 1 < xUnc 0 := by simp [xUnc]
  have hUnc_nbox : ¬ IsBoxCoverPrimalFeasible lp xUnc := fun h => by
    have := (h.1 0).2
    simp [xUnc] at this
  have hBox_p : IsBoxCoverPrimalFeasible lp xBox := by
    refine ⟨fun j => by fin_cases j <;> dsimp [xBox] <;> norm_num, fun i => ?_⟩
    fin_cases i; simp [lp, xBox]; norm_num
  have hBox_d : IsBoxCoverDualFeasible lp yBox zBox := by
    refine ⟨fun i => by fin_cases i; dsimp [yBox]; norm_num,
      fun j => by fin_cases j <;> dsimp [zBox] <;> norm_num, fun j => ?_⟩
    fin_cases j
    · simp [lp, yBox, zBox]; norm_num
    · simp [lp, yBox, zBox]
  have hBox_cost : boxCoverObj lp xBox = 11 := by
    simp [boxCoverObj, lp, xBox]; norm_num
  have hBox_dcost : boxCoverDualObj lp yBox zBox = 11 := by
    simp [boxCoverDualObj, uBoxCoverDualObj, lp, yBox, zBox]; norm_num
  have hBox_min : ∀ x' : Fin 2 → ℝ, IsBoxCoverPrimalFeasible lp x' → 11 ≤ boxCoverObj lp x' := by
    intro x' hx'
    have hsum2 : 2 ≤ x' 0 + x' 1 := by
      have h := hx'.2 0
      simpa [lp] using h
    have hx0_le : x' 0 ≤ 1 := (hx'.1 0).2
    have hx1_ge : 1 ≤ x' 1 := by linarith
    have hx0_ge : 1 ≤ x' 0 := by linarith [(hx'.1 1).2]
    have hobj : boxCoverObj lp x' = x' 0 + 10 * x' 1 := by
      simp [boxCoverObj, lp]
    linarith
  exact ⟨⟨hUnc_p, hUnc_d, hUnc_cost, hUnc_dcost, hUnc_viol, hUnc_nbox⟩,
    ⟨hBox_p, hBox_d, hBox_cost, hBox_dcost, hBox_min⟩⟩

end PNP.OnlinePrimalDualPackingAndBoxCoveringCore
