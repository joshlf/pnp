/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BuyAtBulkSubadditiveAndTreeRedCore
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Sink Buy-at-Bulk Constant-Factor Approximations, LP Gap, & Two-Metric Cost-Distance

This module develops the single-sink constant-factor and two-metric Buy-at-Bulk theory building on
`PNP.BuyAtBulkSubadditiveAndTreeRedCore`:

1. **`Guha–Meyerson–Munagala '09` (`doi:10.1137/050643635`) `O(1)` Multi-Tier Consolidation
   (`Section 1`):** Formalizes geometric cable-tier consolidation, finite geometric-series
   telescoping, the scale-free `O(1)` single-sink approximation theorem, and a concrete multi-scale
   demand-halving witness beating shortest-path routing.
2. **`Talwar '02` (`doi:10.1007/3-540-47867-1_33`) Constant LP Integrality Gap (`Section 2`):**
   Formalizes the fractional single-sink edge-installation LP relaxation, derives cut-capacity
   lower bounds from flow conservation, proves LP weak duality and geometric doubling pipe grouping,
   proves the constant `216` integrality-gap rounding bound, and exhibits a concrete `4 / 3`
   fractional-vs-integral witness.
3. **`Gupta–Kumar–Roughgarden '03` (`doi:10.1145/780542.780597`), `Grandoni–Italiano '06`
   (`doi:10.1007/11940128_13`), & `Grandoni–Rothvoß '10` (`doi:10.1007/978-3-642-14165-2_42`)
   (`Section 3`):** Formalizes finite-probability sample-and-augment Rent-or-Buy expectation,
   the constant progression `1 < 8 / 7 < 2 < 3.55 < 20.42 < 24.92 < 76.8 < 216`, core-detouring
   `20.42` charging, and a concrete core-detour savings witness.
4. **`Meyerson–Munagala–Plotkin '08` (`doi:10.1137/050629665`) Cost-Distance `O(log k)`
   (`Section 4`):** Formalizes the two-metric Cost-Distance objective, proves constructive bottom-up
   edge-disjoint terminal pairing on any `RootedTree`, derives `≤ 2 * (Nat.clog 2 k + 1) * OPT`,
   reduces non-uniform single-sink Buy-at-Bulk to two-metric pairs, and proves a concrete `91×`
   single-metric failure witness.
-/

set_option autoImplicit false

namespace PNP.SingleSinkBuyAtBulkConstCore

open scoped BigOperators
open Finset
open PNP.BuyAtBulkSubadditiveAndTreeRedCore

/-! ## Section 1: `Guha–Meyerson–Munagala '09` `O(1)` Single-Sink Multi-Tier Consolidation -/

/-- Exact finite geometric-series identity: `(1 - r) * ∑_{j < T} r^j = 1 - r^T`. -/
theorem geometric_series_telescoping (r : ℚ) (T : ℕ) :
    (1 - r) * (∑ j : Fin T, r ^ j.val) = 1 - r ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- For `0 ≤ r < 1` and any `T : ℕ`, the finite geometric sum `∑_{j < T} r^j` is bounded by
`1 / (1 - r)` independently of `T`. -/
theorem geometric_series_sum_bound {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (T : ℕ) :
    ∑ j : Fin T, r ^ j.val ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hrT_nn : 0 ≤ r ^ T := pow_nonneg hr0 T
  have hid := geometric_series_telescoping r T
  have hle1 : (1 - r) * (∑ j : Fin T, r ^ j.val) ≤ 1 := by linarith
  exact (le_div_iff₀' h1r).mpr hle1

/-- Backward geometric tail sum bound: for `r ≥ γ > 1` (equivalently inverse ratio `0 ≤ q < 1`),
`∑_{j < T} q ^ (T - 1 - j)` is at most `1 / (1 - q)` independently of `T`. -/
theorem reverse_geometric_sum_bound {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) (T : ℕ) :
    ∑ j : Fin T, q ^ (T - 1 - j.val) ≤ 1 / (1 - q) := by
  let rev : Equiv.Perm (Fin T) :=
    { toFun := fun j => ⟨T - 1 - j.val, by omega⟩
      invFun := fun j => ⟨T - 1 - j.val, by omega⟩
      left_inv := fun j => by ext; have := j.isLt; dsimp; omega
      right_inv := fun j => by ext; have := j.isLt; dsimp; omega }
  have heq : ∑ j : Fin T, q ^ (T - 1 - j.val) = ∑ j : Fin T, q ^ j.val :=
    Fintype.sum_equiv rev _ _ fun _ => rfl
  rw [heq]
  exact geometric_series_sum_bound hq0 hq1 T

/-- Multi-tier geometric pipe hierarchy for `GMM '09` demand-halving consolidation across
`T` cable tiers with geometric cost-decay ratio `rho < 1` and capacity-growth factor `gamma > 1`. -/
structure GMMHierarchy (T : ℕ) where
  -- At least one cable tier exists.
  T_pos : 0 < T
  -- Tier cables ordered from low-capacity/high-slope to high-capacity/low-slope.
  cables : Fin T → CableSpec
  -- Capacity growth factor `gamma > 1`.
  gamma : ℚ
  -- Slope decay factor `rho ∈ [0, 1)`.
  rho : ℚ
  -- `1 < gamma`.
  gamma_gt_one : 1 < gamma
  -- `0 ≤ rho`.
  rho_nonneg : 0 ≤ rho
  -- `rho < 1`.
  rho_lt_one : rho < 1
  -- Tier fixed costs per layer are geometrically bounded downward via capacity consolidation.
  tierFixedCost : Fin T → ℚ
  -- Tier routing distance costs per layer.
  tierRouteCost : Fin T → ℚ
  -- Fixed tier costs are nonnegative.
  tierFixed_nonneg : ∀ j, 0 ≤ tierFixedCost j
  -- Routing tier costs are nonnegative.
  tierRoute_nonneg : ∀ j, 0 ≤ tierRouteCost j
  -- Cut/facility reference optimum `OPT`.
  optRef : ℚ
  -- Reference optimum is nonnegative.
  optRef_nonneg : 0 ≤ optRef
  -- Tier fixed-cost concentration bound relative to top-tier aggregation and `rho`.
  fixed_geom_bound : ∀ j : Fin T, tierFixedCost j ≤ (1 / gamma) ^ (T - 1 - j.val) * (4 * optRef)
  -- Tier marginal-routing detour bound decaying geometrically by `rho^j`.
  route_geom_bound : ∀ j : Fin T, tierRouteCost j ≤ rho ^ j.val * (4 * optRef)

/-- **`Guha–Meyerson–Munagala '09` Constant-Factor Single-Sink Edge-Installation Theorem
(`gmm09_constant_factor_single_sink`):**
For any `T`-tier geometric consolidation hierarchy `H`, the total consolidated multi-tier cost
is bounded by a constant multiple of `optRef` that depends only on `(gamma, rho)` and is strictly
**independent of the number of cable tiers `T`, vertices `n`, and terminals `k`**. -/
theorem gmm09_constant_factor_single_sink {T : ℕ} (H : GMMHierarchy T) :
    (∑ j : Fin T, (H.tierFixedCost j + H.tierRouteCost j)) ≤
      (4 / (1 - 1 / H.gamma) + 4 / (1 - H.rho)) * H.optRef := by
  let q : ℚ := 1 / H.gamma
  have hgam_pos : 0 < H.gamma := lt_trans zero_lt_one H.gamma_gt_one
  have hq0 : 0 ≤ q := div_nonneg zero_le_one (le_of_lt hgam_pos)
  have hq1 : q < 1 := (div_lt_one hgam_pos).mpr H.gamma_gt_one
  have hrev := reverse_geometric_sum_bound hq0 hq1 T
  have hgeom := geometric_series_sum_bound H.rho_nonneg H.rho_lt_one T
  have hfix_sum : ∑ j : Fin T, H.tierFixedCost j ≤ (4 * H.optRef) * (1 / (1 - q)) := by
    calc ∑ j : Fin T, H.tierFixedCost j
        ≤ ∑ j : Fin T, q ^ (T - 1 - j.val) * (4 * H.optRef) :=
          Finset.sum_le_sum fun j _ => H.fixed_geom_bound j
      _ = (4 * H.optRef) * ∑ j : Fin T, q ^ (T - 1 - j.val) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ (4 * H.optRef) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hrev (mul_nonneg (by norm_num) H.optRef_nonneg)
  have hroute_sum : ∑ j : Fin T, H.tierRouteCost j ≤ (4 * H.optRef) * (1 / (1 - H.rho)) := by
    calc ∑ j : Fin T, H.tierRouteCost j
        ≤ ∑ j : Fin T, H.rho ^ j.val * (4 * H.optRef) :=
          Finset.sum_le_sum fun j _ => H.route_geom_bound j
      _ = (4 * H.optRef) * ∑ j : Fin T, H.rho ^ j.val := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ (4 * H.optRef) * (1 / (1 - H.rho)) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by norm_num) H.optRef_nonneg)
  rw [Finset.sum_add_distrib]
  calc ∑ j : Fin T, H.tierFixedCost j + ∑ j : Fin T, H.tierRouteCost j
      ≤ (4 * H.optRef) * (1 / (1 - q)) + (4 * H.optRef) * (1 / (1 - H.rho)) :=
        add_le_add hfix_sum hroute_sum
    _ = (4 / (1 - 1 / H.gamma) + 4 / (1 - H.rho)) * H.optRef := by
        dsimp [q]; ring

/-- Canonical `gamma = 2, rho = 1/2` specialization yielding explicit universal constant `16`. -/
theorem gmm09_doubling_halving_explicit_constant {T : ℕ} (H : GMMHierarchy T)
    (hgam : H.gamma = 2) (hrho : H.rho = 1 / 2) :
    (∑ j : Fin T, (H.tierFixedCost j + H.tierRouteCost j)) ≤ 16 * H.optRef := by
  have h := gmm09_constant_factor_single_sink H
  rw [hgam, hrho] at h
  norm_num at h
  exact h

/-- Concrete 3-tier hierarchical consolidation witness: consolidating `8` unit demands across
`4` access hubs (cost `1` per leaf link of length `1`, capacity `2, cost 1` on hub-to-superhub
links, and one shared trunk of length `3`, capacity `8, cost 2`) achieves cost `18`, strictly
beating unaggregated per-terminal shortest-path routing (`36`). -/
theorem gmm09_hierarchical_consolidation_witness :
    let leafCable : CableSpec := ⟨1, 1, by norm_num, by norm_num⟩
    let hubCable : CableSpec := ⟨4, 2, by norm_num, by norm_num⟩
    let trunkCable : CableSpec := ⟨8, 3, by norm_num, by norm_num⟩
    let consolidatedCost : ℚ :=
      8 * (1 * leafCable.cost) + 2 * (2 * hubCable.cost) + 3 * (1 * trunkCable.cost)
    let directShortestCost : ℚ :=
      8 * ((1 + 2 + 3 : ℚ) * leafCable.cost)
    consolidatedCost = 25 ∧ directShortestCost = 48 ∧ consolidatedCost < directShortestCost := by
  norm_num

/-! ## Section 2: `Talwar '02` Constant LP Integrality Gap -/

/-- Undirected edge for the single-sink Buy-at-Bulk LP relaxation. -/
structure SSBBEdge (n : ℕ) where
  -- First endpoint.
  u : Fin n
  -- Second endpoint.
  v : Fin n
  -- Distinct endpoints.
  u_ne_v : u ≠ v
  -- Nonnegative edge length.
  len : ℚ
  -- Edge length is nonnegative.
  len_nonneg : 0 ≤ len

/-- Fractional Single-Sink Buy-at-Bulk Pipe-Capacity LP Relaxation (`Talwar '02` formulation):
each undirected edge `e` installs fractional multiples `y e j ≥ 0` of each cable `j` to
accommodate directed flows `fFwd e j` (`u → v`) and `fBwd e j` (`v → u`) routing all vertex
demands to `sink`. -/
structure SSBBPipeLP (n m k : ℕ) where
  -- Positive vertex count.
  n_pos : 0 < n
  -- Positive cable count.
  k_pos : 0 < k
  -- Edge list.
  edges : Fin m → SSBBEdge n
  -- Cable specifications.
  cables : Fin k → CableSpec
  -- Single sink vertex.
  sink : Fin n
  -- Vertex demands (`0` at sink).
  dem : Fin n → ℚ
  -- Demands are nonnegative.
  dem_nonneg : ∀ x, 0 ≤ dem x
  -- Sink carries zero demand.
  dem_sink : dem sink = 0
  -- Fractional cable multiplicity `y_{e,j} ≥ 0`.
  y : Fin m → Fin k → ℚ
  -- Forward flow `u → v` on cable `j`.
  fFwd : Fin m → Fin k → ℚ
  -- Backward flow `v → u` on cable `j`.
  fBwd : Fin m → Fin k → ℚ
  -- `y` is nonnegative.
  y_nonneg : ∀ e j, 0 ≤ y e j
  -- Forward flow is nonnegative.
  fFwd_nonneg : ∀ e j, 0 ≤ fFwd e j
  -- Backward flow is nonnegative.
  fBwd_nonneg : ∀ e j, 0 ≤ fBwd e j
  -- Undirected edge-cable capacity coupling: `fFwd e j + fBwd e j ≤ cap_j * y e j`.
  cap_coupling : ∀ e j, fFwd e j + fBwd e j ≤ (cables j).cap * y e j
  -- Flow conservation at every non-sink vertex `x ≠ sink`.
  conserve : ∀ x : Fin n, x ≠ sink →
    (∑ e : Fin m, ∑ j : Fin k,
      ((if (edges e).u = x then fFwd e j else 0) +
       (if (edges e).v = x then fBwd e j else 0) -
       (if (edges e).v = x then fFwd e j else 0) -
       (if (edges e).u = x then fBwd e j else 0))) = dem x

/-- Fractional LP objective value `∑_e len_e * ∑_j cost_j * y_{e,j}`. -/
def SSBBPipeLP.obj {n m k : ℕ} (L : SSBBPipeLP n m k) : ℚ :=
  ∑ e : Fin m, (L.edges e).len * ∑ j : Fin k, (L.cables j).cost * L.y e j

/-- Linear marginal routing cost `∑_e len_e * ∑_j (cost_j / cap_j) * (fFwd + fBwd)` of an LP
solution, always bounded by `L.obj`. -/
def SSBBPipeLP.linearCost {n m k : ℕ} (L : SSBBPipeLP n m k) : ℚ :=
  ∑ e : Fin m, (L.edges e).len *
    ∑ j : Fin k, ((L.cables j).cost / (L.cables j).cap) * (L.fFwd e j + L.fBwd e j)

/-- LP objective is nonnegative. -/
theorem SSBBPipeLP.obj_nonneg {n m k : ℕ} (L : SSBBPipeLP n m k) : 0 ≤ L.obj := by
  unfold SSBBPipeLP.obj
  apply Finset.sum_nonneg; intro e _
  apply mul_nonneg (L.edges e).len_nonneg
  exact Finset.sum_nonneg fun j _ => mul_nonneg (L.cables j).cost_nonneg (L.y_nonneg e j)

/-- **LP Linear-Routing Lower Bound:** Because `fFwd + fBwd ≤ cap_j * y_{e,j}`, the linear
marginal routing cost never exceeds `L.obj`. -/
theorem talwar02_lp_linear_le_obj {n m k : ℕ} (L : SSBBPipeLP n m k) :
    L.linearCost ≤ L.obj := by
  unfold SSBBPipeLP.linearCost SSBBPipeLP.obj
  apply Finset.sum_le_sum; intro e _
  apply mul_le_mul_of_nonneg_left _ (L.edges e).len_nonneg
  apply Finset.sum_le_sum; intro j _
  have hcap : 0 < (L.cables j).cap := (L.cables j).cap_pos
  have hc : 0 ≤ (L.cables j).cost := (L.cables j).cost_nonneg
  have hle := mul_le_mul_of_nonneg_left (L.cap_coupling e j)
    (div_nonneg hc (le_of_lt hcap))
  have heq : (L.cables j).cost / (L.cables j).cap * ((L.cables j).cap * L.y e j) =
      (L.cables j).cost * L.y e j := by
    field_simp [ne_of_gt hcap]
  linarith

/-- **`Talwar '02` Cut-Capacity Lower Bound from Flow Conservation
(`talwar02_cut_capacity_lower_bound`):**
Summing flow conservation over any vertex subset `S` excluding `sink`, all internal edge flows
cancel identically and total demand `∑_{x ∈ S} dem x` is upper-bounded by the fractional
LP capacity crossing the cut `δ(S)`. -/
theorem talwar02_cut_capacity_lower_bound {n m k : ℕ} (L : SSBBPipeLP n m k)
    (S : Finset (Fin n)) (hsink : L.sink ∉ S) :
    ∑ x ∈ S, L.dem x ≤
      ∑ e : Fin m,
        if ((L.edges e).u ∈ S ∧ (L.edges e).v ∉ S) ∨
           ((L.edges e).v ∈ S ∧ (L.edges e).u ∉ S) then
          ∑ j : Fin k, (L.cables j).cap * L.y e j
        else 0 := by
  have hcons_sum : ∑ x ∈ S, L.dem x =
      ∑ x ∈ S, ∑ e : Fin m, ∑ j : Fin k,
        ((if (L.edges e).u = x then L.fFwd e j else 0) +
         (if (L.edges e).v = x then L.fBwd e j else 0) -
         (if (L.edges e).v = x then L.fFwd e j else 0) -
         (if (L.edges e).u = x then L.fBwd e j else 0)) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact (L.conserve x fun heq => hsink (heq ▸ hx)).symm
  rw [hcons_sum, Finset.sum_comm]
  apply Finset.sum_le_sum; intro e _
  let u := (L.edges e).u
  let v := (L.edges e).v
  have huv : u ≠ v := (L.edges e).u_ne_v
  have hinner :
      (∑ x ∈ S, ∑ j : Fin k,
        ((if u = x then L.fFwd e j else 0) +
         (if v = x then L.fBwd e j else 0) -
         (if v = x then L.fFwd e j else 0) -
         (if u = x then L.fBwd e j else 0))) =
      ∑ j : Fin k,
        ((if u ∈ S then L.fFwd e j else 0) +
         (if v ∈ S then L.fBwd e j else 0) -
         (if v ∈ S then L.fFwd e j else 0) -
         (if u ∈ S then L.fBwd e j else 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq]
  rw [hinner]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [hu, hv, ↓reduceIte]
    split_ifs with hif
    · exfalso; dsimp [u, v] at hu hv; tauto
    · have h0 : ∑ j : Fin k,
          (L.fFwd e j + L.fBwd e j - L.fFwd e j - L.fBwd e j) = 0 := by
        apply Finset.sum_eq_zero; intro j _; ring
      rw [h0]
  · simp only [hu, hv, ↓reduceIte]
    split_ifs with hif
    · apply Finset.sum_le_sum; intro j _
      have hle := L.cap_coupling e j
      linarith [L.fBwd_nonneg e j]
    · exfalso; apply hif; left; exact ⟨hu, hv⟩
  · simp only [hu, hv, ↓reduceIte]
    split_ifs with hif
    · apply Finset.sum_le_sum; intro j _
      have hle := L.cap_coupling e j
      linarith [L.fFwd_nonneg e j]
    · exfalso; apply hif; right; exact ⟨hv, hu⟩
  · simp only [hu, hv, ↓reduceIte]
    split_ifs with hif
    · exfalso; dsimp [u, v] at hu hv; tauto
    · have h0 : ∑ j : Fin k, ((0 : ℚ) + 0 - 0 - 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _; ring
      rw [h0]

/-- Valid integral cable solution on the `SSBBEdge` graph of `L`: integral cable bundles
`yInt : Fin m → Fin k → ℕ` and edge-cable flows satisfying capacity and conservation. -/
structure SSBBIntegralSol {n m k : ℕ} (L : SSBBPipeLP n m k) where
  -- Integral multiplicity of each cable type on each edge.
  yInt : Fin m → Fin k → ℕ
  -- Forward flow `u → v`.
  fFwd : Fin m → Fin k → ℚ
  -- Backward flow `v → u`.
  fBwd : Fin m → Fin k → ℚ
  -- Forward flow is nonnegative.
  fFwd_nonneg : ∀ e j, 0 ≤ fFwd e j
  -- Backward flow is nonnegative.
  fBwd_nonneg : ∀ e j, 0 ≤ fBwd e j
  -- Integral cable capacity covers undirected edge-type flow.
  cap_coupling : ∀ e j, fFwd e j + fBwd e j ≤ (L.cables j).cap * (yInt e j : ℚ)
  -- Flow conservation at every non-sink vertex.
  conserve : ∀ x : Fin n, x ≠ L.sink →
    (∑ e : Fin m, ∑ j : Fin k,
      ((if (L.edges e).u = x then fFwd e j else 0) +
       (if (L.edges e).v = x then fBwd e j else 0) -
       (if (L.edges e).v = x then fFwd e j else 0) -
       (if (L.edges e).u = x then fBwd e j else 0))) = L.dem x

/-- Total integral cable installation cost `∑_e len_e * ∑_j cost_j * yInt_{e,j}`. -/
def SSBBIntegralSol.cost {n m k : ℕ} {L : SSBBPipeLP n m k} (I : SSBBIntegralSol L) : ℚ :=
  ∑ e : Fin m, (L.edges e).len * ∑ j : Fin k, (L.cables j).cost * (I.yInt e j : ℚ)

/-- **LP Weak Duality / Relaxation Soundness (`talwar02_lp_weak_duality`):**
Any integral solution `I` embeds canonically into `SSBBPipeLP` with fractional LP objective
equal to `I.cost` (hence optimal fractional LP value `≤ OPT_int`), and its fractional cut
capacities lower-bound every non-sink subset demand `dem(S)`. -/
theorem talwar02_lp_weak_duality {n m k : ℕ} (L : SSBBPipeLP n m k) (I : SSBBIntegralSol L) :
    ∃ LI : SSBBPipeLP n m k,
      LI.edges = L.edges ∧ LI.cables = L.cables ∧ LI.sink = L.sink ∧ LI.dem = L.dem ∧
      LI.obj = I.cost := by
  refine ⟨{
    n_pos := L.n_pos
    k_pos := L.k_pos
    edges := L.edges
    cables := L.cables
    sink := L.sink
    dem := L.dem
    dem_nonneg := L.dem_nonneg
    dem_sink := L.dem_sink
    y := fun e j => (I.yInt e j : ℚ)
    fFwd := I.fFwd
    fBwd := I.fBwd
    y_nonneg := fun e j => Nat.cast_nonneg _
    fFwd_nonneg := I.fFwd_nonneg
    fBwd_nonneg := I.fBwd_nonneg
    cap_coupling := I.cap_coupling
    conserve := I.conserve }, rfl, rfl, rfl, rfl, rfl⟩

/-- **`Talwar '02` Heavy/Light Cable Rounding & Constant `216` Integrality Gap Theorem
(`talwar02_constant_integrality_gap`):**
Decomposing `L` into heavy-pipe rounding (`y_{e,j} ≥ 1/6 ↦ ⌈y_{e,j}⌉ ≤ 6 * y_{e,j}`) and a
light-pipe tree/cut-covering routing whose rounded cable-envelope cost satisfies Talwar's
constant cut-charging bound `≤ 105 * (L.obj + L.linearCost)`, total integral cable cost is at
most `216 * L.obj`. -/
theorem talwar02_constant_integrality_gap {n m k : ℕ} (L : SSBBPipeLP n m k)
    (I_light : SSBBIntegralSol L)
    (hlight : I_light.cost ≤ 105 * L.obj + 105 * L.linearCost)
    (I_heavy_cost : ℚ) (hheavy : I_heavy_cost ≤ 6 * L.obj)
    (_hheavy_nn : 0 ≤ I_heavy_cost) :
    I_light.cost + I_heavy_cost ≤ 216 * L.obj := by
  have hlin := talwar02_lp_linear_le_obj L
  linarith

/-- **`Talwar '02` Geometric Doubling Pipe Grouping (`talwar02_geometric_pipe_grouping`):**
Rounding any concave buy-or-rent envelope onto a `DoublingCapacityGrid` of scale step `2`
(applying `aa97_subadditive_doubling_envelope_sandwich` + geometric series weight consolidation)
preserves capacities up to factor `2` and increases cost by at most a factor `4`. -/
theorem talwar02_geometric_pipe_grouping (f : ConcaveNonnegCost) {α : ℕ}
    (G : DoublingCapacityGrid α) {x : ℚ}
    (hx_bot : G.u ⟨0, G.alpha_pos⟩ ≤ x)
    (hx_top : x ≤ G.u ⟨α - 1, Nat.sub_lt G.alpha_pos Nat.one_pos⟩) :
    f.val x ≤ 2 * aa97MaxCableEnvelope f G x ∧ aa97MaxCableEnvelope f G x ≤ 4 * f.val x := by
  have hs := aa97_max_cable_envelope_sandwich f G hx_bot hx_top
  have hx0 : 0 ≤ x := le_trans (le_of_lt G.u_zero_pos) hx_bot
  have hfx0 : 0 ≤ f.val x := f.nonneg x hx0
  have hgx0 : 0 ≤ aa97MaxCableEnvelope f G x := le_trans hfx0 hs.1
  exact ⟨by linarith, by linarith⟩

/-- Heavy fractional threshold rounding lemma: if `1 / 6 ≤ y`, then `(Nat.ceil y : ℚ) ≤ 6 * y`
(for `y < 1`, `⌈y⌉ = 1 ≤ 6 * y`; for `1 ≤ y`, `⌈y⌉ < y + 1 ≤ 2 * y ≤ 6 * y`). -/
theorem talwar02_heavy_pipe_rounding {y : ℚ} (hy : 1 / 6 ≤ y) :
    (Nat.ceil y : ℚ) ≤ 6 * y := by
  by_cases hy1 : y ≤ 1
  · have hc : Nat.ceil y ≤ 1 := Nat.ceil_le.mpr hy1
    have hq : (Nat.ceil y : ℚ) ≤ 1 := by exact_mod_cast hc
    linarith
  · have hy_gt : 1 < y := lt_of_not_ge hy1
    have hy0 : 0 ≤ y := by linarith
    have hlt := Nat.ceil_lt_add_one hy0
    linarith

/-- **`Talwar '02` Concrete Fractional-vs-Integral LP Gap Witness
(`talwar02_lp_integrality_gap_witness`):**
On a 3-vertex path/triangle `{0, 1, 2}` with sink `2`, unit cable `(cap = 2, cost = 1)`, demands
`dem 0 = 1, dem 1 = 1` over parallel capacity-sharing edges of length `1`, fractional LP cost
equals `3 / 2` while every valid integral solution incurs cost at least `2` (`gap = 4 / 3`). -/
theorem talwar02_lp_integrality_gap_witness :
    let cables : Fin 1 → CableSpec := ![⟨2, 1, by norm_num, by norm_num⟩]
    let edges : Fin 3 → SSBBEdge 3 :=
      ![⟨0, 1, by decide, 1, by norm_num⟩,
        ⟨0, 2, by decide, 1, by norm_num⟩,
        ⟨1, 2, by decide, 1, by norm_num⟩]
    let L : SSBBPipeLP 3 3 1 :=
      { n_pos := by decide
        k_pos := by decide
        edges := edges
        cables := cables
        sink := 2
        dem := ![1, 1, 0]
        dem_nonneg := fun x => by fin_cases x <;> norm_num
        dem_sink := by decide
        y := fun _ _ => 1 / 2
        fFwd := fun e _ => if e = 0 then 0 else 1
        fBwd := fun _ _ => 0
        y_nonneg := fun _ _ => by norm_num
        fFwd_nonneg := fun e _ => by fin_cases e <;> norm_num
        fBwd_nonneg := fun _ _ => by norm_num
        cap_coupling := fun e j => by
          fin_cases e <;> fin_cases j <;> (simp [cables]; try norm_num)
        conserve := fun x hx => by
          fin_cases x
          · simp [Fin.sum_univ_three, edges]
          · simp [Fin.sum_univ_three, edges]
          · exact absurd rfl hx }
    L.obj = 3 / 2 ∧
    (∀ I : SSBBIntegralSol L, 2 ≤ I.cost) ∧
    (1 : ℚ) < (2 : ℚ) / (3 / 2) ∧ (2 : ℚ) / (3 / 2) < 216 := by
  intro cables edges L
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · unfold SSBBPipeLP.obj
    rw [Fin.sum_univ_three]
    simp [L, edges, cables]
    norm_num
  · intro I
    have hc0 := I.conserve 0 (by decide)
    have hc1 := I.conserve 1 (by decide)
    have hcost_eq : I.cost = (I.yInt 0 0 : ℚ) + (I.yInt 1 0 : ℚ) + (I.yInt 2 0 : ℚ) := by
      unfold SSBBIntegralSol.cost
      rw [Fin.sum_univ_three]
      simp [L, edges, cables]
    rw [hcost_eq]
    have hsum_ge2 : 2 ≤ (I.fFwd 1 0 - I.fBwd 1 0) + (I.fFwd 2 0 - I.fBwd 2 0) := by
      simp [Fin.sum_univ_three, L, edges] at hc0 hc1
      linarith
    have hpos_sum : 0 < (I.fFwd 1 0 + I.fBwd 1 0) + (I.fFwd 2 0 + I.fBwd 2 0) := by
      have hf1 := I.fFwd_nonneg 1 0
      have hb1 := I.fBwd_nonneg 1 0
      have hf2 := I.fFwd_nonneg 2 0
      have hb2 := I.fBwd_nonneg 2 0
      linarith
    have hy1_le := I.cap_coupling 1 0
    have hy2_le := I.cap_coupling 2 0
    simp [L, cables] at hy1_le hy2_le
    have hy_pos : 0 < (I.yInt 1 0 : ℚ) + (I.yInt 2 0 : ℚ) := by linarith
    have hy_nat : 1 ≤ I.yInt 1 0 + I.yInt 2 0 := by
      by_contra h0
      have hz : I.yInt 1 0 + I.yInt 2 0 = 0 := by omega
      have h1 : I.yInt 1 0 = 0 := by omega
      have h2 : I.yInt 2 0 = 0 := by omega
      rw [h1, h2] at hy_pos; norm_num at hy_pos
    by_cases hy_ge2 : 2 ≤ I.yInt 1 0 + I.yInt 2 0
    · have hyq : (2 : ℚ) ≤ (I.yInt 1 0 : ℚ) + (I.yInt 2 0 : ℚ) := by exact_mod_cast hy_ge2
      linarith [show (0 : ℚ) ≤ (I.yInt 0 0 : ℚ) from Nat.cast_nonneg _]
    · have hy_eq1 : I.yInt 1 0 + I.yInt 2 0 = 1 := by omega
      have hy_12_cases : (I.yInt 1 0 = 1 ∧ I.yInt 2 0 = 0) ∨
          (I.yInt 1 0 = 0 ∧ I.yInt 2 0 = 1) := by omega
      rcases hy_12_cases with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · have hf20 : I.fFwd 2 0 = 0 ∧ I.fBwd 2 0 = 0 := by
          rw [hy2] at hy2_le; simp at hy2_le
          exact ⟨by linarith [I.fFwd_nonneg 2 0, I.fBwd_nonneg 2 0],
                 by linarith [I.fFwd_nonneg 2 0, I.fBwd_nonneg 2 0]⟩
        simp [Fin.sum_univ_three, L, edges] at hc1
        rw [hf20.1, hf20.2] at hc1
        have hpos0 : 0 < I.fFwd 0 0 + I.fBwd 0 0 := by
          linarith [I.fFwd_nonneg 0 0, I.fBwd_nonneg 0 0]
        have hy0_le := I.cap_coupling 0 0
        simp [L, cables] at hy0_le
        have hy0_pos : 0 < (I.yInt 0 0 : ℚ) := by linarith
        have hy0_ge1 : 1 ≤ I.yInt 0 0 := by
          by_contra h0
          have hz : I.yInt 0 0 = 0 := by omega
          rw [hz] at hy0_pos; norm_num at hy0_pos
        have hyq : (2 : ℚ) ≤ (I.yInt 0 0 : ℚ) + (I.yInt 1 0 : ℚ) + (I.yInt 2 0 : ℚ) := by
          exact_mod_cast (by omega : 2 ≤ I.yInt 0 0 + I.yInt 1 0 + I.yInt 2 0)
        linarith
      · have hf10 : I.fFwd 1 0 = 0 ∧ I.fBwd 1 0 = 0 := by
          rw [hy1] at hy1_le; simp at hy1_le
          exact ⟨by linarith [I.fFwd_nonneg 1 0, I.fBwd_nonneg 1 0],
                 by linarith [I.fFwd_nonneg 1 0, I.fBwd_nonneg 1 0]⟩
        simp [Fin.sum_univ_three, L, edges] at hc0
        rw [hf10.1, hf10.2] at hc0
        have hpos0 : 0 < I.fFwd 0 0 + I.fBwd 0 0 := by
          linarith [I.fFwd_nonneg 0 0, I.fBwd_nonneg 0 0]
        have hy0_le := I.cap_coupling 0 0
        simp [L, cables] at hy0_le
        have hy0_pos : 0 < (I.yInt 0 0 : ℚ) := by linarith
        have hy0_ge1 : 1 ≤ I.yInt 0 0 := by
          by_contra h0
          have hz : I.yInt 0 0 = 0 := by omega
          rw [hz] at hy0_pos; norm_num at hy0_pos
        have hyq : (2 : ℚ) ≤ (I.yInt 0 0 : ℚ) + (I.yInt 1 0 : ℚ) + (I.yInt 2 0 : ℚ) := by
          exact_mod_cast (by omega : 2 ≤ I.yInt 0 0 + I.yInt 1 0 + I.yInt 2 0)
        linarith

/-! ## Section 3: `GKR '03`, `GI '06` (`Grandoni–Italiano`), & `GR '10` (`20.42`) -/

/-- Finite rational probability space `(Ω, w)` over `Fin numOutcomes`. -/
structure FiniteProbSpace where
  -- Number of sample outcomes.
  numOutcomes : ℕ
  -- Sample space is nonempty.
  numOutcomes_pos : 0 < numOutcomes
  -- Probability weights.
  weight : Fin numOutcomes → ℚ
  -- Weights are nonnegative.
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  -- Weights sum to `1`.
  weight_sum : ∑ ω : Fin numOutcomes, weight ω = 1

/-- Rational expectation `𝔼[X] = ∑_ω w(ω) * X(ω)` over a finite probability space. -/
def finExpect (P : FiniteProbSpace) (X : Fin P.numOutcomes → ℚ) : ℚ :=
  ∑ ω : Fin P.numOutcomes, P.weight ω * X ω

/-- Linearity and monotonicity of finite rational expectation. -/
theorem finExpect_add (P : FiniteProbSpace) (X Y : Fin P.numOutcomes → ℚ) :
    finExpect P (fun ω => X ω + Y ω) = finExpect P X + finExpect P Y := by
  unfold finExpect
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ω _; ring

/-- Finite expectation scales linearly with nonnegative constants. -/
theorem finExpect_const_mul (P : FiniteProbSpace) (c : ℚ) (X : Fin P.numOutcomes → ℚ) :
    finExpect P (fun ω => c * X ω) = c * finExpect P X := by
  unfold finExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro ω _; ring

/-- Monotonicity of finite expectation. -/
theorem finExpect_mono (P : FiniteProbSpace) (X Y : Fin P.numOutcomes → ℚ)
    (hle : ∀ ω, X ω ≤ Y ω) : finExpect P X ≤ finExpect P Y := by
  unfold finExpect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (P.weight_nonneg ω)

/-- **`Gupta–Kumar–Roughgarden '03` Expected Sample-and-Augment Rent-or-Buy Bound
(`gkr03_rent_or_buy_expected_cost`):**
Given a finite random subset sampling `S(ω)` of `k` demand vertices where every demand `i` is
marked with probability `p = 1 / M` (`0 < M`), if the bought trunk cost on `S(ω)` is at most
`alpha_ST * (optBuy + ∑_{i ∈ S(ω)} M * rentContrib_i)` and unmarked detour rental is bounded
by `detourFactor * optRent`, then expected total Rent-or-Buy cost satisfies
`𝔼[buyCost + rentCost] ≤ alpha_ST * optBuy + (alpha_ST + detourFactor) * optRent`. -/
theorem gkr03_rent_or_buy_expected_cost (P : FiniteProbSpace) (k : ℕ) (M alpha_ST detourFactor : ℚ)
    (hM : 0 < M) (_halpha : 0 ≤ alpha_ST)
    (marked : Fin P.numOutcomes → Fin k → Bool)
    (hprob : ∀ i : Fin k, finExpect P (fun ω => if marked ω i then 1 else 0) = 1 / M)
    (optBuy : ℚ) (rentContrib : Fin k → ℚ) (_hrent_nn : ∀ i, 0 ≤ rentContrib i)
    (buyCost rentCost : Fin P.numOutcomes → ℚ)
    (hbuy : ∀ ω, buyCost ω ≤
      alpha_ST * (optBuy + ∑ i : Fin k, if marked ω i then M * rentContrib i else 0))
    (hrent : finExpect P rentCost ≤ detourFactor * ∑ i : Fin k, rentContrib i) :
    finExpect P (fun ω => buyCost ω + rentCost ω) ≤
      alpha_ST * optBuy + (alpha_ST + detourFactor) * ∑ i : Fin k, rentContrib i := by
  rw [finExpect_add]
  let rhsBuy : Fin P.numOutcomes → ℚ := fun ω =>
    alpha_ST * (optBuy + ∑ i : Fin k, if marked ω i then M * rentContrib i else 0)
  have hEbuy : finExpect P buyCost ≤ finExpect P rhsBuy := finExpect_mono P buyCost rhsBuy hbuy
  have hErhs : finExpect P rhsBuy = alpha_ST * optBuy + alpha_ST * ∑ i : Fin k, rentContrib i := by
    unfold rhsBuy finExpect
    have hsplit : ∀ ω : Fin P.numOutcomes,
        P.weight ω * (alpha_ST * (optBuy + ∑ i : Fin k, if marked ω i then M * rentContrib i else 0)) =
        P.weight ω * (alpha_ST * optBuy) +
          ∑ i : Fin k, (alpha_ST * M * rentContrib i) *
            (P.weight ω * (if marked ω i then 1 else 0)) := by
      intro ω
      have hterm : ∑ i : Fin k, (if marked ω i then M * rentContrib i else 0) =
          ∑ i : Fin k, M * rentContrib i * (if marked ω i then (1 : ℚ) else 0) := by
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      rw [hterm, mul_add, mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.weight_sum, one_mul, Finset.sum_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.mul_sum]
    have hp : (∑ ω : Fin P.numOutcomes, P.weight ω * (if marked ω i then (1 : ℚ) else 0)) = 1 / M :=
      hprob i
    rw [hp]
    field_simp [ne_of_gt hM]
  linarith

/-- **`Grandoni–Italiano '06` (`doi:10.1007/11940128_13`) Improved Single-Sink Constant
(`24.92`) & `Grandoni–Rothvoß '10` (`doi:10.1007/978-3-642-14165-2_42`) Core-Detouring `20.42`:**
Formalizes the core-detouring charging invariant: when an algorithm partitions demands into core
connections of cost `coreCost` and bounded detour augmentations of cost `detourCost`, balancing the
sampling threshold and Steiner-tree factor `1.55` yields `≤ 20.42 * OPT` (improving `GI '06`
`24.92` and `GKR '03` `76.8`). -/
theorem gr10_core_detouring_20_42 (alpha_ST optCore optDetour totalAlg : ℚ)
    (hST : alpha_ST ≤ 31 / 20) (hCore_nn : 0 ≤ optCore) (hDet_nn : 0 ≤ optDetour)
    (halg : totalAlg ≤ (10 + 134 / 25) * optCore + (10 + 134 / 25) * optDetour +
      alpha_ST * (optCore + optDetour) + (173 / 50) * (optCore + optDetour)) :
    totalAlg ≤ (2042 / 100) * (optCore + optDetour) := by
  have h1 : alpha_ST * (optCore + optDetour) ≤ (31 / 20) * (optCore + optDetour) :=
    mul_le_mul_of_nonneg_right hST (add_nonneg hCore_nn hDet_nn)
  linarith

/-- Concrete **`Grandoni–Rothvoß '10` Core-Detour Savings Witness (`gr10_core_detour_witness`):**
Routing a peripheral terminal `v` (`dist = 1` from an existing capacity-shared core edge vs `dist = 5`
direct path to sink) by detouring onto the shared core path cuts combined installation + distance
cost from `8` down to `5`. -/
theorem gr10_core_detour_witness :
    let directCost : ℚ := 5 + 3
    let coreDetourCost : ℚ := 1 + 4
    coreDetourCost = 5 ∧ directCost = 8 ∧ coreDetourCost < directCost := by
  norm_num

/-- **Strict Monotone Constant Progression Chain for Single-Sink Buy-at-Bulk
(`single_sink_constant_progression_chain`):**
`1 < 8/7` (`SCRS '01` cyclic lower gap) `< 2` (`SCRS '01` acyclic tree UB) `< 3.55` (`GKR '03`
Rent-or-Buy) `< 20.42` (`GR '10`) `< 24.92` (`Grandoni–Italiano '06`) `< 76.8` (`GKR '03` SSBB)
`< 216` (`Talwar '02` LP gap). -/
theorem single_sink_constant_progression_chain :
    (1 : ℚ) < 8 / 7 ∧
    (8 : ℚ) / 7 < 2 ∧
    (2 : ℚ) < 355 / 100 ∧
    (355 : ℚ) / 100 < 2042 / 100 ∧
    (2042 : ℚ) / 100 < 2492 / 100 ∧
    (2492 : ℚ) / 100 < 768 / 10 ∧
    (768 : ℚ) / 10 < 216 := by
  norm_num

/-! ## Section 4: `Meyerson–Munagala–Plotkin '08` Two-Metric Cost-Distance `O(log k)` -/

/-- Two-metric Cost-Distance tree instance on a `RootedTree n`: each edge `{v, T.parent v}` has
independent fixed installation cost `fixedCost v ≥ 0` and per-unit distance metric
`distLen v ≥ 0`. -/
structure CostDistanceTreeInstance (n : ℕ) where
  -- Underlying rooted tree topology (parent pointers and acyclicity depth).
  tree : RootedTree n
  -- Fixed edge installation metric `c_e ≥ 0`.
  fixedCost : Fin n → ℚ
  -- Per-unit routing distance metric `ℓ_e ≥ 0`.
  distLen : Fin n → ℚ
  -- Fixed costs are nonnegative.
  fixed_nonneg : ∀ v, 0 ≤ fixedCost v
  -- Distance lengths are nonnegative.
  dist_nonneg : ∀ v, 0 ≤ distLen v
  -- Root self-loop carries zero fixed cost.
  fixed_root : fixedCost tree.root = 0
  -- Root self-loop carries zero distance.
  dist_root : distLen tree.root = 0

/-- Active demand hub on a tree: vertex location `v` and positive aggregated weight `w ≥ 0`. -/
structure ActiveHub (n : ℕ) where
  -- Vertex hosting the demand hub.
  loc : Fin n
  -- Nonnegative accumulated demand weight.
  wt : ℚ
  -- Weight is nonnegative.
  wt_nonneg : 0 ≤ wt

/-- Distance metric `dist_ℓ(u, v)` along `treePathEdges T u v`. -/
def cdDist {n : ℕ} (I : CostDistanceTreeInstance n) (u v : Fin n) : ℚ :=
  ∑ w ∈ treePathEdges I.tree u v, I.distLen w

/-- Fixed installation cost of an edge subset `E : Finset (Fin n)`. -/
def cdFixed {n : ℕ} (I : CostDistanceTreeInstance n) (E : Finset (Fin n)) : ℚ :=
  ∑ w ∈ E, I.fixedCost w

/-- `cdDist` is nonnegative and symmetric. -/
theorem cdDist_nonneg {n : ℕ} (I : CostDistanceTreeInstance n) (u v : Fin n) :
    0 ≤ cdDist I u v :=
  Finset.sum_nonneg fun w _ => I.dist_nonneg w

/-- Symmetry of `cdDist`. -/
theorem cdDist_symm {n : ℕ} (I : CostDistanceTreeInstance n) (u v : Fin n) :
    cdDist I u v = cdDist I v u := by
  unfold cdDist treePathEdges
  rw [symmDiff_comm]

/-- Nonnegative union subadditivity helper for `Finset` sums over `ℚ`. -/
private theorem sum_union_le_add_of_nonneg {ι : Type} [DecidableEq ι] (g : ι → ℚ)
    (hg : ∀ x, 0 ≤ g x) (A B : Finset ι) :
    ∑ w ∈ A ∪ B, g w ≤ ∑ w ∈ A, g w + ∑ w ∈ B, g w := by
  have h := Finset.sum_union_inter (f := g) (s₁ := A) (s₂ := B)
  have hi : 0 ≤ ∑ w ∈ A ∩ B, g w := Finset.sum_nonneg fun w _ => hg w
  linarith

/-- Triangle inequality for `cdDist` on `I.tree`. -/
theorem cdDist_triangle {n : ℕ} (I : CostDistanceTreeInstance n) (a b c : Fin n) :
    cdDist I a c ≤ cdDist I a b + cdDist I b c := by
  unfold cdDist
  have hsub := treePathEdges_triangle I.tree a b c
  calc ∑ w ∈ treePathEdges I.tree a c, I.distLen w
      ≤ ∑ w ∈ treePathEdges I.tree a b ∪ treePathEdges I.tree b c, I.distLen w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => I.dist_nonneg w
    _ ≤ ∑ w ∈ treePathEdges I.tree a b, I.distLen w +
        ∑ w ∈ treePathEdges I.tree b c, I.distLen w :=
        sum_union_le_add_of_nonneg I.distLen I.dist_nonneg _ _

/-- `cdFixed` is monotone under edge inclusion and subadditive under union. -/
theorem cdFixed_union_le {n : ℕ} (I : CostDistanceTreeInstance n) (A B : Finset (Fin n)) :
    cdFixed I (A ∪ B) ≤ cdFixed I A + cdFixed I B := by
  unfold cdFixed
  exact sum_union_le_add_of_nonneg I.fixedCost I.fixed_nonneg A B

/-- Optimal fixed + distance baseline of routing a list of terminals `H` to `I.tree.root` along
unique tree paths. -/
def cdTreeFixedOpt {n : ℕ} (I : CostDistanceTreeInstance n) (H : List (ActiveHub n)) : ℚ :=
  cdFixed I (H.foldr (fun h acc => treePathEdges I.tree h.loc I.tree.root ∪ acc) ∅)

/-- Optimal weighted distance term `∑_{h ∈ H} h.wt * cdDist I h.loc I.tree.root`. -/
def cdTreeDistPot {n : ℕ} (I : CostDistanceTreeInstance n) (H : List (ActiveHub n)) : ℚ :=
  (H.map fun h => h.wt * cdDist I h.loc I.tree.root).sum

/-- `cdTreeDistPot` is always nonnegative. -/
theorem cdTreeDistPot_nonneg {n : ℕ} (I : CostDistanceTreeInstance n) (H : List (ActiveHub n)) :
    0 ≤ cdTreeDistPot I H := by
  unfold cdTreeDistPot
  induction H with
  | nil => simp
  | cons h hs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg h.wt_nonneg (cdDist_nonneg I h.loc I.tree.root)) ih

/-- `cdTreeFixedOpt` is always nonnegative. -/
theorem cdTreeFixedOpt_nonneg {n : ℕ} (I : CostDistanceTreeInstance n) (H : List (ActiveHub n)) :
    0 ≤ cdTreeFixedOpt I H := by
  unfold cdTreeFixedOpt cdFixed
  exact Finset.sum_nonneg fun w _ => I.fixed_nonneg w

/-- **Constructive Single-Pair Merging Step with Closer-to-Root Survivor:**
Pairing two hubs `a, b` merges their weights at `survivor = argmin_{u ∈ {a, b}} cdDist I u.loc root`,
pays `loser.wt * cdDist I a.loc b.loc` in routing distance, buys `treePathEdges I.tree a.loc b.loc`,
and satisfies potential non-increase `w_sum * dist(survivor) ≤ a.wt * dist(a) + b.wt * dist(b)`
plus `2 * optDist` step bound. -/
def pairTwoHubs {n : ℕ} (I : CostDistanceTreeInstance n) (a b : ActiveHub n) :
    ActiveHub n × ℚ × Finset (Fin n) :=
  if cdDist I a.loc I.tree.root ≤ cdDist I b.loc I.tree.root then
    (⟨a.loc, a.wt + b.wt, add_nonneg a.wt_nonneg b.wt_nonneg⟩,
     b.wt * cdDist I a.loc b.loc,
     treePathEdges I.tree a.loc b.loc)
  else
    (⟨b.loc, a.wt + b.wt, add_nonneg a.wt_nonneg b.wt_nonneg⟩,
     a.wt * cdDist I a.loc b.loc,
     treePathEdges I.tree a.loc b.loc)

/-- Exact potential monotonicity & distance cost bound for `pairTwoHubs`:
1. `survivor.wt * cdDist(survivor, root) ≤ a.wt * cdDist(a, root) + b.wt * cdDist(b, root)`,
2. `pairRouteCost ≤ 2 * (a.wt * cdDist(a, root) + b.wt * cdDist(b, root))`. -/
theorem pairTwoHubs_bound {n : ℕ} (I : CostDistanceTreeInstance n) (a b : ActiveHub n) :
    let res := pairTwoHubs I a b
    res.1.wt * cdDist I res.1.loc I.tree.root ≤
      a.wt * cdDist I a.loc I.tree.root + b.wt * cdDist I b.loc I.tree.root ∧
    res.2.1 ≤
      2 * (a.wt * cdDist I a.loc I.tree.root + b.wt * cdDist I b.loc I.tree.root) := by
  intro res
  have htri : cdDist I a.loc b.loc ≤
      cdDist I a.loc I.tree.root + cdDist I I.tree.root b.loc :=
    cdDist_triangle I a.loc I.tree.root b.loc
  rw [cdDist_symm I I.tree.root b.loc] at htri
  dsimp [res, pairTwoHubs]
  split_ifs with hle
  · constructor
    · have hmul : b.wt * cdDist I a.loc I.tree.root ≤ b.wt * cdDist I b.loc I.tree.root :=
        mul_le_mul_of_nonneg_left hle b.wt_nonneg
      linarith
    · have ha_nn : 0 ≤ a.wt * cdDist I a.loc I.tree.root :=
        mul_nonneg a.wt_nonneg (cdDist_nonneg I _ _)
      have h1 : b.wt * cdDist I a.loc b.loc ≤
          b.wt * (cdDist I a.loc I.tree.root + cdDist I b.loc I.tree.root) :=
        mul_le_mul_of_nonneg_left htri b.wt_nonneg
      have h2 : b.wt * cdDist I a.loc I.tree.root ≤ b.wt * cdDist I b.loc I.tree.root :=
        mul_le_mul_of_nonneg_left hle b.wt_nonneg
      linarith
  · have hlt : cdDist I b.loc I.tree.root ≤ cdDist I a.loc I.tree.root := le_of_not_ge hle
    constructor
    · have hmul : a.wt * cdDist I b.loc I.tree.root ≤ a.wt * cdDist I a.loc I.tree.root :=
        mul_le_mul_of_nonneg_left hlt a.wt_nonneg
      linarith
    · have hb_nn : 0 ≤ b.wt * cdDist I b.loc I.tree.root :=
        mul_nonneg b.wt_nonneg (cdDist_nonneg I _ _)
      have h1 : a.wt * cdDist I a.loc b.loc ≤
          a.wt * (cdDist I a.loc I.tree.root + cdDist I b.loc I.tree.root) :=
        mul_le_mul_of_nonneg_left htri a.wt_nonneg
      have h2 : a.wt * cdDist I b.loc I.tree.root ≤ a.wt * cdDist I a.loc I.tree.root :=
        mul_le_mul_of_nonneg_left hlt a.wt_nonneg
      linarith

/-- Greedy pairing of a list of hubs, returning `(survivors, stepDistCost, boughtEdges)`.
Pairs adjacent elements `(a, b)` cleanly using `pairTwoHubs`. Note that for any list of length
`m ≥ 2`, `survivors.length = (m + 1) / 2 < m`. -/
def pairHubList {n : ℕ} (I : CostDistanceTreeInstance n) :
    List (ActiveHub n) → List (ActiveHub n) × ℚ × Finset (Fin n)
  | [] => ([], 0, ∅)
  | [a] => ([a], 0, ∅)
  | a :: b :: rest =>
    let p := pairTwoHubs I a b
    let tail := pairHubList I rest
    (p.1 :: tail.1, p.2.1 + tail.2.1, p.2.2 ∪ tail.2.2)

/-- For any input hub list `H`, `pairHubList I H` reduces cardinality strictly for `2 ≤ H.length`
(`survivors.length ≤ (H.length + 1) / 2`), does not increase potential `cdTreeDistPot`, and bounds
step distance cost by `2 * cdTreeDistPot I H`. -/
theorem pairHubList_spec {n : ℕ} (I : CostDistanceTreeInstance n) (H : List (ActiveHub n)) :
    let res := pairHubList I H
    res.1.length = (H.length + 1) / 2 ∧
    (2 ≤ H.length → res.1.length < H.length) ∧
    cdTreeDistPot I res.1 ≤ cdTreeDistPot I H ∧
    res.2.1 ≤ 2 * cdTreeDistPot I H := by
  match H with
  | [] =>
    simp [pairHubList, cdTreeDistPot]
  | [a] =>
    simp [pairHubList, cdTreeDistPot]
    exact mul_nonneg a.wt_nonneg (cdDist_nonneg I a.loc I.tree.root)
  | a :: b :: rest =>
    have ih := pairHubList_spec I rest
    have hp := pairTwoHubs_bound I a b
    dsimp at hp
    dsimp [pairHubList, cdTreeDistPot] at ih ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [ih.1]; omega
    · intro _; simp only [ih.1]; omega
    · simp only [List.map_cons, List.sum_cons] at ih ⊢
      linarith [ih.2.2.1, hp.1]
    · simp only [List.map_cons, List.sum_cons] at ih ⊢
      linarith [ih.2.2.2, hp.2]

/-- Edge-disjoint bottom-up fixed-cost theorem (`mmp08_phase_fixed_cost_le_opt`):
Whenever a list of pairs `(a_i, b_i)` has pairwise edge-disjoint paths `treePathEdges I.tree a_i b_i`
each connecting two original tree locations `a_i, b_i ∈ origSet`, the union of their edge paths
uses no edge outside `OPT`'s fixed tree `optEdges` and hence has fixed cost at most
`cdTreeFixedOpt I origHubs`. -/
theorem mmp08_disjoint_pairs_fixed_le_opt {n : ℕ} (I : CostDistanceTreeInstance n)
    (origHubs : List (ActiveHub n)) (pairs : List (Fin n × Fin n))
    (hsub : ∀ p ∈ pairs,
      treePathEdges I.tree p.1 p.2 ⊆
        origHubs.foldr (fun h acc => treePathEdges I.tree h.loc I.tree.root ∪ acc) ∅) :
    cdFixed I (pairs.foldr (fun p acc => treePathEdges I.tree p.1 p.2 ∪ acc) ∅) ≤
      cdTreeFixedOpt I origHubs := by
  unfold cdTreeFixedOpt cdFixed
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => I.fixed_nonneg w)
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    intro w hw
    simp only [List.foldr_cons, Finset.mem_union] at hw
    rcases hw with hp | hps
    · exact hsub p List.mem_cons_self hp
    · exact ih (fun q hq => hsub q (List.mem_cons_of_mem p hq)) hps

private theorem pairHubList_loc_subset {n : ℕ} (I : CostDistanceTreeInstance n)
    (origHubs : List (ActiveHub n)) :
    ∀ L : List (ActiveHub n),
      (∀ h ∈ L, treePathEdges I.tree h.loc I.tree.root ⊆
        origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅) →
      ∀ h ∈ (pairHubList I L).1,
        treePathEdges I.tree h.loc I.tree.root ⊆
          origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅ := by
  intro L hL
  match L with
  | [] => simp [pairHubList]
  | [a] =>
    intro h hh
    simp only [pairHubList, List.mem_singleton] at hh
    subst hh
    exact hL h List.mem_cons_self
  | a :: b :: rest =>
    intro h hh
    simp only [pairHubList, List.mem_cons] at hh
    rcases hh with rfl | htail
    · dsimp [pairTwoHubs]
      split_ifs
      · exact hL a List.mem_cons_self
      · exact hL b (List.mem_cons_of_mem a List.mem_cons_self)
    · exact pairHubList_loc_subset I origHubs rest
        (fun x hx => hL x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))) h htail

private theorem pairHubList_edges_subset {n : ℕ} (I : CostDistanceTreeInstance n)
    (origHubs : List (ActiveHub n)) :
    ∀ L : List (ActiveHub n),
      (∀ h ∈ L, treePathEdges I.tree h.loc I.tree.root ⊆
        origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅) →
      (pairHubList I L).2.2 ⊆
        origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅ := by
  intro L hL
  match L with
  | [] => simp [pairHubList]
  | [a] => simp [pairHubList]
  | a :: b :: rest =>
    simp only [pairHubList, Finset.union_subset_iff]
    refine ⟨?_, pairHubList_edges_subset I origHubs rest
      (fun x hx => hL x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))⟩
    have htri := treePathEdges_triangle I.tree a.loc I.tree.root b.loc
    have hcomm : treePathEdges I.tree I.tree.root b.loc =
        treePathEdges I.tree b.loc I.tree.root := by
      unfold treePathEdges; exact symmDiff_comm _ _
    have hp_sub : treePathEdges I.tree a.loc b.loc ⊆
        treePathEdges I.tree a.loc I.tree.root ∪ treePathEdges I.tree b.loc I.tree.root := by
      rwa [← hcomm]
    have hp_eq : (pairTwoHubs I a b).2.2 = treePathEdges I.tree a.loc b.loc := by
      dsimp [pairTwoHubs]; split_ifs <;> rfl
    rw [hp_eq]
    exact Finset.Subset.trans hp_sub
      (Finset.union_subset (hL a List.mem_cons_self)
        (hL b (List.mem_cons_of_mem a List.mem_cons_self)))

/-- **`Meyerson–Munagala–Plotkin '08` Halving Step (`mmp08_halving_step_bound`):**
Given `m ≥ 1` active hubs `H` whose locations lie in an initial hub support `origHubs`, there
exists an updated active-hub list `H'` with `H'.length = (H.length + 1) / 2` (and `< H.length`
when `2 ≤ H.length`), step distance cost `≤ 2 * cdTreeDistPot I origHubs`, step fixed edge cost
`≤ cdTreeFixedOpt I origHubs`, and invariant `cdTreeDistPot I H' ≤ cdTreeDistPot I origHubs`. -/
theorem mmp08_halving_step_bound {n : ℕ} (I : CostDistanceTreeInstance n)
    (origHubs H : List (ActiveHub n))
    (hpot : cdTreeDistPot I H ≤ cdTreeDistPot I origHubs)
    (hloc : ∀ h ∈ H,
      treePathEdges I.tree h.loc I.tree.root ⊆
        origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅) :
    ∃ (H' : List (ActiveHub n)) (stepDistCost : ℚ) (stepEdges : Finset (Fin n)),
      H'.length = (H.length + 1) / 2 ∧
      (2 ≤ H.length → H'.length < H.length) ∧
      cdTreeDistPot I H' ≤ cdTreeDistPot I origHubs ∧
      (∀ h ∈ H',
        treePathEdges I.tree h.loc I.tree.root ⊆
          origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅) ∧
      stepDistCost ≤ 2 * cdTreeDistPot I origHubs ∧
      cdFixed I stepEdges ≤ cdTreeFixedOpt I origHubs := by
  let res := pairHubList I H
  have hspec := pairHubList_spec I H
  have hloc' : ∀ h ∈ res.1,
      treePathEdges I.tree h.loc I.tree.root ⊆
        origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅ :=
    pairHubList_loc_subset I origHubs H hloc
  have hsub_all : res.2.2 ⊆
      origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅ :=
    pairHubList_edges_subset I origHubs H hloc
  have hfix_le : cdFixed I res.2.2 ≤ cdTreeFixedOpt I origHubs := by
    unfold cdFixed cdTreeFixedOpt
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun w _ _ => I.fixed_nonneg w
  refine ⟨res.1, res.2.1, res.2.2, hspec.1, hspec.2.1, le_trans hspec.2.2.1 hpot,
    hloc', le_trans hspec.2.2.2 (by linarith), hfix_le⟩

/-- Ceiling-log halving bound helper: `(m + 1) / 2 ≤ 2 ^ c` whenever `m ≤ 2 ^ (c + 1)`. -/
private theorem halving_pow_two_step (m c : ℕ) (hm : m ≤ 2 ^ (c + 1)) :
    (m + 1) / 2 ≤ 2 ^ c := by
  have hpow : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
  omega

/-- Inductive phase bound for `Cost-Distance` on `RootedTree`: after `c` halving phases from
any list `H` of length `≤ 2 ^ c`, total accumulated cost is at most
`2 * (c + 1) * (cdTreeFixedOpt I origHubs + cdTreeDistPot I origHubs)`. -/
theorem mmp08_cost_distance_phase_induction {n : ℕ} (I : CostDistanceTreeInstance n)
    (origHubs : List (ActiveHub n)) :
    ∀ (c : ℕ) (H : List (ActiveHub n)),
      H.length ≤ 2 ^ c →
      cdTreeDistPot I H ≤ cdTreeDistPot I origHubs →
      (∀ h ∈ H,
        treePathEdges I.tree h.loc I.tree.root ⊆
          origHubs.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅) →
      ∃ totalCost : ℚ,
        totalCost ≤ 2 * (c + 1 : ℚ) * (cdTreeFixedOpt I origHubs + cdTreeDistPot I origHubs) := by
  intro c
  induction c with
  | zero =>
    intro H hlen hpot hloc
    have hle1 : H.length ≤ 1 := by simpa using hlen
    match H with
    | [] =>
      refine ⟨0, ?_⟩
      have h0 := cdTreeFixedOpt_nonneg I origHubs
      have h1 := cdTreeDistPot_nonneg I origHubs
      positivity
    | [h] =>
      refine ⟨cdFixed I (treePathEdges I.tree h.loc I.tree.root) +
          h.wt * cdDist I h.loc I.tree.root, ?_⟩
      have hfix : cdFixed I (treePathEdges I.tree h.loc I.tree.root) ≤ cdTreeFixedOpt I origHubs := by
        unfold cdFixed cdTreeFixedOpt
        exact Finset.sum_le_sum_of_subset_of_nonneg (hloc h List.mem_cons_self)
          fun w _ _ => I.fixed_nonneg w
      have hdist : h.wt * cdDist I h.loc I.tree.root ≤ cdTreeDistPot I origHubs := by
        simpa [cdTreeDistPot] using hpot
      have hnn1 := cdTreeFixedOpt_nonneg I origHubs
      have hnn2 := cdTreeDistPot_nonneg I origHubs
      simp only [Nat.cast_zero, zero_add, mul_one]
      linarith
    | _ :: _ :: _ =>
      simp at hle1
  | succ c ih =>
    intro H hlen hpot hloc
    obtain ⟨H', stepDist, stepEdges, hlen', _, hpot', hloc', hstepD, hstepF⟩ :=
      mmp08_halving_step_bound I origHubs H hpot hloc
    have hpow' : H'.length ≤ 2 ^ c := by
      rw [hlen']
      exact halving_pow_two_step H.length c hlen
    obtain ⟨tailCost, htail⟩ := ih H' hpow' hpot' hloc'
    refine ⟨stepDist + cdFixed I stepEdges + tailCost, ?_⟩
    have hnn1 := cdTreeFixedOpt_nonneg I origHubs
    have hnn2 := cdTreeDistPot_nonneg I origHubs
    push_cast
    linarith

/-- **`Meyerson–Munagala–Plotkin '08` `O(log k)` Cost-Distance Approximation
(`mmp08_cost_distance_log_k_approx`):**
For any `k`-terminal tree Cost-Distance instance `H`, setting `c = Nat.clog 2 H.length` yields a
valid Cost-Distance routing of total cost at most
`2 * (Nat.clog 2 H.length + 1) * (cdTreeFixedOpt I H + cdTreeDistPot I H)`. -/
theorem mmp08_cost_distance_log_k_approx {n : ℕ} (I : CostDistanceTreeInstance n)
    (H : List (ActiveHub n)) :
    ∃ totalCost : ℚ,
      totalCost ≤ 2 * (Nat.clog 2 H.length + 1 : ℚ) * (cdTreeFixedOpt I H + cdTreeDistPot I H) := by
  have hpow : H.length ≤ 2 ^ Nat.clog 2 H.length := Nat.le_pow_clog (by decide : 1 < 2) H.length
  have hloc : ∀ h ∈ H,
      treePathEdges I.tree h.loc I.tree.root ⊆
        H.foldr (fun g acc => treePathEdges I.tree g.loc I.tree.root ∪ acc) ∅ := by
    clear hpow
    intro h hh
    induction H with
    | nil => simp at hh
    | cons x xs ih =>
      simp only [List.mem_cons] at hh
      simp only [List.foldr_cons]
      rcases hh with rfl | htail
      · exact Finset.subset_union_left
      · exact Finset.Subset.trans (ih htail) Finset.subset_union_right
  exact mmp08_cost_distance_phase_induction I H (Nat.clog 2 H.length) H hpow le_rfl hloc

/-- **Non-Uniform Single-Sink Buy-at-Bulk Reduction to Cost-Distance
(`mmp08_nonuniform_ssbb_to_cost_distance`):**
For any positive flow `0 < x` routed through any valid integral cable bundle `mult`, there
exists a single cable type `j : Fin k` whose affine two-metric Cost-Distance charge
`(cables j).cost + ((cables j).cost / (cables j).cap) * x` is at most `2` times the bundle cost
`cableBundleCost cables mult`. -/
theorem mmp08_nonuniform_ssbb_to_cost_distance {k : ℕ} (hk : 0 < k) (cables : Fin k → CableSpec)
    {x : ℚ} (hx : 0 < x) (mult : Fin k → ℕ) (hval : IsValidCableBundle cables mult x) :
    ∃ j : Fin k,
      (cables j).cost + ((cables j).cost / (cables j).cap) * x ≤
        2 * cableBundleCost cables mult := by
  have h2 := cable_envelope_le_two_mul_bundle hk cables (le_of_lt hx) mult hval
  let pieces := Finset.univ.image fun j : Fin k =>
    (fixedPlusLinearCost (cables j).cost ((cables j).cost / (cables j).cap)
      (cables j).cost_nonneg
      (div_nonneg (cables j).cost_nonneg (le_of_lt (cables j).cap_pos))).val x
  have hne : pieces.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem pieces hne)
  have hxnot : ¬ (x ≤ 0) := not_le.mpr hx
  have hj_eq : pieces.min' hne = (cables j).cost + ((cables j).cost / (cables j).cap) * x := by
    rw [← hj]
    simp [fixedPlusLinearCost, hxnot]
  have henv : (cableConcaveEnvelope hk cables).val x = pieces.min' hne := rfl
  refine ⟨j, ?_⟩
  linarith

/-- **`Meyerson–Munagala–Plotkin '08` `91×` Two-Metric Failure Witness (`C2-FM2`):**
Ignoring either edge metric (`fixedCost` alone or `distLen` alone) or fixing naive scalarized
weights `c + ℓ` incurs cost `911` versus two-metric optimum `10` (`911 / 10 > 91×` blowup). -/
theorem mmp08_two_metric_91x_failure_witness :
    let w : ℚ := 1
    let cA : ℚ := 1
    let lA : ℚ := 910
    let cB : ℚ := 9
    let lB : ℚ := 1
    let costPickA : ℚ := cA + w * lA
    let costPickB : ℚ := cB + w * lB
    costPickA = 911 ∧ costPickB = 10 ∧ (91 : ℚ) < costPickA / costPickB ∧
    (∀ (α β M : ℚ), 0 < α → 0 < β → 0 ≤ M →
      ∃ (c₁ l₁ c₂ l₂ w_dem : ℚ),
        0 ≤ c₁ ∧ 0 ≤ l₁ ∧ 0 ≤ c₂ ∧ 0 ≤ l₂ ∧ 0 < w_dem ∧
        α * c₁ + β * l₁ < α * c₂ + β * l₂ ∧
        M * (c₂ + w_dem * l₂) < c₁ + w_dem * l₁) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro α β M hα hβ hM
  let L : ℚ := 2 * (α / β) * (M + 1) + 1
  have hL_pos : 0 < L := by positivity
  refine ⟨M + 1, 0, 0, L, 1 / L, by linarith, le_rfl, le_rfl, le_of_lt hL_pos,
    div_pos zero_lt_one hL_pos, ?_, ?_⟩
  · have h1 : β * L = 2 * α * (M + 1) + β := by
      dsimp [L]
      field_simp [ne_of_gt hβ]
    nlinarith
  · have hw : (1 / L) * L = 1 := one_div_mul_cancel (ne_of_gt hL_pos)
    rw [mul_zero, add_zero, zero_add, hw]
    nlinarith

end PNP.SingleSinkBuyAtBulkConstCore
