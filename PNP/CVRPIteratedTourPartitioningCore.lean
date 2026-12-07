/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Nodup
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated Tour Partitioning (`ITP`), Radial & TSP Lower Bounds, & Bounded-Capacity `CVRP` Core

This module formalizes the foundational metric-routing lower bounds and tour-partitioning
approximation theorems for the Capacitated Vehicle Routing Problem (`CVRP`):

1. **Metric Spaces, Depot-Anchored Routes, Customer-Only Cycles, & Shortcutting (`Section 1`):**
   - Defines symmetric metric spaces `CVRPMetric n` over `Fin (n + 1)` (depot `0`, customers
     `c.succ` for `c : Fin n`), depot-returning routes `routeLen`, internal-edge vs. depot-leg
     decomposition (`routeLen_eq_depotLegs_add_internalLen`), full Hamiltonian tours `fullTourLen`,
     depot-anchored open tours `openTourLen`, and **customer-only cycle tours** `custCycleLen`
     omitting the depot.
   - Proves the single-route triangle bound `2 * d(0, c) ≤ routeLen d R`
     (`two_mul_depot_dist_le_routeLen`), metric walk shortcutting (`closedWalk_shortcut_to_perm`),
     `OPT_TSP ≤ OPT_CVRP` (`hrk85_opt_tsp_le_cvrp`), and `L(τ_C) ≤ OPT_TSP`
     (`customerCycle_le_fullTour`).
2. **`Dantzig–Ramser '59` / `Haimovich–Rinnooy Kan '85` Radial Lower Bound & Exact `Q`-Shift
   Cyclic `ITP` Averaging (`Section 2`):**
   - Proves the general splittable radial lower bound `(2 / Q) ∑ dem(v) d(0, v) ≤ OPT`
     (`hrk85_radial_lower_bound_splittable`) and its unit-demand specialization
     (`hrk85_radial_lower_bound_unit`).
   - Proves the exact `Q`-shift cyclic averaging identity over a customer-only cycle `τ_C`:
     `Avg_ITP = (1 - 1/Q) L(τ_C) + (2/Q) ∑ d(0, v)` (`hrk85_exact_q_shift_cyclic_average`),
     yielding a best-shift `ITP` solution within `(1 + (1 - 1/Q) α) OPT`
     (`hrk85_cyclic_itp_approx_bound`).
3. **`Altinkemer–Gavish '90` Arbitrary-Demand Splittable `ITP` & `Altinkemer–Gavish '87`
   Bounded-Capacity Unsplittable `(1 - 2/Q) α + 2 = α + 2 - 2α/Q` (`Section 3`):**
   - Proves the exact divisibility-free `Q`-shift path-`ITP` identity over arbitrary non-empty
     sequences (`ag90_path_q_shift_exact_average`) and lifts it via demand expansion to arbitrary
     integer demands `dem : Fin n → ℕ` (`ag90_splittable_itp_approx_bound`, achieving
     `1 + (1 - 1/Q) α`).
   - Proves `Altinkemer–Gavish '87` for every even capacity `Q = 2H ≥ 2` and arbitrary unsplittable
     integer demands `1 ≤ dem v ≤ Q` (`ag87_unsplittable_bounded_capacity_approx`): splitting
     heavy clients (`dem v > H`) from light clients (`dem v ≤ H`) and applying `H`-capacity
     shifted `ITP` with boundary-client absorption yields an unsplittable solution of cost at most
     `((1 - 2/Q) α + 2) OPT = (α + 2 - 2α/Q) OPT` — attaining `2` at `α = 3/2, Q = 2` vs. the
     asymptotic limit `α + 2 = 7/2` (`ag87_q2_exact_two_vs_asymptotic`).
4. **`Bompadre–Dror–Orlin '06` Radial-Internal Slack & `Ω(1/Q^3)` Improvement (`Section 4`):**
   - Proves the strengthened internal-edge radial lower bound
     `RadialLB + (2 / Q) L_int ≤ OPT` (`bdo06_radial_internal_slack_lb`), shift-variance slack
     `min_s ITP(s) ≤ Avg_ITP - Δ / (Q - 1)` (`bdo06_min_shift_vs_avg_slack`), the `Ω(1/Q^3)`
     improvement dichotomy (`bdo06_cubic_slack_dichotomy`), and the exact star-cluster witness
     (`bdo06_star_cluster_shift_slack_witness`).
5. **Exact `7`-Node Shortest-Path Metric Witness (`Q = 3`, `OPT = 30`) & Non-Metric `101/3`
   Counterexample (`Section 5`):**
   - Verifies on an explicit `7`-node shortest-path metric (`Q = 3`) that `OPT_CVRP = 30` (via an
     exact LP dual certificate `φ ∈ {4, 6}`), `RadialLB = 22 ≤ 30`, `OPT_TSP = 21 ≤ 30` (via
     bipartite path parity), customer-only `L(τ_C) = 12 ≤ 21`, and `Avg_ITP = (1 - 1/3) · 12 +
     (2/3) · 33 = 30 ≤ (5/3) · 30` (`cvrp7_complete_witness`).
   - Exhibits a symmetric positive `4`-node non-metric counterexample proving triangle inequality is
     strictly necessary for `OPT_TSP ≤ OPT_CVRP`, with `OPT_CVRP = 6`, `OPT_TSP = 202`, and exact
     ratio `OPT_TSP / OPT_CVRP = 101 / 3` (`nonMetric4_tsp_over_cvrp_counterexample`).

## Literature & Prior-Art Deductions

- George B. Dantzig and John H. Ramser (1959), *"The Truck Dispatching Problem"*, *Management
  Science* 6(1):80–91, `doi:10.1287/mnsc.6.1.80`.
- M. Haimovich and A. H. G. Rinnooy Kan (1985), *"Bounds and Heuristics for Capacitated Routing
  Problems"*, *Mathematics of Operations Research* 10(4):527–542, `doi:10.1287/moor.10.4.527`.
- Kemal Altinkemer and Bezalel Gavish (1987), *"Heuristics for unequal weight delivery problems
  with a fixed error guarantee"*, *Operations Research Letters* 6(4):149–158,
  `doi:10.1016/0167-6377(87)90012-5`.
- Kemal Altinkemer and Bezalel Gavish (1990), *"Heuristics for Delivery Problems with Constant
  Error Guarantees"*, *Transportation Science* 24(4):294–297, `doi:10.1287/trsc.24.4.294`.
- Agustín Bompadre, Moshe Dror, and James B. Orlin (2006), *"Improved bounds for vehicle routing
  solutions"*, *Discrete Optimization* 3(4):299–316, `doi:10.1016/j.disopt.2006.04.002`.
- External Lean 4 libraries credited and strictly deducted:
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`): `VehicleRouting/Capacitated.lean`,
    `VehicleRouting.lean`, and `RouteNeighborhoods.lean` (data-structure carriers and empty-route
    invariances only; no approximation or hardness proofs).
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `398e3c3677d0b7ad804cbe247d1529e838b1a9ee`): `MetricTSP.lean` and
    `FixedRouteFeasibility.lean`.
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `92616e32c88362340207ec6be0285ea9e8b17b5b`): `Christofides.lean`.
  * `https://github.com/mahdi-jfri/MetricTSPBelow3Over2` (commit
    `46e728bc332b8c1226ac46e453ef138f6aeef9f8`): `MetricTSP/Final/Main.lean`.
-/

set_option autoImplicit false

namespace PNP.CVRPIteratedTourPartitioningCore

open scoped BigOperators
open Finset

/-! ## Section 1: Metric Spaces, Routes, Customer-Only Cycles, & Metric Shortcutting -/

/-- Helper reindexing a rational `List.map` sum into a finite `Fin l.length` sum. -/
theorem list_map_sum_eq_fin_sum {α : Type} (f : α → ℚ) (l : List α) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem]
    exact congrArg (f a + ·) ih

/-- Sum of element counts over `Fin n` equals the list length. -/
theorem sum_count_fin_eq_length {n : ℕ} (l : List (Fin n)) :
    ∑ c : Fin n, l.count c = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 : ∑ c : Fin n, (if a == c then 1 else 0) = 1 := by
      have hfun : (fun c : Fin n => if a == c then (1 : ℕ) else 0) =
          (fun c : Fin n => if c = a then 1 else 0) := by
        funext c
        by_cases hca : c = a
        · subst hca; simp
        · have hb : (a == c) = false := beq_false_of_ne (Ne.symm hca)
          simp [hca, hb]
      rw [hfun, Finset.sum_ite_eq']
      simp
    omega

/-- A finite symmetric rational metric space on `n + 1` vertices where `0` is the depot and
`c.succ` (`c : Fin n`) represents customer `c`. -/
structure CVRPMetric (n : ℕ) where
  -- Pairwise travel distance function on depot `0` and customers `1, ..., n`.
  d : Fin (n + 1) → Fin (n + 1) → ℚ
  -- Every distance is nonnegative.
  nonneg : ∀ u v, 0 ≤ d u v
  -- Self-distance vanishes.
  self_zero : ∀ u, d u u = 0
  -- Distances are symmetric.
  symm : ∀ u v, d u v = d v u
  -- Metric triangle inequality.
  triangle : ∀ u v w, d u w ≤ d u v + d v w

/-- Length of the customer-to-customer open path starting at `u` and visiting `cs` in order. -/
def pathLen {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ) : Fin n → List (Fin n) → ℚ
  | _, [] => 0
  | u, v :: vs => d u.succ v.succ + pathLen d v vs

/-- Final customer visited on the non-empty path starting at `u` followed by `cs`. -/
def lastCust {n : ℕ} : Fin n → List (Fin n) → Fin n
  | u, [] => u
  | _, v :: vs => lastCust v vs

/-- Total length of a single depot-returning vehicle route `0 → c₁ → ... → cₖ → 0`. -/
def routeLen {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ) : List (Fin n) → ℚ
  | [] => 0
  | c :: cs => d 0 c.succ + pathLen d c cs + d (lastCust c cs).succ 0

/-- Sum of the two depot-incident legs `d(0, c₁) + d(cₖ, 0)` of a route (`0` if empty). -/
def routeDepotLegs {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ) : List (Fin n) → ℚ
  | [] => 0
  | c :: cs => d 0 c.succ + d (lastCust c cs).succ 0

/-- Sum of internal customer-to-customer edge lengths along a route (`0` if length `≤ 1`). -/
def routeInternalLen {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ) : List (Fin n) → ℚ
  | [] => 0
  | c :: cs => pathLen d c cs

/-- Total length of a list of vehicle routes. -/
def totalRouteLen {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ) (routes : List (List (Fin n))) : ℚ :=
  (routes.map (routeLen d)).sum

/-- Total internal customer-to-customer edge length across a list of routes. -/
def totalInternalLen {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ)
    (routes : List (List (Fin n))) : ℚ :=
  (routes.map (routeInternalLen d)).sum

/-- Total depot-incident leg length across a list of routes. -/
def totalDepotLegs {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ)
    (routes : List (List (Fin n))) : ℚ :=
  (routes.map (routeDepotLegs d)).sum

/-- Exact decomposition of a single route length into depot legs plus internal path length. -/
theorem routeLen_eq_depotLegs_add_internalLen {n : ℕ}
    (d : Fin (n + 1) → Fin (n + 1) → ℚ) (R : List (Fin n)) :
    routeLen d R = routeDepotLegs d R + routeInternalLen d R := by
  cases R with
  | nil => simp [routeLen, routeDepotLegs, routeInternalLen]
  | cons c cs =>
    simp only [routeLen, routeDepotLegs, routeInternalLen]
    ring

/-- Exact decomposition of total route length into depot legs plus internal edge length. -/
theorem totalRouteLen_eq_depotLegs_add_internalLen {n : ℕ}
    (d : Fin (n + 1) → Fin (n + 1) → ℚ) (routes : List (List (Fin n))) :
    totalRouteLen d routes = totalDepotLegs d routes + totalInternalLen d routes := by
  induction routes with
  | nil => simp [totalRouteLen, totalDepotLegs, totalInternalLen]
  | cons R Rs ih =>
    simp only [totalRouteLen, totalDepotLegs, totalInternalLen, List.map_cons, List.sum_cons] at ih ⊢
    rw [routeLen_eq_depotLegs_add_internalLen]
    linarith

/-- Nonnegativity of `pathLen` under a metric. -/
theorem pathLen_nonneg {n : ℕ} (M : CVRPMetric n) (u : Fin n) (cs : List (Fin n)) :
    0 ≤ pathLen M.d u cs := by
  induction cs generalizing u with
  | nil => simp [pathLen]
  | cons v vs ih =>
    simp only [pathLen]
    exact add_nonneg (M.nonneg _ _) (ih v)

/-- Nonnegativity of `routeLen` under a metric. -/
theorem routeLen_nonneg {n : ℕ} (M : CVRPMetric n) (R : List (Fin n)) :
    0 ≤ routeLen M.d R := by
  cases R with
  | nil => simp [routeLen]
  | cons c cs =>
    simp only [routeLen]
    linarith [M.nonneg 0 c.succ, pathLen_nonneg M c cs, M.nonneg (lastCust c cs).succ 0]

/-- Nonnegativity of `routeInternalLen` under a metric. -/
theorem routeInternalLen_nonneg {n : ℕ} (M : CVRPMetric n) (R : List (Fin n)) :
    0 ≤ routeInternalLen M.d R := by
  cases R with
  | nil => simp [routeInternalLen]
  | cons c cs => exact pathLen_nonneg M c cs

/-- Triangle-inequality bound from start `u` to any vertex `x` visited on `u :: cs`, plus from `x`
to `lastCust u cs`: `d(u, x) + d(x, last) ≤ pathLen d u cs`. -/
theorem pathLen_ge_split {n : ℕ} (M : CVRPMetric n) (u : Fin n) (cs : List (Fin n))
    {x : Fin n} (hx : x ∈ u :: cs) :
    M.d u.succ x.succ + M.d x.succ (lastCust u cs).succ ≤ pathLen M.d u cs := by
  induction cs generalizing u x with
  | nil =>
    simp only [List.mem_singleton] at hx
    subst hx
    simp [lastCust, pathLen, M.self_zero]
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hsub := ih v (List.mem_cons_self ..)
      simp only [M.self_zero, zero_add] at hsub
      simp only [pathLen, lastCust, M.self_zero, zero_add]
      linarith [M.triangle x.succ v.succ (lastCust v vs).succ]
    · have hsub := ih v hmem
      simp only [pathLen, lastCust]
      linarith [M.triangle u.succ v.succ x.succ]

/-- **Single-Route Radial Triangle Inequality (`two_mul_depot_dist_le_routeLen`):**
for any metric `M`, route `R`, and customer `c ∈ R`, `2 * d(0, c) ≤ routeLen M.d R`. -/
theorem two_mul_depot_dist_le_routeLen {n : ℕ} (M : CVRPMetric n) (R : List (Fin n))
    {c : Fin n} (hc : c ∈ R) :
    2 * M.d 0 c.succ ≤ routeLen M.d R := by
  cases R with
  | nil => simp at hc
  | cons u cs =>
    have hsp := pathLen_ge_split M u cs hc
    have h1 := M.triangle 0 u.succ c.succ
    have h2 := M.triangle c.succ (lastCust u cs).succ 0
    have hsym := M.symm c.succ 0
    simp only [routeLen]
    linarith

/-- Next cyclic index on `Fin m` (`m > 0`). -/
def nextMod {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

/-- Length of a full Hamiltonian cycle `π : Equiv.Perm (Fin (n + 1))` visiting depot `0` and all
`n` customers. -/
def fullTourLen {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ)
    (π : Equiv.Perm (Fin (n + 1))) : ℚ :=
  ∑ i : Fin (n + 1), d (π i) (π (nextMod (Nat.succ_pos n) i))

/-- Length of a **customer-only cycle tour** `τ_C : Equiv.Perm (Fin n)` omitting the depot `0`. -/
def custCycleLen {n : ℕ} (hn : 0 < n) (d : Fin (n + 1) → Fin (n + 1) → ℚ)
    (τ : Equiv.Perm (Fin n)) : ℚ :=
  ∑ i : Fin n, d (τ i).succ (τ (nextMod hn i)).succ

/-- Length of a depot-anchored open tour `0 → τ(0) → τ(1) → ... → τ(n-1) → 0` visiting all `n`
customers in the order `τ : Equiv.Perm (Fin n)`. -/
def openTourLen {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ)
    (τ : Equiv.Perm (Fin n)) : ℚ :=
  routeLen d (List.ofFn τ)

/-- Length of a closed walk on vertices of `Fin m` given by a non-empty list `w`, summing
adjacent edges plus wrap-around from the last vertex back to the head. -/
def closedWalkLen {m : ℕ} (d : Fin m → Fin m → ℚ) : List (Fin m) → ℚ
  | [] => 0
  | u :: us =>
    let rec go (prev : Fin m) : List (Fin m) → ℚ
      | [] => d prev u
      | v :: vs => d prev v + go v vs
    go u us

/-- Helper evaluating open walk length from `prev` to `target` along `vs`. -/
def openWalkLen {m : ℕ} (d : Fin m → Fin m → ℚ) (target : Fin m) :
    Fin m → List (Fin m) → ℚ
  | prev, [] => d prev target
  | prev, v :: vs => d prev v + openWalkLen d target v vs

/-- `closedWalkLen` equals `openWalkLen` returning to the head vertex. -/
theorem closedWalkLen_cons {m : ℕ} (d : Fin m → Fin m → ℚ) (u : Fin m) (us : List (Fin m)) :
    closedWalkLen d (u :: us) = openWalkLen d u u us := by
  simp only [closedWalkLen]
  suffices h : ∀ (prev : Fin m) (vs : List (Fin m)),
      closedWalkLen.go d u prev vs = openWalkLen d u prev vs from h u us
  intro prev vs
  induction vs generalizing prev with
  | nil => rfl
  | cons v vs ih => simp [closedWalkLen.go, openWalkLen, ih v]

/-- Triangle inequality shortcutting on `openWalkLen`: dropping any sublist preserves `≤`. -/
theorem openWalkLen_sublist_le {m : ℕ} {d : Fin m → Fin m → ℚ}
    (htri : ∀ a b c, d a c ≤ d a b + d b c) (target : Fin m) :
    ∀ {prev : Fin m} {l₁ l₂ : List (Fin m)}, List.Sublist l₁ l₂ →
      openWalkLen d target prev l₁ ≤ openWalkLen d target prev l₂ := by
  intro prev l₁ l₂ hsub
  induction hsub generalizing prev with
  | slnil => exact le_rfl
  | @cons l₁ l₂ a _ ih =>
    have hstep : openWalkLen d target prev l₁ ≤ d prev a + openWalkLen d target a l₁ := by
      cases l₁ with
      | nil => exact htri prev a target
      | cons b bs =>
        simp only [openWalkLen]
        linarith [htri prev a b]
    have hih := ih (prev := a)
    simp only [openWalkLen]
    linarith
  | @cons_cons l₁ l₂ a _ ih =>
    simp only [openWalkLen]
    linarith [ih (prev := a)]

/-- Shortcutting a route by taking any sublist preserves `routeLen` (`≤`) under a metric. -/
theorem routeLen_sublist_le {n : ℕ} (M : CVRPMetric n) {l₁ l₂ : List (Fin n)}
    (hsub : List.Sublist l₁ l₂) :
    routeLen M.d l₁ ≤ routeLen M.d l₂ := by
  have hrel : ∀ (R : List (Fin n)), routeLen M.d R = openWalkLen M.d 0 0 (R.map Fin.succ) := by
    intro R
    cases R with
    | nil => simp [routeLen, openWalkLen, M.self_zero]
    | cons c cs =>
      simp only [routeLen, List.map_cons, openWalkLen]
      suffices h : ∀ (u : Fin n) (us : List (Fin n)),
          pathLen M.d u us + M.d (lastCust u us).succ 0 =
            openWalkLen M.d 0 u.succ (us.map Fin.succ) by
        rw [← h c cs]; ring
      intro u us
      induction us generalizing u with
      | nil => simp [pathLen, lastCust, openWalkLen]
      | cons v vs ih => simp [pathLen, lastCust, openWalkLen, ← ih v, add_assoc]
  rw [hrel l₁, hrel l₂]
  exact openWalkLen_sublist_le M.triangle 0 (hsub.map Fin.succ)

/-- Shortcutting a closed walk by erasing an arbitrary intermediate element in its tail. -/
theorem closedWalkLen_sublist_cons_le {m : ℕ} {d : Fin m → Fin m → ℚ}
    (htri : ∀ a b c, d a c ≤ d a b + d b c) {u : Fin m} {l₁ l₂ : List (Fin m)}
    (hsub : List.Sublist l₁ l₂) :
    closedWalkLen d (u :: l₁) ≤ closedWalkLen d (u :: l₂) := by
  rw [closedWalkLen_cons, closedWalkLen_cons]
  exact openWalkLen_sublist_le htri u hsub

/-- Shortcutting the head of a closed walk `u :: v :: vs` to `v :: vs`. -/
theorem closedWalkLen_drop_head_le {m : ℕ} {d : Fin m → Fin m → ℚ}
    (htri : ∀ a b c, d a c ≤ d a b + d b c) (u v : Fin m) (vs : List (Fin m)) :
    closedWalkLen d (v :: vs) ≤ closedWalkLen d (u :: v :: vs) := by
  rw [closedWalkLen_cons, closedWalkLen_cons]
  simp only [openWalkLen]
  suffices h : ∀ (prev : Fin m) (ws : List (Fin m)),
      openWalkLen d v prev ws ≤ d u v + openWalkLen d u prev ws from h v vs
  intro prev ws
  induction ws generalizing prev with
  | nil =>
    simp only [openWalkLen]
    linarith [htri prev u v]
  | cons w ws ih =>
    simp only [openWalkLen]
    linarith [ih w]

/-- General sublist shortcutting on non-empty closed walks under the triangle inequality. -/
theorem closedWalkLen_sublist_le {m : ℕ} {d : Fin m → Fin m → ℚ}
    (htri : ∀ a b c, d a c ≤ d a b + d b c) :
    ∀ {l₁ l₂ : List (Fin m)}, l₁ ≠ [] → List.Sublist l₁ l₂ →
      closedWalkLen d l₁ ≤ closedWalkLen d l₂ := by
  intro l₁ l₂ hne hsub
  induction hsub with
  | slnil => exact absurd rfl hne
  | @cons l₁ l₂ a h ih =>
    cases l₂ with
    | nil =>
      have : l₁ = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        simpa using h.subset hx
      exact absurd this hne
    | cons b bs =>
      have h1 := ih hne
      have h2 := closedWalkLen_drop_head_le htri a b bs
      linarith
  | @cons_cons a l₁ l₂ h _ =>
    exact closedWalkLen_sublist_cons_le htri h

/-- Removing duplicate vertices from a list while preserving membership and sublist order. -/
def dedupKeepFirst {α : Type} [DecidableEq α] : List α → List α → List α
  | _, [] => []
  | seen, x :: xs =>
    if x ∈ seen then dedupKeepFirst seen xs
    else x :: dedupKeepFirst (x :: seen) xs

/-- `dedupKeepFirst seen l` is a sublist of `l`. -/
theorem dedupKeepFirst_sublist {α : Type} [DecidableEq α] (seen l : List α) :
    List.Sublist (dedupKeepFirst seen l) l := by
  induction l generalizing seen with
  | nil => simp [dedupKeepFirst]
  | cons x xs ih =>
    simp only [dedupKeepFirst]
    split_ifs
    · exact List.Sublist.cons x (ih seen)
    · exact List.Sublist.cons_cons x (ih (x :: seen))

/-- Membership characterization of `dedupKeepFirst`. -/
theorem mem_dedupKeepFirst {α : Type} [DecidableEq α] (seen l : List α) (y : α) :
    y ∈ dedupKeepFirst seen l ↔ y ∈ l ∧ y ∉ seen := by
  induction l generalizing seen with
  | nil => simp [dedupKeepFirst]
  | cons x xs ih =>
    simp only [dedupKeepFirst]
    split_ifs with hx
    · rw [ih seen]
      constructor
      · rintro ⟨hy, hns⟩; exact ⟨List.mem_cons_of_mem x hy, hns⟩
      · rintro ⟨hy, hns⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd hx hns
        · exact ⟨hy', hns⟩
    · simp only [List.mem_cons, ih (x :: seen), not_or]
      constructor
      · rintro (rfl | ⟨hy, hne, hns⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hy, hns⟩
      · rintro ⟨rfl | hy, hns⟩
        · exact Or.inl rfl
        · by_cases hyeq : y = x
          · exact Or.inl hyeq
          · exact Or.inr ⟨hy, hyeq, hns⟩

/-- `dedupKeepFirst seen l` has no duplicate entries. -/
theorem dedupKeepFirst_nodup {α : Type} [DecidableEq α] (seen l : List α) :
    (dedupKeepFirst seen l).Nodup := by
  induction l generalizing seen with
  | nil => simp [dedupKeepFirst]
  | cons x xs ih =>
    simp only [dedupKeepFirst]
    split_ifs with hx
    · exact ih seen
    · rw [List.nodup_cons]
      refine ⟨?_, ih (x :: seen)⟩
      rw [mem_dedupKeepFirst]
      intro h; exact h.2 (List.mem_cons_self ..)

/-- A `Nodup` list covering all of `Fin m` has length `m` and induces a permutation
`Equiv.Perm (Fin m)` whose cyclic tour length equals `closedWalkLen`. -/
theorem perm_of_nodup_covering {m : ℕ} (hm : 0 < m) (d : Fin m → Fin m → ℚ)
    (l : List (Fin m)) (hnodup : l.Nodup) (hcov : ∀ x : Fin m, x ∈ l) :
    ∃ π : Equiv.Perm (Fin m),
      (∑ i : Fin m, d (π i) (π (nextMod hm i))) = closedWalkLen d l := by
  have hlen : l.length = m := by
    have h1 : l.toFinset = Finset.univ := by
      ext x; simp [hcov x]
    have h2 := List.toFinset_card_of_nodup hnodup
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  let f : Fin m → Fin m := fun i => l.get ⟨i.val, by rw [hlen]; exact i.isLt⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hidx : (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin l.length) =
        ⟨j.val, by rw [hlen]; exact j.isLt⟩ := (List.nodup_iff_injective_get.mp hnodup) hij
    exact Fin.ext (congrArg (Fin.val : Fin l.length → ℕ) hidx)
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨π, ?_⟩
  have hwalk : ∀ (k : ℕ) (hk : k < m),
      openWalkLen d (f ⟨0, hm⟩) (f ⟨k, hk⟩) (l.drop (k + 1)) =
        ∑ i ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          d (f i) (f (nextMod hm i)) := by
    intro k
    induction hrem : m - 1 - k generalizing k with
    | zero =>
      intro hk
      have hdrop : l.drop (k + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hdrop, openWalkLen]
      have hfilt : Finset.univ.filter (fun j : Fin m => k ≤ j.val) = {⟨k, hk⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hj; have := j.isLt; exact Fin.ext (show j.val = k by omega)
        · intro hj; subst hj; exact le_rfl
      rw [hfilt, Finset.sum_singleton]
      have hnxt : nextMod hm ⟨k, hk⟩ = ⟨0, hm⟩ := by
        apply Fin.ext
        simp only [nextMod]
        have : k + 1 = m := by omega
        rw [this, Nat.mod_self]
      rw [hnxt]
    | succ r ih =>
      intro hk
      have hk1 : k + 1 < m := by omega
      have hdrop : l.drop (k + 1) = f ⟨k + 1, hk1⟩ :: l.drop (k + 2) := by
        have hlt : k + 1 < l.length := by omega
        rw [List.drop_eq_getElem_cons hlt]; rfl
      rw [hdrop, openWalkLen]
      have hih := ih (k + 1) (by omega) hk1
      rw [hih]
      have hnxt : nextMod hm ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := by
        apply Fin.ext
        simp only [nextMod]
        exact Nat.mod_eq_of_lt hk1
      have hfilt : Finset.univ.filter (fun j : Fin m => k ≤ j.val) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin m => k + 1 ≤ j.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          by_cases heq : j.val = k
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (by omega)
        · rintro (rfl | hj)
          · exact le_rfl
          · omega
      have hnotmem : (⟨k, hk⟩ : Fin m) ∉
          Finset.univ.filter (fun j : Fin m => k + 1 ≤ j.val) := by simp
      rw [hfilt, Finset.sum_insert hnotmem, hnxt]
  have hcons : l = f ⟨0, hm⟩ :: l.drop 1 := by
    have hlt : 0 < l.length := by omega
    have hd := List.drop_eq_getElem_cons hlt
    simpa [f] using hd
  have h0 := hwalk 0 hm
  have huniv : Finset.univ.filter (fun j : Fin m => 0 ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [huniv] at h0
  calc
    ∑ i : Fin m, d (π i) (π (nextMod hm i))
      = ∑ i : Fin m, d (f i) (f (nextMod hm i)) := rfl
    _ = openWalkLen d (f ⟨0, hm⟩) (f ⟨0, hm⟩) (l.drop 1) := h0.symm
    _ = closedWalkLen d (f ⟨0, hm⟩ :: l.drop 1) := (closedWalkLen_cons d _ _).symm
    _ = closedWalkLen d l := by rw [← hcons]

/-- Any closed walk `w` visiting all vertices of `Fin m` (`m > 0`) shortcuts under the triangle
inequality to a Hamiltonian cycle permutation `π : Equiv.Perm (Fin m)` of at most the same
length. -/
theorem closedWalk_shortcut_to_perm {m : ℕ} (hm : 0 < m) {d : Fin m → Fin m → ℚ}
    (htri : ∀ a b c, d a c ≤ d a b + d b c) (w : List (Fin m)) (hcov : ∀ x : Fin m, x ∈ w) :
    ∃ π : Equiv.Perm (Fin m),
      (∑ i : Fin m, d (π i) (π (nextMod hm i))) ≤ closedWalkLen d w := by
  let l := dedupKeepFirst [] w
  have hsub : List.Sublist l w := dedupKeepFirst_sublist [] w
  have hnodup : l.Nodup := dedupKeepFirst_nodup [] w
  have hlcov : ∀ x : Fin m, x ∈ l := by
    intro x
    rw [mem_dedupKeepFirst]
    exact ⟨hcov x, by simp⟩
  have hlne : l ≠ [] := by
    intro hemp
    have := hlcov ⟨0, hm⟩
    simp [hemp] at this
  obtain ⟨π, hπ⟩ := perm_of_nodup_covering hm d l hnodup hlcov
  exact ⟨π, hπ.le.trans (closedWalkLen_sublist_le htri hlne hsub)⟩

/-- Concatenate a list of routes into a single depot-anchored closed walk starting at `0`. -/
def routesToClosedWalk {n : ℕ} (routes : List (List (Fin n))) : List (Fin (n + 1)) :=
  0 :: (routes.flatMap fun R => match R with | [] => [] | _ => R.map Fin.succ ++ [0])

/-- Connecting a single route's vertices into an `openWalkLen` returning to `0` adds exact
`routeLen`. -/
theorem openWalkLen_route_append {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ)
    (h00 : d 0 0 = 0) (R : List (Fin n)) (rest : List (Fin (n + 1))) :
    openWalkLen d 0 0 ((match R with | [] => [] | _ => R.map Fin.succ ++ [0]) ++ rest) =
      routeLen d R + openWalkLen d 0 0 rest := by
  cases R with
  | nil => simp [routeLen]
  | cons c cs =>
    simp only [List.map_cons, List.cons_append, openWalkLen, routeLen]
    suffices h : ∀ (u : Fin n) (us : List (Fin n)),
        openWalkLen d 0 u.succ (us.map Fin.succ ++ 0 :: rest) =
          pathLen d u us + d (lastCust u us).succ 0 + openWalkLen d 0 0 rest by
      rw [List.append_assoc, List.singleton_append, h c cs]
      ring
    intro u us
    induction us generalizing u with
    | nil =>
      simp only [List.map_nil, List.nil_append, openWalkLen, pathLen, lastCust]
      cases rest with
      | nil => simp [openWalkLen, h00]
      | cons r rs => simp [openWalkLen]
    | cons v vs ih =>
      simp only [List.map_cons, List.cons_append, openWalkLen, pathLen, lastCust]
      rw [ih v]
      ring

/-- The closed walk `routesToClosedWalk routes` has length equal to `totalRouteLen`. -/
theorem closedWalkLen_routesToClosedWalk {n : ℕ} (M : CVRPMetric n)
    (routes : List (List (Fin n))) :
    closedWalkLen M.d (routesToClosedWalk routes) = totalRouteLen M.d routes := by
  unfold routesToClosedWalk
  rw [closedWalkLen_cons]
  induction routes with
  | nil => simp [openWalkLen, totalRouteLen, M.self_zero]
  | cons R Rs ih =>
    simp only [List.flatMap_cons, totalRouteLen, List.map_cons, List.sum_cons] at ih ⊢
    rw [openWalkLen_route_append M.d (M.self_zero 0) R, ih]

/-- **TSP Lower Bound (`hrk85_opt_tsp_le_cvrp`, `Dantzig–Ramser '59` / `Haimovich–Rinnooy Kan '85`):**
every feasible CVRP route family covering all `n` customers yields a full Hamiltonian tour `π`
through depot `0` and all customers with `fullTourLen M.d π ≤ totalRouteLen M.d routes`
(`OPT_TSP ≤ OPT_CVRP`). -/
theorem hrk85_opt_tsp_le_cvrp {n : ℕ} (M : CVRPMetric n) (routes : List (List (Fin n)))
    (hcov : ∀ c : Fin n, ∃ R ∈ routes, c ∈ R) :
    ∃ π : Equiv.Perm (Fin (n + 1)), fullTourLen M.d π ≤ totalRouteLen M.d routes := by
  have hwcov : ∀ x : Fin (n + 1), x ∈ routesToClosedWalk routes := by
    intro x
    refine Fin.cases ?_ ?_ x
    · exact List.mem_cons_self ..
    · intro c
      obtain ⟨R, hR, hc⟩ := hcov c
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨R, hR, ?_⟩
      cases R with
      | nil => simp at hc
      | cons a as =>
        exact List.mem_append_left [0] (List.mem_map_of_mem hc)
  obtain ⟨π, hπ⟩ := closedWalk_shortcut_to_perm (Nat.succ_pos n) M.triangle
    (routesToClosedWalk routes) hwcov
  rw [closedWalkLen_routesToClosedWalk M routes] at hπ
  exact ⟨π, hπ⟩

/-- **Customer-Only Cycle Shortcutting (`customerCycle_le_fullTour`):**
given any full Hamiltonian tour `π` on depot + `n` customers (`n ≥ 1`), shortcutting out the depot
`0` yields a **customer-only cycle tour** `τ_C : Equiv.Perm (Fin n)` with
`custCycleLen hn M.d τ_C ≤ fullTourLen M.d π` (`L(τ_C) ≤ OPT_TSP`). -/
theorem customerCycle_le_fullTour {n : ℕ} (hn : 0 < n) (M : CVRPMetric n)
    (π : Equiv.Perm (Fin (n + 1))) :
    ∃ τ : Equiv.Perm (Fin n), custCycleLen hn M.d τ ≤ fullTourLen M.d π := by
  let lfull : List (Fin (n + 1)) := List.ofFn π
  have hfull_eq : closedWalkLen M.d lfull = fullTourLen M.d π := by
    have hwalk : ∀ (k : ℕ) (hk : k < n + 1),
        openWalkLen M.d (π ⟨0, Nat.succ_pos n⟩) (π ⟨k, hk⟩) (lfull.drop (k + 1)) =
          ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => k ≤ j.val),
            M.d (π i) (π (nextMod (Nat.succ_pos n) i)) := by
      intro k
      induction hrem : n - k generalizing k with
      | zero =>
        intro hk
        have hdrop : lfull.drop (k + 1) = [] := List.drop_eq_nil_iff.mpr (by simp [lfull]; omega)
        rw [hdrop, openWalkLen]
        have hfilt : Finset.univ.filter (fun j : Fin (n + 1) => k ≤ j.val) = {⟨k, hk⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj; have := j.isLt; exact Fin.ext (show j.val = k by omega)
          · intro hj; subst hj; exact le_rfl
        rw [hfilt, Finset.sum_singleton]
        have hnxt : nextMod (Nat.succ_pos n) ⟨k, hk⟩ = ⟨0, Nat.succ_pos n⟩ := by
          apply Fin.ext; simp only [nextMod]
          have : k + 1 = n + 1 := by omega
          rw [this, Nat.mod_self]
        rw [hnxt]
      | succ r ih =>
        intro hk
        have hk1 : k + 1 < n + 1 := by omega
        have hdrop : lfull.drop (k + 1) = π ⟨k + 1, hk1⟩ :: lfull.drop (k + 2) := by
          have hlt : k + 1 < lfull.length := by simp [lfull, hk1]
          simpa [lfull] using List.drop_eq_getElem_cons hlt
        rw [hdrop, openWalkLen, ih (k + 1) (by omega) hk1]
        have hnxt : nextMod (Nat.succ_pos n) ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := by
          apply Fin.ext; simp only [nextMod]; exact Nat.mod_eq_of_lt hk1
        have hfilt : Finset.univ.filter (fun j : Fin (n + 1) => k ≤ j.val) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin (n + 1) => k + 1 ≤ j.val)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases heq : j.val = k
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | hj); exact le_rfl; omega
        have hnotmem : (⟨k, hk⟩ : Fin (n + 1)) ∉
            Finset.univ.filter (fun j : Fin (n + 1) => k + 1 ≤ j.val) := by simp
        rw [hfilt, Finset.sum_insert hnotmem, hnxt]
    have hcons : lfull = π ⟨0, Nat.succ_pos n⟩ :: lfull.drop 1 := by
      have hlt : 0 < lfull.length := by simp [lfull]
      have hd := List.drop_eq_getElem_cons hlt
      simp only [List.drop_zero, lfull, List.getElem_ofFn] at hd
      exact hd
    have h0 := hwalk 0 (Nat.succ_pos n)
    have huniv : Finset.univ.filter (fun j : Fin (n + 1) => 0 ≤ j.val) = Finset.univ := by
      ext j; simp
    rw [huniv] at h0
    rw [hcons, closedWalkLen_cons, h0]
    rfl
  let lcust : List (Fin (n + 1)) := lfull.filter (fun x => decide (x ≠ 0))
  have hsub : List.Sublist lcust lfull := List.filter_sublist
  have hlne : lcust ≠ [] := by
    intro hemp
    have hmem : (⟨0, hn⟩ : Fin n).succ ∈ lfull := by
      simp only [lfull, List.mem_ofFn]
      exact ⟨π.symm (⟨0, hn⟩ : Fin n).succ, π.apply_symm_apply _⟩
    have hmem' : (⟨0, hn⟩ : Fin n).succ ∈ lcust := by
      simp only [lcust, List.mem_filter, decide_eq_true_eq]
      exact ⟨hmem, Fin.succ_ne_zero _⟩
    simp [hemp] at hmem'
  have hshort : closedWalkLen M.d lcust ≤ fullTourLen M.d π := by
    rw [← hfull_eq]
    exact closedWalkLen_sublist_le M.triangle hlne hsub
  let toCust : Fin (n + 1) → Fin n := fun x =>
    if hx : x = 0 then ⟨0, hn⟩ else x.pred hx
  let lfin : List (Fin n) := lcust.map toCust
  have hmap_succ : lfin.map Fin.succ = lcust := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id lcust]
    refine List.map_congr_left fun x hx => ?_
    have hne : x ≠ 0 := of_decide_eq_true (List.mem_filter.mp hx).2
    simp [Function.comp, toCust, hne]
  have hwalk_eq : closedWalkLen (fun a b : Fin n => M.d a.succ b.succ) lfin =
      closedWalkLen M.d lcust := by
    rw [← hmap_succ]
    cases lfin with
    | nil => simp [closedWalkLen]
    | cons a as =>
      simp only [List.map_cons]
      rw [closedWalkLen_cons, closedWalkLen_cons]
      suffices h : ∀ (prev : Fin n) (ws : List (Fin n)),
          openWalkLen (fun x y : Fin n => M.d x.succ y.succ) a prev ws =
            openWalkLen M.d a.succ prev.succ (ws.map Fin.succ) from h a as
      intro prev ws
      induction ws generalizing prev with
      | nil => rfl
      | cons b bs ih => simp [openWalkLen, ih b]
  have hcov : ∀ c : Fin n, c ∈ lfin := by
    intro c
    have hmem : c.succ ∈ lfull := by
      simp only [lfull, List.mem_ofFn]
      exact ⟨π.symm c.succ, π.apply_symm_apply _⟩
    have hmem' : c.succ ∈ lcust := by
      simp [lcust, hmem]
    refine List.mem_map.mpr ⟨c.succ, hmem', ?_⟩
    simp [toCust]
  have htri_c : ∀ a b c : Fin n,
      M.d a.succ c.succ ≤ M.d a.succ b.succ + M.d b.succ c.succ :=
    fun a b c => M.triangle a.succ b.succ c.succ
  obtain ⟨τ, hτ⟩ := closedWalk_shortcut_to_perm hn htri_c lfin hcov
  rw [hwalk_eq] at hτ
  exact ⟨τ, hτ.trans hshort⟩

/-- For any customer-only permutation `τ`, `custCycleLen ≤ openTourLen` by triangle inequality
between the last and first customers through the depot `0`. -/
theorem custCycleLen_le_openTourLen {n : ℕ} (hn : 0 < n) (M : CVRPMetric n)
    (τ : Equiv.Perm (Fin n)) :
    custCycleLen hn M.d τ ≤ openTourLen M.d τ := by
  have hopen : openTourLen M.d τ =
      M.d 0 (τ ⟨0, hn⟩).succ +
        (∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 < n),
          M.d (τ i).succ (τ (nextMod hn i)).succ) +
        M.d (τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).succ 0 := by
    unfold openTourLen
    have hofFn : List.ofFn τ = τ ⟨0, hn⟩ :: (List.ofFn τ).drop 1 := by
      have hlt : 0 < (List.ofFn τ).length := by simp [hn]
      simpa using List.drop_eq_getElem_cons hlt
    rw [hofFn, routeLen]
    have hpath : ∀ (k : ℕ) (hk : k < n),
        pathLen M.d (τ ⟨k, hk⟩) ((List.ofFn τ).drop (k + 1)) =
          ∑ i ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val ∧ j.val + 1 < n),
            M.d (τ i).succ (τ (nextMod hn i)).succ ∧
        lastCust (τ ⟨k, hk⟩) ((List.ofFn τ).drop (k + 1)) =
          τ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      intro k
      induction hrem : n - 1 - k generalizing k with
      | zero =>
        intro hk
        have hkm : k = n - 1 := by omega
        have hdrop : (List.ofFn τ).drop (k + 1) = [] :=
          List.drop_eq_nil_iff.mpr (by simp; omega)
        rw [hdrop, pathLen, lastCust]
        have hemp : Finset.univ.filter (fun j : Fin n => k ≤ j.val ∧ j.val + 1 < n) = ∅ := by
          ext j; simp; omega
        rw [hemp, Finset.sum_empty]
        exact ⟨rfl, congrArg τ (Fin.ext hkm)⟩
      | succ r ih =>
        intro hk
        have hk1 : k + 1 < n := by omega
        have hdrop : (List.ofFn τ).drop (k + 1) =
            τ ⟨k + 1, hk1⟩ :: (List.ofFn τ).drop (k + 2) := by
          have hlt : k + 1 < (List.ofFn τ).length := by simp [hk1]
          simpa using List.drop_eq_getElem_cons hlt
        rw [hdrop, pathLen, lastCust]
        obtain ⟨hp, hl⟩ := ih (k + 1) (by omega) hk1
        rw [hp, hl]
        refine ⟨?_, rfl⟩
        have hnxt : nextMod hn ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := by
          apply Fin.ext; simp only [nextMod]; exact Nat.mod_eq_of_lt hk1
        have hfilt : Finset.univ.filter (fun j : Fin n => k ≤ j.val ∧ j.val + 1 < n) =
            insert ⟨k, hk⟩
              (Finset.univ.filter (fun j : Fin n => k + 1 ≤ j.val ∧ j.val + 1 < n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases heq : j.val = k
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨by omega, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨le_rfl, hk1⟩
            · exact ⟨by omega, h2⟩
        have hnm : (⟨k, hk⟩ : Fin n) ∉
            Finset.univ.filter (fun j : Fin n => k + 1 ≤ j.val ∧ j.val + 1 < n) := by simp
        rw [hfilt, Finset.sum_insert hnm, hnxt]
    obtain ⟨hp, hl⟩ := hpath 0 hn
    have hfilt0 : Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val + 1 < n) =
        Finset.univ.filter (fun j : Fin n => j.val + 1 < n) := by
      ext j; simp
    rw [hp, hl, hfilt0]
  rw [hopen]
  unfold custCycleLen
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hsplit : (Finset.univ : Finset (Fin n)) =
      insert lastIdx (Finset.univ.filter (fun j : Fin n => j.val + 1 < n)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hj : j.val + 1 < n
    · exact Or.inr hj
    · have := j.isLt; exact Or.inl (Fin.ext (show j.val = n - 1 by omega))
  have hnm : lastIdx ∉ Finset.univ.filter (fun j : Fin n => j.val + 1 < n) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastIdx]
    omega
  have hcyc_eq : ∑ i : Fin n, M.d (τ i).succ (τ (nextMod hn i)).succ =
      M.d (τ lastIdx).succ (τ ⟨0, hn⟩).succ +
        ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 < n),
          M.d (τ i).succ (τ (nextMod hn i)).succ := by
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert hnm]
    have hnxt : nextMod hn lastIdx = ⟨0, hn⟩ := by
      apply Fin.ext; simp only [nextMod, lastIdx]
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [this, Nat.mod_self]
    rw [hnxt]
  rw [hcyc_eq]
  have htri := M.triangle (τ lastIdx).succ 0 (τ ⟨0, hn⟩).succ
  linarith

/-! ## Section 2: `Dantzig–Ramser '59` / `HRK '85` Radial Lower Bound & Exact `Q`-Shift Cyclic `ITP` -/

/-- A feasible splittable CVRP allocation serving nonnegative demands `dem : Fin n → ℚ` with
vehicle capacity `Q > 0`: each route `j` serves nonnegative quantities `alloc j c` supported on
`c ∈ routes[j]` summing to at most `Q`, and the total allocation for each customer `c` equals
`dem c`. -/
structure SplittableCVRPSolution {n : ℕ} (dem : Fin n → ℚ) (Q : ℚ) where
  -- Collection of depot-returning vehicle routes.
  routes : List (List (Fin n))
  -- Demand delivered to customer `c` by route `j`.
  alloc : Fin routes.length → Fin n → ℚ
  -- Every delivery quantity is nonnegative.
  alloc_nonneg : ∀ j c, 0 ≤ alloc j c
  -- Positive delivery requires visiting the customer on route `j`.
  alloc_support : ∀ j c, 0 < alloc j c → c ∈ routes.get j
  -- Every route respects vehicle capacity `Q`.
  cap_bound : ∀ j, ∑ c : Fin n, alloc j c ≤ Q
  -- Every customer's full demand is satisfied across all routes.
  demand_met : ∀ c, ∑ j : Fin routes.length, alloc j c = dem c

/-- **General Splittable Radial Lower Bound (`hrk85_radial_lower_bound_splittable`):**
for every metric `M`, nonnegative demands `dem`, capacity `Q > 0`, and feasible splittable (hence
also unsplittable) CVRP solution `sol`,
`(2 / Q) * ∑_c dem c * d(0, c) ≤ totalRouteLen M.d sol.routes`
(`Dantzig–Ramser '59` / `Haimovich–Rinnooy Kan '85`). -/
theorem hrk85_radial_lower_bound_splittable {n : ℕ} (M : CVRPMetric n)
    {dem : Fin n → ℚ} {Q : ℚ} (hQ : 0 < Q) (sol : SplittableCVRPSolution dem Q) :
    (2 / Q) * (∑ c : Fin n, dem c * M.d 0 c.succ) ≤ totalRouteLen M.d sol.routes := by
  have htot : totalRouteLen M.d sol.routes =
      ∑ j : Fin sol.routes.length, routeLen M.d (sol.routes.get j) :=
    list_map_sum_eq_fin_sum (routeLen M.d) sol.routes
  rw [htot]
  have hper_route : ∀ j : Fin sol.routes.length,
      2 * (∑ c : Fin n, sol.alloc j c * M.d 0 c.succ) ≤ Q * routeLen M.d (sol.routes.get j) := by
    intro j
    have h1 : 2 * (∑ c : Fin n, sol.alloc j c * M.d 0 c.succ) =
        ∑ c : Fin n, sol.alloc j c * (2 * M.d 0 c.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [h1]
    have h2 : ∑ c : Fin n, sol.alloc j c * (2 * M.d 0 c.succ) ≤
        ∑ c : Fin n, sol.alloc j c * routeLen M.d (sol.routes.get j) := by
      refine Finset.sum_le_sum fun c _ => ?_
      rcases eq_or_lt_of_le (sol.alloc_nonneg j c) with hzero | hpos
      · rw [← hzero]; simp
      · exact mul_le_mul_of_nonneg_left
          (two_mul_depot_dist_le_routeLen M (sol.routes.get j) (sol.alloc_support j c hpos))
          (sol.alloc_nonneg j c)
    have h3 : ∑ c : Fin n, sol.alloc j c * routeLen M.d (sol.routes.get j) =
        (∑ c : Fin n, sol.alloc j c) * routeLen M.d (sol.routes.get j) := by
      rw [Finset.sum_mul]
    have h4 : (∑ c : Fin n, sol.alloc j c) * routeLen M.d (sol.routes.get j) ≤
        Q * routeLen M.d (sol.routes.get j) :=
      mul_le_mul_of_nonneg_right (sol.cap_bound j) (routeLen_nonneg M _)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hper_route j
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hswap : ∑ j : Fin sol.routes.length, ∑ c : Fin n, sol.alloc j c * M.d 0 c.succ =
      ∑ c : Fin n, dem c * M.d 0 c.succ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, sol.demand_met c]
  rw [hswap] at hsum
  have hmul : (2 / Q) * (∑ c : Fin n, dem c * M.d 0 c.succ) * Q ≤
      (∑ j : Fin sol.routes.length, routeLen M.d (sol.routes.get j)) * Q := by
    have hQne : Q ≠ 0 := ne_of_gt hQ
    have hrew : (2 / Q) * (∑ c : Fin n, dem c * M.d 0 c.succ) * Q =
        2 * (∑ c : Fin n, dem c * M.d 0 c.succ) := by
      field_simp [hQne]
    rw [hrew]
    linarith
  exact le_of_mul_le_mul_right hmul hQ

/-- **Unit-Demand Radial Lower Bound (`hrk85_radial_lower_bound_unit`):**
every route list covering all `n` unit-demand customers with each route of cardinality `≤ Q`
satisfies `(2 / Q) * ∑_c d(0, c) ≤ totalRouteLen M.d routes`. -/
theorem hrk85_radial_lower_bound_unit {n Q : ℕ} (hQ : 0 < Q) (M : CVRPMetric n)
    (routes : List (List (Fin n)))
    (hcap : ∀ R ∈ routes, R.length ≤ Q)
    (hcov : ∀ c : Fin n, ∃ R ∈ routes, c ∈ R) :
    (2 / (Q : ℚ)) * (∑ c : Fin n, M.d 0 c.succ) ≤ totalRouteLen M.d routes := by
  classical
  have hex : ∀ c : Fin n, ∃ j : Fin routes.length, c ∈ routes.get j := by
    intro c
    obtain ⟨R, hR, hc⟩ := hcov c
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hR
    exact ⟨j, hj ▸ hc⟩
  choose owner howner using hex
  let sol : SplittableCVRPSolution (fun _ : Fin n => (1 : ℚ)) (Q : ℚ) := {
    routes := routes
    alloc := fun j c => if owner c = j then 1 else 0
    alloc_nonneg := fun j c => by split_ifs <;> norm_num
    alloc_support := fun j c hpos => by
      by_cases h : owner c = j
      · exact h ▸ howner c
      · simp [h] at hpos
    cap_bound := fun j => by
      have hcard : (Finset.univ.filter (fun c : Fin n => owner c = j)).card ≤
          (routes.get j).length := by
        have hsub : Finset.univ.filter (fun c : Fin n => owner c = j) ⊆ (routes.get j).toFinset := by
          intro c hc
          rw [List.mem_toFinset]
          have hcj : owner c = j := (Finset.mem_filter.mp hc).2
          exact hcj ▸ howner c
        exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
      have hQle : (routes.get j).length ≤ Q := hcap _ (List.get_mem _ _)
      have hsum : ∑ c : Fin n, (if owner c = j then (1 : ℚ) else 0) =
          ((Finset.univ.filter (fun c : Fin n => owner c = j)).card : ℚ) := by
        simp [Finset.sum_boole]
      rw [hsum]
      exact_mod_cast hcard.trans hQle
    demand_met := fun c => by simp
  }
  have hlb := hrk85_radial_lower_bound_splittable M (by exact_mod_cast hQ : (0 : ℚ) < Q) sol
  simpa using hlb

/-- Cyclic `Q`-shift `ITP` block `b ∈ Fin k` for shift `s ∈ Fin Q` along a customer-only cycle
`τ : Equiv.Perm (Fin n)` where `n = k * Q`. -/
def itpCyclicBlock {n Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k) (hn : n = k * Q)
    (τ : Equiv.Perm (Fin n)) (s : Fin Q) (b : Fin k) : List (Fin n) :=
  List.ofFn fun j : Fin Q =>
    τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ (by rw [hn]; exact Nat.mul_pos hk hQ)⟩

/-- All `k` routes produced by cyclic `Q`-shift `ITP` at shift `s : Fin Q`. -/
def itpCyclicRoutes {n Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k) (hn : n = k * Q)
    (τ : Equiv.Perm (Fin n)) (s : Fin Q) : List (List (Fin n)) :=
  List.ofFn (itpCyclicBlock hQ hk hn τ s)

/-- Every cyclic `ITP` block has length `Q`, has no duplicates, and together the `k` blocks
partition all `n = k * Q` customers. -/
theorem itpCyclicRoutes_feasible {n Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k) (hn : n = k * Q)
    (τ : Equiv.Perm (Fin n)) (s : Fin Q) :
    (∀ R ∈ itpCyclicRoutes hQ hk hn τ s, R.length = Q ∧ R.Nodup) ∧
    (∀ c : Fin n, ∃ R ∈ itpCyclicRoutes hQ hk hn τ s, c ∈ R) := by
  have hn_pos : 0 < n := by rw [hn]; exact Nat.mul_pos hk hQ
  refine ⟨?_, ?_⟩
  · intro R hR
    rcases List.mem_ofFn.mp hR with ⟨b, rfl⟩
    refine ⟨List.length_ofFn, ?_⟩
    unfold itpCyclicBlock
    rw [List.nodup_ofFn]
    intro j₁ j₂ hj
    have hinj := τ.injective hj
    have hmod : (s.val + b.val * Q + j₁.val) % n = (s.val + b.val * Q + j₂.val) % n :=
      congrArg Fin.val hinj
    have hQn : Q ≤ n := by
      rw [hn]
      exact Nat.le_mul_of_pos_left Q hk
    have hdiff : j₁.val = j₂.val := by
      have haux : ∀ a b : ℕ, a % n = b % n → a ≤ b → b - a < n → a = b := fun a b hab hle hlt => by
        have hda := Nat.div_add_mod a n
        have hdb := Nat.div_add_mod b n
        have hq : a / n = b / n := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have hmul : n * (a / n) + n ≤ n * (b / n) := by
              rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left n h1
            omega
          · have hmul : n * (b / n) + n ≤ n * (a / n) := by
              rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left n h2
            omega
        rw [← hda, ← hdb, hq, hab]
      rcases le_total j₁.val j₂.val with hle | hle
      · have h1 := haux (s.val + b.val * Q + j₁.val) (s.val + b.val * Q + j₂.val) hmod
          (by omega) (by have := j₂.isLt; omega)
        omega
      · have h1 := haux (s.val + b.val * Q + j₂.val) (s.val + b.val * Q + j₁.val) hmod.symm
          (by omega) (by have := j₁.isLt; omega)
        omega
    exact Fin.ext hdiff
  · intro c
    let idx := (τ.symm c).val
    let off := (idx + n - s.val) % n
    have hoff_lt : off < n := Nat.mod_lt _ hn_pos
    let b : Fin k := ⟨off / Q, by
      rw [Nat.div_lt_iff_lt_mul hQ]
      rw [← hn]; exact hoff_lt⟩
    let j : Fin Q := ⟨off % Q, Nat.mod_lt _ hQ⟩
    refine ⟨itpCyclicBlock hQ hk hn τ s b, List.mem_ofFn.mpr ⟨b, rfl⟩, ?_⟩
    rw [itpCyclicBlock, List.mem_ofFn]
    refine ⟨j, ?_⟩
    have hbj : b.val * Q + j.val = off := by
      dsimp [b, j]
      linarith [Nat.div_add_mod off Q]
    have hcong : (s.val + b.val * Q + j.val) % n = idx := by
      have h1 : s.val + b.val * Q + j.val = s.val + off := by omega
      rw [h1]
      have h2 : (s.val + (idx + n - s.val) % n) % n = (s.val + (idx + n - s.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h2]
      have hsle : s.val ≤ n := by
        have hQn : Q ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left Q hk
        have := s.isLt; omega
      have h3 : s.val + (idx + n - s.val) = idx + n := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (τ.symm c).isLt]
    have hfin : (⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = τ.symm c :=
      Fin.ext hcong
    rw [hfin, τ.apply_symm_apply]

/-- Exact length formula for a single cyclic `ITP` block `b`: sum of its two depot legs plus the
`Q - 1` internal customer-cycle edges. -/
theorem routeLen_itpCyclicBlock {n Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k) (hn : n = k * Q)
    (M : CVRPMetric n) (τ : Equiv.Perm (Fin n)) (s : Fin Q) (b : Fin k) :
    routeLen M.d (itpCyclicBlock hQ hk hn τ s b) =
      M.d 0 (τ ⟨(s.val + b.val * Q) % n, Nat.mod_lt _ (by rw [hn]; exact Nat.mul_pos hk hQ)⟩).succ +
      (∑ j ∈ Finset.univ.filter (fun t : Fin Q => t.val + 1 < Q),
        M.d (τ ⟨(s.val + b.val * Q + j.val) % n,
              Nat.mod_lt _ (by rw [hn]; exact Nat.mul_pos hk hQ)⟩).succ
            (τ ⟨(s.val + b.val * Q + j.val + 1) % n,
              Nat.mod_lt _ (by rw [hn]; exact Nat.mul_pos hk hQ)⟩).succ) +
      M.d (τ ⟨(s.val + b.val * Q + (Q - 1)) % n,
            Nat.mod_lt _ (by rw [hn]; exact Nat.mul_pos hk hQ)⟩).succ 0 := by
  have hn_pos : 0 < n := by rw [hn]; exact Nat.mul_pos hk hQ
  let g : Fin Q → Fin n := fun j =>
    τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩
  change routeLen M.d (List.ofFn g) = _
  have hcons : List.ofFn g = g ⟨0, hQ⟩ :: (List.ofFn g).drop 1 := by
    have hlt : 0 < (List.ofFn g).length := by simp [hQ]
    simpa using List.drop_eq_getElem_cons hlt
  rw [hcons, routeLen]
  have hpath : ∀ (t : ℕ) (ht : t < Q),
      pathLen M.d (g ⟨t, ht⟩) ((List.ofFn g).drop (t + 1)) =
        ∑ j ∈ Finset.univ.filter (fun u : Fin Q => t ≤ u.val ∧ u.val + 1 < Q),
          M.d (g j).succ (g ⟨(j.val + 1) % Q, Nat.mod_lt _ hQ⟩).succ ∧
      lastCust (g ⟨t, ht⟩) ((List.ofFn g).drop (t + 1)) =
        g ⟨Q - 1, Nat.sub_lt hQ Nat.one_pos⟩ := by
    intro t
    induction hrem : Q - 1 - t generalizing t with
    | zero =>
      intro ht
      have hdrop : (List.ofFn g).drop (t + 1) = [] := List.drop_eq_nil_iff.mpr (by simp; omega)
      rw [hdrop, pathLen, lastCust]
      have hemp : Finset.univ.filter (fun u : Fin Q => t ≤ u.val ∧ u.val + 1 < Q) = ∅ := by
        ext u; simp; omega
      rw [hemp, Finset.sum_empty]
      exact ⟨rfl, congrArg g (Fin.ext (show t = Q - 1 by omega))⟩
    | succ r ih =>
      intro ht
      have ht1 : t + 1 < Q := by omega
      have hdrop : (List.ofFn g).drop (t + 1) = g ⟨t + 1, ht1⟩ :: (List.ofFn g).drop (t + 2) := by
        have hlt : t + 1 < (List.ofFn g).length := by simp [ht1]
        simpa using List.drop_eq_getElem_cons hlt
      rw [hdrop, pathLen, lastCust]
      obtain ⟨hp, hl⟩ := ih (t + 1) (by omega) ht1
      rw [hp, hl]
      refine ⟨?_, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin Q => t ≤ u.val ∧ u.val + 1 < Q) =
          insert ⟨t, ht⟩
            (Finset.univ.filter (fun u : Fin Q => t + 1 ≤ u.val ∧ u.val + 1 < Q)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases heq : u.val = t
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (rfl | ⟨h1, h2⟩); exact ⟨le_rfl, ht1⟩; exact ⟨by omega, h2⟩
      have hnm : (⟨t, ht⟩ : Fin Q) ∉
          Finset.univ.filter (fun u : Fin Q => t + 1 ≤ u.val ∧ u.val + 1 < Q) := by simp
      rw [hfilt, Finset.sum_insert hnm]
      have hmod_t : (⟨(t + 1) % Q, Nat.mod_lt _ hQ⟩ : Fin Q) = ⟨t + 1, ht1⟩ :=
        Fin.ext (Nat.mod_eq_of_lt ht1)
      rw [hmod_t]
  obtain ⟨hp, hl⟩ := hpath 0 hQ
  rw [hp, hl]
  have hfilt0 : Finset.univ.filter (fun u : Fin Q => 0 ≤ u.val ∧ u.val + 1 < Q) =
      Finset.univ.filter (fun u : Fin Q => u.val + 1 < Q) := by
    ext u; simp
  rw [hfilt0]
  have hsum_eq :
      ∑ j ∈ Finset.univ.filter (fun u : Fin Q => u.val + 1 < Q),
        M.d (g j).succ (g ⟨(j.val + 1) % Q, Nat.mod_lt _ hQ⟩).succ =
      ∑ j ∈ Finset.univ.filter (fun u : Fin Q => u.val + 1 < Q),
        M.d (τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩).succ
            (τ ⟨(s.val + b.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩).succ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j.val + 1 < Q := (Finset.mem_filter.mp hj).2
    have hmod_j : (j.val + 1) % Q = j.val + 1 := Nat.mod_eq_of_lt hlt
    dsimp only [g]
    have hfin : (⟨(s.val + b.val * Q + (j.val + 1) % Q) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
        ⟨(s.val + b.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := by
      apply Fin.ext; dsimp only; rw [hmod_j]; congr 1
    rw [hfin]
  rw [hsum_eq]
  simp [g]

/-- Exact bijective reindexing `(s, b) ↦ s + b * Q` between `Fin Q × Fin k` and `Fin n`
when `n = k * Q`. -/
def shiftBlockEquiv {n Q k : ℕ} (hQ : 0 < Q) (hn : n = k * Q) :
    Fin Q × Fin k ≃ Fin n where
  toFun p := ⟨p.1.val + p.2.val * Q, by
    rw [hn]
    have h1 : p.2.val + 1 ≤ k := p.2.isLt
    have h2 : p.2.val * Q + Q = (p.2.val + 1) * Q := by ring
    have h3 : (p.2.val + 1) * Q ≤ k * Q := Nat.mul_le_mul_right Q h1
    have := p.1.isLt; omega⟩
  invFun i := (⟨i.val % Q, Nat.mod_lt _ hQ⟩,
    ⟨i.val / Q, by
      rw [Nat.div_lt_iff_lt_mul hQ, ← hn]
      exact i.isLt⟩)
  left_inv p := by
    ext
    · simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · simp only [Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt p.1.isLt, zero_add]
  right_inv i := by
    apply Fin.ext
    dsimp only
    linarith [Nat.div_add_mod i.val Q]

/-- **Exact `Q`-Shift Cyclic `ITP` Averaging Identity (`hrk85_exact_q_shift_cyclic_average`):**
for any metric `M`, `n = k * Q` (`k, Q ≥ 1`), and **customer-only cycle tour**
`τ_C : Equiv.Perm (Fin n)` omitting the depot:
`(1 / Q) * ∑_{s : Fin Q} Cost(ITP(τ_C, s)) = (1 - 1 / Q) * L(τ_C) + (2 / Q) * ∑_v d(0, v)`. -/
theorem hrk85_exact_q_shift_cyclic_average {n Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k) (hn : n = k * Q)
    (M : CVRPMetric n) (τ : Equiv.Perm (Fin n)) :
    ((1 : ℚ) / (Q : ℚ)) *
        (∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes hQ hk hn τ s)) =
      (1 - (1 : ℚ) / (Q : ℚ)) * custCycleLen (by rw [hn]; exact Nat.mul_pos hk hQ) M.d τ +
        (2 / (Q : ℚ)) * (∑ v : Fin n, M.d 0 v.succ) := by
  have hn_pos : 0 < n := by rw [hn]; exact Nat.mul_pos hk hQ
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  have hQ_ne : (Q : ℚ) ≠ 0 := ne_of_gt hQ_pos
  suffices hsum : ∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes hQ hk hn τ s) =
      ((Q : ℚ) - 1) * custCycleLen hn_pos M.d τ + 2 * (∑ v : Fin n, M.d 0 v.succ) by
    rw [hsum]
    field_simp [hQ_ne]
  have htot_s : ∀ s : Fin Q,
      totalRouteLen M.d (itpCyclicRoutes hQ hk hn τ s) =
        ∑ b : Fin k, routeLen M.d (itpCyclicBlock hQ hk hn τ s b) := by
    intro s
    unfold totalRouteLen itpCyclicRoutes
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  simp_rw [htot_s, routeLen_itpCyclicBlock hQ hk hn M τ]
  simp_rw [Finset.sum_add_distrib]
  have hstart : ∑ s : Fin Q, ∑ b : Fin k,
      M.d 0 (τ ⟨(s.val + b.val * Q) % n, Nat.mod_lt _ hn_pos⟩).succ =
      ∑ v : Fin n, M.d 0 v.succ := by
    rw [← Fintype.sum_prod_type']
    have hmod : ∀ p : Fin Q × Fin k,
        (⟨(p.1.val + p.2.val * Q) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
          shiftBlockEquiv hQ hn p := by
      intro p
      apply Fin.ext
      exact Nat.mod_eq_of_lt (shiftBlockEquiv hQ hn p).isLt
    simp_rw [hmod]
    exact Fintype.sum_equiv ((shiftBlockEquiv hQ hn).trans τ) _ _ fun p => rfl
  let rotEquiv (shift : ℕ) : Equiv.Perm (Fin n) := {
    toFun := fun i => ⟨(i.val + shift) % n, Nat.mod_lt _ hn_pos⟩
    invFun := fun i => ⟨(i.val + (n - shift % n)) % n, Nat.mod_lt _ hn_pos⟩
    left_inv := fun i => by
      apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : i.val + shift + (n - shift % n) =
          i.val + (shift / n) * n + n := by
        have hdm : n * (shift / n) + shift % n = shift := Nat.div_add_mod shift n
        have hcm : (shift / n) * n = n * (shift / n) := Nat.mul_comm _ _
        have hmlt := Nat.mod_lt shift hn_pos
        omega
      rw [h1, Nat.add_mod_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    right_inv := fun i => by
      apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : i.val + (n - shift % n) + shift =
          i.val + (shift / n) * n + n := by
        have hdm : n * (shift / n) + shift % n = shift := Nat.div_add_mod shift n
        have hcm : (shift / n) * n = n * (shift / n) := Nat.mul_comm _ _
        have hmlt := Nat.mod_lt shift hn_pos
        omega
      rw [h1, Nat.add_mod_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  }
  have hend : ∑ s : Fin Q, ∑ b : Fin k,
      M.d (τ ⟨(s.val + b.val * Q + (Q - 1)) % n, Nat.mod_lt _ hn_pos⟩).succ 0 =
      ∑ v : Fin n, M.d 0 v.succ := by
    rw [← Fintype.sum_prod_type']
    have hrew : ∀ p : Fin Q × Fin k,
        M.d (τ ⟨(p.1.val + p.2.val * Q + (Q - 1)) % n, Nat.mod_lt _ hn_pos⟩).succ 0 =
          M.d 0 (τ (rotEquiv (Q - 1) (shiftBlockEquiv hQ hn p))).succ := by
      intro p
      rw [M.symm]
      rfl
    simp_rw [hrew]
    exact Fintype.sum_equiv (((shiftBlockEquiv hQ hn).trans (rotEquiv (Q - 1))).trans τ)
      _ _ fun p => rfl
  have hmid : ∑ s : Fin Q, ∑ b : Fin k,
      ∑ j ∈ Finset.univ.filter (fun t : Fin Q => t.val + 1 < Q),
        M.d (τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩).succ
            (τ ⟨(s.val + b.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩).succ =
      ((Q : ℚ) - 1) * custCycleLen hn_pos M.d τ := by
    have hswap :
        ∑ s : Fin Q, ∑ b : Fin k,
          ∑ j ∈ Finset.univ.filter (fun t : Fin Q => t.val + 1 < Q),
            M.d (τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩).succ
                (τ ⟨(s.val + b.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩).succ =
        ∑ j ∈ Finset.univ.filter (fun t : Fin Q => t.val + 1 < Q),
          ∑ s : Fin Q, ∑ b : Fin k,
            M.d (τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩).succ
                (τ ⟨(s.val + b.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩).succ := by
      calc ∑ s : Fin Q, ∑ b : Fin k,
            ∑ j ∈ Finset.univ.filter (fun t : Fin Q => t.val + 1 < Q),
              M.d (τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩).succ
                  (τ ⟨(s.val + b.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩).succ
          = ∑ s : Fin Q, ∑ j ∈ Finset.univ.filter (fun t : Fin Q => t.val + 1 < Q),
              ∑ b : Fin k,
                M.d (τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩).succ
                    (τ ⟨(s.val + b.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩).succ :=
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    have hinner : ∀ j : Fin Q,
        ∑ s : Fin Q, ∑ b : Fin k,
          M.d (τ ⟨(s.val + b.val * Q + j.val) % n, Nat.mod_lt _ hn_pos⟩).succ
              (τ ⟨(s.val + b.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩).succ =
          custCycleLen hn_pos M.d τ := by
      intro j
      rw [← Fintype.sum_prod_type']
      unfold custCycleLen
      refine Fintype.sum_equiv ((shiftBlockEquiv hQ hn).trans (rotEquiv j.val)) _ _ fun p => ?_
      have h1 : (⟨(p.1.val + p.2.val * Q + j.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) =
          nextMod hn_pos (rotEquiv j.val (shiftBlockEquiv hQ hn p)) := by
        apply Fin.ext
        simp only [nextMod, rotEquiv, shiftBlockEquiv, Equiv.coe_fn_mk, Nat.mod_add_mod]
      rw [h1]; rfl
    rw [Finset.sum_congr rfl fun j _ => hinner j]
    rw [Finset.sum_const]
    have hcard : (Finset.univ.filter (fun t : Fin Q => t.val + 1 < Q)).card = Q - 1 := by
      have hcmp : Finset.univ.filter (fun t : Fin Q => t.val + 1 < Q) =
          Finset.univ.erase ⟨Q - 1, Nat.sub_lt hQ Nat.one_pos⟩ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, and_true]
        have := t.isLt
        omega
      rw [hcmp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hcard, nsmul_eq_mul, Nat.cast_sub hQ, Nat.cast_one]
  linarith

/-- **Best-Shift Cyclic `ITP` Approximation Bound (`hrk85_cyclic_itp_approx_bound`):**
whenever a customer-only cycle `τ_C` satisfies `L(τ_C) ≤ α * OPT` and the radial lower bound
satisfies `(2 / Q) * ∑ d(0, v) ≤ OPT`, there exists a cyclic shift `s* : Fin Q` whose feasible
`Q`-capacity routes have total cost at most `(1 + (1 - 1 / Q) * α) * OPT`. -/
theorem hrk85_cyclic_itp_approx_bound {n Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k) (hn : n = k * Q)
    (M : CVRPMetric n) (τ : Equiv.Perm (Fin n)) {α OPT : ℚ}
    (hL : custCycleLen (by rw [hn]; exact Nat.mul_pos hk hQ) M.d τ ≤ α * OPT)
    (hR : (2 / (Q : ℚ)) * (∑ v : Fin n, M.d 0 v.succ) ≤ OPT) :
    ∃ s : Fin Q,
      totalRouteLen M.d (itpCyclicRoutes hQ hk hn τ s) ≤
        (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT := by
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  have havg := hrk85_exact_q_shift_cyclic_average hQ hk hn M τ
  have h1m : 0 ≤ (1 : ℚ) - 1 / (Q : ℚ) := by
    have h1Q : (1 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ
    have : (1 : ℚ) / (Q : ℚ) ≤ 1 := (div_le_one hQ_pos).mpr h1Q
    linarith
  have hbound : ((1 : ℚ) / (Q : ℚ)) *
      (∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes hQ hk hn τ s)) ≤
      (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT := by
    rw [havg]
    nlinarith
  by_contra hnone
  push Not at hnone
  have hsum_gt : (Q : ℚ) * ((1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT) <
      ∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes hQ hk hn τ s) := by
    have hne : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun s _ => hnone s
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have havg_gt : (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT <
      ((1 : ℚ) / (Q : ℚ)) * (∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes hQ hk hn τ s)) := by
    have hQne : (Q : ℚ) ≠ 0 := ne_of_gt hQ_pos
    have : ((1 : ℚ) / (Q : ℚ)) * ((Q : ℚ) * ((1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT)) =
        (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT := by field_simp [hQne]
    rw [← this]
    exact mul_lt_mul_of_pos_left hsum_gt (div_pos zero_lt_one hQ_pos)
  linarith

/-! ## Section 3: `Altinkemer–Gavish '90` Splittable & `Altinkemer–Gavish '87` Bounded-Capacity Unsplittable `CVRP` -/

/-- Split a list into consecutive non-empty chunks of length `≤ Q` (`Q > 0`), with every non-final
chunk having exact length `Q`. -/
def chunksOf {α : Type} (Q : ℕ) (hQ : 0 < Q) : List α → List (List α)
  | [] => []
  | x :: xs =>
    (x :: xs.take (Q - 1)) :: chunksOf Q hQ (xs.drop (Q - 1))
termination_by l => l.length
decreasing_by
  simp only [List.length_cons, List.length_drop]
  omega

/-- Flattening `chunksOf Q hQ l` recovers `l` verbatim. -/
theorem chunksOf_flatten {α : Type} (Q : ℕ) (hQ : 0 < Q) (l : List α) :
    (chunksOf Q hQ l).flatten = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h m ih =>
    cases l with
    | nil => simp [chunksOf]
    | cons x xs =>
      rw [chunksOf, List.flatten_cons]
      have hlen : (xs.drop (Q - 1)).length < m := by
        simp only [List.length_cons] at hn
        simp only [List.length_drop]; omega
      rw [ih _ hlen _ rfl]
      simp [List.take_append_drop]

/-- Every chunk in `chunksOf Q hQ l` is non-empty and has length `≤ Q`. -/
theorem chunksOf_bounds {α : Type} (Q : ℕ) (hQ : 0 < Q) (l : List α) :
    ∀ R ∈ chunksOf Q hQ l, 1 ≤ R.length ∧ R.length ≤ Q := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h m ih =>
    cases l with
    | nil => simp [chunksOf]
    | cons x xs =>
      intro R hR
      rw [chunksOf, List.mem_cons] at hR
      rcases hR with rfl | hmem
      · simp only [List.length_cons, List.length_take]
        omega
      · have hlen : (xs.drop (Q - 1)).length < m := by
          simp only [List.length_cons] at hn
          simp only [List.length_drop]; omega
        exact ih _ hlen _ rfl R hmem

/-- Divisibility-free `Q`-shift path-`ITP` routes on an arbitrary sequence `seq : List (Fin n)`:
for `s = 0`, chunks of size `Q`; for `0 < s < Q`, a prefix chunk of size `s` followed by chunks of
size `Q`. -/
def pathShiftRoutes {n Q : ℕ} (hQ : 0 < Q) (s : Fin Q) (seq : List (Fin n)) :
    List (List (Fin n)) :=
  if s.val = 0 then chunksOf Q hQ seq
  else match seq.take s.val with
    | [] => []
    | first => first :: chunksOf Q hQ (seq.drop s.val)

/-- Every route in `pathShiftRoutes hQ s seq` is non-empty, has length `≤ Q`, and concatenating
all routes recovers `seq` verbatim. -/
theorem pathShiftRoutes_spec {n Q : ℕ} (hQ : 0 < Q) (s : Fin Q) (seq : List (Fin n)) :
    (pathShiftRoutes hQ s seq).flatten = seq ∧
    (∀ R ∈ pathShiftRoutes hQ s seq, 1 ≤ R.length ∧ R.length ≤ Q) := by
  unfold pathShiftRoutes
  split_ifs with hs0
  · exact ⟨chunksOf_flatten Q hQ seq, chunksOf_bounds Q hQ seq⟩
  · cases htk : seq.take s.val with
    | nil =>
      have hseq : seq = [] := by
        have hlen : (seq.take s.val).length = 0 := by rw [htk]; rfl
        rw [List.length_take] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hseq; simp
    | cons a as =>
      refine ⟨?_, ?_⟩
      · rw [List.flatten_cons, chunksOf_flatten Q hQ, ← htk, List.take_append_drop]
      · intro R hR
        rw [List.mem_cons] at hR
        rcases hR with rfl | hmem
        · have hlen : (a :: as).length = min s.val seq.length := by
            rw [← htk, List.length_take]
          exact ⟨by simp, by have := s.isLt; omega⟩
        · exact chunksOf_bounds Q hQ _ R hmem

/-- Recursive tail-cost evaluator for shift `s : Fin Q` at 1-based step index `idx`. -/
def shiftTailCost {n Q : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ) (s : Fin Q) :
    ℕ → Fin n → List (Fin n) → ℚ
  | _, p, [] => d p.succ 0
  | idx, p, x :: xs =>
    (if idx % Q = s.val then d p.succ 0 + d 0 x.succ else d p.succ x.succ) +
      shiftTailCost d s (idx + 1) x xs

/-- Relating `chunksOf` cost to `shiftTailCost` at offset `idx` where `idx % Q = s.val`. -/
theorem totalRouteLen_chunksOf_eq_shiftTailCost {n Q : ℕ} (hQ : 0 < Q)
    (d : Fin (n + 1) → Fin (n + 1) → ℚ) (s : Fin Q) :
    ∀ (seq : List (Fin n)) (u : Fin n) (us : List (Fin n)) (idx : ℕ),
      seq = u :: us → idx % Q = s.val →
      totalRouteLen d (chunksOf Q hQ seq) =
        d 0 u.succ + shiftTailCost d s (idx + 1) u us := by
  intro seq
  induction hn : seq.length using Nat.strong_induction_on generalizing seq with
  | h m ih =>
    intro u us idx hseq hmod
    subst hseq
    rw [chunksOf]
    have hcons_tot :
        totalRouteLen d ((u :: us.take (Q - 1)) :: chunksOf Q hQ (us.drop (Q - 1))) =
        d 0 u.succ + pathLen d u (us.take (Q - 1)) +
          d (lastCust u (us.take (Q - 1))).succ 0 +
          totalRouteLen d (chunksOf Q hQ (us.drop (Q - 1))) := by
      simp only [totalRouteLen, List.map_cons, List.sum_cons, routeLen]
    rw [hcons_tot]
    have hstep : ∀ (k : ℕ) (p : Fin n) (ys : List (Fin n)) (j : ℕ),
        ys.length < m →
        (∀ t, t < k → (j + t) % Q ≠ s.val) →
        (j + k) % Q = s.val →
        pathLen d p (ys.take k) + d (lastCust p (ys.take k)).succ 0 +
          totalRouteLen d (chunksOf Q hQ (ys.drop k)) =
          shiftTailCost d s j p ys := by
      intro k
      induction k with
      | zero =>
        intro p ys j hylt _ hj
        simp only [List.take_zero, pathLen, lastCust, zero_add, List.drop_zero]
        cases ys with
        | nil => simp [chunksOf, totalRouteLen, shiftTailCost]
        | cons z zs =>
          have hih := ih (z :: zs).length hylt (z :: zs) rfl z zs j rfl (by simpa using hj)
          rw [hih]
          simp only [shiftTailCost, show j % Q = s.val by simpa using hj, ↓reduceIte]
          ring
      | succ k' ihk =>
        intro p ys j hylt hno hj
        cases ys with
        | nil => simp [chunksOf, totalRouteLen, shiftTailCost, pathLen, lastCust]
        | cons z zs =>
          have hjne : j % Q ≠ s.val := by simpa using hno 0 (Nat.zero_lt_succ k')
          have hno' : ∀ t, t < k' → (j + 1 + t) % Q ≠ s.val := by
            intro t ht
            have := hno (t + 1) (Nat.succ_lt_succ ht)
            simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
          have hj' : (j + 1 + k') % Q = s.val := by
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hj
          have hzlt : zs.length < m := by
            simp only [List.length_cons] at hylt; omega
          simp only [List.take_succ_cons, List.drop_succ_cons, pathLen, lastCust,
            shiftTailCost, hjne, ↓reduceIte]
          have hsub := ihk z zs (j + 1) hzlt hno' hj'
          linarith
    have huslt : us.length < m := by simp only [List.length_cons] at hn; omega
    have hno : ∀ t, t < Q - 1 → (idx + 1 + t) % Q ≠ s.val := by
      intro t ht
      have h1 : (idx + 1 + t) % Q = (s.val + (1 + t)) % Q := by
        rw [Nat.add_assoc, Nat.add_mod, hmod, Nat.add_mod_mod]
      rw [h1]
      intro heq
      have hltQ : 1 + t < Q := by omega
      have hs_lt : s.val < Q := s.isLt
      by_cases hsum : s.val + (1 + t) < Q
      · rw [Nat.mod_eq_of_lt hsum] at heq; omega
      · have hmod2 : (s.val + (1 + t)) % Q = s.val + (1 + t) - Q := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod2] at heq; omega
    have hlast : (idx + 1 + (Q - 1)) % Q = s.val := by
      have : idx + 1 + (Q - 1) = idx + Q := by omega
      rw [this, Nat.add_mod_right, hmod]
    have htail := hstep (Q - 1) u us (idx + 1) huslt hno hlast
    linarith

/-- Exact closed-form cost of `pathShiftRoutes hQ s (u :: us)` for every `s : Fin Q`. -/
theorem totalRouteLen_pathShiftRoutes_eq_shiftTailCost {n Q : ℕ} (hQ : 0 < Q)
    (d : Fin (n + 1) → Fin (n + 1) → ℚ) (s : Fin Q) (u : Fin n) (us : List (Fin n)) :
    totalRouteLen d (pathShiftRoutes hQ s (u :: us)) =
      d 0 u.succ + shiftTailCost d s 1 u us := by
  unfold pathShiftRoutes
  split_ifs with hs0
  · exact totalRouteLen_chunksOf_eq_shiftTailCost hQ d s (u :: us) u us 0 rfl
      (by rw [Nat.zero_mod, hs0])
  · have htk : (u :: us).take s.val = u :: us.take (s.val - 1) := by
      cases hs : s.val with
      | zero => omega
      | succ s' => simp
    have hdr : (u :: us).drop s.val = us.drop (s.val - 1) := by
      cases hs : s.val with
      | zero => omega
      | succ s' => simp
    rw [htk, hdr]
    have hcons_tot :
        totalRouteLen d ((u :: us.take (s.val - 1)) :: chunksOf Q hQ (us.drop (s.val - 1))) =
        d 0 u.succ + pathLen d u (us.take (s.val - 1)) +
          d (lastCust u (us.take (s.val - 1))).succ 0 +
          totalRouteLen d (chunksOf Q hQ (us.drop (s.val - 1))) := by
      simp only [totalRouteLen, List.map_cons, List.sum_cons, routeLen]
    rw [hcons_tot]
    have hstep : ∀ (k : ℕ) (p : Fin n) (ys : List (Fin n)) (j : ℕ),
        (∀ t, t < k → (j + t) % Q ≠ s.val) →
        (j + k) % Q = s.val →
        pathLen d p (ys.take k) + d (lastCust p (ys.take k)).succ 0 +
          totalRouteLen d (chunksOf Q hQ (ys.drop k)) =
          shiftTailCost d s j p ys := by
      intro k
      induction k with
      | zero =>
        intro p ys j _ hj
        simp only [List.take_zero, pathLen, lastCust, zero_add, List.drop_zero]
        cases ys with
        | nil => simp [chunksOf, totalRouteLen, shiftTailCost]
        | cons z zs =>
          have hch := totalRouteLen_chunksOf_eq_shiftTailCost hQ d s (z :: zs) z zs j rfl
            (by simpa using hj)
          rw [hch]
          simp only [shiftTailCost, show j % Q = s.val by simpa using hj, ↓reduceIte]
          ring
      | succ k' ihk =>
        intro p ys j hno hj
        cases ys with
        | nil => simp [chunksOf, totalRouteLen, shiftTailCost, pathLen, lastCust]
        | cons z zs =>
          have hjne : j % Q ≠ s.val := by simpa using hno 0 (Nat.zero_lt_succ k')
          have hno' : ∀ t, t < k' → (j + 1 + t) % Q ≠ s.val := by
            intro t ht
            have := hno (t + 1) (Nat.succ_lt_succ ht)
            simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
          have hj' : (j + 1 + k') % Q = s.val := by
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hj
          simp only [List.take_succ_cons, List.drop_succ_cons, pathLen, lastCust,
            shiftTailCost, hjne, ↓reduceIte]
          linarith [ihk z zs (j + 1) hno' hj']
    have hno : ∀ t, t < s.val - 1 → (1 + t) % Q ≠ s.val := by
      intro t ht
      have := s.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hlast : (1 + (s.val - 1)) % Q = s.val := by
      have : 1 + (s.val - 1) = s.val := by omega
      rw [this, Nat.mod_eq_of_lt s.isLt]
    linarith [hstep (s.val - 1) u us 1 hno hlast]

/-- **Exact Divisibility-Free `Q`-Shift Path-`ITP` Averaging (`ag90_path_q_shift_exact_average`):**
for ANY `Q ≥ 1` and ANY non-empty customer sequence `seq = u :: us` (allowing repeated customers
for demand expansion):
`∑_{s : Fin Q} totalRouteLen M.d (pathShiftRoutes hQ s seq) = (Q - 1) * routeLen M.d seq + 2 * ∑_{c ∈ seq} d(0, c)`. -/
theorem ag90_path_q_shift_exact_average {n Q : ℕ} (hQ : 0 < Q) (M : CVRPMetric n)
    (u : Fin n) (us : List (Fin n)) :
    ∑ s : Fin Q, totalRouteLen M.d (pathShiftRoutes hQ s (u :: us)) =
      ((Q : ℚ) - 1) * routeLen M.d (u :: us) +
        2 * ((u :: us).map (fun c => M.d 0 c.succ)).sum := by
  simp_rw [totalRouteLen_pathShiftRoutes_eq_shiftTailCost hQ M.d]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htail : ∀ (idx : ℕ) (p : Fin n) (rem : List (Fin n)),
      ∑ s : Fin Q, shiftTailCost M.d s idx p rem =
        ((Q : ℚ) - 1) * (pathLen M.d p rem + M.d (lastCust p rem).succ 0) +
          M.d 0 p.succ + 2 * (rem.map (fun c => M.d 0 c.succ)).sum := by
    intro idx p rem
    induction rem generalizing idx p with
    | nil =>
      simp only [shiftTailCost, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, pathLen, lastCust, zero_add, List.map_nil, List.sum_nil, mul_zero, add_zero]
      rw [M.symm p.succ 0]
      ring
    | cons x xs ih =>
      simp only [shiftTailCost]
      rw [Finset.sum_add_distrib, ih (idx + 1) x]
      let s0 : Fin Q := ⟨idx % Q, Nat.mod_lt idx hQ⟩
      have hcut : ∑ s : Fin Q,
          (if idx % Q = s.val then M.d p.succ 0 + M.d 0 x.succ else M.d p.succ x.succ) =
          M.d p.succ 0 + M.d 0 x.succ + ((Q : ℚ) - 1) * M.d p.succ x.succ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)]
        have hs0_eq : idx % Q = s0.val := rfl
        simp only [hs0_eq, ↓reduceIte]
        have hrest : ∑ s ∈ Finset.univ.erase s0,
            (if idx % Q = s.val then M.d p.succ 0 + M.d 0 x.succ else M.d p.succ x.succ) =
            ∑ _s ∈ Finset.univ.erase s0, M.d p.succ x.succ := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hne : s ≠ s0 := (Finset.mem_erase.mp hs).1
          have hne' : idx % Q ≠ s.val := fun heq => hne (Fin.ext heq.symm)
          simp [hne']
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hQ, Nat.cast_one]
      rw [hcut, M.symm p.succ 0]
      simp only [pathLen, lastCust, List.map_cons, List.sum_cons]
      ring
  rw [htail 1 u us]
  simp only [routeLen, List.map_cons, List.sum_cons]
  ring

/-- Demand expansion: replace each customer `c` in `seq` with `dem c` consecutive unit copies. -/
def expandDem {n : ℕ} (dem : Fin n → ℕ) (seq : List (Fin n)) : List (Fin n) :=
  seq.flatMap fun c => List.replicate (dem c) c

/-- Unfolding `expandDem` on `cons`. -/
theorem expandDem_cons {n : ℕ} (dem : Fin n → ℕ) (x : Fin n) (xs : List (Fin n)) :
    expandDem dem (x :: xs) = List.replicate (dem x) x ++ expandDem dem xs := rfl

/-- Expanding consecutive copies of customers with `dem c ≥ 1` leaves `routeLen` invariant
because `M.d c c = 0`. -/
theorem routeLen_expandDem_eq {n : ℕ} (M : CVRPMetric n) (dem : Fin n → ℕ)
    (seq : List (Fin n)) (hpos : ∀ c ∈ seq, 1 ≤ dem c) :
    routeLen M.d (expandDem dem seq) = routeLen M.d seq := by
  have hrep : ∀ (c : Fin n) (k : ℕ) (rest : List (Fin n)),
      pathLen M.d c (List.replicate k c ++ rest) = pathLen M.d c rest ∧
      lastCust c (List.replicate k c ++ rest) = lastCust c rest := by
    intro c k rest
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, pathLen, lastCust, M.self_zero, zero_add]
      exact ih
  cases seq with
  | nil => simp [expandDem, routeLen]
  | cons u us =>
    have hu : 1 ≤ dem u := hpos u (List.mem_cons_self ..)
    have hdem_u : List.replicate (dem u) u = u :: List.replicate (dem u - 1) u := by
      cases hd : dem u with
      | zero => omega
      | succ k => simp [List.replicate_succ]
    rw [expandDem_cons, hdem_u, List.cons_append]
    simp only [routeLen]
    obtain ⟨hp1, hl1⟩ := hrep u (dem u - 1) (expandDem dem us)
    rw [hp1, hl1]
    suffices h : ∀ (p : Fin n) (ws : List (Fin n)),
        (∀ c ∈ ws, 1 ≤ dem c) →
        pathLen M.d p (expandDem dem ws) = pathLen M.d p ws ∧
        lastCust p (expandDem dem ws) = lastCust p ws by
      obtain ⟨hp2, hl2⟩ := h u us fun c hc => hpos c (List.mem_cons_of_mem u hc)
      rw [hp2, hl2]
    intro p ws
    induction ws generalizing p with
    | nil => intro _; simp [expandDem, pathLen, lastCust]
    | cons v vs ih =>
      intro hvpos
      have hv : 1 ≤ dem v := hvpos v (List.mem_cons_self ..)
      have hdem_v : List.replicate (dem v) v = v :: List.replicate (dem v - 1) v := by
        cases hd : dem v with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [expandDem_cons, hdem_v, List.cons_append]
      simp only [pathLen, lastCust]
      obtain ⟨hpr, hlr⟩ := hrep v (dem v - 1) (expandDem dem vs)
      rw [hpr, hlr]
      obtain ⟨hpv, hlv⟩ := ih v fun c hc => hvpos c (List.mem_cons_of_mem v hc)
      rw [hpv, hlv]
      exact ⟨rfl, rfl⟩

/-- Radial sum over `expandDem dem seq` equals the demand-weighted radial sum over `seq`. -/
theorem radial_sum_expandDem {n : ℕ} (d : Fin (n + 1) → Fin (n + 1) → ℚ)
    (dem : Fin n → ℕ) (seq : List (Fin n)) :
    ((expandDem dem seq).map (fun c => d 0 c.succ)).sum =
      (seq.map (fun c => (dem c : ℚ) * d 0 c.succ)).sum := by
  induction seq with
  | nil => simp [expandDem]
  | cons x xs ih =>
    rw [expandDem_cons]
    simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, List.map_cons, List.sum_cons]
    exact congrArg _ ih

/-- Count of customer `c` in `expandDem dem seq` when `seq` is `Nodup`. -/
theorem count_expandDem_of_nodup {n : ℕ} (dem : Fin n → ℕ) (seq : List (Fin n))
    (hnod : seq.Nodup) (c : Fin n) :
    (expandDem dem seq).count c = if c ∈ seq then dem c else 0 := by
  induction seq with
  | nil => simp [expandDem]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnod
    rw [expandDem_cons, List.count_append, List.count_replicate, ih hnod.2]
    simp only [List.mem_cons]
    by_cases hcx : c = x
    · subst hcx
      simp [hnod.1]
    · have hne : x ≠ c := Ne.symm hcx
      have hb : (x == c) = false := beq_false_of_ne hne
      simp [hb, hcx]

/-- Count of an element across the flattened list equals the sum of counts per route. -/
theorem sum_count_routes {α : Type} [DecidableEq α] (routes : List (List α)) (c : α) :
    ∑ j : Fin routes.length, ((routes.get j).count c : ℚ) = (routes.flatten.count c : ℚ) := by
  induction routes with
  | nil => simp
  | cons R Rs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.flatten_cons, List.count_append, Nat.cast_add]
    exact congrArg (((R.count c : ℕ) : ℚ) + ·) ih

/-- **Altinkemer–Gavish (1990) Arbitrary-Demand Splittable `ITP` Theorem
(`ag90_splittable_itp_approx_bound`):**
for any `n ≥ 1`, capacity `Q ≥ 1`, positive integer demands `dem : Fin n → ℕ`, and tour
`τ : Equiv.Perm (Fin n)` with `openTourLen M.d τ ≤ α * OPT` and radial lower bound
`(2 / Q) * ∑ dem(v) d(0, v) ≤ OPT`, there exists a feasible splittable CVRP solution of cost at
most `(1 + (1 - 1 / Q) * α) * OPT` (`doi:10.1287/trsc.24.4.294`). -/
theorem ag90_splittable_itp_approx_bound {n Q : ℕ} (hn : 0 < n) (hQ : 0 < Q)
    (M : CVRPMetric n) (dem : Fin n → ℕ) (hdem : ∀ c, 1 ≤ dem c)
    (τ : Equiv.Perm (Fin n)) {α OPT : ℚ}
    (hL : openTourLen M.d τ ≤ α * OPT)
    (hR : (2 / (Q : ℚ)) * (∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ) ≤ OPT) :
    ∃ sol : SplittableCVRPSolution (fun c => (dem c : ℚ)) (Q : ℚ),
      totalRouteLen M.d sol.routes ≤ (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT := by
  let seq := expandDem dem (List.ofFn τ)
  have hseq_ne : seq ≠ [] := by
    intro hemp
    have h0 : τ ⟨0, hn⟩ ∈ List.ofFn τ := List.mem_ofFn.mpr ⟨⟨0, hn⟩, rfl⟩
    have hcnt : seq.count (τ ⟨0, hn⟩) = dem (τ ⟨0, hn⟩) := by
      have hnod : (List.ofFn τ).Nodup := List.nodup_ofFn.mpr τ.injective
      rw [count_expandDem_of_nodup dem (List.ofFn τ) hnod]
      simp [h0]
    have hpos := hdem (τ ⟨0, hn⟩)
    rw [hemp, List.count_nil] at hcnt
    omega
  cases hseq_eq : seq with
  | nil => exact absurd hseq_eq hseq_ne
  | cons u us =>
    have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
    have hQ_ne : (Q : ℚ) ≠ 0 := ne_of_gt hQ_pos
    have hsum := ag90_path_q_shift_exact_average hQ M u us
    have hrl : routeLen M.d (u :: us) = openTourLen M.d τ := by
      rw [← hseq_eq]
      exact routeLen_expandDem_eq M dem (List.ofFn τ) fun c _ => hdem c
    have hrad : ((u :: us).map (fun c => M.d 0 c.succ)).sum =
        ∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ := by
      rw [← hseq_eq, radial_sum_expandDem]
      rw [List.map_ofFn, List.sum_ofFn]
      exact Fintype.sum_equiv τ _ _ fun _ => rfl
    rw [hrl, hrad] at hsum
    have h1m : 0 ≤ (1 : ℚ) - 1 / (Q : ℚ) := by
      have h1Q : (1 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ
      have : (1 : ℚ) / (Q : ℚ) ≤ 1 := (div_le_one hQ_pos).mpr h1Q
      linarith
    have havg_le : ((1 : ℚ) / (Q : ℚ)) *
        (∑ s : Fin Q, totalRouteLen M.d (pathShiftRoutes hQ s (u :: us))) ≤
        (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT := by
      rw [hsum]
      have hrew : ((1 : ℚ) / (Q : ℚ)) *
          (((Q : ℚ) - 1) * openTourLen M.d τ +
            2 * ∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ) =
          (1 - (1 : ℚ) / (Q : ℚ)) * openTourLen M.d τ +
            (2 / (Q : ℚ)) * ∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ := by
        field_simp [hQ_ne]
      rw [hrew]
      nlinarith
    have hex_s : ∃ s : Fin Q,
        totalRouteLen M.d (pathShiftRoutes hQ s (u :: us)) ≤
          (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT := by
      by_contra hnone
      push Not at hnone
      have hne : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne fun s _ => hnone s
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      have : (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT <
          ((1 : ℚ) / (Q : ℚ)) *
            (∑ s : Fin Q, totalRouteLen M.d (pathShiftRoutes hQ s (u :: us))) := by
        have hrew : ((1 : ℚ) / (Q : ℚ)) *
            ((Q : ℚ) * ((1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT)) =
            (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT := by field_simp [hQ_ne]
        rw [← hrew]
        exact mul_lt_mul_of_pos_left hlt (div_pos zero_lt_one hQ_pos)
      linarith
    obtain ⟨s, hs⟩ := hex_s
    obtain ⟨hflat, hbnd⟩ := pathShiftRoutes_spec hQ s (u :: us)
    let routes := pathShiftRoutes hQ s (u :: us)
    let sol : SplittableCVRPSolution (fun c => (dem c : ℚ)) (Q : ℚ) := {
      routes := routes
      alloc := fun j c => ((routes.get j).count c : ℚ)
      alloc_nonneg := fun j c => Nat.cast_nonneg _
      alloc_support := fun j c hpos => by
        have hc : 0 < (routes.get j).count c := by exact_mod_cast hpos
        exact List.count_pos_iff.mp hc
      cap_bound := fun j => by
        have hsum_cnt : ∑ c : Fin n, (routes.get j).count c = (routes.get j).length :=
          sum_count_fin_eq_length (routes.get j)
        have hleQ : (routes.get j).length ≤ Q := (hbnd _ (List.get_mem _ _)).2
        have hcast : ∑ c : Fin n, ((routes.get j).count c : ℚ) = ((routes.get j).length : ℚ) := by
          rw [← Nat.cast_sum, hsum_cnt]
        rw [hcast]
        exact_mod_cast hleQ
      demand_met := fun c => by
        rw [sum_count_routes routes c, hflat, ← hseq_eq]
        have hnod : (List.ofFn τ).Nodup := List.nodup_ofFn.mpr τ.injective
        rw [count_expandDem_of_nodup dem (List.ofFn τ) hnod]
        have hmem : c ∈ List.ofFn τ := List.mem_ofFn.mpr ⟨τ.symm c, τ.apply_symm_apply c⟩
        simp [hmem]
    }
    exact ⟨sol, hs⟩

/-- A feasible **unsplittable** CVRP solution for integer demands `dem : Fin n → ℕ` and integer
capacity `Q`: each customer `c` is assigned wholly to one route `owner c` that visits `c`, and
the total demand assigned to each route is at most `Q`. -/
structure UnsplittableCVRPSolution {n : ℕ} (dem : Fin n → ℕ) (Q : ℕ) where
  -- Collection of depot-returning vehicle routes.
  routes : List (List (Fin n))
  -- Unique route serving customer `c` unsplittably.
  owner : Fin n → Fin routes.length
  -- Route `owner c` actually visits customer `c`.
  visits : ∀ c, c ∈ routes.get (owner c)
  -- Total unsplittable demand assigned to route `j` does not exceed `Q`.
  cap_bound : ∀ j, ∑ c ∈ Finset.univ.filter (fun x => owner x = j), dem c ≤ Q

/-- Contiguous-block capacity absorption lemma: if `seq = expandDem dem base` (`base.Nodup`,
`∀ c ∈ base, 1 ≤ dem c ≤ H`) is partitioned into blocks `routes` with `routes.flatten = seq` and
each `R.length ≤ H`, and each `c ∈ base` is assigned to the FIRST route index `owner c`
containing `c`, then every route `j` receives total unsplittable demand at most `2 * H`. -/
theorem unsplittable_absorption_cap_bound {n H : ℕ} (dem : Fin n → ℕ) (base : List (Fin n))
    (hnod : base.Nodup) (hdem_hi : ∀ c ∈ base, dem c ≤ H)
    (routes : List (List (Fin n))) (hflat : routes.flatten = expandDem dem base)
    (hbnd : ∀ R ∈ routes, 1 ≤ R.length ∧ R.length ≤ H)
    (owner : ∀ c, c ∈ base → Fin routes.length)
    (howner_first : ∀ c (hc : c ∈ base),
      c ∈ routes.get (owner c hc) ∧
      ∀ j : Fin routes.length, j.val < (owner c hc).val → c ∉ routes.get j) :
    ∀ j : Fin routes.length,
      ∑ c ∈ base.toFinset.filter (fun x => ∃ hx : x ∈ base, owner x hx = j), dem c ≤ 2 * H := by
  intro j
  let R := routes.get j
  have hR_ne : R ≠ [] := List.ne_nil_of_length_pos (hbnd R (List.get_mem _ _)).1
  let lastR : Fin n := R.getLast hR_ne
  have hnonlast : ∀ c (hc : c ∈ base), owner c hc = j → c ≠ lastR → dem c ≤ R.count c := by
    intro c hc hoj hne
    have hsplit : routes = routes.take j.val ++ [R] ++ routes.drop (j.val + 1) := by
      have h2 : routes.drop j.val = R :: routes.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons j.isLt]; rfl
      calc routes = routes.take j.val ++ routes.drop j.val :=
            (List.take_append_drop j.val routes).symm
        _ = routes.take j.val ++ (R :: routes.drop (j.val + 1)) := by rw [h2]
        _ = routes.take j.val ++ [R] ++ routes.drop (j.val + 1) := by simp [List.append_assoc]
    have hflat_split : expandDem dem base =
        (routes.take j.val).flatten ++ R ++ (routes.drop (j.val + 1)).flatten := by
      rw [← hflat]
      conv_lhs => rw [hsplit]
      simp [List.flatten_append, List.append_assoc]
    have hc_not_pre : c ∉ (routes.take j.val).flatten := by
      rw [List.mem_flatten]
      rintro ⟨R', hR', hcR'⟩
      obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hR'
      have hk_len : k < j.val := by
        rw [List.length_take] at hk_lt; omega
      have hk_r : k < routes.length := lt_trans hk_len j.isLt
      have hget : (routes.take j.val)[k] = routes.get ⟨k, hk_r⟩ := by
        simp [List.getElem_take]
      rw [hget] at hcR'
      exact (howner_first c hc).2 ⟨k, hk_r⟩ (by simpa [hoj] using hk_len) hcR'
    have hc_not_suf : c ∉ (routes.drop (j.val + 1)).flatten := by
      intro hcsuf
      have hcontig : ∀ (l : List (Fin n)), l.Nodup →
          ∀ (p q r : List (Fin n)), expandDem dem l = p ++ q ++ r →
            c ∈ p → c ∈ r → ∀ b ∈ q, b = c := by
        intro l hl
        induction l with
        | nil =>
          intro p q r heq hcp _
          simp only [expandDem, List.flatMap_nil] at heq
          have hlen0 : p.length = 0 := by
            have := congrArg List.length heq
            simp only [List.length_nil, List.length_append] at this
            omega
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero hlen0
          subst hp0; simp at hcp
        | cons x xs ihl =>
          rw [List.nodup_cons] at hl
          intro p q r heq hcp hcr b hbq
          rw [expandDem_cons] at heq
          by_cases hcx : x = c
          · subst hcx
            have hnotxs : x ∉ expandDem dem xs := by
              rw [expandDem, List.mem_flatMap]
              rintro ⟨y, hy, hcy⟩
              have heqy : x = y := List.eq_of_mem_replicate hcy
              exact hl.1 (heqy ▸ hy)
            have hlen_pq : (p ++ q).length < (List.replicate (dem x) x).length := by
              by_contra hge
              push Not at hge
              have hdrop : (List.replicate (dem x) x ++ expandDem dem xs).drop (p ++ q).length =
                  (expandDem dem xs).drop ((p ++ q).length - (List.replicate (dem x) x).length) := by
                rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append]
              have hr_eq : r =
                  (List.replicate (dem x) x ++ expandDem dem xs).drop (p ++ q).length := by
                rw [heq, List.drop_left]
              rw [hr_eq, hdrop] at hcr
              exact hnotxs (List.mem_of_mem_drop hcr)
            have hbq_rep : b ∈ List.replicate (dem x) x := by
              have htake : p ++ q =
                  (List.replicate (dem x) x ++ expandDem dem xs).take (p ++ q).length := by
                rw [heq, List.take_left]
              have hbq_pq : b ∈ p ++ q := List.mem_append_right p hbq
              rw [htake, List.take_append_of_le_length (Nat.le_of_lt hlen_pq)] at hbq_pq
              exact List.mem_of_mem_take hbq_pq
            exact List.eq_of_mem_replicate hbq_rep
          · have hnotrep : c ∉ List.replicate (dem x) x :=
              fun h => hcx (List.eq_of_mem_replicate h).symm
            have hlen_p : (List.replicate (dem x) x).length ≤ p.length := by
              by_contra hlt
              push Not at hlt
              have htake : p = (List.replicate (dem x) x ++ expandDem dem xs).take p.length := by
                rw [heq, List.append_assoc, List.take_left]
              rw [htake, List.take_append_of_le_length (Nat.le_of_lt hlt)] at hcp
              exact hnotrep (List.mem_of_mem_take hcp)
            let p' := p.drop (List.replicate (dem x) x).length
            have heq' : expandDem dem xs = p' ++ q ++ r := by
              have h1 := congrArg (List.drop (List.replicate (dem x) x).length) heq
              rw [List.drop_left] at h1
              rw [List.append_assoc, List.drop_append_of_le_length hlen_p, ← List.append_assoc] at h1
              exact h1
            have hcp' : c ∈ p' := by
              have htake_p : p.take (List.replicate (dem x) x).length = List.replicate (dem x) x := by
                have h1 := congrArg (List.take (List.replicate (dem x) x).length) heq
                rw [List.take_left] at h1
                rw [List.append_assoc, List.take_append_of_le_length hlen_p] at h1
                exact h1.symm
              have hmem_split : c ∈ p.take (List.replicate (dem x) x).length ++ p' := by
                simpa [p'] using hcp
              rcases List.mem_append.mp hmem_split with h1 | h2
              · rw [htake_p] at h1; exact absurd h1 hnotrep
              · exact h2
            exact ihl hl.2 p' q r heq' hcp' hcr b hbq
      have hR_split : R = R.dropLast ++ [lastR] := (List.dropLast_append_getLast hR_ne).symm
      have hcR : c ∈ R := by
        dsimp [R]; rw [← hoj]; exact (howner_first c hc).1
      have hc_dropLast : c ∈ R.dropLast := by
        rw [hR_split, List.mem_append, List.mem_singleton] at hcR
        rcases hcR with h1 | h2
        · exact h1
        · exact absurd h2 hne
      have heq_all : expandDem dem base =
          ((routes.take j.val).flatten ++ R.dropLast) ++ [lastR] ++
            (routes.drop (j.val + 1)).flatten := by
        rw [hflat_split]
        conv_lhs => rw [hR_split]
        simp [List.append_assoc]
      have hlast_eq_c := hcontig base hnod _ [lastR] _ heq_all
        (List.mem_append_right _ hc_dropLast) hcsuf lastR (List.mem_singleton_self _)
      exact hne hlast_eq_c.symm
    have hcnt_all : (expandDem dem base).count c = dem c := by
      rw [count_expandDem_of_nodup dem base hnod]
      simp [hc]
    have hcnt_split : (expandDem dem base).count c =
        (routes.take j.val).flatten.count c + R.count c + (routes.drop (j.val + 1)).flatten.count c := by
      rw [hflat_split, List.count_append, List.count_append]
    have h0pre : (routes.take j.val).flatten.count c = 0 := List.count_eq_zero.mpr hc_not_pre
    have h0suf : (routes.drop (j.val + 1)).flatten.count c = 0 := List.count_eq_zero.mpr hc_not_suf
    omega
  let Sj := base.toFinset.filter (fun x => ∃ hx : x ∈ base, owner x hx = j)
  have hsum_erase : ∑ c ∈ Sj.erase lastR, dem c ≤ R.length := by
    have hle_cnt : ∑ c ∈ Sj.erase lastR, dem c ≤ ∑ c ∈ Sj.erase lastR, R.count c := by
      refine Finset.sum_le_sum fun c hc => ?_
      rw [Finset.mem_erase] at hc
      have hmem_s := Finset.mem_filter.mp hc.2
      obtain ⟨hcb, hoj⟩ := hmem_s.2
      exact hnonlast c hcb hoj hc.1
    have hsum_all : ∑ c : Fin n, R.count c = R.length := sum_count_fin_eq_length R
    have hsub : ∑ c ∈ Sj.erase lastR, R.count c ≤ ∑ c : Fin n, R.count c :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hR_le : R.length ≤ H := (hbnd R (List.get_mem _ _)).2
  change ∑ c ∈ Sj, dem c ≤ 2 * H
  by_cases hlast_in : lastR ∈ Sj
  · rw [← Finset.add_sum_erase Sj dem hlast_in]
    have hlast_base : lastR ∈ base := List.mem_toFinset.mp (Finset.mem_filter.mp hlast_in).1
    have hlast_le : dem lastR ≤ H := hdem_hi lastR hlast_base
    omega
  · have her : Sj.erase lastR = Sj := Finset.erase_eq_of_notMem hlast_in
    rw [← her]
    omega

/-- **Altinkemer–Gavish (1987) Bounded-Capacity Unsplittable `CVRP` Theorem
(`ag87_unsplittable_bounded_capacity_approx`):**
for every even capacity `Q = 2 * H` (`H ≥ 1`), arbitrary integer demands `1 ≤ dem c ≤ Q`, and
tour `τ : Equiv.Perm (Fin n)` satisfying `openTourLen M.d τ ≤ α * OPT` and radial lower bound
`(2 / Q) * ∑ dem(v) d(0, v) ≤ OPT`, there exists a feasible **unsplittable** CVRP solution of cost
at most `((1 - 2 / Q) * α + 2) * OPT = (α + 2 - 2 * α / Q) * OPT`
(`doi:10.1016/0167-6377(87)90012-5`). -/
theorem ag87_unsplittable_bounded_capacity_approx {n H : ℕ} (hH : 0 < H)
    (M : CVRPMetric n) (dem : Fin n → ℕ)
    (hdem_lo : ∀ c, 1 ≤ dem c) (hdem_hi : ∀ c, dem c ≤ 2 * H)
    (τ : Equiv.Perm (Fin n)) {α OPT : ℚ}
    (hL : openTourLen M.d τ ≤ α * OPT)
    (hR : (2 / ((2 * H : ℕ) : ℚ)) * (∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ) ≤ OPT) :
    ((1 - (2 : ℚ) / ((2 * H : ℕ) : ℚ)) * α + 2 = α + 2 - 2 * α / ((2 * H : ℕ) : ℚ)) ∧
    ∃ sol : UnsplittableCVRPSolution dem (2 * H),
      totalRouteLen M.d sol.routes ≤ ((1 - (2 : ℚ) / ((2 * H : ℕ) : ℚ)) * α + 2) * OPT := by
  classical
  have hQ_pos : (0 : ℚ) < ((2 * H : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hH
  have hH_pos : (0 : ℚ) < (H : ℚ) := by exact_mod_cast hH
  have hH_ne : (H : ℚ) ≠ 0 := ne_of_gt hH_pos
  have halg : (1 - (2 : ℚ) / ((2 * H : ℕ) : ℚ)) * α + 2 =
      α + 2 - 2 * α / ((2 * H : ℕ) : ℚ) := by ring
  refine ⟨halg, ?_⟩
  let bigList : List (Fin n) := (List.ofFn τ).filter (fun c => decide (H < dem c))
  let smallList : List (Fin n) := (List.ofFn τ).filter (fun c => decide (dem c ≤ H))
  let bigRoutes : List (List (Fin n)) := bigList.map fun c => [c]
  have hbig_cost : totalRouteLen M.d bigRoutes =
      ∑ c ∈ Finset.univ.filter (fun x : Fin n => H < dem x), 2 * M.d 0 c.succ := by
    have hmap : totalRouteLen M.d bigRoutes =
        (bigList.map (fun c => 2 * M.d 0 c.succ)).sum := by
      unfold totalRouteLen bigRoutes
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      simp [Function.comp, routeLen, pathLen, lastCust, M.symm c.succ 0]
      ring
    rw [hmap]
    have hnod : bigList.Nodup := (List.nodup_ofFn.mpr τ.injective).filter _
    have hfinset : bigList.toFinset = Finset.univ.filter (fun x : Fin n => H < dem x) := by
      ext x
      simp only [List.mem_toFinset, bigList, List.mem_filter, List.mem_ofFn,
        decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨⟨τ.symm x, τ.apply_symm_apply x⟩, h⟩⟩
    rw [← hfinset, ← List.sum_toFinset _ hnod]
  have hbig_le_rad : totalRouteLen M.d bigRoutes ≤
      (4 / ((2 * H : ℕ) : ℚ)) *
        ∑ c ∈ Finset.univ.filter (fun x : Fin n => H < dem x), (dem c : ℚ) * M.d 0 c.succ := by
    rw [hbig_cost, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hgt : H < dem c := (Finset.mem_filter.mp hc).2
    have hle : (H : ℚ) ≤ (dem c : ℚ) := by exact_mod_cast Nat.le_of_lt hgt
    have hdnn : 0 ≤ M.d 0 c.succ := M.nonneg _ _
    have h1 : (2 : ℚ) ≤ (4 / ((2 * H : ℕ) : ℚ)) * (dem c : ℚ) := by
      have hcast : ((2 * H : ℕ) : ℚ) = 2 * (H : ℚ) := by push_cast; ring
      rw [hcast]
      have hdiv : (4 / (2 * (H : ℚ))) * (dem c : ℚ) = 2 * ((dem c : ℚ) / (H : ℚ)) := by
        field_simp [hH_ne]; ring
      rw [hdiv]
      have hge1 : (1 : ℚ) ≤ (dem c : ℚ) / (H : ℚ) := (one_le_div hH_pos).mpr hle
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hdnn
    linarith
  have h1m : 0 ≤ (1 : ℚ) - 2 / ((2 * H : ℕ) : ℚ) := by
    have h2Q : (2 : ℚ) ≤ ((2 * H : ℕ) : ℚ) := by
      have : 2 ≤ 2 * H := by omega
      exact_mod_cast this
    have : (2 : ℚ) / ((2 * H : ℕ) : ℚ) ≤ 1 := (div_le_one hQ_pos).mpr h2Q
    linarith
  have hrad_split :
      (∑ c ∈ Finset.univ.filter (fun x : Fin n => H < dem x), (dem c : ℚ) * M.d 0 c.succ) +
      (∑ c ∈ Finset.univ.filter (fun x : Fin n => dem x ≤ H), (dem c : ℚ) * M.d 0 c.succ) =
      ∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ := by
    have hcompl : Finset.univ.filter (fun x : Fin n => dem x ≤ H) =
        Finset.univ.filter (fun x : Fin n => ¬ (H < dem x)) := by
      ext x; simp [not_lt]
    rw [hcompl]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => H < dem x) _
  by_cases hsmall_nil : smallList = []
  · have hall_big : ∀ c : Fin n, H < dem c := by
      intro c
      by_contra hle
      push Not at hle
      have hmem : c ∈ smallList := by
        simp only [smallList, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
        exact ⟨⟨τ.symm c, τ.apply_symm_apply c⟩, hle⟩
      simp [hsmall_nil] at hmem
    have hex_big : ∀ c : Fin n, ∃ j : Fin bigRoutes.length, bigRoutes.get j = [c] := by
      intro c
      have hmem : [c] ∈ bigRoutes := by
        refine List.mem_map.mpr ⟨c, ?_, rfl⟩
        simp only [bigList, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
        exact ⟨⟨τ.symm c, τ.apply_symm_apply c⟩, hall_big c⟩
      exact List.mem_iff_get.mp hmem
    choose own hown using hex_big
    let sol : UnsplittableCVRPSolution dem (2 * H) := {
      routes := bigRoutes
      owner := own
      visits := fun c => by rw [hown c]; exact List.mem_singleton_self c
      cap_bound := fun j => by
        have hsub : Finset.univ.filter (fun x => own x = j) ⊆
            (bigRoutes.get j).toFinset := by
          intro x hx
          rw [List.mem_toFinset]
          have hxj : own x = j := (Finset.mem_filter.mp hx).2
          rw [← hxj, hown x]; exact List.mem_singleton_self x
        obtain ⟨y, _, hy⟩ := List.mem_map.mp (List.get_mem bigRoutes j)
        have hcard : Finset.univ.filter (fun x => own x = j) ⊆ {y} := by
          intro x hx
          have := hsub hx
          rw [← hy] at this
          simpa using this
        calc ∑ c ∈ Finset.univ.filter (fun x => own x = j), dem c
            ≤ ∑ c ∈ ({y} : Finset (Fin n)), dem c :=
              Finset.sum_le_sum_of_subset_of_nonneg hcard fun _ _ _ => Nat.zero_le _
          _ = dem y := Finset.sum_singleton _ _
          _ ≤ 2 * H := hdem_hi y
    }
    refine ⟨sol, ?_⟩
    have hsm0 : ∑ c ∈ Finset.univ.filter (fun x : Fin n => dem x ≤ H),
        (dem c : ℚ) * M.d 0 c.succ = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      exact absurd (hall_big c) (not_lt.mpr (Finset.mem_filter.mp hc).2)
    have htot_rad : (4 / ((2 * H : ℕ) : ℚ)) *
        ∑ c ∈ Finset.univ.filter (fun x : Fin n => H < dem x), (dem c : ℚ) * M.d 0 c.succ ≤
        2 * OPT := by
      have hsum_eq : ∑ c ∈ Finset.univ.filter (fun x : Fin n => H < dem x),
          (dem c : ℚ) * M.d 0 c.succ = ∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ := by
        linarith
      rw [hsum_eq]
      have : (4 / ((2 * H : ℕ) : ℚ)) * ∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ =
          2 * ((2 / ((2 * H : ℕ) : ℚ)) * ∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ) := by ring
      rw [this]; linarith
    have hL_nn : 0 ≤ α * OPT := le_trans (routeLen_nonneg M _) hL
    have hbig_le2 : totalRouteLen M.d sol.routes ≤ 2 * OPT := hbig_le_rad.trans htot_rad
    nlinarith
  · let smallExp := expandDem dem smallList
    have hsmallExp_ne : smallExp ≠ [] := by
      cases hs : smallList with
      | nil => exact absurd hs hsmall_nil
      | cons a as =>
        intro hemp
        have ha : 1 ≤ dem a := hdem_lo a
        have hnod : smallList.Nodup := (List.nodup_ofFn.mpr τ.injective).filter _
        have hcnt := count_expandDem_of_nodup dem smallList hnod a
        have hmem_a : a ∈ smallList := by rw [hs]; exact List.mem_cons_self ..
        simp only [hmem_a, ↓reduceIte] at hcnt
        change smallExp.count a = dem a at hcnt
        rw [hemp, List.count_nil] at hcnt
        omega
    cases hse : smallExp with
    | nil => exact absurd hse hsmallExp_ne
    | cons u us =>
      have hsmall_nod : smallList.Nodup := (List.nodup_ofFn.mpr τ.injective).filter _
      have hsmall_len : routeLen M.d (u :: us) ≤ openTourLen M.d τ := by
        rw [← hse]
        rw [routeLen_expandDem_eq M dem smallList fun c _ => hdem_lo c]
        exact routeLen_sublist_le M List.filter_sublist
      have hsmall_rad : ((u :: us).map (fun c => M.d 0 c.succ)).sum =
          ∑ c ∈ Finset.univ.filter (fun x : Fin n => dem x ≤ H), (dem c : ℚ) * M.d 0 c.succ := by
        rw [← hse, radial_sum_expandDem]
        have hfinset : smallList.toFinset = Finset.univ.filter (fun x : Fin n => dem x ≤ H) := by
          ext x
          simp only [List.mem_toFinset, smallList, List.mem_filter, List.mem_ofFn,
            decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨⟨τ.symm x, τ.apply_symm_apply x⟩, h⟩⟩
        rw [← hfinset, ← List.sum_toFinset _ hsmall_nod]
      have hsum_H := ag90_path_q_shift_exact_average hH M u us
      rw [hsmall_rad] at hsum_H
      let targetSmall : ℚ :=
        (1 - (2 : ℚ) / ((2 * H : ℕ) : ℚ)) * openTourLen M.d τ +
          (4 / ((2 * H : ℕ) : ℚ)) *
            ∑ c ∈ Finset.univ.filter (fun x : Fin n => dem x ≤ H), (dem c : ℚ) * M.d 0 c.succ
      have havg_small : ((1 : ℚ) / (H : ℚ)) *
          (∑ s : Fin H, totalRouteLen M.d (pathShiftRoutes hH s (u :: us))) ≤ targetSmall := by
        rw [hsum_H]
        have hQ2H : ((2 * H : ℕ) : ℚ) = 2 * (H : ℚ) := by push_cast; ring
        have hrew : ((1 : ℚ) / (H : ℚ)) *
            (((H : ℚ) - 1) * routeLen M.d (u :: us) +
              2 * ∑ c ∈ Finset.univ.filter (fun x : Fin n => dem x ≤ H),
                (dem c : ℚ) * M.d 0 c.succ) =
            (1 - (2 : ℚ) / ((2 * H : ℕ) : ℚ)) * routeLen M.d (u :: us) +
              (4 / ((2 * H : ℕ) : ℚ)) *
                ∑ c ∈ Finset.univ.filter (fun x : Fin n => dem x ≤ H),
                  (dem c : ℚ) * M.d 0 c.succ := by
          rw [hQ2H]; field_simp [hH_ne]; ring
        rw [hrew]
        dsimp [targetSmall]
        nlinarith
      have hex_s : ∃ s : Fin H,
          totalRouteLen M.d (pathShiftRoutes hH s (u :: us)) ≤ targetSmall := by
        by_contra hnone
        push Not at hnone
        have hne : (Finset.univ : Finset (Fin H)).Nonempty := ⟨⟨0, hH⟩, Finset.mem_univ _⟩
        have hlt := Finset.sum_lt_sum_of_nonempty hne fun s _ => hnone s
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        have hgt : targetSmall < ((1 : ℚ) / (H : ℚ)) *
            (∑ s : Fin H, totalRouteLen M.d (pathShiftRoutes hH s (u :: us))) := by
          have hrew : ((1 : ℚ) / (H : ℚ)) * ((H : ℚ) * targetSmall) = targetSmall := by
            field_simp [hH_ne]
          rw [← hrew]
          exact mul_lt_mul_of_pos_left hlt (div_pos zero_lt_one hH_pos)
        linarith
      obtain ⟨s, hs⟩ := hex_s
      let smallRoutes := pathShiftRoutes hH s (u :: us)
      obtain ⟨hflat_sm, hbnd_sm⟩ := pathShiftRoutes_spec hH s (u :: us)
      have hflat_sm' : smallRoutes.flatten = expandDem dem smallList := hflat_sm.trans hse.symm
      have hex_sm : ∀ c, c ∈ smallList →
          ∃ j : Fin smallRoutes.length,
            c ∈ smallRoutes.get j ∧ ∀ k : Fin smallRoutes.length, k.val < j.val →
              c ∉ smallRoutes.get k := by
        intro c hc
        have hc_exp : c ∈ smallRoutes.flatten := by
          rw [hflat_sm', expandDem, List.mem_flatMap]
          refine ⟨c, hc, ?_⟩
          have := hdem_lo c
          exact List.mem_replicate.mpr ⟨by omega, rfl⟩
        obtain ⟨R, hR, hcR⟩ := List.mem_flatten.mp hc_exp
        obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp hR
        let P : ℕ → Prop := fun idx =>
          ∃ hlt : idx < smallRoutes.length, c ∈ smallRoutes.get ⟨idx, hlt⟩
        have hPex : ∃ idx, P idx := ⟨j0.val, j0.isLt, hj0 ▸ hcR⟩
        let idxMin := Nat.find hPex
        obtain ⟨hlt, hmem⟩ := Nat.find_spec hPex
        refine ⟨⟨idxMin, hlt⟩, hmem, ?_⟩
        intro k hk hck
        exact Nat.find_min hPex hk ⟨k.isLt, hck⟩
      let smOwner : ∀ c, c ∈ smallList → Fin smallRoutes.length :=
        fun c hc => Classical.choose (hex_sm c hc)
      have hsmOwner : ∀ c (hc : c ∈ smallList),
          c ∈ smallRoutes.get (smOwner c hc) ∧
          ∀ k : Fin smallRoutes.length, k.val < (smOwner c hc).val → c ∉ smallRoutes.get k :=
        fun c hc => Classical.choose_spec (hex_sm c hc)
      have hsm_cap := unsplittable_absorption_cap_bound dem smallList hsmall_nod
        (fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2)
        smallRoutes hflat_sm' hbnd_sm smOwner hsmOwner
      have hex_bg : ∀ c, H < dem c → ∃ j : Fin bigRoutes.length, bigRoutes.get j = [c] := by
        intro c hgt
        have hmem : [c] ∈ bigRoutes := by
          refine List.mem_map.mpr ⟨c, ?_, rfl⟩
          simp only [bigList, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
          exact ⟨⟨τ.symm c, τ.apply_symm_apply c⟩, hgt⟩
        exact List.mem_iff_get.mp hmem
      let bgOwner : ∀ c, H < dem c → Fin bigRoutes.length :=
        fun c hgt => Classical.choose (hex_bg c hgt)
      have hbgOwner : ∀ c (hgt : H < dem c), bigRoutes.get (bgOwner c hgt) = [c] :=
        fun c hgt => Classical.choose_spec (hex_bg c hgt)
      let allRoutes := bigRoutes ++ smallRoutes
      let allOwner : Fin n → Fin allRoutes.length := fun c =>
        if hgt : H < dem c then
          ⟨(bgOwner c hgt).val, by
            simp only [allRoutes, List.length_append]
            exact Nat.lt_of_lt_of_le (bgOwner c hgt).isLt (Nat.le_add_right _ _)⟩
        else
          have hsm : c ∈ smallList := by
            simp only [smallList, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
            exact ⟨⟨τ.symm c, τ.apply_symm_apply c⟩, Nat.le_of_not_lt hgt⟩
          ⟨bigRoutes.length + (smOwner c hsm).val, by
            simp only [allRoutes, List.length_append]
            exact Nat.add_lt_add_left (smOwner c hsm).isLt _⟩
      let sol : UnsplittableCVRPSolution dem (2 * H) := {
        routes := allRoutes
        owner := allOwner
        visits := fun c => by
          dsimp [allOwner]
          split_ifs with hgt
          · have hlt_all : (bgOwner c hgt).val < allRoutes.length :=
              Nat.lt_of_lt_of_le (bgOwner c hgt).isLt (by simp [allRoutes])
            have hget : allRoutes[(bgOwner c hgt).val]'hlt_all = bigRoutes.get (bgOwner c hgt) := by
              simp [allRoutes, List.get_eq_getElem, List.getElem_append_left]
            rw [hget, hbgOwner c hgt]
            exact List.mem_singleton_self c
          · have hsm : c ∈ smallList := by
              simp only [smallList, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
              exact ⟨⟨τ.symm c, τ.apply_symm_apply c⟩, Nat.le_of_not_lt hgt⟩
            have hlt_all : bigRoutes.length + (smOwner c hsm).val < allRoutes.length := by
              simp only [allRoutes, List.length_append]
              exact Nat.add_lt_add_left (smOwner c hsm).isLt _
            have hget : allRoutes[bigRoutes.length + (smOwner c hsm).val]'hlt_all =
                smallRoutes.get (smOwner c hsm) := by
              simp [allRoutes, List.get_eq_getElem, List.getElem_append_right]
            rw [hget]
            exact (hsmOwner c hsm).1
        cap_bound := fun j => by
          by_cases hj : j.val < bigRoutes.length
          · let jB : Fin bigRoutes.length := ⟨j.val, hj⟩
            obtain ⟨y, _, hy⟩ := List.mem_map.mp (List.get_mem bigRoutes jB)
            have hsub : Finset.univ.filter (fun x => allOwner x = j) ⊆ {y} := by
              intro x hx
              have hxj : allOwner x = j := (Finset.mem_filter.mp hx).2
              dsimp [allOwner] at hxj
              split_ifs at hxj with hgt
              · have heq : bgOwner x hgt = jB := Fin.ext (by
                  have hval := congrArg Fin.val hxj
                  exact hval)
                have h1 := hbgOwner x hgt
                rw [heq, ← hy] at h1
                simp only [List.cons.injEq, and_true] at h1
                exact Finset.mem_singleton.mpr h1.symm
              · exfalso
                have := congrArg Fin.val hxj
                dsimp at this; omega
            calc ∑ c ∈ Finset.univ.filter (fun x => allOwner x = j), dem c
                ≤ ∑ c ∈ ({y} : Finset (Fin n)), dem c :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              _ = dem y := Finset.sum_singleton _ _
              _ ≤ 2 * H := hdem_hi y
          · have hge : bigRoutes.length ≤ j.val := Nat.le_of_not_lt hj
            let jS : Fin smallRoutes.length := ⟨j.val - bigRoutes.length, by
              have hlen : allRoutes.length = bigRoutes.length + smallRoutes.length :=
                List.length_append
              have := j.isLt; omega⟩
            have hsub : Finset.univ.filter (fun x => allOwner x = j) ⊆
                smallList.toFinset.filter (fun x => ∃ hx : x ∈ smallList, smOwner x hx = jS) := by
              intro x hx
              have hxj : allOwner x = j := (Finset.mem_filter.mp hx).2
              dsimp [allOwner] at hxj
              split_ifs at hxj with hgt
              · exfalso
                have hval := congrArg Fin.val hxj
                have := (bgOwner x hgt).isLt
                dsimp at hval; omega
              · have hsm : x ∈ smallList := by
                  simp only [smallList, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
                  exact ⟨⟨τ.symm x, τ.apply_symm_apply x⟩, Nat.le_of_not_lt hgt⟩
                rw [Finset.mem_filter, List.mem_toFinset]
                refine ⟨hsm, hsm, Fin.ext ?_⟩
                have hval := congrArg Fin.val hxj
                dsimp at hval
                change (smOwner x hsm).val = j.val - bigRoutes.length
                omega
            calc ∑ c ∈ Finset.univ.filter (fun x => allOwner x = j), dem c
                ≤ ∑ c ∈ smallList.toFinset.filter
                    (fun x => ∃ hx : x ∈ smallList, smOwner x hx = jS), dem c :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              _ ≤ 2 * H := hsm_cap jS
      }
      refine ⟨sol, ?_⟩
      have htot : totalRouteLen M.d sol.routes =
          totalRouteLen M.d bigRoutes + totalRouteLen M.d smallRoutes := by
        simp [sol, allRoutes, totalRouteLen]
      rw [htot]
      have hrad_comb :
          (4 / ((2 * H : ℕ) : ℚ)) *
            ∑ c ∈ Finset.univ.filter (fun x : Fin n => H < dem x), (dem c : ℚ) * M.d 0 c.succ +
          (4 / ((2 * H : ℕ) : ℚ)) *
            ∑ c ∈ Finset.univ.filter (fun x : Fin n => dem x ≤ H), (dem c : ℚ) * M.d 0 c.succ =
          2 * ((2 / ((2 * H : ℕ) : ℚ)) * ∑ c : Fin n, (dem c : ℚ) * M.d 0 c.succ) := by
        rw [← mul_add, hrad_split]; ring
      dsimp [targetSmall] at hs
      nlinarith

/-- **`Altinkemer–Gavish '87` Bounded-Capacity Sharpness at `α = 3/2, Q = 2`
(`ag87_q2_exact_two_vs_asymptotic`):**
at `α = 3/2` and `Q = 2`, the bounded-capacity unsplittable factor `(1 - 2/Q) α + 2 = α + 2 - 2α/Q`
equals `2` exactly, strictly improving on the asymptotic limit `α + 2 = 7/2`. -/
theorem ag87_q2_exact_two_vs_asymptotic :
    (1 - (2 : ℚ) / 2) * (3 / 2 : ℚ) + 2 = 2 ∧
    (3 / 2 : ℚ) + 2 - 2 * (3 / 2 : ℚ) / 2 = 2 ∧
    (2 : ℚ) < (3 / 2 : ℚ) + 2 ∧
    (3 / 2 : ℚ) + 2 = 7 / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 4: `Bompadre–Dror–Orlin '06` Radial-Internal Slack & `Ω(1/Q^3)` Improvement -/

/-- **Single-Route Internal-Edge Radial Slack (`route_radial_internal_slack`):**
for any `Nodup` route `R` with `1 ≤ R.length`, the endpoint depot legs contribute `2 * (routeLen -
routeInternalLen)` while each interior vertex contributes at most `routeLen`, yielding
`2 * ∑_{c ∈ R} d(0, c) + 2 * routeInternalLen M.d R ≤ R.length * routeLen M.d R`. -/
theorem route_radial_internal_slack {n : ℕ} (M : CVRPMetric n) (R : List (Fin n))
    (hnod : R.Nodup) (hne : 1 ≤ R.length) :
    2 * (∑ c ∈ R.toFinset, M.d 0 c.succ) + 2 * routeInternalLen M.d R ≤
      (R.length : ℚ) * routeLen M.d R := by
  cases R with
  | nil => simp at hne
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
        routeInternalLen, pathLen, mul_zero, add_zero, List.length_singleton, Nat.cast_one,
        one_mul, routeLen, lastCust]
      rw [M.symm a.succ 0]
      linarith
    | cons b bs =>
      let z := lastCust a (b :: bs)
      have hz_mem_tail : z ∈ b :: bs := by
        suffices h : ∀ (u : Fin n) (us : List (Fin n)), lastCust u us ∈ u :: us from h b bs
        intro u us
        induction us generalizing u with
        | nil => simp [lastCust]
        | cons v vs ih => exact List.mem_cons_of_mem u (ih v)
      have ha_not_tail : a ∉ b :: bs := (List.nodup_cons.mp hnod).1
      have haz_ne : a ≠ z := fun h => ha_not_tail (h ▸ hz_mem_tail)
      have ha_in : a ∈ (a :: b :: bs).toFinset := by simp
      have hz_in : z ∈ ((a :: b :: bs).toFinset).erase a := by
        rw [Finset.mem_erase, List.mem_toFinset]
        exact ⟨haz_ne.symm, List.mem_cons_of_mem a hz_mem_tail⟩
      let S := (a :: b :: bs).toFinset
      let Sint := (S.erase a).erase z
      have hsplit : ∑ c ∈ S, M.d 0 c.succ =
          M.d 0 a.succ + M.d 0 z.succ + ∑ c ∈ Sint, M.d 0 c.succ := by
        rw [← Finset.add_sum_erase S _ ha_in, ← Finset.add_sum_erase (S.erase a) _ hz_in]
        ring
      have hcard_S : S.card = (a :: b :: bs).length := List.toFinset_card_of_nodup hnod
      have hcard_int : Sint.card + 2 = (a :: b :: bs).length := by
        have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha_in
        have h2 : Sint.card + 1 = (S.erase a).card := Finset.card_erase_add_one hz_in
        omega
      have hint_bound : 2 * ∑ c ∈ Sint, M.d 0 c.succ ≤
          (Sint.card : ℚ) * routeLen M.d (a :: b :: bs) := by
        rw [Finset.mul_sum]
        calc ∑ c ∈ Sint, 2 * M.d 0 c.succ
            ≤ ∑ _c ∈ Sint, routeLen M.d (a :: b :: bs) := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
              exact two_mul_depot_dist_le_routeLen M (a :: b :: bs) (List.mem_toFinset.mp hcS)
          _ = (Sint.card : ℚ) * routeLen M.d (a :: b :: bs) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hdep : 2 * (M.d 0 a.succ + M.d 0 z.succ) =
          2 * routeLen M.d (a :: b :: bs) - 2 * routeInternalLen M.d (a :: b :: bs) := by
        simp only [routeLen, routeInternalLen, z]
        rw [M.symm (lastCust a (b :: bs)).succ 0]
        ring
      have hcast : ((a :: b :: bs).length : ℚ) = (Sint.card : ℚ) + 2 := by
        exact_mod_cast hcard_int.symm
      rw [hsplit, hcast]
      linarith

/-- **`Bompadre–Dror–Orlin '06` Strengthened Radial–Internal Lower Bound
(`bdo06_radial_internal_slack_lb`):**
for any feasible unit-demand CVRP solution `routes` (each route `Nodup`, `1 ≤ R.length ≤ Q`,
covering all customers),
`(2 / Q) * ∑_v d(0, v) + (2 / Q) * L_int ≤ totalRouteLen M.d routes`
(`doi:10.1016/j.disopt.2006.04.002`). -/
theorem bdo06_radial_internal_slack_lb {n Q : ℕ} (hQ : 0 < Q) (M : CVRPMetric n)
    (routes : List (List (Fin n)))
    (hnod : ∀ R ∈ routes, R.Nodup ∧ 1 ≤ R.length ∧ R.length ≤ Q)
    (hcov : ∀ c : Fin n, ∃ R ∈ routes, c ∈ R) :
    (2 / (Q : ℚ)) * (∑ c : Fin n, M.d 0 c.succ) +
      (2 / (Q : ℚ)) * totalInternalLen M.d routes ≤
      totalRouteLen M.d routes := by
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  have hQ_ne : (Q : ℚ) ≠ 0 := ne_of_gt hQ_pos
  have hper : ∀ R ∈ routes,
      2 * (∑ c ∈ R.toFinset, M.d 0 c.succ) + 2 * routeInternalLen M.d R ≤
        (Q : ℚ) * routeLen M.d R := by
    intro R hR
    obtain ⟨hn, h1, hle⟩ := hnod R hR
    have h1r := route_radial_internal_slack M R hn h1
    have h2r : (R.length : ℚ) * routeLen M.d R ≤ (Q : ℚ) * routeLen M.d R :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (routeLen_nonneg M R)
    linarith
  have hlist_sum_aux : ∀ rs : List (List (Fin n)),
      (∀ R ∈ rs, 2 * (∑ c ∈ R.toFinset, M.d 0 c.succ) + 2 * routeInternalLen M.d R ≤
        (Q : ℚ) * routeLen M.d R) →
      2 * (rs.map (fun R => ∑ c ∈ R.toFinset, M.d 0 c.succ)).sum +
        2 * totalInternalLen M.d rs ≤
      (Q : ℚ) * totalRouteLen M.d rs := by
    intro rs
    induction rs with
    | nil => intro _; simp [totalInternalLen, totalRouteLen]
    | cons R Rs ih =>
      intro hp
      have hR := hp R (List.mem_cons_self ..)
      have hRs := ih (fun R' hR' => hp R' (List.mem_cons_of_mem R hR'))
      simp only [List.map_cons, List.sum_cons, totalInternalLen, totalRouteLen] at hRs ⊢
      linarith
  have hlist_sum := hlist_sum_aux routes hper
  have hcov_sum : ∑ c : Fin n, M.d 0 c.succ ≤
      (routes.map (fun R => ∑ c ∈ R.toFinset, M.d 0 c.succ)).sum := by
    rw [list_map_sum_eq_fin_sum]
    have hind : ∀ j : Fin routes.length,
        ∑ c ∈ (routes.get j).toFinset, M.d 0 c.succ =
          ∑ c : Fin n, if c ∈ routes.get j then M.d 0 c.succ else 0 := by
      intro j
      rw [← Finset.sum_filter]
      congr 1
      ext c; simp
    simp_rw [hind]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    obtain ⟨R, hR, hcR⟩ := hcov c
    obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp hR
    have hcget : c ∈ routes[j0.val] := by rw [← List.get_eq_getElem, hj0]; exact hcR
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin routes.length)),
        (0 : ℚ) ≤ (if c ∈ routes[j.val] then M.d 0 c.succ else 0) := by
      intro j _
      by_cases h : c ∈ routes[j.val]
      · simp [h, M.nonneg]
      · simp [h]
    have hle := Finset.single_le_sum hnn (Finset.mem_univ j0)
    simp only [List.get_eq_getElem]
    simpa [hcget] using hle
  have hcomb : 2 * (∑ c : Fin n, M.d 0 c.succ) + 2 * totalInternalLen M.d routes ≤
      (Q : ℚ) * totalRouteLen M.d routes := by linarith
  have hmul : ((2 / (Q : ℚ)) * (∑ c : Fin n, M.d 0 c.succ) +
      (2 / (Q : ℚ)) * totalInternalLen M.d routes) * (Q : ℚ) ≤
      totalRouteLen M.d routes * (Q : ℚ) := by
    have hrew : ((2 / (Q : ℚ)) * (∑ c : Fin n, M.d 0 c.succ) +
        (2 / (Q : ℚ)) * totalInternalLen M.d routes) * (Q : ℚ) =
        2 * (∑ c : Fin n, M.d 0 c.succ) + 2 * totalInternalLen M.d routes := by
      field_simp [hQ_ne]
    rw [hrew]; linarith
  exact le_of_mul_le_mul_right hmul hQ_pos

/-- **Shift-Variance Slack Lemma (`bdo06_min_shift_vs_avg_slack`):**
for `Q ≥ 2` and any shift-cost vector `f : Fin Q → ℚ` with average `avg = (1/Q) ∑ f`, if some
shift `s_bad` exceeds `avg` by at least `Δ`, then another shift `s_good` strictly beats `avg`
by at least `Δ / (Q - 1)`. -/
theorem bdo06_min_shift_vs_avg_slack {Q : ℕ} (hQ : 2 ≤ Q) (f : Fin Q → ℚ) {Δ : ℚ}
    (s_bad : Fin Q)
    (hbad : ((1 : ℚ) / (Q : ℚ)) * (∑ s : Fin Q, f s) + Δ ≤ f s_bad) :
    ∃ s_good : Fin Q,
      f s_good ≤ ((1 : ℚ) / (Q : ℚ)) * (∑ s : Fin Q, f s) - Δ / ((Q : ℚ) - 1) := by
  let avg := ((1 : ℚ) / (Q : ℚ)) * (∑ s : Fin Q, f s)
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_ne : (Q : ℚ) ≠ 0 := ne_of_gt hQ_pos
  have hQm1_pos : (0 : ℚ) < (Q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ
    linarith
  have hQm1_ne : (Q : ℚ) - 1 ≠ 0 := ne_of_gt hQm1_pos
  have hsum_eq : ∑ s : Fin Q, f s = (Q : ℚ) * avg := by
    dsimp [avg]; field_simp [hQ_ne]
  have herase : ∑ s ∈ Finset.univ.erase s_bad, f s ≤ ((Q : ℚ) - 1) * avg - Δ := by
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ s_bad)
    linarith
  have hcard : (Finset.univ.erase s_bad).card = Q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hne : (Finset.univ.erase s_bad).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; omega)
  by_contra hnone
  push Not at hnone
  have hgt := Finset.sum_lt_sum_of_nonempty hne fun s _ => hnone s
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one] at hgt
  have hrew : ((Q : ℚ) - 1) * (avg - Δ / ((Q : ℚ) - 1)) = ((Q : ℚ) - 1) * avg - Δ := by
    field_simp [hQm1_ne]
  rw [hrew] at hgt
  linarith

/-- **`Bompadre–Dror–Orlin '06` `Ω(1/Q^3)` Improvement Dichotomy (`bdo06_cubic_slack_dichotomy`):**
for `Q ≥ 2` and `OPT > 0`, combining `bdo06_radial_internal_slack_lb` and
`bdo06_min_shift_vs_avg_slack`, whenever EITHER an optimal solution has internal-edge weight
`L_int ≥ OPT / (6 * Q^2)` OR the cyclic `ITP` shifts have upward spread at least
`((Q - 1) / (3 * Q^3)) * OPT`, the best cyclic `ITP` shift beats `HRK '85` by at least
`1 / (3 * Q^3) * OPT`:
`Cost ≤ (1 + (1 - 1 / Q) * α - 1 / (3 * Q^3)) * OPT` (`doi:10.1016/j.disopt.2006.04.002`). -/
theorem bdo06_cubic_slack_dichotomy {n Q k : ℕ} (hQ : 2 ≤ Q) (hk : 0 < k) (hn : n = k * Q)
    (M : CVRPMetric n) (τ : Equiv.Perm (Fin n)) {α OPT : ℚ}
    (hL : custCycleLen (by rw [hn]; exact Nat.mul_pos hk (by omega)) M.d τ ≤ α * OPT)
    (hR : (2 / (Q : ℚ)) * (∑ v : Fin n, M.d 0 v.succ) ≤ OPT)
    (hcase :
      (∃ optRoutes : List (List (Fin n)),
        (∀ R ∈ optRoutes, R.Nodup ∧ 1 ≤ R.length ∧ R.length ≤ Q) ∧
        (∀ c : Fin n, ∃ R ∈ optRoutes, c ∈ R) ∧
        totalRouteLen M.d optRoutes ≤ OPT ∧
        OPT / (6 * (Q : ℚ) ^ 2) ≤ totalInternalLen M.d optRoutes) ∨
      (∃ s_bad : Fin Q,
        ((1 : ℚ) / (Q : ℚ)) *
          (∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes (by omega) hk hn τ s)) +
            (((Q : ℚ) - 1) / (3 * (Q : ℚ) ^ 3)) * OPT ≤
          totalRouteLen M.d (itpCyclicRoutes (by omega) hk hn τ s_bad))) :
    ∃ s : Fin Q,
      totalRouteLen M.d (itpCyclicRoutes (by omega) hk hn τ s) ≤
        (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α - 1 / (3 * (Q : ℚ) ^ 3)) * OPT := by
  have hQpos_nat : 0 < Q := by omega
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQpos_nat
  have hQ_ne : (Q : ℚ) ≠ 0 := ne_of_gt hQ_pos
  have hQm1_pos : (0 : ℚ) < (Q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQ
    linarith
  have hQm1_ne : (Q : ℚ) - 1 ≠ 0 := ne_of_gt hQm1_pos
  have havg := hrk85_exact_q_shift_cyclic_average hQpos_nat hk hn M τ
  have h1m : 0 ≤ (1 : ℚ) - 1 / (Q : ℚ) := by
    have h1Q : (1 : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hQpos_nat
    have : (1 : ℚ) / (Q : ℚ) ≤ 1 := (div_le_one hQ_pos).mpr h1Q
    linarith
  rcases hcase with ⟨optRoutes, hnod, hcov, hopt_le, hint_ge⟩ | ⟨s_bad, hbad⟩
  · have hslack := bdo06_radial_internal_slack_lb hQpos_nat M optRoutes hnod hcov
    have hrad_tight : (2 / (Q : ℚ)) * (∑ v : Fin n, M.d 0 v.succ) ≤
        (1 - 1 / (3 * (Q : ℚ) ^ 3)) * OPT := by
      have hterm : (1 / (3 * (Q : ℚ) ^ 3)) * OPT ≤
          (2 / (Q : ℚ)) * totalInternalLen M.d optRoutes := by
        have hrew : (2 / (Q : ℚ)) * (OPT / (6 * (Q : ℚ) ^ 2)) =
            (1 / (3 * (Q : ℚ) ^ 3)) * OPT := by
          field_simp [hQ_ne]; ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_left hint_ge (by positivity)
      linarith
    have havg_ub : ((1 : ℚ) / (Q : ℚ)) *
        (∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes hQpos_nat hk hn τ s)) ≤
        (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α - 1 / (3 * (Q : ℚ) ^ 3)) * OPT := by
      rw [havg]
      nlinarith
    by_contra hnone
    push Not at hnone
    have hne : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQpos_nat⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun s _ => hnone s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hgt : (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α - 1 / (3 * (Q : ℚ) ^ 3)) * OPT <
        ((1 : ℚ) / (Q : ℚ)) *
          (∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes hQpos_nat hk hn τ s)) := by
      have hrew : ((1 : ℚ) / (Q : ℚ)) *
          ((Q : ℚ) * ((1 + (1 - (1 : ℚ) / (Q : ℚ)) * α - 1 / (3 * (Q : ℚ) ^ 3)) * OPT)) =
          (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α - 1 / (3 * (Q : ℚ) ^ 3)) * OPT := by
        field_simp [hQ_ne]
      rw [← hrew]
      exact mul_lt_mul_of_pos_left hlt (div_pos zero_lt_one hQ_pos)
    linarith
  · obtain ⟨s_good, hgood⟩ := bdo06_min_shift_vs_avg_slack hQ
      (fun s => totalRouteLen M.d (itpCyclicRoutes hQpos_nat hk hn τ s)) s_bad hbad
    have havg_le : ((1 : ℚ) / (Q : ℚ)) *
        (∑ s : Fin Q, totalRouteLen M.d (itpCyclicRoutes hQpos_nat hk hn τ s)) ≤
        (1 + (1 - (1 : ℚ) / (Q : ℚ)) * α) * OPT := by
      rw [havg]; nlinarith
    have hdiv : ((((Q : ℚ) - 1) / (3 * (Q : ℚ) ^ 3)) * OPT) / ((Q : ℚ) - 1) =
        (1 / (3 * (Q : ℚ) ^ 3)) * OPT := by
      field_simp [hQm1_ne, hQ_ne]
    rw [hdiv] at hgood
    exact ⟨s_good, by linarith⟩

/-- Star-cluster metric on `2` clusters of `Q` co-located customers at distance `1` from depot `0`
(`2 * Q` customers total, inter-cluster distance `2`, intra-cluster distance `0`). -/
def starCluster2Dist (Q : ℕ) (u v : Fin (2 * Q + 1)) : ℚ :=
  if u = v then 0
  else if u = 0 ∨ v = 0 then 1
  else if (u.val - 1) / Q = (v.val - 1) / Q then 0
  else 2

/-- `starCluster2Dist Q` is a valid `CVRPMetric (2 * Q)`. -/
def starCluster2Metric (Q : ℕ) : CVRPMetric (2 * Q) where
  d := starCluster2Dist Q
  nonneg := fun u v => by unfold starCluster2Dist; split_ifs <;> norm_num
  self_zero := fun u => by simp [starCluster2Dist]
  symm := fun u v => by
    unfold starCluster2Dist
    by_cases h1 : u = v
    · subst h1; simp
    · have h1' : v ≠ u := Ne.symm h1
      simp only [h1, h1', ↓reduceIte]
      by_cases h2 : u = 0 ∨ v = 0
      · have h2' : v = 0 ∨ u = 0 := h2.symm
        rw [ite_eq_left_iff.mpr (fun h => absurd h2 h),
            ite_eq_left_iff.mpr (fun h => absurd h2' h)]
      · have h2' : ¬ (v = 0 ∨ u = 0) := fun h => h2 h.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2),
            ite_eq_right_iff.mpr (fun h => absurd h h2')]
        by_cases h3 : (u.val - 1) / Q = (v.val - 1) / Q
        · rw [ite_eq_left_iff.mpr (fun h => absurd h3 h),
              ite_eq_left_iff.mpr (fun h => absurd h3.symm h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h3),
              ite_eq_right_iff.mpr (fun h => absurd h.symm h3)]
  triangle := fun u v w => by
    unfold starCluster2Dist
    by_cases huw : u = w
    · subst huw
      simp only [↓reduceIte]
      have h1 : (0 : ℚ) ≤ if u = v then 0 else if u = 0 ∨ v = 0 then 1
          else if (u.val - 1) / Q = (v.val - 1) / Q then 0 else 2 := by
        split_ifs <;> norm_num
      have h2 : (0 : ℚ) ≤ if v = u then 0 else if v = 0 ∨ u = 0 then 1
          else if (v.val - 1) / Q = (u.val - 1) / Q then 0 else 2 := by
        split_ifs <;> norm_num
      linarith
    · by_cases huv : u = v
      · subst huv; simp [huw]
      · by_cases hvw : v = w
        · subst hvw; simp [huw]
        · simp only [huw, huv, hvw, ↓reduceIte]
          by_cases hu0 : u = 0
          · subst hu0
            have hv0 : v ≠ 0 := Ne.symm huv
            have hw0 : w ≠ 0 := Ne.symm huw
            simp only [true_or, ↓reduceIte, hv0, hw0, or_self]
            split_ifs <;> norm_num
          · by_cases hw0 : w = 0
            · subst hw0
              have hv0 : v ≠ 0 := hvw
              simp only [or_true, ↓reduceIte, hu0, hv0, or_self]
              split_ifs <;> norm_num
            · by_cases hv0 : v = 0
              · subst hv0
                simp only [hu0, hw0, or_self, or_true, true_or, ↓reduceIte]
                split_ifs <;> norm_num
              · simp only [hu0, hv0, hw0, or_self, ↓reduceIte]
                by_cases h1 : (u.val - 1) / Q = (w.val - 1) / Q
                · simp only [h1, ↓reduceIte]
                  split_ifs <;> norm_num
                · by_cases h2 : (u.val - 1) / Q = (v.val - 1) / Q
                  · have h3 : (v.val - 1) / Q ≠ (w.val - 1) / Q := fun h => h1 (h2.trans h)
                    simp only [h2, h3, ↓reduceIte]; norm_num
                  · simp only [h1, h2, ↓reduceIte]
                    split_ifs <;> norm_num

/-- **`Bompadre–Dror–Orlin '06` Star-Cluster Shift-Slack Witness
(`bdo06_star_cluster_shift_slack_witness`):**
for `Q = 3` (`2` co-located clusters of `3` customers at distance `1`, `OPT = 4`, `L_int = 0`,
`L(τ_C) = 4`), `Avg_ITP = (1 - 1/3) · 4 + (2/3) · 6 = 20 / 3`, while shift `0` cuts cleanly
between clusters and attains `4 = OPT`, strictly beating `Avg_ITP` by `8 / 3 > 4 / (3 * 3^3)`. -/
theorem bdo06_star_cluster_shift_slack_witness :
    totalRouteLen (starCluster2Metric 3).d
      (itpCyclicRoutes (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl
        (Equiv.refl (Fin 6)) 0) = 4 ∧
    ((1 : ℚ) / 3) * (∑ s : Fin 3, totalRouteLen (starCluster2Metric 3).d
      (itpCyclicRoutes (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl
        (Equiv.refl (Fin 6)) s)) = 20 / 3 ∧
    (4 : ℚ) < (20 / 3 : ℚ) - (4 : ℚ) / (3 * (3 : ℚ) ^ 3) := by
  have h0 : totalRouteLen (starCluster2Metric 3).d
      (itpCyclicRoutes (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl
        (Equiv.refl (Fin 6)) 0) = 4 := by
    change totalRouteLen (starCluster2Dist 3) [[0, 1, 2], [3, 4, 5]] = 4
    norm_num [totalRouteLen, routeLen, pathLen, lastCust, starCluster2Dist]
  have h1 : totalRouteLen (starCluster2Metric 3).d
      (itpCyclicRoutes (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl
        (Equiv.refl (Fin 6)) 1) = 8 := by
    change totalRouteLen (starCluster2Dist 3) [[1, 2, 3], [4, 5, 0]] = 8
    norm_num [totalRouteLen, routeLen, pathLen, lastCust, starCluster2Dist]
  have h2 : totalRouteLen (starCluster2Metric 3).d
      (itpCyclicRoutes (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl
        (Equiv.refl (Fin 6)) 2) = 8 := by
    change totalRouteLen (starCluster2Dist 3) [[2, 3, 4], [5, 0, 1]] = 8
    norm_num [totalRouteLen, routeLen, pathLen, lastCust, starCluster2Dist]
  refine ⟨h0, ?_, by norm_num⟩
  rw [Fin.sum_univ_three, h0, h1, h2]
  norm_num

/-! ## Section 5: Exact `7`-Node Shortest-Path Witness (`Q = 3`, `OPT = 30`) & Non-Metric `101/3` Counterexample -/

/-- Natural-number cyclic rotation permutation `i ↦ (i + k0) % m` on `Fin m` (`m > 0`). -/
def finRotPerm {m : ℕ} (hm : 0 < m) (k0 : Fin m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(i.val + k0.val) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.val + (m - k0.val)) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hk := k0.isLt
    have h1 : i.val + k0.val + (m - k0.val) = i.val + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hk := k0.isLt
    have h1 : i.val + (m - k0.val) + k0.val = i.val + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- `finRotPerm` commutes with `nextMod`. -/
theorem finRotPerm_nextMod {m : ℕ} (hm : 0 < m) (k0 i : Fin m) :
    nextMod hm (finRotPerm hm k0 i) = finRotPerm hm k0 (nextMod hm i) := by
  apply Fin.ext
  simp only [nextMod, finRotPerm, Equiv.coe_fn_mk, Nat.mod_add_mod]
  congr 1; omega

/-- Integer shortest-path distance matrix on `7` vertices (`0` = depot; `1..6` = `6`-cycle of edge
length `2`, with depot edges of length `5` to `{1, 3, 5}` and length `6` to `{2, 4, 6}`). -/
def cvrp7DistNat (u v : Fin 7) : ℕ :=
  if u = v then 0
  else if u.val = 0 then (if v.val % 2 = 1 then 5 else 6)
  else if v.val = 0 then (if u.val % 2 = 1 then 5 else 6)
  else
    let a := u.val - 1
    let b := v.val - 1
    let d1 := (a + 6 - b) % 6
    let d2 := (b + 6 - a) % 6
    2 * min d1 d2

/-- Exact `7`-node shortest-path rational distance matrix obtained by casting `cvrp7DistNat`. -/
def cvrp7Dist (u v : Fin 7) : ℚ := (cvrp7DistNat u v : ℚ)

/-- `cvrp7Dist` is a verified symmetric metric space (`CVRPMetric 6`) — all `7³ = 343` triangle
inequalities kernel-checked via `cvrp7DistNat`. -/
def cvrp7Metric : CVRPMetric 6 where
  d := cvrp7Dist
  nonneg := fun u v => Nat.cast_nonneg (cvrp7DistNat u v)
  self_zero := fun u => by
    have h : ∀ x : Fin 7, cvrp7DistNat x x = 0 := by decide
    simp [cvrp7Dist, h u]
  symm := fun u v => by
    have h : ∀ x y : Fin 7, cvrp7DistNat x y = cvrp7DistNat y x := by decide
    unfold cvrp7Dist; exact_mod_cast h u v
  triangle := fun u v w => by
    have h : ∀ x y z : Fin 7, cvrp7DistNat x z ≤ cvrp7DistNat x y + cvrp7DistNat y z := by decide
    unfold cvrp7Dist; exact_mod_cast h u v w

/-- Helper: every edge between distinct customers in `cvrp7Dist` has length `≥ 2`. -/
theorem cvrp7Dist_cust_ge_two {a b : Fin 6} (hne : a ≠ b) :
    (2 : ℚ) ≤ cvrp7Dist a.succ b.succ := by
  have h : ∀ x y : Fin 6, x ≠ y → 2 ≤ cvrp7DistNat x.succ y.succ := by decide
  unfold cvrp7Dist; exact_mod_cast h a b hne

/-- Helper: every edge between two distinct odd-labeled customers `{1, 3, 5}` (`a.val % 2 = 0`)
or two distinct even-labeled customers `{2, 4, 6}` (`a.val % 2 = 1`) has length `≥ 4`. -/
theorem cvrp7Dist_same_parity_ge_four {a b : Fin 6} (hne : a ≠ b)
    (hpar : a.val % 2 = b.val % 2) :
    (4 : ℚ) ≤ cvrp7Dist a.succ b.succ := by
  have h : ∀ x y : Fin 6, x ≠ y → x.val % 2 = y.val % 2 → 4 ≤ cvrp7DistNat x.succ y.succ := by
    decide
  unfold cvrp7Dist; exact_mod_cast h a b hne hpar

/-- Exact customer-only optimal cycle length `L(τ_C) = 12` on `cvrp7Metric`: achieved by the
identity `6`-cycle and lower-bounded by `12` over all `6!` customer permutations. -/
theorem cvrp7_custCycle_exact :
    custCycleLen (by decide : 0 < 6) cvrp7Dist (Equiv.refl (Fin 6)) = 12 ∧
    ∀ τ : Equiv.Perm (Fin 6), 12 ≤ custCycleLen (by decide : 0 < 6) cvrp7Dist τ := by
  refine ⟨?_, fun τ => ?_⟩
  · unfold custCycleLen cvrp7Dist
    simp only [Equiv.refl_apply, ← Nat.cast_sum]
    have h : ∑ i : Fin 6, cvrp7DistNat i.succ (nextMod (by decide : 0 < 6) i).succ = 12 := by
      decide
    exact_mod_cast h
  · unfold custCycleLen
    calc (12 : ℚ) = ∑ _i : Fin 6, (2 : ℚ) := by simp; norm_num
      _ ≤ ∑ i : Fin 6, cvrp7Dist (τ i).succ (τ (nextMod (by decide) i)).succ := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply cvrp7Dist_cust_ge_two
        intro heq
        have hidx := τ.injective heq
        fin_cases i <;> simp [nextMod] at hidx

/-- Exact optimal full TSP tour length `OPT_TSP = 21` on `cvrp7Metric`: achieved by the identity
tour `[0, 1, 2, 3, 4, 5, 6]`, and lower-bounded by `21` over all `7!` permutations via bipartite
path parity on `{1, 3, 5} ⊔ {2, 4, 6}`. -/
theorem cvrp7_opt_tsp_exact :
    fullTourLen cvrp7Dist (Equiv.refl (Fin 7)) = 21 ∧
    ∀ π : Equiv.Perm (Fin 7), 21 ≤ fullTourLen cvrp7Dist π := by
  refine ⟨?_, fun π => ?_⟩
  · unfold fullTourLen cvrp7Dist
    simp only [Equiv.refl_apply, ← Nat.cast_sum]
    have h : ∑ i : Fin 7, cvrp7DistNat i (nextMod (by decide : 0 < 7) i) = 21 := by decide
    exact_mod_cast h
  · let k0 : Fin 7 := π.symm 0
    let rot : Equiv.Perm (Fin 7) := finRotPerm (by decide : 0 < 7) k0
    let σ : Equiv.Perm (Fin 7) := rot.trans π
    have hσ_len : fullTourLen cvrp7Dist σ = fullTourLen cvrp7Dist π := by
      unfold fullTourLen
      refine Fintype.sum_equiv rot _ _ fun i => ?_
      rw [finRotPerm_nextMod]; rfl
    rw [← hσ_len]
    have hσ0 : σ 0 = 0 := by
      change π (rot 0) = 0
      have hrot0 : rot 0 = k0 := by
        apply Fin.ext
        simp only [rot, finRotPerm, Equiv.coe_fn_mk, Fin.val_zero, zero_add]
        exact Nat.mod_eq_of_lt k0.isLt
      rw [hrot0]; exact π.apply_symm_apply 0
    have hσ_ne0 : ∀ t : Fin 6, σ t.succ ≠ 0 := by
      intro t heq
      have := σ.injective (heq.trans hσ0.symm)
      exact Fin.succ_ne_zero t this
    let c : Fin 6 → Fin 6 := fun t => (σ t.succ).pred (hσ_ne0 t)
    have hc_succ : ∀ t : Fin 6, (c t).succ = σ t.succ := fun t => Fin.succ_pred _ _
    have hc_inj : Function.Injective c := by
      intro t₁ t₂ h
      have h1 : σ t₁.succ = σ t₂.succ := by rw [← hc_succ t₁, ← hc_succ t₂, h]
      exact Fin.succ_injective _ (σ.injective h1)
    have hexp : fullTourLen cvrp7Dist σ =
        cvrp7Dist 0 (c 0).succ +
        cvrp7Dist (c 0).succ (c 1).succ +
        cvrp7Dist (c 1).succ (c 2).succ +
        cvrp7Dist (c 2).succ (c 3).succ +
        cvrp7Dist (c 3).succ (c 4).succ +
        cvrp7Dist (c 4).succ (c 5).succ +
        cvrp7Dist (c 5).succ 0 := by
      unfold fullTourLen
      rw [Fin.sum_univ_seven]
      have hn0 : nextMod (by decide : 0 < 7) 0 = (0 : Fin 6).succ := by decide
      have hn1 : nextMod (by decide : 0 < 7) 1 = (1 : Fin 6).succ := by decide
      have hn2 : nextMod (by decide : 0 < 7) 2 = (2 : Fin 6).succ := by decide
      have hn3 : nextMod (by decide : 0 < 7) 3 = (3 : Fin 6).succ := by decide
      have hn4 : nextMod (by decide : 0 < 7) 4 = (4 : Fin 6).succ := by decide
      have hn5 : nextMod (by decide : 0 < 7) 5 = (5 : Fin 6).succ := by decide
      have hn6 : nextMod (by decide : 0 < 7) 6 = 0 := by decide
      have h1 : (1 : Fin 7) = (0 : Fin 6).succ := rfl
      have h2 : (2 : Fin 7) = (1 : Fin 6).succ := rfl
      have h3 : (3 : Fin 7) = (2 : Fin 6).succ := rfl
      have h4 : (4 : Fin 7) = (3 : Fin 6).succ := rfl
      have h5 : (5 : Fin 7) = (4 : Fin 6).succ := rfl
      have h6 : (6 : Fin 7) = (5 : Fin 6).succ := rfl
      rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, h1, h2, h3, h4, h5, h6]
      simp only [hσ0, ← hc_succ]
    rw [hexp]
    have he01 : (2 : ℚ) ≤ cvrp7Dist (c 0).succ (c 1).succ :=
      cvrp7Dist_cust_ge_two (fun h => by have := hc_inj h; contradiction)
    have he12 : (2 : ℚ) ≤ cvrp7Dist (c 1).succ (c 2).succ :=
      cvrp7Dist_cust_ge_two (fun h => by have := hc_inj h; contradiction)
    have he23 : (2 : ℚ) ≤ cvrp7Dist (c 2).succ (c 3).succ :=
      cvrp7Dist_cust_ge_two (fun h => by have := hc_inj h; contradiction)
    have he34 : (2 : ℚ) ≤ cvrp7Dist (c 3).succ (c 4).succ :=
      cvrp7Dist_cust_ge_two (fun h => by have := hc_inj h; contradiction)
    have he45 : (2 : ℚ) ≤ cvrp7Dist (c 4).succ (c 5).succ :=
      cvrp7Dist_cust_ge_two (fun h => by have := hc_inj h; contradiction)
    have hdep_nat : ∀ x : Fin 6, cvrp7DistNat 0 x.succ = (if x.val % 2 = 0 then 5 else 6) ∧
        cvrp7DistNat x.succ 0 = (if x.val % 2 = 0 then 5 else 6) := by decide
    have hdep_val : ∀ x : Fin 6, cvrp7Dist 0 x.succ = (if x.val % 2 = 0 then 5 else 6) ∧
        cvrp7Dist x.succ 0 = (if x.val % 2 = 0 then 5 else 6) := fun x =>
      ⟨by unfold cvrp7Dist; rw [(hdep_nat x).1]; split_ifs <;> norm_num,
       by unfold cvrp7Dist; rw [(hdep_nat x).2]; split_ifs <;> norm_num⟩
    have hd0 := (hdep_val (c 0)).1
    have hd5 := (hdep_val (c 5)).2
    by_cases hboth : (c 0).val % 2 = 0 ∧ (c 5).val % 2 = 0
    · have hex_mono :
          (c 0).val % 2 = (c 1).val % 2 ∨ (c 1).val % 2 = (c 2).val % 2 ∨
          (c 2).val % 2 = (c 3).val % 2 ∨ (c 3).val % 2 = (c 4).val % 2 ∨
          (c 4).val % 2 = (c 5).val % 2 := by
        omega
      rw [hd0, hd5]
      simp only [hboth.1, hboth.2, ↓reduceIte]
      rcases hex_mono with hm | hm | hm | hm | hm
      · linarith [cvrp7Dist_same_parity_ge_four (fun h => by have := hc_inj h; contradiction) hm]
      · linarith [cvrp7Dist_same_parity_ge_four (fun h => by have := hc_inj h; contradiction) hm]
      · linarith [cvrp7Dist_same_parity_ge_four (fun h => by have := hc_inj h; contradiction) hm]
      · linarith [cvrp7Dist_same_parity_ge_four (fun h => by have := hc_inj h; contradiction) hm]
      · linarith [cvrp7Dist_same_parity_ge_four (fun h => by have := hc_inj h; contradiction) hm]
    · rw [hd0, hd5]
      split_ifs with h0 h5
      · exact absurd ⟨h0, h5⟩ hboth
      · linarith
      · linarith
      · linarith

/-- Integer dual potential `φ(v) = 4` for `{0, 2, 4}` and `6` for `{1, 3, 5}`. -/
def cvrp7DualPhiNat (c : Fin 6) : ℕ :=
  if c.val % 2 = 0 then 4 else 6

/-- Rational dual potential `φ(v) = 4` for `{0, 2, 4}` (distance-`5` customers) and `6` for
`{1, 3, 5}` (distance-`6` customers) certifying `OPT_CVRP ≥ 30` on `cvrp7Metric`. -/
def cvrp7DualPhi (c : Fin 6) : ℚ := (cvrp7DualPhiNat c : ℚ)

/-- Single-route dual feasibility on `cvrp7Metric`: every route `R` of length `≤ 3` (even with
repeated visits) satisfies `∑_{c ∈ R.toFinset} φ(c) ≤ routeLen cvrp7Dist R`. -/
theorem cvrp7_dual_route_le (R : List (Fin 6)) (hlen : R.length ≤ 3) :
    ∑ c ∈ R.toFinset, cvrp7DualPhi c ≤ routeLen cvrp7Dist R := by
  let R' := dedupKeepFirst [] R
  have hsub : List.Sublist R' R := dedupKeepFirst_sublist [] R
  have hnd : R'.Nodup := dedupKeepFirst_nodup [] R
  have hlen' : R'.length ≤ 3 := le_trans hsub.length_le hlen
  have hfin : R'.toFinset = R.toFinset := by
    ext x; simp [R', mem_dedupKeepFirst]
  have hrl : routeLen cvrp7Dist R' ≤ routeLen cvrp7Dist R := routeLen_sublist_le cvrp7Metric hsub
  rw [← hfin]
  refine le_trans ?_ hrl
  have h1 : ∀ a : Fin 6, cvrp7DualPhiNat a ≤ cvrp7DistNat 0 a.succ + cvrp7DistNat a.succ 0 := by
    decide
  have h2 : ∀ a b : Fin 6, a ≠ b → cvrp7DualPhiNat a + cvrp7DualPhiNat b ≤
      cvrp7DistNat 0 a.succ + cvrp7DistNat a.succ b.succ + cvrp7DistNat b.succ 0 := by
    decide
  have h3 : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      cvrp7DualPhiNat a + cvrp7DualPhiNat b + cvrp7DualPhiNat c ≤
      cvrp7DistNat 0 a.succ + cvrp7DistNat a.succ b.succ + cvrp7DistNat b.succ c.succ +
        cvrp7DistNat c.succ 0 := by
    decide
  cases hR' : R' with
  | nil => simp [routeLen]
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
        routeLen, pathLen, lastCust, add_zero, cvrp7DualPhi, cvrp7Dist]
      exact_mod_cast h1 a
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rw [hR'] at hnd
        have hab : a ≠ b := by
          have h := (List.nodup_cons.mp hnd).1
          intro heq; subst heq; exact h List.mem_cons_self
        have hnot : a ∉ ({b} : Finset (Fin 6)) := by simp [hab]
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.sum_insert hnot, Finset.sum_singleton,
          routeLen, pathLen, lastCust, add_zero, cvrp7DualPhi, cvrp7Dist]
        have hq : (cvrp7DualPhiNat a : ℚ) + (cvrp7DualPhiNat b : ℚ) ≤
            (cvrp7DistNat 0 a.succ : ℚ) + (cvrp7DistNat a.succ b.succ : ℚ) +
              (cvrp7DistNat b.succ 0 : ℚ) := by exact_mod_cast h2 a b hab
        linarith
      | cons c rest3 =>
        cases rest3 with
        | nil =>
          rw [hR'] at hnd
          have hnd1 := List.nodup_cons.mp hnd
          have hnd2 := List.nodup_cons.mp hnd1.2
          have hab : a ≠ b := fun h => hnd1.1 (by simp [h])
          have hac : a ≠ c := fun h => hnd1.1 (by simp [h])
          have hbc : b ≠ c := fun h => hnd2.1 (by simp [h])
          have hna : a ∉ ({b, c} : Finset (Fin 6)) := by simp [hab, hac]
          have hnb : b ∉ ({c} : Finset (Fin 6)) := by simp [hbc]
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.sum_insert hna, Finset.sum_insert hnb, Finset.sum_singleton,
            routeLen, pathLen, lastCust, add_zero, cvrp7DualPhi, cvrp7Dist]
          have hq : (cvrp7DualPhiNat a : ℚ) + (cvrp7DualPhiNat b : ℚ) + (cvrp7DualPhiNat c : ℚ) ≤
              (cvrp7DistNat 0 a.succ : ℚ) + (cvrp7DistNat a.succ b.succ : ℚ) +
                (cvrp7DistNat b.succ c.succ : ℚ) + (cvrp7DistNat c.succ 0 : ℚ) := by
            exact_mod_cast h3 a b c hab hac hbc
          linarith
        | cons d ds =>
          rw [hR'] at hlen'
          simp at hlen'

/-- Exact optimal CVRP cost `OPT_CVRP = 30` on `cvrp7Metric` at `Q = 3`: achieved by `[[0, 1, 2],
[3, 4, 5]]` (`14 + 16 = 30`) and lower-bounded by `30` for ALL feasible `Q = 3` route coverings via
the exact dual certificate `cvrp7DualPhi`. -/
theorem cvrp7_opt_cvrp_exact :
    totalRouteLen cvrp7Dist [[0, 1, 2], [3, 4, 5]] = 30 ∧
    ∀ routes : List (List (Fin 6)),
      (∀ R ∈ routes, R.length ≤ 3) →
      (∀ c : Fin 6, ∃ R ∈ routes, c ∈ R) →
      30 ≤ totalRouteLen cvrp7Dist routes := by
  refine ⟨by norm_num [totalRouteLen, routeLen, pathLen, lastCust, cvrp7Dist, cvrp7DistNat],
    fun routes hcap hcov => ?_⟩
  have hsum_dual : (30 : ℚ) = ∑ c : Fin 6, cvrp7DualPhi c := by
    unfold cvrp7DualPhi
    rw [← Nat.cast_sum]
    have h : 30 = ∑ c : Fin 6, cvrp7DualPhiNat c := by decide
    exact_mod_cast h
  rw [hsum_dual]
  have hdual_le_routes : ∑ c : Fin 6, cvrp7DualPhi c ≤
      (routes.map (fun R => ∑ c ∈ R.toFinset, cvrp7DualPhi c)).sum := by
    rw [list_map_sum_eq_fin_sum]
    have hind : ∀ j : Fin routes.length,
        ∑ c ∈ (routes.get j).toFinset, cvrp7DualPhi c =
          ∑ c : Fin 6, if c ∈ routes[j.val] then cvrp7DualPhi c else 0 := by
      intro j; rw [← Finset.sum_filter]; congr 1; ext c; simp [List.get_eq_getElem]
    simp_rw [hind]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    obtain ⟨R, hR, hcR⟩ := hcov c
    obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp hR
    have hcget : c ∈ routes[j0.val] := by rw [← List.get_eq_getElem, hj0]; exact hcR
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin routes.length)),
        (0 : ℚ) ≤ (if c ∈ routes[j.val] then cvrp7DualPhi c else 0) := by
      intro j _
      by_cases h : c ∈ routes[j.val]
      · simp [h, cvrp7DualPhi]
      · simp [h]
    have hle := Finset.single_le_sum hnn (Finset.mem_univ j0)
    simpa [hcget] using hle
  have hroutes_le : (routes.map (fun R => ∑ c ∈ R.toFinset, cvrp7DualPhi c)).sum ≤
      totalRouteLen cvrp7Dist routes := by
    suffices h : ∀ rs : List (List (Fin 6)), (∀ R ∈ rs, R.length ≤ 3) →
        (rs.map (fun R => ∑ c ∈ R.toFinset, cvrp7DualPhi c)).sum ≤
          totalRouteLen cvrp7Dist rs from h routes hcap
    intro rs
    induction rs with
    | nil => intro _; simp [totalRouteLen]
    | cons R Rs ih =>
      intro hc
      simp only [List.map_cons, List.sum_cons, totalRouteLen] at ih ⊢
      have hR := cvrp7_dual_route_le R (hc R (List.mem_cons_self ..))
      have hRs := ih (fun R' hR' => hc R' (List.mem_cons_of_mem R hR'))
      linarith
  linarith

/-- **Complete `7`-Node Shortest-Path Metric Witness (`cvrp7_complete_witness`):**
verifies all exact invariants at `Q = 3`:
1. `∑_{v : Fin 6} d(0, v) = 33`, `RadialLB = (2/3) · 33 = 22 ≤ 30`;
2. Customer-only cycle `L(τ_C) = 12 ≤ OPT_TSP = 21 ≤ OPT_CVRP = 30`;
3. Exact `Q`-shift cyclic average `Avg_ITP = (1 - 1/3) · 12 + (2/3) · 33 = 30 ≤ (5/3) · 30`;
4. `BDO '06` radial-internal slack `L_int = 8`, `RadialLB + (2/3) · 8 = 82/3 ≤ 30`. -/
theorem cvrp7_complete_witness :
    (∑ v : Fin 6, cvrp7Dist 0 v.succ = 33) ∧
    ((2 / 3 : ℚ) * (∑ v : Fin 6, cvrp7Dist 0 v.succ) = 22) ∧
    (custCycleLen (by decide : 0 < 6) cvrp7Dist (Equiv.refl (Fin 6)) = 12) ∧
    (fullTourLen cvrp7Dist (Equiv.refl (Fin 7)) = 21 ∧
      ∀ π : Equiv.Perm (Fin 7), 21 ≤ fullTourLen cvrp7Dist π) ∧
    (totalRouteLen cvrp7Dist [[0, 1, 2], [3, 4, 5]] = 30 ∧
      ∀ routes : List (List (Fin 6)), (∀ R ∈ routes, R.length ≤ 3) →
        (∀ c : Fin 6, ∃ R ∈ routes, c ∈ R) → 30 ≤ totalRouteLen cvrp7Dist routes) ∧
    (((1 : ℚ) / 3) * (∑ s : Fin 3, totalRouteLen cvrp7Dist
        (itpCyclicRoutes (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl
          (Equiv.refl (Fin 6)) s)) = 30 ∧
      (1 - (1 : ℚ) / 3) * 12 + (2 / 3 : ℚ) * 33 = 30 ∧
      (30 : ℚ) ≤ (5 / 3 : ℚ) * 30) ∧
    (totalInternalLen cvrp7Dist [[0, 1, 2], [3, 4, 5]] = 8 ∧
      (22 : ℚ) + (2 / 3 : ℚ) * 8 = 82 / 3 ∧ (82 / 3 : ℚ) ≤ 30) := by
  have havg := hrk85_exact_q_shift_cyclic_average
    (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl cvrp7Metric (Equiv.refl (Fin 6))
  have hrad : ∑ v : Fin 6, cvrp7Dist 0 v.succ = 33 := by
    unfold cvrp7Dist; rw [← Nat.cast_sum]
    have h : ∑ v : Fin 6, cvrp7DistNat 0 v.succ = 33 := by decide
    exact_mod_cast h
  have hcyc : custCycleLen (by decide : 0 < 6) cvrp7Dist (Equiv.refl (Fin 6)) = 12 :=
    cvrp7_custCycle_exact.1
  have havg30 : ((1 : ℚ) / 3) * (∑ s : Fin 3, totalRouteLen cvrp7Dist
      (itpCyclicRoutes (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl
        (Equiv.refl (Fin 6)) s)) = 30 := by
    change ((1 : ℚ) / (3 : ℕ)) * (∑ s : Fin 3, totalRouteLen cvrp7Metric.d
      (itpCyclicRoutes (n := 6) (Q := 3) (k := 2) (by decide) (by decide) rfl
        (Equiv.refl (Fin 6)) s)) = 30
    rw [havg]
    change (1 - (1 : ℚ) / (3 : ℕ)) * custCycleLen (by decide) cvrp7Dist (Equiv.refl (Fin 6)) +
      (2 / (3 : ℕ)) * (∑ v : Fin 6, cvrp7Dist 0 v.succ) = 30
    rw [hcyc, hrad]; norm_num
  have hint8 : totalInternalLen cvrp7Dist [[0, 1, 2], [3, 4, 5]] = 8 := by
    norm_num [totalInternalLen, routeInternalLen, pathLen, cvrp7Dist, cvrp7DistNat]
  exact ⟨hrad, by rw [hrad]; norm_num, hcyc, cvrp7_opt_tsp_exact, cvrp7_opt_cvrp_exact,
    ⟨havg30, by norm_num, by norm_num⟩, ⟨hint8, by norm_num, by norm_num⟩⟩

/-- Natural-number non-metric distance matrix on `4` vertices (`0` = depot, `1, 2, 3` = customers):
`d(0, c) = 1`, `d(c₁, c₂) = 100` for distinct customers `c₁ ≠ c₂`, `d(u, u) = 0`. -/
def nonMetric4DistNat (u v : Fin 4) : ℕ :=
  if u = v then 0
  else if u.val = 0 ∨ v.val = 0 then 1
  else 100

/-- Symmetric positive non-metric rational distance matrix on `4` vertices. -/
def nonMetric4Dist (u v : Fin 4) : ℚ := (nonMetric4DistNat u v : ℚ)

/-- **Non-Metric Triangle-Inequality Necessity Counterexample
(`nonMetric4_tsp_over_cvrp_counterexample`):**
without the triangle inequality (`d(1, 2) = 100 > 2 = d(1, 0) + d(0, 2)`), `OPT_TSP ≤ OPT_CVRP`
fails catastrophically: `OPT_CVRP = 6` (`3` singleton routes) while EVERY Hamiltonian cycle on
`Fin 4` has exact length `202`, giving `OPT_TSP / OPT_CVRP = 202 / 6 = 101 / 3 > 1`. -/
theorem nonMetric4_tsp_over_cvrp_counterexample :
    (∀ u v, nonMetric4Dist u v = nonMetric4Dist v u) ∧
    (∀ u, nonMetric4Dist u u = 0) ∧
    (¬ ∀ u v w, nonMetric4Dist u w ≤ nonMetric4Dist u v + nonMetric4Dist v w) ∧
    (totalRouteLen nonMetric4Dist [[0], [1], [2]] = 6 ∧
      ∀ routes : List (List (Fin 3)),
        (∀ c : Fin 3, ∃ R ∈ routes, c ∈ R) →
        6 ≤ totalRouteLen nonMetric4Dist routes) ∧
    (∀ π : Equiv.Perm (Fin 4), fullTourLen nonMetric4Dist π = 202) ∧
    ((202 : ℚ) / 6 = 101 / 3 ∧ (1 : ℚ) < 101 / 3) := by
  have hsymm_nat : ∀ u v : Fin 4, nonMetric4DistNat u v = nonMetric4DistNat v u := by decide
  have hzero_nat : ∀ u : Fin 4, nonMetric4DistNat u u = 0 := by decide
  refine ⟨fun u v => by unfold nonMetric4Dist; exact_mod_cast hsymm_nat u v,
    fun u => by simp [nonMetric4Dist, hzero_nat u], ?_,
    ⟨by norm_num [totalRouteLen, routeLen, pathLen, lastCust, nonMetric4Dist, nonMetric4DistNat],
      ?_⟩, ?_, ⟨by norm_num, by norm_num⟩⟩
  · intro htri
    have h := htri 1 0 2
    norm_num [nonMetric4Dist, nonMetric4DistNat] at h
  · intro routes hcov
    have hper : ∀ R : List (Fin 3), 2 * (R.toFinset.card : ℚ) ≤ routeLen nonMetric4Dist R := by
      intro R
      cases R with
      | nil => simp [routeLen]
      | cons a as =>
        cases as with
        | nil =>
          have h1 : ∀ x : Fin 3, 2 ≤ nonMetric4DistNat 0 x.succ + nonMetric4DistNat x.succ 0 := by
            decide
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.card_singleton,
            Nat.cast_one, mul_one, routeLen, pathLen, lastCust, add_zero, nonMetric4Dist]
          exact_mod_cast h1 a
        | cons b bs =>
          have hcard : ((a :: b :: bs).toFinset.card : ℚ) ≤ 3 := by
            have hle : (a :: b :: bs).toFinset.card ≤ 3 := by
              calc (a :: b :: bs).toFinset.card ≤ (Finset.univ : Finset (Fin 3)).card :=
                    Finset.card_le_univ _
                _ = 3 := by simp
            exact_mod_cast hle
          have hpath_nn : ∀ u ws, 0 ≤ pathLen nonMetric4Dist u ws := by
            intro u ws
            induction ws generalizing u with
            | nil => simp [pathLen]
            | cons v vs ih =>
              simp only [pathLen]
              have hnn : 0 ≤ nonMetric4Dist u.succ v.succ := Nat.cast_nonneg _
              linarith [ih v]
          have h100_nat : ∀ u v : Fin 3, u ≠ v → nonMetric4DistNat u.succ v.succ = 100 := by decide
          have hpath_jump : ∀ u ws, (∃ x ∈ ws, x ≠ u) → 100 ≤ pathLen nonMetric4Dist u ws := by
            intro u ws
            induction ws generalizing u with
            | nil => intro ⟨_, hx, _⟩; simp at hx
            | cons v vs ih =>
              intro ⟨x, hx, hne⟩
              simp only [pathLen]
              by_cases huv : u = v
              · subst huv
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact absurd rfl hne
                · have hnn : 0 ≤ nonMetric4Dist u.succ u.succ := Nat.cast_nonneg _
                  linarith [ih u ⟨x, hmem, hne⟩]
              · have h100 : nonMetric4Dist u.succ v.succ = 100 := by
                  unfold nonMetric4Dist; exact_mod_cast h100_nat u v huv
                linarith [hpath_nn v vs]
          have hdep1_nat : ∀ x : Fin 3,
              nonMetric4DistNat 0 x.succ = 1 ∧ nonMetric4DistNat x.succ 0 = 1 := by decide
          have hd0 : nonMetric4Dist 0 a.succ = 1 := by
            unfold nonMetric4Dist; exact_mod_cast (hdep1_nat a).1
          have hdl : nonMetric4Dist (lastCust a (b :: bs)).succ 0 = 1 := by
            unfold nonMetric4Dist; exact_mod_cast (hdep1_nat (lastCust a (b :: bs))).2
          by_cases hall : ∃ x ∈ b :: bs, x ≠ a
          · have h100 := hpath_jump a (b :: bs) hall
            simp only [routeLen]; linarith
          · push Not at hall
            have hset : (a :: b :: bs).toFinset = {a} := by
              ext x
              simp only [List.mem_toFinset, List.mem_cons, Finset.mem_singleton]
              constructor
              · rintro (rfl | hx)
                · exact rfl
                · exact hall x (List.mem_cons.mpr hx)
              · rintro rfl; exact Or.inl rfl
            rw [hset, Finset.card_singleton]
            simp only [Nat.cast_one, routeLen]
            linarith [hpath_nn a (b :: bs)]
    have hcov_card : (3 : ℚ) ≤ (routes.map (fun R => (R.toFinset.card : ℚ))).sum := by
      rw [list_map_sum_eq_fin_sum]
      have hind : ∀ j : Fin routes.length,
          ((routes.get j).toFinset.card : ℚ) =
            ∑ c : Fin 3, if c ∈ routes[j.val] then (1 : ℚ) else 0 := by
        intro j
        rw [Finset.sum_boole]
        congr 2; ext c; simp [List.get_eq_getElem]
      simp_rw [hind]
      rw [Finset.sum_comm]
      calc (3 : ℚ) = ∑ _c : Fin 3, (1 : ℚ) := by simp
        _ ≤ ∑ c : Fin 3, ∑ j : Fin routes.length, if c ∈ routes[j.val] then (1 : ℚ) else 0 := by
          refine Finset.sum_le_sum fun c _ => ?_
          obtain ⟨R, hR, hcR⟩ := hcov c
          obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp hR
          have hcget : c ∈ routes[j0.val] := by rw [← List.get_eq_getElem, hj0]; exact hcR
          have hnn : ∀ j ∈ (Finset.univ : Finset (Fin routes.length)),
              (0 : ℚ) ≤ (if c ∈ routes[j.val] then (1 : ℚ) else 0) := by
            intro j _
            by_cases h : c ∈ routes[j.val] <;> simp [h]
          have hle := Finset.single_le_sum hnn (Finset.mem_univ j0)
          have h1 : (if c ∈ routes[j0.val] then (1 : ℚ) else 0) = 1 := by simp [hcget]
          linarith
    have hsum_le : 2 * (routes.map (fun R => (R.toFinset.card : ℚ))).sum ≤
        totalRouteLen nonMetric4Dist routes := by
      suffices h : ∀ rs : List (List (Fin 3)),
          2 * (rs.map (fun R => (R.toFinset.card : ℚ))).sum ≤
            totalRouteLen nonMetric4Dist rs from h routes
      intro rs
      induction rs with
      | nil => simp [totalRouteLen]
      | cons R Rs ih =>
        simp only [List.map_cons, List.sum_cons, totalRouteLen] at ih ⊢
        linarith [hper R, ih]
    linarith
  · intro π
    let k0 := π.symm 0
    let rot : Equiv.Perm (Fin 4) := finRotPerm (by decide : 0 < 4) k0
    let σ := rot.trans π
    have hσ_len : fullTourLen nonMetric4Dist σ = fullTourLen nonMetric4Dist π := by
      unfold fullTourLen
      refine Fintype.sum_equiv rot _ _ fun i => ?_
      rw [finRotPerm_nextMod]; rfl
    rw [← hσ_len]
    have hσ0 : σ 0 = 0 := by
      change π (rot 0) = 0
      have hrot0 : rot 0 = k0 := by
        apply Fin.ext
        simp only [rot, finRotPerm, Equiv.coe_fn_mk, Fin.val_zero, zero_add]
        exact Nat.mod_eq_of_lt k0.isLt
      rw [hrot0]; exact π.apply_symm_apply 0
    have hne01 : σ 1 ≠ 0 := fun h => by have := σ.injective (h.trans hσ0.symm); contradiction
    have hne02 : σ 2 ≠ 0 := fun h => by have := σ.injective (h.trans hσ0.symm); contradiction
    have hne03 : σ 3 ≠ 0 := fun h => by have := σ.injective (h.trans hσ0.symm); contradiction
    have hne12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; contradiction
    have hne23 : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; contradiction
    have hd01_nat : ∀ x : Fin 4, x ≠ 0 → nonMetric4DistNat 0 x = 1 ∧ nonMetric4DistNat x 0 = 1 := by
      decide
    have hd12_nat : ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → x ≠ y → nonMetric4DistNat x y = 100 := by
      decide
    have hd01 : nonMetric4Dist 0 (σ 1) = 1 := by
      unfold nonMetric4Dist; exact_mod_cast (hd01_nat (σ 1) hne01).1
    have hd30 : nonMetric4Dist (σ 3) 0 = 1 := by
      unfold nonMetric4Dist; exact_mod_cast (hd01_nat (σ 3) hne03).2
    have hd12 : nonMetric4Dist (σ 1) (σ 2) = 100 := by
      unfold nonMetric4Dist; exact_mod_cast hd12_nat (σ 1) (σ 2) hne01 hne02 hne12
    have hd23 : nonMetric4Dist (σ 2) (σ 3) = 100 := by
      unfold nonMetric4Dist; exact_mod_cast hd12_nat (σ 2) (σ 3) hne02 hne03 hne23
    unfold fullTourLen
    rw [Fin.sum_univ_four]
    have hn0 : nextMod (by decide : 0 < 4) 0 = 1 := by decide
    have hn1 : nextMod (by decide : 0 < 4) 1 = 2 := by decide
    have hn2 : nextMod (by decide : 0 < 4) 2 = 3 := by decide
    have hn3 : nextMod (by decide : 0 < 4) 3 = 0 := by decide
    rw [hn0, hn1, hn2, hn3, hσ0, hd01, hd12, hd23, hd30]
    norm_num

end PNP.CVRPIteratedTourPartitioningCore
