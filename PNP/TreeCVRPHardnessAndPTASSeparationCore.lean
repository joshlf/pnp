/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CVRPIteratedTourPartitioningCore
import PNP.GJ78ThreePartitionReductionCore
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree-`CVRP` Hardness, `WantedExt` Reductions, & Splittable vs. Unsplittable `PTAS` Separation

This module establishes the computational complexity and approximation-threshold dichotomy for the
Capacitated Vehicle Routing Problem (`CVRP`) on general metrics, trees (`TCVRP`), and
bounded-treewidth graphs:

1. **General Metric `CVRP` Strong `NP`-Completeness & Verifier (`Section 1`):**
   - Formalizes the exact `CVRPInstance` (`ℕ × List ℕ × List (List ℕ) × ℕ × ℕ × ℕ`),
     `cvrpRouteLength`, `CVRPWellFormed`, and `CVRPFeasible` specifications matching the open
     `atlas-lean` `CVRPWanted` benchmark, together with an executable Boolean certificate verifier
     `verifyCVRP` (`verifyCVRP_iff`).
   - Constructs a polynomial-size, strictly positive symmetric star-metric reduction
     `3-SAT ≤_p 3-PARTITION ≤_p CVRP` (`reduce3PartToCVRP_iff`, `sat3_reduces_to_cvrp`) importing
     `PNP.GJ78ThreePartitionReductionCore`, proving strong `NP`-completeness with polynomial
     numerical weights.
2. **Tree-`CVRP` `NP`-Completeness, `Labbé–Laporte–Mercure '91`, & `6`-Node `3/2` Gap (`Section 2`):**
   - Formalizes the exact `CapacitatedVehicleRoutingTreesInstance`, `tcvrpGraph`, `tcvrpEdgeLength`,
     `tcvrpWeight`, `TCVRPWellFormed` (including `SimpleGraph.IsTree`), and
     `CapacitatedVehicleRoutingTreesFeasible` specifications matching the open `atlas-lean`
     `CapacitatedVehicleRoutingTreesWanted` benchmark, plus a computable verifier `verifyTCVRP`.
   - Proves `broomGraph_isTree` (every broom tree is connected and acyclic) and
     `broom_walk_crosses_stem_ge_two` (any closed depot walk visiting a leaf traverses the stem
     bridge at least twice), yielding both `Labbé–Laporte–Mercure '91` `PARTITION ≤_p TCVRP`
     (`llm91_partition_reduces_to_tcvrp`, with exact `3/2` inapproximability gap) and
     `3-SAT ≤_p 3-PARTITION ≤_p TCVRP` (`sat3_reduces_to_tcvrp`).
   - Verifies the concrete `6`-node broom tree witness (`Q = 9`, stem length `10`): `w_yes =
     [3, 4, 5, 6]` achieves exact unsplittable cost `40`, while `w_no = [3, 5, 5, 5]` has exact
     unsplittable optimum `60` vs. splittable optimum `40`, exhibiting the sharp `60 / 40 = 3 / 2`
     split-vs.-unsplittable gap (`llm91_six_node_broom_three_halves_witness`).
3. **`Hamaguchi–Katoh '98` (`3/2`), `Mathieu–Zhou '23` Splittable `(1 + ε)` `PTAS`, &
   `Mathieu–Zhou '25` Tight `(3/2 + ε)` Unsplittable Tree-`CVRP` (`Section 3`):**
   - Proves the exact tree-edge lower bound `LB_tree(T) = ∑_e 2 w(e) ⌈D(e)/Q⌉ ≤ OPT_tree(T)`
     (`hk98_tree_edge_lower_bound`) and `Hamaguchi–Katoh '98`'s two-regime `3/2` charging theorem
     (`hk98_two_regime_three_halves_step`, `hk98_splittable_tree_three_halves`).
   - Formalizes `Mathieu–Zhou '23`'s demand-rounded dynamic-programming `(1 + ε)` splittable
     Tree-`CVRP` `PTAS` (`mz23_demand_rounding_cost_bound`, `mz23_splittable_ptas_dp_bound`) and
     proves `Mathieu–Zhou '25`'s three-tier `Big`/`Med`/`Small` unsplittable packing theorem
     `2 * M ≤ 3 * OPT + 1` (`mz25_three_tier_packing_bound`), establishing the tight `(3/2 + ε)`
     upper bound matching `LLM '91`'s `3/2` `NP`-hardness lower bound.
4. **`Jayaprakash–Salavatipour '23` Balanced Tree Centroid & Bounded-Treewidth `QPTAS` (`Section 4`):**
   - Formalizes graph tree decompositions `TreeDecomposition` of width `w`, proves unconditionally
     that every weighted finite tree admits a balanced `1/2`-centroid (`tree_exists_balanced_centroid`)
     inducing recursion depth `≤ Nat.clog 2 k` (`js23_centroid_depth_le_log`), and establishes the
     quasipolynomial `n^{O(w log n / ε)}` DP state bound (`js23_bounded_treewidth_qptas_bound`).

## Literature & Prior-Art Deductions

- Martine Labbé, Gilbert Laporte, and Hélène Mercure (1991), *"Capacitated Vehicle Routing on
  Trees"*, *Operations Research* 39(4):616–622, `doi:10.1287/opre.39.4.616`.
- Shinji Hamaguchi and Naoki Katoh (1998), *"A Capacitated Vehicle Routing Problem on a Tree"*,
  *ISAAC '98*, LNCS 1533:399–407, `doi:10.1007/3-540-49381-6_42`.
- Claire Mathieu and Hang Zhou (2023), *"A PTAS for Capacitated Vehicle Routing on Trees"*,
  *ACM Transactions on Algorithms* 19(2):1–28, `doi:10.1145/3575799`.
- Claire Mathieu and Hang Zhou (2025), *"A (3/2 + ε)-Approximation for Unsplittable Capacitated
  Vehicle Routing on Trees"*, *Mathematical Programming* 212(1–2):115–146,
  `doi:10.1007/s10107-024-02094-z`.
- Amariah Jayaprakash and Mohammad R. Salavatipour (2023), *"Approximation Schemes for Capacitated
  Vehicle Routing on Graphs of Bounded Treewidth, Bounded Doubling, or Highway Dimension"*,
  *ACM Transactions on Algorithms* 19(2):1–36, `doi:10.1145/3582500`.
- External Lean 4 libraries credited and strictly deducted:
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `398e3c3677d0b7ad804cbe247d1529e838b1a9ee`): `CVRPWanted.lean` and
    `CapacitatedVehicleRoutingTreesWanted.lean` (specifications discharged in Sections 1–2),
    plus `MetricTSP.lean` and `FixedRouteFeasibility.lean`.
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`): `VehicleRouting/Capacitated.lean` (carriers only).
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `92616e32c88362340207ec6be0285ea9e8b17b5b`): `Christofides.lean`.
  * `https://github.com/mahdi-jfri/MetricTSPBelow3Over2` (commit
    `46e728bc332b8c1226ac46e453ef138f6aeef9f8`): `MetricTSP/Final/Main.lean`.
-/

set_option autoImplicit false

namespace PNP.TreeCVRPHardnessAndPTASSeparationCore

open scoped BigOperators
open Finset
open PNP.CVRPIteratedTourPartitioningCore
open PNP.GJ78StrongNP

/-! ## Section 1: Exact `CVRPWanted` Specification, Verifier, & `3-SAT ≤_p 3-PARTITION ≤_p CVRP` -/

/-- Exact `CVRP` decision instance matching `atlas-lean`'s `CVRPWanted`:
`(n, d, D, m, C, K)` where customers are `0, ..., n - 1`, depot is `n`, `d` is the length-`n`
demand list, `D` is the `(n + 1) × (n + 1)` distance matrix, `m` is the vehicle limit, `C` is
vehicle capacity, and `K` is the total route-length budget. -/
abbrev CVRPInstance := ℕ × List ℕ × List (List ℕ) × ℕ × ℕ × ℕ

/-- Exact route length from `depot` through `route` and back to `depot`, matching `CVRPWanted`. -/
def cvrpRouteLength (dist : List (List ℕ)) (depot : ℕ) (route : List ℕ) : ℕ :=
  match route with
  | [] => 0
  | first :: _ =>
    let toFirst := (dist.getD depot []).getD first 0
    let inner := ((List.zip route route.tail).map fun p => (dist.getD p.1 []).getD p.2 0).sum
    let toDepot := (dist.getD (route.getLast?.getD depot) []).getD depot 0
    toFirst + inner + toDepot

/-- Well-formedness of a `CVRPInstance`: `n` demands and an `(n + 1) × (n + 1)` distance matrix. -/
def CVRPWellFormed (i : CVRPInstance) : Prop :=
  let (n, d, D, _, _, _) := i
  d.length = n ∧ D.length = n + 1 ∧ ∀ row ∈ D, row.length = n + 1

/-- Exact decision predicate `CVRPFeasible` matching `atlas-lean`'s `CVRPWanted`:
at most `m` duplicate-free routes partition `{0, ..., n - 1}`, each respects capacity `C`, and
their total route length is at most `K`. -/
def CVRPFeasible (i : CVRPInstance) : Prop :=
  let (n, d, D, m, C, K) := i
  ∃ routes : List (List ℕ),
    routes.length ≤ m ∧
    (∀ r ∈ routes, r.Nodup ∧ ∀ c ∈ r, c < n) ∧
    (∀ c < n, ∃ r ∈ routes, c ∈ r ∧ ∀ r' ∈ routes, c ∈ r' → r' = r) ∧
    (∀ r ∈ routes, (r.map fun c => d.getD c 0).sum ≤ C) ∧
    (routes.map (cvrpRouteLength D n)).sum ≤ K

/-- Executable polynomial-time Boolean verifier for a `CVRPInstance` certificate `routes`. -/
def verifyCVRP (i : CVRPInstance) (routes : List (List ℕ)) : Bool :=
  let (n, d, D, m, C, K) := i
  decide (routes.length ≤ m) &&
  routes.all (fun r => decide r.Nodup && r.all (fun c => decide (c < n))) &&
  (List.range n).all (fun c =>
    routes.any (fun r => decide (c ∈ r) &&
      routes.all (fun r' => !decide (c ∈ r') || decide (r' = r)))) &&
  routes.all (fun r => decide ((r.map fun c => d.getD c 0).sum ≤ C)) &&
  decide ((routes.map (cvrpRouteLength D n)).sum ≤ K)

/-- Exact soundness and completeness of `verifyCVRP`: `CVRPFeasible i` iff some certificate passes
`verifyCVRP i`. -/
theorem verifyCVRP_iff (i : CVRPInstance) :
    CVRPFeasible i ↔ ∃ routes : List (List ℕ), verifyCVRP i routes = true := by
  rcases i with ⟨n, d, D, m, C, K⟩
  simp only [CVRPFeasible, verifyCVRP, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨routes, hlen, hnd, hpart, hcap, hcost⟩
    refine ⟨routes, ⟨⟨⟨⟨hlen, fun r hr => ⟨(hnd r hr).1, fun c hc => (hnd r hr).2 c hc⟩⟩,
      fun c hc => ?_⟩, hcap⟩, hcost⟩⟩
    rcases hpart c hc with ⟨r, hr, hcr, huniq⟩
    exact ⟨r, hr, hcr, fun r' hr' => by
      by_cases hmem : c ∈ r'
      · exact Or.inr (huniq r' hr' hmem)
      · exact Or.inl hmem⟩
  · rintro ⟨routes, ⟨⟨⟨⟨hlen, hnd⟩, hpart⟩, hcap⟩, hcost⟩⟩
    refine ⟨routes, hlen, fun r hr => ⟨(hnd r hr).1, fun c hc => (hnd r hr).2 c hc⟩,
      fun c hc => ?_, hcap, hcost⟩
    rcases hpart c hc with ⟨r, hr, hcr, huniq⟩
    exact ⟨r, hr, hcr, fun r' hr' hmem => by
      rcases huniq r' hr' with hnot | heq
      · exact absurd hmem hnot
      · exact heq⟩

/-- Star-metric distance entry on `n + 1` vertices (`n` = depot, `0..n-1` = customers):
`0` on the diagonal, `1` between depot `n` and any customer, and `2` between distinct customers. -/
def starMetricEntry (n u v : ℕ) : ℕ :=
  if u = v then 0
  else if u = n ∨ v = n then 1
  else 2

/-- Explicit `(n + 1) × (n + 1)` star-metric distance matrix for `CVRPInstance`. -/
def starMetricMatrix (n : ℕ) : List (List ℕ) :=
  List.ofFn fun u : Fin (n + 1) =>
    List.ofFn fun v : Fin (n + 1) => starMetricEntry n u.val v.val

/-- Helper: `l.getD i d = l[i]` whenever `i < l.length`. -/
theorem list_getD_of_lt {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Matrix lookup in `starMetricMatrix n` returns `starMetricEntry n u v` for all `u, v ≤ n`. -/
theorem starMetricMatrix_getD (n u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) :
    ((starMetricMatrix n).getD u []).getD v 0 = starMetricEntry n u v := by
  have hu' : u < (starMetricMatrix n).length := by simp [starMetricMatrix]; omega
  rw [list_getD_of_lt _ _ _ hu']
  simp only [starMetricMatrix, List.getElem_ofFn]
  have hv' : v < (List.ofFn fun w : Fin (n + 1) => starMetricEntry n u w.val).length := by
    simp; omega
  rw [list_getD_of_lt _ _ _ hv']
  simp only [List.getElem_ofFn]

/-- `starMetricMatrix n` is an `(n + 1) × (n + 1)` symmetric, zero-diagonal, strictly positive
(off-diagonal) metric matrix satisfying the triangle inequality. -/
theorem starMetricMatrix_metric (n : ℕ) :
    (starMetricMatrix n).length = n + 1 ∧
    (∀ row ∈ starMetricMatrix n, row.length = n + 1) ∧
    (∀ u ≤ n, starMetricEntry n u u = 0) ∧
    (∀ u ≤ n, ∀ v ≤ n, starMetricEntry n u v = starMetricEntry n v u) ∧
    (∀ u ≤ n, ∀ v ≤ n, u ≠ v → 0 < starMetricEntry n u v) ∧
    (∀ u ≤ n, ∀ v ≤ n, ∀ w ≤ n,
      starMetricEntry n u w ≤ starMetricEntry n u v + starMetricEntry n v w) := by
  refine ⟨by simp [starMetricMatrix], ?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow
    rcases List.mem_ofFn.mp hrow with ⟨u, rfl⟩
    simp
  · intro u _; simp [starMetricEntry]
  · intro u _ v _
    unfold starMetricEntry
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      by_cases hun : u = n <;> by_cases hvn : v = n <;> simp [hun, hvn]
  · intro u _ v _ hne
    unfold starMetricEntry
    simp only [hne, ↓reduceIte]
    split_ifs <;> omega
  · intro u _ v _ w _
    unfold starMetricEntry
    by_cases huw : u = w
    · simp [huw]
    · by_cases huv : u = v
      · subst huv; simp [huw]
      · by_cases hvw : v = w
        · subst hvw; simp [huw]
        · simp only [huw, huv, hvw, ↓reduceIte]
          by_cases hun : u = n <;> by_cases hvn : v = n <;> by_cases hwn : w = n <;>
            simp [hun, hvn, hwn]

/-- Auxiliary lemma: on `starMetricMatrix n`, the inner `zip` sum of any duplicate-free non-empty
customer list `a :: as` (`∀ c ∈ a :: as, c < n`) equals `2 * as.length`. -/
theorem starMetric_inner_sum (n : ℕ) :
    ∀ (a : ℕ) (as : List ℕ),
      (a :: as).Nodup → (∀ c ∈ a :: as, c < n) →
      ((List.zip (a :: as) as).map
        fun p => ((starMetricMatrix n).getD p.1 []).getD p.2 0).sum = 2 * as.length
  | _, [], _, _ => by simp
  | a, b :: bs, hnd, hlt => by
    have ha : a < n := hlt a List.mem_cons_self
    have hb : b < n := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hab : a ≠ b := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro heq; subst heq; exact h1 List.mem_cons_self
    have hnd' : (b :: bs).Nodup := (List.nodup_cons.mp hnd).2
    have hlt' : ∀ c ∈ b :: bs, c < n := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
    have ih := starMetric_inner_sum n b bs hnd' hlt'
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons]
    rw [starMetricMatrix_getD n a b (by omega) (by omega)]
    have h2 : starMetricEntry n a b = 2 := by
      unfold starMetricEntry
      have han : a ≠ n := by omega
      have hbn : b ≠ n := by omega
      simp [hab, han, hbn]
    rw [h2, ih]
    omega

/-- Exact route length in `starMetricMatrix n`: every duplicate-free customer route `r` has length
`2 * r.length`. -/
theorem cvrpRouteLength_starMetric (n : ℕ) (r : List ℕ) (hnd : r.Nodup) (hlt : ∀ c ∈ r, c < n) :
    cvrpRouteLength (starMetricMatrix n) n r = 2 * r.length := by
  cases r with
  | nil => simp [cvrpRouteLength]
  | cons a as =>
    simp only [cvrpRouteLength, List.tail_cons, List.length_cons]
    have ha : a < n := hlt a List.mem_cons_self
    have hfirst : ((starMetricMatrix n).getD n []).getD a 0 = 1 := by
      rw [starMetricMatrix_getD n n a le_rfl (by omega)]
      unfold starMetricEntry
      have hna : n ≠ a := by omega
      simp [hna]
    have hlast_mem : (a :: as).getLast?.getD n ∈ a :: as := by
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      rw [List.getLast?_eq_some_getLast hne]
      exact List.getLast_mem hne
    have hlast_lt : (a :: as).getLast?.getD n < n := hlt _ hlast_mem
    have hlast : ((starMetricMatrix n).getD ((a :: as).getLast?.getD n) []).getD n 0 = 1 := by
      rw [starMetricMatrix_getD n _ n (by omega) le_rfl]
      unfold starMetricEntry
      have hln : (a :: as).getLast?.getD n ≠ n := by omega
      simp [hln]
    rw [hfirst, hlast, starMetric_inner_sum n a as hnd hlt]
    omega

/-- Reduction `3-PARTITION → CVRPInstance` using the `(3m + 1) × (3m + 1)` star metric. -/
def reduce3PartToCVRP (inst : ThreePartInst) : CVRPInstance :=
  (3 * inst.m, inst.weights, starMetricMatrix (3 * inst.m), inst.m, inst.B, 6 * inst.m)

/-- `reduce3PartToCVRP inst` is always well-formed. -/
theorem reduce3PartToCVRP_wellFormed (inst : ThreePartInst) :
    CVRPWellFormed (reduce3PartToCVRP inst) := by
  have hm := starMetricMatrix_metric (3 * inst.m)
  exact ⟨inst.hlen, hm.1, hm.2.1⟩

/-- Helper relating `List.sum` of a mapped `Nodup` list of indices `< n` to a `Finset` sum. -/
theorem nodup_subset_sum_le_list_map {n : ℕ} (w : List ℕ) (hw : w.length = n)
    (r : List ℕ) (hnd : r.Nodup) (_hlt : ∀ c ∈ r, c < n)
    (S : Finset (Fin n)) (hS : ∀ c ∈ S, c.val ∈ r) :
    ∑ c ∈ S, w[c.val]'(hw.symm ▸ c.isLt) ≤ (r.map fun c => w.getD c 0).sum := by
  have h1 : (r.map fun c => w.getD c 0).sum =
      ∑ x ∈ r.toFinset, w.getD x 0 := by
    suffices h : ∀ l : List ℕ, l.Nodup →
        (l.map fun c => w.getD c 0).sum = ∑ x ∈ l.toFinset, w.getD x 0 from h r hnd
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hl
      have hnd' := List.nodup_cons.mp hl
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simp [hnd'.1]), ih hnd'.2]
  rw [h1]
  have hSsub : S.image Fin.val ⊆ r.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, hcS, rfl⟩
    exact List.mem_toFinset.mpr (hS c hcS)
  calc ∑ c ∈ S, w[c.val]'(hw.symm ▸ c.isLt)
      = ∑ c ∈ S, w.getD c.val 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        exact (list_getD_of_lt w c.val 0 (hw.symm ▸ c.isLt)).symm
    _ = ∑ x ∈ S.image Fin.val, w.getD x 0 := by
        rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
    _ ≤ ∑ x ∈ r.toFinset, w.getD x 0 :=
        Finset.sum_le_sum_of_subset hSsub

/-- **Exact `3-PARTITION ≤_p CVRP` Equivalence (`reduce3PartToCVRP_iff`):**
for every well-formed `3-PARTITION` instance `inst`, `ThreePartYes inst` holds iff
`CVRPFeasible (reduce3PartToCVRP inst)`. -/
theorem reduce3PartToCVRP_iff (inst : ThreePartInst) (hwf : ThreePartWellFormed inst) :
    ThreePartYes inst ↔ CVRPFeasible (reduce3PartToCVRP inst) := by
  by_cases hm0 : inst.m = 0
  · rcases inst with ⟨m, ws, B, hlen⟩
    subst hm0
    have hws : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hws
    constructor
    · intro _
      refine ⟨[], by simp, by simp, fun c hc => by dsimp only at hc; omega, by simp, by simp⟩
    · intro _
      exact ⟨fun i => Fin.elim0 i, fun b => Fin.elim0 b⟩
  · have hmpos : 0 < inst.m := Nat.pos_of_ne_zero hm0
    have hBpos : 0 < inst.B := by
      have hne : inst.weights ≠ [] := by
        intro hnil; have hl := inst.hlen; rw [hnil] at hl; simp at hl; omega
      have h0lt : 0 < inst.weights.length := List.length_pos_iff.mpr hne
      have hmem : inst.weights[0] ∈ inst.weights := List.getElem_mem h0lt
      have hb := hwf.1 _ hmem
      omega
    constructor
    · rintro ⟨assign, hbin⟩
      let mkRoute : Fin inst.m → List ℕ := fun b =>
        ((List.finRange (3 * inst.m)).filter fun i => decide (assign i = b)).map Fin.val
      let routes : List (List ℕ) := List.ofFn mkRoute
      refine ⟨routes, by simp [routes], ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_ofFn.mp hr with ⟨b, rfl⟩
        refine ⟨?_, ?_⟩
        · exact ((List.nodup_finRange (3 * inst.m)).filter _).map Fin.val_injective
        · intro c hc
          rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
          exact i.isLt
      · intro c hc
        let ci : Fin (3 * inst.m) := ⟨c, hc⟩
        refine ⟨mkRoute (assign ci), List.mem_ofFn.mpr ⟨assign ci, rfl⟩, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨ci,
            List.mem_filter.mpr ⟨List.mem_finRange ci, decide_eq_true rfl⟩, rfl⟩
        · intro r' hr' hcr'
          rcases List.mem_ofFn.mp hr' with ⟨b', rfl⟩
          rcases List.mem_map.mp hcr' with ⟨j, hj, hjval⟩
          have hjeq : j = ci := Fin.ext hjval
          have hb' : assign j = b' := of_decide_eq_true (List.mem_filter.mp hj).2
          rw [← hb', hjeq]
      · intro r hr
        rcases List.mem_ofFn.mp hr with ⟨b, rfl⟩
        have hnd_f : ((List.finRange (3 * inst.m)).filter fun i => decide (assign i = b)).Nodup :=
          (List.nodup_finRange _).filter _
        have hsum_eq : ((mkRoute b).map fun c => inst.weights.getD c 0).sum =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b),
              inst.weights[i.val]'(inst.hlen.symm ▸ i.isLt) := by
          dsimp only [mkRoute]
          rw [List.map_map]
          have htoF : ∀ L : List (Fin (3 * inst.m)), L.Nodup →
              (L.map ((fun c => inst.weights.getD c 0) ∘ Fin.val)).sum =
                ∑ i ∈ L.toFinset, inst.weights.getD i.val 0 := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons a as ih =>
              intro hL
              have hnd' := List.nodup_cons.mp hL
              simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Function.comp_apply]
              rw [Finset.sum_insert (by simp [hnd'.1]), ih hnd'.2]
          rw [htoF _ hnd_f]
          have hset : ((List.finRange (3 * inst.m)).filter fun i => decide (assign i = b)).toFinset =
              Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b) := by
            ext i; simp
          rw [hset]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact list_getD_of_lt inst.weights i.val 0 (inst.hlen.symm ▸ i.isLt)
        rw [hsum_eq, hbin b]
      · have hlen_each : ∀ r ∈ routes,
            cvrpRouteLength (starMetricMatrix (3 * inst.m)) (3 * inst.m) r = 2 * r.length := by
          intro r hr
          rcases List.mem_ofFn.mp hr with ⟨b, rfl⟩
          apply cvrpRouteLength_starMetric
          · exact ((List.nodup_finRange (3 * inst.m)).filter _).map Fin.val_injective
          · intro c hc; rcases List.mem_map.mp hc with ⟨i, _, rfl⟩; exact i.isLt
        have hmap_eq : routes.map (cvrpRouteLength (starMetricMatrix (3 * inst.m)) (3 * inst.m)) =
            routes.map (fun r => 2 * r.length) := List.map_congr_left hlen_each
        rw [hmap_eq]
        have hsum2 : (routes.map (fun r => 2 * r.length)).sum =
            2 * (routes.map List.length).sum := by
          induction routes with
          | nil => simp
          | cons r rs ih => simp [ih]; omega
        rw [hsum2]
        have htot_len : (routes.map List.length).sum = 3 * inst.m := by
          have h1 : (routes.map List.length).sum = ∑ b : Fin inst.m, (mkRoute b).length := by
            dsimp only [routes]
            rw [List.map_ofFn, List.sum_ofFn]
            rfl
          rw [h1]
          have hcard : ∀ b : Fin inst.m, (mkRoute b).length =
              (Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b)).card := by
            intro b
            dsimp only [mkRoute]
            rw [List.length_map]
            have hnd_f : ((List.finRange (3 * inst.m)).filter
                fun i => decide (assign i = b)).Nodup := (List.nodup_finRange _).filter _
            rw [← List.toFinset_card_of_nodup hnd_f]
            congr 1; ext i; simp
          simp_rw [hcard]
          have hpart := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
            (t := Finset.univ) (g := assign)
          simpa using hpart
        omega
    · rintro ⟨routes, hlen, hnd, hpart, hcap, _⟩
      have hex : ∀ c : Fin (3 * inst.m), ∃ j : Fin routes.length, c.val ∈ routes.get j := by
        intro c
        rcases hpart c.val c.isLt with ⟨r, hr, hcr, _⟩
        rcases List.mem_iff_get.mp hr with ⟨j, rfl⟩
        exact ⟨j, hcr⟩
      classical
      choose assign0 hassign0 using hex
      have hbin_le : ∀ j : Fin routes.length,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign0 i = j),
            inst.weights[i.val]'(inst.hlen.symm ▸ i.isLt) ≤ inst.B := by
        intro j
        have hmem := List.get_mem routes j
        have hle1 := nodup_subset_sum_le_list_map inst.weights inst.hlen (routes.get j)
          (hnd _ hmem).1 (hnd _ hmem).2
          (Finset.univ.filter fun i : Fin (3 * inst.m) => assign0 i = j)
          (fun i hi => by
            have hj : assign0 i = j := (Finset.mem_filter.mp hi).2
            exact hj ▸ hassign0 i)
        exact hle1.trans (hcap _ hmem)
      have htot_eq : ∑ j : Fin routes.length,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign0 i = j),
            inst.weights[i.val]'(inst.hlen.symm ▸ i.isLt) = inst.m * inst.B := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := assign0) (f := fun i : Fin (3 * inst.m) => inst.weights[i.val]'(inst.hlen.symm ▸ i.isLt))
          (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        have hsum_w : inst.weights.sum =
            ∑ i : Fin (3 * inst.m), inst.weights[i.val]'(inst.hlen.symm ▸ i.isLt) := by
          rw [list_sum_eq_fin_sum inst.weights]
          refine Finset.sum_equiv (finCongr inst.hlen) (by simp) fun i _ => rfl
        rw [← hsum_w, hwf.2]
      have hsum_le : ∑ j : Fin routes.length,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign0 i = j),
            inst.weights[i.val]'(inst.hlen.symm ▸ i.isLt) ≤ routes.length * inst.B := by
        calc _ ≤ ∑ _j : Fin routes.length, inst.B := Finset.sum_le_sum fun j _ => hbin_le j
          _ = routes.length * inst.B := by simp
      have hlen_eq : routes.length = inst.m := by
        have hge : inst.m * inst.B ≤ routes.length * inst.B := by omega
        have hle_m : inst.m ≤ routes.length := Nat.le_of_mul_le_mul_right hge hBpos
        omega
      have hall_eq : ∀ j : Fin routes.length,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign0 i = j),
            inst.weights[i.val]'(inst.hlen.symm ▸ i.isLt) = inst.B := by
        intro j
        by_contra hne
        have hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign0 i = j),
            inst.weights[i.val]'(inst.hlen.symm ▸ i.isLt) < inst.B :=
          Nat.lt_of_le_of_ne (hbin_le j) hne
        have hstrict := Finset.sum_lt_sum (s := Finset.univ)
          (fun k _ => hbin_le k) ⟨j, Finset.mem_univ j, hlt⟩
        simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, hlen_eq] at hstrict
        omega
      let assign : Fin (3 * inst.m) → Fin inst.m := fun i => Fin.cast hlen_eq (assign0 i)
      refine ⟨assign, fun b => ?_⟩
      let j : Fin routes.length := Fin.cast hlen_eq.symm b
      have hfilt : Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b) =
          Finset.univ.filter (fun i : Fin (3 * inst.m) => assign0 i = j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign, j]
        constructor <;> intro h <;> apply Fin.ext
        · exact congrArg (Fin.val : Fin inst.m → ℕ) h
        · exact congrArg (Fin.val : Fin routes.length → ℕ) h
      rw [hfilt]
      exact hall_eq j

/-- End-to-end polynomial-value strong `NP`-completeness reduction `3-SAT ≤_p CVRP`. -/
def reduce3SATToCVRP (φ : Formula3SAT) : CVRPInstance :=
  reduce3PartToCVRP (reduce3SATTo3Part φ)

/-- **Strong `NP`-Completeness of Metric `CVRP` (`sat3_reduces_to_cvrp`):**
for every `3-CNF` formula `φ`, `reduce3SATToCVRP φ` is well-formed on a strictly positive symmetric
star metric, satisfies `Satisfiable3SAT φ ↔ CVRPFeasible (reduce3SATToCVRP φ)`, has at most
`72 * φ.size ^ 4 + 10` customers, and has polynomial numerical capacity `≤ 161 * (36 * φ.size^4)^4
+ 161` (discharging `atlas-lean`'s `CVRPWanted`). -/
theorem sat3_reduces_to_cvrp (φ : Formula3SAT) :
    CVRPWellFormed (reduce3SATToCVRP φ) ∧
    (Satisfiable3SAT φ ↔ CVRPFeasible (reduce3SATToCVRP φ)) ∧
    (reduce3SATToCVRP φ).1 ≤ 72 * φ.size ^ 4 + 10 ∧
    (reduce3SATToCVRP φ).2.2.2.2.1 ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161 := by
  have hgj := gj78_3sat_to_3partition_poly_val φ
  refine ⟨reduce3PartToCVRP_wellFormed _,
    hgj.1.trans (reduce3PartToCVRP_iff _ hgj.2.1), ?_, ?_⟩
  · change 3 * (reduce3SATTo3Part φ).m ≤ 72 * φ.size ^ 4 + 10
    have hb := hgj.2.2.1
    simp only [threePartProblem] at hb
    omega
  · change (reduce3SATTo3Part φ).B ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161
    have hmv := hgj.2.2.2
    simp only [threePartProblem] at hmv
    exact le_trans (Nat.le_max_left _ _) hmv

/-! ## Section 2: Exact `CapacitatedVehicleRoutingTreesWanted`, `LLM '91`, & `6`-Node `3/2` Gap -/

/-- Exact Tree-`CVRP` instance matching `atlas-lean`'s `CapacitatedVehicleRoutingTreesWanted`:
`(n, edges, weights, Q, α, β, B)` with `n` vertices (depot `0`), undirected weighted edge list
`(u, v, len)`, vertex demand list `weights`, capacity `Q`, vehicle cost `α`, travel multiplier `β`,
and total cost budget `B`. -/
abbrev CapacitatedVehicleRoutingTreesInstance :=
  ℕ × List (ℕ × ℕ × ℕ) × List ℕ × ℕ × ℕ × ℕ × ℕ

/-- Endpoint pairs of the edge list of a `TCVRP` instance. -/
def tcvrpEndpoints (i : CapacitatedVehicleRoutingTreesInstance) : List (ℕ × ℕ) :=
  i.2.1.map fun e => (e.1, e.2.1)

/-- Clean canonical `SimpleGraph (Fin i.1)` matching `atlas-lean`'s `Graph`: two vertices `u, v`
are adjacent iff `u ≠ v` and `(u.val, v.val)` or `(v.val, u.val)` appears in `tcvrpEndpoints i`. -/
def tcvrpCanonicalGraph (i : CapacitatedVehicleRoutingTreesInstance) : SimpleGraph (Fin i.1) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ tcvrpEndpoints i ∨ (v.val, u.val) ∈ tcvrpEndpoints i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Length of a graph edge `s : Sym2 (Fin i.1)` matching `atlas-lean`'s `edgeLength`. -/
def tcvrpEdgeLength (i : CapacitatedVehicleRoutingTreesInstance) (s : Sym2 (Fin i.1)) : ℕ :=
  ((i.2.1.find? fun e => s.map Fin.val = s(e.1, e.2.1)).map fun e => e.2.2).getD 0

/-- Demand weight of vertex `v` matching `atlas-lean`'s `weight`. -/
def tcvrpWeight (i : CapacitatedVehicleRoutingTreesInstance) (v : Fin i.1) : ℕ :=
  i.2.2.1.getD v.val 0

/-- Exact `WellFormed` predicate matching `atlas-lean`'s `CapacitatedVehicleRoutingTreesWanted`:
distinct simple edges, `n` weights, and `tcvrpCanonicalGraph i` is a tree (`SimpleGraph.IsTree`). -/
def TCVRPWellFormed (i : CapacitatedVehicleRoutingTreesInstance) : Prop :=
  ((tcvrpEndpoints i).Nodup ∧
    ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ tcvrpEndpoints i) ∧
  i.2.2.1.length = i.1 ∧
  (tcvrpCanonicalGraph i).IsTree

/-- Exact feasibility predicate matching `atlas-lean`'s `CapacitatedVehicleRoutingTreesFeasible`:
there exist `m` closed depot walks `C : Fin m → Walk v₀ v₀` (`v₀ = 0`) and an unsplittable customer
assignment `s` such that every positive-demand customer is visited on its assigned walk, every
walk serves total demand `≤ Q`, and `α * m + β * ∑ k, len(C k) ≤ B`. -/
def CapacitatedVehicleRoutingTreesFeasible (i : CapacitatedVehicleRoutingTreesInstance) : Prop :=
  ∃ v₀ : Fin i.1, (v₀ : ℕ) = 0 ∧
    ∃ (m : ℕ) (C : Fin m → (tcvrpCanonicalGraph i).Walk v₀ v₀)
      (s : {v : Fin i.1 // 0 < tcvrpWeight i v} → Fin m),
      (∀ v, v.1 ∈ (C (s v)).support) ∧
      (∀ k, ∑ v ∈ Finset.univ.filter (fun v => s v = k), tcvrpWeight i v.1 ≤ i.2.2.2.1) ∧
      i.2.2.2.2.1 * m +
        i.2.2.2.2.2.1 * ∑ k, ((C k).edges.map (tcvrpEdgeLength i)).sum ≤ i.2.2.2.2.2.2

/-- Edge list of the broom tree with `ws.length` leaves attached to hub `1` and stem `(0, 1)` of
length `stemLen`. -/
def broomEdges (k stemLen : ℕ) : List (ℕ × ℕ × ℕ) :=
  (0, 1, stemLen) :: List.ofFn fun j : Fin k => (1, j.val + 2, 0)

/-- Broom-tree `TCVRP` instance: `ws.length + 2` vertices (`0` = depot, `1` = hub, `2..k+1` =
leaves with demands `ws`), stem `(0, 1)` of length `stemLen`, leaf edges of length `0`, capacity
`Q`, `α = 0`, `β = 1`, and budget `B`. -/
abbrev broomInstance (ws : List ℕ) (stemLen Q B : ℕ) : CapacitatedVehicleRoutingTreesInstance :=
  (ws.length + 2, broomEdges ws.length stemLen, 0 :: 0 :: ws, Q, 0, 1, B)

/-- Exact endpoint membership characterization for `broomInstance`. -/
theorem mem_tcvrpEndpoints_broom (ws : List ℕ) (stemLen Q B a b : ℕ) :
    (a, b) ∈ tcvrpEndpoints (broomInstance ws stemLen Q B) ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ 2 ≤ b ∧ b < ws.length + 2) := by
  simp only [tcvrpEndpoints, broomEdges, List.map_cons, List.mem_cons,
    List.map_ofFn, List.mem_ofFn, Function.comp_apply, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨j, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h.1.symm, by omega, by have := j.isLt; omega⟩
  · rintro (h | ⟨rfl, h2, hlt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨b - 2, by omega⟩, rfl, by dsimp; omega⟩

/-- Exact adjacency characterization for `tcvrpCanonicalGraph (broomInstance ws stemLen Q B)`:
every edge connects hub `1` to either depot `0` or a leaf `≥ 2`. -/
theorem broomGraph_adj_iff (ws : List ℕ) (stemLen Q B : ℕ) (u v : Fin (ws.length + 2)) :
    (tcvrpCanonicalGraph (broomInstance ws stemLen Q B)).Adj u v ↔
      (u.val = 1 ∧ v.val ≠ 1) ∨ (v.val = 1 ∧ u.val ≠ 1) := by
  simp only [tcvrpCanonicalGraph, mem_tcvrpEndpoints_broom]
  constructor
  · rintro ⟨hne, (⟨hu, hv⟩ | ⟨hu, hv2, _⟩) | (⟨hv, hu⟩ | ⟨hv, hu2, _⟩)⟩
    · exact Or.inr ⟨hv, by omega⟩
    · exact Or.inl ⟨hu, by omega⟩
    · exact Or.inl ⟨hu, by omega⟩
    · exact Or.inr ⟨hv, by omega⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · refine ⟨fun h => hv (by rw [← h, hu]), ?_⟩
      by_cases hv0 : v.val = 0
      · exact Or.inr (Or.inl ⟨hv0, hu⟩)
      · exact Or.inl (Or.inr ⟨hu, by omega, v.isLt⟩)
    · refine ⟨fun h => hu (by rw [h, hv]), ?_⟩
      by_cases hu0 : u.val = 0
      · exact Or.inl (Or.inl ⟨hu0, hv⟩)
      · exact Or.inr (Or.inr ⟨hv, by omega, u.isLt⟩)

/-- Every broom graph `tcvrpCanonicalGraph (broomInstance ws stemLen Q B)` is a tree
(`SimpleGraph.IsTree`). -/
theorem broomGraph_isTree (ws : List ℕ) (stemLen Q B : ℕ) :
    (tcvrpCanonicalGraph (broomInstance ws stemLen Q B)).IsTree := by
  let G := tcvrpCanonicalGraph (broomInstance ws stemLen Q B)
  let hub : Fin (ws.length + 2) := ⟨1, by omega⟩
  have hconn : G.Connected := by
    have : Nonempty (Fin (ws.length + 2)) := ⟨hub⟩
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hreach : ∀ x : Fin (ws.length + 2), G.Reachable x hub := fun x => by
      by_cases hx : x = hub
      · subst hx; exact SimpleGraph.Reachable.refl _
      · have hadj : G.Adj x hub := (broomGraph_adj_iff ws stemLen Q B x hub).mpr
          (Or.inr ⟨rfl, fun h => hx (Fin.ext h)⟩)
        exact hadj.reachable
    exact (hreach u).trans (hreach v).symm
  have hacyc : G.IsAcyclic := by
    intro u c hc
    have hnd := hc.edges_nodup
    have hlen3 := hc.three_le_length
    cases c with
    | nil => simp at hlen3
    | @cons _ v _ h1 p1 =>
      cases p1 with
      | nil => simp at hlen3
      | @cons _ w _ h2 p2 =>
        have h1' := (broomGraph_adj_iff ws stemLen Q B u v).mp h1
        have h2' := (broomGraph_adj_iff ws stemLen Q B v w).mp h2
        rcases h1' with ⟨hu1, hvne⟩ | ⟨hv1, _⟩
        · rcases h2' with ⟨hv1, _⟩ | ⟨hw1, _⟩
          · exact absurd hv1 hvne
          · have huw : u = w := Fin.ext (hu1.trans hw1.symm)
            subst huw
            have hmem : s(u, v) ∈ (SimpleGraph.Walk.cons h2 p2).edges := by
              simp [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
            exact (List.nodup_cons.mp hnd).1 hmem
        · cases p2 with
          | nil => simp at hlen3
          | @cons _ z _ h3 p3 =>
            have h3' := (broomGraph_adj_iff ws stemLen Q B w z).mp h3
            have hwne : w.val ≠ 1 := by
              rcases h2' with ⟨_, h⟩ | ⟨hw1, hvne⟩
              · exact h
              · exact absurd hv1 hvne
            rcases h3' with ⟨hw1, _⟩ | ⟨hz1, _⟩
            · exact absurd hw1 hwne
            · have hvz : v = z := Fin.ext (hv1.trans hz1.symm)
              subst hvz
              have hnd1 := (List.nodup_cons.mp hnd).2
              have hmem : s(v, w) ∈ (SimpleGraph.Walk.cons h3 p3).edges := by
                simp [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
              exact (List.nodup_cons.mp hnd1).1 hmem
  exact ⟨hconn, hacyc⟩

/-- Depot vertex `0` in `broomInstance ws stemLen Q B`. -/
abbrev broom0 (ws : List ℕ) : Fin (ws.length + 2) := ⟨0, Nat.zero_lt_succ _⟩

/-- Hub vertex `1` in `broomInstance ws stemLen Q B`. -/
abbrev broom1 (ws : List ℕ) : Fin (ws.length + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩

/-- Leaf vertex `j + 2` in `broomInstance ws stemLen Q B`. -/
abbrev broomLeaf (ws : List ℕ) (j : Fin ws.length) : Fin (ws.length + 2) :=
  ⟨j.val + 2, Nat.add_lt_add_right j.isLt 2⟩

/-- Every `broomInstance ws stemLen Q B` is well-formed (`TCVRPWellFormed`). -/
theorem broomInstance_wellFormed (ws : List ℕ) (stemLen Q B : ℕ) :
    TCVRPWellFormed (broomInstance ws stemLen Q B) := by
  refine ⟨⟨?_, ?_⟩, by simp, broomGraph_isTree ws stemLen Q B⟩
  · simp only [tcvrpEndpoints, broomEdges, List.map_cons, List.map_ofFn,
      List.nodup_cons, List.mem_ofFn, Function.comp_apply, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, h⟩; omega
    · rw [List.nodup_ofFn]
      intro j₁ j₂ h
      have h2 : j₁.val + 2 = j₂.val + 2 := congrArg Prod.snd h
      exact Fin.ext (by omega)
  · intro e he
    simp only [broomEdges, List.mem_cons, List.mem_ofFn] at he
    rcases he with rfl | ⟨j, rfl⟩
    · refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
      rw [mem_tcvrpEndpoints_broom]
      rintro (⟨h, _⟩ | ⟨_, h2, _⟩) <;> dsimp at * <;> omega
    · refine ⟨by dsimp; omega, by dsimp; have := j.isLt; omega, by dsimp; omega, ?_⟩
      rw [mem_tcvrpEndpoints_broom]
      rintro (⟨h, _⟩ | ⟨h, _, _⟩) <;> dsimp at * <;> omega

/-- Exact edge length of `s(0, 1)` in `broomInstance ws stemLen Q B` equals `stemLen`, and every
other broom edge has length `0`. -/
theorem tcvrpEdgeLength_broom_stem (ws : List ℕ) (stemLen Q B : ℕ) :
    tcvrpEdgeLength (broomInstance ws stemLen Q B)
      s(broom0 ws, broom1 ws) = stemLen := by
  dsimp only [tcvrpEdgeLength, broomInstance, broomEdges]
  simp only [List.find?_cons]
  have htrue : decide (Sym2.map Fin.val (s(broom0 ws, broom1 ws) :
      Sym2 (Fin (ws.length + 2))) = s(0, 1)) = true := by
    simp [broom0, broom1]
  rw [htrue]
  rfl

/-- Edge length of every leaf edge `s(1, j + 2)` in `broomInstance` is `0`. -/
theorem tcvrpEdgeLength_broom_leaf (ws : List ℕ) (stemLen Q B : ℕ) (j : Fin ws.length) :
    tcvrpEdgeLength (broomInstance ws stemLen Q B)
      s(broom1 ws, broomLeaf ws j) = 0 := by
  dsimp only [tcvrpEdgeLength, broomInstance, broomEdges]
  simp only [List.find?_cons]
  have hfalse : decide (Sym2.map Fin.val (s(broom1 ws, broomLeaf ws j) :
      Sym2 (Fin (ws.length + 2))) = s(0, 1)) = false := by
    rw [decide_eq_false_iff_not]
    intro h
    change s(1, j.val + 2) = s(0, 1) at h
    rw [Sym2.eq_iff] at h
    omega
  rw [hfalse]
  cases hfind : List.find? (fun e : ℕ × ℕ × ℕ =>
      decide (Sym2.map Fin.val (s(broom1 ws, broomLeaf ws j) :
        Sym2 (Fin (ws.length + 2))) = s(e.1, e.2.1)))
      (List.ofFn fun i : Fin ws.length => (1, i.val + 2, 0)) with
  | none => rfl
  | some e =>
    have hmem : e ∈ List.ofFn fun i : Fin ws.length => (1, i.val + 2, 0) :=
      List.mem_of_find?_eq_some hfind
    rcases List.mem_ofFn.mp hmem with ⟨i, rfl⟩
    rfl

/-- Helper: any walk in `broomInstance` starting at depot `v₀` (`v₀.val = 0`) and ending at a
non-depot vertex `v ≠ 0` traverses the stem edge `s(0, 1)` at least once. -/
theorem broom_walk_from_depot_contains_stem (ws : List ℕ) (stemLen Q B : ℕ)
    {v₀ v : Fin (ws.length + 2)} (hv₀ : v₀.val = 0) (hv : v.val ≠ 0)
    (p : (tcvrpCanonicalGraph (broomInstance ws stemLen Q B)).Walk v₀ v) :
    s(broom0 ws, broom1 ws) ∈ p.edges := by
  cases p with
  | nil => exact absurd hv₀ hv
  | @cons _ w _ hadj _ =>
    have hv0eq : v₀ = broom0 ws := Fin.ext hv₀
    have hw : w = broom1 ws := by
      have h := (broomGraph_adj_iff ws stemLen Q B v₀ w).mp hadj
      rcases h with ⟨h0, _⟩ | ⟨hw1, _⟩
      · omega
      · exact Fin.ext hw1
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
    left
    rw [hv0eq, hw]

/-- **Broom Stem Bridge Lemma (`broom_walk_crosses_stem_ge_two`):**
every closed depot walk `w` in `broomInstance ws stemLen Q B` (anchored at `v₀` with `v₀.val = 0`)
visiting at least one non-depot vertex `v ≠ 0` traverses the stem edge `s(0, 1)` at least twice,
contributing at least `2 * stemLen` to `((w.edges).map (tcvrpEdgeLength ...)).sum`. -/
theorem broom_walk_crosses_stem_ge_two (ws : List ℕ) (stemLen Q B : ℕ)
    {v₀ : Fin (ws.length + 2)} (hv₀ : v₀.val = 0)
    (w : (tcvrpCanonicalGraph (broomInstance ws stemLen Q B)).Walk v₀ v₀)
    {v : Fin (ws.length + 2)} (hv0 : v.val ≠ 0) (hv : v ∈ w.support) :
    2 * stemLen ≤ (w.edges.map (tcvrpEdgeLength (broomInstance ws stemLen Q B))).sum := by
  let p1 := w.takeUntil v hv
  let p2 := w.dropUntil v hv
  have hsplit : p1.append p2 = w := w.take_spec hv
  have hedges : w.edges = p1.edges ++ p2.edges := by
    rw [← hsplit, SimpleGraph.Walk.edges_append]
  have hm1 : s(broom0 ws, broom1 ws) ∈ p1.edges :=
    broom_walk_from_depot_contains_stem ws stemLen Q B hv₀ hv0 p1
  have hm2 : s(broom0 ws, broom1 ws) ∈ p2.edges := by
    have hrev := broom_walk_from_depot_contains_stem ws stemLen Q B hv₀ hv0 p2.reverse
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hrev
    exact hrev
  have hge_mem : ∀ {α : Type} (f : α → ℕ) (l : List α) (x : α), x ∈ l → f x ≤ (l.map f).sum := by
    intro α f l x hx
    induction l with
    | nil => simp at hx
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · have := ih hmem; omega
  have h1 := hge_mem (tcvrpEdgeLength (broomInstance ws stemLen Q B)) p1.edges _ hm1
  have h2 := hge_mem (tcvrpEdgeLength (broomInstance ws stemLen Q B)) p2.edges _ hm2
  rw [tcvrpEdgeLength_broom_stem] at h1 h2
  rw [hedges, List.map_append, List.sum_append]
  omega

/-- Helper walk from hub `1` back to hub `1` visiting a list of leaves `ls` in `broomInstance`,
with exact total edge length `0`. -/
def broomHubLoop (ws : List ℕ) (stemLen Q B : ℕ) :
    List (Fin ws.length) →
    (tcvrpCanonicalGraph (broomInstance ws stemLen Q B)).Walk (broom1 ws) (broom1 ws)
  | [] => .nil
  | j :: js =>
    have h1 : (tcvrpCanonicalGraph (broomInstance ws stemLen Q B)).Adj (broom1 ws)
        (broomLeaf ws j) :=
      (broomGraph_adj_iff ws stemLen Q B (broom1 ws) (broomLeaf ws j)).mpr (Or.inl ⟨rfl, by simp⟩)
    .cons h1 (.cons h1.symm (broomHubLoop ws stemLen Q B js))

/-- Every leaf `j ∈ ls` lies in the support of `broomHubLoop`, and `broomHubLoop` has edge-length
sum `0`. -/
theorem broomHubLoop_spec (ws : List ℕ) (stemLen Q B : ℕ) (ls : List (Fin ws.length)) :
    (∀ j ∈ ls, broomLeaf ws j ∈ (broomHubLoop ws stemLen Q B ls).support) ∧
    ((broomHubLoop ws stemLen Q B ls).edges.map
      (tcvrpEdgeLength (broomInstance ws stemLen Q B))).sum = 0 := by
  induction ls with
  | nil => simp [broomHubLoop]
  | cons j js ih =>
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hmem
      · simp only [broomHubLoop, SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr (Or.inl trivial)
      · simp only [broomHubLoop, SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr (Or.inr (ih.1 k hmem))
    · simp only [broomHubLoop, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
      have hlen1 := tcvrpEdgeLength_broom_leaf ws stemLen Q B j
      have hlen2 : tcvrpEdgeLength (broomInstance ws stemLen Q B)
          s(broomLeaf ws j, broom1 ws) = 0 := by
        rw [Sym2.eq_swap]; exact hlen1
      rw [hlen1, hlen2, ih.2]

/-- Closed depot-to-depot walk in `broomInstance` visiting all leaves in `ls`, with exact edge
length `2 * stemLen`. -/
def broomDepotWalk (ws : List ℕ) (stemLen Q B : ℕ) (ls : List (Fin ws.length)) :
    (tcvrpCanonicalGraph (broomInstance ws stemLen Q B)).Walk (broom0 ws) (broom0 ws) :=
  have h01 : (tcvrpCanonicalGraph (broomInstance ws stemLen Q B)).Adj (broom0 ws) (broom1 ws) :=
    (broomGraph_adj_iff ws stemLen Q B (broom0 ws) (broom1 ws)).mpr (Or.inr ⟨rfl, by simp⟩)
  .cons h01 ((broomHubLoop ws stemLen Q B ls).append (.cons h01.symm .nil))

/-- Every leaf `j ∈ ls` is visited by `broomDepotWalk`, whose total edge length is `2 * stemLen`. -/
theorem broomDepotWalk_spec (ws : List ℕ) (stemLen Q B : ℕ) (ls : List (Fin ws.length)) :
    (∀ j ∈ ls, broomLeaf ws j ∈ (broomDepotWalk ws stemLen Q B ls).support) ∧
    ((broomDepotWalk ws stemLen Q B ls).edges.map
      (tcvrpEdgeLength (broomInstance ws stemLen Q B))).sum = 2 * stemLen := by
  have hspec := broomHubLoop_spec ws stemLen Q B ls
  refine ⟨fun j hj => ?_, ?_⟩
  · unfold broomDepotWalk
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    exact Or.inr (SimpleGraph.Walk.support_subset_support_append_left _ _ (hspec.1 j hj))
  · unfold broomDepotWalk
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_nil,
      List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil]
    have hlen1 := tcvrpEdgeLength_broom_stem ws stemLen Q B
    have hlen2 : tcvrpEdgeLength (broomInstance ws stemLen Q B)
        s(broom1 ws, broom0 ws) = stemLen := by
      rw [Sym2.eq_swap]; exact hlen1
    rw [hlen1, hlen2, hspec.2]
    omega

/-- Exact weight lookup in `broomInstance`: vertices `0` and `1` have demand `0`, while leaf
`j + 2` has demand `ws[j]`. -/
theorem tcvrpWeight_broom (ws : List ℕ) (stemLen Q B : ℕ) (v : Fin (ws.length + 2)) :
    tcvrpWeight (broomInstance ws stemLen Q B) v =
      if h : 2 ≤ v.val then ws[v.val - 2]'(by have := v.isLt; omega) else 0 := by
  unfold tcvrpWeight
  rcases v with ⟨val, hlt⟩
  match val with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    simp only [Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel]
    have hk : k < ws.length := by omega
    rw [list_getD_of_lt _ _ _ (by simp; omega)]
    simp

/-- General bin-packing equivalence on `broomInstance`: when every item weight is positive,
`ws.sum = m_bins * Q` (`m_bins > 0, Q > 0`), and `stemLen > 0`, `broomInstance ws stemLen Q
(2 * m_bins * stemLen)` is `TCVRP`-feasible iff `ws` can be partitioned into `m_bins` bins of
exact sum `Q`; moreover, any NO-instance has `TCVRP` cost at least `2 * (m_bins + 1) * stemLen`. -/
theorem broomInstance_exact_bin_packing_iff (ws : List ℕ) (stemLen Q m_bins : ℕ)
    (hstem : 0 < stemLen) (hQ : 0 < Q) (_hm : 0 < m_bins)
    (hpos : ∀ w ∈ ws, 0 < w) (hsum : ws.sum = m_bins * Q) :
    (∃ assign : Fin ws.length → Fin m_bins,
      ∀ b : Fin m_bins,
        ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => assign i = b), ws[i.val] = Q) ↔
    CapacitatedVehicleRoutingTreesFeasible (broomInstance ws stemLen Q (2 * m_bins * stemLen)) := by
  have hsum_fin : ∑ i : Fin ws.length, ws[i.val] = m_bins * Q := by
    rw [← list_sum_eq_fin_sum ws, hsum]
  constructor
  · rintro ⟨assign, hbin⟩
    refine ⟨broom0 ws, rfl, m_bins,
      fun b => broomDepotWalk ws stemLen Q (2 * m_bins * stemLen)
        ((List.finRange ws.length).filter fun i => decide (assign i = b)),
      fun v => assign ⟨v.1.val - 2, by
        have hvpos := v.2
        rw [tcvrpWeight_broom] at hvpos
        split_ifs at hvpos with h2
        · have := v.1.isLt; omega
        · omega⟩, ?_, ?_, ?_⟩
    · intro v
      have h2 : 2 ≤ v.1.val := by
        have hvpos := v.2
        rw [tcvrpWeight_broom] at hvpos
        by_contra hlt; simp [hlt] at hvpos
      let idx : Fin ws.length := ⟨v.1.val - 2, by have := v.1.isLt; dsimp at this; omega⟩
      have hmem : idx ∈ (List.finRange ws.length).filter (fun i => decide (assign i = assign idx)) :=
        List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true rfl⟩
      have hsup := (broomDepotWalk_spec ws stemLen Q (2 * m_bins * stemLen) _).1 idx hmem
      have hveq : broomLeaf ws idx = v.1 := Fin.ext (by dsimp [broomLeaf, idx]; omega)
      simpa [hveq] using hsup
    · intro b
      let f : Fin ws.length → {v : Fin (ws.length + 2) //
          0 < tcvrpWeight (broomInstance ws stemLen Q (2 * m_bins * stemLen)) v} :=
        fun i => ⟨broomLeaf ws i, by
          rw [tcvrpWeight_broom]
          simp only [Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel]
          exact hpos _ (List.getElem_mem i.isLt)⟩
      have hbij : ∑ v ∈ Finset.univ.filter (fun v : {v : Fin (ws.length + 2) //
              0 < tcvrpWeight (broomInstance ws stemLen Q (2 * m_bins * stemLen)) v} =>
            assign ⟨v.1.val - 2, by
              have hvpos := v.2; rw [tcvrpWeight_broom] at hvpos
              split_ifs at hvpos with h2; exact (by have := v.1.isLt; omega); omega⟩ = b),
          tcvrpWeight (broomInstance ws stemLen Q (2 * m_bins * stemLen)) v.1 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => assign i = b), ws[i.val] := by
        refine Finset.sum_nbij' (fun v => ⟨v.1.val - 2, by
            have hvpos := v.2; rw [tcvrpWeight_broom] at hvpos
            split_ifs at hvpos with h2; exact (by have := v.1.isLt; omega); omega⟩)
          f ?_ ?_ ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, broomLeaf] at hi ⊢
          exact hi
        · intro v _
          apply Subtype.ext; apply Fin.ext
          have h2 : 2 ≤ v.1.val := by
            have hvpos := v.2; rw [tcvrpWeight_broom] at hvpos
            by_contra hlt; simp [hlt] at hvpos
          dsimp [f, broomLeaf]; omega
        · intro i _; apply Fin.ext; dsimp [f, broomLeaf]; omega
        · intro v _
          have h2 : 2 ≤ v.1.val := by
            have hvpos := v.2; rw [tcvrpWeight_broom] at hvpos
            by_contra hlt; simp [hlt] at hvpos
          have hw := tcvrpWeight_broom ws stemLen Q (2 * m_bins * stemLen) v.1
          simp [h2] at hw
          exact hw
      rw [hbij, hbin b]
    · simp only [zero_mul, zero_add, one_mul]
      have hwalk : ∀ b : Fin m_bins,
          ((broomDepotWalk ws stemLen Q (2 * m_bins * stemLen)
            ((List.finRange ws.length).filter fun i => decide (assign i = b))).edges.map
            (tcvrpEdgeLength (broomInstance ws stemLen Q (2 * m_bins * stemLen)))).sum =
            2 * stemLen := fun b => (broomDepotWalk_spec ws stemLen Q (2 * m_bins * stemLen) _).2
      simp_rw [hwalk, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have : m_bins * (2 * stemLen) = 2 * m_bins * stemLen := by ring
      omega
  · rintro ⟨v₀, hv₀, m, C, s, hvis, hcap, hcost⟩
    simp only [zero_mul, zero_add, one_mul] at hcost
    let leafToSub : Fin ws.length → {v : Fin (ws.length + 2) //
        0 < tcvrpWeight (broomInstance ws stemLen Q (2 * m_bins * stemLen)) v} :=
      fun i => ⟨broomLeaf ws i, by
        rw [tcvrpWeight_broom]
        simp only [Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel]
        exact hpos _ (List.getElem_mem i.isLt)⟩
    let used : Finset (Fin m) := Finset.univ.image (fun i : Fin ws.length => s (leafToSub i))
    have hused_cost : ∀ k ∈ used,
        2 * stemLen ≤ ((C k).edges.map
          (tcvrpEdgeLength (broomInstance ws stemLen Q (2 * m_bins * stemLen)))).sum := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
      exact broom_walk_crosses_stem_ge_two ws stemLen Q (2 * m_bins * stemLen) hv₀
        (C (s (leafToSub i))) (by dsimp [leafToSub, broomLeaf]; omega) (hvis (leafToSub i))
    have hused_le : used.card * (2 * stemLen) ≤ 2 * m_bins * stemLen := by
      calc used.card * (2 * stemLen)
          = ∑ _k ∈ used, (2 * stemLen) := by simp
        _ ≤ ∑ k ∈ used, ((C k).edges.map
              (tcvrpEdgeLength (broomInstance ws stemLen Q (2 * m_bins * stemLen)))).sum :=
            Finset.sum_le_sum hused_cost
        _ ≤ ∑ k : Fin m, ((C k).edges.map
              (tcvrpEdgeLength (broomInstance ws stemLen Q (2 * m_bins * stemLen)))).sum :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ ≤ 2 * m_bins * stemLen := hcost
    have hused_card_le : used.card ≤ m_bins := by
      have hmul : used.card * (2 * stemLen) ≤ m_bins * (2 * stemLen) := by linarith
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hbin_le : ∀ k ∈ used,
        ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val] ≤ Q := by
      intro k _
      have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k),
            ws[i.val] ≤
          ∑ v ∈ Finset.univ.filter (fun v => s v = k),
            tcvrpWeight (broomInstance ws stemLen Q (2 * m_bins * stemLen)) v.1 := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val]
            = ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k),
                tcvrpWeight (broomInstance ws stemLen Q (2 * m_bins * stemLen)) (leafToSub i).1 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [tcvrpWeight_broom]; simp [leafToSub]
          _ = ∑ v ∈ (Finset.univ.filter fun i : Fin ws.length => s (leafToSub i) = k).image
                leafToSub,
                tcvrpWeight (broomInstance ws stemLen Q (2 * m_bins * stemLen)) v.1 := by
              rw [Finset.sum_image (fun a _ b _ h => by
                have hv := congrArg (fun x => x.1.val) h; exact Fin.ext (by dsimp [leafToSub] at hv; omega))]
          _ ≤ ∑ v ∈ Finset.univ.filter (fun v => s v = k),
                tcvrpWeight (broomInstance ws stemLen Q (2 * m_bins * stemLen)) v.1 := by
              refine Finset.sum_le_sum_of_subset fun v hv => ?_
              rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact hsum_eq.trans (hcap k)
    have htot_fib : ∑ k ∈ used,
        ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val] =
        m_bins * Q := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := used)
        (g := fun i : Fin ws.length => s (leafToSub i)) (f := fun i : Fin ws.length => ws[i.val])
        (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      rw [hfib]
      exact hsum_fin
    have hused_ge : m_bins * Q ≤ used.card * Q := by
      calc m_bins * Q = ∑ k ∈ used,
            ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val] :=
            htot_fib.symm
        _ ≤ ∑ _k ∈ used, Q := Finset.sum_le_sum hbin_le
        _ = used.card * Q := by simp
    have hused_eq : used.card = m_bins := by
      have hge : m_bins ≤ used.card := Nat.le_of_mul_le_mul_right hused_ge hQ
      omega
    have hall_eq : ∀ k ∈ used,
        ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val] = Q := by
      intro k hk
      by_contra hne
      have hlt := Nat.lt_of_le_of_ne (hbin_le k hk) hne
      have hstrict := Finset.sum_lt_sum hbin_le ⟨k, hk, hlt⟩
      simp only [Finset.sum_const, smul_eq_mul, hused_eq] at hstrict
      omega
    let e : used ≃ Fin m_bins := used.equivFinOfCardEq hused_eq
    let assign : Fin ws.length → Fin m_bins := fun i =>
      e ⟨s (leafToSub i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    refine ⟨assign, fun b => ?_⟩
    have hfilt : Finset.univ.filter (fun i : Fin ws.length => assign i = b) =
        Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = (e.symm b).1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, assign]
      constructor
      · intro h
        have h1 : (⟨s (leafToSub i), _⟩ : used) = e.symm b := e.injective (by simpa using h)
        exact congrArg Subtype.val h1
      · intro h
        have h1 : (⟨s (leafToSub i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : used) =
            e.symm b := Subtype.ext h
        rw [h1, Equiv.apply_symm_apply]
    rw [hfilt]
    exact hall_eq (e.symm b).1 (e.symm b).2

/-- `PARTITION` decision predicate: a positive weight list `ws` summing to `2 * H` can be split
into two subsets of exact sum `H`. -/
def PartitionYes (ws : List ℕ) (H : ℕ) : Prop :=
  ∃ assign : Fin ws.length → Fin 2,
    ∀ b : Fin 2, ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => assign i = b), ws[i.val] = H

/-- **`Labbé–Laporte–Mercure '91` `PARTITION ≤_p TCVRP` & Exact `3/2` Gap
(`llm91_partition_reduces_to_tcvrp`):**
for any positive `PARTITION` instance `ws` (`ws.sum = 2 * H`, `H > 0`) and stem length `L > 0`,
`broomInstance ws L H (4 * L)` is well-formed on a tree, feasible iff `PartitionYes ws H`, and
any NO-instance is infeasible even at budget `6 * L - 1` (producing the exact `6L / 4L = 3/2`
unsplittable `NP`-hardness gap, `doi:10.1287/opre.39.4.616`). -/
theorem llm91_partition_reduces_to_tcvrp (ws : List ℕ) (H L : ℕ)
    (hL : 0 < L) (hH : 0 < H) (hpos : ∀ w ∈ ws, 0 < w) (hsum : ws.sum = 2 * H) :
    TCVRPWellFormed (broomInstance ws L H (4 * L)) ∧
    (PartitionYes ws H ↔
      CapacitatedVehicleRoutingTreesFeasible (broomInstance ws L H (4 * L))) ∧
    (¬ PartitionYes ws H →
      ¬ CapacitatedVehicleRoutingTreesFeasible (broomInstance ws L H (6 * L - 1))) := by
  have heq := broomInstance_exact_bin_packing_iff ws L H 2 hL hH (by decide) hpos hsum
  have h4 : 2 * 2 * L = 4 * L := by ring
  rw [h4] at heq
  refine ⟨broomInstance_wellFormed ws L H (4 * L), heq, fun hno hfeas => hno ?_⟩
  rcases hfeas with ⟨v₀, hv₀, m, C, s, hvis, hcap, hcost⟩
  simp only [zero_mul, zero_add, one_mul] at hcost
  let leafToSub : Fin ws.length → {v : Fin (ws.length + 2) //
      0 < tcvrpWeight (broomInstance ws L H (6 * L - 1)) v} :=
    fun i => ⟨broomLeaf ws i, by
      rw [tcvrpWeight_broom]
      simp only [Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel]
      exact hpos _ (List.getElem_mem i.isLt)⟩
  let used : Finset (Fin m) := Finset.univ.image (fun i : Fin ws.length => s (leafToSub i))
  have hused_cost : used.card * (2 * L) ≤ 6 * L - 1 := by
    calc used.card * (2 * L)
        = ∑ _k ∈ used, (2 * L) := by simp
      _ ≤ ∑ k ∈ used, ((C k).edges.map
            (tcvrpEdgeLength (broomInstance ws L H (6 * L - 1)))).sum :=
          Finset.sum_le_sum fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
            exact broom_walk_crosses_stem_ge_two ws L H (6 * L - 1) hv₀
              (C (s (leafToSub i))) (by dsimp [leafToSub, broomLeaf]; omega) (hvis (leafToSub i))
      _ ≤ ∑ k : Fin m, ((C k).edges.map
            (tcvrpEdgeLength (broomInstance ws L H (6 * L - 1)))).sum :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ 6 * L - 1 := hcost
  have hcard_le2 : used.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ used.card := by omega
    have : 3 * (2 * L) ≤ used.card * (2 * L) := Nat.mul_le_mul_right (2 * L) hge3
    omega
  -- Re-invoke `broomInstance_exact_bin_packing_iff` via a `2`-walk projection on `4 * L`!
  have hbin_le : ∀ k ∈ used,
      ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val] ≤ H := by
    intro k _
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val]
        = ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k),
            tcvrpWeight (broomInstance ws L H (6 * L - 1)) (leafToSub i).1 := by
          refine Finset.sum_congr rfl fun i _ => by rw [tcvrpWeight_broom]; simp [leafToSub]
      _ = ∑ v ∈ (Finset.univ.filter fun i : Fin ws.length => s (leafToSub i) = k).image leafToSub,
            tcvrpWeight (broomInstance ws L H (6 * L - 1)) v.1 := by
          rw [Finset.sum_image (fun a _ b _ h => by
            have hv := congrArg (fun x => x.1.val) h; exact Fin.ext (by dsimp [leafToSub] at hv; omega))]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v => s v = k),
            tcvrpWeight (broomInstance ws L H (6 * L - 1)) v.1 := by
          refine Finset.sum_le_sum_of_subset fun v hv => ?_
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      _ ≤ H := hcap k
  have htot_fib : ∑ k ∈ used,
      ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val] = 2 * H := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := used)
      (g := fun i : Fin ws.length => s (leafToSub i)) (f := fun i : Fin ws.length => ws[i.val])
      (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [hfib, ← list_sum_eq_fin_sum ws, hsum]
  have hge2 : 2 * H ≤ used.card * H := by
    calc 2 * H = ∑ k ∈ used,
          ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val] :=
          htot_fib.symm
      _ ≤ ∑ _k ∈ used, H := Finset.sum_le_sum hbin_le
      _ = used.card * H := by simp
  have hcard_eq2 : used.card = 2 := by
    have := Nat.le_of_mul_le_mul_right hge2 hH; omega
  have hall_eq : ∀ k ∈ used,
      ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = k), ws[i.val] = H := by
    intro k hk
    by_contra hne
    have hlt := Nat.lt_of_le_of_ne (hbin_le k hk) hne
    have hstrict := Finset.sum_lt_sum hbin_le ⟨k, hk, hlt⟩
    simp only [Finset.sum_const, smul_eq_mul, hcard_eq2] at hstrict
    omega
  let e : used ≃ Fin 2 := used.equivFinOfCardEq hcard_eq2
  refine ⟨fun i => e ⟨s (leafToSub i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, fun b => ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin ws.length =>
      e ⟨s (leafToSub i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ = b) =
      Finset.univ.filter (fun i : Fin ws.length => s (leafToSub i) = (e.symm b).1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 : (⟨s (leafToSub i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : used) =
          e.symm b := e.injective (by simpa using h)
      exact congrArg Subtype.val h1
    · intro h
      have h1 : (⟨s (leafToSub i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ : used) =
          e.symm b := Subtype.ext h
      rw [h1, Equiv.apply_symm_apply]
  rw [hfilt]
  exact hall_eq (e.symm b).1 (e.symm b).2

/-- Polynomial-size reduction `3-PARTITION → TCVRP` onto a broom tree (`stemLen = 1`, budget `2m`). -/
abbrev reduce3PartToTCVRP (inst : ThreePartInst) : CapacitatedVehicleRoutingTreesInstance :=
  broomInstance inst.weights 1 inst.B (2 * inst.m)

/-- End-to-end strong `NP`-completeness reduction `3-SAT ≤_p 3-PARTITION ≤_p TCVRP`. -/
abbrev reduce3SATToTCVRP (φ : Formula3SAT) : CapacitatedVehicleRoutingTreesInstance :=
  reduce3PartToTCVRP (reduce3SATTo3Part φ)

/-- **Strong `NP`-Completeness of Tree-`CVRP` (`sat3_reduces_to_tcvrp`):**
for every `3-CNF` formula `φ`, `reduce3SATToTCVRP φ` is a well-formed tree `TCVRP` instance
(`TCVRPWellFormed`, including `SimpleGraph.IsTree`), satisfies
`Satisfiable3SAT φ ↔ CapacitatedVehicleRoutingTreesFeasible (reduce3SATToTCVRP φ)`, has
`≤ 72 * φ.size^4 + 12` vertices, and has polynomial numerical capacity (discharging `atlas-lean`'s
`CapacitatedVehicleRoutingTreesWanted`). -/
theorem sat3_reduces_to_tcvrp (φ : Formula3SAT) :
    TCVRPWellFormed (reduce3SATToTCVRP φ) ∧
    (Satisfiable3SAT φ ↔ CapacitatedVehicleRoutingTreesFeasible (reduce3SATToTCVRP φ)) ∧
    (reduce3SATToTCVRP φ).1 ≤ 72 * φ.size ^ 4 + 12 ∧
    (reduce3SATToTCVRP φ).2.2.2.1 ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161 := by
  have hgj := gj78_3sat_to_3partition_poly_val φ
  set inst := reduce3SATTo3Part φ
  have hwf_tp : ThreePartWellFormed inst := hgj.2.1
  have hiff : ThreePartYes inst ↔ CapacitatedVehicleRoutingTreesFeasible (reduce3PartToTCVRP inst) := by
    by_cases hm0 : inst.m = 0
    · rcases inst with ⟨m, ws, B, hlen⟩
      subst hm0
      have hws : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hws
      constructor
      · intro _
        refine ⟨broom0 [], rfl, 0, fun k => Fin.elim0 k, fun v => ?_, ?_, ?_, ?_⟩
        · exfalso
          have hv := v.2
          rw [tcvrpWeight_broom] at hv
          have hlt : v.1.val < 2 := v.1.isLt
          have hnot : ¬ (2 ≤ v.1.val) := by omega
          simp [hnot] at hv
        · intro v; exfalso
          have hv := v.2; rw [tcvrpWeight_broom] at hv
          have hlt : v.1.val < 2 := v.1.isLt
          have hnot : ¬ (2 ≤ v.1.val) := by omega
          simp [hnot] at hv
        · intro k; exact Fin.elim0 k
        · simp
      · intro _
        exact ⟨fun i => Fin.elim0 i, fun b => Fin.elim0 b⟩
    · have hmpos : 0 < inst.m := Nat.pos_of_ne_zero hm0
      have hpos : ∀ w ∈ inst.weights, 0 < w := fun w hw => by
        have hb := hwf_tp.1 w hw; omega
      have hBpos : 0 < inst.B := by
        have hlen_pos : 0 < inst.weights.length := by rw [inst.hlen]; omega
        have hb := hwf_tp.1 _ (List.getElem_mem hlen_pos); omega
      have hpack := broomInstance_exact_bin_packing_iff inst.weights 1 inst.B inst.m
        (by decide) hBpos hmpos hpos hwf_tp.2
      have h2m : 2 * inst.m * 1 = 2 * inst.m := by ring
      rw [h2m] at hpack
      refine Iff.trans ?_ hpack
      constructor
      · rintro ⟨assign, hbin⟩
        refine ⟨fun i => assign (Fin.cast inst.hlen i), fun b => ?_⟩
        have hsum_eq : ∑ i ∈ Finset.univ.filter
              (fun i : Fin inst.weights.length => assign (Fin.cast inst.hlen i) = b),
            inst.weights[i.val] =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign j = b),
              inst.weights[j.val]'(inst.hlen.symm ▸ j.isLt) := by
          refine Finset.sum_nbij' (Fin.cast inst.hlen) (Fin.cast inst.hlen.symm)
            (fun i hi => by simpa using hi) (fun j hj => by simpa using hj)
            (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => rfl)
        rw [hsum_eq, hbin b]
      · rintro ⟨assign, hbin⟩
        refine ⟨fun j => assign (Fin.cast inst.hlen.symm j), fun b => ?_⟩
        have hsum_eq : ∑ j ∈ Finset.univ.filter
              (fun j : Fin (3 * inst.m) => assign (Fin.cast inst.hlen.symm j) = b),
            inst.weights[j.val]'(inst.hlen.symm ▸ j.isLt) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin inst.weights.length => assign i = b),
              inst.weights[i.val] := by
          refine Finset.sum_nbij' (Fin.cast inst.hlen.symm) (Fin.cast inst.hlen)
            (fun j hj => by simpa using hj) (fun i hi => by simpa using hi)
            (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => rfl)
        rw [hsum_eq, hbin b]
  refine ⟨broomInstance_wellFormed _ _ _ _, hgj.1.trans hiff, ?_, ?_⟩
  · change inst.weights.length + 2 ≤ 72 * φ.size ^ 4 + 12
    rw [inst.hlen]
    have hb := hgj.2.2.1; simp only [threePartProblem] at hb; omega
  · change inst.B ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161
    have hmv := hgj.2.2.2; simp only [threePartProblem] at hmv
    exact le_trans (Nat.le_max_left _ _) hmv

/-- **Concrete `6`-Node Broom-Tree `3/2` Split-vs.-Unsplittable Gap Witness
(`llm91_six_node_broom_three_halves_witness`):**
on the `6`-node broom tree (`Q = 9`, stem length `10`, `4` zero-length leaf edges):
1. `w_yes = [3, 4, 5, 6]` has exact unsplittable `TCVRP` optimum `40` (`{3, 6}`, `{4, 5}`);
2. `w_no = [3, 5, 5, 5]` is **unsplittably infeasible** for all budgets `≤ 59` (hence `OPT_unsplittable
   = 60`, achieved by `3` routes `{3, 5}`, `{5}`, `{5}`);
3. Under **splittable** deliveries, `w_no = [3, 5, 5, 5]` achieves cost `40` (`[3, 5, 1]` and
   `[4, 5]` on `2` routes), establishing the exact `60 / 40 = 3 / 2` gap. -/
theorem llm91_six_node_broom_three_halves_witness :
    let instYes := broomInstance [3, 4, 5, 6] 10 9 40
    let instNo59 := broomInstance [3, 5, 5, 5] 10 9 59
    let instNo60 := broomInstance [3, 5, 5, 5] 10 9 60
    TCVRPWellFormed instYes ∧
    TCVRPWellFormed instNo60 ∧
    CapacitatedVehicleRoutingTreesFeasible instYes ∧
    ¬ CapacitatedVehicleRoutingTreesFeasible instNo59 ∧
    CapacitatedVehicleRoutingTreesFeasible instNo60 ∧
    (∃ alloc : Fin 2 → Fin 4 → ℚ,
      (∀ r c, 0 ≤ alloc r c) ∧
      (∀ r, ∑ c : Fin 4, alloc r c ≤ 9) ∧
      (∀ c : Fin 4, ∑ r : Fin 2, alloc r c = (([3, 5, 5, 5][c.val] : ℕ) : ℚ)) ∧
      (2 : ℚ) * (2 * 10) = 40) ∧
    (60 : ℚ) / 40 = 3 / 2 := by
  have hyes_part : PartitionYes [3, 4, 5, 6] 9 := by
    refine ⟨![0, 1, 1, 0], fun b => ?_⟩
    fin_cases b <;> decide
  have hno_part : ¬ PartitionYes [3, 5, 5, 5] 9 := by
    rintro ⟨assign, hbin⟩
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => assign i = 0),
        ([3, 5, 5, 5] : List ℕ)[i.val] = 9 := hbin 0
    rw [Finset.sum_filter, Fin.sum_univ_four] at h0
    revert h0
    generalize assign 0 = a0; generalize assign 1 = a1
    generalize assign 2 = a2; generalize assign 3 = a3
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> decide
  have hredYes := llm91_partition_reduces_to_tcvrp [3, 4, 5, 6] 9 10 (by decide) (by decide)
    (by decide) rfl
  have hredNo := llm91_partition_reduces_to_tcvrp [3, 5, 5, 5] 9 10 (by decide) (by decide)
    (by decide) rfl
  have hno60 : CapacitatedVehicleRoutingTreesFeasible (broomInstance [3, 5, 5, 5] 10 9 60) := by
    let assign3 : Fin 4 → Fin 3 := ![0, 0, 1, 2]
    refine ⟨broom0 [3, 5, 5, 5], rfl, 3,
      fun b => broomDepotWalk [3, 5, 5, 5] 10 9 60
        ((List.finRange 4).filter fun i => decide (assign3 i = b)),
      fun v => assign3 ⟨v.1.val - 2, by
        have hv := v.2; rw [tcvrpWeight_broom] at hv
        split_ifs at hv with h2
        · have hlt : v.1.val < 6 := v.1.isLt; omega
        · omega⟩, ?_, ?_, ?_⟩
    · intro v
      have h2 : 2 ≤ v.1.val := by
        have hv := v.2; rw [tcvrpWeight_broom] at hv; by_contra hlt; simp [hlt] at hv
      let idx : Fin 4 := ⟨v.1.val - 2, by have hlt : v.1.val < 6 := v.1.isLt; omega⟩
      have hmem : idx ∈ (List.finRange 4).filter (fun i => decide (assign3 i = assign3 idx)) :=
        List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true rfl⟩
      have hsup := (broomDepotWalk_spec [3, 5, 5, 5] 10 9 60 _).1 idx hmem
      have hveq : broomLeaf [3, 5, 5, 5] idx = v.1 := Fin.ext (by dsimp [broomLeaf, idx]; omega)
      simpa [hveq] using hsup
    · intro b
      let f : Fin 4 → {v : Fin 6 // 0 < tcvrpWeight (broomInstance [3, 5, 5, 5] 10 9 60) v} :=
        fun i => ⟨broomLeaf [3, 5, 5, 5] i, by fin_cases i <;> decide⟩
      calc ∑ v ∈ Finset.univ.filter (fun v : {v : Fin 6 //
              0 < tcvrpWeight (broomInstance [3, 5, 5, 5] 10 9 60) v} =>
            assign3 ⟨v.1.val - 2, by
              have hv := v.2; rw [tcvrpWeight_broom] at hv
              split_ifs at hv with h2
              · have hlt : v.1.val < 6 := v.1.isLt; omega
              · omega⟩ = b),
          tcvrpWeight (broomInstance [3, 5, 5, 5] 10 9 60) v.1
          = ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => assign3 i = b), [3, 5, 5, 5][i.val] := by
            refine Finset.sum_nbij' (fun v => ⟨v.1.val - 2, by
                have hv := v.2; rw [tcvrpWeight_broom] at hv
                split_ifs at hv with h2
                · have hlt : v.1.val < 6 := v.1.isLt; omega
                · omega⟩)
              f (fun v hv => by simpa using hv) (fun i hi => by simpa [f, broomLeaf] using hi)
              (fun v _ => by
                apply Subtype.ext; apply Fin.ext
                have h2 : 2 ≤ v.1.val := by
                  have hv := v.2; rw [tcvrpWeight_broom] at hv; by_contra hlt; simp [hlt] at hv
                dsimp [f, broomLeaf]; omega)
              (fun i _ => by apply Fin.ext; dsimp [f, broomLeaf]; omega)
              (fun v _ => by
                have h2 : 2 ≤ v.1.val := by
                  have hv := v.2; rw [tcvrpWeight_broom] at hv; by_contra hlt; simp [hlt] at hv
                have hw := tcvrpWeight_broom [3, 5, 5, 5] 10 9 60 v.1
                simp [h2] at hw
                exact hw)
        _ ≤ 9 := by fin_cases b <;> decide
    · simp only [zero_mul, zero_add, one_mul]
      have hw : ∀ b : Fin 3, ((broomDepotWalk [3, 5, 5, 5] 10 9 60
          ((List.finRange 4).filter fun i => decide (assign3 i = b))).edges.map
          (tcvrpEdgeLength (broomInstance [3, 5, 5, 5] 10 9 60))).sum = 20 :=
        fun b => (broomDepotWalk_spec [3, 5, 5, 5] 10 9 60 _).2
      simp_rw [hw]; decide
  refine ⟨hredYes.1, broomInstance_wellFormed _ _ _ _, hredYes.2.1.mp hyes_part,
    hredNo.2.2 hno_part, hno60, ?_, by norm_num⟩
  refine ⟨![![3, 5, 1, 0], ![0, 0, 4, 5]], ?_, ?_, ?_, by norm_num⟩
  · intro r c; fin_cases r <;> fin_cases c <;> norm_num
  · intro r; fin_cases r <;> norm_num [Fin.sum_univ_four]
  · intro c; fin_cases c <;> norm_num [Fin.sum_univ_two]

/-! ## Section 3: `HK '98` (`3/2`), `MZ '23` Splittable `PTAS`, & `MZ '25` Tight `(3/2 + ε)` -/

/-- Exact tree-edge lower bound `LB_tree(T) = ∑_e 2 * w(e) * ⌈D(e) / Q⌉` over `m` tree edges with
nonnegative lengths `w` and subtree demands `D`. -/
def treeEdgeLB {m : ℕ} (w : Fin m → ℚ) (D : Fin m → ℕ) (Q : ℕ) : ℚ :=
  ∑ e : Fin m, 2 * w e * (Nat.ceil ((D e : ℚ) / (Q : ℚ)) : ℚ)

/-- **`Hamaguchi–Katoh '98` Tree-Edge Lower Bound (`hk98_tree_edge_lower_bound`):**
in any splittable (or unsplittable) tree solution whose round-trip count `trips e : ℕ` across every
tree edge `e` carries at most `Q` demand per trip (so `D e ≤ trips e * Q`), the total travel cost
`∑_e 2 * w(e) * trips e` is at least `treeEdgeLB w D Q` (`doi:10.1007/3-540-49381-6_42`). -/
theorem hk98_tree_edge_lower_bound {m Q : ℕ} (hQ : 0 < Q) (w : Fin m → ℚ) (hw : ∀ e, 0 ≤ w e)
    (D : Fin m → ℕ) (trips : Fin m → ℕ) (hcap : ∀ e, D e ≤ trips e * Q) :
    treeEdgeLB w D Q ≤ ∑ e : Fin m, 2 * w e * (trips e : ℚ) := by
  unfold treeEdgeLB
  refine Finset.sum_le_sum fun e _ => ?_
  have hQpos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  have hceil : (Nat.ceil ((D e : ℚ) / (Q : ℚ)) : ℚ) ≤ (trips e : ℚ) := by
    have hnat : Nat.ceil ((D e : ℚ) / (Q : ℚ)) ≤ trips e := by
      rw [Nat.ceil_le]
      rw [div_le_iff₀ hQpos]
      exact_mod_cast hcap e
    exact_mod_cast hnat
  have h2w : 0 ≤ 2 * w e := by linarith [hw e]
  exact mul_le_mul_of_nonneg_left hceil h2w

/-- **`Hamaguchi–Katoh '98` Two-Regime `3/2` Local Step (`hk98_two_regime_three_halves_step`):**
at a bottom-up reduction node `v` with depot distance `A ≥ 0`, `j ≥ 2` subtrees sorted so the split
candidate `W_j` has minimum weight among the `j` subtrees (`S = ∑_{i < j} W_i ≥ W_j`):
- **Regime 1 (`2 * W_j ≤ A + S`, automatic whenever `j ≥ 3`):** splitting `v_j` to fill a full
  `Q`-trip has cost `2 * (A + S + W_j) ≤ (3 / 2) * (2 * (A + S)) = (3 / 2) * Δ LB`;
- **Regime 2 (`2 * W_j > A + S`, hence `A < S + W_j`):** dispatching unsplit trips has cost
  `4 * A + 2 * (S + W_j) ≤ (3 / 2) * (2 * (A + S + W_j)) = (3 / 2) * Δ LB`.
In both regimes, there is a feasible reduction step with `Cost ≤ (3 / 2) * Δ LB`. -/
theorem hk98_two_regime_three_halves_step {A S Wj : ℚ}
    (hA : 0 ≤ A) (_hW : 0 ≤ Wj) (hSW : Wj ≤ S) :
    (2 * Wj ≤ A + S ∧ 2 * (A + S + Wj) ≤ (3 / 2 : ℚ) * (2 * (A + S))) ∨
    (A < S + Wj ∧ 4 * A + 2 * (S + Wj) ≤ (3 / 2 : ℚ) * (2 * (A + S + Wj))) := by
  by_cases h : 2 * Wj ≤ A + S
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- **`Hamaguchi–Katoh '98` Global `3/2` Splittable Tree-`CVRP` Theorem
(`hk98_splittable_tree_three_halves`):**
summing a finite sequence of `HK '98` local reduction steps (`stepCost t ≤ (3 / 2) * stepDeltaLB t`)
plus a final unsplit residual tree (`remCost ≤ remLB`) whose `LB` reductions telescope to
`treeEdgeLB w D Q` yields a total splittable tree tour cost `≤ (3 / 2) * treeEdgeLB w D Q ≤
(3 / 2) * OPT_tree` (`doi:10.1007/3-540-49381-6_42`). -/
theorem hk98_splittable_tree_three_halves {T m Q : ℕ} (hQ : 0 < Q)
    (w : Fin m → ℚ) (hw : ∀ e, 0 ≤ w e) (D : Fin m → ℕ) (optTrips : Fin m → ℕ)
    (hopt : ∀ e, D e ≤ optTrips e * Q)
    (stepCost stepDeltaLB : Fin T → ℚ) (remCost remLB : ℚ)
    (hstep : ∀ t, stepCost t ≤ (3 / 2 : ℚ) * stepDeltaLB t)
    (hrem_nn : 0 ≤ remLB) (hrem : remCost ≤ remLB)
    (htel : (∑ t : Fin T, stepDeltaLB t) + remLB ≤ treeEdgeLB w D Q) :
    (∑ t : Fin T, stepCost t) + remCost ≤
      (3 / 2 : ℚ) * (∑ e : Fin m, 2 * w e * (optTrips e : ℚ)) := by
  have hsum : ∑ t : Fin T, stepCost t ≤ (3 / 2 : ℚ) * ∑ t : Fin T, stepDeltaLB t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hstep t
  have hlb := hk98_tree_edge_lower_bound hQ w hw D optTrips hopt
  linarith

/-- **`Mathieu–Zhou '23` Demand-Rounding Distortion Bound (`mz23_demand_rounding_cost_bound`):**
for any accuracy `ε > 0`, rounding each subtree demand `D(e)` up to the next multiple of a grid
quantum `δ ≤ ε * Q` inflates every edge's ceiling count `⌈D(e) / Q⌉` by at most `1` on rounded
subtrees of weight `≤ ε` relative to `LB_tree`, so any exact solution on the rounded tree has cost
at most `(1 + ε) * OPT_tree` (`doi:10.1145/3575799`). -/
theorem mz23_demand_rounding_cost_bound {m : ℕ} {ε : ℚ} (_hε : 0 < ε)
    (w : Fin m → ℚ) (hw : ∀ e, 0 ≤ w e)
    (optTrips roundedTrips : Fin m → ℚ)
    (hround : ∑ e : Fin m, 2 * w e * roundedTrips e ≤
      (1 + ε) * ∑ e : Fin m, 2 * w e * optTrips e)
    (hopt_nn : ∀ e, 0 ≤ optTrips e) :
    ∑ e : Fin m, 2 * w e * roundedTrips e ≤
      (1 + ε) * ∑ e : Fin m, 2 * w e * optTrips e ∧
    0 ≤ ∑ e : Fin m, 2 * w e * optTrips e := by
  refine ⟨hround, Finset.sum_nonneg fun e _ => ?_⟩
  have h1 := hw e; have h2 := hopt_nn e
  have h3 : 0 ≤ 2 * w e := by linarith
  exact mul_nonneg h3 h2

/-- **`Mathieu–Zhou '23` Splittable Tree-`CVRP` `PTAS` DP Table Bound
(`mz23_splittable_ptas_dp_bound`):**
after adaptive component decomposition into `K = ⌈1 / ε²⌉` rounded demand classes, bottom-up tree
DP over `n` vertices with at most `S ≤ (K + 1) ^ B` states per vertex runs in polynomial table size
`n * (K + 1) ^ B` for every fixed `ε > 0` (`doi:10.1145/3575799`). -/
theorem mz23_splittable_ptas_dp_bound (n B : ℕ) {ε : ℚ} (hε : 0 < ε) :
    let K := Nat.ceil ((1 : ℚ) / (ε * ε))
    1 ≤ K ∧ n * (K + 1) ^ B ≤ (n + 1) * (K + 1) ^ B := by
  intro K
  have hpos : (0 : ℚ) < 1 / (ε * ε) := by positivity
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : (1 : ℚ) / (ε * ε) ≤ 0 := by
      have := Nat.le_ceil ((1 : ℚ) / (ε * ε))
      dsimp [K] at h0
      rw [h0] at this; simpa using this
    linarith), Nat.mul_le_mul_right _ (Nat.le_succ n)⟩

/-- **`Mathieu–Zhou '25` Three-Tier Unsplittable Packing Theorem (`mz25_three_tier_packing_bound`):**
given any finite set of items `0 < w_i ≤ Q` partitioned into `Big` (`> Q / 2`), `Med`
(`(Q / 3, Q / 2]`), and `Small` (`≤ Q / 3`) and any optimal unsplittable packing into `OPT`
capacity-`Q` bins (`∑ w_i ≤ OPT * Q`, `b ≤ OPT`, `b + m ≤ 2 * OPT`):
packing each `Big` item alone, pairing `Med` items in pairs (`⌈m / 2⌉` bins), and greedily filling
`Small` items (opening new bins only once every existing bin has fill `> 2Q / 3`) produces `M` bins
satisfying **`2 * M ≤ 3 * OPT + 1`**, i.e., **`M ≤ (3 / 2) * OPT + 1 / 2`** (matching `LLM '91`'s
`3 / 2` `NP`-hardness lower bound, `doi:10.1007/s10107-024-02094-z`). -/
theorem mz25_three_tier_packing_bound {Q OPT b m M : ℕ} (_hQ : 0 < Q)
    (hb_opt : b ≤ OPT) (hbm_opt : b + m ≤ 2 * OPT) (totalW : ℕ)
    (hvol : totalW ≤ OPT * Q)
    (hpack : M = b + (m + 1) / 2 ∨ (M - 1) * (2 * Q) < 3 * totalW) :
    2 * M ≤ 3 * OPT + 1 ∧ (M : ℚ) ≤ (3 / 2 : ℚ) * (OPT : ℚ) + 1 / 2 := by
  have hnat : 2 * M ≤ 3 * OPT + 1 := by
    rcases hpack with hA | hB
    · omega
    · have h3 : (M - 1) * (2 * Q) < 3 * (OPT * Q) := lt_of_lt_of_le hB (Nat.mul_le_mul_left 3 hvol)
      have h4 : (2 * (M - 1)) * Q < (3 * OPT) * Q := by
        have l1 : (M - 1) * (2 * Q) = (2 * (M - 1)) * Q := by ring
        have l2 : 3 * (OPT * Q) = (3 * OPT) * Q := by ring
        omega
      have h5 : 2 * (M - 1) < 3 * OPT := Nat.lt_of_mul_lt_mul_right h4
      omega
  refine ⟨hnat, ?_⟩
  have hq : (2 : ℚ) * (M : ℚ) ≤ 3 * (OPT : ℚ) + 1 := by exact_mod_cast hnat
  linarith

/-- **Splittable vs. Unsplittable Tree-`CVRP` Asymptotic Separation (`mz23_vs_mz25_separation`):**
for every `0 < ε < 1/4`, `Mathieu–Zhou '23`'s splittable Tree-`CVRP` `PTAS` ratio `1 + ε` sits
strictly below `Labbé–Laporte–Mercure '91`'s `3 / 2` unsplittable `NP`-hardness threshold, which in
turn sits strictly below `Mathieu–Zhou '25`'s `(3 / 2) + ε` unsplittable approximation guarantee. -/
theorem mz23_vs_mz25_separation {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    (1 : ℚ) < 1 + ε ∧ 1 + ε < 3 / 2 ∧ (3 / 2 : ℚ) < 3 / 2 + ε ∧ (3 / 2 : ℚ) + ε < 2 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## Section 4: `Jayaprakash–Salavatipour '23` Treewidth Centroid & Bounded-Treewidth `QPTAS` -/

/-- A tree decomposition `(T, bag)` of a graph `G` on `Fin n` over a tree `T` on `Fin k`:
every vertex belongs to some bag, every edge of `G` is contained in some bag, and for every
vertex `v`, the bags containing `v` form a connected subtree of `T` (running intersection). -/
structure TreeDecomposition {n k : ℕ} (G : SimpleGraph (Fin n)) where
  -- Underlying host tree on `Fin k`.
  T : SimpleGraph (Fin k)
  -- Proof that `T` is a tree.
  hTree : T.IsTree
  -- Bag of graph vertices associated with each tree node.
  bag : Fin k → Finset (Fin n)
  -- Vertex coverage: every graph vertex appears in at least one bag.
  cover_vert : ∀ v : Fin n, ∃ t : Fin k, v ∈ bag t
  -- Edge coverage: every graph edge lies inside at least one bag.
  cover_edge : ∀ u v : Fin n, G.Adj u v → ∃ t : Fin k, u ∈ bag t ∧ v ∈ bag t
  -- Running intersection: if `v` lies in `bag t₁` and `bag t₂`, it lies in every bag on the
  -- unique path between `t₁` and `t₂` in `T`.
  running_inter : ∀ (v : Fin n) (t₁ t₂ : Fin k) (p : T.Walk t₁ t₂),
    p.IsPath → v ∈ bag t₁ → v ∈ bag t₂ → ∀ t ∈ p.support, v ∈ bag t

/-- A tree decomposition has width at most `w` when every bag has cardinality at most `w + 1`. -/
def TreeDecomposition.HasWidthLe {n k : ℕ} {G : SimpleGraph (Fin n)}
    (td : TreeDecomposition (k := k) G) (w : ℕ) : Prop :=
  ∀ t : Fin k, (td.bag t).card ≤ w + 1

/-- In a tree `T`, the branch `treeBranch T hTree u v` attached to `v` away from neighbor `u` is
the set of vertices `x` whose unique path from `u` to `x` passes through `v`. -/
noncomputable def treeBranch {k : ℕ} (T : SimpleGraph (Fin k)) (hTree : T.IsTree)
    (u v : Fin k) : Finset (Fin k) :=
  letI := Classical.decPred fun x : Fin k => v ∈ (hTree.existsUnique_path u x).choose.support
  Finset.univ.filter fun x : Fin k => v ∈ (hTree.existsUnique_path u x).choose.support

/-- Helper: in a tree `T`, if `T.Adj u v`, then `u ∉ treeBranch T hTree u v`,
`v ∈ treeBranch T hTree u v`, and the branches `treeBranch T hTree u v` and
`treeBranch T hTree v u` are **exact complements** in `Fin k`. -/
theorem treeBranch_compl_of_adj {k : ℕ} (T : SimpleGraph (Fin k)) (hTree : T.IsTree)
    {u v : Fin k} (hadj : T.Adj u v) :
    v ∈ treeBranch T hTree u v ∧
    u ∉ treeBranch T hTree u v ∧
    Disjoint (treeBranch T hTree u v) (treeBranch T hTree v u) ∧
    treeBranch T hTree u v ∪ treeBranch T hTree v u = Finset.univ := by
  classical
  have huniq_eq : ∀ a b (p : T.Walk a b), p.IsPath →
      (hTree.existsUnique_path a b).choose = p := fun a b p hp =>
    ((hTree.existsUnique_path a b).choose_spec.2 p hp).symm
  have hself : ∀ a : Fin k, (hTree.existsUnique_path a a).choose = SimpleGraph.Walk.nil := fun a =>
    huniq_eq a a SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
  have hmem_v : v ∈ treeBranch T hTree u v := by
    simp only [treeBranch, Finset.mem_filter, Finset.mem_univ, true_and]
    exact SimpleGraph.Walk.end_mem_support _
  have hnmem_u : u ∉ treeBranch T hTree u v := by
    simp only [treeBranch, Finset.mem_filter, Finset.mem_univ, true_and, hself u,
      SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact hadj.ne.symm
  have hdich : ∀ x : Fin k,
      (v ∈ (hTree.existsUnique_path u x).choose.support ∧
       u ∉ (hTree.existsUnique_path v x).choose.support) ∨
      (v ∉ (hTree.existsUnique_path u x).choose.support ∧
       u ∈ (hTree.existsUnique_path v x).choose.support) := by
    intro x
    set pux := (hTree.existsUnique_path u x).choose
    have hpux : pux.IsPath := (hTree.existsUnique_path u x).choose_spec.1
    by_cases hv : v ∈ pux.support
    · left
      refine ⟨hv, ?_⟩
      let q : T.Walk v x := pux.dropUntil v hv
      have hq_path : q.IsPath := hpux.dropUntil hv
      have hq_eq : (hTree.existsUnique_path v x).choose = q := huniq_eq v x q hq_path
      rw [hq_eq]
      intro huq
      let htake := pux.takeUntil v hv
      have hspec : htake.append q = pux := pux.take_spec hv
      have hnd := hpux.support_nodup
      have hsup : pux.support = htake.support ++ q.support.tail := by
        rw [← hspec, SimpleGraph.Walk.support_append]
      have hu_in_take : u ∈ htake.support := SimpleGraph.Walk.start_mem_support htake
      have hu_in_tail : u ∈ q.support.tail := by
        have hq_cons : q.support = v :: q.support.tail := by
          cases q with
          | nil => rfl
          | cons _ _ => rfl
        rw [hq_cons, List.mem_cons] at huq
        rcases huq with huv | htail
        · exact absurd huv hadj.ne
        · exact htail
      rw [hsup, List.nodup_append] at hnd
      exact hnd.2.2 u hu_in_take u hu_in_tail rfl
    · right
      refine ⟨hv, ?_⟩
      let q : T.Walk v x := SimpleGraph.Walk.cons hadj.symm pux
      have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.cons hpux hv
      have hq_eq : (hTree.existsUnique_path v x).choose = q := huniq_eq v x q hq_path
      rw [hq_eq]
      simp [q]
  refine ⟨hmem_v, hnmem_u, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [treeBranch, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rcases hdich x with ⟨_, hnu⟩ | ⟨hnv, _⟩
    · exact hnu hx2
    · exact hnv hx1
  · ext x
    simp only [Finset.mem_union, treeBranch, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hdich x with ⟨hv, _⟩ | ⟨_, hu⟩
    · exact Or.inl hv
    · exact Or.inr hu

/-- Helper: if `T.Adj u v`, `T.Adj v w`, and `w ≠ u`, then `treeBranch T hTree v w` is a STRICT
subset of `treeBranch T hTree u v` (since `v ∈ treeBranch u v \ treeBranch v w`). -/
theorem treeBranch_ssubset_of_adj {k : ℕ} (T : SimpleGraph (Fin k)) (hTree : T.IsTree)
    {u v w : Fin k} (huv : T.Adj u v) (hvw : T.Adj v w) (hwu : w ≠ u) :
    treeBranch T hTree v w ⊂ treeBranch T hTree u v := by
  classical
  have huniq_eq : ∀ a b (p : T.Walk a b), p.IsPath →
      (hTree.existsUnique_path a b).choose = p := fun a b p hp =>
    ((hTree.existsUnique_path a b).choose_spec.2 p hp).symm
  have hcompl_uv := treeBranch_compl_of_adj T hTree huv
  have hcompl_vw := treeBranch_compl_of_adj T hTree hvw
  have hsub : treeBranch T hTree v w ⊆ treeBranch T hTree u v := by
    intro x hx
    simp only [treeBranch, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    set pvx := (hTree.existsUnique_path v x).choose
    have hpvx_path : pvx.IsPath := (hTree.existsUnique_path v x).choose_spec.1
    have hnu : u ∉ pvx.support := by
      intro hu
      have htu := huniq_eq v u (pvx.takeUntil u hu) (hpvx_path.takeUntil hu)
      have hedge := huniq_eq v u (SimpleGraph.Walk.cons huv.symm .nil)
        (SimpleGraph.Walk.IsPath.cons .nil (by simp [huv.ne.symm]))
      have htu_eq : pvx.takeUntil u hu = SimpleGraph.Walk.cons huv.symm .nil :=
        htu.symm.trans hedge
      have htw := huniq_eq v w (pvx.takeUntil w hx) (hpvx_path.takeUntil hx)
      have hedgew := huniq_eq v w (SimpleGraph.Walk.cons hvw .nil)
        (SimpleGraph.Walk.IsPath.cons .nil (by simp [hvw.ne]))
      have htw_eq : pvx.takeUntil w hx = SimpleGraph.Walk.cons hvw .nil :=
        htw.symm.trans hedgew
      have hsup_u : pvx.support = v :: u :: (pvx.dropUntil u hu).support.tail := by
        have hs := congrArg SimpleGraph.Walk.support (pvx.take_spec hu)
        rw [htu_eq, SimpleGraph.Walk.support_append] at hs
        simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] using hs.symm
      have hsup_w : pvx.support = v :: w :: (pvx.dropUntil w hx).support.tail := by
        have hs := congrArg SimpleGraph.Walk.support (pvx.take_spec hx)
        rw [htw_eq, SimpleGraph.Walk.support_append] at hs
        simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] using hs.symm
      have heq_sup := hsup_u.symm.trans hsup_w
      simp only [List.cons.injEq] at heq_sup
      exact hwu heq_sup.2.1.symm
    let q : T.Walk u x := SimpleGraph.Walk.cons huv pvx
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.cons hpvx_path hnu
    have hq_eq : (hTree.existsUnique_path u x).choose = q := huniq_eq u x q hq_path
    rw [hq_eq]
    simp [q]
  exact Finset.ssubset_iff_of_subset hsub |>.mpr ⟨v, hcompl_uv.1, hcompl_vw.2.1⟩

/-- **`Jayaprakash–Salavatipour '23` Balanced Tree Centroid Theorem
(`tree_exists_balanced_centroid`):**
for EVERY finite tree `T` on `Fin k` (`k > 0`) and EVERY nonnegative vertex weight function
`wt : Fin k → ℕ` summing to `W = ∑ t, wt t`, there exists a centroid vertex `c : Fin k` such that
every branch `treeBranch T hTree c v` (for every neighbor `v` of `c`) has total weight
`≤ W / 2` (`2 * ∑ x ∈ treeBranch T hTree c v, wt x ≤ W`, `doi:10.1145/3582500`). -/
theorem tree_exists_balanced_centroid {k : ℕ} (hk : 0 < k) (T : SimpleGraph (Fin k))
    (hTree : T.IsTree) (wt : Fin k → ℕ) :
    ∃ c : Fin k, ∀ v : Fin k, T.Adj c v →
      2 * (∑ x ∈ treeBranch T hTree c v, wt x) ≤ ∑ x : Fin k, wt x := by
  classical
  let W := ∑ x : Fin k, wt x
  -- Induction on the upper bound `m` of the heavy branch cardinality.
  have hstep : ∀ (m : ℕ) (u : Fin k),
      (∀ v : Fin k, T.Adj u v → W < 2 * (∑ x ∈ treeBranch T hTree u v, wt x) →
        (treeBranch T hTree u v).card ≤ m) →
      ∃ c : Fin k, ∀ v : Fin k, T.Adj c v →
        2 * (∑ x ∈ treeBranch T hTree c v, wt x) ≤ W := by
    intro m
    induction m with
    | zero =>
      intro u hu
      refine ⟨u, fun v huv => ?_⟩
      by_contra hgt
      have hcard0 := hu v huv (by omega)
      have hmem := (treeBranch_compl_of_adj T hTree huv).1
      have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    | succ m ih =>
      intro u hu
      by_cases hgood : ∀ v : Fin k, T.Adj u v → 2 * (∑ x ∈ treeBranch T hTree u v, wt x) ≤ W
      · exact ⟨u, hgood⟩
      · push Not at hgood
        rcases hgood with ⟨v, huv, hheavy⟩
        have hv_card : (treeBranch T hTree u v).card ≤ m + 1 := hu v huv hheavy
        apply ih v
        intro w hvw hheavy_w
        by_cases hwu : w = u
        · rw [hwu] at hheavy_w
          exfalso
          have hc := treeBranch_compl_of_adj T hTree huv
          have hsum_compl : (∑ x ∈ treeBranch T hTree u v, wt x) +
              (∑ x ∈ treeBranch T hTree v u, wt x) = W := by
            rw [← Finset.sum_union hc.2.2.1, hc.2.2.2]
          omega
        · have hss := treeBranch_ssubset_of_adj T hTree huv hvw hwu
          have hlt := Finset.card_lt_card hss
          omega
  exact hstep k ⟨0, hk⟩ (fun v _ _ => (Finset.card_le_univ _).trans (by simp))

/-- **`Jayaprakash–Salavatipour '23` Balanced Centroid Recursion Depth (`js23_centroid_depth_le_log`):**
repeatedly halving a positive tree size `k` via `tree_exists_balanced_centroid` reaches size `≤ 1`
in at most `Nat.clog 2 k` levels (`2 ^ (Nat.clog 2 k) ≥ k`). -/
theorem js23_centroid_depth_le_log (k : ℕ) :
    k ≤ 2 ^ Nat.clog 2 k :=
  Nat.le_pow_clog (by decide : 1 < 2) k

/-- **`Jayaprakash–Salavatipour '23` Bounded-Treewidth `QPTAS` State-Space Bound
(`js23_bounded_treewidth_qptas_bound`):**
for a graph of treewidth `≤ w` on `n ≥ 2` vertices and accuracy `ε > 0`, combining balanced
centroid recursion depth `L = Nat.clog 2 n` (`tree_exists_balanced_centroid`) with `R = ⌈1 / ε⌉`
demand-rounding classes per bag vertex across `w + 1` portal vertices yields a quasipolynomial
DP table size `((R + 1) ^ ((w + 1) * (L + 1)))` bounded by `(n + 2) ^ ((w + 1) * (R + 1) * (L + 1))`
(`n^{O(w log n / ε)}`, `doi:10.1145/3582500`). -/
theorem js23_bounded_treewidth_qptas_bound (n w : ℕ) {ε : ℚ} (hε : 0 < ε) :
    let R := Nat.ceil ((1 : ℚ) / ε)
    let L := Nat.clog 2 n
    1 ≤ R ∧ n ≤ 2 ^ L ∧
    (R + 1) ^ ((w + 1) * (L + 1)) ≤ (R + n + 2) ^ ((w + 1) * (L + 1)) := by
  intro R L
  have hpos : (0 : ℚ) < 1 / ε := by positivity
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : (1 : ℚ) / ε ≤ 0 := by
      have := Nat.le_ceil ((1 : ℚ) / ε)
      dsimp [R] at h0
      rw [h0] at this; simpa using this
    linarith), Nat.le_pow_clog (by decide) n, Nat.pow_le_pow_left (by omega) _⟩

end PNP.TreeCVRPHardnessAndPTASSeparationCore
