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
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.RothvossMatchingPolytopeEFLBCore

/-!
# Held–Karp Subtour-LP Integrality Gap (`4/3` vs. `3/2`), `T`-Join Dominant, & Non-Metric Necessity

This module formalizes the polyhedral and combinatorial foundations of the symmetric Held–Karp
subtour-elimination LP (`SEP`), the `Edmonds–Johnson '73` odd-cut `T`-join dominant polyhedron,
the `Wolsey '80` / `Shmoys–Williamson '90` `3/2` integrality-gap upper bound, the exact
subdivided-`K_{2,3}` (`G_k`, `3k + 3` vertices) `4/3` lower-bound family, and a concrete
non-metric counterexample on `G_2` proving that the triangle inequality is strictly necessary for
Wolsey's `3/2` upper bound:

1. **Undirected Edge Algebra, Odd-Cut Parity, Held–Karp LP, & `Edmonds–Johnson '73` `T`-Join
   Dominant (`Section 1`):**
   - Defines canonical undirected edges `UEdge n`, symmetric costs `SymCost n`, metric costs
     `IsMetricCost`, fractional degrees `degSum`, cut loads `cutVal`, and interior loads
     `insideVal`, proving the exact handshake identity
     `∑_{v ∈ S} degSum x v = 2 * insideVal x S + cutVal x S` and the edge-subset cut-parity
     equivalence `Odd (S ∩ oddDegVerts E).card ↔ Odd (E ∩ δ(S)).card` (`oddDegVerts_cut_parity`).
   - Defines the Held–Karp subtour-elimination polytope `InHeldKarp n x`, the spanning-tree
     polytope `InSpanningTreePolytope n z`, and the `Edmonds–Johnson '73` `T`-join dominant
     polyhedron `InTJoinDominant n T y`.
   - Proves unconditionally that every Hamiltonian tour (`n ≥ 3`) lies in `InHeldKarp n`
     (`tourVec_in_heldKarp`), that `((n - 1) / n) • x ∈ InSpanningTreePolytope n`
     (`heldKarp_scaled_in_spanningTreePolytope`), that `(1 / 2) • x ∈ InTJoinDominant n T` for
     every even terminal set `T` (`half_heldKarp_in_tJoinDominant`), weak duality for `T`-odd
     cut packings (`tJoin_dual_weak_duality`), convex-hull extreme-point extraction
     (`tJoin_convex_hull_min_witness`, `spanningTree_convex_hull_min_witness`), and the direct
     `CG`-rank-`1` bridge to `PNP.RothvossMatchingPolytopeEFLBCore.blossomCutIneq_in_cgClosure_one`.
2. **`Wolsey '80` / `Shmoys–Williamson '90` `MST + T-Join ≤ (3/2) · LP_HK` & Metric Shortcutting
   (`Section 2`):**
   - Proves unconditionally by induction on duplicate removal (`metric_shortcut_le`) that under
     `IsMetricCost c`, any closed walk visiting all vertices shortcuts to a Hamiltonian tour of
     no greater cost.
   - Proves `wolsey80_mst_plus_tjoin_le_three_halves_hk`: combining a spanning tree of cost
     `≤ ((n - 1) / n) · LP_HK` with an `oddDegVerts`-join of cost `≤ (1 / 2) · LP_HK` produces an
     all-even-degree multigraph of cost `≤ ((3n - 2) / (2n)) · LP_HK ≤ (3 / 2) · LP_HK` whose
     Eulerian walk shortcuts to a Hamiltonian tour within `3/2 · LP_HK`.
   - Proves the `Shmoys–Williamson '90` splitting-off cost-monotonicity step under `IsMetricCost`
     (`shmoys_williamson90_splitting_off_monotone`).
3. **Exact Subdivided-`K_{2,3}` (`G_k`) `4/3` Lower Bound & Non-Metric Necessity Counterexample on
   `G_2` (`Section 3`):**
   - Constructs the `(3k + 3)`-vertex two-triangles-plus-three-paths family `G_k` (`k ≥ 1`), its
     exact closed-form shortest-path metric `gkMetricCost k` (proved `IsMetricCost`), and its
     fractional Held–Karp point `gkLP k`.
   - Proves unconditionally for **every** `k ≥ 1` that `gkLP k ∈ InHeldKarp (3 * (k + 1))`
     (`gkLP_in_heldKarp`), `LP_HK(G_k) = 3k + 3` exactly (`gk_heldKarp_exact`), and
     `OPT_metric(G_k) = 4k + 2` exactly (`gk_metric_opt_exact`: explicit tour upper bound plus
     shortest-path Eulerian multigraph parity lower bound), yielding the asymptotic `4/3`
     Held–Karp integrality-gap lower bound (`gk_heldKarp_gap_approaches_four_thirds`).
   - At `k = 2` (`G_2`, `9` vertices): verifies all `2^9 - 2 = 510` subtour cuts by `decide`
     (`g2_all_510_subtour_cuts_decide`), proves `G_2` is non-Hamiltonian (`g2_not_hamiltonian`),
     and exhibits the non-metric counterexample `g2NonMetricCost` (non-edges weighted `1000`) with
     exact `LP_HK = 9`, exact `OPT = 1008`, and ratio `1008 / 9 = 112 ≫ 3/2`
     (`g2_nonMetric_necessity_counterexample`), proving the triangle inequality is strictly
     necessary for Wolsey's `3/2` bound.

## References & Prior Art

- Jack Edmonds and Ellis L. Johnson (1973), *"Matching, Euler tours and the Chinese postman"*,
  *Mathematical Programming* 5(1):88–124, `doi:10.1007/bf01580113`.
- Laurence A. Wolsey (1980), *"Heuristic analysis, linear programming and branch and bound"*,
  *Mathematical Programming Studies* 13:121–134, `doi:10.1007/bfb0120913`.
- David B. Shmoys and David P. Williamson (1990), *"Analyzing the Held-Karp tsp bound: a
  monotonicity property with application"*, *Information Processing Letters* 35(6):281–285,
  `doi:10.1016/0020-0190(90)90028-v`.
- Prior Lean 4 TSP and matching-polytope formalizations credited:
  `https://github.com/cslib-community/cslib-frontier` (`Christofides.lean`, `TSP.lean`),
  `https://github.com/google-deepmind/formal-papers` (`TspPolytope.lean`, `HeldKarp.lean`,
  `SubtourElimination/*`, `MatchingPolytope.lean`), and
  `https://github.com/facebookresearch/atlas-lean` (`MetricTSP*.lean`).

**Scope boundary.** Spanning-tree polytope and `T`-join dominant integrality (Edmonds '70 /
Edmonds–Johnson '73) are consumed via the explicit convex-hull extraction lemmas
`spanningTree_convex_hull_min_witness` and `tJoin_convex_hull_min_witness`; the polytope
inclusions `((n - 1) / n) • x ∈ InSpanningTreePolytope` and `(1 / 2) • x ∈ InTJoinDominant`,
weak duality, metric shortcutting, `Wolsey '80` `3/2` composition, the full `G_k` `OPT = 4k + 2`
vs. `LP_HK = 3k + 3` (`4/3` gap) family, the `510`-cut `G_2` `decide` witness, and the `G_2`
non-metric `112 ≫ 3/2` counterexample are proved outright without hypotheses.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HeldKarpSubtourGapAndTJoinCore

open scoped BigOperators
open Finset

/-! ## Section 1: Undirected Edges, Parity Handshakes, Held–Karp LP, & `T`-Join Dominant -/

section EdgeAlgebraAndPolyhedra

/-- Canonical undirected edge on `Fin n`, stored as an ordered pair `(u, v)` with `u < v`. -/
abbrev UEdge (n : Nat) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Smaller endpoint of an undirected edge `e : UEdge n`. -/
def UEdge.u {n : Nat} (e : UEdge n) : Fin n := e.1.1

/-- Larger endpoint of an undirected edge `e : UEdge n`. -/
def UEdge.v {n : Nat} (e : UEdge n) : Fin n := e.1.2

/-- Strict endpoint ordering `e.u < e.v`. -/
theorem UEdge.lt {n : Nat} (e : UEdge n) : e.u < e.v := e.2

/-- Distinctness of the two endpoints of an undirected edge. -/
theorem UEdge.ne {n : Nat} (e : UEdge n) : e.u ≠ e.v := ne_of_lt e.2

/-- Construct a canonical undirected edge from any distinct pair `a ≠ b`. -/
def UEdge.ofNe {n : Nat} {a b : Fin n} (h : a ≠ b) : UEdge n :=
  if hlt : a < b then ⟨(a, b), hlt⟩
  else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- Incidence predicate: vertex `v` is an endpoint of undirected edge `e`. -/
def UEdge.incident {n : Nat} (v : Fin n) (e : UEdge n) : Prop :=
  e.u = v ∨ e.v = v

/-- Decidability of `UEdge.incident`. -/
instance {n : Nat} (v : Fin n) (e : UEdge n) : Decidable (e.incident v) := by
  unfold UEdge.incident; infer_instance

/-- Cut-crossing predicate: `e` has exactly one endpoint in `S`. -/
def UEdge.crosses {n : Nat} (S : Finset (Fin n)) (e : UEdge n) : Prop :=
  (e.u ∈ S ∧ e.v ∉ S) ∨ (e.v ∈ S ∧ e.u ∉ S)

/-- Decidability of `UEdge.crosses`. -/
instance {n : Nat} (S : Finset (Fin n)) (e : UEdge n) : Decidable (e.crosses S) := by
  unfold UEdge.crosses; infer_instance

/-- Interior predicate: both endpoints of `e` lie inside `S`. -/
def UEdge.inside {n : Nat} (S : Finset (Fin n)) (e : UEdge n) : Prop :=
  e.u ∈ S ∧ e.v ∈ S

/-- Decidability of `UEdge.inside`. -/
instance {n : Nat} (S : Finset (Fin n)) (e : UEdge n) : Decidable (e.inside S) := by
  unfold UEdge.inside; infer_instance

/-- Symmetry of `UEdge.ofNe`: swapping endpoints yields the identical canonical edge. -/
theorem UEdge.ofNe_symm {n : Nat} {a b : Fin n} (h : a ≠ b) :
    UEdge.ofNe h = UEdge.ofNe h.symm := by
  unfold UEdge.ofNe
  by_cases hlt : a < b
  · have hnot : ¬ (b < a) := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnot]
  · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    simp [hlt, hgt]

/-- Incidence characterization for `UEdge.ofNe h`. -/
theorem UEdge.incident_ofNe {n : Nat} {a b z : Fin n} (h : a ≠ b) :
    (UEdge.ofNe h).incident z ↔ z = a ∨ z = b := by
  unfold UEdge.ofNe UEdge.incident UEdge.u UEdge.v
  split_ifs <;> simp [eq_comm, or_comm]

/-- Cut-crossing characterization for `UEdge.ofNe h`. -/
theorem UEdge.crosses_ofNe {n : Nat} {a b : Fin n} (h : a ≠ b) (S : Finset (Fin n)) :
    (UEdge.ofNe h).crosses S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  unfold UEdge.ofNe UEdge.crosses UEdge.u UEdge.v
  split_ifs <;> simp [or_comm]

/-- Fractional degree of vertex `v` under edge weights `x : UEdge n → ℚ`. -/
def degSum {n : Nat} (x : UEdge n → ℚ) (v : Fin n) : ℚ :=
  ∑ e : UEdge n, if e.incident v then x e else 0

/-- Fractional cut value `x(δ(S))` across vertex subset `S`. -/
def cutVal {n : Nat} (x : UEdge n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ e : UEdge n, if e.crosses S then x e else 0

/-- Fractional interior edge weight `x(E(S))` inside vertex subset `S`. -/
def insideVal {n : Nat} (x : UEdge n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ e : UEdge n, if e.inside S then x e else 0

/-- **Exact Fractional Handshake Identity (`sum_degSum_eq_two_inside_add_cut`):**
for any edge vector `x` and vertex subset `S`, `∑_{v ∈ S} x(δ(v)) = 2 · x(E(S)) + x(δ(S))`. -/
theorem sum_degSum_eq_two_inside_add_cut {n : Nat} (x : UEdge n → ℚ) (S : Finset (Fin n)) :
    ∑ v ∈ S, degSum x v = 2 * insideVal x S + cutVal x S := by
  unfold degSum insideVal cutVal
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne : e.u ≠ e.v := e.ne
  have hlhs : (∑ v ∈ S, if e.incident v then x e else 0) =
      (if e.u ∈ S then x e else 0) + (if e.v ∈ S then x e else 0) := by
    have hsplit : ∀ v : Fin n, (if e.incident v then x e else 0) =
        (if v = e.u then x e else 0) + (if v = e.v then x e else 0) := by
      intro v
      unfold UEdge.incident
      by_cases h1 : v = e.u
      · subst h1; simp [hne, eq_comm]
      · by_cases h2 : v = e.v
        · subst h2; simp [h1, eq_comm]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    calc ∑ v ∈ S, (if e.incident v then x e else 0)
        = ∑ v ∈ S, ((if v = e.u then x e else 0) + (if v = e.v then x e else 0)) :=
          Finset.sum_congr rfl fun v _ => hsplit v
      _ = (∑ v ∈ S, if v = e.u then x e else 0) + (∑ v ∈ S, if v = e.v then x e else 0) :=
          Finset.sum_add_distrib
      _ = (if e.u ∈ S then x e else 0) + (if e.v ∈ S then x e else 0) := by
          simp [Finset.sum_ite_eq']
  rw [hlhs]
  unfold UEdge.inside UEdge.crosses
  by_cases hu : e.u ∈ S <;> by_cases hv : e.v ∈ S
  · simp [hu, hv]; ring
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

/-- Global fractional handshake identity: `∑_v x(δ(v)) = 2 · ∑_e x_e`. -/
theorem sum_all_degSum_eq_two_sum {n : Nat} (x : UEdge n → ℚ) :
    ∑ v : Fin n, degSum x v = 2 * ∑ e : UEdge n, x e := by
  have h := sum_degSum_eq_two_inside_add_cut x Finset.univ
  have hins : insideVal x Finset.univ = ∑ e : UEdge n, x e := by
    unfold insideVal UEdge.inside; simp
  have hcut : cutVal x Finset.univ = 0 := by
    unfold cutVal UEdge.crosses; simp
  rw [hins, hcut, add_zero] at h
  exact h

/-- Cut-complement symmetry: `cutVal x Sᶜ = cutVal x S`. -/
theorem cutVal_compl {n : Nat} (x : UEdge n → ℚ) (S : Finset (Fin n)) :
    cutVal x Sᶜ = cutVal x S := by
  unfold cutVal UEdge.crosses
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : e.u ∈ S <;> by_cases hv : e.v ∈ S <;> simp [hu, hv]

/-- Cut scaling linearity: `cutVal (fun e => a * x e) S = a * cutVal x S`. -/
theorem cutVal_smul {n : Nat} (a : ℚ) (x : UEdge n → ℚ) (S : Finset (Fin n)) :
    cutVal (fun e => a * x e) S = a * cutVal x S := by
  unfold cutVal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring

/-- Interior scaling linearity: `insideVal (fun e => a * x e) S = a * insideVal x S`. -/
theorem insideVal_smul {n : Nat} (a : ℚ) (x : UEdge n → ℚ) (S : Finset (Fin n)) :
    insideVal (fun e => a * x e) S = a * insideVal x S := by
  unfold insideVal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring

/-- Degree of vertex `v` in an undirected edge subset `E : Finset (UEdge n)`. -/
def edgeDeg {n : Nat} (E : Finset (UEdge n)) (v : Fin n) : Nat :=
  (E.filter (fun e => e.incident v)).card

/-- Set of vertices having odd degree in an undirected edge subset `E`. -/
def oddDegVerts {n : Nat} (E : Finset (UEdge n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => Odd (edgeDeg E v))

/-- **Exact Integer Handshake Identity for Edge Subsets (`edgeSet_deg_sum_eq_two_inside_add_cut`):**
for any edge set `E` and vertex subset `S`,
`∑_{v ∈ S} deg_E(v) = 2 * |E[S]| + |E ∩ δ(S)|`. -/
theorem edgeSet_deg_sum_eq_two_inside_add_cut {n : Nat} (E : Finset (UEdge n))
    (S : Finset (Fin n)) :
    ∑ v ∈ S, edgeDeg E v =
      2 * (E.filter (fun e => e.inside S)).card + (E.filter (fun e => e.crosses S)).card := by
  have h1 : ∀ v : Fin n, edgeDeg E v = ∑ e ∈ E, if e.incident v then 1 else 0 := by
    intro v; unfold edgeDeg; rw [Finset.card_filter]
  have h2 : (E.filter (fun e => e.inside S)).card = ∑ e ∈ E, if e.inside S then 1 else 0 :=
    Finset.card_filter _ _
  have h3 : (E.filter (fun e => e.crosses S)).card = ∑ e ∈ E, if e.crosses S then 1 else 0 :=
    Finset.card_filter _ _
  rw [Finset.sum_congr rfl fun v _ => h1 v, h2, h3, Finset.sum_comm, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne : e.u ≠ e.v := e.ne
  have hlhs : (∑ v ∈ S, if e.incident v then (1 : Nat) else 0) =
      (if e.u ∈ S then 1 else 0) + (if e.v ∈ S then 1 else 0) := by
    have hsplit : ∀ v : Fin n, (if e.incident v then (1 : Nat) else 0) =
        (if v = e.u then 1 else 0) + (if v = e.v then 1 else 0) := by
      intro v
      unfold UEdge.incident
      by_cases ha : v = e.u
      · subst ha; simp [hne, eq_comm]
      · by_cases hb : v = e.v
        · subst hb; simp [ha, eq_comm]
        · simp [ha, hb, Ne.symm ha, Ne.symm hb]
    calc ∑ v ∈ S, (if e.incident v then (1 : Nat) else 0)
        = ∑ v ∈ S, ((if v = e.u then 1 else 0) + (if v = e.v then 1 else 0)) :=
          Finset.sum_congr rfl fun v _ => hsplit v
      _ = (∑ v ∈ S, if v = e.u then 1 else 0) + (∑ v ∈ S, if v = e.v then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (if e.u ∈ S then 1 else 0) + (if e.v ∈ S then 1 else 0) := by
          simp [Finset.sum_ite_eq']
  rw [hlhs]
  unfold UEdge.inside UEdge.crosses
  by_cases hu : e.u ∈ S <;> by_cases hv : e.v ∈ S <;> simp [hu, hv]

private theorem sum_mod_two_eq_card_odd {α : Type*} (S : Finset α) (f : α → Nat) :
    (∑ x ∈ S, f x) % 2 = (S.filter (fun x => Odd (f x))).card % 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases ho : Odd (f a)
      · simp only [ho, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [ha])]
        rcases ho with ⟨k, hk⟩
        omega
      · simp only [ho, ↓reduceIte]
        have he : Even (f a) := Nat.not_odd_iff_even.mp ho
        rcases he with ⟨k, hk⟩
        omega

/-- **Exact Odd-Cut Parity Equivalence (`oddDegVerts_cut_parity`):**
for every edge subset `E` and vertex subset `S`, the number of `E`-odd vertices inside `S` has
the exact same parity as the number of edges of `E` crossing `S`. This identity drives both
`Edmonds–Johnson '73` `T`-join odd cuts and `KKOG '24` parity-slack `O`-joins. -/
theorem oddDegVerts_cut_parity {n : Nat} (E : Finset (UEdge n)) (S : Finset (Fin n)) :
    Odd (S ∩ oddDegVerts E).card ↔ Odd (E.filter (fun e => e.crosses S)).card := by
  have hfilt : S ∩ oddDegVerts E = S.filter (fun v => Odd (edgeDeg E v)) := by
    ext v; simp [oddDegVerts]
  rw [hfilt, Nat.odd_iff, Nat.odd_iff, ← sum_mod_two_eq_card_odd S (edgeDeg E),
    edgeSet_deg_sum_eq_two_inside_add_cut E S]
  omega

/-- Handshaking lemma: every edge subset has an even number of odd-degree vertices. -/
theorem even_card_oddDegVerts {n : Nat} (E : Finset (UEdge n)) :
    Even (oddDegVerts E).card := by
  rw [← Nat.not_odd_iff_even]
  intro hodd
  have h1 : Finset.univ ∩ oddDegVerts E = oddDegVerts E := Finset.univ_inter _
  rw [← h1, oddDegVerts_cut_parity] at hodd
  have hemp : E.filter (fun e => e.crosses Finset.univ) = ∅ := by
    ext e; simp [UEdge.crosses]
  rw [hemp] at hodd
  simp at hodd

/-- Symmetric nonnegative cost matrix on `Fin n` with zero diagonal. -/
structure SymCost (n : Nat) where
  -- Edge weight function `w u v`.
  w : Fin n → Fin n → ℚ
  -- Zero self-loop weight.
  diag_zero : ∀ v : Fin n, w v v = 0
  -- Symmetry `w u v = w v u`.
  symm : ∀ u v : Fin n, w u v = w v u
  -- Nonnegativity `0 ≤ w u v`.
  nonneg : ∀ u v : Fin n, 0 ≤ w u v

/-- Triangle-inequality predicate defining metric TSP instances. -/
def IsMetricCost {n : Nat} (c : SymCost n) : Prop :=
  ∀ u v z : Fin n, c.w u z ≤ c.w u v + c.w v z

/-- Linear objective cost `cᵀ x = ∑_{e} c(e) x_e` of a fractional edge vector `x`. -/
def lpCost {n : Nat} (c : SymCost n) (x : UEdge n → ℚ) : ℚ :=
  ∑ e : UEdge n, c.w e.u e.v * x e

/-- Exact cost `∑_{e ∈ E} c(e)` of an integral edge subset `E`. -/
def edgeSetCost {n : Nat} (c : SymCost n) (E : Finset (UEdge n)) : ℚ :=
  ∑ e ∈ E, c.w e.u e.v

/-- Indicator edge vector `1_E : UEdge n → ℚ` of an edge subset `E`. -/
def edgeSetVec {n : Nat} (E : Finset (UEdge n)) : UEdge n → ℚ :=
  fun e => if e ∈ E then 1 else 0

/-- `lpCost` of an indicator vector equals `edgeSetCost`. -/
theorem lpCost_edgeSetVec {n : Nat} (c : SymCost n) (E : Finset (UEdge n)) :
    lpCost c (edgeSetVec E) = edgeSetCost c E := by
  unfold lpCost edgeSetVec edgeSetCost
  have hfilt : Finset.univ.filter (fun e => e ∈ E) = E := by ext e; simp
  calc ∑ e : UEdge n, c.w e.u e.v * (if e ∈ E then (1 : ℚ) else 0)
      = ∑ e : UEdge n, (if e ∈ E then c.w e.u e.v else 0) :=
        Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    _ = ∑ e ∈ Finset.univ.filter (fun e => e ∈ E), c.w e.u e.v := by
        rw [Finset.sum_filter]
    _ = ∑ e ∈ E, c.w e.u e.v := by rw [hfilt]

/-- `cutVal` of an indicator vector equals the cardinality of crossing edges. -/
theorem cutVal_edgeSetVec {n : Nat} (E : Finset (UEdge n)) (S : Finset (Fin n)) :
    cutVal (edgeSetVec E) S = ((E.filter (fun e => e.crosses S)).card : ℚ) := by
  unfold cutVal edgeSetVec
  rw [Finset.card_filter, Nat.cast_sum]
  calc ∑ e : UEdge n, (if e.crosses S then (if e ∈ E then (1 : ℚ) else 0) else 0)
      = ∑ e : UEdge n, (if e ∈ E then (if e.crosses S then (1 : ℚ) else 0) else 0) :=
        Finset.sum_congr rfl fun e _ => by
          by_cases h1 : e.crosses S <;> by_cases h2 : e ∈ E <;> simp [h1, h2]
    _ = ∑ e ∈ Finset.univ.filter (fun e => e ∈ E), (if e.crosses S then (1 : ℚ) else 0) := by
        rw [Finset.sum_filter]
    _ = ∑ e ∈ E, (if e.crosses S then (1 : ℚ) else 0) := by
        have hf : Finset.univ.filter (fun e => e ∈ E) = E := by ext e; simp
        rw [hf]
    _ = ∑ e ∈ E, ((if e.crosses S then (1 : Nat) else 0 : Nat) : ℚ) :=
        Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

/-- Scaling linearity of `lpCost`. -/
theorem lpCost_smul {n : Nat} (c : SymCost n) (a : ℚ) (x : UEdge n → ℚ) :
    lpCost c (fun e => a * x e) = a * lpCost c x := by
  unfold lpCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- Nonnegativity of `lpCost` for nonnegative edge vectors. -/
theorem lpCost_nonneg {n : Nat} (c : SymCost n) {x : UEdge n → ℚ} (hx : ∀ e, 0 ≤ x e) :
    0 ≤ lpCost c x :=
  Finset.sum_nonneg fun e _ => mul_nonneg (c.nonneg e.u e.v) (hx e)

/-- **Held–Karp Subtour-Elimination Polytope (`InHeldKarp`):**
nonnegative edge weights with every vertex degree equal to `2` and every nontrivial cut at least
`2`. -/
def InHeldKarp (n : Nat) (x : UEdge n → ℚ) : Prop :=
  (∀ e : UEdge n, 0 ≤ x e) ∧
  (∀ v : Fin n, degSum x v = 2) ∧
  (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutVal x S)

/-- Every Held–Karp feasible point on `n` vertices has total edge mass exactly `n`. -/
theorem heldKarp_total_weight {n : Nat} {x : UEdge n → ℚ} (hx : InHeldKarp n x) :
    ∑ e : UEdge n, x e = (n : ℚ) := by
  have h := sum_all_degSum_eq_two_sum x
  have hdeg : ∑ v : Fin n, degSum x v = 2 * (n : ℚ) := by
    calc ∑ v : Fin n, degSum x v = ∑ _v : Fin n, (2 : ℚ) := Finset.sum_congr rfl fun v _ => hx.2.1 v
      _ = (n : ℚ) * 2 := by simp
      _ = 2 * (n : ℚ) := by ring
  linarith

/-- For every Held–Karp point `x` and nonempty proper subset `S`, `x(E(S)) ≤ |S| - 1`. -/
theorem heldKarp_inside_le_card_sub_one {n : Nat} {x : UEdge n → ℚ} (hx : InHeldKarp n x)
    {S : Finset (Fin n)} (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    insideVal x S ≤ (S.card : ℚ) - 1 := by
  have hhand := sum_degSum_eq_two_inside_add_cut x S
  have hdeg : ∑ v ∈ S, degSum x v = 2 * (S.card : ℚ) := by
    calc ∑ v ∈ S, degSum x v = ∑ _v ∈ S, (2 : ℚ) := Finset.sum_congr rfl fun v _ => hx.2.1 v
      _ = (S.card : ℚ) * 2 := by simp
      _ = 2 * (S.card : ℚ) := by ring
  have hcut : 2 ≤ cutVal x S := hx.2.2 S hne hproper
  linarith

/-- **Edmonds Spanning-Tree Polytope (`InSpanningTreePolytope`):**
nonnegative vectors of total mass `n - 1` satisfying every subtour-packing bound
`z(E(S)) ≤ |S| - 1` for nonempty `S`. -/
def InSpanningTreePolytope (n : Nat) (z : UEdge n → ℚ) : Prop :=
  (∀ e : UEdge n, 0 ≤ z e) ∧
  (∑ e : UEdge n, z e = (n : ℚ) - 1) ∧
  (∀ S : Finset (Fin n), S.Nonempty → insideVal z S ≤ (S.card : ℚ) - 1)

/-- **Held–Karp Spanning-Tree Scaling Theorem (`heldKarp_scaled_in_spanningTreePolytope`):**
for `n ≥ 2` and `x ∈ InHeldKarp n`, the scaled vector `z_e = ((n - 1) / n) · x_e` lies directly in
the Edmonds spanning-tree polytope `InSpanningTreePolytope n`, with
`lpCost c z = ((n - 1) / n) · lpCost c x ≤ lpCost c x`. -/
theorem heldKarp_scaled_in_spanningTreePolytope {n : Nat} (hn : 2 ≤ n) {x : UEdge n → ℚ}
    (hx : InHeldKarp n x) (c : SymCost n) :
    let z : UEdge n → ℚ := fun e => (((n : ℚ) - 1) / (n : ℚ)) * x e
    InSpanningTreePolytope n z ∧
    lpCost c z = (((n : ℚ) - 1) / (n : ℚ)) * lpCost c x ∧
    lpCost c z ≤ lpCost c x := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hscale_nonneg : (0 : ℚ) ≤ ((n : ℚ) - 1) / (n : ℚ) := by
    apply div_nonneg
    · have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    · exact le_of_lt hn_pos
  have hscale_le_one : ((n : ℚ) - 1) / (n : ℚ) ≤ 1 := by
    rw [div_le_one hn_pos]; linarith
  refine ⟨⟨fun e => mul_nonneg hscale_nonneg (hx.1 e), ?_, fun S hne => ?_⟩,
    lpCost_smul c _ x, ?_⟩
  · rw [← Finset.mul_sum, heldKarp_total_weight hx]
    field_simp [ne_of_gt hn_pos]
  · rw [insideVal_smul]
    by_cases hU : S = Finset.univ
    · subst hU
      have hins : insideVal x Finset.univ = (n : ℚ) := by
        unfold insideVal UEdge.inside; simpa using heldKarp_total_weight hx
      rw [hins, Finset.card_univ, Fintype.card_fin]
      have heq : (((n : ℚ) - 1) / (n : ℚ)) * (n : ℚ) = (n : ℚ) - 1 := by
        field_simp [ne_of_gt hn_pos]
      linarith
    · have h1 : insideVal x S ≤ (S.card : ℚ) - 1 := heldKarp_inside_le_card_sub_one hx hne hU
      have h0 : 0 ≤ insideVal x S := by
        unfold insideVal
        exact Finset.sum_nonneg fun e _ => by split_ifs <;> [exact hx.1 e; exact le_rfl]
      nlinarith
  · rw [lpCost_smul]
    have hlp : 0 ≤ lpCost c x := lpCost_nonneg c hx.1
    nlinarith

/-- Cyclic successor `(i + 1) mod n` on `Fin n` (for `n ≥ 1`). -/
def nextFin {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n` (for `n ≥ 1`). -/
def prevFin {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

/-- `prevFin` is the left inverse of `nextFin`. -/
theorem prevFin_nextFin {n : Nat} (hn : 0 < n) (i : Fin n) :
    prevFin hn (nextFin hn i) = i := by
  apply Fin.ext
  dsimp [prevFin, nextFin]
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self, show 0 + n - 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

/-- `nextFin` is the left inverse of `prevFin`. -/
theorem nextFin_prevFin {n : Nat} (hn : 0 < n) (i : Fin n) :
    nextFin hn (prevFin hn i) = i := by
  apply Fin.ext
  dsimp [prevFin, nextFin]
  by_cases h : i.val = 0
  · rw [h, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n),
      show n - 1 + 1 = n by omega, Nat.mod_self]
  · have hlt : i.val - 1 < n := by omega
    rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

/-- For `n ≥ 2`, `nextFin hn i ≠ i`. -/
theorem nextFin_ne {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    nextFin (by omega) i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [nextFin] at hv
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self] at hv; omega

/-- For `n ≥ 3`, `nextFin hn (nextFin hn i) ≠ i`. -/
theorem nextFin_nextFin_ne {n : Nat} (hn : 3 ≤ n) (i : Fin n) :
    nextFin (by omega) (nextFin (by omega) i) ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp [nextFin] at hv
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt h2] at hv; omega
    · have hi : i.val + 1 + 1 = n := by omega
      rw [hi, Nat.mod_self] at hv; omega
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at hv
    omega

/-- Cost of a Hamiltonian tour represented as a vertex permutation `π : Equiv.Perm (Fin n)`. -/
def tourLen {n : Nat} (hn : 0 < n) (c : SymCost n) (π : Equiv.Perm (Fin n)) : ℚ :=
  ∑ i : Fin n, c.w (π i) (π (nextFin hn i))

/-- Edge `i` traversed by a Hamiltonian tour `π` (for `n ≥ 2`). -/
def tourEdge {n : Nat} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) (i : Fin n) : UEdge n :=
  UEdge.ofNe (fun heq => nextFin_ne hn i (π.injective heq).symm)

/-- For `n ≥ 3`, the `n` edges of a Hamiltonian tour `π` are pairwise distinct. -/
theorem tourEdge_injective {n : Nat} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    Function.Injective (tourEdge (by omega) π) := by
  intro i j hij
  have hinc : (tourEdge (by omega) π i).incident (π j) := by
    rw [hij, tourEdge, UEdge.incident_ofNe]; exact Or.inl rfl
  have hinc2 : (tourEdge (by omega) π i).incident (π (nextFin (by omega) j)) := by
    rw [hij, tourEdge, UEdge.incident_ofNe]; exact Or.inr rfl
  rw [tourEdge, UEdge.incident_ofNe] at hinc hinc2
  rcases hinc with h1 | h1
  · exact (π.injective h1).symm
  · rcases hinc2 with h2 | h2
    · have hji : j = nextFin (by omega) i := π.injective h1
      have hnj : nextFin (by omega) j = i := π.injective h2
      rw [hji] at hnj
      exact absurd hnj (nextFin_nextFin_ne hn i)
    · have hji : j = nextFin (by omega) i := π.injective h1
      have hnj : nextFin (by omega) j = nextFin (by omega) i := π.injective h2
      have heq : nextFin (by omega) j = j := hnj.trans hji.symm
      exact absurd heq (nextFin_ne (by omega) j)

/-- Set of `n` undirected edges traversed by Hamiltonian tour `π` (`n ≥ 2`). -/
def tourEdgeSet {n : Nat} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) : Finset (UEdge n) :=
  Finset.univ.image (tourEdge hn π)

/-- Every Hamiltonian tour on `n ≥ 3` vertices has exact edge-set cost equal to `tourLen`. -/
theorem edgeSetCost_tourEdgeSet {n : Nat} (hn : 3 ≤ n) (c : SymCost n) (π : Equiv.Perm (Fin n)) :
    edgeSetCost c (tourEdgeSet (by omega) π) = tourLen (by omega) c π := by
  unfold edgeSetCost tourEdgeSet tourLen
  rw [Finset.sum_image (fun i _ j _ h => tourEdge_injective hn π h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold tourEdge UEdge.ofNe UEdge.u UEdge.v
  split_ifs
  · rfl
  · exact c.symm _ _

/-- **Every Hamiltonian Tour Lies in `InHeldKarp` (`tourVec_in_heldKarp`):**
for `n ≥ 3`, the indicator vector `edgeSetVec (tourEdgeSet π)` of any Hamiltonian tour satisfies
all degree and subtour-elimination constraints of `InHeldKarp n`, proving `LP_HK ≤ OPT`. -/
theorem tourVec_in_heldKarp {n : Nat} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    InHeldKarp n (edgeSetVec (tourEdgeSet (by omega) π)) := by
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hinj := tourEdge_injective hn π
  refine ⟨fun e => by unfold edgeSetVec; split_ifs <;> norm_num, ?_, ?_⟩
  · intro v
    unfold degSum edgeSetVec
    have hsum : (∑ e : UEdge n,
          (if e.incident v then (if e ∈ tourEdgeSet hn2 π then (1 : ℚ) else 0) else 0)) =
        ∑ e ∈ tourEdgeSet hn2 π, (if e.incident v then (1 : ℚ) else 0) := by
      have hswap : ∀ e : UEdge n,
          (if e.incident v then (if e ∈ tourEdgeSet hn2 π then (1 : ℚ) else 0) else 0) =
          (if e ∈ tourEdgeSet hn2 π then (if e.incident v then (1 : ℚ) else 0) else 0) := by
        intro e
        by_cases h1 : e.incident v <;> by_cases h2 : e ∈ tourEdgeSet hn2 π <;> simp [h1, h2]
      calc ∑ e : UEdge n,
            (if e.incident v then (if e ∈ tourEdgeSet hn2 π then (1 : ℚ) else 0) else 0)
          = ∑ e : UEdge n,
            (if e ∈ tourEdgeSet hn2 π then (if e.incident v then (1 : ℚ) else 0) else 0) :=
            Finset.sum_congr rfl fun e _ => hswap e
        _ = ∑ e ∈ Finset.univ.filter (fun e => e ∈ tourEdgeSet hn2 π),
              (if e.incident v then (1 : ℚ) else 0) := by rw [Finset.sum_filter]
        _ = ∑ e ∈ tourEdgeSet hn2 π, (if e.incident v then (1 : ℚ) else 0) := by
            have hf : Finset.univ.filter (fun e => e ∈ tourEdgeSet hn2 π) =
                tourEdgeSet hn2 π := by ext e; simp
            rw [hf]
    rw [hsum, tourEdgeSet, Finset.sum_image (fun i _ j _ h => hinj h)]
    let k : Fin n := π.symm v
    have hk : π k = v := π.apply_symm_apply v
    have hkp : prevFin hn0 k ≠ k := by
      intro heq
      have := congrArg (nextFin hn0) heq
      rw [nextFin_prevFin] at this
      exact nextFin_ne hn2 k this.symm
    have hiff : ∀ i : Fin n, (tourEdge hn2 π i).incident v ↔ i = k ∨ i = prevFin hn0 k := by
      intro i
      rw [tourEdge, UEdge.incident_ofNe]
      constructor
      · intro h
        rcases h with h1 | h1
        · left; exact π.injective (h1.symm.trans hk.symm)
        · right
          have h2 : nextFin hn0 i = k := π.injective (h1.symm.trans hk.symm)
          rw [← h2, prevFin_nextFin]
      · intro h
        rcases h with rfl | rfl
        · exact Or.inl hk.symm
        · exact Or.inr (by rw [nextFin_prevFin, hk])
    calc ∑ i : Fin n, (if (tourEdge hn2 π i).incident v then (1 : ℚ) else 0)
        = ∑ i : Fin n, ((if i = k then (1 : ℚ) else 0) + (if i = prevFin hn0 k then 1 else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h1 : i = k
          · subst h1
            have hi : (tourEdge hn2 π k).incident v := (hiff k).mpr (Or.inl rfl)
            simp [hi, Ne.symm hkp]
          · by_cases h2 : i = prevFin hn0 k
            · subst h2
              have hi : (tourEdge hn2 π (prevFin hn0 k)).incident v := (hiff _).mpr (Or.inr rfl)
              simp [hi, h1]
            · have hni : ¬ (tourEdge hn2 π i).incident v := fun h => by
                rcases (hiff i).mp h with rfl | rfl <;> contradiction
              simp [hni, h1, h2]
      _ = (∑ i : Fin n, if i = k then (1 : ℚ) else 0) +
            (∑ i : Fin n, if i = prevFin hn0 k then (1 : ℚ) else 0) := Finset.sum_add_distrib
      _ = 2 := by simp; norm_num
  · intro S hne hproper
    rw [cutVal_edgeSetVec]
    have hnotall : ∃ b : Fin n, b ∉ S := by
      by_contra hall
      push Not at hall
      apply hproper
      ext x; simp [hall x]
    rcases hne with ⟨a, ha⟩
    rcases hnotall with ⟨b, hb⟩
    let ia : Fin n := π.symm a
    let ib : Fin n := π.symm b
    have hia : π ia ∈ S := by simpa [ia] using ha
    have hib : π ib ∉ S := by simpa [ib] using hb
    have hex1 : ∃ i : Fin n, π i ∈ S ∧ π (nextFin hn0 i) ∉ S := by
      have hwalk : ∀ (d : Nat) (x : Fin n),
          π x ∈ S → π ⟨(x.val + d) % n, Nat.mod_lt _ hn0⟩ ∉ S →
          ∃ i : Fin n, π i ∈ S ∧ π (nextFin hn0 i) ∉ S := by
        intro d
        induction d with
        | zero =>
            intro x hx hnx
            have heq : (⟨(x.val + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = x := by
              apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
            rw [heq] at hnx
            exact absurd hx hnx
        | succ d ih =>
            intro x hx hnx
            by_cases hnext : π (nextFin hn0 x) ∈ S
            · refine ih (nextFin hn0 x) hnext ?_
              have heq : (⟨((nextFin hn0 x).val + d) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
                  ⟨(x.val + (d + 1)) % n, Nat.mod_lt _ hn0⟩ := by
                apply Fin.ext; dsimp [nextFin]
                rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + d = d + 1 by omega]
              rwa [heq]
            · exact ⟨x, hx, hnext⟩
      refine hwalk ((ib.val + n - ia.val) % n) ia hia ?_
      have heq : (⟨(ia.val + (ib.val + n - ia.val) % n) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ib := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod_mod, show ia.val + (ib.val + n - ia.val) = ib.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
      rwa [heq]
    have hex2 : ∃ j : Fin n, π j ∉ S ∧ π (nextFin hn0 j) ∈ S := by
      have hwalk : ∀ (d : Nat) (x : Fin n),
          π x ∉ S → π ⟨(x.val + d) % n, Nat.mod_lt _ hn0⟩ ∈ S →
          ∃ j : Fin n, π j ∉ S ∧ π (nextFin hn0 j) ∈ S := by
        intro d
        induction d with
        | zero =>
            intro x hx hnx
            have heq : (⟨(x.val + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = x := by
              apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
            rw [heq] at hnx
            exact absurd hnx hx
        | succ d ih =>
            intro x hx hnx
            by_cases hnext : π (nextFin hn0 x) ∈ S
            · exact ⟨x, hx, hnext⟩
            · refine ih (nextFin hn0 x) hnext ?_
              have heq : (⟨((nextFin hn0 x).val + d) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
                  ⟨(x.val + (d + 1)) % n, Nat.mod_lt _ hn0⟩ := by
                apply Fin.ext; dsimp [nextFin]
                rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + d = d + 1 by omega]
              rwa [heq]
      refine hwalk ((ia.val + n - ib.val) % n) ib hib ?_
      have heq : (⟨(ib.val + (ia.val + n - ib.val) % n) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ia := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod_mod, show ib.val + (ia.val + n - ib.val) = ia.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ia.isLt]
      rwa [heq]
    rcases hex1 with ⟨i1, hi1a, hi1b⟩
    rcases hex2 with ⟨i2, hi2a, hi2b⟩
    have hne12 : i1 ≠ i2 := fun heq => hi2a (heq ▸ hi1a)
    have hmem1 : tourEdge hn2 π i1 ∈ (tourEdgeSet hn2 π).filter (fun e => e.crosses S) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [tourEdge, UEdge.crosses_ofNe]; exact Or.inl ⟨hi1a, hi1b⟩
    have hmem2 : tourEdge hn2 π i2 ∈ (tourEdgeSet hn2 π).filter (fun e => e.crosses S) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [tourEdge, UEdge.crosses_ofNe]; exact Or.inr ⟨hi2b, hi2a⟩
    have hcard : 2 ≤ ((tourEdgeSet hn2 π).filter (fun e => e.crosses S)).card := by
      have hsub : ({tourEdge hn2 π i1, tourEdge hn2 π i2} : Finset (UEdge n)) ⊆
          (tourEdgeSet hn2 π).filter (fun e => e.crosses S) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      have hpair : ({tourEdge hn2 π i1, tourEdge hn2 π i2} : Finset (UEdge n)).card = 2 :=
        Finset.card_pair (fun h => hne12 (hinj h))
      exact hpair ▸ Finset.card_le_card hsub
    exact_mod_cast hcard

/-- A **`T`-join** for a vertex subset `T : Finset (Fin n)` is an edge subset `J` whose
odd-degree vertices coincide exactly with `T`. -/
def IsTJoin {n : Nat} (T : Finset (Fin n)) (J : Finset (UEdge n)) : Prop :=
  oddDegVerts J = T

/-- **`Edmonds–Johnson '73` Odd-Cut `T`-Join Dominant Polyhedron (`InTJoinDominant`):**
nonnegative edge weights `y` satisfying `y(δ(S)) ≥ 1` for every `T`-odd cut `S`
(`Odd (S ∩ T).card`). -/
def InTJoinDominant (n : Nat) (T : Finset (Fin n)) (y : UEdge n → ℚ) : Prop :=
  (∀ e : UEdge n, 0 ≤ y e) ∧
  (∀ S : Finset (Fin n), Odd (S ∩ T).card → 1 ≤ cutVal y S)

/-- Every integral `T`-join crosses every `T`-odd cut an odd number of times, hence belongs to
`InTJoinDominant n T`. -/
theorem tJoin_in_tJoinDominant {n : Nat} {T : Finset (Fin n)} {J : Finset (UEdge n)}
    (hJ : IsTJoin T J) :
    InTJoinDominant n T (edgeSetVec J) := by
  refine ⟨fun e => by unfold edgeSetVec; split_ifs <;> norm_num, fun S hodd => ?_⟩
  rw [cutVal_edgeSetVec]
  rw [← hJ, oddDegVerts_cut_parity] at hodd
  rcases hodd with ⟨k, hk⟩
  have h1 : 1 ≤ (J.filter (fun e => e.crosses S)).card := by omega
  exact_mod_cast h1

/-- **`Wolsey '80` Half-Held–Karp `T`-Join Feasibility (`half_heldKarp_in_tJoinDominant`):**
for any Held–Karp point `x ∈ InHeldKarp n` and any even terminal set `T` (`Even T.card`),
`(1 / 2) • x` lies inside the `Edmonds–Johnson '73` `T`-join dominant polyhedron. -/
theorem half_heldKarp_in_tJoinDominant {n : Nat} {x : UEdge n → ℚ} (hx : InHeldKarp n x)
    {T : Finset (Fin n)} (hT : Even T.card) :
    InTJoinDominant n T (fun e => (1 / 2 : ℚ) * x e) := by
  refine ⟨fun e => mul_nonneg (by norm_num) (hx.1 e), fun S hodd => ?_⟩
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hodd
  have hproper : S ≠ Finset.univ := by
    intro hU
    subst hU
    rw [Finset.univ_inter] at hodd
    exact Nat.not_odd_iff_even.mpr hT hodd
  rw [cutVal_smul]
  have hcut : 2 ≤ cutVal x S := hx.2.2 S hne hproper
  linarith

/-- Nonnegative `T`-odd cut packing dual feasible for symmetric cost `c`. -/
def IsTOddCutPacking {n : Nat} (c : SymCost n) (T : Finset (Fin n))
    (π : Finset (Fin n) → ℚ) : Prop :=
  (∀ S : Finset (Fin n), 0 ≤ π S) ∧
  (∀ S : Finset (Fin n), ¬ Odd (S ∩ T).card → π S = 0) ∧
  (∀ e : UEdge n, (∑ S : Finset (Fin n), if e.crosses S then π S else 0) ≤ c.w e.u e.v)

/-- **Weak Duality for `Edmonds–Johnson '73` `T`-Odd Cut Packings (`tJoin_dual_weak_duality`):**
every feasible `T`-odd cut packing `π` lower-bounds `lpCost c y` for every `y ∈ InTJoinDominant`
and lower-bounds `edgeSetCost c J` for every `T`-join `J`. -/
theorem tJoin_dual_weak_duality {n : Nat} (c : SymCost n) {T : Finset (Fin n)}
    {π : Finset (Fin n) → ℚ} (hπ : IsTOddCutPacking c T π) :
    (∀ y : UEdge n → ℚ, InTJoinDominant n T y → ∑ S : Finset (Fin n), π S ≤ lpCost c y) ∧
    (∀ J : Finset (UEdge n), IsTJoin T J → ∑ S : Finset (Fin n), π S ≤ edgeSetCost c J) := by
  have hmain : ∀ y : UEdge n → ℚ, InTJoinDominant n T y →
      ∑ S : Finset (Fin n), π S ≤ lpCost c y := by
    intro y hy
    calc ∑ S : Finset (Fin n), π S
        ≤ ∑ S : Finset (Fin n), π S * cutVal y S := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases ho : Odd (S ∩ T).card
          · have h1 : 1 ≤ cutVal y S := hy.2 S ho
            nlinarith [hπ.1 S]
          · rw [hπ.2.1 S ho]; simp
      _ = ∑ S : Finset (Fin n), ∑ e : UEdge n, (if e.crosses S then π S * y e else 0) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          unfold cutVal; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      _ = ∑ e : UEdge n, (∑ S : Finset (Fin n), if e.crosses S then π S else 0) * y e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      _ ≤ ∑ e : UEdge n, c.w e.u e.v * y e := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hπ.2.2 e) (hy.1 e)
  exact ⟨hmain, fun J hJ => by rw [← lpCost_edgeSetVec]; exact hmain _ (tJoin_in_tJoinDominant hJ)⟩

/-- Dominance by a convex combination of edge subsets satisfying a predicate `P`. -/
def DominatedByConvexHull {n : Nat} (P : Finset (UEdge n) → Prop) (y : UEdge n → ℚ) : Prop :=
  ∃ (k : Nat) (lam : Fin k → ℚ) (Fs : Fin k → Finset (UEdge n)),
    (∀ i, 0 ≤ lam i) ∧ (∑ i : Fin k, lam i = 1) ∧ (∀ i, P (Fs i)) ∧
    (∀ e : UEdge n, (∑ i : Fin k, lam i * edgeSetVec (Fs i) e) ≤ y e)

/-- **Extreme-Point Cost Extraction (`dominatedByConvexHull_min_witness`):**
whenever a nonnegative cost `c` is evaluated on a point `y` dominated by a convex combination of
`P`-valid edge subsets, there exists an integral `F` satisfying `P F` with
`edgeSetCost c F ≤ lpCost c y`. -/
theorem dominatedByConvexHull_min_witness {n : Nat} (c : SymCost n)
    {P : Finset (UEdge n) → Prop} {y : UEdge n → ℚ}
    (hdom : DominatedByConvexHull P y) :
    ∃ F : Finset (UEdge n), P F ∧ edgeSetCost c F ≤ lpCost c y := by
  rcases hdom with ⟨k, lam, Fs, hlam, hsum1, hP, hle⟩
  have havg : (∑ i : Fin k, lam i * edgeSetCost c (Fs i)) ≤ lpCost c y := by
    calc ∑ i : Fin k, lam i * edgeSetCost c (Fs i)
        = ∑ i : Fin k, lam i * lpCost c (edgeSetVec (Fs i)) :=
          Finset.sum_congr rfl fun i _ => by rw [lpCost_edgeSetVec]
      _ = ∑ i : Fin k, ∑ e : UEdge n, c.w e.u e.v * (lam i * edgeSetVec (Fs i) e) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold lpCost; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e : UEdge n, c.w e.u e.v * (∑ i : Fin k, lam i * edgeSetVec (Fs i) e) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]
      _ ≤ ∑ e : UEdge n, c.w e.u e.v * y e :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hle e) (c.nonneg e.u e.v)
  by_contra hnone
  push Not at hnone
  have hstrict : lpCost c y < ∑ i : Fin k, lam i * edgeSetCost c (Fs i) := by
    have hkpos : ∃ i₀ : Fin k, 0 < lam i₀ := by
      by_contra hzero
      push Not at hzero
      have h0 : ∑ i : Fin k, lam i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hzero i) (hlam i)
      linarith
    rcases hkpos with ⟨i₀, hi₀⟩
    have hlt_all : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        lam i * lpCost c y ≤ lam i * edgeSetCost c (Fs i) := fun i _ =>
      mul_le_mul_of_nonneg_left (le_of_lt (hnone (Fs i) (hP i))) (hlam i)
    have hlt_i0 : lam i₀ * lpCost c y < lam i₀ * edgeSetCost c (Fs i₀) :=
      mul_lt_mul_of_pos_left (hnone (Fs i₀) (hP i₀)) hi₀
    have hsum_lt := Finset.sum_lt_sum hlt_all ⟨i₀, Finset.mem_univ _, hlt_i0⟩
    rw [← Finset.sum_mul, hsum1, one_mul] at hsum_lt
    exact hsum_lt
  linarith

/-- Convex-hull extraction specialized to `Edmonds–Johnson '73` `T`-joins. -/
theorem tJoin_convex_hull_min_witness {n : Nat} (c : SymCost n) (T : Finset (Fin n))
    {y : UEdge n → ℚ} (hdom : DominatedByConvexHull (IsTJoin T) y) :
    ∃ J : Finset (UEdge n), IsTJoin T J ∧ edgeSetCost c J ≤ lpCost c y :=
  dominatedByConvexHull_min_witness c hdom

/-- Spanning-tree predicate on undirected edge subsets of `Fin n`: `n - 1` edges crossing every
nonempty proper vertex cut. -/
def IsSpanningTree {n : Nat} (T_tree : Finset (UEdge n)) : Prop :=
  T_tree.card = n - 1 ∧
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    1 ≤ (T_tree.filter (fun e => e.crosses S)).card

/-- Convex-hull extraction specialized to spanning trees. -/
theorem spanningTree_convex_hull_min_witness {n : Nat} (c : SymCost n)
    {z : UEdge n → ℚ} (hdom : DominatedByConvexHull IsSpanningTree z) :
    ∃ T_tree : Finset (UEdge n), IsSpanningTree T_tree ∧ edgeSetCost c T_tree ≤ lpCost c z :=
  dominatedByConvexHull_min_witness c hdom

/-- **`T`-Join / Edmonds Blossom `CG`-Rank-`1` Bridge (`tJoin_blossom_cgRank_one_bridge`):**
unites `half_heldKarp_in_tJoinDominant` (`T = Finset.univ` on `K_{2n}`) directly with
`RothvossMatchingPolytopeEFLBCore.blossomCutIneq_in_cgClosure_one` and the exact `K_6` `CG`-rank-`1`
separation `fracMatchingSystem_cgRank_eq_one_K6`. -/
theorem tJoin_blossom_cgRank_one_bridge (n : Nat) :
    (∀ x : UEdge (2 * n) → ℚ, InHeldKarp (2 * n) x →
      InTJoinDominant (2 * n) Finset.univ (fun e => (1 / 2 : ℚ) * x e)) ∧
    (∀ U : Finset (Fin (2 * n)), Odd U.card →
      PNP.ChvatalGomoryRankCore.CGClosure 1
        (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem n)
        (PNP.RothvossMatchingPolytopeEFLBCore.blossomCutIneq n U)) ∧
    (PNP.ChvatalGomoryRankCore.CGPolytope 0
        (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
        PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf ∧
      ¬ PNP.ChvatalGomoryRankCore.CGPolytope 1
        (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
        PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf) := by
  have heven : Even (Finset.univ : Finset (Fin (2 * n))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact ⟨n, by ring⟩
  have hk6 := PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem_cgRank_eq_one_K6
  exact ⟨fun x hx => half_heldKarp_in_tJoinDominant hx heven,
    fun U hodd => PNP.RothvossMatchingPolytopeEFLBCore.blossomCutIneq_in_cgClosure_one n U hodd,
    ⟨hk6.1, hk6.2.2⟩⟩

end EdgeAlgebraAndPolyhedra

/-! ## Section 2: `Wolsey '80` / `Shmoys–Williamson '90` `3/2` Upper Bound & Metric Shortcutting -/

section WolseyAndShmoysWilliamson

/-- Open path cost of a vertex list `w` (summing consecutive step weights). -/
def pathLen {n : Nat} (c : SymCost n) : List (Fin n) → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => c.w a b + pathLen c (b :: rest)

/-- Last vertex of a list with explicit fallback head `a`. -/
def lastWithHead {α : Type*} (a : α) : List α → α
  | [] => a
  | b :: rest => lastWithHead b rest

/-- Closed cyclic walk cost of a nonempty list `w = a :: rest`: `pathLen c w + c(last, head)`. -/
def closedWalkLen {n : Nat} (c : SymCost n) : List (Fin n) → ℚ
  | [] => 0
  | a :: rest => pathLen c (a :: rest) + c.w (lastWithHead a rest) a

private theorem lastWithHead_append_singleton {α : Type*} (a x : α) (l : List α) :
    lastWithHead a (l ++ [x]) = x := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih => exact ih b

private theorem lastWithHead_append_cons {α : Type*} (a b : α) (l₁ l₂ : List α) :
    lastWithHead a (l₁ ++ b :: l₂) = lastWithHead b l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons c rest ih => exact ih c

private theorem pathLen_append_singleton {n : Nat} (c : SymCost n) (a x : Fin n)
    (l : List (Fin n)) :
    pathLen c (a :: (l ++ [x])) = pathLen c (a :: l) + c.w (lastWithHead a l) x := by
  induction l generalizing a with
  | nil => simp [pathLen, lastWithHead]
  | cons b rest ih =>
      simp only [List.cons_append, pathLen, lastWithHead]
      linarith [ih b]

private theorem pathLen_skip_middle_le {n : Nat} {c : SymCost n} (hm : IsMetricCost c)
    (l₁ : List (Fin n)) (x : Fin n) (l₂ : List (Fin n)) :
    pathLen c (l₁ ++ l₂) ≤ pathLen c (l₁ ++ x :: l₂) := by
  induction l₁ with
  | nil =>
      cases l₂ with
      | nil => simp [pathLen]
      | cons b rest =>
          simp only [List.nil_append, pathLen]
          linarith [c.nonneg x b]
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases l₂ with
          | nil =>
              simp only [List.cons_append, List.nil_append, pathLen]
              linarith [c.nonneg a x]
          | cons b rest' =>
              simp only [List.cons_append, List.nil_append, pathLen]
              linarith [hm a x b]
      | cons b rest' =>
          simp only [List.cons_append, pathLen] at ih ⊢
          linarith

/-- Deleting an internal or trailing element from a closed walk of length `≥ 2` never increases
`closedWalkLen` under `IsMetricCost`. -/
theorem closedWalkLen_skip_le {n : Nat} {c : SymCost n} (hm : IsMetricCost c)
    (a : Fin n) (l₁ : List (Fin n)) (x : Fin n) (l₂ : List (Fin n)) :
    closedWalkLen c (a :: (l₁ ++ l₂)) ≤ closedWalkLen c (a :: (l₁ ++ x :: l₂)) := by
  cases l₂ with
  | nil =>
      simp only [closedWalkLen, List.append_nil]
      rw [lastWithHead_append_singleton, pathLen_append_singleton]
      linarith [hm (lastWithHead a l₁) x a]
  | cons b rest =>
      simp only [closedWalkLen]
      have hl1 : lastWithHead a (l₁ ++ b :: rest) = lastWithHead b rest :=
        lastWithHead_append_cons a b l₁ rest
      have hl2 : lastWithHead a (l₁ ++ x :: b :: rest) = lastWithHead b rest := by
        rw [show l₁ ++ x :: b :: rest = (l₁ ++ [x]) ++ b :: rest by simp]
        exact lastWithHead_append_cons a b (l₁ ++ [x]) rest
      rw [hl1, hl2]
      have hp := pathLen_skip_middle_le hm (a :: l₁) x (b :: rest)
      simp only [List.cons_append] at hp
      linarith

/-- **Metric Eulerian Shortcutting Theorem (`metric_shortcut_le`):**
under `IsMetricCost c`, any nonempty closed walk `w` visiting every vertex of `Fin n` can be
shortcut to a duplicate-free Hamiltonian cycle list `t` of length `n` visiting every vertex with
`closedWalkLen c t ≤ closedWalkLen c w`. -/
theorem metric_shortcut_le {n : Nat} {c : SymCost n} (hm : IsMetricCost c)
    (w : List (Fin n)) (hne : w ≠ []) (hcov : ∀ v : Fin n, v ∈ w) :
    ∃ t : List (Fin n), t.Nodup ∧ t.length = n ∧ (∀ v : Fin n, v ∈ t) ∧
      closedWalkLen c t ≤ closedWalkLen c w := by
  have haux : ∀ (m : Nat) (w : List (Fin n)), w.length ≤ m → w ≠ [] → (∀ v : Fin n, v ∈ w) →
      ∃ t : List (Fin n), t.Nodup ∧ (∀ v : Fin n, v ∈ t) ∧
        closedWalkLen c t ≤ closedWalkLen c w := by
    intro m
    induction m with
    | zero =>
        intro w hlen hne'
        cases w with
        | nil => exact absurd rfl hne'
        | cons _ _ => simp at hlen
    | succ m ih =>
        intro w hlen hne' hcov'
        by_cases hnd : w.Nodup
        · exact ⟨w, hnd, hcov', le_rfl⟩
        · cases w with
          | nil => exact absurd rfl hne'
          | cons a rest =>
              have hdup : ∃ l₁ x l₂, rest = l₁ ++ x :: l₂ ∧ (x = a ∨ x ∈ l₁) := by
                have hgo : ∀ (pref suf : List (Fin n)),
                    pref.Nodup → ¬ (pref ++ suf).Nodup →
                    ∃ l₁ x l₂, suf = l₁ ++ x :: l₂ ∧ x ∈ pref ++ l₁ := by
                  intro pref suf
                  induction suf generalizing pref with
                  | nil => intro h1 h2; simp at h2; exact absurd h1 h2
                  | cons y ys ihs =>
                      intro h1 h2
                      by_cases hy : y ∈ pref
                      · exact ⟨[], y, ys, rfl, by simpa using hy⟩
                      · have h1' : (pref ++ [y]).Nodup := by
                          rw [List.nodup_append]
                          refine ⟨h1, List.nodup_singleton y, fun u hu v hv heq => ?_⟩
                          simp at hv; subst hv; subst heq; exact hy hu
                        have h2' : ¬ ((pref ++ [y]) ++ ys).Nodup := by simpa using h2
                        rcases ihs (pref ++ [y]) h1' h2' with ⟨l₁, x, l₂, hys, hx⟩
                        refine ⟨y :: l₁, x, l₂, by simp [hys], ?_⟩
                        simpa [List.append_assoc] using hx
                rcases hgo [a] rest (List.nodup_singleton a) (by simpa using hnd) with
                  ⟨l₁, x, l₂, hrest, hx⟩
                exact ⟨l₁, x, l₂, hrest, by simpa using hx⟩
              rcases hdup with ⟨l₁, x, l₂, hrest, hx⟩
              subst hrest
              let w' : List (Fin n) := a :: (l₁ ++ l₂)
              have hlen' : w'.length ≤ m := by
                dsimp [w']
                simp only [List.length_cons, List.length_append] at hlen ⊢
                omega
              have hcov'' : ∀ v : Fin n, v ∈ w' := by
                intro v
                have hv := hcov' v
                simp only [w', List.mem_cons, List.mem_append] at hv ⊢
                rcases hv with rfl | h1 | rfl | h2
                · exact Or.inl rfl
                · exact Or.inr (Or.inl h1)
                · rcases hx with rfl | hx1
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl hx1)
                · exact Or.inr (Or.inr h2)
              rcases ih w' hlen' (by simp [w']) hcov'' with ⟨t, htnd, htcov, htlen⟩
              exact ⟨t, htnd, htcov, le_trans htlen (closedWalkLen_skip_le hm a l₁ x l₂)⟩
  rcases haux w.length w le_rfl hne hcov with ⟨t, htnd, htcov, htlen⟩
  have htlen_n : t.length = n := by
    have hto : t.toFinset = Finset.univ := by ext v; simp [htcov v]
    have hc := List.toFinset_card_of_nodup htnd
    rw [hto, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  exact ⟨t, htnd, htlen_n, htcov, htlen⟩

/-- **Parity Cancellation of Spanning Tree + `T`-Join (`even_total_deg_tree_plus_tJoin`):**
for any edge set `T_tree` and any `oddDegVerts T_tree`-join `J`, every vertex has even total
degree in the multigraph union `T_tree ⊎ J`. -/
theorem even_total_deg_tree_plus_tJoin {n : Nat} (T_tree J : Finset (UEdge n))
    (hJ : IsTJoin (oddDegVerts T_tree) J) (v : Fin n) :
    Even (edgeDeg T_tree v + edgeDeg J v) := by
  have hiff : Odd (edgeDeg J v) ↔ Odd (edgeDeg T_tree v) := by
    have hv : v ∈ oddDegVerts J ↔ v ∈ oddDegVerts T_tree := by rw [hJ]
    simpa [oddDegVerts] using hv
  by_cases ho : Odd (edgeDeg T_tree v)
  · exact Odd.add_odd ho (hiff.mpr ho)
  · exact Even.add (Nat.not_odd_iff_even.mp ho)
      (Nat.not_odd_iff_even.mp (fun h => ho (hiff.mp h)))

/-- **`Wolsey '80` / `Shmoys–Williamson '90` `3/2` Held–Karp Upper Bound
(`wolsey80_mst_plus_tjoin_le_three_halves_hk`):**
given `n ≥ 2`, `IsMetricCost c`, `x ∈ InHeldKarp n`, a spanning tree `T_tree` with
`c(T_tree) ≤ ((n - 1) / n) · cᵀx`, and an `oddDegVerts T_tree`-join `J` with
`c(J) ≤ (1 / 2) · cᵀx`:
1. Every vertex has even total degree in `T_tree ⊎ J`;
2. `c(T_tree) + c(J) ≤ ((3n - 2) / (2n)) · cᵀx ≤ (3 / 2) · cᵀx`;
3. Any closed Eulerian walk `w` traversing `T_tree ⊎ J` of length `≤ c(T_tree) + c(J)` shortcuts
   under `IsMetricCost c` to a Hamiltonian cycle of length
   `≤ ((3n - 2) / (2n)) · cᵀx ≤ (3 / 2) · cᵀx`. -/
theorem wolsey80_mst_plus_tjoin_le_three_halves_hk {n : Nat} (hn : 2 ≤ n)
    {c : SymCost n} (hm : IsMetricCost c) {x : UEdge n → ℚ} (hx : InHeldKarp n x)
    {T_tree J : Finset (UEdge n)} (hJ : IsTJoin (oddDegVerts T_tree) J)
    (hT_cost : edgeSetCost c T_tree ≤ (((n : ℚ) - 1) / (n : ℚ)) * lpCost c x)
    (hJ_cost : edgeSetCost c J ≤ (1 / 2 : ℚ) * lpCost c x) :
    (∀ v : Fin n, Even (edgeDeg T_tree v + edgeDeg J v)) ∧
    edgeSetCost c T_tree + edgeSetCost c J ≤
      ((3 * (n : ℚ) - 2) / (2 * (n : ℚ))) * lpCost c x ∧
    edgeSetCost c T_tree + edgeSetCost c J ≤ (3 / 2 : ℚ) * lpCost c x ∧
    (∀ w : List (Fin n), w ≠ [] → (∀ v : Fin n, v ∈ w) →
      closedWalkLen c w ≤ edgeSetCost c T_tree + edgeSetCost c J →
      ∃ t : List (Fin n), t.Nodup ∧ t.length = n ∧ (∀ v : Fin n, v ∈ t) ∧
        closedWalkLen c t ≤ (3 / 2 : ℚ) * lpCost c x) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hlp : 0 ≤ lpCost c x := lpCost_nonneg c hx.1
  have hcoeff : (((n : ℚ) - 1) / (n : ℚ)) + (1 / 2 : ℚ) =
      (3 * (n : ℚ) - 2) / (2 * (n : ℚ)) := by
    field_simp [ne_of_gt hn_pos]; ring
  have hbound1 : edgeSetCost c T_tree + edgeSetCost c J ≤
      ((3 * (n : ℚ) - 2) / (2 * (n : ℚ))) * lpCost c x := by
    rw [← hcoeff, add_mul]; linarith
  have hcoeff_le : (3 * (n : ℚ) - 2) / (2 * (n : ℚ)) ≤ (3 / 2 : ℚ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hbound2 : edgeSetCost c T_tree + edgeSetCost c J ≤ (3 / 2 : ℚ) * lpCost c x :=
    le_trans hbound1 (mul_le_mul_of_nonneg_right hcoeff_le hlp)
  refine ⟨even_total_deg_tree_plus_tJoin T_tree J hJ, hbound1, hbound2, ?_⟩
  intro w hne hcov hw
  rcases metric_shortcut_le hm w hne hcov with ⟨t, hnd, hlen, htcov, htlen⟩
  exact ⟨t, hnd, hlen, htcov, le_trans htlen (le_trans hw hbound2)⟩

/-- **`Shmoys–Williamson '90` Splitting-Off Cost Monotonicity
(`shmoys_williamson90_splitting_off_monotone`):**
under `IsMetricCost c`, splitting off `δ ≥ 0` flow through vertex `v` from `{u, v}` and `{v, z}`
onto the shortcut edge `{u, z}` never increases the LP objective cost. -/
theorem shmoys_williamson90_splitting_off_monotone {n : Nat} {c : SymCost n}
    (hm : IsMetricCost c) (u v z : Fin n) {δ : ℚ} (hδ : 0 ≤ δ) :
    δ * c.w u z ≤ δ * c.w u v + δ * c.w v z := by
  have htri := hm u v z
  nlinarith

end WolseyAndShmoysWilliamson

/-! ## Section 3: Exact Subdivided-`K_{2,3}` (`G_k`) `4/3` Gap & Non-Metric `G_2` Counterexample -/

section SubdividedK23AndNonMetricCatch8

/-- Track index `r ∈ {0, 1, 2}` of a vertex `v : Fin (3 * (k + 1))` in `G_k`. -/
def gkTrack (k : Nat) (v : Fin (3 * (k + 1))) : Nat := v.val / (k + 1)

/-- Position index `p ∈ {0, ..., k}` along its track for vertex `v : Fin (3 * (k + 1))` in `G_k`. -/
def gkPos (k : Nat) (v : Fin (3 * (k + 1))) : Nat := v.val % (k + 1)

/-- Construct vertex `(r, p)` of `G_k` (`r < 3`, `p ≤ k`). -/
def gkVert (k : Nat) (r p : Nat) (hr : r < 3) (hp : p ≤ k) : Fin (3 * (k + 1)) :=
  ⟨r * (k + 1) + p, by nlinarith⟩

/-- Track recovery for `gkVert`. -/
theorem gkTrack_gkVert (k r p : Nat) (hr : r < 3) (hp : p ≤ k) :
    gkTrack k (gkVert k r p hr hp) = r := by
  change (r * (k + 1) + p) / (k + 1) = r
  have hpos : 0 < k + 1 := Nat.succ_pos k
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega : p < k + 1),
    Nat.zero_add]

/-- Position recovery for `gkVert`. -/
theorem gkPos_gkVert (k r p : Nat) (hr : r < 3) (hp : p ≤ k) :
    gkPos k (gkVert k r p hr hp) = p := by
  change (r * (k + 1) + p) % (k + 1) = p
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : p < k + 1)]

/-- Every vertex of `G_k` has track `< 3`. -/
theorem gkTrack_lt_three (k : Nat) (v : Fin (3 * (k + 1))) : gkTrack k v < 3 := by
  unfold gkTrack
  exact Nat.div_lt_of_lt_mul (by linarith [v.isLt])

/-- Position bound `gkPos k v ≤ k`. -/
theorem gkPos_le_k (k : Nat) (v : Fin (3 * (k + 1))) : gkPos k v ≤ k := by
  have h : v.val % (k + 1) < k + 1 := Nat.mod_lt v.val (by omega)
  change v.val % (k + 1) ≤ k
  omega

/-- Reconstruction of a `G_k` vertex from its track and position. -/
theorem gkVert_eta (k : Nat) (v : Fin (3 * (k + 1))) :
    gkVert k (gkTrack k v) (gkPos k v) (gkTrack_lt_three k v) (gkPos_le_k k v) = v := by
  apply Fin.ext
  dsimp [gkVert, gkTrack, gkPos]
  have h := Nat.div_add_mod v.val (k + 1)
  linarith

/-- Adjacency predicate of `G_k`: three `k`-edge paths connecting two `K_3` end triangles. -/
def gkAdj (k : Nat) (u v : Fin (3 * (k + 1))) : Bool :=
  let r1 := gkTrack k u; let p1 := gkPos k u
  let r2 := gkTrack k v; let p2 := gkPos k v
  (r1 == r2 && (p1 + 1 == p2 || p2 + 1 == p1)) ||
  (r1 != r2 && ((p1 == 0 && p2 == 0) || (p1 == k && p2 == k)))

/-- Symmetry of `gkAdj`. -/
theorem gkAdj_symm (k : Nat) (u v : Fin (3 * (k + 1))) : gkAdj k u v = gkAdj k v u := by
  apply Bool.eq_iff_iff.mpr
  simp only [gkAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor <;> intro h <;> rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl ⟨h3, h2⟩⟩
  · exact Or.inr ⟨h1.symm, Or.inr ⟨h3, h2⟩⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl ⟨h3, h2⟩⟩
  · exact Or.inr ⟨h1.symm, Or.inr ⟨h3, h2⟩⟩

/-- Closed-form integer shortest-path distance in `G_k`. -/
def gkMetricDist (k : Nat) (u v : Fin (3 * (k + 1))) : Nat :=
  let r1 := gkTrack k u; let p1 := gkPos k u
  let r2 := gkTrack k v; let p2 := gkPos k v
  if r1 = r2 then (if p1 ≤ p2 then p2 - p1 else p1 - p2)
  else min (p1 + p2 + 1) ((k - p1) + (k - p2) + 1)

/-- Shortest-path metric cost structure `gkMetricCost k` on `G_k`. -/
def gkMetricCost (k : Nat) : SymCost (3 * (k + 1)) where
  w u v := (gkMetricDist k u v : ℚ)
  diag_zero v := by simp [gkMetricDist]
  symm u v := by
    unfold gkMetricDist; dsimp only
    by_cases hr : gkTrack k u = gkTrack k v
    · simp only [hr, ↓reduceIte, eq_comm]
      by_cases hp : gkPos k u ≤ gkPos k v
      · by_cases heq : gkPos k u = gkPos k v
        · simp [heq]
        · have hlt : ¬ (gkPos k v ≤ gkPos k u) := by omega
          simp [hp, hlt]
      · have hle : gkPos k v ≤ gkPos k u := by omega
        simp [hp, hle]
    · have hr' : gkTrack k v ≠ gkTrack k u := Ne.symm hr
      simp only [hr, hr', ↓reduceIte]
      have h1 : gkPos k u + gkPos k v + 1 = gkPos k v + gkPos k u + 1 := by omega
      have h2 : k - gkPos k u + (k - gkPos k v) + 1 = k - gkPos k v + (k - gkPos k u) + 1 := by
        omega
      rw [h1, h2]
  nonneg u v := Nat.cast_nonneg _

/-- **`gkMetricCost k` Satisfies the Exact Triangle Inequality (`gkMetricCost_isMetric`):**
proved unconditionally for every `k : Nat`. -/
theorem gkMetricCost_isMetric (k : Nat) : IsMetricCost (gkMetricCost k) := by
  intro u v z
  change (gkMetricDist k u z : ℚ) ≤ (gkMetricDist k u v : ℚ) + (gkMetricDist k v z : ℚ)
  exact_mod_cast (show gkMetricDist k u z ≤ gkMetricDist k u v + gkMetricDist k v z by
    have hpu := gkPos_le_k k u
    have hpv := gkPos_le_k k v
    have hpz := gkPos_le_k k z
    unfold gkMetricDist; dsimp only
    by_cases h1 : gkTrack k u = gkTrack k v <;>
    by_cases h2 : gkTrack k v = gkTrack k z <;>
    by_cases h3 : gkTrack k u = gkTrack k z
    · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · exact absurd (h1.trans h2) h3
    · exact absurd (h1.symm.trans h3) h2
    · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · exact absurd (h3.trans h2.symm) h1
    · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> omega
    · simp only [h1, h2, h3, ↓reduceIte]; omega)

/-- Every distinct pair of vertices in `G_k` has shortest-path distance at least `1`. -/
theorem gkMetricDist_ge_one_of_ne (k : Nat) {u v : Fin (3 * (k + 1))} (hne : u ≠ v) :
    1 ≤ gkMetricDist k u v := by
  unfold gkMetricDist; dsimp only
  by_cases hr : gkTrack k u = gkTrack k v
  · simp only [hr, ↓reduceIte]
    have hne_p : gkPos k u ≠ gkPos k v := by
      intro hp; apply hne
      rw [← gkVert_eta k u, ← gkVert_eta k v]
      apply Fin.ext; dsimp [gkVert]; rw [hr, hp]
    split_ifs <;> omega
  · simp only [hr, ↓reduceIte]; omega

/-- Canonical fractional Held–Karp solution `gkLP k` on `G_k`: `1` on all `3k` path edges,
`1/2` on all `6` triangle edges, and `0` on all non-edges. -/
def gkLP (k : Nat) (e : UEdge (3 * (k + 1))) : ℚ :=
  let r1 := gkTrack k e.u; let p1 := gkPos k e.u
  let r2 := gkTrack k e.v; let p2 := gkPos k e.v
  if r1 = r2 ∧ (p1 + 1 = p2 ∨ p2 + 1 = p1) then 1
  else if r1 ≠ r2 ∧ ((p1 = 0 ∧ p2 = 0) ∨ (p1 = k ∧ p2 = k)) then (1 / 2 : ℚ)
  else 0

private def gkTrackEdge (k : Nat) (r : Nat) (hr : r < 3) (j : Nat) (hj : j < k) :
    UEdge (3 * (k + 1)) :=
  ⟨(gkVert k r j hr (by omega), gkVert k r (j + 1) hr (by omega)), by
    change r * (k + 1) + j < r * (k + 1) + (j + 1); omega⟩

private def gkLeftTriEdge (k : Nat) (r1 r2 : Nat) (h1 : r1 < 3) (h2 : r2 < 3) (hlt : r1 < r2) :
    UEdge (3 * (k + 1)) :=
  ⟨(gkVert k r1 0 h1 (Nat.zero_le k), gkVert k r2 0 h2 (Nat.zero_le k)), by
    change r1 * (k + 1) + 0 < r2 * (k + 1) + 0; nlinarith⟩

private def gkRightTriEdge (k : Nat) (r1 r2 : Nat) (h1 : r1 < 3) (h2 : r2 < 3) (hlt : r1 < r2) :
    UEdge (3 * (k + 1)) :=
  ⟨(gkVert k r1 k h1 le_rfl, gkVert k r2 k h2 le_rfl), by
    change r1 * (k + 1) + k < r2 * (k + 1) + k; nlinarith⟩

private theorem fin_val_of_track_pos (k : Nat) (u : Fin (3 * (k + 1))) :
    gkTrack k u * (k + 1) + gkPos k u = u.val := by
  dsimp [gkTrack, gkPos]
  have h := Nat.div_add_mod u.val (k + 1)
  linarith

private theorem eq_gkVert_of_track_pos {k r p : Nat} {hr : r < 3} {hp : p ≤ k}
    {u : Fin (3 * (k + 1))} (ht : gkTrack k u = r) (hpos : gkPos k u = p) :
    u = gkVert k r p hr hp := by
  apply Fin.ext
  dsimp [gkVert]
  rw [← ht, ← hpos, fin_val_of_track_pos]

private theorem gkEdge_order (k : Nat) (e : UEdge (3 * (k + 1))) :
    gkTrack k e.u ≤ gkTrack k e.v ∧
    (gkTrack k e.u = gkTrack k e.v → gkPos k e.u < gkPos k e.v) := by
  have hu_eq := Nat.div_add_mod e.u.val (k + 1)
  have hv_eq := Nat.div_add_mod e.v.val (k + 1)
  have hlt_e : e.u.val < e.v.val := e.lt
  have hmu : e.u.val % (k + 1) < k + 1 := Nat.mod_lt e.u.val (by omega)
  have hmv : e.v.val % (k + 1) < k + 1 := Nat.mod_lt e.v.val (by omega)
  change e.u.val / (k + 1) ≤ e.v.val / (k + 1) ∧
    (e.u.val / (k + 1) = e.v.val / (k + 1) → e.u.val % (k + 1) < e.v.val % (k + 1))
  constructor
  · by_contra hgt; push Not at hgt
    have hmul : (k + 1) * (e.v.val / (k + 1) + 1) ≤ (k + 1) * (e.u.val / (k + 1)) :=
      Nat.mul_le_mul_left _ hgt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · intro hEq; rw [hEq] at hu_eq; omega

/-- Complete classification of every `G_k`-adjacent canonical edge `e : UEdge (3 * (k + 1))`. -/
private theorem gkAdj_edge_classify (k : Nat) (e : UEdge (3 * (k + 1)))
    (hadj : gkAdj k e.u e.v = true) :
    (∃ (r : Nat) (hr : r < 3) (j : Nat) (hj : j < k), e = gkTrackEdge k r hr j hj) ∨
    (∃ (r1 r2 : Nat) (h1 : r1 < 3) (h2 : r2 < 3) (hlt : r1 < r2),
      e = gkLeftTriEdge k r1 r2 h1 h2 hlt ∨ e = gkRightTriEdge k r1 r2 h1 h2 hlt) := by
  have hord := gkEdge_order k e
  have htu := gkTrack_lt_three k e.u; have htv := gkTrack_lt_three k e.v
  have hpu := gkPos_le_k k e.u; have hpv := gkPos_le_k k e.v
  have hvu := fin_val_of_track_pos k e.u; have hvv := fin_val_of_track_pos k e.v
  unfold gkAdj at hadj; dsimp only at hadj
  by_cases hteq : gkTrack k e.u = gkTrack k e.v
  · left
    have hstep : gkPos k e.u + 1 = gkPos k e.v := by
      simp [hteq] at hadj; have := hord.2 hteq; omega
    refine ⟨gkTrack k e.u, htu, gkPos k e.u, by omega, ?_⟩
    apply Subtype.ext; apply Prod.ext
    · apply Fin.ext
      change e.u.val = gkTrack k e.u * (k + 1) + gkPos k e.u
      exact hvu.symm
    · apply Fin.ext
      change e.v.val = gkTrack k e.u * (k + 1) + (gkPos k e.u + 1)
      rw [hteq, hstep]; exact hvv.symm
  · right
    have hlt_tr : gkTrack k e.u < gkTrack k e.v := lt_of_le_of_ne hord.1 hteq
    refine ⟨gkTrack k e.u, gkTrack k e.v, htu, htv, hlt_tr, ?_⟩
    simp [hteq] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; change e.u.val = gkTrack k e.u * (k + 1) + 0
        rw [← hvu, h1]
      · apply Fin.ext; change e.v.val = gkTrack k e.v * (k + 1) + 0
        rw [← hvv, h2]
    · right
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; change e.u.val = gkTrack k e.u * (k + 1) + k
        rw [← hvu, h1]
      · apply Fin.ext; change e.v.val = gkTrack k e.v * (k + 1) + k
        rw [← hvv, h2]

private theorem gkLP_eq_zero_of_not_adj (k : Nat) (e : UEdge (3 * (k + 1)))
    (h : gkAdj k e.u e.v = false) : gkLP k e = 0 := by
  unfold gkLP; dsimp only
  split_ifs with ha hb
  · exfalso
    have htrue : gkAdj k e.u e.v = true := by
      unfold gkAdj; dsimp only
      rcases ha with ⟨hr, hp | hp⟩ <;> simp [hr, hp]
    rw [h] at htrue; exact Bool.false_ne_true htrue
  · exfalso
    have htrue : gkAdj k e.u e.v = true := by
      unfold gkAdj; dsimp only
      rcases hb with ⟨hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> simp [hr, h1, h2]
    rw [h] at htrue; exact Bool.false_ne_true htrue
  · rfl

/-- Nonnegativity of `gkLP k`. -/
theorem gkLP_nonneg (k : Nat) (e : UEdge (3 * (k + 1))) : 0 ≤ gkLP k e := by
  unfold gkLP; dsimp only; split_ifs <;> norm_num

/-- Every edge in the support of `gkLP k` has unit distance `1` in `G_k` (for `k ≥ 1`). -/
theorem gkMetricDist_eq_one_on_gkLP_support {k : Nat} (hk : 1 ≤ k) (e : UEdge (3 * (k + 1)))
    (hpos : gkLP k e ≠ 0) : gkMetricDist k e.u e.v = 1 := by
  unfold gkLP at hpos; dsimp only at hpos
  unfold gkMetricDist; dsimp only
  split_ifs at hpos with h1 h2
  · rcases h1 with ⟨hr, hp⟩
    simp only [hr, ↓reduceIte]
    rcases hp with hp | hp <;> (split_ifs <;> omega)
  · rcases h2 with ⟨hr, hp⟩
    simp only [hr, ↓reduceIte]
    rcases hp with ⟨h0a, h0b⟩ | ⟨hka, hkb⟩
    · rw [h0a, h0b]; omega
    · rw [hka, hkb]; omega
  · exact absurd rfl hpos

private theorem gkTrackEdge_val (k : Nat) (r : Nat) (hr : r < 3) (j : Nat) (hj : j < k) :
    gkLP k (gkTrackEdge k r hr j hj) = 1 := by
  unfold gkLP gkTrackEdge UEdge.u UEdge.v; dsimp only
  simp only [gkTrack_gkVert, gkPos_gkVert, true_and, true_or, ↓reduceIte]

private theorem gkLeftTriEdge_val (k : Nat) (r1 r2 : Nat) (h1 : r1 < 3) (h2 : r2 < 3)
    (hlt : r1 < r2) :
    gkLP k (gkLeftTriEdge k r1 r2 h1 h2 hlt) = (1 / 2 : ℚ) := by
  unfold gkLP gkLeftTriEdge UEdge.u UEdge.v; dsimp only
  simp only [gkTrack_gkVert, gkPos_gkVert]
  have hne : r1 ≠ r2 := ne_of_lt hlt
  simp [hne]

private theorem gkRightTriEdge_val (k : Nat) (r1 r2 : Nat) (h1 : r1 < 3) (h2 : r2 < 3)
    (hlt : r1 < r2) :
    gkLP k (gkRightTriEdge k r1 r2 h1 h2 hlt) = (1 / 2 : ℚ) := by
  unfold gkLP gkRightTriEdge UEdge.u UEdge.v; dsimp only
  simp only [gkTrack_gkVert, gkPos_gkVert]
  have hne : r1 ≠ r2 := ne_of_lt hlt
  simp [hne]

private theorem gkLP_degSum_eq_two {k : Nat} (hk : 1 ≤ k) (v : Fin (3 * (k + 1))) :
    degSum (gkLP k) v = 2 := by
  let r := gkTrack k v; let p := gkPos k v
  have hr : r < 3 := gkTrack_lt_three k v
  have hp : p ≤ k := gkPos_le_k k v
  have htr_val : ∀ (r' : Nat) (hr' : r' < 3) (j : Nat) (hj : j < k),
      (gkTrackEdge k r' hr' j hj).incident v ↔ r' = r ∧ (j = p ∨ j + 1 = p) := by
    intro r' hr' j hj
    unfold UEdge.incident gkTrackEdge UEdge.u UEdge.v
    constructor
    · intro h; rcases h with h | h <;>
      · have h1 := congrArg (gkTrack k) h; have h2 := congrArg (gkPos k) h
        rw [gkTrack_gkVert] at h1; rw [gkPos_gkVert] at h2
        exact ⟨h1, by omega⟩
    · rintro ⟨hreq, h | h⟩
      · left; apply Fin.ext; dsimp [gkTrackEdge, gkVert]
        rw [hreq, h]; exact fin_val_of_track_pos k v
      · right; apply Fin.ext; dsimp [gkTrackEdge, gkVert]
        rw [hreq, h]; exact fin_val_of_track_pos k v
  have htriL_val : ∀ (r1 r2 : Nat) (h1 : r1 < 3) (h2 : r2 < 3) (hlt : r1 < r2),
      (gkLeftTriEdge k r1 r2 h1 h2 hlt).incident v ↔ p = 0 ∧ (r1 = r ∨ r2 = r) := by
    intro r1 r2 h1 h2 hlt
    unfold UEdge.incident gkLeftTriEdge UEdge.u UEdge.v
    constructor
    · intro h; rcases h with h | h <;>
      · have ht := congrArg (gkTrack k) h; have hp' := congrArg (gkPos k) h
        rw [gkTrack_gkVert] at ht; rw [gkPos_gkVert] at hp'
        exact ⟨hp'.symm, by omega⟩
    · rintro ⟨hp0, hreq | hreq⟩
      · left; apply Fin.ext; change r1 * (k + 1) + 0 = v.val
        rw [← fin_val_of_track_pos k v]; dsimp [r, p] at hreq hp0; rw [hreq, hp0]
      · right; apply Fin.ext; change r2 * (k + 1) + 0 = v.val
        rw [← fin_val_of_track_pos k v]; dsimp [r, p] at hreq hp0; rw [hreq, hp0]
  have htriR_val : ∀ (r1 r2 : Nat) (h1 : r1 < 3) (h2 : r2 < 3) (hlt : r1 < r2),
      (gkRightTriEdge k r1 r2 h1 h2 hlt).incident v ↔ p = k ∧ (r1 = r ∨ r2 = r) := by
    intro r1 r2 h1 h2 hlt
    unfold UEdge.incident gkRightTriEdge UEdge.u UEdge.v
    constructor
    · intro h; rcases h with h | h <;>
      · have ht := congrArg (gkTrack k) h; have hp' := congrArg (gkPos k) h
        rw [gkTrack_gkVert] at ht; rw [gkPos_gkVert] at hp'
        exact ⟨hp'.symm, by omega⟩
    · rintro ⟨hpk, hreq | hreq⟩
      · left; apply Fin.ext; change r1 * (k + 1) + k = v.val
        rw [← fin_val_of_track_pos k v]; dsimp [r, p] at hreq hpk; rw [hreq, hpk]
      · right; apply Fin.ext; change r2 * (k + 1) + k = v.val
        rw [← fin_val_of_track_pos k v]; dsimp [r, p] at hreq hpk; rw [hreq, hpk]
  -- Support of `gkLP k` consists solely of `3k` track edges + `6` triangle edges
  have hnonzero_adj : ∀ e : UEdge (3 * (k + 1)), gkLP k e ≠ 0 → gkAdj k e.u e.v = true := by
    intro e hnz; by_contra hf
    exact hnz (gkLP_eq_zero_of_not_adj k e (Bool.eq_false_iff.mpr hf))
  let eL01 := gkLeftTriEdge k 0 1 (by decide) (by decide) (by decide)
  let eL02 := gkLeftTriEdge k 0 2 (by decide) (by decide) (by decide)
  let eL12 := gkLeftTriEdge k 1 2 (by decide) (by decide) (by decide)
  let eR01 := gkRightTriEdge k 0 1 (by decide) (by decide) (by decide)
  let eR02 := gkRightTriEdge k 0 2 (by decide) (by decide) (by decide)
  let eR12 := gkRightTriEdge k 1 2 (by decide) (by decide) (by decide)
  by_cases hp0 : p = 0
  · let eT := gkTrackEdge k r hr 0 (by omega)
    let eA := if r = 0 then eL01 else if r = 1 then eL01 else eL02
    let eB := if r = 0 then eL02 else if r = 1 then eL12 else eL12
    have hsub : degSum (gkLP k) v = ∑ e ∈ ({eT, eA, eB} : Finset _),
        (if e.incident v then gkLP k e else 0) := by
      unfold degSum; symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
      by_cases hinc : e.incident v
      · simp only [hinc, ↓reduceIte]
        by_contra hnz
        rcases gkAdj_edge_classify k e (hnonzero_adj e hnz) with
          ⟨r', hr', j, hj, rfl⟩ | ⟨r1, r2, h1, h2, hlt, rfl | rfl⟩
        · rw [htr_val] at hinc
          have hreq : r' = r := hinc.1
          have hjeq : j = 0 := by omega
          subst hreq; subst hjeq; exact hnot (by simp [eT])
        · rw [htriL_val] at hinc
          have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hr3 with hr0 | hr1 | hr2
          · have : r1 = 0 ∧ (r2 = 1 ∨ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl | rfl⟩ <;> exact hnot (by simp [eA, eB, eL01, eL02, hr0])
          · have : (r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              exact hnot (by simp [eA, eB, eL01, eL12, hr1])
          · have : (r1 = 0 ∨ r1 = 1) ∧ r2 = 2 := by omega
            rcases this with ⟨rfl | rfl, rfl⟩ <;> exact hnot (by simp [eA, eB, eL02, eL12, hr2])
        · rw [htriR_val] at hinc; omega
      · simp [hinc]
    have hdTA : eT ≠ eA := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with hr0 | hr1 | hr2
      · simp [eT, eA, eL01, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr0] at this
      · simp [eT, eA, eL01, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr1] at this
      · simp [eT, eA, eL02, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr2] at this
    have hdTB : eT ≠ eB := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with hr0 | hr1 | hr2
      · simp [eT, eB, eL02, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr0] at this
      · simp [eT, eB, eL12, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr1] at this
      · simp [eT, eB, eL12, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr2] at this
    have hdAB : eA ≠ eB := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with hr0 | hr1 | hr2
      · simp [eA, eB, eL01, eL02, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr0] at this
      · simp [eA, eB, eL01, eL12, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr1] at this
      · simp [eA, eB, eL02, eL12, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr2] at this
    have hnotT : eT ∉ ({eA, eB} : Finset _) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hdTA, hdTB⟩
    rw [hsub, Finset.sum_insert hnotT, Finset.sum_pair hdAB]
    have hiT : eT.incident v := (htr_val r hr 0 (by omega)).mpr ⟨rfl, Or.inl hp0.symm⟩
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have hiA : eA.incident v := by
      rcases hr3 with hr0 | hr1 | hr2
      · simp only [eA, hr0, ↓reduceIte]; exact (htriL_val 0 1 _ _ _).mpr ⟨hp0, Or.inl hr0.symm⟩
      · simp only [eA, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact (htriL_val 0 1 _ _ _).mpr ⟨hp0, Or.inr hr1.symm⟩
      · simp only [eA, hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        exact (htriL_val 0 2 _ _ _).mpr ⟨hp0, Or.inr hr2.symm⟩
    have hiB : eB.incident v := by
      rcases hr3 with hr0 | hr1 | hr2
      · simp only [eB, hr0, ↓reduceIte]; exact (htriL_val 0 2 _ _ _).mpr ⟨hp0, Or.inl hr0.symm⟩
      · simp only [eB, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact (htriL_val 1 2 _ _ _).mpr ⟨hp0, Or.inl hr1.symm⟩
      · simp only [eB, hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        exact (htriL_val 1 2 _ _ _).mpr ⟨hp0, Or.inr hr2.symm⟩
    have hvA : gkLP k eA = 1 / 2 := by
      rcases hr3 with hr0 | hr1 | hr2
      · simp only [eA, hr0, ↓reduceIte]; exact gkLeftTriEdge_val k _ _ _ _ _
      · simp only [eA, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact gkLeftTriEdge_val k _ _ _ _ _
      · simp only [eA, hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        exact gkLeftTriEdge_val k _ _ _ _ _
    have hvB : gkLP k eB = 1 / 2 := by
      rcases hr3 with hr0 | hr1 | hr2
      · simp only [eB, hr0, ↓reduceIte]; exact gkLeftTriEdge_val k _ _ _ _ _
      · simp only [eB, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        exact gkLeftTriEdge_val k _ _ _ _ _
      · simp only [eB, hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        exact gkLeftTriEdge_val k _ _ _ _ _
    simp only [hiT, hiA, hiB, ↓reduceIte, hvA, hvB, eT, gkTrackEdge_val]
    norm_num
  · by_cases hpk : p = k
    · let eT := gkTrackEdge k r hr (k - 1) (by omega)
      let eA := if r = 0 then eR01 else if r = 1 then eR01 else eR02
      let eB := if r = 0 then eR02 else if r = 1 then eR12 else eR12
      have hsub : degSum (gkLP k) v = ∑ e ∈ ({eT, eA, eB} : Finset _),
          (if e.incident v then gkLP k e else 0) := by
        unfold degSum; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
        by_cases hinc : e.incident v
        · simp only [hinc, ↓reduceIte]
          by_contra hnz
          rcases gkAdj_edge_classify k e (hnonzero_adj e hnz) with
            ⟨r', hr', j, hj, rfl⟩ | ⟨r1, r2, h1, h2, hlt, rfl | rfl⟩
          · rw [htr_val] at hinc
            have hreq : r' = r := hinc.1
            have hjeq : j = k - 1 := by omega
            subst hreq; subst hjeq; exact hnot (by simp [eT])
          · rw [htriL_val] at hinc; omega
          · rw [htriR_val] at hinc
            have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
            rcases hr3 with hr0 | hr1 | hr2
            · have : r1 = 0 ∧ (r2 = 1 ∨ r2 = 2) := by omega
              rcases this with ⟨rfl, rfl | rfl⟩ <;> exact hnot (by simp [eA, eB, eR01, eR02, hr0])
            · have : (r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 2) := by omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                exact hnot (by simp [eA, eB, eR01, eR12, hr1])
            · have : (r1 = 0 ∨ r1 = 1) ∧ r2 = 2 := by omega
              rcases this with ⟨rfl | rfl, rfl⟩ <;> exact hnot (by simp [eA, eB, eR02, eR12, hr2])
        · simp [hinc]
      have hdTA : eT ≠ eA := by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
        rcases hr3 with hr0 | hr1 | hr2
        · simp [eT, eA, eR01, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, hr0] at this
        · simp [eT, eA, eR01, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, hr1] at this
        · simp [eT, eA, eR02, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, hr2] at this
      have hdTB : eT ≠ eB := by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
        rcases hr3 with hr0 | hr1 | hr2
        · simp [eT, eB, eR02, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, hr0] at this
        · simp [eT, eB, eR12, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, hr1] at this
        · simp [eT, eB, eR12, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, hr2] at this
      have hdAB : eA ≠ eB := by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
        rcases hr3 with hr0 | hr1 | hr2
        · simp [eA, eB, eR01, eR02, gkRightTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr0] at this
        · simp [eA, eB, eR01, eR12, gkRightTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr1] at this
        · simp [eA, eB, eR02, eR12, gkRightTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert, hr2] at this
      have hnotT : eT ∉ ({eA, eB} : Finset _) := by
        rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hdTA, hdTB⟩
      rw [hsub, Finset.sum_insert hnotT, Finset.sum_pair hdAB]
      have hiT : eT.incident v := (htr_val r hr (k - 1) (by omega)).mpr ⟨rfl, Or.inr (by omega)⟩
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      have hiA : eA.incident v := by
        rcases hr3 with hr0 | hr1 | hr2
        · simp only [eA, hr0, ↓reduceIte]; exact (htriR_val 0 1 _ _ _).mpr ⟨hpk, Or.inl hr0.symm⟩
        · simp only [eA, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          exact (htriR_val 0 1 _ _ _).mpr ⟨hpk, Or.inr hr1.symm⟩
        · simp only [eA, hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          exact (htriR_val 0 2 _ _ _).mpr ⟨hpk, Or.inr hr2.symm⟩
      have hiB : eB.incident v := by
        rcases hr3 with hr0 | hr1 | hr2
        · simp only [eB, hr0, ↓reduceIte]; exact (htriR_val 0 2 _ _ _).mpr ⟨hpk, Or.inl hr0.symm⟩
        · simp only [eB, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          exact (htriR_val 1 2 _ _ _).mpr ⟨hpk, Or.inl hr1.symm⟩
        · simp only [eB, hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          exact (htriR_val 1 2 _ _ _).mpr ⟨hpk, Or.inr hr2.symm⟩
      have hvA : gkLP k eA = 1 / 2 := by
        rcases hr3 with hr0 | hr1 | hr2
        · simp only [eA, hr0, ↓reduceIte]; exact gkRightTriEdge_val k _ _ _ _ _
        · simp only [eA, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          exact gkRightTriEdge_val k _ _ _ _ _
        · simp only [eA, hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          exact gkRightTriEdge_val k _ _ _ _ _
      have hvB : gkLP k eB = 1 / 2 := by
        rcases hr3 with hr0 | hr1 | hr2
        · simp only [eB, hr0, ↓reduceIte]; exact gkRightTriEdge_val k _ _ _ _ _
        · simp only [eB, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          exact gkRightTriEdge_val k _ _ _ _ _
        · simp only [eB, hr2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          exact gkRightTriEdge_val k _ _ _ _ _
      simp only [hiT, hiA, hiB, ↓reduceIte, hvA, hvB, eT, gkTrackEdge_val]
      norm_num
    · let el := gkTrackEdge k r hr (p - 1) (by omega)
      let er := gkTrackEdge k r hr p (by omega)
      have hlr : el ≠ er := by
        intro h; have := congrArg (fun x => gkPos k x.u) h
        simp [el, er, gkTrackEdge, UEdge.u, gkPos_gkVert] at this; omega
      have hsub : degSum (gkLP k) v = ∑ e ∈ ({el, er} : Finset _),
          (if e.incident v then gkLP k e else 0) := by
        unfold degSum; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
        by_cases hinc : e.incident v
        · simp only [hinc, ↓reduceIte]
          by_contra hnz
          rcases gkAdj_edge_classify k e (hnonzero_adj e hnz) with
            ⟨r', hr', j, hj, rfl⟩ | ⟨r1, r2, h1, h2, hlt, rfl | rfl⟩
          · rw [htr_val] at hinc
            have hreq : r' = r := hinc.1
            subst hreq
            rcases hinc.2 with rfl | hj1
            · exact hnot (by simp [er])
            · have hjeq : j = p - 1 := by omega
              subst hjeq; exact hnot (by simp [el])
          · rw [htriL_val] at hinc; exact hp0 hinc.1
          · rw [htriR_val] at hinc; exact hpk hinc.1
        · simp [hinc]
      rw [hsub, Finset.sum_pair hlr]
      have hil : el.incident v := (htr_val r hr (p - 1) (by omega)).mpr ⟨rfl, Or.inr (by omega)⟩
      have hir : er.incident v := (htr_val r hr p (by omega)).mpr ⟨rfl, Or.inl rfl⟩
      simp only [hil, hir, ↓reduceIte, el, er, gkTrackEdge_val]
      norm_num

private theorem gk_path_crossing_exists {k : Nat} (S : Finset (Fin (3 * (k + 1))))
    (r : Nat) (hr : r < 3) {p₁ p₂ : Nat} (hp₁ : p₁ ≤ k) (hp₂ : p₂ ≤ k) (hlt : p₁ < p₂)
    (hdiff : (gkVert k r p₁ hr hp₁ ∈ S) ≠ (gkVert k r p₂ hr hp₂ ∈ S)) :
    ∃ j : Nat, ∃ hj : j < k, p₁ ≤ j ∧ j < p₂ ∧ (gkTrackEdge k r hr j hj).crosses S := by
  have hwalk : ∀ d : Nat, p₁ + d = p₂ →
      ∃ j : Nat, ∃ hj : j < k, p₁ ≤ j ∧ j < p₂ ∧ (gkTrackEdge k r hr j hj).crosses S := by
    intro d
    induction d generalizing p₂ with
    | zero => intro hd; omega
    | succ d ih =>
        intro hd
        by_cases hd0 : d = 0
        · subst hd0
          refine ⟨p₁, by omega, le_rfl, by omega, ?_⟩
          unfold UEdge.crosses
          have hu_eq : (gkTrackEdge k r hr p₁ (by omega)).u = gkVert k r p₁ hr hp₁ := by
            apply Fin.ext; rfl
          have hv_eq : (gkTrackEdge k r hr p₁ (by omega)).v = gkVert k r p₂ hr hp₂ := by
            apply Fin.ext; dsimp [gkTrackEdge, UEdge.v, gkVert]; omega
          rw [hu_eq, hv_eq]
          by_cases h1 : gkVert k r p₁ hr hp₁ ∈ S <;>
          by_cases h2 : gkVert k r p₂ hr hp₂ ∈ S <;> simp_all
        · let pm := p₁ + d
          have hpm : pm ≤ k := by omega
          by_cases hsame : (gkVert k r pm hr hpm ∈ S) = (gkVert k r p₂ hr hp₂ ∈ S)
          · have hdiff' : (gkVert k r p₁ hr hp₁ ∈ S) ≠ (gkVert k r pm hr hpm ∈ S) := by
              rw [hsame]; exact hdiff
            rcases ih hpm (by omega) hdiff' rfl with ⟨j, hj, hge, hlt', hcr⟩
            exact ⟨j, hj, hge, by omega, hcr⟩
          · refine ⟨pm, by omega, by omega, by omega, ?_⟩
            unfold UEdge.crosses
            have hu_eq : (gkTrackEdge k r hr pm (by omega)).u = gkVert k r pm hr hpm := by
              apply Fin.ext; rfl
            have hv_eq : (gkTrackEdge k r hr pm (by omega)).v = gkVert k r p₂ hr hp₂ := by
              apply Fin.ext; dsimp [gkTrackEdge, UEdge.v, gkVert]; omega
            rw [hu_eq, hv_eq]
            by_cases h1 : gkVert k r pm hr hpm ∈ S <;>
            by_cases h2 : gkVert k r p₂ hr hp₂ ∈ S <;> simp_all
  exact hwalk (p₂ - p₁) (by omega)

private theorem gk_leftTri_cut_ge_one {k : Nat} (S : Finset (Fin (3 * (k + 1))))
    {r₁ r₂ : Nat} (h1 : r₁ < 3) (h2 : r₂ < 3)
    (hdiff : (gkVert k r₁ 0 h1 (Nat.zero_le k) ∈ S) ≠ (gkVert k r₂ 0 h2 (Nat.zero_le k) ∈ S)) :
    1 ≤ ∑ e ∈ ({gkLeftTriEdge k 0 1 (by decide) (by decide) (by decide),
        gkLeftTriEdge k 0 2 (by decide) (by decide) (by decide),
        gkLeftTriEdge k 1 2 (by decide) (by decide) (by decide)} : Finset (UEdge (3 * (k + 1)))),
      (if e.crosses S then gkLP k e else 0) := by
  let e01 := gkLeftTriEdge k 0 1 (by decide) (by decide) (by decide)
  let e02 := gkLeftTriEdge k 0 2 (by decide) (by decide) (by decide)
  let e12 := gkLeftTriEdge k 1 2 (by decide) (by decide) (by decide)
  have hd01_02 : e01 ≠ e02 := by
    intro h; have := congrArg (fun e => gkTrack k e.v) h
    simp [e01, e02, gkLeftTriEdge, UEdge.v, gkTrack_gkVert] at this
  have hd01_12 : e01 ≠ e12 := by
    intro h; have := congrArg (fun e => gkTrack k e.u) h
    simp [e01, e12, gkLeftTriEdge, UEdge.u, gkTrack_gkVert] at this
  have hd02_12 : e02 ≠ e12 := by
    intro h; have := congrArg (fun e => gkTrack k e.u) h
    simp [e02, e12, gkLeftTriEdge, UEdge.u, gkTrack_gkVert] at this
  have hn1 : e01 ∉ ({e02, e12} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, hd01_02, hd01_12, or_self,
      not_false_eq_true]
  have hn2 : e02 ∉ ({e12} : Finset _) := by
    simp only [Finset.mem_singleton, hd02_12, not_false_eq_true]
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton,
    gkLeftTriEdge_val, gkLeftTriEdge_val, gkLeftTriEdge_val]
  by_cases ha : gkVert k 0 0 (by decide) (Nat.zero_le k) ∈ S <;>
  by_cases hb : gkVert k 1 0 (by decide) (Nat.zero_le k) ∈ S <;>
  by_cases hc : gkVert k 2 0 (by decide) (Nat.zero_le k) ∈ S
  · exfalso; apply hdiff
    have hr1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by omega
    have hr2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;> simp [ha, hb, hc]
  · simp [e01, e02, e12, gkLeftTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkLeftTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkLeftTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkLeftTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkLeftTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkLeftTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · exfalso; apply hdiff
    have hr1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by omega
    have hr2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;> simp [ha, hb, hc]

private theorem gk_rightTri_cut_ge_one {k : Nat} (S : Finset (Fin (3 * (k + 1))))
    {r₁ r₂ : Nat} (h1 : r₁ < 3) (h2 : r₂ < 3)
    (hdiff : (gkVert k r₁ k h1 le_rfl ∈ S) ≠ (gkVert k r₂ k h2 le_rfl ∈ S)) :
    1 ≤ ∑ e ∈ ({gkRightTriEdge k 0 1 (by decide) (by decide) (by decide),
        gkRightTriEdge k 0 2 (by decide) (by decide) (by decide),
        gkRightTriEdge k 1 2 (by decide) (by decide) (by decide)} : Finset (UEdge (3 * (k + 1)))),
      (if e.crosses S then gkLP k e else 0) := by
  let e01 := gkRightTriEdge k 0 1 (by decide) (by decide) (by decide)
  let e02 := gkRightTriEdge k 0 2 (by decide) (by decide) (by decide)
  let e12 := gkRightTriEdge k 1 2 (by decide) (by decide) (by decide)
  have hd01_02 : e01 ≠ e02 := by
    intro h; have := congrArg (fun e => gkTrack k e.v) h
    simp [e01, e02, gkRightTriEdge, UEdge.v, gkTrack_gkVert] at this
  have hd01_12 : e01 ≠ e12 := by
    intro h; have := congrArg (fun e => gkTrack k e.u) h
    simp [e01, e12, gkRightTriEdge, UEdge.u, gkTrack_gkVert] at this
  have hd02_12 : e02 ≠ e12 := by
    intro h; have := congrArg (fun e => gkTrack k e.u) h
    simp [e02, e12, gkRightTriEdge, UEdge.u, gkTrack_gkVert] at this
  have hn1 : e01 ∉ ({e02, e12} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, hd01_02, hd01_12, or_self,
      not_false_eq_true]
  have hn2 : e02 ∉ ({e12} : Finset _) := by
    simp only [Finset.mem_singleton, hd02_12, not_false_eq_true]
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton,
    gkRightTriEdge_val, gkRightTriEdge_val, gkRightTriEdge_val]
  by_cases ha : gkVert k 0 k (by decide) le_rfl ∈ S <;>
  by_cases hb : gkVert k 1 k (by decide) le_rfl ∈ S <;>
  by_cases hc : gkVert k 2 k (by decide) le_rfl ∈ S
  · exfalso; apply hdiff
    have hr1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by omega
    have hr2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;> simp [ha, hb, hc]
  · simp [e01, e02, e12, gkRightTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkRightTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkRightTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkRightTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkRightTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · simp [e01, e02, e12, gkRightTriEdge, UEdge.crosses, UEdge.u, UEdge.v, ha, hb, hc]; norm_num
  · exfalso; apply hdiff
    have hr1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by omega
    have hr2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;> simp [ha, hb, hc]

private theorem gkLP_cutVal_ge_two {k : Nat} (hk : 1 ≤ k) (S : Finset (Fin (3 * (k + 1))))
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    2 ≤ cutVal (gkLP k) S := by
  have hnonneg : ∀ e : UEdge (3 * (k + 1)), 0 ≤ (if e.crosses S then gkLP k e else 0) := fun e =>
    by split_ifs <;> [exact gkLP_nonneg k e; exact le_rfl]
  let TL : Finset (UEdge (3 * (k + 1))) :=
    {gkLeftTriEdge k 0 1 (by decide) (by decide) (by decide),
     gkLeftTriEdge k 0 2 (by decide) (by decide) (by decide),
     gkLeftTriEdge k 1 2 (by decide) (by decide) (by decide)}
  let TR : Finset (UEdge (3 * (k + 1))) :=
    {gkRightTriEdge k 0 1 (by decide) (by decide) (by decide),
     gkRightTriEdge k 0 2 (by decide) (by decide) (by decide),
     gkRightTriEdge k 1 2 (by decide) (by decide) (by decide)}
  by_cases hmid : ∃ (r : Nat) (hr : r < 3) (p : Nat) (hp : p ≤ k),
      (gkVert k r 0 hr (Nat.zero_le k) ∈ S) = (gkVert k r k hr le_rfl ∈ S) ∧
      (gkVert k r 0 hr (Nat.zero_le k) ∈ S) ≠ (gkVert k r p hr hp ∈ S)
  · rcases hmid with ⟨r, hr, p, hp, hsame, hdiff⟩
    have hp0 : 0 < p := by
      by_contra h0; have : p = 0 := by omega
      subst this; exact hdiff rfl
    have hpk : p < k := by
      by_contra hk'; have : p = k := by omega
      subst this; exact hdiff hsame
    rcases gk_path_crossing_exists S r hr (Nat.zero_le k) hp hp0 hdiff with
      ⟨j1, hj1, _, hj1lt, hcr1⟩
    have hdiff2 : (gkVert k r p hr hp ∈ S) ≠ (gkVert k r k hr le_rfl ∈ S) := by
      rw [← hsame]; exact Ne.symm hdiff
    rcases gk_path_crossing_exists S r hr hp le_rfl hpk hdiff2 with
      ⟨j2, hj2, hj2ge, _, hcr2⟩
    let e1 := gkTrackEdge k r hr j1 hj1
    let e2 := gkTrackEdge k r hr j2 hj2
    have hne12 : e1 ≠ e2 := by
      intro h; have := congrArg (fun e => gkPos k e.u) h
      simp [e1, e2, gkTrackEdge, UEdge.u, gkPos_gkVert] at this; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({e1, e2} : Finset _))
      (fun e _ _ => hnonneg e)
    rw [Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hle
    simp only [hcr1, hcr2, ↓reduceIte, e1, e2, gkTrackEdge_val] at hle
    unfold cutVal; linarith
  · push Not at hmid
    by_cases hsplit : ∃ (r : Nat) (hr : r < 3),
        (gkVert k r 0 hr (Nat.zero_le k) ∈ S) ≠ (gkVert k r k hr le_rfl ∈ S)
    · rcases hsplit with ⟨r0, hr0, hdiff0⟩
      rcases gk_path_crossing_exists S r0 hr0 (Nat.zero_le k) le_rfl (by omega) hdiff0 with
        ⟨j0, hj0, _, _, hcr0⟩
      let e0 := gkTrackEdge k r0 hr0 j0 hj0
      by_cases hsplit2 : ∃ (r1 : Nat) (hr1 : r1 < 3), r1 ≠ r0 ∧
          (gkVert k r1 0 hr1 (Nat.zero_le k) ∈ S) ≠ (gkVert k r1 k hr1 le_rfl ∈ S)
      · rcases hsplit2 with ⟨r1, hr1, hne01, hdiff1⟩
        rcases gk_path_crossing_exists S r1 hr1 (Nat.zero_le k) le_rfl (by omega) hdiff1 with
          ⟨j1, hj1, _, _, hcr1⟩
        let e1 := gkTrackEdge k r1 hr1 j1 hj1
        have hne_e : e0 ≠ e1 := by
          intro h; have := congrArg (fun e => gkTrack k e.u) h
          simp [e0, e1, gkTrackEdge, UEdge.u, gkTrack_gkVert] at this; exact hne01 this.symm
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({e0, e1} : Finset _))
          (fun e _ _ => hnonneg e)
        rw [Finset.sum_insert (by simp [hne_e]), Finset.sum_singleton] at hle
        simp only [hcr0, hcr1, ↓reduceIte, e0, e1, gkTrackEdge_val] at hle
        unfold cutVal; linarith
      · push Not at hsplit2
        let r1 := (r0 + 1) % 3
        have hr1 : r1 < 3 := Nat.mod_lt _ (by decide)
        have hne10 : r1 ≠ r0 := by dsimp [r1]; omega
        have hsame1 := hsplit2 r1 hr1 hne10
        by_cases hL : (gkVert k r0 0 hr0 (Nat.zero_le k) ∈ S) ≠
            (gkVert k r1 0 hr1 (Nat.zero_le k) ∈ S)
        · have hnotL : e0 ∉ TL := by
            simp only [TL, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_⟩ <;>
              (intro h; have := congrArg (fun e => (gkTrack k e.u, gkTrack k e.v)) h;
               simp [e0, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert] at this;
               omega)
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ (insert e0 TL)) (fun e _ _ => hnonneg e)
          rw [Finset.sum_insert hnotL] at hle
          simp only [hcr0, ↓reduceIte, e0, gkTrackEdge_val] at hle
          have hTL := gk_leftTri_cut_ge_one S hr0 hr1 hL
          unfold cutVal; linarith
        · push Not at hL
          have hR : (gkVert k r0 k hr0 le_rfl ∈ S) ≠ (gkVert k r1 k hr1 le_rfl ∈ S) := by
            rw [← hsame1, ← hL]; exact Ne.symm hdiff0
          have hnotR : e0 ∉ TR := by
            simp only [TR, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_, ?_⟩ <;>
              (intro h; have := congrArg (fun e => (gkTrack k e.u, gkTrack k e.v)) h;
               simp [e0, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert] at this;
               omega)
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ (insert e0 TR)) (fun e _ _ => hnonneg e)
          rw [Finset.sum_insert hnotR] at hle
          simp only [hcr0, ↓reduceIte, e0, gkTrackEdge_val] at hle
          have hTR := gk_rightTri_cut_ge_one S hr0 hr1 hR
          unfold cutVal; linarith
    · push Not at hsplit
      have hconst : ∀ (r : Nat) (hr : r < 3) (p : Nat) (hp : p ≤ k),
          (gkVert k r p hr hp ∈ S) = (gkVert k r 0 hr (Nat.zero_le k) ∈ S) := fun r hr p hp =>
        (hmid r hr p hp (hsplit r hr)).symm
      rcases hne with ⟨a, ha⟩
      have hnotall : ∃ b : Fin (3 * (k + 1)), b ∉ S := by
        by_contra hall; push Not at hall; apply hproper; ext x; simp [hall x]
      rcases hnotall with ⟨b, hb⟩
      let ra := gkTrack k a; have hra : ra < 3 := gkTrack_lt_three k a
      let rb := gkTrack k b; have hrb : rb < 3 := gkTrack_lt_three k b
      have ha0 : gkVert k ra 0 hra (Nat.zero_le k) ∈ S := by
        rw [← hconst ra hra (gkPos k a) (gkPos_le_k k a), gkVert_eta]; exact ha
      have hb0 : gkVert k rb 0 hrb (Nat.zero_le k) ∉ S := by
        rw [← hconst rb hrb (gkPos k b) (gkPos_le_k k b), gkVert_eta]; exact hb
      have hL : (gkVert k ra 0 hra (Nat.zero_le k) ∈ S) ≠
          (gkVert k rb 0 hrb (Nat.zero_le k) ∈ S) := by simp [ha0, hb0]
      have hR : (gkVert k ra k hra le_rfl ∈ S) ≠ (gkVert k rb k hrb le_rfl ∈ S) := by
        rw [← hsplit ra hra, ← hsplit rb hrb]; exact hL
      have hdisj : Disjoint TL TR := by
        rw [Finset.disjoint_left]
        intro e heL heR
        simp only [TL, TR, Finset.mem_insert, Finset.mem_singleton] at heL heR
        rcases heL with rfl | rfl | rfl <;> rcases heR with h | h | h <;>
        · have := congrArg (fun x => gkPos k x.u) h
          simp [gkLeftTriEdge, gkRightTriEdge, UEdge.u, gkPos_gkVert] at this
          omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (TL ∪ TR)) (fun e _ _ => hnonneg e)
      rw [Finset.sum_union hdisj] at hle
      have hTL := gk_leftTri_cut_ge_one S hra hrb hL
      have hTR := gk_rightTri_cut_ge_one S hra hrb hR
      unfold cutVal; linarith

/-- **Exact Held–Karp Feasibility of `G_k` (`gkLP_in_heldKarp`):**
for every `k ≥ 1`, `gkLP k` belongs to `InHeldKarp (3 * (k + 1))`. -/
theorem gkLP_in_heldKarp {k : Nat} (hk : 1 ≤ k) :
    InHeldKarp (3 * (k + 1)) (gkLP k) :=
  ⟨gkLP_nonneg k, gkLP_degSum_eq_two hk, gkLP_cutVal_ge_two hk⟩

/-- **Exact Held–Karp LP Value `LP_HK(G_k) = 3k + 3` (`gk_heldKarp_exact`):**
attained by `gkLP k` and lower-bounded by `3k + 3` for every Held–Karp point. -/
theorem gk_heldKarp_exact {k : Nat} (hk : 1 ≤ k) :
    lpCost (gkMetricCost k) (gkLP k) = 3 * (k : ℚ) + 3 ∧
    ∀ y : UEdge (3 * (k + 1)) → ℚ, InHeldKarp (3 * (k + 1)) y →
      3 * (k : ℚ) + 3 ≤ lpCost (gkMetricCost k) y := by
  have h1 : lpCost (gkMetricCost k) (gkLP k) = 3 * (k : ℚ) + 3 := by
    unfold lpCost
    have heq : ∑ e : UEdge (3 * (k + 1)), (gkMetricCost k).w e.u e.v * gkLP k e =
        ∑ e : UEdge (3 * (k + 1)), gkLP k e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hz : gkLP k e = 0
      · rw [hz, mul_zero]
      · change (gkMetricDist k e.u e.v : ℚ) * gkLP k e = gkLP k e
        rw [gkMetricDist_eq_one_on_gkLP_support hk e hz]; norm_num
    rw [heq, heldKarp_total_weight (gkLP_in_heldKarp hk)]
    push_cast; ring
  refine ⟨h1, fun y hy => ?_⟩
  have htot := heldKarp_total_weight hy
  have hle : ∑ e : UEdge (3 * (k + 1)), y e ≤ lpCost (gkMetricCost k) y := by
    unfold lpCost
    refine Finset.sum_le_sum fun e _ => ?_
    have hd : (1 : ℚ) ≤ (gkMetricCost k).w e.u e.v := by
      change (1 : ℚ) ≤ (gkMetricDist k e.u e.v : ℚ)
      exact_mod_cast gkMetricDist_ge_one_of_ne k e.ne
    nlinarith [hy.1 e]
  rw [htot] at hle
  push_cast at hle
  linarith

/-- Explicit path along track `r` of `G_k` from position `p₁` to `p₂`. -/
def gkTrackPath (k : Nat) (r : Nat) (hr : r < 3) (p₁ p₂ : Nat) (hp₁ : p₁ ≤ k) (hp₂ : p₂ ≤ k) :
    List (UEdge (3 * (k + 1))) :=
  if hlt : p₁ < p₂ then
    (List.range (p₂ - p₁)).attach.map fun ⟨i, hi⟩ =>
      gkTrackEdge k r hr (p₁ + i) (by rw [List.mem_range] at hi; omega)
  else if hgt : p₂ < p₁ then
    (List.range (p₁ - p₂)).attach.map fun ⟨i, hi⟩ =>
      gkTrackEdge k r hr (p₂ + i) (by rw [List.mem_range] at hi; omega)
  else []

private theorem gkTrackPath_length (k : Nat) (r : Nat) (hr : r < 3)
    (p₁ p₂ : Nat) (hp₁ : p₁ ≤ k) (hp₂ : p₂ ≤ k) :
    (gkTrackPath k r hr p₁ p₂ hp₁ hp₂).length = if p₁ ≤ p₂ then p₂ - p₁ else p₁ - p₂ := by
  unfold gkTrackPath
  by_cases h1 : p₁ < p₂
  · simp [h1, show p₁ ≤ p₂ by omega]
  · by_cases h2 : p₂ < p₁
    · simp [h1, h2, show ¬ (p₁ ≤ p₂) by omega]
    · have hp : p₁ = p₂ := by omega
      subst hp; simp [h1]

private theorem gkTrackPath_mem_adj (k : Nat) (r : Nat) (hr : r < 3)
    (p₁ p₂ : Nat) (hp₁ : p₁ ≤ k) (hp₂ : p₂ ≤ k) (e : UEdge (3 * (k + 1)))
    (he : e ∈ gkTrackPath k r hr p₁ p₂ hp₁ hp₂) :
    gkAdj k e.u e.v = true := by
  unfold gkTrackPath at he
  by_cases h1 : p₁ < p₂
  · simp only [h1, ↓reduceDIte, List.mem_map] at he
    rcases he with ⟨⟨i, hi⟩, _, rfl⟩
    unfold gkAdj gkTrackEdge UEdge.u UEdge.v; dsimp only
    simp [gkTrack_gkVert, gkPos_gkVert]
  · by_cases h2 : p₂ < p₁
    · simp only [h1, h2, ↓reduceDIte, List.mem_map] at he
      rcases he with ⟨⟨i, hi⟩, _, rfl⟩
      unfold gkAdj gkTrackEdge UEdge.u UEdge.v; dsimp only
      simp [gkTrack_gkVert, gkPos_gkVert]
    · simp [h1, h2] at he

private theorem gkTrackPath_deg_parity (k : Nat) (r : Nat) (hr : r < 3)
    (p₁ p₂ : Nat) (hp₁ : p₁ ≤ k) (hp₂ : p₂ ≤ k) (z : Fin (3 * (k + 1))) :
    ((gkTrackPath k r hr p₁ p₂ hp₁ hp₂).countP (fun e => decide (e.incident z))) % 2 =
      ((if z = gkVert k r p₁ hr hp₁ then 1 else 0) +
       (if z = gkVert k r p₂ hr hp₂ then 1 else 0)) % 2 := by
  have hasc : ∀ (a d : Nat) (had : a + d ≤ k),
      (((List.range d).attach.map fun ⟨i, hi⟩ =>
          gkTrackEdge k r hr (a + i) (by rw [List.mem_range] at hi; omega)).countP
        (fun e => decide (e.incident z))) % 2 =
      ((if z = gkVert k r a hr (by omega) then 1 else 0) +
       (if z = gkVert k r (a + d) hr had then 1 else 0)) % 2 := by
    intro a d
    induction d with
    | zero =>
        intro had
        have heq : gkVert k r (a + 0) hr had = gkVert k r a hr (by omega) :=
          eq_gkVert_of_track_pos (gkTrack_gkVert _ _ _ _ _) (by rw [gkPos_gkVert]; omega)
        by_cases hz : z = gkVert k r a hr (by omega) <;> simp [heq, hz]
    | succ d ih =>
        intro had
        have hstep :
            ((List.range (d + 1)).attach.map fun ⟨i, hi⟩ =>
                gkTrackEdge k r hr (a + i) (by rw [List.mem_range] at hi; omega)) =
            ((List.range d).attach.map fun ⟨i, hi⟩ =>
                gkTrackEdge k r hr (a + i) (by rw [List.mem_range] at hi; omega)) ++
              [gkTrackEdge k r hr (a + d) (by omega)] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.length_map, List.length_attach, List.length_range] at h1
            by_cases hlt : idx < d
            · rw [List.getElem_append_left (by simp; exact hlt)]; simp [List.getElem_range]
            · have heq : idx = d := by omega
              subst heq; rw [List.getElem_append_right (by simp)]; simp [List.getElem_range]
        rw [hstep, List.countP_append, List.countP_singleton]
        have hih := ih (by omega)
        rw [Nat.add_mod, hih]
        have hadd : gkVert k r (a + (d + 1)) hr had = gkVert k r (a + d + 1) hr (by omega) := by
          apply Fin.ext; dsimp [gkVert]; omega
        rw [hadd]
        have hinc : (gkTrackEdge k r hr (a + d) (by omega)).incident z ↔
            z = gkVert k r (a + d) hr (by omega) ∨ z = gkVert k r (a + d + 1) hr (by omega) := by
          unfold UEdge.incident gkTrackEdge UEdge.u UEdge.v; simp [eq_comm]
        have hne_end :
            gkVert k r (a + d) hr (by omega) ≠ gkVert k r (a + d + 1) hr (by omega) := by
          intro h; have := congrArg (gkPos k) h; rw [gkPos_gkVert, gkPos_gkVert] at this; omega
        by_cases hz1 : z = gkVert k r (a + d) hr (by omega)
        · have hz2 : z ≠ gkVert k r (a + d + 1) hr (by omega) := hz1 ▸ hne_end
          have hdec : decide ((gkTrackEdge k r hr (a + d) (by omega)).incident z) = true := by
            rw [decide_eq_true_iff, hinc]; exact Or.inl hz1
          rw [hdec]; simp only [eq_self, hz1, hne_end, ↓reduceIte]; omega
        · by_cases hz2 : z = gkVert k r (a + d + 1) hr (by omega)
          · have hdec : decide ((gkTrackEdge k r hr (a + d) (by omega)).incident z) = true := by
              rw [decide_eq_true_iff, hinc]; exact Or.inr hz2
            rw [hdec]; simp only [eq_self, hz2, Ne.symm hne_end, ↓reduceIte]; omega
          · have hdec : decide ((gkTrackEdge k r hr (a + d) (by omega)).incident z) = false := by
              rw [decide_eq_false_iff_not, hinc]; push Not; exact ⟨hz1, hz2⟩
            rw [hdec]; simp only [Bool.false_eq_true, hz1, hz2, ↓reduceIte]; omega
  unfold gkTrackPath
  by_cases h1 : p₁ < p₂
  · simp only [h1, ↓reduceDIte]
    have h := hasc p₁ (p₂ - p₁) (by omega)
    have hpeq : gkVert k r (p₁ + (p₂ - p₁)) hr (by omega) = gkVert k r p₂ hr hp₂ :=
      eq_gkVert_of_track_pos (gkTrack_gkVert _ _ _ _ _) (by rw [gkPos_gkVert]; omega)
    simpa only [hpeq] using h
  · by_cases h2 : p₂ < p₁
    · simp only [h1, h2, ↓reduceDIte]
      have h := hasc p₂ (p₁ - p₂) (by omega)
      have hpeq : gkVert k r (p₂ + (p₁ - p₂)) hr (by omega) = gkVert k r p₁ hr hp₁ :=
        eq_gkVert_of_track_pos (gkTrack_gkVert _ _ _ _ _) (by rw [gkPos_gkVert]; omega)
      rw [h, hpeq, Nat.add_comm]
    · simp only [h1, h2, ↓reduceDIte]
      have hp : p₁ = p₂ := by omega
      subst hp
      by_cases hz : z = gkVert k r p₁ hr hp₁ <;> simp [hz]

/-- Explicit shortest path in `G_k` between any two vertices `u, v : Fin (3 * (k + 1))`. -/
def gkShortestPath (k : Nat) (u v : Fin (3 * (k + 1))) : List (UEdge (3 * (k + 1))) :=
  if hreq : gkTrack k u = gkTrack k v then
    gkTrackPath k (gkTrack k u) (gkTrack_lt_three k u) (gkPos k u) (gkPos k v)
      (gkPos_le_k k u) (gkPos_le_k k v)
  else if gkPos k u + gkPos k v + 1 ≤ (k - gkPos k u) + (k - gkPos k v) + 1 then
    let te := UEdge.ofNe (show gkVert k (gkTrack k u) 0 (gkTrack_lt_three k u) (Nat.zero_le k) ≠
        gkVert k (gkTrack k v) 0 (gkTrack_lt_three k v) (Nat.zero_le k) by
      intro h; have := congrArg (gkTrack k) h; rw [gkTrack_gkVert, gkTrack_gkVert] at this
      exact hreq this)
    gkTrackPath k (gkTrack k u) (gkTrack_lt_three k u) (gkPos k u) 0
      (gkPos_le_k k u) (Nat.zero_le k) ++ [te] ++
      gkTrackPath k (gkTrack k v) (gkTrack_lt_three k v) 0 (gkPos k v)
        (Nat.zero_le k) (gkPos_le_k k v)
  else
    let te := UEdge.ofNe (show gkVert k (gkTrack k u) k (gkTrack_lt_three k u) le_rfl ≠
        gkVert k (gkTrack k v) k (gkTrack_lt_three k v) le_rfl by
      intro h; have := congrArg (gkTrack k) h; rw [gkTrack_gkVert, gkTrack_gkVert] at this
      exact hreq this)
    gkTrackPath k (gkTrack k u) (gkTrack_lt_three k u) (gkPos k u) k
      (gkPos_le_k k u) le_rfl ++ [te] ++
      gkTrackPath k (gkTrack k v) (gkTrack_lt_three k v) k (gkPos k v)
        le_rfl (gkPos_le_k k v)

private theorem gkShortestPath_length (k : Nat) (u v : Fin (3 * (k + 1))) :
    (gkShortestPath k u v).length = gkMetricDist k u v := by
  unfold gkShortestPath gkMetricDist; dsimp only
  by_cases h1 : gkTrack k u = gkTrack k v
  · simp only [h1, ↓reduceDIte, ↓reduceIte, gkTrackPath_length]
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    have hpu := gkPos_le_k k u; have hpv := gkPos_le_k k v
    by_cases h2 : gkPos k u + gkPos k v + 1 ≤ (k - gkPos k u) + (k - gkPos k v) + 1
    · simp only [h2, ↓reduceIte, List.length_append, List.length_singleton, gkTrackPath_length]
      split_ifs <;> omega
    · simp only [h2, ↓reduceIte, List.length_append, List.length_singleton, gkTrackPath_length]
      split_ifs <;> omega

private theorem gkShortestPath_mem_adj (k : Nat) (u v : Fin (3 * (k + 1)))
    (e : UEdge (3 * (k + 1))) (he : e ∈ gkShortestPath k u v) :
    gkAdj k e.u e.v = true := by
  unfold gkShortestPath at he
  by_cases h1 : gkTrack k u = gkTrack k v
  · simp only [h1, ↓reduceDIte] at he
    exact gkTrackPath_mem_adj _ _ _ _ _ _ _ _ he
  · simp only [h1, ↓reduceDIte] at he
    by_cases h2 : gkPos k u + gkPos k v + 1 ≤ (k - gkPos k u) + (k - gkPos k v) + 1
    · simp only [h2, ↓reduceIte, List.mem_append, List.mem_singleton] at he
      rcases he with (h | rfl) | h
      · exact gkTrackPath_mem_adj _ _ _ _ _ _ _ _ h
      · unfold UEdge.ofNe gkAdj UEdge.u UEdge.v; dsimp only
        split_ifs <;> simp [gkTrack_gkVert, gkPos_gkVert, h1, Ne.symm h1]
      · exact gkTrackPath_mem_adj _ _ _ _ _ _ _ _ h
    · simp only [h2, ↓reduceIte, List.mem_append, List.mem_singleton] at he
      rcases he with (h | rfl) | h
      · exact gkTrackPath_mem_adj _ _ _ _ _ _ _ _ h
      · unfold UEdge.ofNe gkAdj UEdge.u UEdge.v; dsimp only
        split_ifs <;> simp [gkTrack_gkVert, gkPos_gkVert, h1, Ne.symm h1]
      · exact gkTrackPath_mem_adj _ _ _ _ _ _ _ _ h

private theorem gkShortestPath_deg_parity (k : Nat) (u v z : Fin (3 * (k + 1))) :
    ((gkShortestPath k u v).countP (fun e => decide (e.incident z))) % 2 =
      ((if z = u then 1 else 0) + (if z = v then 1 else 0)) % 2 := by
  unfold gkShortestPath
  split
  · next h1 =>
    rw [gkTrackPath_deg_parity]
    have hu : gkVert k (gkTrack k u) (gkPos k u) (gkTrack_lt_three k u) (gkPos_le_k k u) = u :=
      gkVert_eta k u
    have hv : gkVert k (gkTrack k u) (gkPos k v) (gkTrack_lt_three k u) (gkPos_le_k k v) = v := by
      apply Fin.ext; dsimp [gkVert]; rw [h1]; exact fin_val_of_track_pos k v
    rw [hu, hv]
  · next h1 =>
    dsimp
    by_cases h2 : gkPos k u + gkPos k v + 1 ≤ (k - gkPos k u) + (k - gkPos k v) + 1
    · simp only [h2, ↓reduceIte, List.countP_append, List.countP_singleton]
      have hpa := gkTrackPath_deg_parity k (gkTrack k u) (gkTrack_lt_three k u)
        (gkPos k u) 0 (gkPos_le_k k u) (Nat.zero_le k) z
      have hpb := gkTrackPath_deg_parity k (gkTrack k v) (gkTrack_lt_three k v)
        0 (gkPos k v) (Nat.zero_le k) (gkPos_le_k k v) z
      rw [gkVert_eta] at hpa hpb
      set a := gkVert k (gkTrack k u) 0 (gkTrack_lt_three k u) (Nat.zero_le k)
      set b := gkVert k (gkTrack k v) 0 (gkTrack_lt_three k v) (Nat.zero_le k)
      have hab : a ≠ b := by
        intro h; have := congrArg (gkTrack k) h; rw [gkTrack_gkVert, gkTrack_gkVert] at this
        exact h1 this
      have hinc : (UEdge.ofNe hab).incident z ↔ z = a ∨ z = b := UEdge.incident_ofNe hab
      have hmid : (if decide ((UEdge.ofNe hab).incident z) then 1 else 0) =
          (if z = a then 1 else 0) + (if z = b then 1 else 0) := by
        by_cases hza : z = a
        · have hd : decide ((UEdge.ofNe hab).incident z) = true := by
            rw [decide_eq_true_iff, hinc]; exact Or.inl hza
          rw [hd, hza]; simp [hab]
        · by_cases hzb : z = b
          · have hd : decide ((UEdge.ofNe hab).incident z) = true := by
              rw [decide_eq_true_iff, hinc]; exact Or.inr hzb
            rw [hd, hzb]; simp [Ne.symm hab]
          · have hd : decide ((UEdge.ofNe hab).incident z) = false := by
              rw [decide_eq_false_iff_not, hinc]; push Not; exact ⟨hza, hzb⟩
            rw [hd]; simp [hza, hzb]
      rw [hmid, Nat.add_mod, Nat.add_mod (List.countP _ _), hpa, hpb]
      omega
    · simp only [h2, ↓reduceIte, List.countP_append, List.countP_singleton]
      have hpa := gkTrackPath_deg_parity k (gkTrack k u) (gkTrack_lt_three k u)
        (gkPos k u) k (gkPos_le_k k u) le_rfl z
      have hpb := gkTrackPath_deg_parity k (gkTrack k v) (gkTrack_lt_three k v)
        k (gkPos k v) le_rfl (gkPos_le_k k v) z
      rw [gkVert_eta] at hpa hpb
      set a := gkVert k (gkTrack k u) k (gkTrack_lt_three k u) le_rfl
      set b := gkVert k (gkTrack k v) k (gkTrack_lt_three k v) le_rfl
      have hab : a ≠ b := by
        intro h; have := congrArg (gkTrack k) h; rw [gkTrack_gkVert, gkTrack_gkVert] at this
        exact h1 this
      have hinc : (UEdge.ofNe hab).incident z ↔ z = a ∨ z = b := UEdge.incident_ofNe hab
      have hmid : (if decide ((UEdge.ofNe hab).incident z) then 1 else 0) =
          (if z = a then 1 else 0) + (if z = b then 1 else 0) := by
        by_cases hza : z = a
        · have hd : decide ((UEdge.ofNe hab).incident z) = true := by
            rw [decide_eq_true_iff, hinc]; exact Or.inl hza
          rw [hd, hza]; simp [hab]
        · by_cases hzb : z = b
          · have hd : decide ((UEdge.ofNe hab).incident z) = true := by
              rw [decide_eq_true_iff, hinc]; exact Or.inr hzb
            rw [hd, hzb]; simp [Ne.symm hab]
          · have hd : decide ((UEdge.ofNe hab).incident z) = false := by
              rw [decide_eq_false_iff_not, hinc]; push Not; exact ⟨hza, hzb⟩
            rw [hd]; simp [hza, hzb]
      rw [hmid, Nat.add_mod, Nat.add_mod (List.countP _ _), hpa, hpb]
      omega

private theorem list_countP_sum_deg_mod_two {n : Nat} (L : List (UEdge n)) (S : Finset (Fin n)) :
    (∑ v ∈ S, L.countP (fun e => decide (e.incident v))) % 2 =
      (L.countP (fun e => decide (e.crosses S))) % 2 := by
  induction L with
  | nil => simp
  | cons e es ih =>
      have h1 : (∑ v ∈ S, (e :: es).countP (fun x => decide (x.incident v))) =
          (∑ v ∈ S, if e.incident v then 1 else 0) +
          (∑ v ∈ S, es.countP (fun x => decide (x.incident v))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hinc : e.incident v
        · simp [List.countP_cons, hinc]; omega
        · simp [List.countP_cons, hinc]
      have h2 : (∑ v ∈ S, if e.incident v then (1 : Nat) else 0) =
          (if e.u ∈ S then 1 else 0) + (if e.v ∈ S then 1 else 0) := by
        have hne := e.ne
        have hsp : ∀ v : Fin n, (if e.incident v then (1 : Nat) else 0) =
            (if v = e.u then 1 else 0) + (if v = e.v then 1 else 0) := by
          intro v; unfold UEdge.incident
          by_cases ha : v = e.u
          · subst ha; simp [hne, eq_comm]
          · by_cases hb : v = e.v
            · subst hb; simp [ha, eq_comm]
            · simp [ha, hb, Ne.symm ha, Ne.symm hb]
        rw [Finset.sum_congr rfl fun v _ => hsp v, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      rw [h1, h2]
      by_cases hcr : e.crosses S
      · have hdec : decide (e.crosses S) = true := decide_eq_true hcr
        rw [List.countP_cons, hdec]
        unfold UEdge.crosses at hcr
        rcases hcr with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> (simp [hu, hv]; omega)
      · have hdec : decide (e.crosses S) = false := decide_eq_false hcr
        rw [List.countP_cons, hdec]
        unfold UEdge.crosses at hcr
        by_cases hu : e.u ∈ S <;> by_cases hv : e.v ∈ S
        · simp [hu, hv]; omega
        · exact absurd (Or.inl ⟨hu, hv⟩) hcr
        · exact absurd (Or.inr ⟨hv, hu⟩) hcr
        · simp [hu, hv]; omega

private theorem gkShortestPath_crosses_of_sep (k : Nat)
    (S : Finset (Fin (3 * (k + 1)))) {u v : Fin (3 * (k + 1))} (hu : u ∈ S) (hv : v ∉ S) :
    1 ≤ (gkShortestPath k u v).countP (fun e => decide (e.crosses S)) := by
  have hmod := list_countP_sum_deg_mod_two (gkShortestPath k u v) S
  have hsum : (∑ z ∈ S, (gkShortestPath k u v).countP (fun e => decide (e.incident z))) % 2 = 1 := by
    have hcongr : ∀ T : Finset (Fin (3 * (k + 1))),
        (∑ z ∈ T, (gkShortestPath k u v).countP (fun e => decide (e.incident z))) % 2 =
        (∑ z ∈ T, ((if z = u then 1 else 0) + (if z = v then 1 else 0))) % 2 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
            gkShortestPath_deg_parity k u v a, ih, ← Nat.add_mod]
    rw [hcongr S, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', hu, hv]
  omega

/-- **Exact Shortest-Path Metric Lower Bound `OPT_metric(G_k) ≥ 4k + 2` (`gk_metric_tour_len_ge`):**
for every `k ≥ 1` and every Hamiltonian tour `π : Equiv.Perm (Fin (3 * (k + 1)))`,
`4k + 2 ≤ tourLen (gkMetricCost k) π`. -/
theorem gk_metric_tour_len_ge {k : Nat} (hk : 1 ≤ k) (π : Equiv.Perm (Fin (3 * (k + 1)))) :
    (4 * (k : ℚ) + 2) ≤ tourLen (by omega) (gkMetricCost k) π := by
  let N := 3 * (k + 1)
  have hN0 : 0 < N := by omega
  let L : List (UEdge N) :=
    (List.finRange N).flatMap fun i => gkShortestPath k (π i) (π (nextFin hN0 i))
  have hL_len : (L.length : ℚ) = tourLen hN0 (gkMetricCost k) π := by
    have hflat_len : ∀ ls : List (Fin N),
        (((ls.flatMap fun i => gkShortestPath k (π i) (π (nextFin hN0 i))).length : Nat) : ℚ) =
        (ls.map fun i => (gkMetricDist k (π i) (π (nextFin hN0 i)) : ℚ)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons i is ih =>
          simp only [List.flatMap_cons, List.length_append, gkShortestPath_length,
            Nat.cast_add, List.map_cons, List.sum_cons, ih]
    dsimp [L, tourLen, gkMetricCost]
    rw [hflat_len, ← List.sum_toFinset _ (List.nodup_finRange N)]
    have hto : (List.finRange N).toFinset = Finset.univ := by ext i; simp
    rw [hto]
  rw [← hL_len]
  suffices hnat : 4 * k + 2 ≤ L.length by exact_mod_cast hnat
  have hL_adj : ∀ e ∈ L, gkAdj k e.u e.v = true := by
    intro e he; rw [List.mem_flatMap] at he
    rcases he with ⟨i, _, hi⟩; exact gkShortestPath_mem_adj k _ _ e hi
  have hL_even_deg : ∀ z : Fin N, (L.countP (fun e => decide (e.incident z))) % 2 = 0 := by
    intro z
    have hflat : ∀ ls : List (Fin N),
        ((ls.flatMap fun i => gkShortestPath k (π i) (π (nextFin hN0 i))).countP
          (fun e => decide (e.incident z))) % 2 =
        ((ls.map fun i => (if z = π i then 1 else 0) +
          (if z = π (nextFin hN0 i) then 1 else 0)).sum) % 2 := by
      intro ls
      induction ls with
      | nil => simp
      | cons i is ih =>
          simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons]
          rw [Nat.add_mod, gkShortestPath_deg_parity k _ _ z, ih, ← Nat.add_mod]
    dsimp [L]; rw [hflat]
    have hsum1 : ((List.finRange N).map fun i => if z = π i then 1 else 0).sum = 1 := by
      rw [← List.sum_toFinset _ (List.nodup_finRange N)]
      have hto : (List.finRange N).toFinset = Finset.univ := by ext i; simp
      rw [hto]
      have hiff : ∀ i : Fin N, (z = π i) ↔ (i = π.symm z) := fun i =>
        ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
      calc ∑ i : Fin N, (if z = π i then 1 else 0)
          = ∑ i : Fin N, (if i = π.symm z then 1 else 0) :=
            Finset.sum_congr rfl fun i _ => by simp [hiff i]
        _ = 1 := by simp
    have hsum2 : ((List.finRange N).map fun i => if z = π (nextFin hN0 i) then 1 else 0).sum = 1 := by
      rw [← List.sum_toFinset _ (List.nodup_finRange N)]
      have hto : (List.finRange N).toFinset = Finset.univ := by ext i; simp
      rw [hto]
      have hiff : ∀ i : Fin N, (z = π (nextFin hN0 i)) ↔ (i = prevFin hN0 (π.symm z)) := by
        intro i; constructor
        · intro h
          have h1 : nextFin hN0 i = π.symm z := by rw [h, Equiv.symm_apply_apply]
          rw [← h1, prevFin_nextFin]
        · intro h; rw [h, nextFin_prevFin, Equiv.apply_symm_apply]
      calc ∑ i : Fin N, (if z = π (nextFin hN0 i) then 1 else 0)
          = ∑ i : Fin N, (if i = prevFin hN0 (π.symm z) then 1 else 0) :=
            Finset.sum_congr rfl fun i _ => by simp [hiff i]
        _ = 1 := by simp
    have hsplit : ((List.finRange N).map fun i =>
        (if z = π i then 1 else 0) + (if z = π (nextFin hN0 i) then 1 else 0)).sum =
      ((List.finRange N).map fun i => if z = π i then 1 else 0).sum +
      ((List.finRange N).map fun i => if z = π (nextFin hN0 i) then 1 else 0).sum := by
      generalize List.finRange N = ls
      induction ls with
      | nil => simp
      | cons a as ih => simp [ih]; omega
    rw [hsplit, hsum1, hsum2]
  have hL_cut_even : ∀ S : Finset (Fin N), (L.countP (fun e => decide (e.crosses S))) % 2 = 0 := by
    intro S
    rw [← list_countP_sum_deg_mod_two L S]
    have h0 : ∀ T : Finset (Fin N),
        (∑ v ∈ T, L.countP (fun e => decide (e.incident v))) % 2 = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Nat.add_mod, hL_even_deg a, ih]
    exact h0 S
  have hL_cut_ge_two : ∀ S : Finset (Fin N), S.Nonempty → S ≠ Finset.univ →
      2 ≤ L.countP (fun e => decide (e.crosses S)) := by
    intro S hne hproper
    have hnotall : ∃ b : Fin N, b ∉ S := by
      by_contra hall; push Not at hall; apply hproper; ext x; simp [hall x]
    rcases hne with ⟨a, ha⟩
    rcases hnotall with ⟨b, hb⟩
    have hex : ∃ i : Fin N, π i ∈ S ∧ π (nextFin hN0 i) ∉ S := by
      have hwalk : ∀ (d : Nat) (x : Fin N),
          π x ∈ S → π ⟨(x.val + d) % N, Nat.mod_lt _ hN0⟩ ∉ S →
          ∃ i : Fin N, π i ∈ S ∧ π (nextFin hN0 i) ∉ S := by
        intro d
        induction d with
        | zero =>
            intro x hx hnx
            have heq : (⟨(x.val + 0) % N, Nat.mod_lt _ hN0⟩ : Fin N) = x := by
              apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
            rw [heq] at hnx; exact absurd hx hnx
        | succ d ih =>
            intro x hx hnx
            by_cases hnext : π (nextFin hN0 x) ∈ S
            · refine ih (nextFin hN0 x) hnext ?_
              have heq : (⟨((nextFin hN0 x).val + d) % N, Nat.mod_lt _ hN0⟩ : Fin N) =
                  ⟨(x.val + (d + 1)) % N, Nat.mod_lt _ hN0⟩ := by
                apply Fin.ext; dsimp [nextFin]; rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + d = d + 1 by omega]
              rwa [heq]
            · exact ⟨x, hx, hnext⟩
      let ia := π.symm a; let ib := π.symm b
      refine hwalk ((ib.val + N - ia.val) % N) ia (by simpa [ia] using ha) ?_
      have heq : (⟨(ia.val + (ib.val + N - ia.val) % N) % N, Nat.mod_lt _ hN0⟩ : Fin N) = ib := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod_mod, show ia.val + (ib.val + N - ia.val) = ib.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
      rw [heq]; simpa [ib] using hb
    rcases hex with ⟨i0, hi0a, hi0b⟩
    have hge1 : 1 ≤ (gkShortestPath k (π i0) (π (nextFin hN0 i0))).countP
        (fun e => decide (e.crosses S)) := gkShortestPath_crosses_of_sep k S hi0a hi0b
    have hLge1 : 1 ≤ L.countP (fun e => decide (e.crosses S)) := by
      have hmem : i0 ∈ List.finRange N := List.mem_finRange i0
      rcases List.mem_iff_append.mp hmem with ⟨l1, l2, hls⟩
      dsimp only [L]
      rw [hls, List.flatMap_append, List.flatMap_cons, List.countP_append, List.countP_append]
      exact le_trans hge1 (le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    have hev := hL_cut_even S
    omega
  -- Edge multiplicities and cut decomposition using `gkAdj_edge_classify`
  let mult : UEdge N → Nat := fun e => L.count e
  let mTrack (r : Nat) (hr : r < 3) (j : Nat) (hj : j < k) : Nat :=
    mult (gkTrackEdge k r hr j hj)
  let eL01 := gkLeftTriEdge k 0 1 (by decide) (by decide) (by decide)
  let eL02 := gkLeftTriEdge k 0 2 (by decide) (by decide) (by decide)
  let eL12 := gkLeftTriEdge k 1 2 (by decide) (by decide) (by decide)
  let eR01 := gkRightTriEdge k 0 1 (by decide) (by decide) (by decide)
  let eR02 := gkRightTriEdge k 0 2 (by decide) (by decide) (by decide)
  let eR12 := gkRightTriEdge k 1 2 (by decide) (by decide) (by decide)
  let sumTL : Nat := mult eL01 + mult eL02 + mult eL12
  let sumTR : Nat := mult eR01 + mult eR02 + mult eR12
  let sumTrack (r : Nat) (hr : r < 3) : Nat := ∑ j : Fin k, mTrack r hr j.val j.isLt
  have hcountP_eq_sum : ∀ P : UEdge N → Bool,
      L.countP P = ∑ e : UEdge N, if P e then mult e else 0 := by
    have hgen : ∀ (ls : List (UEdge N)) (P : UEdge N → Bool),
        ls.countP P = ∑ e : UEdge N, if P e then ls.count e else 0 := by
      intro ls P
      induction ls with
      | nil => simp
      | cons a as ih =>
          rw [List.countP_cons, ih]
          have hstep : ∀ e : UEdge N, (if P e then (a :: as).count e else 0) =
              (if e = a then (if P e then 1 else 0) else 0) + (if P e then as.count e else 0) := by
            intro e
            by_cases he : e = a
            · subst he; rw [List.count_cons_self]; by_cases hP : P e <;> simp [hP]; omega
            · rw [List.count_cons_of_ne (Ne.symm he)]; simp [he]
          rw [Finset.sum_congr rfl fun e _ => hstep e, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']; omega
    intro P; exact hgen L P
  -- Helper: evaluate `L.countP (fun e => decide (e.crosses S))` when restricted to a finite set `F`
  have hlen_ge : sumTrack 0 (by decide) + sumTrack 1 (by decide) + sumTrack 2 (by decide) +
      sumTL + sumTR ≤ L.length := by
    have hlen_sum : L.length = ∑ e : UEdge N, mult e := by
      have h := hcountP_eq_sum (fun _ => true)
      simp only [List.countP_true, ↓reduceIte] at h; exact h
    rw [hlen_sum]
    let trackSet (r : Nat) (hr : r < 3) : Finset (UEdge N) :=
      Finset.univ.image fun j : Fin k => gkTrackEdge k r hr j.val j.isLt
    let triSet : Finset (UEdge N) := {eL01, eL02, eL12, eR01, eR02, eR12}
    have htr_inj : ∀ (r : Nat) (hr : r < 3),
        Function.Injective (fun j : Fin k => gkTrackEdge k r hr j.val j.isLt) := by
      intro r hr j1 j2 heq
      have hv := congrArg (fun e => gkPos k e.u) heq
      simp [gkTrackEdge, UEdge.u, gkPos_gkVert] at hv; exact Fin.ext hv
    have hsum_tr : ∀ (r : Nat) (hr : r < 3),
        ∑ e ∈ trackSet r hr, mult e = sumTrack r hr := fun r hr =>
      Finset.sum_image fun i _ j _ h => htr_inj r hr h
    have hdisj_tr : ∀ r1 r2 (h1 : r1 < 3) (h2 : r2 < 3), r1 ≠ r2 →
        Disjoint (trackSet r1 h1) (trackSet r2 h2) := by
      intro r1 r2 h1 h2 hne; rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨j2, _, heq⟩
      have hv := congrArg (fun x => gkTrack k x.u) heq
      simp [gkTrackEdge, UEdge.u, gkTrack_gkVert] at hv; exact hne hv.symm
    have hdisj_tri : ∀ (r : Nat) (hr : r < 3), Disjoint (trackSet r hr) triSet := by
      intro r hr; rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨j, _, rfl⟩
      simp only [triSet, Finset.mem_insert, Finset.mem_singleton] at he2
      rcases he2 with h | h | h | h | h | h <;>
      · have hv := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
        simp [eL01, eL02, eL12, eR01, eR02, eR12, gkTrackEdge, gkLeftTriEdge, gkRightTriEdge,
          UEdge.u, UEdge.v, gkTrack_gkVert] at hv; omega
    have htri_sum : ∑ e ∈ triSet, mult e = sumTL + sumTR := by
      have hne_pair : ∀ (a b : UEdge N),
          (gkPos k a.u ≠ gkPos k b.u ∨ gkTrack k a.u ≠ gkTrack k b.u ∨
           gkTrack k a.v ≠ gkTrack k b.v) → a ≠ b := by
        intro a b h heq; subst heq; simp at h
      have h1 : eL01 ∉ ({eL02, eL12, eR01, eR02, eR12} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hne_pair _ _ ?_, hne_pair _ _ ?_, hne_pair _ _ ?_, hne_pair _ _ ?_, hne_pair _ _ ?_⟩ <;>
          (simp [eL01, eL02, eL12, eR01, eR02, eR12, gkLeftTriEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, gkPos_gkVert]; try omega)
      have h2 : eL02 ∉ ({eL12, eR01, eR02, eR12} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hne_pair _ _ ?_, hne_pair _ _ ?_, hne_pair _ _ ?_, hne_pair _ _ ?_⟩ <;>
          (simp [eL02, eL12, eR01, eR02, eR12, gkLeftTriEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, gkPos_gkVert]; try omega)
      have h3 : eL12 ∉ ({eR01, eR02, eR12} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hne_pair _ _ ?_, hne_pair _ _ ?_, hne_pair _ _ ?_⟩ <;>
          (simp [eL12, eR01, eR02, eR12, gkLeftTriEdge, gkRightTriEdge, UEdge.u, UEdge.v,
            gkTrack_gkVert, gkPos_gkVert]; try omega)
      have h4 : eR01 ∉ ({eR02, eR12} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hne_pair _ _ ?_, hne_pair _ _ ?_⟩ <;>
          simp [eR01, eR02, eR12, gkRightTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert]
      have h5 : eR02 ≠ eR12 :=
        hne_pair _ _ (by simp [eR02, eR12, gkRightTriEdge, UEdge.u, gkTrack_gkVert])
      dsimp [triSet, sumTL, sumTR]
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_insert h4, Finset.sum_pair h5]
      omega
    let allE := ((trackSet 0 (by decide) ∪ trackSet 1 (by decide)) ∪ trackSet 2 (by decide)) ∪ triSet
    have hle_all : ∑ e ∈ allE, mult e ≤ ∑ e : UEdge N, mult e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ allE) fun _ _ _ => Nat.zero_le _
    have hEq_all : ∑ e ∈ allE, mult e =
        sumTrack 0 (by decide) + sumTrack 1 (by decide) + sumTrack 2 (by decide) +
        (sumTL + sumTR) := by
      dsimp [allE]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
        exact ⟨⟨hdisj_tri 0 _, hdisj_tri 1 _⟩, hdisj_tri 2 _⟩)]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_union_left]
        exact ⟨hdisj_tr 0 2 _ _ (by decide), hdisj_tr 1 2 _ _ (by decide)⟩)]
      rw [Finset.sum_union (hdisj_tr 0 1 _ _ (by decide))]
      rw [hsum_tr 0, hsum_tr 1, hsum_tr 2, htri_sum]
    omega
  let degTL (r : Nat) : Nat :=
    if r = 0 then mult eL01 + mult eL02
    else if r = 1 then mult eL01 + mult eL12
    else mult eL02 + mult eL12
  let degTR (r : Nat) : Nat :=
    if r = 0 then mult eR01 + mult eR02
    else if r = 1 then mult eR01 + mult eR12
    else mult eR02 + mult eR12
  have h2TL : degTL 0 + degTL 1 + degTL 2 = 2 * sumTL := by dsimp [degTL, sumTL]; omega
  have h2TR : degTR 0 + degTR 1 + degTR 2 = 2 * sumTR := by dsimp [degTR, sumTR]; omega
  -- Helper: classify any `mult e ≠ 0` edge crossing `S` via `gkAdj_edge_classify`
  have hprefix_cut : ∀ (r : Nat) (hr : r < 3) (j : Nat) (hj : j < k),
      let S : Finset (Fin N) := Finset.univ.filter fun v => gkTrack k v = r ∧ gkPos k v ≤ j
      L.countP (fun e => decide (e.crosses S)) = mTrack r hr j hj + degTL r := by
    intro r hr j hj; dsimp only
    let S : Finset (Fin N) := Finset.univ.filter fun v => gkTrack k v = r ∧ gkPos k v ≤ j
    rw [hcountP_eq_sum]
    let eT := gkTrackEdge k r hr j hj
    let eA := if r = 0 then eL01 else if r = 1 then eL01 else eL02
    let eB := if r = 0 then eL02 else if r = 1 then eL12 else eL12
    have hAB_val : mult eA + mult eB = degTL r := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl <;> rfl
    have hcrT : eT.crosses S := by
      left; simp [eT, gkTrackEdge, UEdge.u, UEdge.v, S, gkTrack_gkVert, gkPos_gkVert]
    have hcrA : eA.crosses S := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl <;>
        simp [eA, eL01, eL02, eL12, UEdge.crosses, gkLeftTriEdge, UEdge.u, UEdge.v, S,
          gkTrack_gkVert, gkPos_gkVert]
    have hcrB : eB.crosses S := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl <;>
        simp [eB, eL01, eL02, eL12, UEdge.crosses, gkLeftTriEdge, UEdge.u, UEdge.v, S,
          gkTrack_gkVert, gkPos_gkVert]
    have hdTA : eT ≠ eA := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with rfl | rfl | rfl <;>
        simp [eT, eA, eL01, eL02, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v,
          gkTrack_gkVert] at this
    have hdTB : eT ≠ eB := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with rfl | rfl | rfl <;>
        simp [eT, eB, eL02, eL12, gkTrackEdge, gkLeftTriEdge, UEdge.u, UEdge.v,
          gkTrack_gkVert] at this
    have hdAB : eA ≠ eB := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with rfl | rfl | rfl <;>
        simp [eA, eB, eL01, eL02, eL12, gkLeftTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert] at this
    have hsub : ∑ e : UEdge N, (if decide (e.crosses S) then mult e else 0) =
        ∑ e ∈ ({eT, eA, eB} : Finset (UEdge N)), (if decide (e.crosses S) then mult e else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
      by_cases hcr : e.crosses S
      · simp only [decide_eq_true hcr, ↓reduceIte]
        by_contra hnz
        rcases gkAdj_edge_classify k e (hL_adj e (List.count_pos_iff.mp (Nat.pos_of_ne_zero hnz)))
          with ⟨r', hr', j', hj', rfl⟩ | ⟨r1, r2, h1, h2, hlt, rfl | rfl⟩
        · unfold UEdge.crosses gkTrackEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr
          have hreq : r' = r := by omega
          have hjeq : j' = j := by omega
          subst hreq; subst hjeq; exact hnot (by simp [eT])
        · unfold UEdge.crosses gkLeftTriEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr
          have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hr3 with rfl | rfl | rfl
          · have : r1 = 0 ∧ (r2 = 1 ∨ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl | rfl⟩ <;> exact hnot (by simp [eA, eB, eL01, eL02])
          · have : (r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot (by simp [eA, eB, eL01, eL12])
          · have : (r1 = 0 ∨ r1 = 1) ∧ r2 = 2 := by omega
            rcases this with ⟨rfl | rfl, rfl⟩ <;> exact hnot (by simp [eA, eB, eL02, eL12])
        · unfold UEdge.crosses gkRightTriEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr
          omega
      · simp [hcr]
    have hnotT : eT ∉ ({eA, eB} : Finset (UEdge N)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hdTA, hdTB⟩
    rw [hsub, Finset.sum_insert hnotT, Finset.sum_pair hdAB]
    simp only [decide_eq_true hcrT, decide_eq_true hcrA, decide_eq_true hcrB, ↓reduceIte]
    dsimp [mTrack, eT]; omega
  have hsuffix_cut : ∀ (r : Nat) (hr : r < 3) (j : Nat) (hj : j < k),
      let S : Finset (Fin N) := Finset.univ.filter fun v => gkTrack k v = r ∧ j + 1 ≤ gkPos k v
      L.countP (fun e => decide (e.crosses S)) = mTrack r hr j hj + degTR r := by
    intro r hr j hj; dsimp only
    let S : Finset (Fin N) := Finset.univ.filter fun v => gkTrack k v = r ∧ j + 1 ≤ gkPos k v
    rw [hcountP_eq_sum]
    let eT := gkTrackEdge k r hr j hj
    let eA := if r = 0 then eR01 else if r = 1 then eR01 else eR02
    let eB := if r = 0 then eR02 else if r = 1 then eR12 else eR12
    have hAB_val : mult eA + mult eB = degTR r := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl <;> rfl
    have hcrT : eT.crosses S := by
      right; simp [eT, gkTrackEdge, UEdge.u, UEdge.v, S, gkTrack_gkVert, gkPos_gkVert]
    have hcrA : eA.crosses S := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl <;>
        (simp [eA, eR01, eR02, eR12, UEdge.crosses, gkRightTriEdge, UEdge.u, UEdge.v, S,
          gkTrack_gkVert, gkPos_gkVert]; omega)
    have hcrB : eB.crosses S := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl <;>
        (simp [eB, eR01, eR02, eR12, UEdge.crosses, gkRightTriEdge, UEdge.u, UEdge.v, S,
          gkTrack_gkVert, gkPos_gkVert]; omega)
    have hdTA : eT ≠ eA := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with rfl | rfl | rfl <;>
        simp [eT, eA, eR01, eR02, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v,
          gkTrack_gkVert] at this
    have hdTB : eT ≠ eB := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with rfl | rfl | rfl <;>
        simp [eT, eB, eR02, eR12, gkTrackEdge, gkRightTriEdge, UEdge.u, UEdge.v,
          gkTrack_gkVert] at this
    have hdAB : eA ≠ eB := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      intro h; have := congrArg (fun x => (gkTrack k x.u, gkTrack k x.v)) h
      rcases hr3 with rfl | rfl | rfl <;>
        simp [eA, eB, eR01, eR02, eR12, gkRightTriEdge, UEdge.u, UEdge.v, gkTrack_gkVert] at this
    have hsub : ∑ e : UEdge N, (if decide (e.crosses S) then mult e else 0) =
        ∑ e ∈ ({eT, eA, eB} : Finset (UEdge N)), (if decide (e.crosses S) then mult e else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
      by_cases hcr : e.crosses S
      · simp only [decide_eq_true hcr, ↓reduceIte]
        by_contra hnz
        rcases gkAdj_edge_classify k e (hL_adj e (List.count_pos_iff.mp (Nat.pos_of_ne_zero hnz)))
          with ⟨r', hr', j', hj', rfl⟩ | ⟨r1, r2, h1, h2, hlt, rfl | rfl⟩
        · unfold UEdge.crosses gkTrackEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr
          have hreq : r' = r := by omega
          have hjeq : j' = j := by omega
          subst hreq; subst hjeq; exact hnot (by simp [eT])
        · unfold UEdge.crosses gkLeftTriEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr
          omega
        · unfold UEdge.crosses gkRightTriEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr
          have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hr3 with rfl | rfl | rfl
          · have : r1 = 0 ∧ (r2 = 1 ∨ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl | rfl⟩ <;> exact hnot (by simp [eA, eB, eR01, eR02])
          · have : (r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot (by simp [eA, eB, eR01, eR12])
          · have : (r1 = 0 ∨ r1 = 1) ∧ r2 = 2 := by omega
            rcases this with ⟨rfl | rfl, rfl⟩ <;> exact hnot (by simp [eA, eB, eR02, eR12])
      · simp [hcr]
    have hnotT : eT ∉ ({eA, eB} : Finset (UEdge N)) := by
      rw [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hdTA, hdTB⟩
    rw [hsub, Finset.sum_insert hnotT, Finset.sum_pair hdAB]
    simp only [decide_eq_true hcrT, decide_eq_true hcrA, decide_eq_true hcrB, ↓reduceIte]
    dsimp [mTrack, eT]; omega
  have hinter_cut : ∀ (r : Nat) (hr : r < 3) (j₁ j₂ : Nat) (hj₁ : j₁ < k) (hj₂ : j₂ < k),
      j₁ < j₂ → 2 ≤ mTrack r hr j₁ hj₁ + mTrack r hr j₂ hj₂ := by
    intro r hr j₁ j₂ hj₁ hj₂ hlt12
    let S : Finset (Fin N) :=
      Finset.univ.filter fun v => gkTrack k v = r ∧ j₁ + 1 ≤ gkPos k v ∧ gkPos k v ≤ j₂
    have hneS : S.Nonempty := ⟨gkVert k r (j₁ + 1) hr (by omega), by
      simp [S, gkTrack_gkVert, gkPos_gkVert]; omega⟩
    have hpropS : S ≠ Finset.univ := by
      intro hU
      have h0 : gkVert k r 0 hr (Nat.zero_le k) ∈ S := by rw [hU]; exact Finset.mem_univ _
      simp [S, gkTrack_gkVert, gkPos_gkVert] at h0
    have hcut := hL_cut_ge_two S hneS hpropS
    rw [hcountP_eq_sum] at hcut
    let e1 := gkTrackEdge k r hr j₁ hj₁
    let e2 := gkTrackEdge k r hr j₂ hj₂
    have hd12 : e1 ≠ e2 := by
      intro h; have := congrArg (fun x => gkPos k x.u) h
      simp [e1, e2, gkTrackEdge, UEdge.u, gkPos_gkVert] at this; omega
    have hsub : ∑ e : UEdge N, (if decide (e.crosses S) then mult e else 0) =
        ∑ e ∈ ({e1, e2} : Finset (UEdge N)), (if decide (e.crosses S) then mult e else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
      by_cases hcr : e.crosses S
      · simp only [decide_eq_true hcr, ↓reduceIte]
        by_contra hnz
        rcases gkAdj_edge_classify k e (hL_adj e (List.count_pos_iff.mp (Nat.pos_of_ne_zero hnz)))
          with ⟨r', hr', j', hj', rfl⟩ | ⟨r1, r2, h1, h2, hlt, rfl | rfl⟩
        · unfold UEdge.crosses gkTrackEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr
          have hreq : r' = r := by omega
          subst hreq
          have hj_cases : j' = j₁ ∨ j' = j₂ := by omega
          rcases hj_cases with rfl | rfl <;> exact hnot (by simp [e1, e2])
        · unfold UEdge.crosses gkLeftTriEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr; omega
        · unfold UEdge.crosses gkRightTriEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert,
            gkPos_gkVert] at hcr; omega
      · simp [hcr]
    have hcr1 : e1.crosses S := by
      right; simp [e1, gkTrackEdge, UEdge.u, UEdge.v, S, gkTrack_gkVert, gkPos_gkVert]; omega
    have hcr2 : e2.crosses S := by
      left; simp [e2, gkTrackEdge, UEdge.u, UEdge.v, S, gkTrack_gkVert, gkPos_gkVert]; omega
    rw [hsub, Finset.sum_pair hd12] at hcut
    simp only [decide_eq_true hcr1, decide_eq_true hcr2, ↓reduceIte] at hcut
    exact hcut
  have hfull_track_cut : ∀ (r : Nat) (hr : r < 3), 2 ≤ degTL r + degTR r := by
    intro r hr
    let S : Finset (Fin N) := Finset.univ.filter fun v => gkTrack k v = r
    have hneS : S.Nonempty := ⟨gkVert k r 0 hr (Nat.zero_le k), by simp [S, gkTrack_gkVert]⟩
    have hpropS : S ≠ Finset.univ := by
      intro hU
      let r' := (r + 1) % 3; have hr' : r' < 3 := Nat.mod_lt _ (by decide)
      have hm : gkVert k r' 0 hr' (Nat.zero_le k) ∈ S := by rw [hU]; exact Finset.mem_univ _
      simp [S, gkTrack_gkVert, r'] at hm; omega
    have hcut := hL_cut_ge_two S hneS hpropS
    rw [hcountP_eq_sum] at hcut
    let eLA := if r = 0 then eL01 else if r = 1 then eL01 else eL02
    let eLB := if r = 0 then eL02 else if r = 1 then eL12 else eL12
    let eRA := if r = 0 then eR01 else if r = 1 then eR01 else eR02
    let eRB := if r = 0 then eR02 else if r = 1 then eR12 else eR12
    have hsub : ∑ e : UEdge N, (if decide (e.crosses S) then mult e else 0) =
        ∑ e ∈ ({eLA, eLB, eRA, eRB} : Finset (UEdge N)),
          (if decide (e.crosses S) then mult e else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
      by_cases hcr : e.crosses S
      · simp only [decide_eq_true hcr, ↓reduceIte]
        by_contra hnz
        rcases gkAdj_edge_classify k e (hL_adj e (List.count_pos_iff.mp (Nat.pos_of_ne_zero hnz)))
          with ⟨r', hr', j', hj', rfl⟩ | ⟨r1, r2, h1, h2, hlt, rfl | rfl⟩
        · unfold UEdge.crosses gkTrackEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert] at hcr; omega
        · unfold UEdge.crosses gkLeftTriEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert] at hcr
          have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hr3 with rfl | rfl | rfl
          · have : r1 = 0 ∧ (r2 = 1 ∨ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl | rfl⟩ <;> exact hnot (by simp [eLA, eLB, eL01, eL02])
          · have : (r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot (by simp [eLA, eLB, eL01, eL12])
          · have : (r1 = 0 ∨ r1 = 1) ∧ r2 = 2 := by omega
            rcases this with ⟨rfl | rfl, rfl⟩ <;> exact hnot (by simp [eLA, eLB, eL02, eL12])
        · unfold UEdge.crosses gkRightTriEdge UEdge.u UEdge.v at hcr
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, gkTrack_gkVert] at hcr
          have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases hr3 with rfl | rfl | rfl
          · have : r1 = 0 ∧ (r2 = 1 ∨ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl | rfl⟩ <;> exact hnot (by simp [eRA, eRB, eR01, eR02])
          · have : (r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 2) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hnot (by simp [eRA, eRB, eR01, eR12])
          · have : (r1 = 0 ∨ r1 = 1) ∧ r2 = 2 := by omega
            rcases this with ⟨rfl | rfl, rfl⟩ <;> exact hnot (by simp [eRA, eRB, eR02, eR12])
      · simp [hcr]
    have hle4 : ∑ e ∈ ({eLA, eLB, eRA, eRB} : Finset (UEdge N)), mult e ≤
        mult eLA + mult eLB + mult eRA + mult eRB := by
      have h1 : ∀ (a : UEdge N) (s : Finset (UEdge N)),
          ∑ e ∈ insert a s, mult e ≤ mult a + ∑ e ∈ s, mult e := by
        intro a s; by_cases ha : a ∈ s
        · rw [Finset.insert_eq_of_mem ha]; omega
        · rw [Finset.sum_insert ha]
      have s1 := h1 eLA {eLB, eRA, eRB}
      have s2 := h1 eLB {eRA, eRB}
      have s3 := h1 eRA {eRB}
      simp only [Finset.sum_singleton] at s3
      omega
    have h4eq : mult eLA + mult eLB + mult eRA + mult eRB = degTL r + degTR r := by
      have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr3 with rfl | rfl | rfl <;> (dsimp [eLA, eLB, eRA, eRB, degTL, degTR]; omega)
    have hite_le : ∑ e ∈ ({eLA, eLB, eRA, eRB} : Finset (UEdge N)),
        (if decide (e.crosses S) then mult e else 0) ≤
        ∑ e ∈ ({eLA, eLB, eRA, eRB} : Finset (UEdge N)), mult e :=
      Finset.sum_le_sum fun e _ => by split_ifs <;> omega
    omega
  have hmTrack_parity : ∀ (r : Nat) (hr : r < 3) (j : Nat) (hj : j < k),
      (mTrack r hr j hj + degTL r) % 2 = 0 ∧ 2 ≤ mTrack r hr j hj + degTL r ∧
      2 ≤ mTrack r hr j hj + degTR r := by
    intro r hr j hj
    let Sp : Finset (Fin N) := Finset.univ.filter fun v => gkTrack k v = r ∧ gkPos k v ≤ j
    have hneP : Sp.Nonempty := ⟨gkVert k r 0 hr (Nat.zero_le k), by
      simp [Sp, gkTrack_gkVert, gkPos_gkVert]⟩
    have hpropP : Sp ≠ Finset.univ := by
      intro hU; have hm : gkVert k r k hr le_rfl ∈ Sp := by rw [hU]; exact Finset.mem_univ _
      simp [Sp, gkTrack_gkVert, gkPos_gkVert] at hm; omega
    let Ss : Finset (Fin N) := Finset.univ.filter fun v => gkTrack k v = r ∧ j + 1 ≤ gkPos k v
    have hneS : Ss.Nonempty := ⟨gkVert k r k hr le_rfl, by
      simp [Ss, gkTrack_gkVert, gkPos_gkVert]; omega⟩
    have hpropS : Ss ≠ Finset.univ := by
      intro hU; have hm : gkVert k r 0 hr (Nat.zero_le k) ∈ Ss := by rw [hU]; exact Finset.mem_univ _
      simp [Ss, gkTrack_gkVert, gkPos_gkVert] at hm
    have hp1 := hprefix_cut r hr j hj
    have hp2 := hsuffix_cut r hr j hj
    dsimp only at hp1 hp2
    have hev := hL_cut_even Sp
    have hc1 := hL_cut_ge_two Sp hneP hpropP
    have hc2 := hL_cut_ge_two Ss hneS hpropS
    rw [hp1] at hev hc1
    rw [hp2] at hc2
    exact ⟨hev, hc1, hc2⟩
  have htrack_dichot : ∀ (r : Nat) (hr : r < 3),
      (degTL r % 2 = 1 ∧ 1 ≤ degTL r ∧ 1 ≤ degTR r ∧ k ≤ sumTrack r hr) ∨
      (degTL r % 2 = 0 ∧ (2 * k ≤ sumTrack r hr ∨
        (2 * k - 2 ≤ sumTrack r hr ∧ 2 ≤ degTL r ∧ 2 ≤ degTR r))) := by
    intro r hr
    by_cases hodd : degTL r % 2 = 1
    · left
      have hge1_L : 1 ≤ degTL r := by omega
      have hge1_all : ∀ j : Fin k, 1 ≤ mTrack r hr j.val j.isLt := by
        intro j; have := (hmTrack_parity r hr j.val j.isLt).1; omega
      have hsum_ge : k ≤ sumTrack r hr := by
        calc k = ∑ _j : Fin k, 1 := by simp
          _ ≤ ∑ j : Fin k, mTrack r hr j.val j.isLt := Finset.sum_le_sum fun j _ => hge1_all j
      have hparR : (mTrack r hr 0 (by omega) + degTR r) % 2 = 0 := by
        let Ss : Finset (Fin N) := Finset.univ.filter fun v => gkTrack k v = r ∧ 1 ≤ gkPos k v
        have hp2 := hsuffix_cut r hr 0 (by omega)
        dsimp only at hp2
        have hev := hL_cut_even Ss
        rw [hp2] at hev
        exact hev
      have hm0 := (hmTrack_parity r hr 0 (by omega)).1
      exact ⟨hodd, hge1_L, by omega, hsum_ge⟩
    · right
      have hevL : degTL r % 2 = 0 := by omega
      refine ⟨hevL, ?_⟩
      by_cases hex0 : ∃ j : Fin k, mTrack r hr j.val j.isLt = 0
      · right
        rcases hex0 with ⟨j0, hj0⟩
        have hpar0 := hmTrack_parity r hr j0.val j0.isLt
        have hTL2 : 2 ≤ degTL r := by omega
        have hTR2 : 2 ≤ degTR r := by omega
        have hge2_other : ∀ j : Fin k, j ≠ j0 → 2 ≤ mTrack r hr j.val j.isLt := by
          intro j hne
          have hpar := (hmTrack_parity r hr j.val j.isLt).1
          by_cases hlt : j.val < j0.val
          · have hc := hinter_cut r hr j.val j0.val j.isLt j0.isLt hlt; omega
          · have hgt : j0.val < j.val := by
              have : j.val ≠ j0.val := fun h => hne (Fin.ext h)
              omega
            have hc := hinter_cut r hr j0.val j.val j0.isLt j.isLt hgt; omega
        have hsum_ge : 2 * k - 2 ≤ sumTrack r hr := by
          have h2 : ∑ j ∈ Finset.univ.erase j0, 2 ≤
              ∑ j ∈ Finset.univ.erase j0, mTrack r hr j.val j.isLt :=
            Finset.sum_le_sum fun j hj => hge2_other j (Finset.ne_of_mem_erase hj)
          have hcard : (Finset.univ.erase j0 : Finset (Fin k)).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [Finset.sum_const, smul_eq_mul, hcard] at h2
          have hle_tot : ∑ j ∈ Finset.univ.erase j0, mTrack r hr j.val j.isLt ≤ sumTrack r hr :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
          omega
        exact ⟨hsum_ge, hTL2, hTR2⟩
      · left
        push Not at hex0
        have hge2_all : ∀ j : Fin k, 2 ≤ mTrack r hr j.val j.isLt := by
          intro j; have hpar := (hmTrack_parity r hr j.val j.isLt).1; have hnz := hex0 j; omega
        calc 2 * k = ∑ _j : Fin k, 2 := by simp; ring
          _ ≤ ∑ j : Fin k, mTrack r hr j.val j.isLt := Finset.sum_le_sum fun j _ => hge2_all j
  have hd0 := htrack_dichot 0 (by decide)
  have hd1 := htrack_dichot 1 (by decide)
  have hd2 := htrack_dichot 2 (by decide)
  have hf0 := hfull_track_cut 0 (by decide)
  have hf1 := hfull_track_cut 1 (by decide)
  have hf2 := hfull_track_cut 2 (by decide)
  have hle_TL0 : degTL 0 ≤ sumTL := by dsimp [degTL, sumTL]; omega
  have hle_TL1 : degTL 1 ≤ sumTL := by dsimp [degTL, sumTL]; omega
  have hle_TL2 : degTL 2 ≤ sumTL := by dsimp [degTL, sumTL]; omega
  have hle_TR0 : degTR 0 ≤ sumTR := by dsimp [degTR, sumTR]; omega
  have hle_TR1 : degTR 1 ≤ sumTR := by dsimp [degTR, sumTR]; omega
  have hle_TR2 : degTR 2 ≤ sumTR := by dsimp [degTR, sumTR]; omega
  rcases hd0 with ⟨p0, l0, r0, s0⟩ | ⟨p0, s0 | ⟨s0, l0, r0⟩⟩ <;>
  rcases hd1 with ⟨p1, l1, r1, s1⟩ | ⟨p1, s1 | ⟨s1, l1, r1⟩⟩ <;>
  rcases hd2 with ⟨p2, l2, r2, s2⟩ | ⟨p2, s2 | ⟨s2, l2, r2⟩⟩ <;>
  omega

/-- Explicit optimal Hamiltonian tour function `gkOptTourFun k` on `G_k` (`k ≥ 1`). -/
def gkOptTourFun (k : Nat) (i : Fin (3 * (k + 1))) : Fin (3 * (k + 1)) :=
  if h1 : i.val ≤ k then
    gkVert k 0 i.val (by decide) h1
  else if h2 : i.val = k + 1 then
    gkVert k 2 k (by decide) le_rfl
  else if h3 : i.val ≤ 2 * k + 2 then
    gkVert k 1 (2 * k + 2 - i.val) (by decide) (by omega)
  else
    gkVert k 2 (i.val - (2 * k + 3)) (by decide) (by omega)

/-- Inverse of `gkOptTourFun k`. -/
def gkOptTourInv (k : Nat) (v : Fin (3 * (k + 1))) : Fin (3 * (k + 1)) :=
  if gkTrack k v = 0 then ⟨gkPos k v, by have := gkPos_le_k k v; omega⟩
  else if gkTrack k v = 1 then ⟨2 * k + 2 - gkPos k v, by have := gkPos_le_k k v; omega⟩
  else if hpk : gkPos k v = k then ⟨k + 1, by omega⟩
  else ⟨2 * k + 3 + gkPos k v, by have := gkPos_le_k k v; omega⟩

/-- Permutation packaging of `gkOptTourFun k` (`k ≥ 1`). -/
def gkOptTour (k : Nat) : Equiv.Perm (Fin (3 * (k + 1))) where
  toFun := gkOptTourFun k
  invFun := gkOptTourInv k
  left_inv i := by
    apply Fin.ext
    unfold gkOptTourFun gkOptTourInv
    by_cases h1 : i.val ≤ k
    · simp only [h1, ↓reduceDIte, gkTrack_gkVert, gkPos_gkVert, ↓reduceIte]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val = k + 1
      · simp only [h2, eq_self, ↓reduceDIte, gkTrack_gkVert, gkPos_gkVert, ↓reduceIte]
        simp
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : i.val ≤ 2 * k + 2
        · simp only [h3, ↓reduceDIte, gkTrack_gkVert, gkPos_gkVert, ↓reduceIte]
          simp; omega
        · simp only [h3, ↓reduceDIte, gkTrack_gkVert, gkPos_gkVert]
          have hlt : i.val - (2 * k + 3) ≠ k := by omega
          simp [hlt]; omega
  right_inv v := by
    have hr := gkTrack_lt_three k v
    have hp := gkPos_le_k k v
    have hv_val := fin_val_of_track_pos k v
    unfold gkOptTourFun gkOptTourInv
    have hr3 : gkTrack k v = 0 ∨ gkTrack k v = 1 ∨ gkTrack k v = 2 := by omega
    rcases hr3 with h0 | h1 | h2
    · simp only [h0, ↓reduceIte, hp, ↓reduceDIte]
      apply Fin.ext; dsimp [gkVert]; rw [← hv_val, h0]
    · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      have ha : ¬ (2 * k + 2 - gkPos k v ≤ k) := by omega
      have hb : ¬ (2 * k + 2 - gkPos k v = k + 1) := by omega
      have hc : 2 * k + 2 - gkPos k v ≤ 2 * k + 2 := by omega
      simp only [ha, hb, hc, ↓reduceDIte]
      apply Fin.ext; dsimp [gkVert]; rw [← hv_val, h1]; omega
    · simp only [h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      by_cases hpk : gkPos k v = k
      · simp only [hpk, eq_self, ↓reduceDIte]
        have ha : ¬ (k + 1 ≤ k) := by omega
        simp only [ha, ↓reduceDIte]
        apply Fin.ext; dsimp [gkVert]; rw [← hv_val, h2, hpk]
      · simp only [hpk, ↓reduceDIte]
        have ha : ¬ (2 * k + 3 + gkPos k v ≤ k) := by omega
        have hb : ¬ (2 * k + 3 + gkPos k v = k + 1) := by omega
        have hc : ¬ (2 * k + 3 + gkPos k v ≤ 2 * k + 2) := by omega
        simp only [ha, hb, hc, ↓reduceDIte]
        apply Fin.ext; dsimp [gkVert]; rw [← hv_val, h2]; omega

/-- **Exact Tour Length of `gkOptTour k` (`gkOptTour_len_eq`):**
for every `k ≥ 1`, `tourLen (gkMetricCost k) (gkOptTour k) = 4k + 2`. -/
theorem gkOptTour_len_eq {k : Nat} (hk : 1 ≤ k) :
    tourLen (by omega) (gkMetricCost k) (gkOptTour k) = 4 * (k : ℚ) + 2 := by
  have hN0 : 0 < 3 * (k + 1) := by omega
  have hstep : ∀ i : Fin (3 * (k + 1)),
      gkMetricDist k (gkOptTour k i) (gkOptTour k (nextFin hN0 i)) =
        if i.val = 3 * k + 2 then k else 1 := by
    intro i
    change gkMetricDist k (gkOptTourFun k i) (gkOptTourFun k (nextFin hN0 i)) = _
    unfold gkOptTourFun nextFin
    by_cases hlast : i.val = 3 * k + 2
    · have hmod : (i.val + 1) % (3 * (k + 1)) = 0 := by
        rw [hlast, show 3 * k + 2 + 1 = 3 * (k + 1) by omega, Nat.mod_self]
      have ha : ¬ (i.val ≤ k) := by omega
      have hb : ¬ (i.val = k + 1) := by omega
      have hc : ¬ (i.val ≤ 2 * k + 2) := by omega
      simp only [ha, hb, hc, ↓reduceDIte, hmod, Nat.zero_le]
      simp only [hlast, eq_self, ↓reduceIte]
      unfold gkMetricDist; dsimp only
      simp only [gkTrack_gkVert, gkPos_gkVert, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
      omega
    · have hmod : (i.val + 1) % (3 * (k + 1)) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hlast, ↓reduceIte, hmod]
      by_cases h1 : i.val < k
      · have h1a : i.val ≤ k := by omega
        have h1b : i.val + 1 ≤ k := by omega
        simp only [h1a, h1b, ↓reduceDIte]
        unfold gkMetricDist; dsimp only; simp only [gkTrack_gkVert, gkPos_gkVert, ↓reduceIte]
        split_ifs <;> omega
      · by_cases h1e : i.val = k
        · have h1a : i.val ≤ k := by omega
          have h1b : ¬ (i.val + 1 ≤ k) := by omega
          have h1c : i.val + 1 = k + 1 := by omega
          simp only [h1a, h1b, ↓reduceDIte]
          simp only [h1c, eq_self, ↓reduceDIte]
          unfold gkMetricDist; dsimp only
          simp only [gkTrack_gkVert, gkPos_gkVert, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
          omega
        · by_cases h2 : i.val = k + 1
          · have h2a : ¬ (i.val ≤ k) := by omega
            have h2b : ¬ (i.val + 1 ≤ k) := by omega
            have h2c : ¬ (i.val + 1 = k + 1) := by omega
            have h2d : i.val + 1 ≤ 2 * k + 2 := by omega
            simp only [h2a, h2b, h2c, h2d, ↓reduceDIte]
            simp only [h2, eq_self, ↓reduceDIte]
            unfold gkMetricDist; dsimp only
            simp only [gkTrack_gkVert, gkPos_gkVert, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
            omega
          · by_cases h3 : i.val < 2 * k + 2
            · have h3a : ¬ (i.val ≤ k) := by omega
              have h3b : ¬ (i.val = k + 1) := by omega
              have h3c : i.val ≤ 2 * k + 2 := by omega
              have h3d : ¬ (i.val + 1 ≤ k) := by omega
              have h3e : ¬ (i.val + 1 = k + 1) := by omega
              have h3f : i.val + 1 ≤ 2 * k + 2 := by omega
              simp only [h3a, h3b, h3c, h3d, h3e, h3f, ↓reduceDIte]
              unfold gkMetricDist; dsimp only; simp only [gkTrack_gkVert, gkPos_gkVert, ↓reduceIte]
              split_ifs <;> omega
            · by_cases h3e : i.val = 2 * k + 2
              · have h3a : ¬ (i.val ≤ k) := by omega
                have h3b : ¬ (i.val = k + 1) := by omega
                have h3c : i.val ≤ 2 * k + 2 := by omega
                have h3d : ¬ (i.val + 1 ≤ k) := by omega
                have h3e' : ¬ (i.val + 1 = k + 1) := by omega
                have h3f : ¬ (i.val + 1 ≤ 2 * k + 2) := by omega
                simp only [h3a, h3b, h3c, h3d, h3e', h3f, ↓reduceDIte]
                unfold gkMetricDist; dsimp only
                simp only [gkTrack_gkVert, gkPos_gkVert, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
                omega
              · have h4a : ¬ (i.val ≤ k) := by omega
                have h4b : ¬ (i.val = k + 1) := by omega
                have h4c : ¬ (i.val ≤ 2 * k + 2) := by omega
                have h4d : ¬ (i.val + 1 ≤ k) := by omega
                have h4e : ¬ (i.val + 1 = k + 1) := by omega
                have h4f : ¬ (i.val + 1 ≤ 2 * k + 2) := by omega
                simp only [h4a, h4b, h4c, h4d, h4e, h4f, ↓reduceDIte]
                unfold gkMetricDist; dsimp only; simp only [gkTrack_gkVert, gkPos_gkVert, ↓reduceIte]
                split_ifs <;> omega
  unfold tourLen gkMetricCost
  dsimp only
  calc ∑ i : Fin (3 * (k + 1)), (gkMetricDist k (gkOptTour k i) (gkOptTour k (nextFin hN0 i)) : ℚ)
      = ∑ i : Fin (3 * (k + 1)), ((if i.val = 3 * k + 2 then k else 1 : Nat) : ℚ) :=
        Finset.sum_congr rfl fun i _ => by rw [hstep i]
    _ = ∑ i : Fin (3 * (k + 1)), (if i = ⟨3 * k + 2, by omega⟩ then (k : ℚ) else 1) :=
        Finset.sum_congr rfl fun i _ => by
          by_cases h : i.val = 3 * k + 2
          · have hi : i = ⟨3 * k + 2, by omega⟩ := Fin.ext h
            simp [h, hi]
          · have hi : i ≠ ⟨3 * k + 2, by omega⟩ := fun heq => h (congrArg Fin.val heq)
            simp [h, hi]
    _ = ∑ i : Fin (3 * (k + 1)), ((1 : ℚ) + (if i = ⟨3 * k + 2, by omega⟩ then (k : ℚ) - 1 else 0)) :=
        Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    _ = (∑ _i : Fin (3 * (k + 1)), (1 : ℚ)) +
        (∑ i : Fin (3 * (k + 1)), if i = ⟨3 * k + 2, by omega⟩ then (k : ℚ) - 1 else 0) :=
        Finset.sum_add_distrib
    _ = ((3 * (k + 1) : Nat) : ℚ) + ((k : ℚ) - 1) := by simp
    _ = 4 * (k : ℚ) + 2 := by push_cast; ring

/-- **Exact `OPT = 4k + 2` vs. `LP_HK = 3k + 3` Theorem for `G_k` (`gk_metric_opt_exact`):**
for every `k ≥ 1`, `gkMetricCost k` is a metric cost with exact `LP_HK = 3k + 3` and exact
`OPT = 4k + 2`. -/
theorem gk_metric_opt_exact {k : Nat} (hk : 1 ≤ k) :
    IsMetricCost (gkMetricCost k) ∧
    lpCost (gkMetricCost k) (gkLP k) = 3 * (k : ℚ) + 3 ∧
    tourLen (by omega) (gkMetricCost k) (gkOptTour k) = 4 * (k : ℚ) + 2 ∧
    (∀ π : Equiv.Perm (Fin (3 * (k + 1))),
      4 * (k : ℚ) + 2 ≤ tourLen (by omega) (gkMetricCost k) π) :=
  ⟨gkMetricCost_isMetric k, (gk_heldKarp_exact hk).1, gkOptTour_len_eq hk,
    gk_metric_tour_len_ge hk⟩

/-- **Asymptotic `4/3` Held–Karp Integrality-Gap Lower Bound
(`gk_heldKarp_gap_approaches_four_thirds`):**
for every `ε > 0`, there exists `k ≥ 1` such that `OPT_metric(G_k) / LP_HK(G_k) > 4/3 - ε`. -/
theorem gk_heldKarp_gap_approaches_four_thirds {ε : ℚ} (hε : 0 < ε) :
    ∃ (k : Nat), 1 ≤ k ∧
      (4 / 3 : ℚ) - ε <
        tourLen (by omega) (gkMetricCost k) (gkOptTour k) /
          lpCost (gkMetricCost k) (gkLP k) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  let k := m + 1
  have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
  refine ⟨k, hk, ?_⟩
  rw [gkOptTour_len_eq hk, (gk_heldKarp_exact hk).1]
  have hden : (0 : ℚ) < 3 * (k : ℚ) + 3 := by positivity
  have hk_gt : 2 / ε < (k : ℚ) := by
    have : (m : ℚ) < (k : ℚ) := by exact_mod_cast Nat.lt_succ_self m
    linarith
  have h2 : 2 < (k : ℚ) * ε := (div_lt_iff₀ hε).mp hk_gt
  have h3 : (2 : ℚ) / (3 * (k : ℚ) + 3) < ε := by
    rw [div_lt_iff₀ hden]; nlinarith
  have hdiff : (4 / 3 : ℚ) - (4 * (k : ℚ) + 2) / (3 * (k : ℚ) + 3) =
      2 / (3 * (k : ℚ) + 3) := by
    field_simp [ne_of_gt hden]; ring
  linarith

/-- Scaled integer (`× 2`) version of `gkLP 2` on `G_2` (`9` vertices) over `Nat` indices for
shallow-stack `decide` verification of all `510` subtour cuts. -/
def g2LPInt2 (u v : Nat) : Nat :=
  let r1 := u / 3; let p1 := u % 3
  let r2 := v / 3; let p2 := v % 3
  if r1 == r2 && (p1 + 1 == p2 || p2 + 1 == p1) then 2
  else if r1 != r2 && ((p1 == 0 && p2 == 0) || (p1 == 2 && p2 == 2)) then 1
  else 0

/-- Bitmask cut check on `G_2` (`9` vertices): `2 * cutVal (gkLP 2) mask ≥ 4` for a mask
`1 ≤ mask ≤ 510`. -/
def g2MaskCutGe4 (mask : Nat) : Bool :=
  let s := ((List.range 9).foldl (fun acc u =>
    (List.range 9).foldl (fun acc2 v =>
      if u < v && (((mask >>> u) &&& 1) != ((mask >>> v) &&& 1)) then
        acc2 + g2LPInt2 u v
      else acc2) acc) 0)
  decide (4 ≤ s)

/-- **Machine-Verified `510`-Cut Subtour Witness at `k = 2` (`g2_all_510_subtour_cuts_decide`):**
verifies by `decide` (via a `16 × 32` shallow-depth grid covering `1 ≤ mask ≤ 510`) that every
vertex of `G_2` has scaled degree `4` (`= 2 * 2`), and **all `510` (`2^9 - 2`) nonempty proper
subsets** of `Fin 9` satisfy the Held–Karp subtour cut inequality `2 * cutVal ≥ 4`. -/
theorem g2_all_510_subtour_cuts_decide :
    ((List.range 16).all fun b =>
      (List.range 32).all fun j =>
        let m := b * 32 + j
        if 1 ≤ m && m ≤ 510 then g2MaskCutGe4 m else true) = true ∧
    ((List.range 9).all fun u =>
      decide (((List.range 9).foldl (fun acc v =>
        if u != v then acc + g2LPInt2 u v else acc) 0) = 4)) = true := by
  decide

/-- **`G_2` (`9` vertices) Is Non-Hamiltonian (`g2_not_hamiltonian`):**
every Hamiltonian tour on `Fin 9` must traverse at least one non-edge of `G_2` (proved directly
from `gk_metric_tour_len_ge` at `k = 2`: any Hamiltonian cycle in `G_2` would have metric length
`9`, contradicting `OPT_metric(G_2) ≥ 10`). -/
theorem g2_not_hamiltonian :
    ∀ π : Equiv.Perm (Fin 9),
      ∃ i : Fin 9, gkAdj 2 (π i) (π (nextFin (by decide) i)) = false := by
  intro π
  by_contra hall
  push Not at hall
  have hdist1 : ∀ i : Fin 9, gkMetricDist 2 (π i) (π (nextFin (by decide) i)) = 1 := by
    intro i
    have hadj : gkAdj 2 (π i) (π (nextFin (by decide) i)) = true :=
      Bool.eq_true_of_not_eq_false (hall i)
    unfold gkAdj at hadj; dsimp only at hadj
    unfold gkMetricDist; dsimp only
    by_cases h1 : gkTrack 2 (π i) = gkTrack 2 (π (nextFin (by decide) i))
    · simp only [h1, ↓reduceIte]
      simp [h1] at hadj
      rcases hadj with h | h <;> (split_ifs <;> omega)
    · simp only [h1, ↓reduceIte]
      simp [h1] at hadj
      rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  have hlen9 : tourLen (by decide) (gkMetricCost 2) π = 9 := by
    unfold tourLen gkMetricCost
    calc ∑ i : Fin 9, (gkMetricDist 2 (π i) (π (nextFin (by decide) i)) : ℚ)
        = ∑ _i : Fin 9, (1 : ℚ) := Finset.sum_congr rfl fun i _ => by rw [hdist1 i]; norm_num
      _ = 9 := by norm_num
  have hge10 := gk_metric_tour_len_ge (k := 2) (by decide) π
  norm_num at hge10
  linarith

/-- Non-metric cost matrix on `G_2` (`9` vertices): `0` on the diagonal, `1` on edges of `G_2`,
and `1000` on all non-edges of `G_2`. -/
def g2NonMetricCost : SymCost 9 where
  w u v := if u = v then 0 else if gkAdj 2 u v then 1 else 1000
  diag_zero v := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', gkAdj_symm]
  nonneg u v := by split_ifs <;> norm_num

/-- **Non-Metric Necessity Counterexample on `G_2` (`g2_nonMetric_necessity_counterexample`):**
proves unconditionally that the triangle inequality `IsMetricCost` is strictly necessary for
`Wolsey '80`'s `3/2` Held–Karp bound:
1. `¬ IsMetricCost g2NonMetricCost` (violated on `(0, 1, 2)`: `1 + 1 = 2 < 1000`);
2. `LP_HK(g2NonMetricCost) = 9` exactly (achieved by `gkLP 2 ∈ InHeldKarp 9`, and lower-bounded
   by `9` for every Held–Karp point);
3. `OPT(g2NonMetricCost) = 1008` exactly (every tour uses at least one weight-`1000` non-edge
   by `g2_not_hamiltonian`, and `gkOptTour 2` attains `1008` exactly);
4. Exact integrality ratio `1008 / 9 = 112 > 3 / 2`. -/
theorem g2_nonMetric_necessity_counterexample :
    ¬ IsMetricCost g2NonMetricCost ∧
    InHeldKarp 9 (gkLP 2) ∧
    lpCost g2NonMetricCost (gkLP 2) = 9 ∧
    (∀ y : UEdge 9 → ℚ, InHeldKarp 9 y → 9 ≤ lpCost g2NonMetricCost y) ∧
    tourLen (by decide) g2NonMetricCost (gkOptTour 2) = 1008 ∧
    (∀ π : Equiv.Perm (Fin 9), 1008 ≤ tourLen (by decide) g2NonMetricCost π) ∧
    (1008 : ℚ) / 9 = 112 ∧ (3 / 2 : ℚ) < 112 := by
  have hnotm : ¬ IsMetricCost g2NonMetricCost := by
    intro hm
    have htri := hm ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    have h01 : g2NonMetricCost.w ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by decide
    have h12 : g2NonMetricCost.w ⟨1, by decide⟩ ⟨2, by decide⟩ = 1 := by decide
    have h02 : g2NonMetricCost.w ⟨0, by decide⟩ ⟨2, by decide⟩ = 1000 := by decide
    linarith
  have hlp9 : lpCost g2NonMetricCost (gkLP 2) = 9 := by
    have heq : lpCost g2NonMetricCost (gkLP 2) = lpCost (gkMetricCost 2) (gkLP 2) := by
      unfold lpCost
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hz : gkLP 2 e = 0
      · simp [hz]
      · have hd1 : gkMetricDist 2 e.u e.v = 1 :=
          gkMetricDist_eq_one_on_gkLP_support (k := 2) (by decide) e hz
        have hadj : gkAdj 2 e.u e.v = true := by
          by_contra hf
          exact hz (gkLP_eq_zero_of_not_adj 2 e (Bool.eq_false_iff.mpr hf))
        change (if e.u = e.v then (0 : ℚ) else if gkAdj 2 e.u e.v then 1 else 1000) * gkLP 2 e =
          (gkMetricDist 2 e.u e.v : ℚ) * gkLP 2 e
        simp [e.ne, hadj, hd1]
    rw [heq, (gk_heldKarp_exact (k := 2) (by decide)).1]
    norm_num
  have hlp_lb : ∀ y : UEdge 9 → ℚ, InHeldKarp 9 y → 9 ≤ lpCost g2NonMetricCost y := by
    intro y hy
    have htot := heldKarp_total_weight hy
    norm_num at htot
    have hle : ∑ e : UEdge 9, y e ≤ lpCost g2NonMetricCost y := by
      unfold lpCost
      refine Finset.sum_le_sum fun e _ => ?_
      have h1 : (1 : ℚ) ≤ g2NonMetricCost.w e.u e.v := by
        unfold g2NonMetricCost; dsimp only
        simp only [e.ne, ↓reduceIte]; split_ifs <;> norm_num
      nlinarith [hy.1 e]
    linarith
  have hopt_ub : tourLen (by decide) g2NonMetricCost (gkOptTour 2) = 1008 := by
    have hstep : ∀ i : Fin 9,
        g2NonMetricCost.w (gkOptTour 2 i) (gkOptTour 2 (nextFin (by decide) i)) =
          if i = ⟨8, by decide⟩ then 1000 else 1 := by
      intro i
      fin_cases i <;>
        (unfold g2NonMetricCost gkOptTour gkOptTourFun nextFin gkVert; dsimp only;
         norm_num [gkAdj, gkTrack, gkPos])
    unfold tourLen
    rw [Finset.sum_congr rfl fun i _ => hstep i]
    have hrew : ∑ i : Fin 9, (if i = ⟨8, by decide⟩ then (1000 : ℚ) else 1) =
        ∑ i : Fin 9, ((1 : ℚ) + if i = ⟨8, by decide⟩ then 999 else 0) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
    rw [hrew, Finset.sum_add_distrib]
    simp; norm_num
  have hopt_lb : ∀ π : Equiv.Perm (Fin 9), 1008 ≤ tourLen (by decide) g2NonMetricCost π := by
    intro π
    rcases g2_not_hamiltonian π with ⟨i0, hi0⟩
    have hge1 : ∀ i : Fin 9, (1 : ℚ) ≤ g2NonMetricCost.w (π i) (π (nextFin (by decide) i)) := by
      intro i
      have hne : π i ≠ π (nextFin (by decide) i) := fun h =>
        nextFin_ne (by decide) i (π.injective h).symm
      unfold g2NonMetricCost; dsimp only
      simp only [hne, ↓reduceIte]; split_ifs <;> norm_num
    have hi0_w : g2NonMetricCost.w (π i0) (π (nextFin (by decide) i0)) = 1000 := by
      have hne : π i0 ≠ π (nextFin (by decide) i0) := fun h =>
        nextFin_ne (by decide) i0 (π.injective h).symm
      unfold g2NonMetricCost; dsimp only
      simp [hne, hi0]
    unfold tourLen
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hi0_w]
    have hrest : (8 : ℚ) ≤ ∑ i ∈ Finset.univ.erase i0,
        g2NonMetricCost.w (π i) (π (nextFin (by decide) i)) := by
      calc (8 : ℚ) = ∑ _i ∈ Finset.univ.erase i0, (1 : ℚ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]; norm_num
        _ ≤ ∑ i ∈ Finset.univ.erase i0, g2NonMetricCost.w (π i) (π (nextFin (by decide) i)) :=
              Finset.sum_le_sum fun i _ => hge1 i
    linarith
  exact ⟨hnotm, gkLP_in_heldKarp (k := 2) (by decide), hlp9, hlp_lb, hopt_ub, hopt_lb,
    by norm_num, by norm_num⟩

end SubdividedK23AndNonMetricCatch8

end PNP.HeldKarpSubtourGapAndTJoinCore
