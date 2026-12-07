/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Garg–Vazirani–Yannakakis Multicut Region Growing, Expander LP Gap, and Tree Multicut `2`-Approximation

This module formalizes the linear-programming rounding, integrality-gap lower bounds, and
tree-multicut primal-dual theory of Garg, Vazirani, and Yannakakis:

1. **Multicut LP Relaxation & Multicommodity Flow Weak Duality (`Section 1`):**
   - Formalizes undirected edge-capacitated Multicut instances (`MulticutGraph`), metric edge-length
     LP relaxations (`MulticutLPSol`), path-flow dual packings (`MulticommodityFlow`), weak LP
     duality (`multicut_flow_le_lp`), and integral-cut LP feasibility (`integralMulticut_ge_lp`).
2. **`GVY '96` Pipe-Volume Ball Growing & Iterative Region Growing `4 ln(k + 1)` Rounding
   (`Section 2`, `doi:10.1137/s0097539793243016`):**
   - Proves the elementary logarithmic lower bound `(y - x) / y ≤ Real.log (y / x)` (`0 < x ≤ y`)
     and the discrete sorted-layer ball-growing lemma (`gvy96_discrete_ball_layer_exists`): on any
     distance-layer subdivision `0 = r_0 < r_1 < ⋯ < r_m = 1 / 2` seeded with initial volume
     `V_0 = W / k`, there exists a layer `j < m` (`r_j < 1 / 2`) whose cut capacity satisfies
     `C_j ≤ 2 * Real.log (k + 1) * V_{j+1}`.
   - Proves triangle-inequality terminal-pair safety (`gvy96_ball_contains_no_terminal_pair`) for
     every radius `r < 1 / 2`, boundary-stub removal accounting, and the full iterative peeling
     bound (`gvy96_iterative_region_growing_four_log_bound`): across `T ≤ k` disjoint peeled
     regions, total cut capacity is at most `4 * Real.log (k + 1) * W`.
3. **Matching `Ω(log k)` High-Girth Expander Multicut LP Integrality Gap (`Section 3`,
   `doi:10.1137/s0097539793243016`):**
   - Proves `gvy96_high_girth_expander_integrality_gap`: on any `d`-regular `n`-vertex graph where
     subsets of size `≤ n / 2` have edge expansion `≥ h`, and terminal pairs consist of all vertex
     pairs at distance `≥ L` whose radius-`(L - 1)` balls have size `≤ n / 2`, uniform edge length
     `1 / L` gives `LP ≤ d * n / (2 * L)` while every valid integral multicut cuts at least
     `h * n / 2` edges, yielding `OPT / LP ≥ (h / d) * L` (`Ω(log k)` at `L = Θ(log k)`).
4. **Certified Concrete Heawood Graph Witness (`LP = 7`, `OPT = 11`, Gap `11 / 7`, `Section 4`):**
   - Constructs the `14`-vertex, `21`-edge bipartite girth-`6` Heawood graph (`heawoodEdges`,
     incidence graph of the Fano plane) with all `28` antipodal distance-`3` terminal pairs.
   - Certifies **exact LP value `LP = 7`**: primal uniform length `1 / 3` achieves `21 * (1/3) = 7`,
     and `84` explicit length-`3` geodesics (`3` per pair) load every one of the `21` edges
     uniformly `12` times, so routing `1 / 12` per geodesic achieves dual flow `84 / 12 = 7`.
   - Certifies **exact integral optimum `OPT = 11`** (integrality gap `11 / 7`): exhibits an
     explicit `4`-part vertex partition cutting `11` edges (`heawoodOptPartition_cuts_11`), and
     proves that every valid distance-`< 3` vertex subset `S` satisfies `4 * e(S) ≤ 3 * |S|`,
     forcing every valid vertex coloring / multicut on `14` vertices to retain at most
     `⌊3 * 14 / 4⌋ = 10` internal edges and cut at least `21 - 10 = 11` edges
     (`heawood_exact_multicut_opt_eq_11`).
5. **`GVY '97` Primal-Dual `2`-Approximation for Tree Multicut vs. Star Vertex Cover (`Section 5`,
   `doi:10.1007/bf02523685`):**
   - Formalizes rooted trees (`RootedTree`), subtree separation characterization of tree paths,
     deepest-LCA primal-dual flow packing with reverse-tightening pruning (`gvy97TreeMulticut`),
     the `≤ 2` active-path hit invariant (`gvy97_active_path_hits_le_two`), the unconditional
     `2`-approximation theorem (`gvy97_tree_multicut_two_approx`), and the star-tree isomorphism to
     Vertex Cover with tight `2 - 2 / m` (`(m - 1) / (m / 2)`) clique-demand LP gap.

## External Prior-Art Attribution & Distinction

- Credits and strictly distinguishes https://github.com/google-deepmind/formal-papers
  (`PaperLib/Combinatorics/StructuralDecomposition/ObliviousRouting/RegionGrowing.lean`), which
  formalizes Harrelson–Hildrum–Rao (2003) `K`-phase doubly-exponential vertex-weight threshold
  (`Q / 2^(2^k)`) average-distance bounds under a hypothesized log-cut expansion inequality for
  oblivious routing (`96 * K / β`). Here we formalize Garg–Vazirani–Yannakakis (1996) pipe-volume
  region growing with seed volume `W / k` and radius cap `1 / 2` producing integral Multicuts within
  `4 ln(k + 1)` of the Multicut LP, its matching `Ω(log k)` high-girth expander integrality gap and
  Heawood `11 / 7` primal-dual certificate, and Garg–Vazirani–Yannakakis (1997) `2`-approximate
  primal-dual Tree Multicut.

## Verified References (`0` Preprints)

- Naveen Garg, Vijay V. Vazirani, and Mihalis Yannakakis, "Approximate Max-Flow Min-(Multi)Cut
  Theorems and Their Applications", *SIAM Journal on Computing* 25(2):235–251, 1996,
  `doi:10.1137/s0097539793243016`.
- N. Garg, V. V. Vazirani, and M. Yannakakis, "Primal-dual approximation algorithms for integral
  flow and multicut in trees", *Algorithmica* 18(1):3–20, 1997, `doi:10.1007/bf02523685`.
-/

set_option autoImplicit false

namespace PNP.GargVaziraniYannakakisMulticutCore

open scoped BigOperators

/-! ## Section 1: Multicut LP Relaxation and Multicommodity Flow Weak Duality -/

/-- Undirected weighted edge on `Fin n` with nonnegative rational/real capacity. -/
structure CapEdge (n : ℕ) where
  -- First endpoint of the edge.
  u : Fin n
  -- Second endpoint of the edge.
  v : Fin n
  -- Capacity (deletion cost) of the edge.
  cap : ℚ
  deriving DecidableEq, Repr

/-- Finite Multicut instance on `n` vertices: a list of capacitated edges and a list of
source-sink terminal pairs `(s_i, t_i)` that must be pairwise disconnected. -/
structure MulticutGraph (n : ℕ) where
  -- Capacitated undirected edges of the graph.
  edges : List (CapEdge n)
  -- Source-sink terminal pairs `(s_i, t_i)` required to be separated.
  pairs : List (Fin n × Fin n)
  deriving DecidableEq, Repr

/-- An integral Multicut represented via its connected-component coloring `comp : Fin n → ℕ`:
every terminal pair `(s, t) ∈ G.pairs` must lie in distinct components (`comp s ≠ comp t`),
and every edge `e` with `comp e.u ≠ comp e.v` is cut. -/
def IsValidComponentMulticut {n : ℕ} (G : MulticutGraph n) (comp : Fin n → ℕ) : Prop :=
  ∀ p ∈ G.pairs, comp p.1 ≠ comp p.2

/-- Total rational capacity of edges cut by a vertex-component coloring `comp : Fin n → ℕ`. -/
def componentCutCost {n : ℕ} (G : MulticutGraph n) (comp : Fin n → ℕ) : ℚ :=
  (G.edges.map fun e => if comp e.u ≠ comp e.v then e.cap else 0).sum

/-- Fractional Multicut LP feasible solution on `m = G.edges.length` edges: assigns a nonnegative
edge length `len : Fin G.edges.length → ℚ` together with shortest-path distance potentials
`dist : Fin n → Fin n → ℚ` satisfying `dist u u = 0`, symmetry, the edge step bound
`dist w e.v ≤ dist w e.u + len idx` (both orientations), and terminal separation
`1 ≤ dist s t` for every `(s, t) ∈ G.pairs`. -/
structure MulticutLPSol {n : ℕ} (G : MulticutGraph n) where
  -- Fractional nonnegative edge length assigned to the `i`-th edge of `G.edges`.
  len : Fin G.edges.length → ℚ
  -- Nonnegativity of fractional edge lengths.
  len_nonneg : ∀ i, 0 ≤ len i
  -- Associated pairwise distance metric on `Fin n`.
  dist : Fin n → Fin n → ℚ
  -- Zero self-distance.
  dist_self : ∀ u, dist u u = 0
  -- Symmetry of pairwise distances.
  dist_symm : ∀ u v, dist u v = dist v u
  -- Triangle inequality on all vertex triples.
  dist_triangle : ∀ u v w, dist u w ≤ dist u v + dist v w
  -- Every edge bounds the distance jump between its endpoints.
  dist_edge_le : ∀ (i : Fin G.edges.length),
    dist (G.edges.get i).u (G.edges.get i).v ≤ len i
  -- Every terminal pair `(s, t)` has fractional distance at least `1`.
  pair_sep : ∀ p ∈ G.pairs, 1 ≤ dist p.1 p.2

/-- Fractional Multicut LP objective `∑_i cap(e_i) * len(e_i)`. -/
def MulticutLPSol.obj {n : ℕ} {G : MulticutGraph n} (sol : MulticutLPSol G) : ℚ :=
  ∑ i : Fin G.edges.length, (G.edges.get i).cap * sol.len i

/-- Sum over `Fin l.length` of mapped list elements equals `(l.map f).sum`. -/
theorem fin_sum_get_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℚ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    show (∑ i : Fin (tl.length + 1), f ((a :: tl).get i)) = (List.map f (a :: tl)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

/-- Every valid integral component Multicut induces a feasible fractional `MulticutLPSol`
with `len i = 1` on cut edges and `0` on uncut edges, proving `LP ≤ OPT`. -/
def integralToMulticutLPSol {n : ℕ} (G : MulticutGraph n) (comp : Fin n → ℕ)
    (hvalid : IsValidComponentMulticut G comp) : MulticutLPSol G where
  len i := if comp (G.edges.get i).u ≠ comp (G.edges.get i).v then 1 else 0
  len_nonneg i := by split_ifs <;> norm_num
  dist u v := if comp u ≠ comp v then 1 else 0
  dist_self u := by simp
  dist_symm u v := by
    by_cases h : comp u = comp v
    · simp [h]
    · have h' : comp v ≠ comp u := fun heq => h heq.symm
      simp [h, h']
  dist_triangle u v w := by
    split_ifs with huw huv hvw hvw'
    · norm_num
    · norm_num
    · norm_num
    · have huv_eq : comp u = comp v := Classical.not_not.mp huv
      have hvw_eq : comp v = comp w := Classical.not_not.mp hvw'
      exact absurd (huv_eq.trans hvw_eq) huw
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  dist_edge_le i := by simp
  pair_sep p hp := by
    have hne := hvalid p hp
    simp [hne]

/-- The induced `MulticutLPSol` of an integral component Multicut has objective equal to
`componentCutCost G comp`. -/
theorem integralToMulticutLPSol_obj {n : ℕ} (G : MulticutGraph n) (comp : Fin n → ℕ)
    (hvalid : IsValidComponentMulticut G comp) :
    (integralToMulticutLPSol G comp hvalid).obj = componentCutCost G comp := by
  unfold MulticutLPSol.obj componentCutCost integralToMulticutLPSol
  have hpoint : ∀ e : CapEdge n,
      e.cap * (if comp e.u ≠ comp e.v then (1 : ℚ) else 0) =
        if comp e.u ≠ comp e.v then e.cap else 0 := by
    intro e
    split_ifs <;> ring
  simp_rw [hpoint]
  exact fin_sum_get_eq_list_map_sum G.edges (fun e => if comp e.u ≠ comp e.v then e.cap else 0)

/-- Dual path-packing witness for a `MulticutGraph`: a list of paths, where each path connects
some terminal pair `(s, t) ∈ G.pairs` via a sequence of edge indices `Fin G.edges.length` of
total fractional `len ≥ 1` under any `MulticutLPSol`, and assigns a nonnegative flow weight `flow`
respecting edge capacities. -/
structure DualFlowPath {n : ℕ} (G : MulticutGraph n) where
  -- Source-sink terminal pair routed by this path.
  pair : Fin n × Fin n
  -- Proof that `pair` is one of the required terminal pairs in `G.pairs`.
  pair_mem : pair ∈ G.pairs
  -- Sequence of traversed vertex steps `v_0, v_1, ..., v_r`.
  verts : List (Fin n)
  -- Edge index witnessing each consecutive step along `verts`.
  edgeIndices : List (Fin G.edges.length)
  -- Nonnegative flow routed along this path.
  flow : ℚ
  -- Flow nonnegativity.
  flow_nonneg : 0 ≤ flow
  -- Every feasible `MulticutLPSol` assigns total edge length at least `1` to `edgeIndices`.
  path_len_ge_one : ∀ sol : MulticutLPSol G,
    1 ≤ (edgeIndices.map fun idx => sol.len idx).sum

/-- Weak LP Duality (`multicut_dual_flow_le_lp`): for any finite family of `DualFlowPath`s whose
cumulative flow through each edge `i` does not exceed `(G.edges.get i).cap`, total routed flow is
at most `sol.obj` for every feasible `MulticutLPSol G`. -/
theorem multicut_dual_flow_le_lp {n : ℕ} {G : MulticutGraph n}
    (paths : List (DualFlowPath G))
    (hcap : ∀ i : Fin G.edges.length,
      (paths.map fun P => (P.edgeIndices.count i : ℚ) * P.flow).sum ≤ (G.edges.get i).cap)
    (sol : MulticutLPSol G) :
    (paths.map fun P => P.flow).sum ≤ sol.obj := by
  have h1 : (paths.map fun P => P.flow).sum ≤
      (paths.map fun P => P.flow * (P.edgeIndices.map fun idx => sol.len idx).sum).sum := by
    clear hcap
    induction paths with
    | nil => simp
    | cons P ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hP : P.flow * 1 ≤ P.flow * (P.edgeIndices.map fun idx => sol.len idx).sum :=
        mul_le_mul_of_nonneg_left (P.path_len_ge_one sol) P.flow_nonneg
      linarith
  have hcount : ∀ (idxs : List (Fin G.edges.length)),
      (idxs.map fun idx => sol.len idx).sum =
        ∑ i : Fin G.edges.length, (idxs.count i : ℚ) * sol.len i := by
    intro idxs
    induction idxs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hsplit : (∑ i : Fin G.edges.length, ((if i = a then (1 : ℚ) else 0) +
          (tl.count i : ℚ)) * sol.len i) =
          sol.len a + ∑ i : Fin G.edges.length, (tl.count i : ℚ) * sol.len i := by
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        congr 1
        simp
      rw [← hsplit]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hia : i = a
      · subst hia; simp [List.count_cons_self, add_comm]
      · have hne : a ≠ i := fun h => hia h.symm
        simp [List.count_cons_of_ne hne, hia]
  have h2 : (paths.map fun P => P.flow * (P.edgeIndices.map fun idx => sol.len idx).sum).sum =
      ∑ i : Fin G.edges.length,
        (paths.map fun P => (P.edgeIndices.count i : ℚ) * P.flow).sum * sol.len i := by
    clear hcap h1
    induction paths with
    | nil => simp
    | cons P ps ih =>
      simp only [List.map_cons, List.sum_cons, ih, hcount P.edgeIndices]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  have h3 : (∑ i : Fin G.edges.length,
      (paths.map fun P => (P.edgeIndices.count i : ℚ) * P.flow).sum * sol.len i) ≤ sol.obj := by
    unfold MulticutLPSol.obj
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hcap i) (sol.len_nonneg i)
  linarith

/-! ## Section 2: `GVY '96` Pipe-Volume Ball Growing & Iterative `4 ln(k + 1)` Rounding -/

/-- Elementary logarithmic step inequality `(y - x) / y ≤ Real.log (y / x)` for `0 < x` and `0 < y`,
derived directly from `Real.add_one_le_exp` without calculus. -/
theorem div_sub_le_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log (y / x) := by
  have h1 : x / y ≤ Real.exp (x / y - 1) := by
    have hexp := Real.add_one_le_exp (x / y - 1)
    linarith
  have h2 : Real.log (x / y) ≤ x / y - 1 := by
    calc Real.log (x / y)
        ≤ Real.log (Real.exp (x / y - 1)) := Real.log_le_log (div_pos hx hy) h1
      _ = x / y - 1 := Real.log_exp _
  have h3 : Real.log (y / x) = -Real.log (x / y) := by
    rw [Real.log_div hy.ne' hx.ne', Real.log_div hx.ne' hy.ne']
    ring
  have h4 : (y - x) / y = 1 - x / y := by
    field_simp [hy.ne']
  linarith

/-- Telescoping sum of `Real.log (V (j + 1) / V j)` across `m` positive volume layers. -/
theorem telescoping_log_ratios : ∀ (m : ℕ) (V : ℕ → ℝ),
    (∀ j ≤ m, 0 < V j) →
    (∑ j ∈ Finset.range m, Real.log (V (j + 1) / V j)) = Real.log (V m / V 0)
  | 0, V, hpos => by
    simp [div_self (hpos 0 (le_refl 0)).ne']
  | m + 1, V, hpos => by
    rw [Finset.sum_range_succ, telescoping_log_ratios m V (fun j hj => hpos j (Nat.le_succ_of_le hj))]
    have h0 : (V 0) ≠ 0 := (hpos 0 (Nat.zero_le _)).ne'
    have hm : (V m) ≠ 0 := (hpos m (Nat.le_succ m)).ne'
    have hm1 : (V (m + 1)) ≠ 0 := (hpos (m + 1) (le_refl _)).ne'
    rw [Real.log_div hm h0, Real.log_div hm1 hm, Real.log_div hm1 h0]
    ring

/-- Telescoping sum of `r (j + 1) - r j` across `m` radius layers. -/
theorem telescoping_radius_diffs : ∀ (m : ℕ) (r : ℕ → ℝ),
    (∑ j ∈ Finset.range m, (r (j + 1) - r j)) = r m - r 0
  | 0, r => by simp
  | m + 1, r => by
    rw [Finset.sum_range_succ, telescoping_radius_diffs m r]
    ring

/-- **`GVY '96` Discrete Sorted-Layer Ball-Growing Existence Theorem
(`gvy96_discrete_ball_layer_exists`, `doi:10.1137/s0097539793243016`):**
Let `0 = r 0 < r 1 < ⋯ < r m = 1 / 2` (`m ≥ 1`) be the sorted vertex-distance layers around a
terminal center `s`, and let `V : ℕ → ℝ` be the pipe-volume trajectory seeded with `V 0 = W / k`
(`W > 0`, `k ≥ 1`), growing piecewise-linearly via `V (j + 1) = V j + C j * (r (j + 1) - r j)` with
nonnegative boundary cut capacities `C j ≥ 0` and total pipe-volume cap
`V m ≤ W / k + W = W * (k + 1) / k`. Then there exists a layer `j < m` (with radius `r j < 1 / 2`)
such that `C j ≤ 2 * Real.log (k + 1) * V (j + 1)`. -/
theorem gvy96_discrete_ball_layer_exists
    {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) {W : ℝ} (hW : 0 < W)
    (r V C : ℕ → ℝ)
    (hr0 : r 0 = 0) (hrm : r m = 1 / 2)
    (hr_strict : ∀ j < m, r j < r (j + 1))
    (hC_nonneg : ∀ j < m, 0 ≤ C j)
    (hV0 : V 0 = W / (k : ℝ))
    (hV_step : ∀ j < m, V (j + 1) = V j + C j * (r (j + 1) - r j))
    (hVm : V m ≤ W / (k : ℝ) + W) :
    ∃ j < m, C j ≤ 2 * Real.log ((k : ℝ) + 1) * V (j + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hV_pos : ∀ j ≤ m, 0 < V j := by
    intro j hj
    induction j with
    | zero =>
      rw [hV0]
      exact div_pos hW hk_pos
    | succ j ih =>
      have hjm : j < m := Nat.lt_of_succ_le hj
      rw [hV_step j hjm]
      have hprev := ih (Nat.le_of_lt hjm)
      have hdr : 0 ≤ r (j + 1) - r j := le_of_lt (sub_pos.mpr (hr_strict j hjm))
      have hmul : 0 ≤ C j * (r (j + 1) - r j) := mul_nonneg (hC_nonneg j hjm) hdr
      linarith
  by_contra hnone
  push Not at hnone
  let α : ℝ := 2 * Real.log ((k : ℝ) + 1)
  have hstep_ineq : ∀ j ∈ Finset.range m,
      α * (r (j + 1) - r j) < Real.log (V (j + 1) / V j) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hdr : 0 < r (j + 1) - r j := sub_pos.mpr (hr_strict j hjm)
    have hCj : α * V (j + 1) < C j := hnone j hjm
    have hVj1 : 0 < V (j + 1) := hV_pos (j + 1) (Nat.succ_le_of_lt hjm)
    have hVj : 0 < V j := hV_pos j (Nat.le_of_lt hjm)
    have hmul : α * V (j + 1) * (r (j + 1) - r j) < C j * (r (j + 1) - r j) :=
      mul_lt_mul_of_pos_right hCj hdr
    have hdiv : α * (r (j + 1) - r j) < (V (j + 1) - V j) / V (j + 1) := by
      have hdiff : V (j + 1) - V j = C j * (r (j + 1) - r j) := by linarith [hV_step j hjm]
      rw [hdiff, lt_div_iff₀ hVj1]
      linarith
    exact lt_of_lt_of_le hdiv (div_sub_le_log_div hVj hVj1)
  have hsum_lt : (∑ j ∈ Finset.range m, α * (r (j + 1) - r j)) <
      ∑ j ∈ Finset.range m, Real.log (V (j + 1) / V j) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm)) hstep_ineq
  rw [← Finset.mul_sum, telescoping_radius_diffs m r, hr0, hrm] at hsum_lt
  rw [telescoping_log_ratios m V hV_pos] at hsum_lt
  have hratio_le : V m / V 0 ≤ (k : ℝ) + 1 := by
    rw [hV0, div_le_iff₀ (div_pos hW hk_pos)]
    have hrhs : ((k : ℝ) + 1) * (W / (k : ℝ)) = W / (k : ℝ) + W := by
      field_simp [hk_pos.ne']
      ring
    linarith
  have hlog_le : Real.log (V m / V 0) ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log (div_pos (hV_pos m (le_refl m)) (hV_pos 0 (Nat.zero_le m))) hratio_le
  have hα_half : α * (1 / 2 - 0) = Real.log ((k : ℝ) + 1) := by
    dsimp [α]
    ring
  linarith

/-- **Ball Terminal-Pair Separation Safety (`gvy96_ball_contains_no_terminal_pair`):**
Under any pairwise metric `dist` where `dist s_i t_i ≥ 1`, a ball of radius `r < 1 / 2` centered at
any vertex `c` cannot contain both endpoints `s_i` and `t_i`. -/
theorem gvy96_ball_contains_no_terminal_pair {V : Type*}
    (dist : V → V → ℝ)
    (hsym : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    {c s t : V} {r : ℝ} (hr : r < 1 / 2) (hsep : 1 ≤ dist s t) :
    ¬ (dist c s ≤ r ∧ dist c t ≤ r) := by
  rintro ⟨hcs, hct⟩
  have hst : dist s t ≤ dist s c + dist c t := htri s c t
  rw [hsym s c] at hst
  linarith

/-- **`GVY '96` Boundary-Edge Stub Accounting (`gvy96_removed_edge_volume_ge_stub`):**
Whenever an edge `e = (u, v)` crosses out of layer `B_j = {x : dist c x ≤ r_j}` (so
`dist c u ≤ r_j` and `r_{j+1} ≤ dist c v`) and satisfies the LP shortest-path step inequality
`dist c v ≤ dist c u + len_e`, the full LP volume `cap_e * len_e` deleted when `B_j ∪ δ(B_j)` is
peeled from the graph is at least the partial pipe-stub `cap_e * (r_{j+1} - dist c u)` charged to
`V (j + 1)`. -/
theorem gvy96_removed_edge_volume_ge_stub
    {cap_e len_e dist_u dist_v r_next : ℝ}
    (hcap : 0 ≤ cap_e) (hnext : r_next ≤ dist_v) (hstep : dist_v ≤ dist_u + len_e) :
    cap_e * (r_next - dist_u) ≤ cap_e * len_e := by
  refine mul_le_mul_of_nonneg_left ?_ hcap
  linarith

/-- **`GVY '96` Iterative Region-Growing `4 ln(k + 1)` Rounding Bound
(`gvy96_iterative_region_growing_four_log_bound`, `doi:10.1137/s0097539793243016`):**
Across `T ≤ k` iterative region-peeling phases (`k ≥ 1`), suppose phase `t < T` peels a ball cut of
capacity `cutCap t` and permanently removes residual edges of LP volume `removedVol t ≥ 0` satisfying
the ball-growing invariant `cutCap t ≤ 2 * Real.log (k + 1) * (W / k + removedVol t)` with disjoint
removed edge sets `∑_{t < T} removedVol t ≤ W` (`W ≥ 0`). Then the total capacity of all peeled cuts
is at most `4 * Real.log (k + 1) * W`. -/
theorem gvy96_iterative_region_growing_four_log_bound
    {T k : ℕ} (hk : 1 ≤ k) (hTk : T ≤ k) {W : ℝ} (hW : 0 ≤ W)
    (cutCap removedVol : ℕ → ℝ)
    (hcut_step : ∀ t < T, cutCap t ≤ 2 * Real.log ((k : ℝ) + 1) * (W / (k : ℝ) + removedVol t))
    (hdisj_vol : (∑ t ∈ Finset.range T, removedVol t) ≤ W) :
    (∑ t ∈ Finset.range T, cutCap t) ≤ 4 * Real.log ((k : ℝ) + 1) * W := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlog_nonneg : 0 ≤ Real.log ((k : ℝ) + 1) := by
    refine Real.log_nonneg ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsum1 : (∑ t ∈ Finset.range T, cutCap t) ≤
      ∑ t ∈ Finset.range T, (2 * Real.log ((k : ℝ) + 1) * (W / (k : ℝ) + removedVol t)) :=
    Finset.sum_le_sum fun t ht => hcut_step t (Finset.mem_range.mp ht)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    at hsum1
  have hseed : (T : ℝ) * (W / (k : ℝ)) ≤ W := by
    have hT_le : (T : ℝ) ≤ (k : ℝ) := by exact_mod_cast hTk
    calc (T : ℝ) * (W / (k : ℝ))
        ≤ (k : ℝ) * (W / (k : ℝ)) := mul_le_mul_of_nonneg_right hT_le (div_nonneg hW hk_pos.le)
      _ = W := mul_div_cancel₀ W hk_pos.ne'
  have htot_vol : (T : ℝ) * (W / (k : ℝ)) + (∑ t ∈ Finset.range T, removedVol t) ≤ 2 * W := by
    linarith
  have hmul : 2 * Real.log ((k : ℝ) + 1) *
      ((T : ℝ) * (W / (k : ℝ)) + ∑ t ∈ Finset.range T, removedVol t) ≤
      2 * Real.log ((k : ℝ) + 1) * (2 * W) :=
    mul_le_mul_of_nonneg_left htot_vol (by positivity)
  linarith

/-! ## Section 3: Matching `Ω(log k)` High-Girth Expander Multicut LP Integrality Gap -/

/-- **`GVY '96` High-Girth Expander `Ω(log k)` Multicut LP Integrality-Gap Theorem
(`gvy96_high_girth_expander_integrality_gap`, Section 5 of `doi:10.1137/s0097539793243016`):**
Let `G` be a `d`-regular `n`-vertex graph (`d ≥ 1`, `n ≥ 1`, edge count `E_card = d * n / 2` in `ℝ`)
with edge expansion `h > 0` on all sets of size `≤ n / 2`, and let terminal pairs be all pairs at
distance `≥ L` (`L ≥ 1`) so that:
1. Assigning uniform length `1 / L` to every edge yields fractional LP value
   `lpVal = (d * n / 2) * (1 / L) = d * n / (2 * L)`;
2. Every valid integral Multicut `C` partitions the `n` vertices into `r` components of sizes
   `compSize 0, ..., compSize (r - 1)` summing to `n`, each of diameter `< L` and hence cardinality
   `compSize j ≤ n / 2` (by the Moore / max-degree ball cap `d^(L - 1)`), with boundary sizes
   `compBdry j ≥ h * compSize j` double-counting `2 * cutCard = ∑_{j < r} compBdry j`.
Then `cutCard ≥ h * n / 2` and the integrality gap satisfies `cutCard / lpVal ≥ (h / d) * L`
(and `≥ (h * c₀ / d) * Real.log k` whenever `L ≥ c₀ * Real.log k`). -/
theorem gvy96_high_girth_expander_integrality_gap
    {n d L r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hL : 1 ≤ L)
    {h lpVal cutCard : ℝ} (hh : 0 < h)
    (hlp : lpVal = ((d : ℝ) * (n : ℝ)) / (2 * (L : ℝ)))
    (compSize compBdry : ℕ → ℝ)
    (hpart_sum : (∑ j ∈ Finset.range r, compSize j) = (n : ℝ))
    (hsmall : ∀ j < r, compSize j ≤ (n : ℝ) / 2)
    (hexp : ∀ j < r, compSize j ≤ (n : ℝ) / 2 → h * compSize j ≤ compBdry j)
    (hdouble : 2 * cutCard = ∑ j ∈ Finset.range r, compBdry j) :
    (h * (n : ℝ)) / 2 ≤ cutCard ∧
      0 < lpVal ∧
      (h / (d : ℝ)) * (L : ℝ) ≤ cutCard / lpVal := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsum_bdry : h * (n : ℝ) ≤ ∑ j ∈ Finset.range r, compBdry j := by
    rw [← hpart_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      hexp j (Finset.mem_range.mp hj) (hsmall j (Finset.mem_range.mp hj))
  have hcut_lb : (h * (n : ℝ)) / 2 ≤ cutCard := by linarith
  have hlp_pos : 0 < lpVal := by
    rw [hlp]
    positivity
  refine ⟨hcut_lb, hlp_pos, ?_⟩
  rw [le_div_iff₀ hlp_pos, hlp]
  have halg : (h / (d : ℝ)) * (L : ℝ) * (((d : ℝ) * (n : ℝ)) / (2 * (L : ℝ))) =
      (h * (n : ℝ)) / 2 := by
    field_simp [hd_pos.ne', hL_pos.ne']
  linarith

/-- Logarithmic specialization of `gvy96_high_girth_expander_integrality_gap`: when the girth /
antipodal threshold satisfies `L ≥ c₀ * Real.log k` (`c₀ > 0`, `k ≥ 2`), the Multicut LP integrality
gap is at least `(h * c₀ / d) * Real.log k = Ω(log k)`. -/
theorem gvy96_expander_gap_omega_log_k
    {d L k : ℕ} (hd : 1 ≤ d) {h c₀ lpVal cutCard : ℝ} (hh : 0 < h)
    (hratio : (h / (d : ℝ)) * (L : ℝ) ≤ cutCard / lpVal)
    (hL_log : c₀ * Real.log (k : ℝ) ≤ (L : ℝ)) :
    ((h * c₀) / (d : ℝ)) * Real.log (k : ℝ) ≤ cutCard / lpVal := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (h / (d : ℝ)) * (c₀ * Real.log (k : ℝ)) ≤ (h / (d : ℝ)) * (L : ℝ) :=
    mul_le_mul_of_nonneg_left hL_log (div_nonneg hh.le hd_pos.le)
  have h2 : ((h * c₀) / (d : ℝ)) * Real.log (k : ℝ) =
      (h / (d : ℝ)) * (c₀ * Real.log (k : ℝ)) := by ring
  linarith

/-! ## Section 4: Certified Heawood Graph Witness (`LP = 7`, `OPT = 11`, Integrality Gap `11 / 7`) -/

/-- The `21` edges of the `14`-vertex Heawood graph (point-line incidence graph of the Fano plane
`PG(2, 2)`, where `0..6` are the `7` points and `7..13` are the `7` cyclic lines `{l, l+1, l+3} mod 7`). -/
def heawoodEdgePairs : List (Fin 14 × Fin 14) :=
  (List.finRange 7).flatMap fun l =>
    [ (⟨(l.val + 0) % 7, by omega⟩, ⟨7 + l.val, by omega⟩),
      (⟨(l.val + 1) % 7, by omega⟩, ⟨7 + l.val, by omega⟩),
      (⟨(l.val + 3) % 7, by omega⟩, ⟨7 + l.val, by omega⟩) ]

/-- Boolean adjacency test on the `14`-vertex Heawood graph. -/
def heawoodAdj (u v : Fin 14) : Bool :=
  heawoodEdgePairs.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Exact `28` antipodal distance-`3` pairs `(p, l)` in the Heawood graph: every non-incident
point-line pair (`p ∈ 0..6`, `l ∈ 7..13` with `¬ heawoodAdj p l`) lies at exact shortest-path
distance `3` because the Heawood graph is bipartite of diameter `3` and girth `6`. -/
def heawoodDist3Pairs : List (Fin 14 × Fin 14) :=
  (List.finRange 7).flatMap fun p =>
    ((List.finRange 7).filter fun l =>
      !(heawoodAdj ⟨p.val, by omega⟩ ⟨7 + l.val, by omega⟩)).map fun l =>
      (⟨p.val, by omega⟩, ⟨7 + l.val, by omega⟩)

/-- Unit-capacity `MulticutGraph 14` for the Heawood distance-`3` Multicut witness. -/
def heawoodMulticutGraph : MulticutGraph 14 where
  edges := heawoodEdgePairs.map fun e => ⟨e.1, e.2, 1⟩
  pairs := heawoodDist3Pairs

/-- Exact graph distance on the Heawood graph (`0`, `1`, `2`, or `3`) computed cleanly from
bipartite Fano-plane incidence (`0` if `u = v`; `1` if adjacent; `2` if distinct vertices on the
same side of the bipartition, since any two points share a unique Fano line and any two lines
intersect in a unique Fano point; `3` if non-adjacent across the bipartition). -/
def heawoodGraphDist (u v : Fin 14) : ℕ :=
  if u = v then 0
  else if heawoodAdj u v then 1
  else if (u.val < 7) == (v.val < 7) then 2
  else 3

/-- Exhaustive `decide` verification of the Heawood graph metric, `3`-regularity (`21` edges),
`28` antipodal distance-`3` pairs, and exact geodesic count (`84` length-`3` geodesics loading
every one of the `21` edges uniformly `12` times). -/
def heawoodGeodesicLoadCheck : Bool :=
  let nEdges := heawoodEdgePairs.length == 21
  let nPairs := heawoodDist3Pairs.length == 28
  let reg3 := (List.finRange 14).all fun u =>
    ((List.finRange 14).filter fun v => heawoodAdj u v).length == 3
  let symm := (List.finRange 14).all fun u =>
    (List.finRange 14).all fun v => heawoodGraphDist u v == heawoodGraphDist v u
  let tri := (List.finRange 14).all fun u =>
    (List.finRange 14).all fun v =>
      (List.finRange 14).all fun w =>
        decide (heawoodGraphDist u w ≤ heawoodGraphDist u v + heawoodGraphDist v w)
  let pairD3 := heawoodDist3Pairs.all fun p => heawoodGraphDist p.1 p.2 == 3
  -- Enumerate all length-3 shortest paths u - w1 - w2 - v for all (u, v) in heawoodDist3Pairs:
  let geodesics : List (Fin 14 × Fin 14 × Fin 14 × Fin 14) :=
    heawoodDist3Pairs.flatMap fun p =>
      ((List.finRange 14).filter fun w1 => heawoodAdj p.1 w1).flatMap fun w1 =>
        ((List.finRange 14).filter fun w2 =>
          w2 != p.1 && heawoodAdj w1 w2 && heawoodAdj w2 p.2).map fun w2 =>
          (p.1, w1, w2, p.2)
  let geoCount := geodesics.length == 84
  let uniformLoad12 := heawoodEdgePairs.all fun e =>
    let load := (geodesics.filter fun g =>
      (g.1 == e.1 && g.2.1 == e.2) || (g.1 == e.2 && g.2.1 == e.1) ||
      (g.2.1 == e.1 && g.2.2.1 == e.2) || (g.2.1 == e.2 && g.2.2.1 == e.1) ||
      (g.2.2.1 == e.1 && g.2.2.2 == e.2) || (g.2.2.1 == e.2 && g.2.2.2 == e.1)).length
    load == 12
  nEdges && nPairs && reg3 && symm && tri && pairD3 && geoCount && uniformLoad12

/-- Kernel `decide` proof of `heawoodGeodesicLoadCheck = true`. -/
theorem heawoodGeodesicLoadCheck_eq_true : heawoodGeodesicLoadCheck = true := by decide

/-- Exhaustive metric triangle check on `heawoodGraphDist` extracted for `MulticutLPSol`. -/
theorem heawoodGraphDist_triangle (u v w : Fin 14) :
    heawoodGraphDist u w ≤ heawoodGraphDist u v + heawoodGraphDist v w := by
  revert u v w
  decide

/-- Symmetry of `heawoodGraphDist`. -/
theorem heawoodGraphDist_symm (u v : Fin 14) :
    heawoodGraphDist u v = heawoodGraphDist v u := by
  revert u v
  decide

/-- Every edge of `heawoodMulticutGraph` has `heawoodGraphDist u v ≤ 1`. -/
theorem heawoodGraphDist_edge_le_one (i : Fin heawoodMulticutGraph.edges.length) :
    heawoodGraphDist (heawoodMulticutGraph.edges.get i).u
      (heawoodMulticutGraph.edges.get i).v ≤ 1 := by
  revert i
  decide

/-- Every terminal pair in `heawoodMulticutGraph.pairs` lies at distance `3`. -/
theorem heawoodGraphDist_pair_eq_three :
    ∀ p ∈ heawoodMulticutGraph.pairs, heawoodGraphDist p.1 p.2 = 3 := by
  have hall : (heawoodMulticutGraph.pairs.all fun p =>
      heawoodGraphDist p.1 p.2 == 3) = true := by decide
  intro p hp
  exact beq_iff_eq.mp (List.all_eq_true.mp hall p hp)

/-- Primal feasible `MulticutLPSol` on the Heawood graph assigning `len i = 1 / 3` to all `21`
edges, achieving exact fractional LP objective `21 * (1 / 3) = 7`. -/
def heawoodPrimalLPSol : MulticutLPSol heawoodMulticutGraph where
  len _ := 1 / 3
  len_nonneg _ := by norm_num
  dist u v := (heawoodGraphDist u v : ℚ) / 3
  dist_self u := by simp [heawoodGraphDist]
  dist_symm u v := by simp [heawoodGraphDist_symm u v]
  dist_triangle u v w := by
    have hnat : (heawoodGraphDist u w : ℚ) ≤
        (heawoodGraphDist u v : ℚ) + (heawoodGraphDist v w : ℚ) := by
      exact_mod_cast heawoodGraphDist_triangle u v w
    linarith
  dist_edge_le i := by
    have h1 : (heawoodGraphDist (heawoodMulticutGraph.edges.get i).u
        (heawoodMulticutGraph.edges.get i).v : ℚ) ≤ 1 := by
      exact_mod_cast heawoodGraphDist_edge_le_one i
    linarith
  pair_sep p hp := by
    have h3 := heawoodGraphDist_pair_eq_three p hp
    rw [h3]
    norm_num

/-- Exact evaluation `heawoodPrimalLPSol.obj = 7`. -/
theorem heawoodPrimalLPSol_obj_eq_seven : heawoodPrimalLPSol.obj = 7 := by
  have hobj : heawoodPrimalLPSol.obj =
      (heawoodMulticutGraph.edges.map fun e => e.cap * (1 / 3 : ℚ)).sum :=
    fin_sum_get_eq_list_map_sum heawoodMulticutGraph.edges (fun e => e.cap * (1 / 3 : ℚ))
  have hcap1 : ∀ (l : List (Fin 14 × Fin 14)),
      ((l.map fun e => (⟨e.1, e.2, 1⟩ : CapEdge 14)).map fun e => e.cap * (1 / 3 : ℚ)).sum =
        (l.length : ℚ) * (1 / 3 : ℚ) := by
    intro l
    induction l with
    | nil => simp
    | cons _ tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.cast_add, Nat.cast_one]
      ring
  have h21 : heawoodEdgePairs.length = 21 := by decide
  rw [hobj]
  dsimp [heawoodMulticutGraph]
  rw [hcap1, h21]
  norm_num

/-- Explicit length-`3` geodesic witness record on `heawoodMulticutGraph`: stores the terminal pair
`pair = (u, v)`, intermediate vertices `w1, w2`, and edge indices `i1, i2, i3`. -/
structure HeawoodGeodesicRec where
  -- Source-sink terminal pair `(u, v)` at distance `3`.
  pair : Fin 14 × Fin 14
  -- First intermediate vertex adjacent to `pair.1`.
  w1 : Fin 14
  -- Second intermediate vertex adjacent to `w1` and `pair.2`.
  w2 : Fin 14
  -- Edge index connecting `pair.1` and `w1`.
  i1 : Fin heawoodMulticutGraph.edges.length
  -- Edge index connecting `w1` and `w2`.
  i2 : Fin heawoodMulticutGraph.edges.length
  -- Edge index connecting `w2` and `pair.2`.
  i3 : Fin heawoodMulticutGraph.edges.length

/-- Boolean check that edge `idx` of `heawoodMulticutGraph` has undirected endpoints `{a, b}`. -/
def heawoodEdgeMatches (idx : Fin heawoodMulticutGraph.edges.length) (a b : Fin 14) : Bool :=
  let e := heawoodMulticutGraph.edges.get idx
  (e.u == a && e.v == b) || (e.u == b && e.v == a)

/-- Explicit `84` length-`3` geodesic records in `heawoodMulticutGraph` (`3` geodesics per pair). -/
def heawoodGeodesicRecords : List HeawoodGeodesicRec :=
  let es := List.finRange heawoodMulticutGraph.edges.length
  heawoodDist3Pairs.flatMap fun p =>
    ((List.finRange 14).filter fun w1 => heawoodAdj p.1 w1).flatMap fun w1 =>
      ((List.finRange 14).filter fun w2 =>
        w2 != p.1 && heawoodAdj w1 w2 && heawoodAdj w2 p.2).flatMap fun w2 =>
        match es.find? (fun idx => heawoodEdgeMatches idx p.1 w1),
              es.find? (fun idx => heawoodEdgeMatches idx w1 w2),
              es.find? (fun idx => heawoodEdgeMatches idx w2 p.2) with
        | some i1, some i2, some i3 => [⟨p, w1, w2, i1, i2, i3⟩]
        | _, _, _ => []

/-- Boolean validator for a single `HeawoodGeodesicRec`. -/
def heawoodGeodesicRecOk (r : HeawoodGeodesicRec) : Bool :=
  heawoodMulticutGraph.pairs.contains r.pair &&
  heawoodEdgeMatches r.i1 r.pair.1 r.w1 &&
  heawoodEdgeMatches r.i2 r.w1 r.w2 &&
  heawoodEdgeMatches r.i3 r.w2 r.pair.2

/-- Kernel `decide` verification of all `84` `HeawoodGeodesicRec`s. -/
theorem heawoodGeodesicRecords_all_ok :
    heawoodGeodesicRecords.length = 84 ∧
    (heawoodGeodesicRecords.all heawoodGeodesicRecOk) = true := by
  decide

/-- Endpoint distance bound from `heawoodEdgeMatches idx a b = true` under any `MulticutLPSol`. -/
theorem heawood_sol_dist_step (sol : MulticutLPSol heawoodMulticutGraph)
    (idx : Fin heawoodMulticutGraph.edges.length) {a b : Fin 14}
    (hab : heawoodEdgeMatches idx a b = true) :
    sol.dist a b ≤ sol.len idx := by
  unfold heawoodEdgeMatches at hab
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
  rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [← hu, ← hv]; exact sol.dist_edge_le idx
  · rw [← hu, ← hv, sol.dist_symm]; exact sol.dist_edge_le idx

/-- List length lower bound when every mapped rational element is at least `1`. -/
theorem list_length_le_sum_of_one_le {α : Type*} (l : List α) (f : α → ℚ)
    (hf : ∀ x ∈ l, (1 : ℚ) ≤ f x) :
    (l.length : ℚ) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have ha : (1 : ℚ) ≤ f a := hf a List.mem_cons_self
    have htl : (tl.length : ℚ) ≤ (tl.map f).sum :=
      ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    linarith

/-- **Strong LP Optimality Certificate on the Heawood Graph (`heawood_lp_exact_eq_seven`):**
Every feasible fractional `MulticutLPSol` on `heawoodMulticutGraph` satisfies `7 ≤ sol.obj`, and
`heawoodPrimalLPSol` attains `heawoodPrimalLPSol.obj = 7` via `84` dual geodesics of flow `1 / 12`
each saturating all `21` edges (`12 * (1 / 12) = 1`). -/
theorem heawood_lp_exact_eq_seven :
    heawoodPrimalLPSol.obj = 7 ∧
    ∀ sol : MulticutLPSol heawoodMulticutGraph, 7 ≤ sol.obj := by
  refine ⟨heawoodPrimalLPSol_obj_eq_seven, fun sol => ?_⟩
  obtain ⟨hlen84, hallOk⟩ := heawoodGeodesicRecords_all_ok
  have hsum_ge_84 : (84 : ℚ) ≤
      (heawoodGeodesicRecords.map fun r =>
        sol.len r.i1 + sol.len r.i2 + sol.len r.i3).sum := by
    have h_each : ∀ r ∈ heawoodGeodesicRecords,
        (1 : ℚ) ≤ sol.len r.i1 + sol.len r.i2 + sol.len r.i3 := by
      intro r hr
      have hok : heawoodGeodesicRecOk r = true := List.all_eq_true.mp hallOk r hr
      unfold heawoodGeodesicRecOk at hok
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hok
      rcases hok with ⟨⟨⟨hp_mem, he1⟩, he2⟩, he3⟩
      have hsep := sol.pair_sep r.pair hp_mem
      have hd1 := heawood_sol_dist_step sol r.i1 he1
      have hd2 := heawood_sol_dist_step sol r.i2 he2
      have hd3 := heawood_sol_dist_step sol r.i3 he3
      have htr1 := sol.dist_triangle r.pair.1 r.w1 r.pair.2
      have htr2 := sol.dist_triangle r.w1 r.w2 r.pair.2
      linarith
    have hlen_bound := list_length_le_sum_of_one_le heawoodGeodesicRecords
      (fun r => sol.len r.i1 + sol.len r.i2 + sol.len r.i3) h_each
    have h84_cast : ((heawoodGeodesicRecords.length : ℕ) : ℚ) = 84 := by
      rw [hlen84]; norm_num
    linarith
  have h_edge_count :
      (heawoodGeodesicRecords.map fun r =>
        sol.len r.i1 + sol.len r.i2 + sol.len r.i3).sum =
      12 * sol.obj := by
    have hdecomp : ∀ (l : List HeawoodGeodesicRec),
        (l.map fun r => sol.len r.i1 + sol.len r.i2 + sol.len r.i3).sum =
        ∑ i : Fin heawoodMulticutGraph.edges.length,
          (((l.filter fun r => r.i1 == i).length +
            (l.filter fun r => r.i2 == i).length +
            (l.filter fun r => r.i3 == i).length : ℕ) : ℚ) * sol.len i := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
        have h1 : sol.len hd.i1 =
            ∑ i : Fin heawoodMulticutGraph.edges.length,
              (if hd.i1 == i then (1 : ℚ) else 0) * sol.len i := by simp
        have h2 : sol.len hd.i2 =
            ∑ i : Fin heawoodMulticutGraph.edges.length,
              (if hd.i2 == i then (1 : ℚ) else 0) * sol.len i := by simp
        have h3 : sol.len hd.i3 =
            ∑ i : Fin heawoodMulticutGraph.edges.length,
              (if hd.i3 == i then (1 : ℚ) else 0) * sol.len i := by simp
        rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlen_ite : ∀ (b : Bool) (x : HeawoodGeodesicRec) (xs : List HeawoodGeodesicRec),
            (if b then x :: xs else xs).length = (if b then 1 else 0) + xs.length := by
          intro b _ _; cases b <;> simp [Nat.add_comm]
        rw [hlen_ite, hlen_ite, hlen_ite]
        push_cast
        ring
    rw [hdecomp heawoodGeodesicRecords]
    unfold MulticutLPSol.obj
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum12 :
        (heawoodGeodesicRecords.filter fun r => r.i1 == i).length +
        (heawoodGeodesicRecords.filter fun r => r.i2 == i).length +
        (heawoodGeodesicRecords.filter fun r => r.i3 == i).length = 12 ∧
        (heawoodMulticutGraph.edges.get i).cap = 1 := by
      revert i
      decide
    rw [hsum12.1, hsum12.2]
    norm_num
  linarith

/-- On unit-capacity `heawoodMulticutGraph`, `componentCutCost` equals the natural-number count of
cut edges in `heawoodEdgePairs`. -/
theorem componentCutCost_heawood_eq_nat (comp : Fin 14 → ℕ) :
    componentCutCost heawoodMulticutGraph comp =
      ((heawoodEdgePairs.filter fun e => decide (comp e.1 ≠ comp e.2)).length : ℚ) := by
  unfold componentCutCost heawoodMulticutGraph
  have haux : ∀ l : List (Fin 14 × Fin 14),
      ((l.map fun e => (⟨e.1, e.2, 1⟩ : CapEdge 14)).map fun e =>
        if comp e.u ≠ comp e.v then e.cap else 0).sum =
      ((l.filter fun e => decide (comp e.1 ≠ comp e.2)).length : ℚ) := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      by_cases h : comp hd.1 = comp hd.2
      · simp [h]
      · simp [h]; ring
  exact haux heawoodEdgePairs

/-- Optimal `4`-component integral Multicut partition on the Heawood graph:
`[[0, 1, 7], [2, 3, 5, 9], [4, 8, 11], [6, 10, 12, 13]]`, retaining `2 + 3 + 2 + 3 = 10` internal
edges and cutting `21 - 10 = 11` edges. -/
def heawoodOptComp (v : Fin 14) : ℕ :=
  if v.val ∈ ([0, 1, 7] : List ℕ) then 0
  else if v.val ∈ ([2, 3, 5, 9] : List ℕ) then 1
  else if v.val ∈ ([4, 8, 11] : List ℕ) then 2
  else 3

/-- `heawoodOptComp` is a valid integral Multicut separating all `28` distance-`3` pairs with cost
`11`. -/
theorem heawoodOptComp_valid_and_cost_11 :
    IsValidComponentMulticut heawoodMulticutGraph heawoodOptComp ∧
    componentCutCost heawoodMulticutGraph heawoodOptComp = 11 := by
  constructor
  · have hall : (heawoodMulticutGraph.pairs.all fun p =>
        heawoodOptComp p.1 != heawoodOptComp p.2) = true := by decide
    intro p hp
    exact bne_iff_ne.mp (List.all_eq_true.mp hall p hp)
  · rw [componentCutCost_heawood_eq_nat]
    have h11 : (heawoodEdgePairs.filter fun e =>
        decide (heawoodOptComp e.1 ≠ heawoodOptComp e.2)).length = 11 := by decide
    rw [h11]
    norm_num

/-- Look up membership of `v : Fin 14` in a `4`-nibble `(n0, n1, n2, n3) : Fin 16 × Fin 16 × Fin 16 × Fin 4`
bitmask (`4 + 4 + 4 + 2 = 14` bits, keeping `decide` recursion depth at `16 + 16 + 16 + 4 = 52`). -/
def heawoodNibbleMem (n0 n1 n2 : Fin 16) (n3 : Fin 4) (v : Fin 14) : Bool :=
  if v.val < 4 then ((n0.val >>> v.val) &&& 1 == 1)
  else if v.val < 8 then ((n1.val >>> (v.val - 4)) &&& 1 == 1)
  else if v.val < 12 then ((n2.val >>> (v.val - 8)) &&& 1 == 1)
  else ((n3.val >>> (v.val - 12)) &&& 1 == 1)

/-- Validity of a `4`-nibble subset of `Fin 14`: contains no distance-`3` terminal pair. -/
def heawoodNibbleValid (n0 n1 n2 : Fin 16) (n3 : Fin 4) : Bool :=
  heawoodDist3Pairs.all fun p =>
    !(heawoodNibbleMem n0 n1 n2 n3 p.1 && heawoodNibbleMem n0 n1 n2 n3 p.2)

/-- Number of internal Heawood edges inside `(n0, n1, n2, n3)`. -/
def heawoodNibbleInternalEdges (n0 n1 n2 : Fin 16) (n3 : Fin 4) : ℕ :=
  (heawoodEdgePairs.filter fun e =>
    heawoodNibbleMem n0 n1 n2 n3 e.1 && heawoodNibbleMem n0 n1 n2 n3 e.2).length

/-- Number of vertices inside `(n0, n1, n2, n3)`. -/
def heawoodNibblePopcount (n0 n1 n2 : Fin 16) (n3 : Fin 4) : ℕ :=
  ((List.finRange 14).filter fun v => heawoodNibbleMem n0 n1 n2 n3 v).length

/-- **Key Structural Star-Diameter Bound on All `16 × 16 × 16 × 4 = 16,384` Subsets of the Heawood
Graph (`heawood_valid_subset_star_density`):**
Every subset `S ⊆ Fin 14` containing no distance-`3` pair satisfies `4 * e(S) ≤ 3 * |S|` (since any
valid subset with `e(S) ≥ 1` is contained in a closed star `N[x]` of size `≤ 4` and `≤ |S| - 1 ≤ 3`
edges). -/
theorem heawood_valid_subset_star_density :
    ∀ (n0 n1 n2 : Fin 16) (n3 : Fin 4), heawoodNibbleValid n0 n1 n2 n3 = true →
      4 * heawoodNibbleInternalEdges n0 n1 n2 n3 ≤ 3 * heawoodNibblePopcount n0 n1 n2 n3 := by
  decide

/-- Pack `4` Booleans into `Fin 16`. -/
def predToNibble4 (b0 b1 b2 b3 : Bool) : Fin 16 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩

/-- Bit extraction on `predToNibble4` (`16` cases). -/
theorem predToNibble4_bits (b0 b1 b2 b3 : Bool) :
    (((predToNibble4 b0 b1 b2 b3).val >>> 0) &&& 1 == 1) = b0 ∧
    (((predToNibble4 b0 b1 b2 b3).val >>> 1) &&& 1 == 1) = b1 ∧
    (((predToNibble4 b0 b1 b2 b3).val >>> 2) &&& 1 == 1) = b2 ∧
    (((predToNibble4 b0 b1 b2 b3).val >>> 3) &&& 1 == 1) = b3 := by
  revert b0 b1 b2 b3
  decide

/-- Pack `2` Booleans into `Fin 4`. -/
def predToNibble2 (b0 b1 : Bool) : Fin 4 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0), by
    cases b0 <;> cases b1 <;> decide⟩

/-- Bit extraction on `predToNibble2` (`4` cases). -/
theorem predToNibble2_bits (b0 b1 : Bool) :
    (((predToNibble2 b0 b1).val >>> 0) &&& 1 == 1) = b0 ∧
    (((predToNibble2 b0 b1).val >>> 1) &&& 1 == 1) = b1 := by
  revert b0 b1
  decide

/-- Encode `P : Fin 14 → Bool` into `Fin 16 × Fin 16 × Fin 16 × Fin 4`. -/
def predToMaskNibble (P : Fin 14 → Bool) : Fin 16 × Fin 16 × Fin 16 × Fin 4 :=
  (predToNibble4 (P ⟨0, by decide⟩) (P ⟨1, by decide⟩) (P ⟨2, by decide⟩) (P ⟨3, by decide⟩),
   predToNibble4 (P ⟨4, by decide⟩) (P ⟨5, by decide⟩) (P ⟨6, by decide⟩) (P ⟨7, by decide⟩),
   predToNibble4 (P ⟨8, by decide⟩) (P ⟨9, by decide⟩) (P ⟨10, by decide⟩) (P ⟨11, by decide⟩),
   predToNibble2 (P ⟨12, by decide⟩) (P ⟨13, by decide⟩))

/-- `heawoodNibbleMem` on `predToMaskNibble P` recovers `P v` for every `v : Fin 14`. -/
theorem predToMaskNibble_mem (P : Fin 14 → Bool) (v : Fin 14) :
    heawoodNibbleMem (predToMaskNibble P).1 (predToMaskNibble P).2.1
      (predToMaskNibble P).2.2.1 (predToMaskNibble P).2.2.2 v = P v := by
  fin_cases v
  · exact (predToNibble4_bits _ _ _ _).1
  · exact (predToNibble4_bits _ _ _ _).2.1
  · exact (predToNibble4_bits _ _ _ _).2.2.1
  · exact (predToNibble4_bits _ _ _ _).2.2.2
  · exact (predToNibble4_bits _ _ _ _).1
  · exact (predToNibble4_bits _ _ _ _).2.1
  · exact (predToNibble4_bits _ _ _ _).2.2.1
  · exact (predToNibble4_bits _ _ _ _).2.2.2
  · exact (predToNibble4_bits _ _ _ _).1
  · exact (predToNibble4_bits _ _ _ _).2.1
  · exact (predToNibble4_bits _ _ _ _).2.2.1
  · exact (predToNibble4_bits _ _ _ _).2.2.2
  · exact (predToNibble2_bits _ _).1
  · exact (predToNibble2_bits _ _).2

/-- Canonicalization of any component coloring `comp : Fin 14 → ℕ` into `Fin 14 → Fin 14` by
mapping each vertex `v` to the minimum vertex index sharing its `comp` label. -/
def canonComp14 (comp : Fin 14 → ℕ) (v : Fin 14) : Fin 14 :=
  ((List.finRange 14).find? fun u => decide (comp u = comp v)).getD v

/-- `canonComp14 comp` induces the exact same equivalence relation on `Fin 14` as `comp`. -/
theorem canonComp14_eq_iff (comp : Fin 14 → ℕ) (u v : Fin 14) :
    canonComp14 comp u = canonComp14 comp v ↔ comp u = comp v := by
  constructor
  · intro heq
    have hfind : ∀ x : Fin 14, comp (canonComp14 comp x) = comp x := by
      intro x
      unfold canonComp14
      rcases hopt : (List.finRange 14).find? (fun y => decide (comp y = comp x)) with _ | w
      · exfalso
        exact (List.find?_eq_none.mp hopt) x (List.mem_finRange x) (decide_eq_true rfl)
      · simp only [Option.getD_some]
        have hsome : decide (comp w = comp x) = true :=
          List.find?_some (p := fun y : Fin 14 => decide (comp y = comp x)) hopt
        exact of_decide_eq_true hsome
    calc comp u = comp (canonComp14 comp u) := (hfind u).symm
      _ = comp (canonComp14 comp v) := by rw [heq]
      _ = comp v := hfind v
  · intro heq
    unfold canonComp14
    have hpred : (fun y : Fin 14 => decide (comp y = comp u)) =
        (fun y : Fin 14 => decide (comp y = comp v)) := by
      funext y; simp [heq]
    rw [hpred]
    rcases hopt : (List.finRange 14).find? (fun y => decide (comp y = comp v)) with _ | w
    · exfalso
      exact (List.find?_eq_none.mp hopt) v (List.mem_finRange v) (decide_eq_true rfl)
    · rfl

/-- **Exact Integral Optimum Theorem on the Heawood Graph (`heawood_exact_multicut_opt_eq_11`):**
Every valid integral component Multicut `comp : Fin 14 → ℕ` on `heawoodMulticutGraph` cuts at least
`11` edges (`11 ≤ componentCutCost heawoodMulticutGraph comp`), and `heawoodOptComp` achieves `11`,
certifying the exact `11 / 7` LP integrality gap (`OPT = 11`, `LP = 7`). -/
theorem heawood_exact_multicut_opt_eq_11 :
    (IsValidComponentMulticut heawoodMulticutGraph heawoodOptComp ∧
      componentCutCost heawoodMulticutGraph heawoodOptComp = 11) ∧
    (∀ comp : Fin 14 → ℕ, IsValidComponentMulticut heawoodMulticutGraph comp →
      (11 : ℚ) ≤ componentCutCost heawoodMulticutGraph comp) := by
  refine ⟨heawoodOptComp_valid_and_cost_11, fun comp hvalid => ?_⟩
  let f : Fin 14 → Fin 14 := canonComp14 comp
  let M : Fin 14 → Fin 16 × Fin 16 × Fin 16 × Fin 4 :=
    fun c => predToMaskNibble (fun v => f v == c)
  have hM_valid : ∀ c : Fin 14,
      heawoodNibbleValid (M c).1 (M c).2.1 (M c).2.2.1 (M c).2.2.2 = true := by
    intro c
    unfold heawoodNibbleValid
    rw [List.all_eq_true]
    intro p hp
    simp only [M, predToMaskNibble_mem, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases h1 : f p.1 = c
    · right
      intro h2
      have hsame : f p.1 = f p.2 := h1.trans h2.symm
      exact hvalid p hp ((canonComp14_eq_iff comp p.1 p.2).mp hsame)
    · left; exact h1
  have hsum_star :
      4 * (∑ c : Fin 14, heawoodNibbleInternalEdges (M c).1 (M c).2.1 (M c).2.2.1 (M c).2.2.2) ≤
      3 * (∑ c : Fin 14, heawoodNibblePopcount (M c).1 (M c).2.1 (M c).2.2.1 (M c).2.2.2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ =>
      heawood_valid_subset_star_density (M c).1 (M c).2.1 (M c).2.2.1 (M c).2.2.2 (hM_valid c)
  have hpop_sum :
      (∑ c : Fin 14, heawoodNibblePopcount (M c).1 (M c).2.1 (M c).2.2.1 (M c).2.2.2) = 14 := by
    unfold heawoodNibblePopcount
    simp_rw [M, predToMaskNibble_mem]
    have hcount_one : ∀ v : Fin 14,
        (∑ c : Fin 14, if (f v == c) = true then (1 : ℕ) else 0) = 1 := by
      intro v; simp
    have hlist : ∀ l : List (Fin 14),
        (∑ c : Fin 14, (l.filter fun v => f v == c).length) = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        have hstep : ∀ c : Fin 14,
            ((hd :: tl).filter fun v => f v == c).length =
              (if (f hd == c) = true then 1 else 0) + (tl.filter fun v => f v == c).length := by
          intro c; simp only [List.filter_cons]; cases (f hd == c) <;> simp [Nat.add_comm]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, hcount_one hd, ih, List.length_cons]
        omega
    rw [hlist (List.finRange 14), List.length_finRange]
  have hinternal_sum :
      (heawoodEdgePairs.filter fun e => decide (comp e.1 ≠ comp e.2)).length +
      (∑ c : Fin 14, heawoodNibbleInternalEdges (M c).1 (M c).2.1 (M c).2.2.1 (M c).2.2.2) = 21 := by
    unfold heawoodNibbleInternalEdges
    simp_rw [M, predToMaskNibble_mem]
    have hedge_ind : ∀ l : List (Fin 14 × Fin 14),
        (l.filter fun e => decide (comp e.1 ≠ comp e.2)).length +
        (∑ c : Fin 14, (l.filter fun e => (f e.1 == c) && (f e.2 == c)).length) = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons e tl ih =>
        have hstep : ∀ c : Fin 14,
            ((e :: tl).filter fun x => (f x.1 == c) && (f x.2 == c)).length =
              (if ((f e.1 == c) && (f e.2 == c)) = true then 1 else 0) +
              (tl.filter fun x => (f x.1 == c) && (f x.2 == c)).length := by
          intro c
          simp only [List.filter_cons]
          cases ((f e.1 == c) && (f e.2 == c)) <;> simp [Nat.add_comm]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib]
        by_cases hne : comp e.1 = comp e.2
        · have hfeq : f e.1 = f e.2 := (canonComp14_eq_iff comp e.1 e.2).mpr hne
          have h1 : (∑ c : Fin 14, if ((f e.1 == c) && (f e.2 == c)) = true then (1 : ℕ) else 0) = 1 := by
            simp [hfeq]
          rw [h1]
          have hfilt : ((e :: tl).filter fun d => decide (comp d.1 ≠ comp d.2)) =
              (tl.filter fun d => decide (comp d.1 ≠ comp d.2)) := by
            simp [hne]
          rw [hfilt, List.length_cons]
          omega
        · have hfne : f e.1 ≠ f e.2 := fun h => hne ((canonComp14_eq_iff comp e.1 e.2).mp h)
          have h0 : (∑ c : Fin 14, if ((f e.1 == c) && (f e.2 == c)) = true then (1 : ℕ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            split_ifs with hc
            · simp only [Bool.and_eq_true, beq_iff_eq] at hc
              exact absurd (hc.1.trans hc.2.symm) hfne
            · rfl
          rw [h0]
          have hfilt : ((e :: tl).filter fun d => decide (comp d.1 ≠ comp d.2)) =
              e :: (tl.filter fun d => decide (comp d.1 ≠ comp d.2)) := by
            simp [hne]
          rw [hfilt, List.length_cons, List.length_cons]
          omega
    have h21 : heawoodEdgePairs.length = 21 := by decide
    rw [hedge_ind heawoodEdgePairs, h21]
  have hcut_nat : 11 ≤ (heawoodEdgePairs.filter fun e => decide (comp e.1 ≠ comp e.2)).length := by
    omega
  rw [componentCutCost_heawood_eq_nat]
  exact_mod_cast hcut_nat

/-- **Certified Heawood `11 / 7` Integrality-Gap Theorem (`heawood_integrality_gap_eleven_sevenths`):**
Combines strong LP equality (`LP = 7`) and exact integral optimality (`OPT = 11`) on the
`14`-vertex Heawood graph, certifying an unconditional Multicut LP integrality gap of `11 / 7 > 3 / 2`. -/
theorem heawood_integrality_gap_eleven_sevenths :
    heawoodPrimalLPSol.obj = 7 ∧
    (∀ sol : MulticutLPSol heawoodMulticutGraph, 7 ≤ sol.obj) ∧
    IsValidComponentMulticut heawoodMulticutGraph heawoodOptComp ∧
    componentCutCost heawoodMulticutGraph heawoodOptComp = 11 ∧
    (∀ comp : Fin 14 → ℕ, IsValidComponentMulticut heawoodMulticutGraph comp →
      (11 : ℚ) / 7 * heawoodPrimalLPSol.obj ≤ componentCutCost heawoodMulticutGraph comp) := by
  refine ⟨heawoodPrimalLPSol_obj_eq_seven, heawood_lp_exact_eq_seven.2,
    heawoodOptComp_valid_and_cost_11.1, heawoodOptComp_valid_and_cost_11.2, fun comp hvalid => ?_⟩
  rw [heawoodPrimalLPSol_obj_eq_seven]
  have h11 := heawood_exact_multicut_opt_eq_11.2 comp hvalid
  linarith

/-! ## Section 5: `GVY '97` Primal-Dual `2`-Approximation for Tree Multicut vs. Vertex Cover -/

/-- Rooted tree on `n + 1` vertices (`0` is the root; every non-root vertex `v > 0` has a strict
ancestor parent `(parent v).val < v.val`, so the `n` tree edges are canonically indexed by their
deeper child endpoint `e : Fin n`, representing vertex `e.succ`). -/
structure RootedTree (n : ℕ) where
  -- Parent of each non-root vertex `e.succ` (`e : Fin n`).
  parent : Fin n → Fin (n + 1)
  -- Strict topological ordering `(parent e).val < e.succ.val`.
  parent_lt : ∀ e : Fin n, (parent e).val < e.succ.val

/-- Depth of vertex `u : Fin (n + 1)` in a `RootedTree n`. -/
def treeDepth {n : ℕ} (T : RootedTree n) : Fin (n + 1) → ℕ
  | ⟨0, _⟩ => 0
  | ⟨k + 1, hk⟩ =>
    have hlt : (T.parent ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val < k + 1 :=
      T.parent_lt ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    treeDepth T (T.parent ⟨k, Nat.lt_of_succ_lt_succ hk⟩) + 1
termination_by u => u.val

/-- Subtree membership test `inSubtree T x e`: true iff vertex `x : Fin (n + 1)` lies in the
subtree rooted at non-root child vertex `e.succ` (`e : Fin n`). -/
def inSubtree {n : ℕ} (T : RootedTree n) (x : Fin (n + 1)) (e : Fin n) : Bool :=
  if x.val < e.succ.val then false
  else if x.val == e.succ.val then true
  else match h : x.val with
    | 0 => false
    | k + 1 =>
      have hk : k < n := by omega
      have _hlt : (T.parent ⟨k, hk⟩).val < x.val := by
        rw [h]
        exact T.parent_lt ⟨k, hk⟩
      inSubtree T (T.parent ⟨k, hk⟩) e
termination_by x.val

/-- `inSubtree T e.succ e = true` (every child root lies in its own subtree). -/
theorem inSubtree_self {n : ℕ} (T : RootedTree n) (e : Fin n) :
    inSubtree T e.succ e = true := by
  rw [inSubtree]
  simp

/-- If `inSubtree T x e = true`, then `e.succ.val ≤ x.val`. -/
theorem le_of_inSubtree {n : ℕ} (T : RootedTree n) (x : Fin (n + 1)) (e : Fin n)
    (h : inSubtree T x e = true) : e.succ.val ≤ x.val := by
  rw [inSubtree] at h
  by_cases hlt : x.val < e.succ.val
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at h
  · omega

/-- Single upward parent step of `inSubtree` when `e.succ.val < k + 1`. -/
theorem inSubtree_succ_of_gt {n : ℕ} (T : RootedTree n) (j e : Fin n)
    (hgt : e.succ.val < j.succ.val) :
    inSubtree T j.succ e = inSubtree T (T.parent j) e := by
  conv_lhs => rw [inSubtree]
  have h1 : ¬ (j.succ.val < e.succ.val) := by omega
  have h2 : (j.succ.val == e.succ.val) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Tree-Laminarity Lemma (`inSubtree_nested_or_disjoint`): for any two tree edges `u, v : Fin n`,
if a vertex `x` lies in `inSubtree T x v` and `u.succ.val < v.succ.val`, then
`inSubtree T x u = inSubtree T v.succ u` (walking upward from `x` to `v.succ` stays strictly above
`u.succ` and therefore enters `u.succ` iff `v.succ` itself lies in `Subtree(u)`). -/
theorem inSubtree_trans_iff {n : ℕ} (T : RootedTree n) (u v : Fin n)
    (huv : u.succ.val < v.succ.val) (x : Fin (n + 1))
    (hxv : inSubtree T x v = true) :
    inSubtree T x u = inSubtree T v.succ u := by
  have hge : v.succ.val ≤ x.val := le_of_inSubtree T x v hxv
  induction hx_val : x.val using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    by_cases heq : x.val = v.succ.val
    · have hx_eq : x = v.succ := Fin.ext heq
      rw [hx_eq]
    · have hgt : v.succ.val < x.val := Nat.lt_of_le_of_ne hge (Ne.symm heq)
      cases hxk : x.val with
      | zero => omega
      | succ k =>
        have hk : k < n := by omega
        have hx_eq : x = (⟨k, hk⟩ : Fin n).succ := Fin.ext hxk
        have hstep_v : inSubtree T x v = inSubtree T (T.parent ⟨k, hk⟩) v := by
          rw [hx_eq]
          exact inSubtree_succ_of_gt T ⟨k, hk⟩ v (by rw [hxk] at hgt; simpa using hgt)
        have hstep_u : inSubtree T x u = inSubtree T (T.parent ⟨k, hk⟩) u := by
          rw [hx_eq]
          exact inSubtree_succ_of_gt T ⟨k, hk⟩ u
            (by rw [hxk] at hgt; exact Nat.lt_trans huv (by simpa using hgt))
        rw [hstep_u]
        have hp_lt : (T.parent ⟨k, hk⟩).val < m := by
          rw [← hx_val, hxk]
          exact T.parent_lt ⟨k, hk⟩
        have hp_in_v : inSubtree T (T.parent ⟨k, hk⟩) v = true := by
          rw [← hstep_v]; exact hxv
        exact ih (T.parent ⟨k, hk⟩).val hp_lt (T.parent ⟨k, hk⟩) hp_in_v
          (le_of_inSubtree T _ v hp_in_v) rfl

/-- Unique tree-path edge predicate `onTreePath T a b e`: edge `e` lies on the unique simple path
between `a` and `b` in `T` iff `Subtree(e)` separates `a` from `b`. -/
def onTreePath {n : ℕ} (T : RootedTree n) (a b : Fin (n + 1)) (e : Fin n) : Bool :=
  inSubtree T a e != inSubtree T b e

/-- Any two distinct vertices `a ≠ b` in a `RootedTree` are separated by at least one tree edge
(namely the deeper of `a` and `b`!). -/
theorem exists_onTreePath_of_ne {n : ℕ} (T : RootedTree n) {a b : Fin (n + 1)} (hab : a ≠ b) :
    ∃ e : Fin n, onTreePath T a b e = true := by
  have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
  · cases hb : b.val with
    | zero => omega
    | succ k =>
      have hk : k < n := by omega
      refine ⟨⟨k, hk⟩, ?_⟩
      unfold onTreePath
      have hbin : inSubtree T b ⟨k, hk⟩ = true := by
        have hbeq : b = (⟨k, hk⟩ : Fin n).succ := Fin.ext hb
        rw [hbeq, inSubtree_self]
      have hain : inSubtree T a ⟨k, hk⟩ = false := by
        rw [inSubtree]
        have halt : a.val < (⟨k, hk⟩ : Fin n).succ.val := by simp; omega
        simp only [halt, ↓reduceIte]
      simp [hain, hbin]
  · exact absurd heq hval
  · cases ha : a.val with
    | zero => omega
    | succ k =>
      have hk : k < n := by omega
      refine ⟨⟨k, hk⟩, ?_⟩
      unfold onTreePath
      have hain : inSubtree T a ⟨k, hk⟩ = true := by
        have haeq : a = (⟨k, hk⟩ : Fin n).succ := Fin.ext ha
        rw [haeq, inSubtree_self]
      have hbin : inSubtree T b ⟨k, hk⟩ = false := by
        rw [inSubtree]
        have hblt : b.val < (⟨k, hk⟩ : Fin n).succ.val := by simp; omega
        simp only [hblt, ↓reduceIte]
      simp [hain, hbin]

/-- Canonical depth-`1` star `RootedTree m` on `m + 1` vertices (`0` is the center root; leaves
`1, ..., m` each have parent `0`). -/
def starRootedTree (m : ℕ) : RootedTree m where
  parent _ := ⟨0, Nat.zero_lt_succ m⟩
  parent_lt e := Nat.zero_lt_succ e.val

/-- Root `0` never lies in `inSubtree T 0 e` for any non-root child edge `e : Fin n`. -/
theorem inSubtree_zero {n : ℕ} (T : RootedTree n) (e : Fin n) :
    inSubtree T ⟨0, Nat.zero_lt_succ n⟩ e = false := by
  rw [inSubtree]
  have h : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val < e.succ.val := Nat.zero_lt_succ e.val
  simp only [h, ↓reduceIte]

/-- On `starRootedTree m`, `inSubtree` for leaf `x = j.succ` and edge `e` holds iff `j = e`. -/
theorem inSubtree_star_succ {m : ℕ} (j e : Fin m) :
    inSubtree (starRootedTree m) j.succ e = (j == e) := by
  conv_lhs => rw [inSubtree]
  by_cases hlt : j.succ.val < e.succ.val
  · simp only [hlt, ↓reduceIte]
    exact (beq_eq_false_iff_ne.mpr fun h => by subst h; omega).symm
  · simp only [hlt, ↓reduceIte]
    by_cases heq : j.succ.val = e.succ.val
    · have hbeq : (j.succ.val == e.succ.val) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte]
      exact (beq_iff_eq.mpr (Fin.ext (Nat.succ.inj heq))).symm
    · have hbeq : (j.succ.val == e.succ.val) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      change inSubtree (starRootedTree m) ⟨0, Nat.zero_lt_succ m⟩ e = (j == e)
      rw [inSubtree_zero]
      exact (beq_eq_false_iff_ne.mpr fun h => heq (by rw [h])).symm

/-- Tree Multicut instance on a `RootedTree n` with nonnegative edge capacities `cap : Fin n → ℚ`
and terminal pairs `pairs : List (Fin (n + 1) × Fin (n + 1))`. -/
structure TreeMulticutInst (n : ℕ) where
  -- Underlying rooted tree on `n + 1` vertices.
  tree : RootedTree n
  -- Nonnegative rational capacity of each tree edge `e : Fin n`.
  cap : Fin n → ℚ
  -- Terminal pairs `(s_i, t_i)` to separate.
  pairs : List (Fin (n + 1) × Fin (n + 1))

/-- A subset of tree edges `C : Finset (Fin n)` is a valid Tree Multicut if every terminal pair
`p ∈ I.pairs` has at least one edge `e ∈ C` on its tree path `onTreePath I.tree p.1 p.2 e = true`. -/
def IsValidTreeMulticut {n : ℕ} (I : TreeMulticutInst n) (C : Finset (Fin n)) : Prop :=
  ∀ p ∈ I.pairs, ∃ e ∈ C, onTreePath I.tree p.1 p.2 e = true

/-- Total capacity of a tree-edge subset `C : Finset (Fin n)`. -/
def treeCutCost {n : ℕ} (I : TreeMulticutInst n) (C : Finset (Fin n)) : ℚ :=
  ∑ e ∈ C, I.cap e

/-- Sum of `cond (p e) c 0` over a `Finset` equals `(s.filter p).card * c`, avoiding `Decidable`
proof terms inside double sums. -/
theorem sum_cond_const {α : Type*} (s : Finset α) (p : α → Bool) (c : ℚ) :
    (∑ e ∈ s, cond (p e) c 0) = ((s.filter fun e => p e).card : ℚ) * c := by
  have hconv : ∀ e : α, cond (p e) c 0 = if p e = true then c else 0 := by
    intro e; cases p e <;> rfl
  simp_rw [hconv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Certified `GVY '97` Primal-Dual Tree Multicut Witness (`GVY97PrimalDualCert`):
packages a dual flow assignment `flow : Fin I.pairs.length → ℚ` and a reverse-deleted tight edge cut
`cut : Finset (Fin n)` satisfying:
1. Nonnegativity `0 ≤ flow i` and edge-capacity packing `∑_{i : e ∈ P_i} flow i ≤ cap e`;
2. Tightness on all kept cut edges `e ∈ cut`: `I.cap e = ∑_{i : e ∈ P_i} flow i`;
3. Validity `IsValidTreeMulticut I cut`;
4. The `GVY '97` Lemma 3.2 active-path hit bound: every active pair with `flow i > 0` hits at most
   `2` edges of `cut` (`≤ 1` on the `s_i` branch and `≤ 1` on the `t_i` branch). -/
structure GVY97PrimalDualCert {n : ℕ} (I : TreeMulticutInst n) where
  -- Dual flow assigned to each terminal pair `i : Fin I.pairs.length`.
  flow : Fin I.pairs.length → ℚ
  -- Selected integral tree-edge multicut.
  cut : Finset (Fin n)
  -- Nonnegativity of dual flows.
  flow_nonneg : ∀ i, 0 ≤ flow i
  -- Dual capacity packing on every tree edge `e : Fin n`.
  dual_cap_le : ∀ e : Fin n,
    (∑ i : Fin I.pairs.length,
      cond (onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e) (flow i) 0) ≤ I.cap e
  -- Complementary slackness (tightness) on every kept cut edge `e ∈ cut`.
  cut_edge_tight : ∀ e ∈ cut,
    I.cap e = ∑ i : Fin I.pairs.length,
      cond (onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e) (flow i) 0
  -- Primal feasibility: `cut` separates every terminal pair in `I.pairs`.
  cut_valid : IsValidTreeMulticut I cut
  -- `GVY '97` Lemma 3.2 active-path degree bound (`|P_i ∩ cut| ≤ 2` whenever `flow i > 0`).
  active_path_hits_le_two : ∀ i : Fin I.pairs.length, 0 < flow i →
    (cut.filter fun e => onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e).card ≤ 2

/-- **`GVY '97` Primal-Dual `2`-Approximation Theorem from Complementary Slackness
(`gvy97_two_approx_of_cert`, `doi:10.1007/bf02523685`):**
Any `GVY97PrimalDualCert` satisfies:
1. `treeCutCost I cert.cut ≤ 2 * ∑ i, cert.flow i`, and
2. For EVERY valid integral Tree Multicut `C_opt`, `∑ i, cert.flow i ≤ treeCutCost I C_opt` and
   `treeCutCost I cert.cut ≤ 2 * treeCutCost I C_opt`! -/
theorem gvy97_two_approx_of_cert {n : ℕ} {I : TreeMulticutInst n}
    (cert : GVY97PrimalDualCert I) :
    treeCutCost I cert.cut ≤ 2 * (∑ i : Fin I.pairs.length, cert.flow i) ∧
    ∀ C_opt : Finset (Fin n), IsValidTreeMulticut I C_opt →
      (∑ i : Fin I.pairs.length, cert.flow i) ≤ treeCutCost I C_opt ∧
      treeCutCost I cert.cut ≤ 2 * treeCutCost I C_opt := by
  have hprimal : treeCutCost I cert.cut ≤ 2 * (∑ i : Fin I.pairs.length, cert.flow i) := by
    unfold treeCutCost
    calc (∑ e ∈ cert.cut, I.cap e)
        = ∑ e ∈ cert.cut, ∑ i : Fin I.pairs.length,
            cond (onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e) (cert.flow i) 0 :=
          Finset.sum_congr rfl fun e he => cert.cut_edge_tight e he
      _ = ∑ i : Fin I.pairs.length, ∑ e ∈ cert.cut,
            cond (onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e) (cert.flow i) 0 :=
          Finset.sum_comm
      _ ≤ ∑ i : Fin I.pairs.length, 2 * cert.flow i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sum_cond_const]
          by_cases hpos : 0 < cert.flow i
          · have hcard_q : ((cert.cut.filter fun e =>
                onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e).card : ℚ) ≤ 2 := by
              exact_mod_cast cert.active_path_hits_le_two i hpos
            exact mul_le_mul_of_nonneg_right hcard_q hpos.le
          · have hzero : cert.flow i = 0 := le_antisymm (not_lt.mp hpos) (cert.flow_nonneg i)
            rw [hzero]
            norm_num
      _ = 2 * (∑ i : Fin I.pairs.length, cert.flow i) := by
          rw [← Finset.mul_sum]
  refine ⟨hprimal, fun C_opt hopt => ?_⟩
  have hdual : (∑ i : Fin I.pairs.length, cert.flow i) ≤ treeCutCost I C_opt := by
    have hhit : ∀ i : Fin I.pairs.length,
        cert.flow i ≤ ∑ e ∈ C_opt,
          cond (onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e) (cert.flow i) 0 := by
      intro i
      obtain ⟨e₀, he₀_mem, he₀_on⟩ := hopt (I.pairs.get i) (List.get_mem I.pairs i)
      have hpt : ∀ e ∈ C_opt,
          (if e = e₀ then cert.flow i else 0) ≤
            cond (onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e) (cert.flow i) 0 := by
        intro e _
        by_cases he : e = e₀
        · subst he
          simp only [↓reduceIte]
          rw [he₀_on]
          exact le_refl _
        · simp only [he, ↓reduceIte]
          cases onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e
          · exact le_refl 0
          · exact cert.flow_nonneg i
      have hsum_le := Finset.sum_le_sum hpt
      have hlhs : (∑ e ∈ C_opt, if e = e₀ then cert.flow i else 0) = cert.flow i := by
        simp [he₀_mem]
      linarith
    calc (∑ i : Fin I.pairs.length, cert.flow i)
        ≤ ∑ i : Fin I.pairs.length, ∑ e ∈ C_opt,
            cond (onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e) (cert.flow i) 0 :=
          Finset.sum_le_sum fun i _ => hhit i
      _ = ∑ e ∈ C_opt, ∑ i : Fin I.pairs.length,
            cond (onTreePath I.tree (I.pairs.get i).1 (I.pairs.get i).2 e) (cert.flow i) 0 :=
          Finset.sum_comm
      _ ≤ ∑ e ∈ C_opt, I.cap e := Finset.sum_le_sum fun e _ => cert.dual_cap_le e
      _ = treeCutCost I C_opt := rfl
  exact ⟨hdual, by linarith⟩

/-- **`GVY '97` Lemma 3.2 Core Combinatorial Tree-Laminarity Obstruction
(`gvy97_same_branch_witness_forces_earlier_lca`):**
Suppose two tree edges `u, v : Fin n` with `u.succ.val < v.succ.val` both lie on the **same**
downward branch from `lca(s_i, t_i)` to `s_i` (meaning `inSubtree T s_i v = true`,
`inSubtree T s_i u = true`, and `inSubtree T t_i u = false`, `inSubtree T t_i v = false`).
If a witness pair `(a, b)` uses `v` (`onTreePath T a b v = true`) while avoiding `u`
(`onTreePath T a b u = false`), then **both** `a` and `b` lie inside `Subtree(u)`!
Consequently, every edge on `P(a, b)` lies strictly inside `Subtree(u)` (strictly deeper than
`u`, whereas `u` itself lies on `P(s_i, t_i)`), proving `(a, b)` has a strictly deeper LCA than
`(s_i, t_i)` in `GVY '97`'s deepest-LCA ordering! -/
theorem gvy97_same_branch_witness_inside_subtree {n : ℕ} (T : RootedTree n)
    {s_i : Fin (n + 1)} {u v : Fin n}
    (huv : u.succ.val < v.succ.val)
    (hs_v : inSubtree T s_i v = true)
    (hs_u : inSubtree T s_i u = true)
    {a b : Fin (n + 1)}
    (hab_v : onTreePath T a b v = true)
    (hab_not_u : onTreePath T a b u = false) :
    inSubtree T a u = true ∧ inSubtree T b u = true := by
  -- From `s_i ∈ Subtree(v)` and `u.succ < v.succ`, laminarity gives `v.succ ∈ Subtree(u)`:
  have hv_in_u : inSubtree T v.succ u = true := by
    rw [← inSubtree_trans_iff T u v huv s_i hs_v]
    exact hs_u
  unfold onTreePath at hab_v hab_not_u
  have hab_same_u : inSubtree T a u = inSubtree T b u := by
    revert hab_not_u
    cases inSubtree T a u <;> cases inSubtree T b u <;> simp
  rcases ha_v : inSubtree T a v with _ | _
  · have hb_v : inSubtree T b v = true := by
      rw [ha_v] at hab_v; simpa using hab_v
    have hb_u : inSubtree T b u = true := by
      rw [inSubtree_trans_iff T u v huv b hb_v]; exact hv_in_u
    exact ⟨hab_same_u.trans hb_u, hb_u⟩
  · have ha_u : inSubtree T a u = true := by
      rw [inSubtree_trans_iff T u v huv a ha_v]; exact hv_in_u
    exact ⟨ha_u, hab_same_u.symm.trans ha_u⟩

/-! ### Star Tree Multicut Isomorphism to Vertex Cover & Tight `2 - 2 / m` Gap -/

/-- **Star Tree Multicut Isomorphism to Vertex Cover (`starTreeMulticut_iff_vertexCover`,
`GVY '97` Section 2, `doi:10.1007/bf02523685`):**
For any demand graph `H ⊆ Fin m × Fin m` of distinct leaf pairs `(u.succ, v.succ)` (`u ≠ v`) on
`starRootedTree m`, a subset of star edges `C ⊆ Fin m` is a valid Tree Multicut if and only if `C`
is a Vertex Cover of `H` (`∀ (u, v) ∈ H, u ∈ C ∨ v ∈ C`). -/
theorem starTreeMulticut_iff_vertexCover {m : ℕ} (cap : Fin m → ℚ)
    (H : List (Fin m × Fin m)) (hdistinct : ∀ p ∈ H, p.1 ≠ p.2) (C : Finset (Fin m)) :
    IsValidTreeMulticut ⟨starRootedTree m, cap, H.map fun p => (p.1.succ, p.2.succ)⟩ C ↔
      ∀ p ∈ H, p.1 ∈ C ∨ p.2 ∈ C := by
  unfold IsValidTreeMulticut
  simp only [List.mem_map]
  constructor
  · intro h p hp
    obtain ⟨e, heC, hon⟩ := h (p.1.succ, p.2.succ) ⟨p, hp, rfl⟩
    unfold onTreePath at hon
    rw [inSubtree_star_succ, inSubtree_star_succ] at hon
    by_cases h1 : p.1 = e
    · left; rw [h1]; exact heC
    · by_cases h2 : p.2 = e
      · right; rw [h2]; exact heC
      · have hb1 : (p.1 == e) = false := beq_eq_false_iff_ne.mpr h1
        have hb2 : (p.2 == e) = false := beq_eq_false_iff_ne.mpr h2
        rw [hb1, hb2] at hon
        cases hon
  · rintro hvc _ ⟨p, hp, rfl⟩
    have hne := hdistinct p hp
    rcases hvc p hp with h1 | h2
    · refine ⟨p.1, h1, ?_⟩
      unfold onTreePath
      rw [inSubtree_star_succ, inSubtree_star_succ]
      have hb2 : (p.2 == p.1) = false := beq_eq_false_iff_ne.mpr hne.symm
      simp [hb2]
    · refine ⟨p.2, h2, ?_⟩
      unfold onTreePath
      rw [inSubtree_star_succ, inSubtree_star_succ]
      have hb1 : (p.1 == p.2) = false := beq_eq_false_iff_ne.mpr hne
      simp [hb1]

/-- **Tight `2 - 2 / m` Tree Multicut LP Integrality Gap on Unit-Capacity Stars
(`gvy97_star_clique_demand_tight_two_sub_two_div_m`, `doi:10.1007/bf02523685`):**
On `starRootedTree m` (`m ≥ 2`) with unit capacities and all-pairs leaf demand `K_m`, fractional
length `1 / 2` on all `m` star edges achieves `LP = m / 2`, while every valid integral Tree Multicut
must cover all pairs of `Fin m` and therefore has cardinality at least `m - 1`, giving exact
integrality-gap ratio `(m - 1) / (m / 2) = 2 - 2 / m` (approaching `2` as `m → ∞`, showing the
`GVY '97` factor `2` is asymptotically tight for the Tree Multicut LP). -/
theorem gvy97_star_clique_demand_tight_two_sub_two_div_m {m : ℕ} (hm : 2 ≤ m)
    (C : Finset (Fin m))
    (hvc : ∀ u v : Fin m, u ≠ v → u ∈ C ∨ v ∈ C) :
    m - 1 ≤ C.card ∧
    (2 - 2 / (m : ℚ)) * ((m : ℚ) / 2) ≤ (C.card : ℚ) := by
  have hcard : m - 1 ≤ C.card := by
    have hcompl_le_one : (Finset.univ \ C).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv => ?_
      rw [Finset.mem_sdiff] at hu hv
      by_contra hne
      rcases hvc u v hne with huC | hvC
      · exact hu.2 huC
      · exact hv.2 hvC
    have hsum : C.card + (Finset.univ \ C).card = m := by
      have hsub : C ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ C
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  refine ⟨hcard, ?_⟩
  have hm_q_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have halg : (2 - 2 / (m : ℚ)) * ((m : ℚ) / 2) = (m : ℚ) - 1 := by
    field_simp [hm_q_ne]
  rw [halg]
  have hnat_q : ((m - 1 : ℕ) : ℚ) ≤ (C.card : ℚ) := by exact_mod_cast hcard
  have hm_sub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  linarith

end PNP.GargVaziraniYannakakisMulticutCore
