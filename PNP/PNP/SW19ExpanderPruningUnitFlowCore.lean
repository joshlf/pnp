/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KRV09CutMatchingExpanderDecompCore
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Saranurak–Wang Deterministic Online Expander Pruning via Max-Flow / Min-Cut and Unit-Flow

This module formalizes Saranurak–Wang's (`SW '19`) deterministic online **Expander Pruning**
theorem from first principles over finite weighted graphs (`FlowGraph V`), proving exact
max-flow / min-cut duality over `ℝ` via compactness and residual augmenting paths, maintaining
a monotone nested pruned vertex sequence `∅ = P_0 ⊆ P_1 ⊆ ... ⊆ P_t` under adversarial edge
deletions, establishing the `SW '19` push-relabel `UnitFlow` level-cut certificate, and
certifying concrete `decide` witnesses including over-budget bisection necessity.

1. **Finite Real Residual Max-Flow / Min-Cut Theorem (`Section 1`):**
   - Formalizes antisymmetric feasible routing flows `IsFeasibleRouting cap ex rem f` on a
     finite directed capacity network with disjoint-support source supplies `ex` and sink
     capacities `rem`.
   - Proves existence of a maximum routed flow `f*` over arbitrary real capacities by product-box
     compactness (`IsCompact.exists_isMaxOn`), eliminating irrational-capacity termination
     obstructions.
   - Extracts the residual-reachable cut `Q` from unsaturated sources (`ResReach`), proves every
     reachable vertex has a `List.Nodup` simple residual path (`ResReach.exists_nodup_path`),
     and proves the exact max-flow / min-cut saturation witness (`exists_max_flow_min_cut`):
     every `v ∉ Q` routes all its excess, every `v ∈ Q` saturates its sink, and every edge
     leaving `Q` into `Qᶜ` saturates its capacity.
2. **Saranurak–Wang (`SW '19`) Online Expander Pruning (`Section 2`):**
   - Defines `PruningState G φ D` maintaining a pruned set `P ⊆ V`, an antisymmetric flow `f` on
     `G_t[V \ P]` bounded by edge capacity `2 / φ`, and active supply `s` covering both cut
     edges `E_{G_t}(P, V \ P)` and deleted incident edges `D` under the global mass budget
     `vol_G(P) + ∑_{v ∈ Pᶜ} s v ≤ (2 / φ) * vol_D(V)`.
   - Proves directly from `PruningState` that under `t = vol_D(V) / 2 ≤ φ m / 10` (`0 < φ ≤ 1`):
     - pruned volume `vol_G(P) ≤ 4 t / φ ≤ 8 t / φ` (`PruningState.vol_le_eight_div`),
     - cut boundary `|E_G(P, V \ P)| ≤ 2 t ≤ 4 t` (`PruningState.boundary_le_four_mul`),
     - surviving induced conductance `Φ(G_t[V \ P]) ≥ (7 / 36) φ ≥ φ / 6`
       (`PruningState.surviving_expander`), explicitly handling both the `vol_G(S) ≤ m` and
       `vol_G(S) > m` regimes.
   - Proves the exact online single-edge deletion update (`PruningState.deleteEdge`) yielding a
     strictly monotone superset `P ⊆ P'` via `exists_max_flow_min_cut`, and inducts over
     arbitrary online deletion sequences to prove the full Saranurak–Wang Theorem 1.3
     (`sw19_online_expander_pruning`): monotone nested `∅ = P_0 ⊆ P_1 ⊆ ... ⊆ P_t` maintaining
     `Φ(G_i[V \ P_i]) ≥ φ / 6`, `vol_G(P_i) ≤ 8 W_i / φ`, and `|E_G(P_i, V \ P_i)| ≤ 4 W_i` at
     every prefix `i ≤ t`.
3. **Height-Bounded Push-Relabel `UnitFlow` Level-Cut Certificate (`Section 3`):**
   - Formalizes `UnitFlowState` with integer vertex heights `ℓ : V → ℕ` up to height cap `h`,
     valid residual labeling (`ℓ u ≤ ℓ v + 1` on unsaturated edges), saturated positive-height
     sinks, and zero excess at height `0`.
   - Proves the `SW '19` exponential level-sweep existence lemma (`unitFlow_exists_level_cut`):
     whenever `(1 + α)^h * vol(S_h) > vol(S_1)`, some level `i ∈ {1, ..., h - 1}` yields a
     low-expansion cut `S_{i+1}` with `vol(S_i \ S_{i+1}) < α * vol(S_{i+1})` and every edge
     leaving `S_{i+1}` into `S_iᶜ` saturated.
4. **Concrete `decide` Witnesses and Over-Budget Necessity (`Section 4`):**
   - `6`-regular `12`-vertex circulant `C(12; ±1, ±2, ±3)` (`m = 36`, `φ = 1/3`): certifies
     exact regularity, bisection conductance `12 / 36 = 1/3`, survival after `1` edge deletion
     (`11 / 35 ≥ (1/3) / 6`), and complete disconnection (`cut = 0`) under an over-budget
     `12`-edge bisection attack (`12 > φ m / 10 = 1.2`), establishing necessity of the deletion
     budget.
   - Concrete `Fin 6` monotone nested pruning sequence `P_0 = ∅ ⊆ P_1 = ∅ ⊆ P_2 = {4}`
     certifying `vol(P_t) ≤ 8 t / φ`, `|E(P_t, V \ P_t)| ≤ 4 t`, and surviving `Φ ≥ φ / 6`
     exhaustively over all subsets by kernel `decide`.

## References

- Thatchaphol Saranurak and Di Wang (2019), *Expander Decomposition and Pruning: Faster,
  Stronger, and Simpler*, *Proceedings of the Thirtieth Annual ACM-SIAM Symposium on Discrete
  Algorithms (SODA 2019)*, pp. 2616–2635 (`doi:10.1137/1.9781611975482.162`).
- Rohit Khandekar, Satish Rao, and Umesh Vazirani (2009), *Graph partitioning using single
  commodity flows*, *Journal of the ACM* 56(4):Article 19 (`doi:10.1145/1538902.1538903`).
-/

set_option autoImplicit false

namespace PNP.SW19ExpanderPruningUnitFlowCore

open Finset
open PNP.KRV09CutMatchingExpanderDecompCore

/-! ## Section 1: Finite real residual max-flow / min-cut theorem -/

section ResidualMaxFlowMinCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasible antisymmetric routing flow `f : V → V → ℝ` respecting directed edge capacities
`cap`, vertex source excess bounds `ex`, and vertex sink capacity bounds `rem`. -/
structure IsFeasibleRouting (cap : V → V → ℝ) (ex rem : V → ℝ) (f : V → V → ℝ) : Prop where
  -- Antisymmetry: `f u v = -f v u`.
  anti : ∀ u v, f u v = -f v u
  -- Edge capacity bound: `f u v ≤ cap u v`.
  cap_le : ∀ u v, f u v ≤ cap u v
  -- No vertex sends out more than its source excess `ex v`.
  out_le_ex : ∀ v, flowNetOut f v ≤ ex v
  -- No vertex absorbs more than its remaining sink capacity `rem v`.
  in_le_rem : ∀ v, -flowNetOut f v ≤ rem v

/-- Total flow routed out of positive-excess source vertices. -/
noncomputable def routedValue (ex : V → ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ v : V, if 0 < ex v then flowNetOut f v else 0

omit [DecidableEq V] in
-- Zero flow is feasible whenever capacities, excesses, and remaining capacities are nonnegative.
private theorem isFeasibleRouting_zero {cap : V → V → ℝ} {ex rem : V → ℝ}
    (hcap : ∀ u v, 0 ≤ cap u v) (hex : ∀ v, 0 ≤ ex v) (hrem : ∀ v, 0 ≤ rem v) :
    IsFeasibleRouting cap ex rem (fun _ _ => 0) where
  anti := fun _ _ => by simp
  cap_le := hcap
  out_le_ex := fun v => by simp [flowNetOut, hex v]
  in_le_rem := fun v => by simp [flowNetOut, hrem v]

-- Directed edge membership along a vertex list `p`.
private def isPathEdge (p : List V) (u v : V) : Prop :=
  ∃ i : ℕ, ∃ h : i + 1 < p.length, p[i]'(Nat.lt_of_succ_lt h) = u ∧ p[i + 1]'h = v

-- Decidability of `isPathEdge` via explicit finite-range indexing.
private instance (p : List V) (u v : V) : Decidable (isPathEdge p u v) := by
  unfold isPathEdge
  have heq : (∃ i : ℕ, ∃ h : i + 1 < p.length, p[i]'(Nat.lt_of_succ_lt h) = u ∧ p[i + 1]'h = v) ↔
      ∃ i : Fin (p.length - 1),
        p[i.val]'(by omega) = u ∧ p[i.val + 1]'(by omega) = v := by
    constructor
    · rintro ⟨i, h, h1, h2⟩
      exact ⟨⟨i, by omega⟩, h1, h2⟩
    · rintro ⟨⟨i, hi⟩, h1, h2⟩
      exact ⟨i, by omega, h1, h2⟩
  exact decidable_of_iff' _ heq

omit [Fintype V] [DecidableEq V] in
-- On a duplicate-free list `p`, forward and backward occurrences of the same pair cannot coexist.
private theorem not_isPathEdge_symm_of_nodup {p : List V} (hnd : p.Nodup) {u v : V}
    (h1 : isPathEdge p u v) (h2 : isPathEdge p v u) : False := by
  rcases h1 with ⟨i, hi, hui, hvi⟩
  rcases h2 with ⟨j, hj, hvj, huj⟩
  have hiu : i = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hui.trans huj.symm)
  have hjv : j = i + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hvj.trans hvi.symm)
  omega

omit [Fintype V] [DecidableEq V] in
-- On a duplicate-free list `p`, each vertex has at most one outgoing path edge and at most one
-- incoming path edge, explicitly pinned by index.
private theorem path_edge_unique_succ {p : List V} (hnd : p.Nodup) {u v₁ v₂ : V}
    (h1 : isPathEdge p u v₁) (h2 : isPathEdge p u v₂) : v₁ = v₂ := by
  rcases h1 with ⟨i, hi, hui, hv1⟩
  rcases h2 with ⟨j, hj, huj, hv2⟩
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp (hui.trans huj.symm)
  subst hij
  exact hv1.symm.trans hv2

omit [Fintype V] [DecidableEq V] in
private theorem path_edge_unique_pred {p : List V} (hnd : p.Nodup) {u₁ u₂ v : V}
    (h1 : isPathEdge p u₁ v) (h2 : isPathEdge p u₂ v) : u₁ = u₂ := by
  rcases h1 with ⟨i, hi, hu1, hvi⟩
  rcases h2 with ⟨j, hj, hu2, hvj⟩
  have hij : i + 1 = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hvi.trans hvj.symm)
  have hij' : i = j := Nat.succ.inj hij
  subst hij'
  exact hu1.symm.trans hu2

-- Augmenting flow along a duplicate-free path `p` by amount `δ`.
private noncomputable def pathAug (p : List V) (δ : ℝ) (u v : V) : ℝ :=
  if isPathEdge p u v then δ else if isPathEdge p v u then -δ else 0

omit [Fintype V] in
-- `pathAug` is antisymmetric on any `Nodup` path.
private theorem pathAug_anti {p : List V} (hnd : p.Nodup) (δ : ℝ) (u v : V) :
    pathAug p δ u v = -pathAug p δ v u := by
  unfold pathAug
  by_cases h1 : isPathEdge p u v
  · have h2 : ¬isPathEdge p v u := fun h => not_isPathEdge_symm_of_nodup hnd h1 h
    simp [h1, h2]
  · by_cases h2 : isPathEdge p v u
    · simp [h1, h2]
    · simp [h1, h2]

-- Exact net outflow of `pathAug p δ` at every vertex `x` for a nonempty `Nodup` path `p`.
private theorem flowNetOut_pathAug {p : List V} (hne : p ≠ []) (hnd : p.Nodup) (δ : ℝ) (x : V) :
    flowNetOut (pathAug p δ) x =
      (if x = p.head hne then δ else 0) - (if x = p.getLast hne then δ else 0) := by
  unfold flowNetOut
  have hlen : 0 < p.length := List.length_pos_iff.mpr hne
  have hout : (∑ y : V, if isPathEdge p x y then δ else 0) =
      if x ∈ p ∧ x ≠ p.getLast hne then δ else 0 := by
    by_cases hx : x ∈ p ∧ x ≠ p.getLast hne
    · simp only [eq_true hx, ↓reduceIte]
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx.1
      have hi1 : i + 1 < p.length := by
        by_contra hge
        have heq : i = p.length - 1 := by omega
        apply hx.2
        rw [← hxi, List.getLast_eq_getElem]
        congr 1
      let y₀ : V := p[i + 1]'hi1
      have he0 : isPathEdge p x y₀ := ⟨i, hi1, hxi, rfl⟩
      rw [Finset.sum_eq_single y₀]
      · simp only [eq_true he0, ↓reduceIte]
      · intro y _ hy
        have hnot : ¬isPathEdge p x y := fun hxy => hy (path_edge_unique_succ hnd hxy he0)
        simp only [eq_false hnot, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_univ y₀) hnot
    · simp only [eq_false hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnot : ¬isPathEdge p x y := by
        rintro ⟨i, hi, hxi, _⟩
        apply hx
        refine ⟨List.mem_iff_getElem.mpr ⟨i, Nat.lt_of_succ_lt hi, hxi⟩, ?_⟩
        intro hlast
        rw [List.getLast_eq_getElem] at hlast
        have hij := (List.Nodup.getElem_inj_iff hnd).mp (hxi.trans hlast)
        omega
      simp only [eq_false hnot, ↓reduceIte]
  have hin : (∑ y : V, if isPathEdge p y x then δ else 0) =
      if x ∈ p ∧ x ≠ p.head hne then δ else 0 := by
    by_cases hx : x ∈ p ∧ x ≠ p.head hne
    · simp only [eq_true hx, ↓reduceIte]
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx.1
      have hi0 : 0 < i := by
        by_contra h0
        have heq : i = 0 := by omega
        apply hx.2
        rw [← hxi, List.head_eq_getElem_zero]
        congr 1
      let y₀ : V := p[i - 1]'(by omega)
      have he0 : isPathEdge p y₀ x := ⟨i - 1, by omega, rfl, by
        have hidx : i - 1 + 1 = i := by omega
        simpa [hidx] using hxi⟩
      rw [Finset.sum_eq_single y₀]
      · simp only [eq_true he0, ↓reduceIte]
      · intro y _ hy
        have hnot : ¬isPathEdge p y x := fun hyx => hy (path_edge_unique_pred hnd hyx he0)
        simp only [eq_false hnot, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_univ y₀) hnot
    · simp only [eq_false hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnot : ¬isPathEdge p y x := by
        rintro ⟨i, hi, _, hxi⟩
        apply hx
        refine ⟨List.mem_iff_getElem.mpr ⟨i + 1, hi, hxi⟩, ?_⟩
        intro hhd
        rw [List.head_eq_getElem_zero] at hhd
        have hij := (List.Nodup.getElem_inj_iff hnd).mp (hxi.trans hhd)
        omega
      simp only [eq_false hnot, ↓reduceIte]
  have hsplit : ∀ y : V, pathAug p δ x y =
      (if isPathEdge p x y then δ else 0) - (if isPathEdge p y x then δ else 0) := by
    intro y
    unfold pathAug
    by_cases h1 : isPathEdge p x y
    · have h2 : ¬isPathEdge p y x := fun h => not_isPathEdge_symm_of_nodup hnd h1 h
      simp [h1, h2]
    · by_cases h2 : isPathEdge p y x
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_sub_distrib, hout, hin]
  by_cases hmem : x ∈ p
  · by_cases hhd : x = p.head hne
    · by_cases hlst : x = p.getLast hne
      · have h1 : ¬(x ∈ p ∧ x ≠ p.getLast hne) := fun h => h.2 hlst
        have h2 : ¬(x ∈ p ∧ x ≠ p.head hne) := fun h => h.2 hhd
        simp only [eq_false h1, eq_false h2, eq_true hhd, eq_true hlst, ↓reduceIte]; ring
      · have h1 : x ∈ p ∧ x ≠ p.getLast hne := ⟨hmem, hlst⟩
        have h2 : ¬(x ∈ p ∧ x ≠ p.head hne) := fun h => h.2 hhd
        simp only [eq_true h1, eq_false h2, eq_true hhd, eq_false hlst, ↓reduceIte]
    · by_cases hlst : x = p.getLast hne
      · have h1 : ¬(x ∈ p ∧ x ≠ p.getLast hne) := fun h => h.2 hlst
        have h2 : x ∈ p ∧ x ≠ p.head hne := ⟨hmem, hhd⟩
        simp only [eq_false h1, eq_true h2, eq_false hhd, eq_true hlst, ↓reduceIte]
      · have h1 : x ∈ p ∧ x ≠ p.getLast hne := ⟨hmem, hlst⟩
        have h2 : x ∈ p ∧ x ≠ p.head hne := ⟨hmem, hhd⟩
        simp only [eq_true h1, eq_true h2, eq_false hhd, eq_false hlst, ↓reduceIte]; ring
  · have hnhd : x ≠ p.head hne := fun h => hmem (h ▸ List.head_mem hne)
    have hnlst : x ≠ p.getLast hne := fun h => hmem (h ▸ List.getLast_mem hne)
    have h1 : ¬(x ∈ p ∧ x ≠ p.getLast hne) := fun h => hmem h.1
    have h2 : ¬(x ∈ p ∧ x ≠ p.head hne) := fun h => hmem h.1
    simp only [eq_false h1, eq_false h2, eq_false hnhd, eq_false hnlst, ↓reduceIte]

/-- Residual reachability from a source predicate `src : V → Prop` along edges with strictly
positive residual capacity `f u v < cap u v`. -/
inductive ResReach (cap f : V → V → ℝ) (src : V → Prop) : V → Prop
  | base {v : V} : src v → ResReach cap f src v
  | step {u v : V} : ResReach cap f src u → f u v < cap u v → ResReach cap f src v

omit [Fintype V] in
/-- Every residually reachable vertex `w` admits a duplicate-free simple directed residual path
from a source vertex to `w`. -/
theorem ResReach.exists_nodup_path {cap f : V → V → ℝ} {src : V → Prop} {w : V}
    (hr : ResReach cap f src w) :
    ∃ p : List V, ∃ hne : p ≠ [],
      p.Nodup ∧ src (p.head hne) ∧ p.getLast hne = w ∧
      ∀ u v, isPathEdge p u v → f u v < cap u v := by
  induction hr with
  | base hv =>
      refine ⟨[ _ ], List.cons_ne_nil _ _, List.nodup_singleton _, hv, rfl, ?_⟩
      rintro u v ⟨i, hi, _, _⟩
      simp at hi
  | @step u v _ huv ih =>
      rcases ih with ⟨p, hne, hnd, hsrc, hlast, hedges⟩
      by_cases hvmem : v ∈ p
      · -- Truncate `p` at the unique occurrence of `v` to preserve `Nodup` and endpoints.
        obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hvmem
        let q := p.take (k + 1)
        have hqlen : q.length = k + 1 := List.length_take_of_le (by omega)
        have hqne : q ≠ [] := by
          intro hq0; rw [hq0] at hqlen; simp at hqlen
        have hqnd : q.Nodup := hnd.sublist (List.take_sublist _ _)
        have hqhd : q.head hqne = p.head hne := by
          rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
          exact List.getElem_take
        have hqlast : q.getLast hqne = v := by
          rw [List.getLast_eq_getElem, List.getElem_take]
          have hk' : q.length - 1 = k := by omega
          simpa [hk'] using hkv
        refine ⟨q, hqne, hqnd, hqhd ▸ hsrc, hqlast, ?_⟩
        rintro a b ⟨i, hi, ha, hb⟩
        have hik : i + 1 < k + 1 := by omega
        have hip : i + 1 < p.length := by omega
        refine hedges a b ⟨i, hip, ?_, ?_⟩
        · simpa [q, List.getElem_take] using ha
        · simpa [q, List.getElem_take] using hb
      · -- Append `v` to `p`.
        let q := p ++ [v]
        have hqne : q ≠ [] := by simp [q]
        have hqnd : q.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact fun h => hvmem (h ▸ ha)⟩
        have hqhd : q.head hqne = p.head hne := List.head_append_of_ne_nil hne
        have hqlast : q.getLast hqne = v := List.getLast_append_singleton ..
        refine ⟨q, hqne, hqnd, hqhd ▸ hsrc, hqlast, ?_⟩
        rintro a b ⟨i, hi, ha, hb⟩
        have hqlen : q.length = p.length + 1 := by simp [q]
        by_cases hilt : i + 1 < p.length
        · refine hedges a b ⟨i, hilt, ?_, ?_⟩
          · have : i < p.length := by omega
            simpa [q, List.getElem_append_left this] using ha
          · simpa [q, List.getElem_append_left hilt] using hb
        · have hieq : i = p.length - 1 := by omega
          have hlenp : 0 < p.length := List.length_pos_iff.mpr hne
          have hau : a = u := by
            have h1 : q[i]'(Nat.lt_of_succ_lt hi) = p[p.length - 1]'(by omega) := by
              have hi' : i < p.length := by omega
              rw [List.getElem_append_left hi']
              congr 1
            rw [← ha, h1, ← List.getLast_eq_getElem hne, hlast]
          have hbv : b = v := by
            have h1 : q[i + 1]'hi = v := by
              have hi' : i + 1 = p.length := by omega
              simp [q, hi']
            exact hb.symm.trans h1
          rw [hau, hbv]
          exact huv

/-- **Finite Real Max-Flow / Min-Cut Existence Theorem:**
On any finite network `(V, cap, ex, rem)` with nonnegative capacities and disjoint-support
nonnegative supplies `ex` and sink capacities `rem` (`∀ v, ex v = 0 ∨ rem v = 0`), there exist
a feasible routing flow `f` and a vertex cut `Q : Finset V` such that:
1. every `v ∉ Q` with `0 < ex v` routes all its excess (`flowNetOut f v = ex v`);
2. every `v ∈ Q` with `0 < rem v` saturates its sink (`-flowNetOut f v = rem v`);
3. every edge `(u, v)` from `u ∈ Q` to `v ∉ Q` saturates its capacity (`f u v = cap u v`). -/
theorem exists_max_flow_min_cut (cap : V → V → ℝ) (ex rem : V → ℝ)
    (hcap : ∀ u v, 0 ≤ cap u v) (hex : ∀ v, 0 ≤ ex v) (hrem : ∀ v, 0 ≤ rem v)
    (hdisj : ∀ v, ex v = 0 ∨ rem v = 0) :
    ∃ (f : V → V → ℝ) (Q : Finset V),
      IsFeasibleRouting cap ex rem f ∧
      (∀ v, v ∉ Q → 0 < ex v → flowNetOut f v = ex v) ∧
      (∀ v, v ∈ Q → 0 < rem v → -flowNetOut f v = rem v) ∧
      (∀ u ∈ Q, ∀ v, v ∉ Q → f u v = cap u v) := by
  let S : Set (V → V → ℝ) := {f | IsFeasibleRouting cap ex rem f}
  have hSne : S.Nonempty := ⟨fun _ _ => 0, isFeasibleRouting_zero hcap hex hrem⟩
  -- Compact box `∏ u, ∏ v, [-cap v u, cap u v]`.
  let Box : Set (V → V → ℝ) :=
    Set.univ.pi fun u => Set.univ.pi fun v => Set.Icc (-cap v u) (cap u v)
  have hBox_comp : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hSsub : S ⊆ Box := by
    intro f hf u _ v _
    refine ⟨?_, hf.cap_le u v⟩
    have h1 := hf.cap_le v u
    rw [hf.anti u v]
    linarith
  have hSclosed : IsClosed S := by
    have hEq : S =
        (⋂ u : V, ⋂ v : V, {f : V → V → ℝ | f u v = -f v u}) ∩
        (⋂ u : V, ⋂ v : V, {f : V → V → ℝ | f u v ≤ cap u v}) ∩
        (⋂ v : V, {f : V → V → ℝ | flowNetOut f v ≤ ex v}) ∩
        (⋂ v : V, {f : V → V → ℝ | -flowNetOut f v ≤ rem v}) := by
      ext f
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨⟨h.anti, h.cap_le⟩, h.out_le_ex⟩, h.in_le_rem⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]
    have hcoord : ∀ u v : V, Continuous (fun f : V → V → ℝ => f u v) := fun u v =>
      (continuous_apply v).comp (continuous_apply u)
    have hnet : ∀ v : V, Continuous (fun f : V → V → ℝ => flowNetOut f v) := fun v =>
      continuous_finsetSum Finset.univ fun y _ => hcoord v y
    refine (((isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_eq (hcoord u v) (hcoord v u).neg).inter
      (isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le (hcoord u v) continuous_const)).inter
      (isClosed_iInter fun v => isClosed_le (hnet v) continuous_const)).inter
      (isClosed_iInter fun v => isClosed_le (hnet v).neg continuous_const)
  have hScomp : IsCompact S := hBox_comp.of_isClosed_subset hSclosed hSsub
  have hobj_cont : Continuous (fun f : V → V → ℝ => routedValue ex f) := by
    unfold routedValue
    refine continuous_finsetSum Finset.univ fun v _ => ?_
    by_cases hv : 0 < ex v
    · simp only [hv, ↓reduceIte]
      exact continuous_finsetSum Finset.univ fun y _ =>
        (continuous_apply y).comp (continuous_apply v)
    · simp only [hv, ↓reduceIte]
      exact continuous_const
  obtain ⟨f, hfS, hfmax⟩ := hScomp.exists_isMaxOn hSne hobj_cont.continuousOn
  classical
  let src : V → Prop := fun u => 0 < ex u ∧ flowNetOut f u < ex u
  let Q : Finset V := Finset.univ.filter fun v => ResReach cap f src v
  have hmemQ : ∀ v, v ∈ Q ↔ ResReach cap f src v := fun v => by simp [Q]
  refine ⟨f, Q, hfS, ?_, ?_, ?_⟩
  · intro v hvQ hvex
    have hnot : ¬ResReach cap f src v := fun hr => hvQ ((hmemQ v).mpr hr)
    have hle := hfS.out_le_ex v
    by_contra hne
    have hlt : flowNetOut f v < ex v := lt_of_le_of_ne hle hne
    exact hnot (ResReach.base ⟨hvex, hlt⟩)
  · intro w hwQ hwrem
    have hle := hfS.in_le_rem w
    by_contra hne
    have hlt : -flowNetOut f w < rem w := lt_of_le_of_ne hle hne
    have hreach : ResReach cap f src w := (hmemQ w).mp hwQ
    obtain ⟨p, hne_p, hnd, hsrc_hd, hlast, hedges⟩ := hreach.exists_nodup_path
    -- Compute a strictly positive bottleneck capacity `δ` along `p`.
    let edgeSet : Finset (V × V) := Finset.univ.filter fun e => isPathEdge p e.1 e.2
    have hpos_all : ∀ e ∈ edgeSet, 0 < cap e.1 e.2 - f e.1 e.2 := by
      intro e he
      exact sub_pos.mpr (hedges e.1 e.2 (Finset.mem_filter.mp he).2)
    have hhd_ex : 0 < ex (p.head hne_p) - flowNetOut f (p.head hne_p) :=
      sub_pos.mpr hsrc_hd.2
    have hlst_rem : 0 < rem w + flowNetOut f w := by linarith
    -- Build `δ > 0` bounded by endpoint slacks and every edge residual capacity along `p`.
    have hexists_δ : ∃ δ : ℝ, 0 < δ ∧
        δ ≤ ex (p.head hne_p) - flowNetOut f (p.head hne_p) ∧
        δ ≤ rem w + flowNetOut f w ∧
        ∀ e ∈ edgeSet, δ ≤ cap e.1 e.2 - f e.1 e.2 := by
      by_cases hEempty : edgeSet = ∅
      · refine ⟨min (ex (p.head hne_p) - flowNetOut f (p.head hne_p)) (rem w + flowNetOut f w),
          lt_min hhd_ex hlst_rem, min_le_left _ _, min_le_right _ _, ?_⟩
        intro e he; rw [hEempty] at he; exact absurd he (Finset.notMem_empty e)
      · have hEne : edgeSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEempty
        let minEdge : ℝ := edgeSet.inf' hEne fun e => cap e.1 e.2 - f e.1 e.2
        have hminEdge_pos : 0 < minEdge := by
          rw [Finset.lt_inf'_iff]
          exact hpos_all
        let δ := min (min (ex (p.head hne_p) - flowNetOut f (p.head hne_p)) (rem w + flowNetOut f w))
          minEdge
        refine ⟨δ, lt_min (lt_min hhd_ex hlst_rem) hminEdge_pos,
          le_trans (min_le_left _ _) (min_le_left _ _),
          le_trans (min_le_left _ _) (min_le_right _ _), ?_⟩
        intro e he
        exact le_trans (min_le_right _ _) (Finset.inf'_le _ he)
    obtain ⟨δ, hδpos, hδhd, hδlst, hδedge⟩ := hexists_δ
    have hhd_ne_w : p.head hne_p ≠ w := by
      intro heq
      have hex_w : 0 < ex w := heq ▸ hsrc_hd.1
      rcases hdisj w with h0 | h0 <;> linarith
    let f' : V → V → ℝ := fun u v => f u v + pathAug p δ u v
    have hnet_f' : ∀ x : V, flowNetOut f' x =
        flowNetOut f x + (if x = p.head hne_p then δ else 0) - (if x = w then δ else 0) := by
      intro x
      have hadd : flowNetOut f' x = flowNetOut f x + flowNetOut (pathAug p δ) x := by
        unfold flowNetOut f'
        exact Finset.sum_add_distrib
      rw [hadd, flowNetOut_pathAug hne_p hnd δ x, hlast]
      ring
    have hf'_feas : IsFeasibleRouting cap ex rem f' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v
        dsimp only [f']
        rw [hfS.anti u v, pathAug_anti hnd δ u v]
        ring
      · intro u v
        dsimp only [f', pathAug]
        by_cases h1 : isPathEdge p u v
        · simp only [h1, ↓reduceIte]
          have he : (u, v) ∈ edgeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          linarith [hδedge (u, v) he]
        · by_cases h2 : isPathEdge p v u
          · simp only [h1, h2, ↓reduceIte]
            linarith [hfS.cap_le u v]
          · simp only [h1, h2, ↓reduceIte, add_zero]
            exact hfS.cap_le u v
      · intro x
        rw [hnet_f' x]
        by_cases hxhd : x = p.head hne_p
        · subst x
          simp only [↓reduceIte, hhd_ne_w]
          linarith
        · by_cases hxw : x = w
          · subst x
            simp only [↓reduceIte, hxhd]
            linarith [hfS.out_le_ex w]
          · simp only [hxhd, hxw, ↓reduceIte, add_zero, sub_zero]
            exact hfS.out_le_ex x
      · intro x
        rw [hnet_f' x]
        by_cases hxhd : x = p.head hne_p
        · subst x
          simp only [↓reduceIte, hhd_ne_w]
          linarith [hfS.in_le_rem (p.head hne_p)]
        · by_cases hxw : x = w
          · subst x
            simp only [↓reduceIte, hxhd]
            linarith
          · simp only [hxhd, hxw, ↓reduceIte, add_zero, sub_zero]
            exact hfS.in_le_rem x
    have hex_w0 : ¬(0 < ex w) := by
      rcases hdisj w with h0 | h0 <;> linarith
    have hval_gt : routedValue ex f < routedValue ex f' := by
      have hdiff : routedValue ex f' - routedValue ex f = δ := by
        unfold routedValue
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single (p.head hne_p)]
        · simp only [hsrc_hd.1, ↓reduceIte, hnet_f', hhd_ne_w]
          ring
        · intro x _ hne_hd
          by_cases hxex : 0 < ex x
          · have hxw : x ≠ w := fun h => hex_w0 (h ▸ hxex)
            simp only [hxex, ↓reduceIte, hnet_f', hne_hd, hxw]
            ring
          · simp [hxex]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      linarith
    have hle_max : routedValue ex f' ≤ routedValue ex f := hfmax hf'_feas
    linarith
  · intro u huQ v hvQ
    have hle := hfS.cap_le u v
    by_contra hne
    have hlt : f u v < cap u v := lt_of_le_of_ne hle hne
    exact hvQ ((hmemQ v).mpr (ResReach.step ((hmemQ u).mp huQ) hlt))

end ResidualMaxFlowMinCut

/-! ## Section 2: Saranurak–Wang (`SW '19`) online expander pruning -/

section OnlineExpanderPruning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single undirected edge flow graph of weight `w ≥ 0` between distinct vertices `a ≠ b`. -/
def singleEdgeGraph (a b : V) (w : ℝ) (hw : 0 ≤ w) (hab : a ≠ b) : FlowGraph V where
  w := fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then w else 0
  w_symm := fun u v => by
    by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
    · have h' : (v = a ∧ u = b) ∨ (v = b ∧ u = a) := by tauto
      simp [h, h']
    · have h' : ¬((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by tauto
      simp [h, h']
  w_nonneg := fun u v => by split_ifs <;> linarith
  w_self := fun u => by
    have h : ¬((u = a ∧ u = b) ∨ (u = b ∧ u = a)) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact hab h
      · exact hab h.symm
    simp [h]

/-- Degree of vertex `x` in `singleEdgeGraph a b w`. -/
theorem singleEdgeGraph_deg (a b : V) (w : ℝ) (hw : 0 ≤ w) (hab : a ≠ b) (x : V) :
    (singleEdgeGraph a b w hw hab).deg x = if x = a ∨ x = b then w else 0 := by
  unfold FlowGraph.deg singleEdgeGraph
  by_cases hxa : x = a
  · subst x
    simp only [true_or, ↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp
    · intro v _ hvb
      split_ifs with h
      · exfalso
        rcases h with ⟨_, hv⟩ | ⟨ha, _⟩
        · exact hvb hv
        · exact hab ha
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ b) hnot
  · by_cases hxb : x = b
    · subst x
      simp only [or_true, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro v _ hva
        split_ifs with h
        · exfalso
          rcases h with ⟨hb, _⟩ | ⟨_, hv⟩
          · exact hab hb.symm
          · exact hva hv
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ a) hnot
    · simp only [hxa, hxb, false_and, or_self, ↓reduceIte, Finset.sum_const_zero]

/-- Total volume of `singleEdgeGraph a b w` equals `2 * w`. -/
theorem singleEdgeGraph_totalVol (a b : V) (w : ℝ) (hw : 0 ≤ w) (hab : a ≠ b) :
    (singleEdgeGraph a b w hw hab).totalVol = 2 * w := by
  unfold FlowGraph.totalVol FlowGraph.vol
  simp_rw [singleEdgeGraph_deg]
  have hsplit : (∑ x : V, if x = a ∨ x = b then w else 0) =
      (∑ x ∈ ({a, b} : Finset V), w) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp
  rw [hsplit, Finset.sum_pair hab]
  ring

/-- **Saranurak–Wang (`SW '19`) Online Pruning State** for a host graph `G`, target conductance
`φ > 0`, and cumulative deleted-edge graph `D ≤ G` (surviving graph `G_t = G.subGraph D hD`). -/
structure PruningState (G : FlowGraph V) (φ : ℝ) (D : FlowGraph V) where
  -- Deleted edge weights are dominated by `G`.
  hD : ∀ u v, D.w u v ≤ G.w u v
  -- Pruned vertex set `P_t ⊆ V`.
  P : Finset V
  -- Antisymmetric flow supported on `G_t[V \ P_t]`.
  f : V → V → ℝ
  -- Active nonnegative source supply on `V \ P_t`.
  s : V → ℝ
  -- Flow antisymmetry.
  f_anti : ∀ u v, f u v = -f v u
  -- Flow vanishes outside `V \ P_t`.
  f_zero_pruned : ∀ u v, u ∈ P ∨ v ∈ P → f u v = 0
  -- Edge capacity `2 / φ` on surviving edges inside `V \ P_t`.
  f_cap : ∀ u v, u ∈ Pᶜ → v ∈ Pᶜ → |f u v| ≤ (2 / φ) * (G.subGraph D hD).w u v
  -- Nonnegativity of active supply.
  s_nonneg : ∀ v, 0 ≤ s v
  -- Active supply is zero on already pruned vertices.
  s_zero_pruned : ∀ v, v ∈ P → s v = 0
  -- Supply coverage: every surviving vertex `v ∈ Pᶜ` receives at least `(2 / φ)` per edge
  -- incident from `P_t` or deleted in `D`.
  s_cover : ∀ v ∈ Pᶜ,
    (2 / φ) * ((∑ u ∈ P, (G.subGraph D hD).w u v) + D.deg v) ≤ s v
  -- Nonnegative absorption at every surviving vertex.
  abs_nonneg : ∀ v ∈ Pᶜ, 0 ≤ s v + ∑ u ∈ Pᶜ, f u v
  -- Sink capacity `deg_G(v)` at every surviving vertex.
  abs_le_deg : ∀ v ∈ Pᶜ, s v + ∑ u ∈ Pᶜ, f u v ≤ G.deg v
  -- Global mass invariant: `vol_G(P) + ∑_{v ∈ Pᶜ} s v ≤ (2 / φ) * vol_D(V)`.
  budget : G.vol P + ∑ v ∈ Pᶜ, s v ≤ (2 / φ) * D.totalVol

namespace PruningState

/-- Initial pruning state with zero deletions and empty pruned set `P_0 = ∅`. -/
def init (G : FlowGraph V) {φ : ℝ} (hφ : 0 < φ) : PruningState G φ (FlowGraph.empty V) where
  hD := fun u v => G.w_nonneg u v
  P := ∅
  f := fun _ _ => 0
  s := fun _ => 0
  f_anti := fun _ _ => by simp
  f_zero_pruned := fun _ _ _ => rfl
  f_cap := fun u v _ _ => by
    simp only [abs_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hφ))
      (by simp [FlowGraph.subGraph, FlowGraph.empty, G.w_nonneg])
  s_nonneg := fun _ => le_rfl
  s_zero_pruned := fun _ _ => rfl
  s_cover := fun _ _ => by simp [FlowGraph.deg, FlowGraph.empty]
  abs_nonneg := fun _ _ => by simp
  abs_le_deg := fun v _ => by simpa using G.deg_nonneg v
  budget := by simp [FlowGraph.totalVol, FlowGraph.vol, FlowGraph.deg, FlowGraph.empty]

/-- **Pruned Volume Bound (`vol_G(P_t) ≤ 4 t / φ ≤ 8 t / φ`):**
Since `D.totalVol = 2 t` for `t` deleted edges, the pruning invariant immediately yields
`G.vol st.P ≤ (2 / φ) * D.totalVol` (and hence `≤ (4 / φ) * D.totalVol = 8 t / φ`). -/
theorem vol_le {G D : FlowGraph V} {φ : ℝ} (hφ : 0 < φ) (st : PruningState G φ D) :
    G.vol st.P ≤ (2 / φ) * D.totalVol ∧ G.vol st.P ≤ (4 / φ) * D.totalVol := by
  have hs : 0 ≤ ∑ v ∈ st.Pᶜ, st.s v := Finset.sum_nonneg fun v _ => st.s_nonneg v
  have h1 : G.vol st.P ≤ (2 / φ) * D.totalVol := by linarith [st.budget]
  have h2 : (2 / φ) * D.totalVol ≤ (4 / φ) * D.totalVol := by
    have hcoeff : 2 / φ ≤ 4 / φ := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hφ)
    exact mul_le_mul_of_nonneg_right hcoeff D.totalVol_nonneg
  exact ⟨h1, le_trans h1 h2⟩

/-- **Pruned Cut Boundary Bound (`|E_G(P_t, V \ P_t)| ≤ 2 t ≤ 4 t`):**
Both the surviving boundary `(G \ D).boundary st.P` and the original boundary `G.boundary st.P`
are bounded above by `D.totalVol` (`= 2 t`), and hence by `2 * D.totalVol` (`= 4 t`). -/
theorem boundary_le {G D : FlowGraph V} {φ : ℝ} (hφ : 0 < φ) (st : PruningState G φ D) :
    (G.subGraph D st.hD).boundary st.P ≤ D.totalVol ∧
    G.boundary st.P ≤ D.totalVol ∧
    G.boundary st.P ≤ 2 * D.totalVol := by
  have hsum_cov : (2 / φ) * ((G.subGraph D st.hD).boundary st.P + D.vol st.Pᶜ) ≤
      ∑ v ∈ st.Pᶜ, st.s v := by
    have h1 : ∑ v ∈ st.Pᶜ, (2 / φ) * ((∑ u ∈ st.P, (G.subGraph D st.hD).w u v) + D.deg v) ≤
        ∑ v ∈ st.Pᶜ, st.s v := Finset.sum_le_sum fun v hv => st.s_cover v hv
    have h2 : ∑ v ∈ st.Pᶜ, (2 / φ) * ((∑ u ∈ st.P, (G.subGraph D st.hD).w u v) + D.deg v) =
        (2 / φ) * ((G.subGraph D st.hD).boundary st.P + D.vol st.Pᶜ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      unfold FlowGraph.boundary FlowGraph.cut FlowGraph.vol
      rw [Finset.sum_comm]
    linarith
  have hsum_le : ∑ v ∈ st.Pᶜ, st.s v ≤ (2 / φ) * D.totalVol := by
    linarith [st.budget, G.vol_nonneg st.P]
  have h2φ : 0 < 2 / φ := div_pos (by norm_num) hφ
  have hcomb : (G.subGraph D st.hD).boundary st.P + D.vol st.Pᶜ ≤ D.totalVol :=
    le_of_mul_le_mul_left (le_trans hsum_cov hsum_le) h2φ
  have hsurv : (G.subGraph D st.hD).boundary st.P ≤ D.totalVol := by
    linarith [D.vol_nonneg st.Pᶜ]
  have hGsplit : G.boundary st.P = (G.subGraph D st.hD).boundary st.P + D.boundary st.P := by
    unfold FlowGraph.boundary FlowGraph.cut FlowGraph.subGraph
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hDcut : D.boundary st.P ≤ D.vol st.Pᶜ := by
    rw [← D.boundary_compl st.P]
    exact D.boundary_le_vol st.Pᶜ
  have hG : G.boundary st.P ≤ D.totalVol := by linarith
  exact ⟨hsurv, hG, by linarith [D.totalVol_nonneg]⟩

/-- **Saranurak–Wang Surviving Conductance Theorem (`Φ(G_t[V \ P_t]) ≥ φ / 6`):**
If `G` is a `φ`-expander (`0 < φ ≤ 1`) and the deletion weight satisfies `D.totalVol ≤ φ * G.totalVol / 10`
(equivalently `t ≤ φ m / 10` for `t` deleted edges), then the surviving induced subgraph
`(G \ D)[V \ P_t]` is a `(7 / 36) * φ`-expander and in particular a `(φ / 6)`-expander. -/
theorem surviving_expander {G D : FlowGraph V} {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hexp : G.IsPhiExpander φ)
    (hbudget : D.totalVol ≤ φ * G.totalVol / 10) (st : PruningState G φ D) :
    (G.subGraph D st.hD).IsInducedPhiExpander st.Pᶜ ((7 / 36 : ℝ) * φ) ∧
    (G.subGraph D st.hD).IsInducedPhiExpander st.Pᶜ (φ / 6) := by
  let Gt := G.subGraph D st.hD
  have h736 : Gt.IsInducedPhiExpander st.Pᶜ ((7 / 36 : ℝ) * φ) := by
    refine ⟨by positivity, fun S hSPc => ?_⟩
    -- WLOG assume `(Gt.induced st.Pᶜ).vol S ≤ (Gt.induced st.Pᶜ).vol (st.Pᶜ \ S)` by symmetry.
    suffices hhalf : ∀ T : Finset V, T ⊆ st.Pᶜ →
        (Gt.induced st.Pᶜ).vol T ≤ (Gt.induced st.Pᶜ).vol (st.Pᶜ \ T) →
        ((7 / 36 : ℝ) * φ) * (Gt.induced st.Pᶜ).vol T ≤ Gt.cut T (st.Pᶜ \ T) by
      by_cases hle : (Gt.induced st.Pᶜ).vol S ≤ (Gt.induced st.Pᶜ).vol (st.Pᶜ \ S)
      · rw [min_eq_left hle]
        exact hhalf S hSPc hle
      · push Not at hle
        rw [min_eq_right (le_of_lt hle), Gt.cut_symm S (st.Pᶜ \ S)]
        have hsd : st.Pᶜ \ (st.Pᶜ \ S) = S := Finset.sdiff_sdiff_eq_self hSPc
        have h1 := hhalf (st.Pᶜ \ S) Finset.sdiff_subset (by rw [hsd]; exact le_of_lt hle)
        rwa [hsd] at h1
    intro T hTPc hvolTR
    let R := st.Pᶜ \ T
    have hTR_disj : Disjoint T R := Finset.disjoint_sdiff
    have hTR_union : T ∪ R = st.Pᶜ := Finset.union_sdiff_of_subset hTPc
    -- Step 1: Sum `abs_le_deg` over `v ∈ T` to bound `∑_{v ∈ T} s v`.
    have hsum_deg : (∑ v ∈ T, st.s v) + ∑ v ∈ T, ∑ u ∈ st.Pᶜ, st.f u v ≤ G.vol T := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v hv => st.abs_le_deg v (hTPc hv)
    have hf_split : ∑ v ∈ T, ∑ u ∈ st.Pᶜ, st.f u v = ∑ v ∈ T, ∑ u ∈ R, st.f u v := by
      have h1 : ∀ v ∈ T, ∑ u ∈ st.Pᶜ, st.f u v = (∑ u ∈ T, st.f u v) + ∑ u ∈ R, st.f u v := by
        intro v _
        rw [← hTR_union, Finset.sum_union hTR_disj]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have hTT : ∑ v ∈ T, ∑ u ∈ T, st.f u v = 0 := by
        have hneg : ∑ v ∈ T, ∑ u ∈ T, st.f u v = -(∑ v ∈ T, ∑ u ∈ T, st.f u v) := by
          calc ∑ v ∈ T, ∑ u ∈ T, st.f u v
              = ∑ u ∈ T, ∑ v ∈ T, st.f u v := Finset.sum_comm
            _ = ∑ u ∈ T, ∑ v ∈ T, (-st.f v u) :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => st.f_anti u v
            _ = -(∑ u ∈ T, ∑ v ∈ T, st.f v u) := by simp [Finset.sum_neg_distrib]
        linarith
      linarith
    have hf_lb : -(2 / φ) * Gt.cut T R ≤ ∑ v ∈ T, ∑ u ∈ R, st.f u v := by
      have hpt : ∀ v ∈ T, ∀ u ∈ R, -(2 / φ) * Gt.w v u ≤ st.f u v := by
        intro v hv u hu
        have huPc : u ∈ st.Pᶜ := (Finset.mem_sdiff.mp hu).1
        have hcap := st.f_cap u v huPc (hTPc hv)
        have h1 : -((2 / φ) * Gt.w u v) ≤ st.f u v := (abs_le.mp hcap).1
        rw [Gt.w_symm u v] at h1
        linarith
      have hsum := Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun u hu => hpt v hv u hu
      have hlhs : ∑ v ∈ T, ∑ u ∈ R, -(2 / φ) * Gt.w v u = -(2 / φ) * Gt.cut T R := by
        unfold FlowGraph.cut
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      linarith
    -- Step 2: Sum `s_cover` over `v ∈ T`.
    have hcov_T : (2 / φ) * (Gt.cut st.P T + D.vol T) ≤ ∑ v ∈ T, st.s v := by
      have h1 : ∑ v ∈ T, (2 / φ) * ((∑ u ∈ st.P, Gt.w u v) + D.deg v) ≤ ∑ v ∈ T, st.s v :=
        Finset.sum_le_sum fun v hv => st.s_cover v (hTPc hv)
      have h2 : ∑ v ∈ T, (2 / φ) * ((∑ u ∈ st.P, Gt.w u v) + D.deg v) =
          (2 / φ) * (Gt.cut st.P T + D.vol T) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        unfold FlowGraph.cut FlowGraph.vol
        rw [Finset.sum_comm]
      linarith
    -- Step 3: Relate `G.boundary T` to `Gt.cut T R + Gt.cut st.P T + D.vol T`.
    have hTcompl : Tᶜ = R ∪ st.P := by
      ext x
      simp only [R, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hxT
        by_cases hxP : x ∈ st.P
        · exact Or.inr hxP
        · exact Or.inl ⟨hxP, hxT⟩
      · rintro (⟨_, hxT⟩ | hxP)
        · exact hxT
        · exact fun h => (Finset.mem_compl.mp (hTPc h)) hxP
    have hRP_disj : Disjoint R st.P :=
      Finset.disjoint_left.mpr fun x hxR hxP =>
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1) hxP
    have hGbd : G.boundary T ≤ Gt.cut T R + Gt.cut st.P T + D.vol T := by
      have hsplit : G.boundary T = Gt.boundary T + D.boundary T := by
        unfold FlowGraph.boundary FlowGraph.cut Gt FlowGraph.subGraph
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      have hGtbd : Gt.boundary T = Gt.cut T R + Gt.cut st.P T := by
        unfold FlowGraph.boundary
        rw [hTcompl, Gt.cut_union_right hRP_disj, Gt.cut_symm T st.P]
      linarith [D.boundary_le_vol T]
    -- Master flow-conservation inequality: `(2 / φ) * G.boundary T ≤ G.vol T + (4 / φ) * Gt.cut T R`.
    have hmaster : (2 / φ) * G.boundary T ≤ G.vol T + (4 / φ) * Gt.cut T R := by
      have h2φ : 0 ≤ 2 / φ := div_nonneg (by norm_num) (le_of_lt hφ0)
      have h1 := mul_le_mul_of_nonneg_left hGbd h2φ
      rw [mul_add, mul_add] at h1
      rw [mul_add] at hcov_T
      have h4 : (2 / φ) * Gt.cut T R + (2 / φ) * Gt.cut T R = (4 / φ) * Gt.cut T R := by ring
      linarith
    have hφne : φ ≠ 0 := ne_of_gt hφ0
    -- Case split on `G.vol T ≤ G.vol Tᶜ` vs `G.vol Tᶜ < G.vol T`.
    have hGt_vol_le : (Gt.induced st.Pᶜ).vol T ≤ G.vol T := by
      have h1 : (Gt.induced st.Pᶜ).vol T ≤ Gt.vol T := Gt.induced_vol_le st.Pᶜ T
      have h2 : Gt.vol T ≤ G.vol T :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
          change G.w u v - D.w u v ≤ G.w u v
          linarith [D.w_nonneg u v]
      exact le_trans h1 h2
    by_cases hsmall : G.vol T ≤ G.vol Tᶜ
    · have hexpT : φ * G.vol T ≤ G.boundary T := by
        have h := hexp.2 T
        rwa [min_eq_left hsmall] at h
      have h2vol : 2 * G.vol T ≤ (2 / φ) * G.boundary T := by
        have h := mul_le_mul_of_nonneg_left hexpT (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hφ0))
        have hsimp : (2 / φ) * (φ * G.vol T) = 2 * G.vol T := by field_simp [hφne]
        linarith
      have hcut_ge : (φ / 4) * G.vol T ≤ Gt.cut T R := by
        have hmul : G.vol T ≤ (4 / φ) * Gt.cut T R := by linarith
        have h := mul_le_mul_of_nonneg_left hmul (div_nonneg (le_of_lt hφ0) (by norm_num : (0 : ℝ) ≤ 4))
        have hsimp : (φ / 4) * ((4 / φ) * Gt.cut T R) = Gt.cut T R := by field_simp [hφne]
        linarith
      have hcoeff : (7 / 36 : ℝ) * φ ≤ φ / 4 := by linarith
      calc ((7 / 36 : ℝ) * φ) * (Gt.induced st.Pᶜ).vol T
          ≤ ((7 / 36 : ℝ) * φ) * G.vol T :=
            mul_le_mul_of_nonneg_left hGt_vol_le (by positivity)
        _ ≤ (φ / 4) * G.vol T :=
            mul_le_mul_of_nonneg_right hcoeff (G.vol_nonneg T)
        _ ≤ Gt.cut T R := hcut_ge
    · push Not at hsmall
      have hexpT : φ * G.vol Tᶜ ≤ G.boundary T := by
        have h := hexp.2 T
        rwa [min_eq_right (le_of_lt hsmall)] at h
      have h2vol : 2 * G.vol Tᶜ ≤ (2 / φ) * G.boundary T := by
        have h := mul_le_mul_of_nonneg_left hexpT (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hφ0))
        have hsimp : (2 / φ) * (φ * G.vol Tᶜ) = 2 * G.vol Tᶜ := by field_simp [hφne]
        linarith
      -- Relate `G.vol T` to `G.vol Tᶜ + D.totalVol`:
      -- `G.vol T = (Gt.induced Pᶜ).vol T + Gt.cut T P + D.vol T ≤ G.vol R + G.vol P + D.totalVol`.
      have hvol_decomp : G.vol T = (Gt.induced st.Pᶜ).vol T + Gt.cut T st.P + D.vol T := by
        have hGD : G.vol T = Gt.vol T + D.vol T := by
          unfold FlowGraph.vol FlowGraph.deg Gt FlowGraph.subGraph
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
        have hGtind := Gt.vol_eq_induced_add_cut hTPc
        rw [compl_compl] at hGtind
        linarith
      have hR_le_G : (Gt.induced st.Pᶜ).vol R ≤ G.vol R := by
        have h1 := Gt.induced_vol_le st.Pᶜ R
        have h2 : Gt.vol R ≤ G.vol R :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            change G.w u v - D.w u v ≤ G.w u v
            linarith [D.w_nonneg u v]
        exact le_trans h1 h2
      have hcutP_le : Gt.cut T st.P ≤ G.vol st.P := by
        have h1 : Gt.cut T st.P ≤ G.cut T st.P :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            change G.w u v - D.w u v ≤ G.w u v
            linarith [D.w_nonneg u v]
        exact le_trans h1 (G.cut_le_vol_right T st.P)
      have hDvol_le : D.vol T ≤ D.totalVol := D.vol_mono (Finset.subset_univ T)
      have hTc_sum : G.vol Tᶜ = G.vol R + G.vol st.P := by
        rw [hTcompl, G.vol_union_disjoint hRP_disj]
      have hvol_gap : G.vol T ≤ G.vol Tᶜ + D.totalVol := by linarith
      have htot := G.vol_compl_add T
      have hD10 : D.totalVol ≤ G.totalVol / 10 := by
        have h1 : φ * G.totalVol ≤ G.totalVol := by nlinarith [G.totalVol_nonneg]
        linarith
      have hTc_lb : (9 / 20 : ℝ) * G.totalVol ≤ G.vol Tᶜ := by linarith
      have hD_vs_Tc : D.totalVol ≤ (2 / 9 : ℝ) * G.vol Tᶜ := by linarith
      have hind_le_Tc : (Gt.induced st.Pᶜ).vol T ≤ G.vol Tᶜ := by
        linarith [G.vol_nonneg st.P]
      have hcut_lb : (7 / 9 : ℝ) * (Gt.induced st.Pᶜ).vol T ≤ (4 / φ) * Gt.cut T R := by
        have h1 : (7 / 9 : ℝ) * G.vol Tᶜ ≤ 2 * G.vol Tᶜ - G.vol T := by linarith
        have h2 : (7 / 9 : ℝ) * (Gt.induced st.Pᶜ).vol T ≤ (7 / 9 : ℝ) * G.vol Tᶜ := by linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcut_lb (div_nonneg (le_of_lt hφ0) (by norm_num : (0 : ℝ) ≤ 4))
      have hsimp : (φ / 4) * ((4 / φ) * Gt.cut T R) = Gt.cut T R := by field_simp [hφne]
      linarith
  refine ⟨h736, ⟨by positivity, fun S hS => ?_⟩⟩
  have h1 := h736.2 S hS
  have hmin_nn : 0 ≤ min ((Gt.induced st.Pᶜ).vol S) ((Gt.induced st.Pᶜ).vol (st.Pᶜ \ S)) :=
    le_min ((Gt.induced st.Pᶜ).vol_nonneg _) ((Gt.induced st.Pᶜ).vol_nonneg _)
  have hcoeff : φ / 6 ≤ (7 / 36 : ℝ) * φ := by linarith
  exact le_trans (mul_le_mul_of_nonneg_right hcoeff hmin_nn) h1

/-- **Monotone Single-Edge Deletion Update (`SW '19` Online Step):**
Given a valid pruning state `st : PruningState G φ D` (`0 < φ`) and a new deleted edge `(a, b)`
of weight `Δw ≥ 0` (`a ≠ b`, `D' = D + singleEdgeGraph a b Δw ≤ G`), there exists a new valid
pruning state `st' : PruningState G φ D'` whose pruned set is monotone: `st.P ⊆ st'.P`. -/
theorem deleteEdge {G D : FlowGraph V} {φ : ℝ} (hφ : 0 < φ) (st : PruningState G φ D)
    (a b : V) (Δw : ℝ) (hΔw : 0 ≤ Δw) (hab : a ≠ b)
    (hD' : ∀ u v, (D.add (singleEdgeGraph a b Δw hΔw hab)).w u v ≤ G.w u v) :
    ∃ st' : PruningState G φ (D.add (singleEdgeGraph a b Δw hΔw hab)), st.P ⊆ st'.P := by
  let E := singleEdgeGraph a b Δw hΔw hab
  let D' := D.add E
  let Gt := G.subGraph D st.hD
  let Gt' := G.subGraph D' hD'
  have hGt'_eq : ∀ u v, Gt'.w u v = Gt.w u v - E.w u v := fun u v => by
    change G.w u v - (D.w u v + E.w u v) = (G.w u v - D.w u v) - E.w u v
    ring
  have hD'_tot : D'.totalVol = D.totalVol + 2 * Δw := by
    unfold FlowGraph.totalVol FlowGraph.vol
    have hdeg : ∀ u, D'.deg u = D.deg u + E.deg u := fun u => D.deg_add E u
    simp_rw [hdeg, Finset.sum_add_distrib]
    change D.totalVol + E.totalVol = D.totalVol + 2 * Δw
    rw [singleEdgeGraph_totalVol]
  have h2φ : 0 < 2 / φ := div_pos (by norm_num) hφ
  by_cases hboth : a ∈ st.Pᶜ ∧ b ∈ st.Pᶜ
  · -- Case 3: both endpoints `a, b ∈ V \ P`. Clamp flow on `(a, b)` and run residual max-flow/min-cut.
    let capAB : ℝ := (2 / φ) * Gt'.w a b
    have hcapAB_nn : 0 ≤ capAB := mul_nonneg (le_of_lt h2φ) (Gt'.w_nonneg a b)
    let fab_new : ℝ := max (-capAB) (min capAB (st.f a b))
    have hfab_bd : |fab_new| ≤ capAB := by
      rw [abs_le]
      refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hfab_diff : |st.f a b - fab_new| ≤ (2 / φ) * Δw := by
      have hold : |st.f a b| ≤ (2 / φ) * Gt.w a b := st.f_cap a b hboth.1 hboth.2
      have hEab : E.w a b = Δw := by simp [E, singleEdgeGraph]
      have hGt_ab : Gt.w a b = Gt'.w a b + Δw := by linarith [hGt'_eq a b]
      have hold' : |st.f a b| ≤ capAB + (2 / φ) * Δw := by
        dsimp only [capAB]; rw [hGt_ab] at hold; linarith
      have ⟨hl, hu⟩ := abs_le.mp hold'
      rw [abs_le]
      by_cases hhi : capAB ≤ st.f a b
      · have heq : fab_new = capAB := by
          dsimp only [fab_new]
          rw [min_eq_left hhi, max_eq_right (by linarith)]
        rw [heq]; constructor <;> linarith
      · push Not at hhi
        by_cases hlo : st.f a b ≤ -capAB
        · have heq : fab_new = -capAB := by
            dsimp only [fab_new]
            rw [min_eq_right (le_of_lt hhi), max_eq_left hlo]
          rw [heq]; constructor <;> linarith
        · push Not at hlo
          have heq : fab_new = st.f a b := by
            dsimp only [fab_new]
            rw [min_eq_right (le_of_lt hhi), max_eq_right (le_of_lt hlo)]
          rw [heq, sub_self]
          constructor <;> nlinarith
    let f0 : V → V → ℝ := fun u v =>
      if u = a ∧ v = b then fab_new else if u = b ∧ v = a then -fab_new else st.f u v
    have hf0_anti : ∀ u v, f0 u v = -f0 v u := by
      intro u v
      dsimp only [f0]
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨hu, hv⟩
        subst u; subst v
        have h2 : ¬(b = a ∧ a = b) := fun ⟨h, _⟩ => hab h.symm
        simp [h2]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨hu, hv⟩
          subst u; subst v
          simp [hab.symm]
        · have h3 : ¬(v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
          have h4 : ¬(v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
          simp [h1, h2, h3, h4, st.f_anti u v]
    have hf0_zero : ∀ u v, u ∈ st.P ∨ v ∈ st.P → f0 u v = 0 := by
      intro u v huv
      dsimp only [f0]
      have h1 : ¬(u = a ∧ v = b) := by
        rintro ⟨hu, hv⟩
        subst u; subst v
        rcases huv with haP | hbP
        · exact (Finset.mem_compl.mp hboth.1) haP
        · exact (Finset.mem_compl.mp hboth.2) hbP
      have h2 : ¬(u = b ∧ v = a) := by
        rintro ⟨hu, hv⟩
        subst u; subst v
        rcases huv with hbP | haP
        · exact (Finset.mem_compl.mp hboth.2) hbP
        · exact (Finset.mem_compl.mp hboth.1) haP
      simp [h1, h2, st.f_zero_pruned u v huv]
    have hf0_cap : ∀ u v, u ∈ st.Pᶜ → v ∈ st.Pᶜ → |f0 u v| ≤ (2 / φ) * Gt'.w u v := by
      intro u v hu hv
      dsimp only [f0]
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨hu', hv'⟩
        subst u; subst v
        simp [hfab_bd, capAB]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨hu', hv'⟩
          subst u; subst v
          simp only [hab.symm, false_and, ↓reduceIte, true_and, abs_neg]
          rw [Gt'.w_symm b a]
          exact hfab_bd
        · simp only [h1, h2, ↓reduceIte]
          have hE0 : E.w u v = 0 := by simp [E, singleEdgeGraph, h1, h2]
          have hweq : Gt'.w u v = Gt.w u v := by linarith [hGt'_eq u v]
          rw [hweq]
          exact st.f_cap u v hu hv
    -- Updated pre-augmentation supply `s0` on `st.Pᶜ`.
    let s0 : V → ℝ := fun v => if v ∈ st.Pᶜ then st.s v + (2 / φ) * E.deg v else 0
    have hs0_nn : ∀ v, 0 ≤ s0 v := by
      intro v; dsimp only [s0]; split_ifs
      · exact add_nonneg (st.s_nonneg v) (mul_nonneg (le_of_lt h2φ) (E.deg_nonneg v))
      · exact le_rfl
    have hs0_sum : ∑ v ∈ st.Pᶜ, s0 v = (∑ v ∈ st.Pᶜ, st.s v) + (2 / φ) * (2 * Δw) := by
      have h1 : ∀ v ∈ st.Pᶜ, s0 v = st.s v + (2 / φ) * E.deg v := fun v hv => by
        dsimp only [s0]; simp only [eq_true hv, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      have hEdegP : ∀ v ∈ st.P, E.deg v = 0 := by
        intro v hv
        rw [singleEdgeGraph_deg]
        have hva : v ≠ a := fun h => (Finset.mem_compl.mp hboth.1) (h ▸ hv)
        have hvb : v ≠ b := fun h => (Finset.mem_compl.mp hboth.2) (h ▸ hv)
        simp [hva, hvb]
      have htot := E.vol_compl_add st.P
      have hP0 : E.vol st.P = 0 := Finset.sum_eq_zero hEdegP
      change E.vol st.Pᶜ = 2 * Δw
      rw [singleEdgeGraph_totalVol] at htot
      linarith
    have hs0_cover : ∀ v ∈ st.Pᶜ,
        (2 / φ) * ((∑ u ∈ st.P, Gt'.w u v) + D'.deg v) ≤ s0 v := by
      intro v hv
      dsimp only [s0]
      simp only [eq_true hv, ↓reduceIte]
      have hE_P : ∀ u ∈ st.P, E.w u v = 0 := by
        intro u hu
        have hua : u ≠ a := fun h => (Finset.mem_compl.mp hboth.1) (h ▸ hu)
        have hub : u ≠ b := fun h => (Finset.mem_compl.mp hboth.2) (h ▸ hu)
        simp [E, singleEdgeGraph, hua, hub]
      have hsum_eq : ∑ u ∈ st.P, Gt'.w u v = ∑ u ∈ st.P, Gt.w u v :=
        Finset.sum_congr rfl fun u hu => by linarith [hGt'_eq u v, hE_P u hu]
      rw [hsum_eq, D.deg_add E v]
      linarith [st.s_cover v hv]
    let abs0 : V → ℝ := fun v => s0 v + ∑ u ∈ st.Pᶜ, f0 u v
    have habs0_nn : ∀ v ∈ st.Pᶜ, 0 ≤ abs0 v := by
      intro v hv
      dsimp only [abs0, s0]
      simp only [eq_true hv, ↓reduceIte]
      by_cases hva : v = a
      · subst v
        have hsum_diff : (∑ u ∈ st.Pᶜ, f0 u a) - (∑ u ∈ st.Pᶜ, st.f u a) =
            st.f a b - fab_new := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
          · dsimp only [f0]
            simp only [hab.symm, false_and, ↓reduceIte, true_and]
            rw [st.f_anti b a]; ring
          · intro u _ hub
            dsimp only [f0]
            split_ifs with h1 h2
            · exact absurd h1.2 hab
            · exact absurd h2.1 hub
            · ring
          · intro hnot; exact absurd hboth.2 hnot
        have hEa : E.deg a = Δw := by rw [singleEdgeGraph_deg]; simp
        have hlow : -((2 / φ) * Δw) ≤ st.f a b - fab_new := (abs_le.mp hfab_diff).1
        rw [hEa]
        linarith [st.abs_nonneg a hboth.1]
      · by_cases hvb : v = b
        · subst v
          have hsum_diff : (∑ u ∈ st.Pᶜ, f0 u b) - (∑ u ∈ st.Pᶜ, st.f u b) =
              fab_new - st.f a b := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
            · dsimp only [f0]; simp
            · intro u _ hua
              dsimp only [f0]
              split_ifs with h1 h2
              · exact absurd h1.1 hua
              · exact absurd h2.2 hab.symm
              · ring
            · intro hnot; exact absurd hboth.1 hnot
          have hEb : E.deg b = Δw := by rw [singleEdgeGraph_deg]; simp
          have hhi : st.f a b - fab_new ≤ (2 / φ) * Δw := (abs_le.mp hfab_diff).2
          rw [hEb]
          linarith [st.abs_nonneg b hboth.2]
        · have hsum_eq : ∑ u ∈ st.Pᶜ, f0 u v = ∑ u ∈ st.Pᶜ, st.f u v :=
            Finset.sum_congr rfl fun u _ => by simp [f0, hva, hvb]
          rw [hsum_eq]
          linarith [st.abs_nonneg v hv, mul_nonneg (le_of_lt h2φ) (E.deg_nonneg v)]
    -- Residual max-flow / min-cut network on `V` (active strictly inside `st.Pᶜ`).
    let cap : V → V → ℝ := fun u v =>
      if u ∈ st.Pᶜ ∧ v ∈ st.Pᶜ then (2 / φ) * Gt'.w u v - f0 u v else 0
    let ex : V → ℝ := fun v => if v ∈ st.Pᶜ then max 0 (abs0 v - G.deg v) else 0
    let rem : V → ℝ := fun v => if v ∈ st.Pᶜ then max 0 (G.deg v - abs0 v) else 0
    have hcap_nn : ∀ u v, 0 ≤ cap u v := by
      intro u v; dsimp only [cap]; split_ifs with h
      · linarith [(abs_le.mp (hf0_cap u v h.1 h.2)).2]
      · exact le_rfl
    have hex_nn : ∀ v, 0 ≤ ex v := fun v => by dsimp only [ex]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
    have hrem_nn : ∀ v, 0 ≤ rem v := fun v => by dsimp only [rem]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
    have hdisj_er : ∀ v, ex v = 0 ∨ rem v = 0 := by
      intro v; dsimp only [ex, rem]
      by_cases hv : v ∈ st.Pᶜ
      · simp only [hv, ↓reduceIte]
        rcases le_total (abs0 v) (G.deg v) with hle | hge
        · left; exact max_eq_left (by linarith)
        · right; exact max_eq_left (by linarith)
      · left; simp [hv]
    obtain ⟨Δf, Q₀, hΔf_feas, hQ_out, hQ_in, hQ_sat⟩ :=
      exists_max_flow_min_cut cap ex rem hcap_nn hex_nn hrem_nn hdisj_er
    have hΔf_zero_P : ∀ u v, u ∈ st.P ∨ v ∈ st.P → Δf u v = 0 := by
      intro u v huv
      have h1 : cap u v = 0 := by
        dsimp only [cap]
        split_ifs with h
        · exfalso
          rcases huv with hP | hP
          · exact (Finset.mem_compl.mp h.1) hP
          · exact (Finset.mem_compl.mp h.2) hP
        · rfl
      have h2 : cap v u = 0 := by
        dsimp only [cap]
        split_ifs with h
        · exfalso
          rcases huv with hP | hP
          · exact (Finset.mem_compl.mp h.2) hP
          · exact (Finset.mem_compl.mp h.1) hP
        · rfl
      have hle1 : Δf u v ≤ 0 := h1 ▸ hΔf_feas.cap_le u v
      have hle2 : -Δf u v ≤ 0 := by rw [← hΔf_feas.anti v u]; exact h2 ▸ hΔf_feas.cap_le v u
      linarith
    let Q : Finset V := Q₀ ∩ st.Pᶜ
    let P' : Finset V := st.P ∪ Q
    have hQP_disj : Disjoint st.P Q :=
      Finset.disjoint_right.mpr fun v hvQ => Finset.mem_compl.mp (Finset.mem_inter.mp hvQ).2
    have hP'c_sub : P'ᶜ ⊆ st.Pᶜ := by
      intro v hv
      exact Finset.mem_compl.mpr fun hvP =>
        (Finset.mem_compl.mp hv) (Finset.mem_union_left Q hvP)
    have hPc_part : Q ∪ P'ᶜ = st.Pᶜ := by
      ext v
      simp only [Q, P', Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    have hQP'c_disj : Disjoint Q P'ᶜ :=
      Finset.disjoint_left.mpr fun v hvQ hvP'c =>
        (Finset.mem_compl.mp hvP'c) (Finset.mem_union_right st.P hvQ)
    let f1 : V → V → ℝ := fun u v => f0 u v + Δf u v
    have hf1_anti : ∀ u v, f1 u v = -f1 v u := fun u v => by
      dsimp only [f1]; rw [hf0_anti u v, hΔf_feas.anti u v]; ring
    have hf1_cap : ∀ u v, u ∈ st.Pᶜ → v ∈ st.Pᶜ → |f1 u v| ≤ (2 / φ) * Gt'.w u v := by
      intro u v hu hv
      rw [abs_le]
      have hup : f1 u v ≤ (2 / φ) * Gt'.w u v := by
        have h := hΔf_feas.cap_le u v
        simp only [cap, hu, hv, and_self, ↓reduceIte] at h
        dsimp only [f1]; linarith
      have hlo : -((2 / φ) * Gt'.w u v) ≤ f1 u v := by
        have h := hΔf_feas.cap_le v u
        simp only [cap, hu, hv, and_self, ↓reduceIte] at h
        have hvu : f1 v u ≤ (2 / φ) * Gt'.w v u := by dsimp only [f1]; linarith
        rw [Gt'.w_symm v u] at hvu
        linarith [hf1_anti u v]
      exact ⟨hlo, hup⟩
    -- Exact absorption formula after augmentation: `abs1 v = abs0 v - flowNetOut Δf v`.
    have hΔf_sum_Pc : ∀ v : V, ∑ u ∈ st.Pᶜ, Δf u v = -flowNetOut Δf v := by
      intro v
      have hP0 : ∑ u ∈ st.P, Δf u v = 0 :=
        Finset.sum_eq_zero fun u hu => hΔf_zero_P u v (Or.inl hu)
      have hall : (∑ u : V, Δf u v) = ∑ u ∈ st.Pᶜ, Δf u v := by
        have h := Finset.sum_add_sum_compl st.P (fun u => Δf u v)
        linarith
      rw [← hall]
      unfold flowNetOut
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => hΔf_feas.anti u v
    have habs1_eq : ∀ v ∈ st.Pᶜ, s0 v + ∑ u ∈ st.Pᶜ, f1 u v = abs0 v - flowNetOut Δf v := by
      intro v _
      dsimp only [abs0, f1]
      rw [Finset.sum_add_distrib, hΔf_sum_Pc v]
      ring
    have habs1_nn : ∀ v ∈ st.Pᶜ, 0 ≤ s0 v + ∑ u ∈ st.Pᶜ, f1 u v := by
      intro v hv
      rw [habs1_eq v hv]
      have hout := hΔf_feas.out_le_ex v
      simp only [ex, hv, ↓reduceIte] at hout
      rcases le_total (abs0 v) (G.deg v) with hle | hge
      · rw [max_eq_left (by linarith)] at hout
        linarith [habs0_nn v hv]
      · rw [max_eq_right (by linarith)] at hout
        linarith [G.deg_nonneg v]
    have habs1_le_P'c : ∀ v ∈ P'ᶜ, s0 v + ∑ u ∈ st.Pᶜ, f1 u v ≤ G.deg v := by
      intro v hv
      have hvPc : v ∈ st.Pᶜ := hP'c_sub hv
      have hvQ0 : v ∉ Q₀ := fun h =>
        (Finset.mem_compl.mp hv) (Finset.mem_union_right st.P (Finset.mem_inter.mpr ⟨h, hvPc⟩))
      rw [habs1_eq v hvPc]
      rcases le_total (abs0 v) (G.deg v) with hle | hge
      · have hin := hΔf_feas.in_le_rem v
        simp only [rem, hvPc, ↓reduceIte, max_eq_right (sub_nonneg.mpr hle)] at hin
        linarith
      · rcases eq_or_lt_of_le hge with heq | hlt
        · have hin := hΔf_feas.in_le_rem v
          simp only [rem, hvPc, ↓reduceIte, heq, sub_self, max_self] at hin
          linarith
        · have hex_pos : 0 < ex v := by
            simp only [ex, hvPc, ↓reduceIte, max_eq_right (le_of_lt (sub_pos.mpr hlt))]
            linarith
          have hout := hQ_out v hvQ0 hex_pos
          simp only [ex, hvPc, ↓reduceIte, max_eq_right (le_of_lt (sub_pos.mpr hlt))] at hout
          linarith
    have habs1_ge_Q : ∀ v ∈ Q, G.deg v ≤ s0 v + ∑ u ∈ st.Pᶜ, f1 u v := by
      intro v hv
      have ⟨hvQ0, hvPc⟩ := Finset.mem_inter.mp hv
      rw [habs1_eq v hvPc]
      rcases le_total (G.deg v) (abs0 v) with hle | hlt
      · have hout := hΔf_feas.out_le_ex v
        simp only [ex, hvPc, ↓reduceIte, max_eq_right (sub_nonneg.mpr hle)] at hout
        linarith
      · rcases eq_or_lt_of_le hlt with heq | hstrict
        · have hout := hΔf_feas.out_le_ex v
          simp only [ex, hvPc, ↓reduceIte, heq, sub_self, max_self] at hout
          linarith
        · have hrem_pos : 0 < rem v := by
            simp only [rem, hvPc, ↓reduceIte, max_eq_right (le_of_lt (sub_pos.mpr hstrict))]
            linarith
          have hin := hQ_in v hvQ0 hrem_pos
          simp only [rem, hvPc, ↓reduceIte, max_eq_right (le_of_lt (sub_pos.mpr hstrict))] at hin
          linarith
    have hf1_sat_Q : ∀ u ∈ Q, ∀ v ∈ P'ᶜ, f1 u v = (2 / φ) * Gt'.w u v := by
      intro u huQ v hvP'c
      have ⟨huQ0, huPc⟩ := Finset.mem_inter.mp huQ
      have hvPc : v ∈ st.Pᶜ := hP'c_sub hvP'c
      have hvQ0 : v ∉ Q₀ := fun h =>
        (Finset.mem_compl.mp hvP'c) (Finset.mem_union_right st.P (Finset.mem_inter.mpr ⟨h, hvPc⟩))
      have hsat := hQ_sat u huQ0 v hvQ0
      simp only [cap, huPc, hvPc, and_self, ↓reduceIte] at hsat
      dsimp only [f1]
      linarith
    -- Construct the updated `PruningState` on `P' = st.P ∪ Q`.
    let f' : V → V → ℝ := fun u v => if u ∈ P'ᶜ ∧ v ∈ P'ᶜ then f1 u v else 0
    let s' : V → ℝ := fun v => if v ∈ P'ᶜ then s0 v + ∑ u ∈ Q, f1 u v else 0
    refine ⟨{
      hD := hD'
      P := P'
      f := f'
      s := s'
      f_anti := fun u v => by
        dsimp only [f']
        by_cases hu : u ∈ P'ᶜ <;> by_cases hv : v ∈ P'ᶜ <;>
          simp [hu, hv, hf1_anti u v]
      f_zero_pruned := fun u v huv => by
        dsimp only [f']
        split_ifs with h
        · exfalso
          rcases huv with hP | hP
          · exact (Finset.mem_compl.mp h.1) hP
          · exact (Finset.mem_compl.mp h.2) hP
        · rfl
      f_cap := fun u v hu hv => by
        dsimp only [f']
        simp only [hu, hv, and_self, ↓reduceIte]
        exact hf1_cap u v (hP'c_sub hu) (hP'c_sub hv)
      s_nonneg := fun v => by
        dsimp only [s']
        split_ifs with hv
        · refine add_nonneg (hs0_nn v) (Finset.sum_nonneg fun u hu => ?_)
          rw [hf1_sat_Q u hu v hv]
          exact mul_nonneg (le_of_lt h2φ) (Gt'.w_nonneg u v)
        · exact le_rfl
      s_zero_pruned := fun v hv => by
        dsimp only [s']
        split_ifs with h
        · exact absurd hv (Finset.mem_compl.mp h)
        · rfl
      s_cover := fun v hv => by
        dsimp only [s']
        simp only [eq_true hv, ↓reduceIte]
        have hsat_sum : ∑ u ∈ Q, f1 u v = (2 / φ) * ∑ u ∈ Q, Gt'.w u v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u hu => hf1_sat_Q u hu v hv
        rw [hsat_sum, Finset.sum_union hQP_disj]
        have hcov0 := hs0_cover v (hP'c_sub hv)
        linarith
      abs_nonneg := fun v hv => by
        have heq : s' v + ∑ u ∈ P'ᶜ, f' u v = s0 v + ∑ u ∈ st.Pᶜ, f1 u v := by
          have hs'v : s' v = s0 v + ∑ u ∈ Q, f1 u v := by
            dsimp only [s']; simp only [eq_true hv, ↓reduceIte]
          have hf1_eq : ∑ u ∈ P'ᶜ, f' u v = ∑ u ∈ P'ᶜ, f1 u v :=
            Finset.sum_congr rfl fun u hu => by
              dsimp only [f']; simp only [eq_true (⟨hu, hv⟩ : u ∈ P'ᶜ ∧ v ∈ P'ᶜ), ↓reduceIte]
          rw [hs'v, hf1_eq, ← hPc_part, Finset.sum_union hQP'c_disj]
          ring
        rw [heq]
        exact habs1_nn v (hP'c_sub hv)
      abs_le_deg := fun v hv => by
        have heq : s' v + ∑ u ∈ P'ᶜ, f' u v = s0 v + ∑ u ∈ st.Pᶜ, f1 u v := by
          have hs'v : s' v = s0 v + ∑ u ∈ Q, f1 u v := by
            dsimp only [s']; simp only [eq_true hv, ↓reduceIte]
          have hf1_eq : ∑ u ∈ P'ᶜ, f' u v = ∑ u ∈ P'ᶜ, f1 u v :=
            Finset.sum_congr rfl fun u hu => by
              dsimp only [f']; simp only [eq_true (⟨hu, hv⟩ : u ∈ P'ᶜ ∧ v ∈ P'ᶜ), ↓reduceIte]
          rw [hs'v, hf1_eq, ← hPc_part, Finset.sum_union hQP'c_disj]
          ring
        rw [heq]
        exact habs1_le_P'c v hv
      budget := by
        -- Mass conservation on `Q`: `G.vol Q + ∑_{v ∈ P'ᶜ} ∑_{u ∈ Q} f1 u v ≤ ∑_{v ∈ Q} s0 v`.
        have hQsum : G.vol Q ≤ (∑ v ∈ Q, s0 v) + ∑ v ∈ Q, ∑ u ∈ st.Pᶜ, f1 u v := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun v hv => habs1_ge_Q v hv
        have hQsplit : ∑ v ∈ Q, ∑ u ∈ st.Pᶜ, f1 u v = -(∑ v ∈ P'ᶜ, ∑ u ∈ Q, f1 u v) := by
          have h1 : ∀ v ∈ Q, ∑ u ∈ st.Pᶜ, f1 u v = (∑ u ∈ Q, f1 u v) + ∑ u ∈ P'ᶜ, f1 u v :=
            fun v _ => by rw [← hPc_part, Finset.sum_union hQP'c_disj]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          have hQQ : ∑ v ∈ Q, ∑ u ∈ Q, f1 u v = 0 := by
            have hneg : ∑ v ∈ Q, ∑ u ∈ Q, f1 u v = -(∑ v ∈ Q, ∑ u ∈ Q, f1 u v) := by
              calc ∑ v ∈ Q, ∑ u ∈ Q, f1 u v
                  = ∑ u ∈ Q, ∑ v ∈ Q, f1 u v := Finset.sum_comm
                _ = ∑ u ∈ Q, ∑ v ∈ Q, (-f1 v u) :=
                    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hf1_anti u v
                _ = -(∑ u ∈ Q, ∑ v ∈ Q, f1 v u) := by simp [Finset.sum_neg_distrib]
            linarith
          have hcross : ∑ v ∈ Q, ∑ u ∈ P'ᶜ, f1 u v = -(∑ u ∈ P'ᶜ, ∑ v ∈ Q, f1 v u) := by
            rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun v _ => hf1_anti u v
          linarith
        have hs'_sum : ∑ v ∈ P'ᶜ, s' v = (∑ v ∈ P'ᶜ, s0 v) + ∑ v ∈ P'ᶜ, ∑ u ∈ Q, f1 u v := by
          have h1 : ∀ v ∈ P'ᶜ, s' v = s0 v + ∑ u ∈ Q, f1 u v := fun v hv => by
            dsimp only [s']; simp only [eq_true hv, ↓reduceIte]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        have hs0_part : (∑ v ∈ Q, s0 v) + ∑ v ∈ P'ᶜ, s0 v = ∑ v ∈ st.Pᶜ, s0 v := by
          rw [← Finset.sum_union hQP'c_disj, hPc_part]
        have hvolP' : G.vol P' = G.vol st.P + G.vol Q := G.vol_union_disjoint hQP_disj
        rw [hD'_tot]
        linarith [st.budget]
    }, Finset.subset_union_left⟩
  · -- Cases 1 & 2: at least one endpoint of `(a, b)` already lies in `st.P`.
    -- Keep `P' = st.P`, `f' = st.f`, `s' = st.s`.
    have hE_Pc_zero : ∀ u v, u ∈ st.Pᶜ → v ∈ st.Pᶜ → E.w u v = 0 := by
      intro u v hu hv
      have hnot : ¬((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hboth ⟨hu, hv⟩
        · exact hboth ⟨hv, hu⟩
      simp [E, singleEdgeGraph, hnot]
    have hcov_eq : ∀ v ∈ st.Pᶜ, (∑ u ∈ st.P, Gt'.w u v) + D'.deg v =
        (∑ u ∈ st.P, Gt.w u v) + D.deg v := by
      intro v hv
      have hsub : (∑ u ∈ st.P, Gt'.w u v) = (∑ u ∈ st.P, Gt.w u v) - ∑ u ∈ st.P, E.w u v := by
        have h1 : ∀ u ∈ st.P, Gt'.w u v = Gt.w u v - E.w u v := fun u _ => hGt'_eq u v
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      have hEdeg : E.deg v = ∑ u ∈ st.P, E.w u v := by
        have hsplit := Finset.sum_add_sum_compl st.P (fun u => E.w u v)
        have hPc0 : ∑ u ∈ st.Pᶜ, E.w u v = 0 :=
          Finset.sum_eq_zero fun u hu => hE_Pc_zero u v hu hv
        have hsym : ∑ u : V, E.w u v = E.deg v :=
          Finset.sum_congr rfl fun u _ => E.w_symm u v
        linarith
      rw [hsub, D.deg_add E v, hEdeg]
      ring
    refine ⟨{
      hD := hD'
      P := st.P
      f := st.f
      s := st.s
      f_anti := st.f_anti
      f_zero_pruned := st.f_zero_pruned
      f_cap := fun u v hu hv => by
        have heq : Gt'.w u v = Gt.w u v := by linarith [hGt'_eq u v, hE_Pc_zero u v hu hv]
        rw [heq]
        exact st.f_cap u v hu hv
      s_nonneg := st.s_nonneg
      s_zero_pruned := st.s_zero_pruned
      s_cover := fun v hv => by rw [hcov_eq v hv]; exact st.s_cover v hv
      abs_nonneg := st.abs_nonneg
      abs_le_deg := st.abs_le_deg
      budget := by
        rw [hD'_tot]
        have hadd : 0 ≤ (2 / φ) * (2 * Δw) := mul_nonneg (le_of_lt h2φ) (by linarith)
        linarith [st.budget]
    }, Subset.rfl⟩

end PruningState

/-- A single weighted edge deletion event `{a, b}` of weight `w ≥ 0` (`a ≠ b`). -/
structure EdgeDeletion (V : Type*) where
  -- First endpoint.
  a : V
  -- Second endpoint.
  b : V
  -- Distinctness of endpoints.
  hab : a ≠ b
  -- Nonnegative deleted edge weight.
  w : ℝ
  -- Weight nonnegativity.
  hw : 0 ≤ w

/-- Cumulative deleted-edge flow graph of the first `i` deletions in a list `ds`. -/
def deletedPrefixGraph {V : Type*} [DecidableEq V] (ds : List (EdgeDeletion V)) (i : ℕ) :
    FlowGraph V :=
  (ds.take i).foldl (fun acc e => acc.add (singleEdgeGraph e.a e.b e.w e.hw e.hab))
    (FlowGraph.empty V)

/-- Total deleted edge weight of the first `i` deletions in `ds`. -/
def deletedPrefixWeight {V : Type*} (ds : List (EdgeDeletion V)) (i : ℕ) : ℝ :=
  ((ds.take i).map EdgeDeletion.w).sum

/-- Total volume of `deletedPrefixGraph ds i` equals `2 * deletedPrefixWeight ds i`. -/
theorem deletedPrefixGraph_totalVol {V : Type*} [Fintype V] [DecidableEq V]
    (ds : List (EdgeDeletion V)) (i : ℕ) :
    (deletedPrefixGraph ds i).totalVol = 2 * deletedPrefixWeight ds i := by
  unfold deletedPrefixGraph deletedPrefixWeight
  refine List.reverseRecOn (ds.take i) ?_ ?_
  · simp [FlowGraph.totalVol, FlowGraph.vol, FlowGraph.deg, FlowGraph.empty]
  · intro pref e ih
    rw [List.foldl_append, List.map_append, List.sum_append]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have hadd : ∀ G₁ G₂ : FlowGraph V, (G₁.add G₂).totalVol = G₁.totalVol + G₂.totalVol := by
      intro G₁ G₂
      unfold FlowGraph.totalVol FlowGraph.vol
      simp_rw [FlowGraph.deg_add, Finset.sum_add_distrib]
    rw [hadd, ih, singleEdgeGraph_totalVol]
    ring

/-- Monotonicity of `deletedPrefixGraph` in the prefix length `i`. -/
theorem deletedPrefixGraph_mono {V : Type*} [DecidableEq V] (ds : List (EdgeDeletion V))
    {i j : ℕ} (hij : i ≤ j) (u v : V) :
    (deletedPrefixGraph ds i).w u v ≤ (deletedPrefixGraph ds j).w u v := by
  have hpref : ∃ rest, ds.take j = ds.take i ++ rest := by
    refine ⟨(ds.drop i).take (j - i), ?_⟩
    have h1 := List.take_add (l := ds) (i := i) (j := j - i)
    have h2 : i + (j - i) = j := Nat.add_sub_of_le hij
    rw [h2] at h1
    exact h1
  rcases hpref with ⟨rest, hrest⟩
  unfold deletedPrefixGraph
  rw [hrest, List.foldl_append]
  clear hrest
  generalize (ds.take i).foldl
    (fun acc e => acc.add (singleEdgeGraph e.a e.b e.w e.hw e.hab)) (FlowGraph.empty V) = G0
  induction rest generalizing G0 with
  | nil => exact le_rfl
  | cons e tl ih =>
      simp only [List.foldl_cons]
      have hstep : G0.w u v ≤ (G0.add (singleEdgeGraph e.a e.b e.w e.hw e.hab)).w u v := by
        change G0.w u v ≤ G0.w u v + (singleEdgeGraph e.a e.b e.w e.hw e.hab).w u v
        linarith [(singleEdgeGraph e.a e.b e.w e.hw e.hab).w_nonneg u v]
      exact le_trans hstep (ih _)

/-- **Saranurak–Wang (`SW '19` Theorem 1.3) Deterministic Online Expander Pruning Theorem:**
Let `G` be a `φ`-expander (`0 < φ ≤ 1`) and let `ds` be any sequence of `T` edge deletions
satisfying the deletion budget `deletedPrefixWeight ds T ≤ φ * G.totalVol / 20` (i.e.
`t ≤ φ m / 10` for `t` unit-weight edge deletions, where `2 m = G.totalVol`) and
`deletedPrefixGraph ds T ≤ G`. Then there exists a monotone nested family of pruned vertex
sets `P : Fin (T + 1) → Finset V` such that:
1. `P 0 = ∅` and `i ≤ j → P i ⊆ P j` (monotone nested);
2. `G.vol (P i) ≤ (8 / φ) * deletedPrefixWeight ds i` (in fact `≤ 4 W_i / φ`);
3. `G.boundary (P i) ≤ 4 * deletedPrefixWeight ds i` (in fact `≤ 2 W_i`);
4. `(G \ D_i)[V \ P i]` is a `(φ / 6)`-expander at every step `i ≤ T`. -/
theorem sw19_online_expander_pruning (G : FlowGraph V) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hexp : G.IsPhiExpander φ)
    (ds : List (EdgeDeletion V))
    (hdom : ∀ u v, (deletedPrefixGraph ds ds.length).w u v ≤ G.w u v)
    (hbudget : deletedPrefixWeight ds ds.length ≤ φ * G.totalVol / 20) :
    ∃ (P : Fin (ds.length + 1) → Finset V)
      (hD : ∀ i : Fin (ds.length + 1), ∀ u v, (deletedPrefixGraph ds i.val).w u v ≤ G.w u v),
      P ⟨0, Nat.zero_lt_succ _⟩ = ∅ ∧
      (∀ i j : Fin (ds.length + 1), i.val ≤ j.val → P i ⊆ P j) ∧
      (∀ i : Fin (ds.length + 1),
        G.vol (P i) ≤ (8 / φ) * deletedPrefixWeight ds i.val ∧
        G.boundary (P i) ≤ 4 * deletedPrefixWeight ds i.val ∧
        (G.subGraph (deletedPrefixGraph ds i.val) (hD i)).IsInducedPhiExpander (P i)ᶜ (φ / 6)) := by
  have hD_all : ∀ k ≤ ds.length, ∀ u v, (deletedPrefixGraph ds k).w u v ≤ G.w u v :=
    fun k hk u v => le_trans (deletedPrefixGraph_mono ds hk u v) (hdom u v)
  -- Build a chain of `PruningState` witnesses by induction on `k ≤ ds.length`.
  have hchain : ∀ k (hk : k ≤ ds.length),
      ∃ (P : Fin (k + 1) → Finset V)
        (stLast : PruningState G φ (deletedPrefixGraph ds k)),
        P ⟨0, Nat.zero_lt_succ _⟩ = ∅ ∧
        P ⟨k, Nat.lt_succ_self k⟩ = stLast.P ∧
        (∀ i j : Fin (k + 1), i.val ≤ j.val → P i ⊆ P j) ∧
        (∀ i : Fin (k + 1),
          G.vol (P i) ≤ (8 / φ) * deletedPrefixWeight ds i.val ∧
          G.boundary (P i) ≤ 4 * deletedPrefixWeight ds i.val ∧
          (G.subGraph (deletedPrefixGraph ds i.val) (hD_all i.val (by omega))).IsInducedPhiExpander
            (P i)ᶜ (φ / 6)) := by
    intro k
    induction k with
    | zero =>
        intro _
        let st0 := PruningState.init G hφ0
        have hD0 : deletedPrefixGraph ds 0 = FlowGraph.empty V := by simp [deletedPrefixGraph]
        refine ⟨fun _ => ∅, hD0 ▸ st0, rfl, by
          cases hD0; rfl, fun _ _ _ => Subset.rfl, fun i => ?_⟩
        have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
        have hvol0 : (FlowGraph.empty V : FlowGraph V).totalVol ≤ φ * G.totalVol / 10 := by
          simp only [FlowGraph.totalVol, FlowGraph.vol, FlowGraph.deg, FlowGraph.empty,
            Finset.sum_const_zero]
          exact div_nonneg (mul_nonneg (le_of_lt hφ0) G.totalVol_nonneg) (by norm_num)
        have hsurv0 := (st0.surviving_expander hφ0 hφ1 hexp hvol0).2
        have hPi : st0.P = ∅ := rfl
        rw [hPi] at hsurv0
        have hW0 : deletedPrefixWeight ds i.val = 0 := by
          rw [hi0]; simp [deletedPrefixWeight]
        refine ⟨by rw [hW0]; simp, by rw [hW0]; simp, ?_⟩
        have hsub_eq : G.subGraph (deletedPrefixGraph ds i.val) (hD_all i.val (by omega)) =
            G.subGraph (FlowGraph.empty V) st0.hD := by
          have hGi : deletedPrefixGraph ds i.val = FlowGraph.empty V := by
            rw [hi0]; exact hD0
          simp only [FlowGraph.subGraph, hGi]
        rw [hsub_eq]; exact hsurv0
    | succ k ih =>
        intro hk
        obtain ⟨P_prev, st_prev, hP0, hPlast, hmono_prev, hprops_prev⟩ := ih (by omega)
        let e : EdgeDeletion V := ds[k]'(by omega)
        have hstep_graph : deletedPrefixGraph ds (k + 1) =
            (deletedPrefixGraph ds k).add (singleEdgeGraph e.a e.b e.w e.hw e.hab) := by
          unfold deletedPrefixGraph
          rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append]
          rfl
        have hD_next : ∀ u v, ((deletedPrefixGraph ds k).add
            (singleEdgeGraph e.a e.b e.w e.hw e.hab)).w u v ≤ G.w u v := by
          intro u v; rw [← hstep_graph]; exact hD_all (k + 1) hk u v
        obtain ⟨st_next_raw, hsub_P⟩ := st_prev.deleteEdge hφ0 e.a e.b e.w e.hw e.hab hD_next
        let st_next : PruningState G φ (deletedPrefixGraph ds (k + 1)) :=
          hstep_graph.symm ▸ st_next_raw
        have hPnext_eq : st_next.P = st_next_raw.P := by
          dsimp only [st_next]; revert hstep_graph
          generalize deletedPrefixGraph ds (k + 1) = X; rintro rfl; rfl
        let P_new : Fin (k + 2) → Finset V := fun i =>
          if hlt : i.val < k + 1 then P_prev ⟨i.val, hlt⟩ else st_next.P
        refine ⟨P_new, st_next, ?_, ?_, ?_, ?_⟩
        · have h0lt : (0 : ℕ) < k + 1 := Nat.zero_lt_succ k
          dsimp only [P_new]
          simp only [h0lt, ↓reduceDIte]
          exact hP0
        · dsimp only [P_new]; simp
        · intro i j hij
          dsimp only [P_new]
          by_cases hj : j.val < k + 1
          · have hi : i.val < k + 1 := by omega
            simp only [hi, hj, ↓reduceDIte]
            exact hmono_prev ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
          · simp only [hj, ↓reduceDIte]
            by_cases hi : i.val < k + 1
            · simp only [hi, ↓reduceDIte]
              have hik : (⟨i.val, hi⟩ : Fin (k + 1)).val ≤ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).val := by
                change i.val ≤ k; omega
              have h1 : P_prev ⟨i.val, hi⟩ ⊆ P_prev ⟨k, Nat.lt_succ_self k⟩ :=
                hmono_prev ⟨i.val, hi⟩ ⟨k, Nat.lt_succ_self k⟩ hik
              rw [hPlast] at h1
              exact Subset.trans h1 (hPnext_eq.symm ▸ hsub_P)
            · simp only [hi, ↓reduceDIte]; exact Subset.rfl
        · intro i
          by_cases hi : i.val < k + 1
          · dsimp only [P_new]; simp only [hi, ↓reduceDIte]
            exact hprops_prev ⟨i.val, hi⟩
          · have hieq : i.val = k + 1 := by omega
            dsimp only [P_new]; simp only [hi, ↓reduceDIte]
            have hW_le : deletedPrefixWeight ds (k + 1) ≤ deletedPrefixWeight ds ds.length := by
              have h1 := deletedPrefixGraph_mono ds hk
              have htot_le : (deletedPrefixGraph ds (k + 1)).totalVol ≤
                  (deletedPrefixGraph ds ds.length).totalVol :=
                Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h1 u v
              rw [deletedPrefixGraph_totalVol, deletedPrefixGraph_totalVol] at htot_le
              linarith
            have htot_bud : (deletedPrefixGraph ds (k + 1)).totalVol ≤ φ * G.totalVol / 10 := by
              rw [deletedPrefixGraph_totalVol]; linarith
            have hvol := (st_next.vol_le hφ0).2
            rw [deletedPrefixGraph_totalVol] at hvol
            have hbd := (st_next.boundary_le hφ0).2.2
            rw [deletedPrefixGraph_totalVol] at hbd
            have hsurv := (st_next.surviving_expander hφ0 hφ1 hexp htot_bud).2
            have hvol_i : G.vol st_next.P ≤ (8 / φ) * deletedPrefixWeight ds i.val := by
              rw [hieq]
              have hring : (4 / φ) * (2 * deletedPrefixWeight ds (k + 1)) =
                  (8 / φ) * deletedPrefixWeight ds (k + 1) := by ring
              linarith
            have hbd_i : G.boundary st_next.P ≤ 4 * deletedPrefixWeight ds i.val := by
              rw [hieq]; linarith
            refine ⟨hvol_i, hbd_i, ?_⟩
            have hsurv_i : (G.subGraph (deletedPrefixGraph ds i.val) (hD_all i.val (by omega))).IsInducedPhiExpander
                st_next.Pᶜ (φ / 6) := by
              revert hsurv
              have hsub_eq : G.subGraph (deletedPrefixGraph ds (k + 1)) st_next.hD =
                  G.subGraph (deletedPrefixGraph ds i.val) (hD_all i.val (by omega)) := by
                simp only [FlowGraph.subGraph, hieq]
              rw [hsub_eq]; exact id
            exact hsurv_i
  obtain ⟨P, _, hP0, _, hmono, hprops⟩ := hchain ds.length le_rfl
  exact ⟨P, fun i => hD_all i.val (Nat.lt_succ_iff.mp i.isLt), hP0, hmono, hprops⟩

end OnlineExpanderPruning

/-! ## Section 3: Height-bounded push-relabel `UnitFlow` level-cut certificate -/

section UnitFlowLevelCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Saranurak–Wang (`SW '19`) Height-Bounded `UnitFlow` Push-Relabel State:**
Captures an antisymmetric preflow `f` on `G` with edge capacity `cap_e`, vertex heights
`ℓ : V → ℕ` capped at `h`, valid residual labeling (`ℓ u ≤ ℓ v + 1` whenever edge `(u, v)` is
unsaturated), and sink saturation at all positive heights (`ℓ v > 0`). -/
structure UnitFlowState (G : FlowGraph V) (cap_e : ℝ) (h : ℕ) where
  -- Antisymmetric preflow on `G`.
  f : V → V → ℝ
  -- Integer vertex height labels `0 ≤ ℓ v ≤ h`.
  ℓ : V → ℕ
  -- Height cap.
  h_pos : 1 ≤ h
  ℓ_le : ∀ v, ℓ v ≤ h
  -- Flow antisymmetry and edge capacity.
  f_anti : ∀ u v, f u v = -f v u
  f_cap : ∀ u v, f u v ≤ cap_e * G.w u v
  -- Valid residual labeling: unsaturated edges drop height by at most `1`.
  valid_label : ∀ u v, f u v < cap_e * G.w u v → ℓ u ≤ ℓ v + 1

/-- Superlevel vertex set `S_i = {v | i ≤ ℓ v}` of a `UnitFlowState`. -/
def UnitFlowState.levelSet {G : FlowGraph V} {cap_e : ℝ} {h : ℕ}
    (U : UnitFlowState G cap_e h) (i : ℕ) : Finset V :=
  Finset.univ.filter fun v => i ≤ U.ℓ v

omit [DecidableEq V] in
/-- Superlevel sets are antitone in the level index: `S_{i+1} ⊆ S_i`. -/
theorem UnitFlowState.levelSet_succ_subset {G : FlowGraph V} {cap_e : ℝ} {h : ℕ}
    (U : UnitFlowState G cap_e h) (i : ℕ) :
    U.levelSet (i + 1) ⊆ U.levelSet i := by
  intro v hv
  simp only [UnitFlowState.levelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  omega

omit [DecidableEq V] in
/-- Every edge jumping strictly more than one level down (from `S_{i+1}` into `S_iᶜ`, where
`ℓ u ≥ i + 1` and `ℓ v < i`) satisfies `ℓ u > ℓ v + 1` and is therefore saturated:
`U.f u v = cap_e * G.w u v`. -/
theorem UnitFlowState.saturated_across_two_levels {G : FlowGraph V} {cap_e : ℝ} {h : ℕ}
    (U : UnitFlowState G cap_e h) {i : ℕ} {u v : V}
    (hu : u ∈ U.levelSet (i + 1)) (hv : v ∉ U.levelSet i) :
    U.f u v = cap_e * G.w u v := by
  have hu' : i + 1 ≤ U.ℓ u := (Finset.mem_filter.mp hu).2
  have hv' : ¬(i ≤ U.ℓ v) := fun hle => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩)
  have hle := U.f_cap u v
  by_contra hne
  have hlt : U.f u v < cap_e * G.w u v := lt_of_le_of_ne hle hne
  have hlab := U.valid_label u v hlt
  omega

/-- **SW '19 Exponential Level-Sweep Cut Lemma (`unitFlow_exists_level_cut`):**
If `0 < α`, `0 < vol(S_h)`, and `vol(S_1) < (1 + α)^(h - 1) * vol(S_h)`, then there exists a
level `i` (`1 ≤ i < h`) where the volume grows by less than a factor of `(1 + α)`:
`G.vol (S_i \ S_{i+1}) < α * G.vol (S_{i+1})`, while every edge from `S_{i+1}` into `S_iᶜ`
is saturated by `U.f`. -/
theorem unitFlow_exists_level_cut {G : FlowGraph V} {cap_e : ℝ} {h : ℕ}
    (U : UnitFlowState G cap_e h) {α : ℝ} (hα : 0 < α)
    (_hSh_pos : 0 < G.vol (U.levelSet h))
    (hgrowth : G.vol (U.levelSet 1) < (1 + α) ^ (h - 1) * G.vol (U.levelSet h)) :
    ∃ i : ℕ, 1 ≤ i ∧ i < h ∧
      G.vol (U.levelSet i \ U.levelSet (i + 1)) < α * G.vol (U.levelSet (i + 1)) ∧
      ∀ u ∈ U.levelSet (i + 1), ∀ v, v ∉ U.levelSet i → U.f u v = cap_e * G.w u v := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ i : ℕ, 1 ≤ i → i < h →
      (1 + α) * G.vol (U.levelSet (i + 1)) ≤ G.vol (U.levelSet i) := by
    intro i hi1 hih
    have hge := hnone i hi1 hih
    have hsat : ∀ u ∈ U.levelSet (i + 1), ∀ v, v ∉ U.levelSet i → U.f u v = cap_e * G.w u v :=
      fun u hu v hv => U.saturated_across_two_levels hu hv
    have hdiff_ge : α * G.vol (U.levelSet (i + 1)) ≤
        G.vol (U.levelSet i \ U.levelSet (i + 1)) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨u, hu, v, hv, hne⟩ := hge hlt
      exact hne (hsat u hu v hv)
    have hsub := U.levelSet_succ_subset i
    have hunion : U.levelSet (i + 1) ∪ (U.levelSet i \ U.levelSet (i + 1)) = U.levelSet i :=
      Finset.union_sdiff_of_subset hsub
    have hvol_eq : G.vol (U.levelSet i) =
        G.vol (U.levelSet (i + 1)) + G.vol (U.levelSet i \ U.levelSet (i + 1)) := by
      rw [← G.vol_union_disjoint Finset.disjoint_sdiff, hunion]
    linarith
  have hind : ∀ d : ℕ, d ≤ h - 1 →
      (1 + α) ^ d * G.vol (U.levelSet h) ≤ G.vol (U.levelSet (h - d)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have hidx : h - (d + 1) + 1 = h - d := by omega
        have hst := hstep (h - (d + 1)) (by omega) (by omega)
        rw [hidx] at hst
        calc (1 + α) ^ (d + 1) * G.vol (U.levelSet h)
            = (1 + α) * ((1 + α) ^ d * G.vol (U.levelSet h)) := by rw [pow_succ']; ring
          _ ≤ (1 + α) * G.vol (U.levelSet (h - d)) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ ≤ G.vol (U.levelSet (h - (d + 1))) := hst
  have hfull := hind (h - 1) le_rfl
  have hsub1 : h - (h - 1) = 1 := by have := U.h_pos; omega
  rw [hsub1] at hfull
  linarith

end UnitFlowLevelCut

/-! ## Section 4: Concrete `decide` witnesses and over-budget necessity -/

section ConcreteWitnesses

/-- Adjacency of the `6`-regular `12`-vertex circulant graph `C(12; ±1, ±2, ±3)`. -/
def circ12Adj (u v : Fin 12) : Bool :=
  let d := (u.val + 12 - v.val) % 12
  d == 1 || d == 2 || d == 3 || d == 9 || d == 10 || d == 11

/-- Degree in `C(12; ±1, ±2, ±3)`. -/
def circ12Deg (u : Fin 12) : Nat :=
  ∑ v : Fin 12, if circ12Adj u v then 1 else 0

/-- Cut count in `C(12; ±1, ±2, ±3)` between `S` and `T`. -/
def circ12Cut (S T : Finset (Fin 12)) : Nat :=
  ∑ u ∈ S, ∑ v ∈ T, if circ12Adj u v then 1 else 0

/-- `C(12; ±1, ±2, ±3)` after deleting the single edge `{0, 1}`. -/
def circ12Del1Adj (u v : Fin 12) : Bool :=
  circ12Adj u v && !((u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0))

/-- `C(12; ±1, ±2, ±3)` after deleting all `12` bisection edges between `{0..5}` and `{6..11}`. -/
def circ12DelBisectAdj (u v : Fin 12) : Bool :=
  circ12Adj u v && ((u.val < 6 && v.val < 6) || (6 ≤ u.val && 6 ≤ v.val))

/-- **Kernel `decide` Witness for `C(12; ±1, ±2, ±3)` Conductance and Over-Budget Disconnection:**
1. Every vertex has degree `6`, total volume `72` (`m = 36`);
2. The bisection `A = {0..5}` vs `B = {6..11}` has exact cut `12` and volume `36` (`φ = 1/3`);
3. Deleting `1` edge `{0, 1}` (within budget) leaves `cut_1(A, B) = 12` and `vol_1(A) = 34`,
   satisfying `18 * 12 ≥ 34` (i.e. `Φ ≥ (1/3) / 6 = 1/18`);
4. Deleting all `12` bisection edges (`12 > φ m / 10 = 1.2`, over budget) collapses
   `cut_bisect(A, B) = 0`, proving that the deletion budget hypothesis `t ≤ φ m / 10` is
   strictly necessary for preserving positive conductance on `V \ P_t` without pruning `A`. -/
theorem sw19_circ12_overbudget_decide_witness :
    let A : Finset (Fin 12) := {0, 1, 2, 3, 4, 5}
    let B : Finset (Fin 12) := {6, 7, 8, 9, 10, 11}
    (∀ u : Fin 12, circ12Deg u = 6) ∧
    (∑ u : Fin 12, circ12Deg u) = 72 ∧
    circ12Cut A B = 12 ∧
    (∑ u ∈ A, circ12Deg u) = 36 ∧
    (∑ u ∈ A, ∑ v ∈ B, if circ12Del1Adj u v then 1 else 0) = 12 ∧
    (∑ u ∈ A, ∑ v ∈ A, if circ12Del1Adj u v then 1 else 0) + 12 = 34 ∧
    (∑ u ∈ A, ∑ v ∈ B, if circ12DelBisectAdj u v then 1 else 0) = 0 ∧
    (∑ u ∈ A, ∑ v ∈ A, if circ12DelBisectAdj u v then 1 else 0) = 24 := by
  decide

/-- Concrete `6`-vertex expander (`K_6` on `Fin 6`, `5`-regular, `m = 15`, `φ = 3/5`). -/
def k6Adj (u v : Fin 6) : Bool := u ≠ v

/-- `K_6` after `1` deletion (`{4, 5}`). -/
def k6Del1Adj (u v : Fin 6) : Bool :=
  k6Adj u v && !((u.val == 4 && v.val == 5) || (u.val == 5 && v.val == 4))

/-- `K_6` after `2` deletions (`{4, 5}` and `{3, 4}`). -/
def k6Del2Adj (u v : Fin 6) : Bool :=
  k6Del1Adj u v && !((u.val == 3 && v.val == 4) || (u.val == 4 && v.val == 3))

/-- Cut count for a Boolean adjacency predicate on `Fin 6`. -/
def fin6Cut (adj : Fin 6 → Fin 6 → Bool) (S T : Finset (Fin 6)) : Nat :=
  ∑ u ∈ S, ∑ v ∈ T, if adj u v then 1 else 0

/-- **Kernel `decide` Witness for Monotone Nested Online Expander Pruning on `K_6`:**
With `φ = 3/5` (`K_6` satisfies `5 * cut ≥ 3 * min(vol S, vol Sᶜ)` on all `64` subsets),
the monotone nested pruned sequence `P_0 = ∅ ⊆ P_1 = ∅ ⊆ P_2 = {4}` under `t = 0, 1, 2`
deletions satisfies:
1. `P_0 ⊆ P_1 ⊆ P_2`;
2. `3 * vol(P_t) ≤ 40 * t` (i.e. `vol(P_t) ≤ 8 t / (3/5) = 40 t / 3`) and
   `|E(P_t, V \ P_t)| ≤ 4 * t` (`vol(P_1) = 0 ≤ 40/3`, `|E(P_1, P_1ᶜ)| = 0 ≤ 4`,
   `vol(P_2) = 5 ≤ 80/3`, `|E(P_2, P_2ᶜ)| = 5 ≤ 8`);
3. Exhaustively over every subset `S ⊆ V \ P_t`, the surviving induced subgraph satisfies
   `10 * cut_t(S, (V \ P_t) \ S) ≥ min(vol_t(S), vol_t((V \ P_t) \ S))` (`Φ_surv ≥ 1/10 = φ / 6`). -/
theorem sw19_k6_monotone_pruning_decide_witness :
    let P0 : Finset (Fin 6) := ∅
    let P1 : Finset (Fin 6) := ∅
    let P2 : Finset (Fin 6) := {4}
    P0 ⊆ P1 ∧ P1 ⊆ P2 ∧
    (∀ S : Finset (Fin 6),
      3 * min (fin6Cut k6Adj S Finset.univ) (fin6Cut k6Adj Sᶜ Finset.univ) ≤
        5 * fin6Cut k6Adj S Sᶜ) ∧
    fin6Cut k6Adj P1 Finset.univ = 0 ∧ fin6Cut k6Adj P1 P1ᶜ ≤ 4 ∧
    3 * fin6Cut k6Adj P2 Finset.univ ≤ 80 ∧ fin6Cut k6Adj P2 P2ᶜ ≤ 8 ∧
    (∀ S : Finset (Fin 6), S ⊆ P1ᶜ →
      min (fin6Cut k6Del1Adj S P1ᶜ) (fin6Cut k6Del1Adj (P1ᶜ \ S) P1ᶜ) ≤
        10 * fin6Cut k6Del1Adj S (P1ᶜ \ S)) ∧
    (∀ S : Finset (Fin 6), S ⊆ P2ᶜ →
      min (fin6Cut k6Del2Adj S P2ᶜ) (fin6Cut k6Del2Adj (P2ᶜ \ S) P2ᶜ) ≤
        10 * fin6Cut k6Del2Adj S (P2ᶜ \ S)) := by
  decide

end ConcreteWitnesses

end PNP.SW19ExpanderPruningUnitFlowCore

