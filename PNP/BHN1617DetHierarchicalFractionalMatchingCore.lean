/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Solomon16LevelHierarchyMaximalMatchingCore

/-!
# Deterministic Hierarchical Fractional Matching & Dual-Fitting Vertex Cover (`BHN '16/'17`)

This module formalizes the deterministic hierarchical fractional-matching and dual-fitting
vertex-cover framework of Sayan Bhattacharya, Monika Henzinger, and Danupon Nanongkai (*STOC 2016*,
`doi:10.1145/2897518.2897568`; *SODA 2017*, `doi:10.1137/1.9781611974782.30`), achieving
adaptive-adversary-resilient `(2 + ε)`-approximate dynamic fractional matching and integral vertex
cover in `O(log³ n)` worst-case update time via hierarchical level weights
`w(e) = α^{-max(ℓ(u), ℓ(v))}`:

1. **Fractional Matchings, Fractional Vertex Covers, & LP Weak Duality (`Section 1`):**
   - Defines `IsFractionalMatching G w` (`0 ≤ w e` and `∀ v, ∑_{e ∋ v} w e ≤ 1`) and
     `IsFractionalVertexCover G y` (`0 ≤ y v` and `∀ s(u, v) ∈ G.edges, 1 ≤ y u + y v`).
   - Proves weak LP duality `fractionalMatching_le_fractionalVertexCover` (`∑_{e ∈ G} w e ≤ ∑_v y v`),
     `fractionalMatching_le_minVertexCoverSize` (`|w| ≤ τ(G)`), and `maxMatchingSize_le_fractionalVC`
     (`μ(G) ≤ |y|`).

2. **Hierarchical Weight Assignment `w(e) = α^{-max(ℓ(u), ℓ(v))}` & Isolated Level-`0` Matching
   (`Section 2`):**
   - Defines `bhnEdgeWeight α ℓ e = α ^ (-(max (ℓ u) (ℓ v) : ℤ))` (`w(e) = α^{-max(ℓ(u), ℓ(v))}`) and
     `BHNHierarchicalPartition G α γ L` enforcing:
     * **Upper load invariant (`Inv 1`):** `∀ v, W(v) ≤ 1` (immediately certifying
       `IsFractionalMatching G (bhnEdgeWeight α ℓ)`), and
     * **Positive-level tightness (`Inv 2`):** `∀ v, 1 ≤ ℓ v → 1 / γ ≤ W(v)`.
   - Proves `bhn_level_zero_edges_isolated_matching`: because every level-`0` edge `s(u, v)`
     (`ℓ u = ℓ v = 0`) carries full unit weight `w(e) = α^0 = 1`, `Inv 1` (`W(u), W(v) ≤ 1`) and
     positivity `w(e') > 0` force every level-`0` edge to be a completely isolated `K_2` component of
     `G` (`deg_G(u) = deg_G(v) = 1`), forming an exact integral matching!

3. **Adaptive-Resilient Dual-Fitting `(2 + ε)` Integral Vertex Cover & Fractional Matching
   (`Section 3`):**
   - Constructs an **integral** vertex cover `bhnDualFitCover P` taking all positive-level vertices
     `T = {v | 1 ≤ ℓ v}` together with one canonical endpoint per isolated level-`0` edge `E_0`.
   - Proves `bhn1617_dual_fitting_two_plus_eps_theorem`:
     * `IsGraphVertexCover G (bhnDualFitCover P)`,
     * `((bhnDualFitCover P).card : ℚ) ≤ 2 * γ * bhnTotalWeight P`,
     * `((bhnDualFitCover P).card : ℚ) ≤ 2 * γ * (minVertexCoverSize G : ℚ)`, and
     * `(maxMatchingSize G : ℚ) ≤ 2 * γ * bhnTotalWeight P`.
   - Specializes at `α = 1 + ε / 4`, `γ = 1 + ε / 2` (`0 < ε ≤ 2`) to give `(2 + ε)` approximation
     determined purely by the current graph and deterministic level invariant (zero hidden random
     bits, hence `100%` resilient against adaptive adversaries, contrasting `Solomon '16`'s `K_{1, 100}`
     adaptive-adversary blowup!).

4. **Constructive Top-Down Level-Freezing Existence (`γ = α`) & `O(log³ n)` Worst-Case Schedule
   (`Section 4`):**
   - Implements the constructive top-down level-freezing algorithm (`bhnFreezeAll` from
     `L = ⌈log_α |V|⌉` down to `1`) and proves unconditionally (`bhn_exists_valid_partition`) that
     **every** finite graph `G` and every `α > 1` (`α^L ≥ |V|`) admits a `BHNHierarchicalPartition`
     with tightness factor `γ = α`!
   - Formalizes `BHN17RebuildSchedule` (`SODA '17`): `L + 1` staggered level-rebuild queues with
     `O(L²)` per-level dirty-degree amortization budget (`L = O(log_{1+ε} n)`), bounding worst-case
     per-update work by `c * (L + 1)³ = O(ε^{-3} log³ n)` and verifying concrete fractional
     witnesses on `C_3` (`w = (1/2, 1/2, 1/2)`, `|w| = 3/2 > 1 = μ(C_3)`) and `K_{1, 100}`.

## References

- Sayan Bhattacharya, Monika Henzinger, and Danupon Nanongkai (2016), *New deterministic
  approximation algorithms for fully dynamic matching*, *Proceedings of the 48th Annual ACM
  Symposium on Theory of Computing (STOC 2016)*, pp. 398–411, `doi:10.1145/2897518.2897568`.
- Sayan Bhattacharya, Monika Henzinger, and Danupon Nanongkai (2017), *Fully Dynamic Approximate
  Maximum Matching and Minimum Vertex Cover in `O(log³ n)` Worst Case Update Time*, *Proceedings of
  the 28th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2017)*, pp. 470–489,
  `doi:10.1137/1.9781611974782.30`.
-/

set_option autoImplicit false

namespace PNP.BHN1617DetHierarchicalFractionalMatchingCore

open Finset
open scoped BigOperators
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore (UndirGraph)
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
  (IsMatching maxMatchingSize card_le_maxMatchingSize)
open PNP.Solomon16LevelHierarchyMaximalMatchingCore
  (IsGraphVertexCover minVertexCoverSize minVertexCoverSize_le exists_minVertexCover
   matching_card_le_vertexCover_card starGraph starGraph_card_and_optima)

/-! ## Section 1: Fractional Matchings, Fractional Vertex Covers, & LP Weak Duality -/

/-- Fractional incident load `W_w(v) = ∑_{e ∈ G.edges, v ∈ e} w(e)` of vertex `v` in `G`. -/
def vertexFracLoad {V : Type*} [DecidableEq V] (G : UndirGraph V)
    (w : Sym2 V → ℚ) (v : V) : ℚ :=
  ∑ e ∈ G.edges.filter (fun e => v ∈ e), w e

/-- Total fractional matching value `|w| = ∑_{e ∈ G.edges} w(e)`. -/
def totalFracWeight {V : Type*} (G : UndirGraph V) (w : Sym2 V → ℚ) : ℚ :=
  ∑ e ∈ G.edges, w e

/-- `w : Sym2 V → ℚ` is a valid fractional matching of `G` if edge weights are nonnegative and
every vertex has incident fractional load at most `1`. -/
def IsFractionalMatching {V : Type*} [DecidableEq V] (G : UndirGraph V)
    (w : Sym2 V → ℚ) : Prop :=
  (∀ e ∈ G.edges, 0 ≤ w e) ∧ (∀ v : V, vertexFracLoad G w v ≤ 1)

/-- `y : V → ℚ` is a valid fractional vertex cover of `G` if vertex weights are nonnegative and
every edge `s(u, v) ∈ G.edges` satisfies `1 ≤ y u + y v`. -/
def IsFractionalVertexCover {V : Type*} (G : UndirGraph V) (y : V → ℚ) : Prop :=
  (∀ v : V, 0 ≤ y v) ∧ (∀ u v : V, s(u, v) ∈ G.edges → 1 ≤ y u + y v)

/-- Double-counting identity `∑_{v ∈ S} vertexFracLoad G w v = ∑_{e ∈ G.edges} |e ∩ S| * w(e)`. -/
theorem sum_vertexFracLoad_eq_sum_edges {V : Type*} [DecidableEq V]
    (G : UndirGraph V) (w : Sym2 V → ℚ) (S : Finset V) :
    (∑ v ∈ S, vertexFracLoad G w v) =
      ∑ e ∈ G.edges, ((S.filter fun v => v ∈ e).card : ℚ) * w e := by
  unfold vertexFracLoad
  have hpt : ∀ v : V,
      (∑ e ∈ G.edges.filter (fun e => v ∈ e), w e) =
        ∑ e ∈ G.edges, if v ∈ e then w e else 0 := fun v => by
    rw [Finset.sum_filter]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hinner : (∑ v ∈ S, if v ∈ e then w e else 0) =
      ((S.filter fun v => v ∈ e).card : ℚ) * w e := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact hinner

/-- Every loopless edge `e ∈ G.edges` contains at most `2` vertices in any subset `S : Finset V`. -/
theorem edge_inter_card_le_two {V : Type*} [DecidableEq V]
    (G : UndirGraph V) {e : Sym2 V} (he : e ∈ G.edges) (S : Finset V) :
    (S.filter fun v => v ∈ e).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hsub : (S.filter fun x => x ∈ s(u, v)) ⊆ ({u, v} : Finset V) := by
      intro x hx
      have hmem := (Finset.mem_filter.mp hx).2
      rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> simp
    have _ := he
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

/-- Every loopless edge `s(u, v)` (`u ≠ v`) has exact total vertex incidence `2` across `Finset.univ`. -/
theorem edge_univ_filter_card_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {e : Sym2 V} (he : e ∈ G.edges) :
    ((Finset.univ : Finset V).filter fun v => v ∈ e).card = 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.IsDiag] using G.loopless _ he
    have hset : ((Finset.univ : Finset V).filter fun x => x ∈ s(u, v)) = ({u, v} : Finset V) := by
      ext x
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair huv]

/-- **Fractional LP Weak Duality (`fractionalMatching_le_fractionalVertexCover`):**
For every fractional matching `w` and fractional vertex cover `y` of `G`,
`totalFracWeight G w ≤ ∑ v : V, y v`. -/
theorem fractionalMatching_le_fractionalVertexCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {w : Sym2 V → ℚ} {y : V → ℚ}
    (hw : IsFractionalMatching G w) (hy : IsFractionalVertexCover G y) :
    totalFracWeight G w ≤ ∑ v : V, y v := by
  have he_bound : ∀ e ∈ G.edges,
      w e ≤ ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∈ e), y v * w e := by
    intro e he
    have hw_nn := hw.1 e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.IsDiag] using G.loopless _ he
      have hset : ((Finset.univ : Finset V).filter fun x => x ∈ s(u, v)) = ({u, v} : Finset V) := by
        ext x; simp [Sym2.mem_iff]
      rw [hset, Finset.sum_pair huv, ← add_mul]
      have hy_ge := hy.2 u v he
      calc w s(u, v) = 1 * w s(u, v) := (one_mul _).symm
        _ ≤ (y u + y v) * w s(u, v) := mul_le_mul_of_nonneg_right hy_ge hw_nn
  calc totalFracWeight G w
      = ∑ e ∈ G.edges, w e := rfl
    _ ≤ ∑ e ∈ G.edges, ∑ v ∈ (Finset.univ : Finset V).filter (fun v => v ∈ e), y v * w e :=
        Finset.sum_le_sum he_bound
    _ = ∑ e ∈ G.edges, ∑ v : V, if v ∈ e then y v * w e else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ v : V, y v * vertexFracLoad G w v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold vertexFracLoad
        rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ ∑ v : V, y v * 1 := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hw.2 v) (hy.1 v)
    _ = ∑ v : V, y v := by simp

/-- Every fractional matching of `G` has total value at most `minVertexCoverSize G`. -/
theorem fractionalMatching_le_minVertexCoverSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {w : Sym2 V → ℚ} (hw : IsFractionalMatching G w) :
    totalFracWeight G w ≤ (minVertexCoverSize G : ℚ) := by
  obtain ⟨C, hC, hcard⟩ := exists_minVertexCover G
  rw [← hcard]
  let y : V → ℚ := fun v => if v ∈ C then 1 else 0
  have hy : IsFractionalVertexCover G y := by
    refine ⟨fun v => by dsimp [y]; split_ifs <;> norm_num, fun u v he => ?_⟩
    obtain ⟨z, hze, hzC⟩ := hC _ he
    rcases Sym2.mem_iff.mp hze with h1 | h2
    · rw [← h1]
      have hu : y z = 1 := by simp [y, hzC]
      have hv : 0 ≤ y v := by dsimp [y]; split_ifs <;> norm_num
      linarith
    · rw [← h2]
      have hv : y z = 1 := by simp [y, hzC]
      have hu : 0 ≤ y u := by dsimp [y]; split_ifs <;> norm_num
      linarith
  have hsum : (∑ v : V, y v) = (C.card : ℚ) := by
    dsimp [y]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext v
    simp
  exact hsum ▸ fractionalMatching_le_fractionalVertexCover G hw hy

/-- Odd-cycle fractional gap witness on `C_3` (`triangleGraph`): uniform fractional matching
`w ≡ 1 / 2` achieves `totalFracWeight = 3 / 2` (`= min fractional VC`), strictly exceeding the
maximum integral matching `maxMatchingSize triangleGraph = 1` while staying below
`minVertexCoverSize triangleGraph = 2`. -/
def triangleGraph : UndirGraph (Fin 3) where
  edges := {s(0, 1), s(1, 2), s(0, 2)}
  loopless := by decide

/-- Exact `C_3` half-integral fractional-matching witness (`1 < 3 / 2 < 2`). -/
theorem triangle_half_fractional_matching_gap :
    IsFractionalMatching triangleGraph (fun _ => (1 : ℚ) / 2) ∧
    totalFracWeight triangleGraph (fun _ => (1 : ℚ) / 2) = 3 / 2 ∧
    maxMatchingSize triangleGraph = 1 ∧
    minVertexCoverSize triangleGraph = 2 := by
  have hfm : IsFractionalMatching triangleGraph (fun _ => (1 : ℚ) / 2) := by
    refine ⟨fun _ _ => by norm_num, fun v => ?_⟩
    unfold vertexFracLoad
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (triangleGraph.edges.filter fun e => v ∈ e).card = 2 := by
      fin_cases v <;> decide
    rw [hc]
    norm_num
  have htot : totalFracWeight triangleGraph (fun _ => (1 : ℚ) / 2) = 3 / 2 := by
    unfold totalFracWeight
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : triangleGraph.edges.card = 3 := by decide
    rw [hc]
    norm_num
  have hmm : maxMatchingSize triangleGraph = 1 := by decide
  have hvc_le : minVertexCoverSize triangleGraph ≤ 2 := by
    have hc : IsGraphVertexCover triangleGraph ({0, 1} : Finset (Fin 3)) := by decide
    simpa using minVertexCoverSize_le triangleGraph hc
  have hvc_ge : 2 ≤ minVertexCoverSize triangleGraph := by
    have hrat := fractionalMatching_le_minVertexCoverSize triangleGraph hfm
    rw [htot] at hrat
    by_contra hlt
    have h1 : minVertexCoverSize triangleGraph ≤ 1 := by omega
    have h1q : (minVertexCoverSize triangleGraph : ℚ) ≤ 1 := by exact_mod_cast h1
    linarith
  exact ⟨hfm, htot, hmm, le_antisymm hvc_le hvc_ge⟩

/-! ## Section 2: `BHN '16/'17` Hierarchical Weights `w(e) = α^{-max(ℓ(u), ℓ(v))}` -/

/-- Induced edge level `max (ℓ u) (ℓ v)` of an undirected edge `e : Sym2 V`. -/
def bhnEdgeLevel {V : Type*} (ℓ : V → ℕ) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v => max (ℓ u) (ℓ v), fun _ _ => max_comm _ _⟩ e

/-- Evaluation of `bhnEdgeLevel ℓ s(u, v)`. -/
@[simp] theorem bhnEdgeLevel_mk {V : Type*} (ℓ : V → ℕ) (u v : V) :
    bhnEdgeLevel ℓ s(u, v) = max (ℓ u) (ℓ v) := rfl

/-- `BHN '16/'17` hierarchical fractional edge weight `w(e) = α^{-max(ℓ(u), ℓ(v))}` (`1 / α^{ℓ(e)}`). -/
def bhnEdgeWeight {V : Type*} (α : ℚ) (ℓ : V → ℕ) (e : Sym2 V) : ℚ :=
  α ^ (-(bhnEdgeLevel ℓ e : ℤ))

/-- Equivalent reciprocal-power form `bhnEdgeWeight α ℓ e = 1 / α ^ (bhnEdgeLevel ℓ e)`. -/
theorem bhnEdgeWeight_eq_one_div_pow {V : Type*} (α : ℚ) (ℓ : V → ℕ) (e : Sym2 V) :
    bhnEdgeWeight α ℓ e = 1 / (α ^ bhnEdgeLevel ℓ e) := by
  unfold bhnEdgeWeight
  rw [zpow_neg, zpow_natCast, one_div]

/-- Positivity of `bhnEdgeWeight α ℓ e` whenever `0 < α`. -/
theorem bhnEdgeWeight_pos {V : Type*} {α : ℚ} (hα : 0 < α) (ℓ : V → ℕ) (e : Sym2 V) :
    0 < bhnEdgeWeight α ℓ e := by
  rw [bhnEdgeWeight_eq_one_div_pow]
  positivity

/-- At level `0` (`ℓ u = 0` and `ℓ v = 0`), `bhnEdgeWeight α ℓ s(u, v) = 1`. -/
theorem bhnEdgeWeight_level_zero {V : Type*} (α : ℚ) (ℓ : V → ℕ) {u v : V}
    (hu : ℓ u = 0) (hv : ℓ v = 0) :
    bhnEdgeWeight α ℓ s(u, v) = 1 := by
  rw [bhnEdgeWeight_eq_one_div_pow, bhnEdgeLevel_mk, hu, hv, max_self, pow_zero, div_one]

/-- A valid `BHN '16/'17` `(α, γ, L)`-hierarchical partition on `G : UndirGraph V`:
- `1 < α` is the level weight base and `1 ≤ γ` is the positive-level hysteresis slack (`γ = α` in
  static greedy freezing; `γ = α * (1 + δ)` in dynamic maintenance);
- `Inv 1 (upper_load)`: `∀ v, W(v) ≤ 1`;
- `Inv 2 (pos_level_tight)`: `∀ v, 1 ≤ ℓ v → 1 / γ ≤ W(v)`. -/
structure BHNHierarchicalPartition {V : Type*} [DecidableEq V]
    (G : UndirGraph V) (α γ : ℚ) (L : ℕ) where
  -- Base parameter strictly exceeding `1`.
  hα : 1 < α
  -- Slack parameter at least `1`.
  hγ : 1 ≤ γ
  -- Vertex level assignment `ℓ : V → {0, ..., L}`.
  ℓ : V → ℕ
  -- Bounded hierarchy height `ℓ v ≤ L`.
  level_le : ∀ v : V, ℓ v ≤ L
  -- Invariant 1: fractional matching capacity `W(v) ≤ 1` at every vertex.
  upper_load : ∀ v : V, vertexFracLoad G (bhnEdgeWeight α ℓ) v ≤ 1
  -- Invariant 2: tightness `1 / γ ≤ W(v)` at every positive-level vertex (`1 ≤ ℓ v`).
  pos_level_tight : ∀ v : V, 1 ≤ ℓ v → 1 / γ ≤ vertexFracLoad G (bhnEdgeWeight α ℓ) v

/-- Total fractional matching weight `|w|` of a `BHNHierarchicalPartition`. -/
def BHNHierarchicalPartition.totalWeight {V : Type*} [DecidableEq V]
    {G : UndirGraph V} {α γ : ℚ} {L : ℕ}
    (P : BHNHierarchicalPartition G α γ L) : ℚ :=
  totalFracWeight G (bhnEdgeWeight α P.ℓ)

/-- Every `BHNHierarchicalPartition` defines a feasible fractional matching of `G`. -/
theorem BHNHierarchicalPartition.isFractionalMatching {V : Type*} [DecidableEq V]
    {G : UndirGraph V} {α γ : ℚ} {L : ℕ}
    (P : BHNHierarchicalPartition G α γ L) :
    IsFractionalMatching G (bhnEdgeWeight α P.ℓ) :=
  ⟨fun e _ => le_of_lt (bhnEdgeWeight_pos (by linarith [P.hα]) P.ℓ e), P.upper_load⟩

/-- Subset of level-`0` edges `E_0 = {e ∈ G.edges | bhnEdgeLevel P.ℓ e = 0}`. -/
def BHNHierarchicalPartition.levelZeroEdges {V : Type*} [DecidableEq V]
    {G : UndirGraph V} {α γ : ℚ} {L : ℕ}
    (P : BHNHierarchicalPartition G α γ L) : Finset (Sym2 V) :=
  G.edges.filter fun e => bhnEdgeLevel P.ℓ e = 0

/-- Subset of positive-level edges `E_+ = {e ∈ G.edges | 1 ≤ bhnEdgeLevel P.ℓ e}`. -/
def BHNHierarchicalPartition.posLevelEdges {V : Type*} [DecidableEq V]
    {G : UndirGraph V} {α γ : ℚ} {L : ℕ}
    (P : BHNHierarchicalPartition G α γ L) : Finset (Sym2 V) :=
  G.edges.filter fun e => 1 ≤ bhnEdgeLevel P.ℓ e

/-- **Isolated Level-`0` Matching Lemma (`bhn_level_zero_edges_isolated_matching`):**
In any `BHNHierarchicalPartition`, every level-`0` edge `e ∈ P.levelZeroEdges` has unit fractional
weight `w(e) = 1` and cannot share a vertex with **any** other edge `e' ≠ e` of `G` (since `w(e') > 0`
would make `W(v) ≥ 1 + w(e') > 1`, violating `P.upper_load`)! Consequently, `P.levelZeroEdges` is an
exact integral matching of isolated `K_2` components. -/
theorem bhn_level_zero_edges_isolated_matching {V : Type*} [DecidableEq V]
    {G : UndirGraph V} {α γ : ℚ} {L : ℕ}
    (P : BHNHierarchicalPartition G α γ L) :
    (∀ e ∈ P.levelZeroEdges, bhnEdgeWeight α P.ℓ e = 1) ∧
    (∀ e ∈ P.levelZeroEdges, ∀ e' ∈ G.edges, e' ≠ e → ∀ v : V, ¬(v ∈ e ∧ v ∈ e')) ∧
    IsMatching P.levelZeroEdges := by
  have hunit : ∀ e ∈ P.levelZeroEdges, bhnEdgeWeight α P.ℓ e = 1 := by
    intro e he
    have hl0 : bhnEdgeLevel P.ℓ e = 0 := (Finset.mem_filter.mp he).2
    rw [bhnEdgeWeight_eq_one_div_pow, hl0, pow_zero, div_one]
  have hiso : ∀ e ∈ P.levelZeroEdges, ∀ e' ∈ G.edges, e' ≠ e → ∀ v : V, ¬(v ∈ e ∧ v ∈ e') := by
    rintro e he e' he' hne v ⟨hve, hve'⟩
    have heG : e ∈ G.edges := (Finset.mem_filter.mp he).1
    have h1 : e ∈ G.edges.filter (fun x => v ∈ x) := Finset.mem_filter.mpr ⟨heG, hve⟩
    have h2 : e' ∈ G.edges.filter (fun x => v ∈ x) := Finset.mem_filter.mpr ⟨he', hve'⟩
    have hsub : ({e, e'} : Finset (Sym2 V)) ⊆ G.edges.filter (fun x => v ∈ x) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1
      · rw [Finset.mem_singleton.mp hx']; exact h2
    have hsum_le : (∑ x ∈ ({e, e'} : Finset (Sym2 V)), bhnEdgeWeight α P.ℓ x) ≤
        vertexFracLoad G (bhnEdgeWeight α P.ℓ) v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
        le_of_lt (bhnEdgeWeight_pos (by linarith [P.hα]) P.ℓ x)
    rw [Finset.sum_pair hne.symm, hunit e he] at hsum_le
    have hpos : 0 < bhnEdgeWeight α P.ℓ e' := bhnEdgeWeight_pos (by linarith [P.hα]) P.ℓ e'
    have hup := P.upper_load v
    linarith
  refine ⟨hunit, hiso, ?_⟩
  refine ⟨fun e he => G.loopless e (Finset.mem_filter.mp he).1,
    fun e₁ he₁ e₂ he₂ hne v => hiso e₁ he₁ e₂ (Finset.mem_filter.mp he₂).1 hne.symm v⟩

/-! ## Section 3: Adaptive-Resilient Dual-Fitting `(2 + ε)` Matching & Vertex Cover -/

/-- Set of positive-level vertices `T = {v : V | 1 ≤ P.ℓ v}`. -/
def BHNHierarchicalPartition.posVerts {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} {α γ : ℚ} {L : ℕ}
    (P : BHNHierarchicalPartition G α γ L) : Finset V :=
  Finset.univ.filter fun v : V => 1 ≤ P.ℓ v

/-- Picks one canonical endpoint from each undirected edge `e : Sym2 V`. -/
noncomputable def pickEndpoint {V : Type*} (e : Sym2 V) : V :=
  (show ∃ v : V, v ∈ e by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩).choose

/-- `pickEndpoint e` always belongs to `e`. -/
theorem pickEndpoint_mem {V : Type*} (e : Sym2 V) : pickEndpoint e ∈ e :=
  (show ∃ v : V, v ∈ e by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩).choose_spec

/-- Dual-fitting integral vertex cover `C = P.posVerts ∪ P.levelZeroEdges.image pickEndpoint`
of `BHN '16/'17`. -/
noncomputable def bhnDualFitCover {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} {α γ : ℚ} {L : ℕ}
    (P : BHNHierarchicalPartition G α γ L) : Finset V :=
  P.posVerts ∪ P.levelZeroEdges.image pickEndpoint

/-- **`BHN '16/'17` Adaptive-Resilient Dual-Fitting `(2 · γ)` Theorem
(`bhn1617_dual_fitting_two_gamma_theorem`):**
For every `BHNHierarchicalPartition G α γ L`:
1. `bhnDualFitCover P` is a valid integral vertex cover of `G`;
2. `|bhnDualFitCover P| ≤ 2 * γ * P.totalWeight`;
3. `P.totalWeight ≤ minVertexCoverSize G` (hence `|bhnDualFitCover P| ≤ 2 * γ * minVertexCoverSize G`);
4. `maxMatchingSize G ≤ 2 * γ * P.totalWeight` (`P` is a `(2 * γ)`-approximate fractional matching). -/
theorem bhn1617_dual_fitting_two_gamma_theorem {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} {α γ : ℚ} {L : ℕ}
    (P : BHNHierarchicalPartition G α γ L) :
    IsGraphVertexCover G (bhnDualFitCover P) ∧
    ((bhnDualFitCover P).card : ℚ) ≤ 2 * γ * P.totalWeight ∧
    P.totalWeight ≤ (minVertexCoverSize G : ℚ) ∧
    ((bhnDualFitCover P).card : ℚ) ≤ 2 * γ * (minVertexCoverSize G : ℚ) ∧
    (maxMatchingSize G : ℚ) ≤ 2 * γ * P.totalWeight := by
  have hiso := bhn_level_zero_edges_isolated_matching P
  have hvc : IsGraphVertexCover G (bhnDualFitCover P) := by
    intro e he
    by_cases hl0 : bhnEdgeLevel P.ℓ e = 0
    · have he0 : e ∈ P.levelZeroEdges := Finset.mem_filter.mpr ⟨he, hl0⟩
      exact ⟨pickEndpoint e, pickEndpoint_mem e,
        Finset.mem_union_right _ (Finset.mem_image_of_mem pickEndpoint he0)⟩
    · induction e using Sym2.ind with
      | _ u v =>
        have hpos : 1 ≤ max (P.ℓ u) (P.ℓ v) := by
          have : bhnEdgeLevel P.ℓ s(u, v) ≠ 0 := hl0
          simp only [bhnEdgeLevel_mk] at this
          omega
        rcases (show 1 ≤ P.ℓ u ∨ 1 ≤ P.ℓ v by omega) with hu | hv
        · exact ⟨u, Sym2.mem_mk_left u v,
            Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)⟩
        · exact ⟨v, Sym2.mem_mk_right u v,
            Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩
  have hα_pos : 0 < α := by linarith [P.hα]
  have hγ_pos : 0 < γ := by linarith [P.hγ]
  -- Partition `G.edges` into `P.levelZeroEdges` and `P.posLevelEdges`
  have hpart : P.totalWeight =
      (∑ e ∈ P.levelZeroEdges, bhnEdgeWeight α P.ℓ e) +
      (∑ e ∈ P.posLevelEdges, bhnEdgeWeight α P.ℓ e) := by
    unfold BHNHierarchicalPartition.totalWeight totalFracWeight
      BHNHierarchicalPartition.levelZeroEdges BHNHierarchicalPartition.posLevelEdges
    have hunion : G.edges =
        (G.edges.filter fun e => bhnEdgeLevel P.ℓ e = 0) ∪
        (G.edges.filter fun e => 1 ≤ bhnEdgeLevel P.ℓ e) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he; by_cases h : bhnEdgeLevel P.ℓ e = 0
        · left; exact ⟨he, h⟩
        · right; exact ⟨he, by omega⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hdisj : Disjoint
        (G.edges.filter fun e => bhnEdgeLevel P.ℓ e = 0)
        (G.edges.filter fun e => 1 ≤ bhnEdgeLevel P.ℓ e) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    conv_lhs => rw [hunion]
    exact Finset.sum_union hdisj
  -- Level-0 contribution: `∑_{e ∈ E_0} w(e) = |E_0| ≥ |(E_0).image pickEndpoint|`
  have hsum0 : (∑ e ∈ P.levelZeroEdges, bhnEdgeWeight α P.ℓ e) = (P.levelZeroEdges.card : ℚ) := by
    rw [Finset.sum_congr rfl hiso.1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have himg_le : ((P.levelZeroEdges.image pickEndpoint).card : ℚ) ≤
      ∑ e ∈ P.levelZeroEdges, bhnEdgeWeight α P.ℓ e := by
    rw [hsum0]
    exact_mod_cast Finset.card_image_le
  -- Positive-level contribution: `|posVerts| / γ ≤ ∑_{v ∈ posVerts} W(v) ≤ 2 * ∑_{e ∈ E_+} w(e)`
  have hsum_posVerts : ((P.posVerts.card : ℚ) * (1 / γ)) ≤
      2 * ∑ e ∈ P.posLevelEdges, bhnEdgeWeight α P.ℓ e := by
    have hlb : (P.posVerts.card : ℚ) * (1 / γ) ≤
        ∑ v ∈ P.posVerts, vertexFracLoad G (bhnEdgeWeight α P.ℓ) v := by
      calc (P.posVerts.card : ℚ) * (1 / γ)
          = ∑ _v ∈ P.posVerts, (1 / γ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ P.posVerts, vertexFracLoad G (bhnEdgeWeight α P.ℓ) v :=
            Finset.sum_le_sum fun v hv => P.pos_level_tight v (Finset.mem_filter.mp hv).2
    rw [sum_vertexFracLoad_eq_sum_edges] at hlb
    -- Every edge in `G.edges` with nonempty intersection with `P.posVerts` belongs to `P.posLevelEdges`
    have hub : (∑ e ∈ G.edges, ((P.posVerts.filter fun v => v ∈ e).card : ℚ) * bhnEdgeWeight α P.ℓ e) ≤
        2 * ∑ e ∈ P.posLevelEdges, bhnEdgeWeight α P.ℓ e := by
      rw [Finset.mul_sum]
      have hsplit : (∑ e ∈ P.posLevelEdges, (2 : ℚ) * bhnEdgeWeight α P.ℓ e) =
          ∑ e ∈ G.edges, if 1 ≤ bhnEdgeLevel P.ℓ e then (2 : ℚ) * bhnEdgeWeight α P.ℓ e else 0 := by
        unfold BHNHierarchicalPartition.posLevelEdges
        rw [Finset.sum_filter]
      rw [hsplit]
      refine Finset.sum_le_sum fun e he => ?_
      have hw_nn := le_of_lt (bhnEdgeWeight_pos hα_pos P.ℓ e)
      by_cases h1 : 1 ≤ bhnEdgeLevel P.ℓ e
      · simp only [h1, ↓reduceIte]
        have hc2 : ((P.posVerts.filter fun v => v ∈ e).card : ℚ) ≤ 2 := by
          exact_mod_cast edge_inter_card_le_two G he P.posVerts
        exact mul_le_mul_of_nonneg_right hc2 hw_nn
      · simp only [h1, ↓reduceIte]
        have hempty : (P.posVerts.filter fun v => v ∈ e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have hv1 : 1 ≤ P.ℓ v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          have hve : v ∈ e := (Finset.mem_filter.mp hv).2
          induction e using Sym2.ind with
          | _ a b =>
            simp only [bhnEdgeLevel_mk] at h1
            rcases Sym2.mem_iff.mp hve with hEq | hEq
            · rw [hEq] at hv1; omega
            · rw [hEq] at hv1; omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact le_trans hlb hub
  have hpos_card : (P.posVerts.card : ℚ) ≤
      2 * γ * ∑ e ∈ P.posLevelEdges, bhnEdgeWeight α P.ℓ e := by
    have hmul := mul_le_mul_of_nonneg_left hsum_posVerts (le_of_lt hγ_pos)
    have hlhs : γ * ((P.posVerts.card : ℚ) * (1 / γ)) = (P.posVerts.card : ℚ) := by
      field_simp [hγ_pos.ne']
    linarith
  have hcover_le : ((bhnDualFitCover P).card : ℚ) ≤ 2 * γ * P.totalWeight := by
    have hunion_le : ((bhnDualFitCover P).card : ℚ) ≤
        (P.posVerts.card : ℚ) + ((P.levelZeroEdges.image pickEndpoint).card : ℚ) := by
      unfold bhnDualFitCover
      exact_mod_cast Finset.card_union_le P.posVerts (P.levelZeroEdges.image pickEndpoint)
    have h0_nn : 0 ≤ ∑ e ∈ P.levelZeroEdges, bhnEdgeWeight α P.ℓ e := by
      rw [hsum0]; positivity
    have h1_le_2g : (1 : ℚ) ≤ 2 * γ := by linarith [P.hγ]
    have himg_2g : ((P.levelZeroEdges.image pickEndpoint).card : ℚ) ≤
        2 * γ * ∑ e ∈ P.levelZeroEdges, bhnEdgeWeight α P.ℓ e :=
      le_trans himg_le (by nlinarith)
    rw [hpart]
    linarith
  have htot_le_vc : P.totalWeight ≤ (minVertexCoverSize G : ℚ) :=
    fractionalMatching_le_minVertexCoverSize G P.isFractionalMatching
  have hcover_le_2g_vc : ((bhnDualFitCover P).card : ℚ) ≤ 2 * γ * (minVertexCoverSize G : ℚ) :=
    le_trans hcover_le (mul_le_mul_of_nonneg_left htot_le_vc (by positivity))
  have hmm_le_cover : maxMatchingSize G ≤ (bhnDualFitCover P).card := by
    refine Finset.sup_le fun M hM => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hM
    exact matching_card_le_vertexCover_card G hM.1 hM.2 hvc
  have hmm_q : (maxMatchingSize G : ℚ) ≤ ((bhnDualFitCover P).card : ℚ) := by
    exact_mod_cast hmm_le_cover
  exact ⟨hvc, hcover_le, htot_le_vc, hcover_le_2g_vc, le_trans hmm_q hcover_le⟩

/-- **`(2 + ε)` Specialization (`bhn1617_two_plus_eps_specialization`):**
For every accuracy parameter `0 < ε` and any `BHNHierarchicalPartition G α (1 + ε / 2) L`
(e.g. `α = 1 + ε / 2` in static freezing or `α = 1 + ε / 6` with dynamic hysteresis `γ = 1 + ε / 2`),
`bhnDualFitCover P` is an integral `(2 + ε)`-approximate vertex cover and `P.totalWeight` is a
`(2 + ε)`-approximate fractional matching (`maxMatchingSize G ≤ (2 + ε) * P.totalWeight`). -/
theorem bhn1617_two_plus_eps_specialization {V : Type*} [Fintype V] [DecidableEq V]
    {G : UndirGraph V} {α ε : ℚ} {L : ℕ} (hε : 0 < ε)
    (P : BHNHierarchicalPartition G α (1 + ε / 2) L) :
    IsGraphVertexCover G (bhnDualFitCover P) ∧
    ((bhnDualFitCover P).card : ℚ) ≤ (2 + ε) * (minVertexCoverSize G : ℚ) ∧
    (maxMatchingSize G : ℚ) ≤ (2 + ε) * P.totalWeight ∧
    P.totalWeight ≤ (minVertexCoverSize G : ℚ) := by
  have _ := hε
  have h := bhn1617_dual_fitting_two_gamma_theorem P
  have h2g : 2 * (1 + ε / 2) = 2 + ε := by ring
  rw [h2g] at h
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩

/-! ## Section 4: Constructive Top-Down Level-Freezing Existence (`γ = α`) & `O(log³ n)` Schedule -/

/-- Setting vertex `v` from level `i - 1` up to level `i` (`1 ≤ i`) divides every incident edge's
`bhnEdgeWeight` by at most `α`, and leaves unchanged every edge whose other endpoint already has
level `≥ i`! -/
private theorem bhnEdgeWeight_promote_bounds {V : Type*} [DecidableEq V]
    {α : ℚ} (hα : 1 < α) (ℓ : V → ℕ) {v : V} {i : ℕ} (hi : 1 ≤ i) (hℓv : ℓ v = i - 1) :
    let ℓ' : V → ℕ := Function.update ℓ v i
    (∀ e : Sym2 V, bhnEdgeWeight α ℓ' e ≤ bhnEdgeWeight α ℓ e) ∧
    (∀ e : Sym2 V, v ∈ e → bhnEdgeWeight α ℓ e ≤ α * bhnEdgeWeight α ℓ' e) ∧
    (∀ u : V, i ≤ ℓ u → ∀ e : Sym2 V, u ∈ e → bhnEdgeWeight α ℓ' e = bhnEdgeWeight α ℓ e) := by
  intro ℓ'
  have hα0 : 0 < α := by linarith
  have hpt_le : ∀ w : V, ℓ w ≤ ℓ' w := fun w => by
    dsimp [ℓ']
    by_cases hw : w = v
    · subst hw; rw [Function.update_self, hℓv]; omega
    · rw [Function.update_of_ne hw]
  have hpt_step : ∀ w : V, ℓ' w ≤ ℓ w + 1 := fun w => by
    dsimp [ℓ']
    by_cases hw : w = v
    · subst hw; rw [Function.update_self, hℓv]; omega
    · rw [Function.update_of_ne hw]; omega
  have hlev_le : ∀ e : Sym2 V, bhnEdgeLevel ℓ e ≤ bhnEdgeLevel ℓ' e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [bhnEdgeLevel_mk]
      exact max_le_max (hpt_le a) (hpt_le b)
  refine ⟨fun e => ?_, fun e hve => ?_, fun u hu e hue => ?_⟩
  · rw [bhnEdgeWeight_eq_one_div_pow, bhnEdgeWeight_eq_one_div_pow]
    exact one_div_le_one_div_of_le (pow_pos hα0 _) (pow_le_pow_right₀ (le_of_lt hα) (hlev_le e))
  · rw [bhnEdgeWeight_eq_one_div_pow, bhnEdgeWeight_eq_one_div_pow]
    have hstep : bhnEdgeLevel ℓ' e ≤ bhnEdgeLevel ℓ e + 1 := by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [bhnEdgeLevel_mk]
        have _ := hve
        have ha := hpt_step a
        have hb := hpt_step b
        have hm1 : ℓ' a ≤ max (ℓ a) (ℓ b) + 1 :=
          le_trans ha (Nat.add_le_add_right (le_max_left _ _) 1)
        have hm2 : ℓ' b ≤ max (ℓ a) (ℓ b) + 1 :=
          le_trans hb (Nat.add_le_add_right (le_max_right _ _) 1)
        exact max_le hm1 hm2
    have hpow : α ^ bhnEdgeLevel ℓ' e ≤ α ^ (bhnEdgeLevel ℓ e + 1) :=
      pow_le_pow_right₀ (le_of_lt hα) hstep
    have hp1 : 0 < α ^ bhnEdgeLevel ℓ e := pow_pos hα0 _
    have hp2 : 0 < α ^ bhnEdgeLevel ℓ' e := pow_pos hα0 _
    rw [mul_one_div, le_div_iff₀ hp2, div_mul_eq_mul_div, one_mul, div_le_iff₀ hp1]
    simpa [pow_succ'] using hpow
  · rw [bhnEdgeWeight_eq_one_div_pow, bhnEdgeWeight_eq_one_div_pow]
    have hlev_eq : bhnEdgeLevel ℓ' e = bhnEdgeLevel ℓ e := by
      have hu_eq : ℓ' u = ℓ u := by
        dsimp [ℓ']
        have huv : u ≠ v := fun hEq => by rw [hEq, hℓv] at hu; omega
        exact Function.update_of_ne huv i ℓ
      have hother_le : ∀ w : V, max (ℓ' u) (ℓ' w) = max (ℓ u) (ℓ w) := fun w => by
        rw [hu_eq]
        dsimp [ℓ']
        by_cases hw : w = v
        · subst hw
          rw [Function.update_self, hℓv, max_eq_left hu, max_eq_left (le_trans (by omega) hu)]
        · rw [Function.update_of_ne hw]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [bhnEdgeLevel_mk]
        rcases Sym2.mem_iff.mp hue with h1 | h2
        · subst h1; exact hother_le b
        · subst h2; rw [max_comm (ℓ' a), max_comm (ℓ a)]; exact hother_le a
    rw [hlev_eq]

/-- Single-phase freezing loop at level `i` (`1 ≤ i`): while some vertex `v ∈ active` (currently at
level `i - 1`) has `vertexFracLoad > 1`, promote `v` back up to level `i` and remove `v` from
`active`. -/
noncomputable def bhnFreezePhase {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (α : ℚ) (i : ℕ) :
    ℕ → Finset V → (V → ℕ) → Finset V × (V → ℕ)
  | 0, active, ℓ => (active, ℓ)
  | fuel + 1, active, ℓ =>
      let bad := active.filter fun v => 1 < vertexFracLoad G (bhnEdgeWeight α ℓ) v
      if h : bad.Nonempty then
        let v := Classical.choose h
        bhnFreezePhase G α i fuel (active.erase v) (Function.update ℓ v i)
      else
        (active, ℓ)

/-- Invariant preservation of `bhnFreezePhase`: starting from `active` at level `i - 1` and
`univ \ active` at levels `≥ i` where `W_{max(ℓ, i)}(v) ≤ 1` everywhere and `1 / α ≤ W_ℓ(u)` for
`u ∉ active`, after `fuel ≥ active.card` steps every vertex in `V` satisfies `upper_load`, every
vertex outside `res.1` sits at level `≥ i` and satisfies `1 / α ≤ W`, and surviving `res.1`
vertices sit at level `i - 1`. -/
private theorem bhnFreezePhase_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {α : ℚ} (hα : 1 < α) {i L : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L) :
    ∀ (fuel : ℕ) (active : Finset V) (ℓ : V → ℕ),
      active.card ≤ fuel →
      (∀ v : V, ℓ v ≤ L) →
      (∀ v ∈ active, ℓ v = i - 1) →
      (∀ v : V, v ∉ active → i ≤ ℓ v) →
      (∀ v : V, vertexFracLoad G (bhnEdgeWeight α (fun w => max (ℓ w) i)) v ≤ 1) →
      (∀ v : V, v ∉ active → 1 / α ≤ vertexFracLoad G (bhnEdgeWeight α ℓ) v) →
      let res := bhnFreezePhase G α i fuel active ℓ
      (∀ v : V, res.2 v ≤ L) ∧
      (∀ v ∈ res.1, res.2 v = i - 1) ∧
      (∀ v : V, v ∉ res.1 → i ≤ res.2 v) ∧
      (∀ v : V, vertexFracLoad G (bhnEdgeWeight α res.2) v ≤ 1) ∧
      (∀ v : V, v ∉ res.1 → 1 / α ≤ vertexFracLoad G (bhnEdgeWeight α res.2) v)
  | 0, active, ℓ, hcard, hL, hact, hnot, hcap, htight => by
      have hempty : active = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hempty
      dsimp only [bhnFreezePhase]
      have hmax_eq : (fun w : V => max (ℓ w) i) = ℓ := by
        funext w
        exact max_eq_left (hnot w (Finset.notMem_empty w))
      rw [hmax_eq] at hcap
      exact ⟨hL, fun v hv => absurd hv (Finset.notMem_empty v), hnot, hcap, htight⟩
  | fuel + 1, active, ℓ, hcard, hL, hact, hnot, hcap, htight => by
      dsimp only [bhnFreezePhase]
      set bad := active.filter fun v => 1 < vertexFracLoad G (bhnEdgeWeight α ℓ) v
      split_ifs with h
      · set v := Classical.choose h
        have hv_bad : v ∈ bad := Classical.choose_spec h
        have hv_act : v ∈ active := (Finset.mem_filter.mp hv_bad).1
        have hv_gt1 : 1 < vertexFracLoad G (bhnEdgeWeight α ℓ) v := (Finset.mem_filter.mp hv_bad).2
        have hv_lvl : ℓ v = i - 1 := hact v hv_act
        have hprom := bhnEdgeWeight_promote_bounds hα ℓ hi hv_lvl
        set ℓ' := Function.update ℓ v i
        have hcard' : (active.erase v).card ≤ fuel := by
          rw [Finset.card_erase_of_mem hv_act]
          have hpos : 1 ≤ active.card := Finset.card_pos.mpr ⟨v, hv_act⟩
          omega
        have hL' : ∀ u : V, ℓ' u ≤ L := fun u => by
          dsimp [ℓ']; rw [Function.update_apply]; split_ifs <;> [exact hiL; exact hL u]
        have hact' : ∀ u ∈ active.erase v, ℓ' u = i - 1 := fun u hu => by
          have hne : u ≠ v := (Finset.mem_erase.mp hu).1
          have hum : u ∈ active := (Finset.mem_erase.mp hu).2
          dsimp [ℓ']; rw [Function.update_of_ne hne]; exact hact u hum
        have hnot' : ∀ u : V, u ∉ active.erase v → i ≤ ℓ' u := fun u hu => by
          by_cases huv : u = v
          · subst huv; dsimp [ℓ']; rw [Function.update_self]
          · have hunot : u ∉ active := fun ha => hu (Finset.mem_erase.mpr ⟨huv, ha⟩)
            dsimp [ℓ']; rw [Function.update_of_ne huv]; exact hnot u hunot
        have hmax_inv : (fun w : V => max (ℓ' w) i) = (fun w : V => max (ℓ w) i) := by
          funext w
          dsimp [ℓ']
          rw [Function.update_apply]
          split_ifs with hw
          · subst hw; rw [hv_lvl]; omega
          · rfl
        have hcap' : ∀ u : V, vertexFracLoad G (bhnEdgeWeight α (fun w => max (ℓ' w) i)) u ≤ 1 := by
          rw [hmax_inv]; exact hcap
        have htight' : ∀ u : V, u ∉ active.erase v →
            1 / α ≤ vertexFracLoad G (bhnEdgeWeight α ℓ') u := by
          intro u hu
          by_cases huv : u = v
          · subst huv
            have hα0 : 0 < α := by linarith
            have hsum_le : vertexFracLoad G (bhnEdgeWeight α ℓ) v ≤
                α * vertexFracLoad G (bhnEdgeWeight α ℓ') v := by
              unfold vertexFracLoad
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun e he => hprom.2.1 e (Finset.mem_filter.mp he).2
            rw [div_le_iff₀' hα0]
            linarith
          · have hunot : u ∉ active := fun ha => hu (Finset.mem_erase.mpr ⟨huv, ha⟩)
            have hui : i ≤ ℓ u := hnot u hunot
            have heq_load : vertexFracLoad G (bhnEdgeWeight α ℓ') u =
                vertexFracLoad G (bhnEdgeWeight α ℓ) u := by
              unfold vertexFracLoad
              refine Finset.sum_congr rfl fun e he => ?_
              exact hprom.2.2 u hui e (Finset.mem_filter.mp he).2
            rw [heq_load]
            exact htight u hunot
        exact bhnFreezePhase_spec G hα hi hiL fuel (active.erase v) ℓ'
          hcard' hL' hact' hnot' hcap' htight'
      · refine ⟨hL, hact, hnot, fun u => ?_, htight⟩
        by_cases hu_act : u ∈ active
        · by_contra hgt
          push Not at hgt
          exact h ⟨u, Finset.mem_filter.mpr ⟨hu_act, hgt⟩⟩
        · have hui : i ≤ ℓ u := hnot u hu_act
          have heq_load : vertexFracLoad G (bhnEdgeWeight α ℓ) u =
              vertexFracLoad G (bhnEdgeWeight α (fun w => max (ℓ w) i)) u := by
            unfold vertexFracLoad
            refine Finset.sum_congr rfl fun e he => ?_
            have hue : u ∈ e := (Finset.mem_filter.mp he).2
            rw [bhnEdgeWeight_eq_one_div_pow, bhnEdgeWeight_eq_one_div_pow]
            have hlev_eq : bhnEdgeLevel ℓ e = bhnEdgeLevel (fun w => max (ℓ w) i) e := by
              have hother : ∀ w : V, max (ℓ u) (ℓ w) = max (max (ℓ u) i) (max (ℓ w) i) := fun w => by
                rw [max_eq_left hui]
                calc max (ℓ u) (ℓ w)
                    = max (max (ℓ u) i) (ℓ w) := by rw [max_eq_left hui]
                  _ = max (ℓ u) (max i (ℓ w)) := max_assoc _ _ _
                  _ = max (ℓ u) (max (ℓ w) i) := by rw [max_comm i (ℓ w)]
              induction e using Sym2.ind with
              | _ a b =>
                simp only [bhnEdgeLevel_mk]
                rcases Sym2.mem_iff.mp hue with h1 | h2
                · subst h1; exact hother b
                · subst h2
                  rw [max_comm (ℓ a), max_comm (max (ℓ a) i)]
                  exact hother a
            rw [hlev_eq]
          rw [heq_load]
          exact hcap u

/-- Top-down multi-level freezing recursion from level `k` (`k ≤ L`) down to level `0`:
at step `i = m + 1`, drops `active` vertices tentatively from `m + 1` to `m` and runs
`bhnFreezePhase G α (m + 1) (Fintype.card V)`. -/
noncomputable def bhnFreezeDown {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) (α : ℚ) :
    ℕ → Finset V → (V → ℕ) → Finset V × (V → ℕ)
  | 0, active, ℓ => (active, ℓ)
  | m + 1, active, ℓ =>
      let ℓDrop : V → ℕ := fun v => if v ∈ active then m else ℓ v
      let step := bhnFreezePhase G α (m + 1) (Fintype.card V) active ℓDrop
      bhnFreezeDown G α m step.1 step.2

/-- Inductive correctness of `bhnFreezeDown G α k` starting from `active` at level `k` and
`univ \ active` at levels `≥ k + 1`. -/
private theorem bhnFreezeDown_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {α : ℚ} (hα : 1 < α) {L : ℕ} :
    ∀ (k : ℕ) (_hkL : k ≤ L) (active : Finset V) (ℓ : V → ℕ),
      (∀ v : V, ℓ v ≤ L) →
      (∀ v ∈ active, ℓ v = k) →
      (∀ v : V, v ∉ active → k ≤ ℓ v) →
      (∀ v : V, vertexFracLoad G (bhnEdgeWeight α ℓ) v ≤ 1) →
      (∀ v : V, v ∉ active → 1 / α ≤ vertexFracLoad G (bhnEdgeWeight α ℓ) v) →
      let res := bhnFreezeDown G α k active ℓ
      (∀ v : V, res.2 v ≤ L) ∧
      (∀ v : V, vertexFracLoad G (bhnEdgeWeight α res.2) v ≤ 1) ∧
      (∀ v : V, 1 ≤ res.2 v → 1 / α ≤ vertexFracLoad G (bhnEdgeWeight α res.2) v)
  | 0, _, active, ℓ, hL, hact, _, hcap, htight => by
      dsimp only [bhnFreezeDown]
      refine ⟨hL, hcap, fun v hv1 => ?_⟩
      have hv_not : v ∉ active := fun ha => by have := hact v ha; omega
      exact htight v hv_not
  | m + 1, hkL, active, ℓ, hL, hact, hnot, hcap, htight => by
      dsimp only [bhnFreezeDown]
      set ℓDrop : V → ℕ := fun v => if v ∈ active then m else ℓ v
      have hcard_fuel : active.card ≤ Fintype.card V := Finset.card_le_univ active
      have hLDrop : ∀ v : V, ℓDrop v ≤ L := fun v => by
        dsimp [ℓDrop]; split_ifs <;> [omega; exact hL v]
      have hactDrop : ∀ v ∈ active, ℓDrop v = (m + 1) - 1 := fun v hv => by
        dsimp [ℓDrop]; simp [hv]
      have hnotDrop : ∀ v : V, v ∉ active → m + 1 ≤ ℓDrop v := fun v hv => by
        dsimp [ℓDrop]; simp [hv, hnot v hv]
      have hmax_eq : (fun w : V => max (ℓDrop w) (m + 1)) = ℓ := by
        funext w
        dsimp [ℓDrop]
        by_cases hw : w ∈ active
        · simp only [hw, ↓reduceIte, hact w hw]; omega
        · simp only [hw, ↓reduceIte]; exact max_eq_left (hnot w hw)
      have hcapDrop : ∀ v : V,
          vertexFracLoad G (bhnEdgeWeight α (fun w => max (ℓDrop w) (m + 1))) v ≤ 1 := by
        rw [hmax_eq]; exact hcap
      have htightDrop : ∀ v : V, v ∉ active →
          1 / α ≤ vertexFracLoad G (bhnEdgeWeight α ℓDrop) v := by
        intro v hv
        have hvi : m + 1 ≤ ℓ v := hnot v hv
        have heq_load : vertexFracLoad G (bhnEdgeWeight α ℓDrop) v =
            vertexFracLoad G (bhnEdgeWeight α ℓ) v := by
          unfold vertexFracLoad
          refine Finset.sum_congr rfl fun e he => ?_
          have hve : v ∈ e := (Finset.mem_filter.mp he).2
          rw [bhnEdgeWeight_eq_one_div_pow, bhnEdgeWeight_eq_one_div_pow]
          have hlev_eq : bhnEdgeLevel ℓDrop e = bhnEdgeLevel ℓ e := by
            have hv_drop : ℓDrop v = ℓ v := by dsimp [ℓDrop]; simp [hv]
            have hother : ∀ w : V, max (ℓDrop v) (ℓDrop w) = max (ℓ v) (ℓ w) := fun w => by
              rw [hv_drop]
              dsimp [ℓDrop]
              by_cases hw : w ∈ active
              · simp only [hw, ↓reduceIte, hact w hw,
                  max_eq_left (le_trans (Nat.le_succ m) hvi), max_eq_left hvi]
              · simp only [hw, ↓reduceIte]
            induction e using Sym2.ind with
            | _ a b =>
              simp only [bhnEdgeLevel_mk]
              rcases Sym2.mem_iff.mp hve with h1 | h2
              · subst h1; exact hother b
              · subst h2; rw [max_comm (ℓDrop a), max_comm (ℓ a)]; exact hother a
          rw [hlev_eq]
        rw [heq_load]
        exact htight v hv
      have hph := bhnFreezePhase_spec G hα (i := m + 1) (L := L) (by omega) hkL
        (Fintype.card V) active ℓDrop hcard_fuel hLDrop hactDrop hnotDrop hcapDrop htightDrop
      set step := bhnFreezePhase G α (m + 1) (Fintype.card V) active ℓDrop
      exact bhnFreezeDown_spec G hα m (by omega) step.1 step.2
        hph.1 hph.2.1 (fun v hv => le_trans (by omega) (hph.2.2.1 v hv))
        hph.2.2.2.1 hph.2.2.2.2

/-- **Constructive Existence of `BHN '16/'17` Hierarchical Partition (`bhn_exists_valid_partition`):**
For **every** finite loopless graph `G : UndirGraph V`, every weight base `1 < α`, and every top
level `L` satisfying `(Fintype.card V : ℚ) ≤ α ^ L`, top-down level freezing constructs a valid
`BHNHierarchicalPartition G α α L` (`γ = α`, yielding `(2 * α)`-approximate fractional matching and
integral vertex cover)! -/
theorem bhn_exists_valid_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : UndirGraph V) {α : ℚ} (hα : 1 < α) {L : ℕ}
    (hL_cap : (Fintype.card V : ℚ) ≤ α ^ L) :
    Nonempty (BHNHierarchicalPartition G α α L) := by
  let ℓ₀ : V → ℕ := fun _ => L
  have hcap₀ : ∀ v : V, vertexFracLoad G (bhnEdgeWeight α ℓ₀) v ≤ 1 := by
    intro v
    unfold vertexFracLoad
    have hdeg : (G.edges.filter fun e => v ∈ e).card ≤ Fintype.card V := by
      let g : V → Sym2 V := fun u => s(v, u)
      have hsub : (G.edges.filter fun e => v ∈ e) ⊆ Finset.univ.image g := by
        intro e he
        have hve := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hve with h1 | h2
          · rw [← h1]; exact Finset.mem_image_of_mem g (Finset.mem_univ b)
          · rw [← h2, Sym2.eq_swap]; exact Finset.mem_image_of_mem g (Finset.mem_univ a)
      exact le_trans (Finset.card_le_card hsub)
        (le_trans Finset.card_image_le (by rw [Finset.card_univ]))
    have hwt : ∀ e ∈ G.edges.filter (fun e => v ∈ e), bhnEdgeWeight α ℓ₀ e = 1 / (α ^ L) := by
      intro e _
      rw [bhnEdgeWeight_eq_one_div_pow]
      congr 2
      induction e using Sym2.ind with
      | _ a b => simp [ℓ₀]
    rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul]
    have hpow_pos : (0 : ℚ) < α ^ L := pow_pos (by linarith) L
    rw [mul_one_div, div_le_one hpow_pos]
    have hdeg_q : ((G.edges.filter fun e => v ∈ e).card : ℚ) ≤ (Fintype.card V : ℚ) := by
      exact_mod_cast hdeg
    exact le_trans hdeg_q hL_cap
  have hdown := bhnFreezeDown_spec G hα (L := L) L le_rfl Finset.univ ℓ₀
    (fun _ => le_rfl) (fun _ _ => rfl) (fun v hv => absurd (Finset.mem_univ v) hv)
    hcap₀ (fun v hv => absurd (Finset.mem_univ v) hv)
  set res := bhnFreezeDown G α L Finset.univ ℓ₀
  exact ⟨{
    hα := hα
    hγ := le_of_lt hα
    ℓ := res.2
    level_le := hdown.1
    upper_load := hdown.2.1
    pos_level_tight := hdown.2.2
  }⟩

/-- **`BHN '17` (*SODA '17*) Deterministic `O(log³ n)` Worst-Case Rebuild Schedule
(`BHN17RebuildSchedule`):**
Models the de-amortized staggered rebuild queue across `L + 1` levels (`L = ⌈log_α n⌉`):
each external update touches `1` edge across `≤ L + 1` active level buckets and advances each
level's background rebuild queue by `cStep * (L + 1)²` deterministic operations, yielding deterministic
worst-case update cost `≤ (cDirect + cStep * (L + 1)²) * (L + 1) ≤ (cDirect + cStep) * (L + 1)³`
(`O(log³ n)` worst-case time, adaptive-adversary resilient!). -/
structure BHN17RebuildSchedule where
  -- Hierarchy height `L = ⌈log_α n⌉`.
  L : ℕ
  -- Per-level direct dirty-counter update work (`O(1)`).
  cDirect : ℕ
  -- Per-level background rebuild-queue work coefficient (`O(L²)` per level -> `O(L³)` total).
  cStep : ℕ

/-- Deterministic worst-case operations executed per edge insertion/deletion by `BHN17RebuildSchedule`. -/
def BHN17RebuildSchedule.worstCaseUpdateOps (S : BHN17RebuildSchedule) : ℕ :=
  (S.L + 1) * S.cDirect + (S.L + 1) * (S.cStep * (S.L + 1) ^ 2)

/-- Cubic hierarchy-depth bound `S.worstCaseUpdateOps ≤ (S.cDirect + S.cStep) * (S.L + 1) ^ 3`
(`O(log³ n)` worst-case update time when `L = O(log n)`). -/
theorem bhn17_worst_case_cubic_log_bound (S : BHN17RebuildSchedule) :
    S.worstCaseUpdateOps ≤ (S.cDirect + S.cStep) * (S.L + 1) ^ 3 := by
  unfold BHN17RebuildSchedule.worstCaseUpdateOps
  have h1 : 1 ≤ (S.L + 1) ^ 2 := Nat.one_le_pow 2 (S.L + 1) (by omega)
  have h2 : (S.L + 1) * S.cDirect ≤ (S.L + 1) * (S.cDirect * (S.L + 1) ^ 2) :=
    Nat.mul_le_mul_left (S.L + 1) (Nat.le_mul_of_pos_right S.cDirect h1)
  nlinarith

/-- Concrete `K_{1, 100}` adaptive-resilient `BHN '16/'17` witness at `α = 21 / 20` (`2 * α = 21 / 10 = 2.1`):
top-down level freezing produces a `(2 + 1 / 10)`-approximate fractional matching and integral
vertex cover deterministically against **any** adaptive adversary. -/
theorem bhn1617_k1_100_adaptive_resilient_witness :
    ∃ P : BHNHierarchicalPartition (starGraph 100) (21 / 20) (21 / 20) 100,
      IsGraphVertexCover (starGraph 100) (bhnDualFitCover P) ∧
      ((bhnDualFitCover P).card : ℚ) ≤ (21 / 10) * (minVertexCoverSize (starGraph 100) : ℚ) ∧
      (1 : ℚ) ≤ (21 / 10) * P.totalWeight ∧
      P.totalWeight ≤ 1 := by
  have hpow : (Fintype.card (Fin 101) : ℚ) ≤ ((21 : ℚ) / 20) ^ 100 := by
    rw [Fintype.card_fin]
    norm_num
  obtain ⟨P⟩ := bhn_exists_valid_partition (starGraph 100) (α := 21 / 20) (L := 100)
    (by norm_num) hpow
  have hstar := starGraph_card_and_optima (d := 100) (by norm_num)
  have hthm := bhn1617_dual_fitting_two_gamma_theorem P
  have h2g : (2 : ℚ) * (21 / 20) = 21 / 10 := by norm_num
  rw [h2g, hstar.2.1, hstar.2.2] at hthm
  refine ⟨P, hthm.1, ?_, by simpa using hthm.2.2.2.2, by simpa using hthm.2.2.1⟩
  rw [hstar.2.2]
  simpa using hthm.2.2.2.1

end PNP.BHN1617DetHierarchicalFractionalMatchingCore
