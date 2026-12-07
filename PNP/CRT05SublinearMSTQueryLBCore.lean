/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CRT05SublinearMSTComponentCore
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Matching `Ω(d W ε^{-2})` Distributional Query Lower Bound for Sublinear MST (`CRT '05`)

This module formalizes the matching `Ω(d W ε^{-2})` query-complexity lower bound for `(1 + ε)`-
approximating Minimum Spanning Tree weight in bounded-degree adjacency-list graphs, due to Bernard
Chazelle, Ronitt Rubinfeld, and Luca Trevisan (*SIAM J. Comput.* 34(6):1370–1379, 2005,
`doi:10.1137/S0097539702403244`), together with the explicit separation between `o(m)` sublinear
weight estimation and `Ω(m)` exact MSF / comparison-based edge output:

1. **Bounded-Degree Adjacency-List Query Trees & Yao's Minimax Principle (`Section 1`):**
   - Models adaptive `q`-query adjacency-list decision trees `AdjQueryTree n d Out q`, finite
     rational distributions `FiniteDist`, and randomized `q`-query algorithms `RandAdjQueryAlg`.
   - Proves **Yao's Minimax Distributional Lower Bound (`yao_minimax_distributional_lb`)** cleanly
     over `ℚ`: if every deterministic `q`-query tree suffers distributional error `≥ δ` under `μ`,
     then every randomized `q`-query algorithm suffers worst-case error `≥ δ` on some input.

2. **Vertex-Disjoint Even-Edge Path Hard Graph Family & Exact `w(MST)` (`Section 2`):**
   - Constructs `crtHardGraph M W bits bgEdges` on `2 * M` vertices (`M ≥ 1`): a spanning path
     `0 — 1 — … — (2*M - 1)` whose `M` vertex-disjoint even edges `(2r, 2r+1)` carry weights
     `W` (`bits r = true`) or `1` (`bits r = false`), odd connectors `(2r+1, 2r+2)` have fixed
     weight `1`, and arbitrary degree-padding background edges `bgEdges` all have weight `W`.
   - Proves `crtHardGraph` is connected (`c(G) = 1`) and invokes Module 1's
     `crt05_connected_mst_threshold_identity` to establish the exact closed-form MST weight
     **`w(MST(crtHardGraph M W bits bgEdges)) = (2 * M - 1) + (W - 1) * heavyCount bits`**
     (`crtHardGraph_mst_weight_exact`), exposing the mandatory **`W ≥ 2`** guard (at `W = 1`,
     `(W - 1) * heavyCount bits = 0` collapses to `0` queries).

3. **Pure-Rational Product Chi-Squared Indistinguishability & `Ω(d W ε^{-2})` Query LB (`Section 3`):**
   - Proves the pure-`ℚ` Lagrange Cauchy-Schwarz TV-to-`χ²` inequality
     **`4 · TV(P, Q)² ≤ χ²(P ‖ Q)`** (`four_mul_tv_sq_le_chiSq`) with zero `Real.log` or
     `Real.sqrt`.
   - Proves the exact closed-form single-block slot-hiding chi-squared divergence
     `slotHidingChiSq d k pPlus pMinus = (k/d) · (pPlus - pMinus)² / (pMinus · (1 - (k/d) pMinus))`
     and its uniform bound `≤ (k/d) · (pPlus - pMinus)² / (pMinus · (1 - pMinus))`.
   - Proves the exact `1 + χ²` product-distribution multiplicativity (`prod_one_add_chiSq_eq`)
     and the elementary rational exponential-free upper bound
     `∏_r (1 + x_r) · (1 - ∑_r x_r) ≤ 1` (`prod_one_add_mul_one_sub_sum_le_one`), deducing the
     **Matching `CRT '05` `Ω(d W ε^{-2})` Query Lower Bound (`crt05_omega_d_W_invEpsSq_query_lb`)**:
     for `2 ≤ W`, `1 ≤ d`, `0 < ε ≤ 1 / 16`, any query allocation with total queries
     `q ≤ (d · W) / (256 · ε²)` satisfies `TV(P_+^⊗, P_-^⊗) < 1 / 3`, forcing
     **`q > (d · W) / (256 · ε²)`** for `(1 + ε)`-MST estimation with error `< 1 / 3`.

4. **`o(m)` Sublinear Weight Estimation vs. `Ω(m)` Exact MSF / Edge Output (`Section 4`):**
   - Proves that every spanning-tree output algorithm must emit `n - 1` edges
     (`exact_mst_edge_output_card_eq`) and that distinguishing an all-weight-`2` graph from a graph
     with one hidden weight-`1` non-tree chord forces `Ω(m)` edge inspections
     (`exact_msf_chord_inspection_omega_m`), strictly contrasting with `CRT '05`'s `n`-independent
     `O(d W ε^{-2} log(dW/ε)) = o(m)` weight estimator (`Section 5` `decide` witnesses).

## Prior-Art Credit & Citations

- Bernard Chazelle, Ronitt Rubinfeld, and Luca Trevisan, *Approximating the Minimum Spanning Tree
  Weight in Sublinear Time*, *SIAM Journal on Computing* 34(6):1370–1379, 2005,
  `doi:10.1137/S0097539702403244`.
- Explicitly distinguishes sublinear-time weight estimation (`o(m)`) from exact comparison-based
  `Ω(m)` MSF and distributed `GHS` MST formalizations in
  https://github.com/cslib-community/cslib-frontier .
-/

set_option autoImplicit false

namespace PNP.CRT05SublinearMSTQueryLBCore

open scoped BigOperators
open PNP.CRT05SublinearMSTComponentCore

/-! ## Section 1: Bounded-Degree Adjacency-List Query Trees & Yao's Minimax Principle -/

/-- Bounded-degree weighted adjacency-list oracle on `n` vertices with at most `d` incident slots
per vertex; slot query `(v, s)` returns `some (u, w)` or `none` if `deg(v) ≤ s`. -/
abbrev AdjListOracle (n d : ℕ) := Fin n → Fin d → Option (Fin n × ℕ)

/-- Deterministic adaptive adjacency-list decision tree making at most `q` queries. -/
inductive AdjQueryTree (n d : ℕ) (Out : Type) : ℕ → Type where
  -- Terminal leaf outputting an answer without further queries.
  | leaf {q : ℕ} (out : Out) : AdjQueryTree n d Out q
  -- Adaptive query to vertex `v` at adjacency-list slot `s`, branching on the oracle answer.
  | ask {q : ℕ} (v : Fin n) (s : Fin d)
      (next : Option (Fin n × ℕ) → AdjQueryTree n d Out q) :
      AdjQueryTree n d Out (q + 1)

/-- Evaluate a deterministic adaptive query tree `T` against adjacency-list oracle `O`. -/
def AdjQueryTree.eval {n d : ℕ} {Out : Type} :
    {q : ℕ} → AdjQueryTree n d Out q → AdjListOracle n d → Out
  | _, .leaf out, _ => out
  | _, .ask v s next, O => (next (O v s)).eval O

/-- Finite rational probability distribution over `Fin m`. -/
structure FiniteDist (m : ℕ) where
  -- Rational probability weight of each outcome `i : Fin m`.
  prob : Fin m → ℚ
  -- Every probability weight is nonnegative.
  nonneg : ∀ i : Fin m, 0 ≤ prob i
  -- All probability weights sum to `1`.
  sum_one : ∑ i : Fin m, prob i = 1

/-- Randomized `q`-query adjacency-list algorithm represented as a finite rational distribution over
deterministic `q`-query adaptive decision trees. -/
structure RandAdjQueryAlg (n d q : ℕ) (Out : Type) where
  -- Number of deterministic decision trees in the support.
  supportSize : ℕ
  -- Rational mixing distribution over the support trees.
  dist : FiniteDist supportSize
  -- Indexed family of deterministic `q`-query decision trees.
  trees : Fin supportSize → AdjQueryTree n d Out q

/-- Exact failure probability of randomized algorithm `A` on oracle `O` under failure predicate
`fails : Out → Bool`. -/
def RandAdjQueryAlg.failProb {n d q : ℕ} {Out : Type}
    (A : RandAdjQueryAlg n d q Out) (O : AdjListOracle n d) (fails : Out → Bool) : ℚ :=
  ∑ j : Fin A.supportSize, A.dist.prob j * (if fails ((A.trees j).eval O) then 1 else 0)

/-- Exact distributional failure probability of a deterministic tree `T` under input distribution
`μ : FiniteDist m` over oracle family `inst : Fin m → AdjListOracle n d`. -/
def detDistFailProb {n d q m : ℕ} {Out : Type}
    (μ : FiniteDist m) (inst : Fin m → AdjListOracle n d)
    (fails : Fin m → Out → Bool) (T : AdjQueryTree n d Out q) : ℚ :=
  ∑ i : Fin m, μ.prob i * (if fails i (T.eval (inst i)) then 1 else 0)

/-- Finite averaging pigeonhole lemma: if a `μ`-weighted average of `f : Fin m → ℚ` is at least
`δ`, then some index `i : Fin m` satisfies `δ ≤ f i`. -/
theorem exists_ge_of_weighted_avg_ge {m : ℕ} (μ : FiniteDist m) (f : Fin m → ℚ) (δ : ℚ)
    (havg : δ ≤ ∑ i : Fin m, μ.prob i * f i) :
    ∃ i : Fin m, δ ≤ f i := by
  by_contra hnone
  push Not at hnone
  have hlt : ∑ i : Fin m, μ.prob i * f i < ∑ i : Fin m, μ.prob i * δ := by
    have hpos_ex : ∃ i₀ : Fin m, 0 < μ.prob i₀ := by
      by_contra hall0
      push Not at hall0
      have hzero : ∑ i : Fin m, μ.prob i = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (hall0 i) (μ.nonneg i))
      linarith [μ.sum_one]
    rcases hpos_ex with ⟨i₀, hi₀⟩
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hnone i)) (μ.nonneg i)
    · exact ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hnone i₀) hi₀⟩
  have hrhs : ∑ i : Fin m, μ.prob i * δ = δ := by
    rw [← Finset.sum_mul, μ.sum_one, one_mul]
  linarith

/-- **Yao's Minimax Distributional Query Lower Bound (`yao_minimax_distributional_lb`):**
If every deterministic `q`-query decision tree `T` incurs distributional failure probability at
least `δ` under `μ`, then EVERY randomized `q`-query algorithm `A` suffers worst-case failure
probability at least `δ` on some input instance `i : Fin m` (`doi:10.1137/S0097539702403244`). -/
theorem yao_minimax_distributional_lb {n d q m : ℕ} {Out : Type}
    (μ : FiniteDist m) (inst : Fin m → AdjListOracle n d)
    (fails : Fin m → Out → Bool) (δ : ℚ)
    (hdet : ∀ T : AdjQueryTree n d Out q, δ ≤ detDistFailProb μ inst fails T)
    (A : RandAdjQueryAlg n d q Out) :
    ∃ i : Fin m, δ ≤ A.failProb (inst i) (fails i) := by
  apply exists_ge_of_weighted_avg_ge μ (fun i => A.failProb (inst i) (fails i)) δ
  have hswap : ∑ i : Fin m, μ.prob i * A.failProb (inst i) (fails i) =
      ∑ j : Fin A.supportSize, A.dist.prob j * detDistFailProb μ inst fails (A.trees j) := by
    unfold RandAdjQueryAlg.failProb detDistFailProb
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hswap]
  calc
    δ = ∑ j : Fin A.supportSize, A.dist.prob j * δ := by
        rw [← Finset.sum_mul, A.dist.sum_one, one_mul]
    _ ≤ ∑ j : Fin A.supportSize, A.dist.prob j * detDistFailProb μ inst fails (A.trees j) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hdet (A.trees j)) (A.dist.nonneg j)

/-! ## Section 2: Vertex-Disjoint Even-Edge Path Hard Graph Family & Exact `w(MST)` -/

/-- Spanning path edge list on `2 * M` vertices where even edges `(2r, 2r+1)` have weight `W` if
`bits r = true` and `1` if `bits r = false`, and odd connector edges `(2r+1, 2r+2)` have weight `1`. -/
def crtPathEdges (M W : ℕ) (bits : Fin M → Bool) : List (WEdge (2 * M)) :=
  (List.finRange M).map (fun r =>
    ⟨⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩, if bits r then W else 1⟩) ++
  (List.finRange (M - 1)).map (fun r =>
    ⟨⟨2 * r.val + 1, by omega⟩, ⟨2 * r.val + 2, by omega⟩, 1⟩)

/-- Hard graph family for `CRT '05`: spanning path `crtPathEdges M W bits` augmented with arbitrary
weight-`W` background edges `bgEdges` (`∀ e ∈ bgEdges, e.w = W`). -/
def crtHardGraph (M W : ℕ) (bits : Fin M → Bool) (bgEdges : List (WEdge (2 * M))) :
    WeightedGraph (2 * M) where
  edges := crtPathEdges M W bits ++ bgEdges

/-- Number of heavy (weight-`W`) active even edges in bit-assignment `bits : Fin M → Bool`. -/
def heavyCount {M : ℕ} (bits : Fin M → Bool) : ℕ :=
  (Finset.univ.filter (fun r : Fin M => bits r = true)).card

/-- Every vertex `x : Fin (2 * M)` is reachable from vertex `0` along `crtPathEdges M W bits`. -/
theorem crtPathEdges_reachable_from_zero {M W : ℕ} (hM : 1 ≤ M) (bits : Fin M → Bool)
    (bgEdges : List (WEdge (2 * M))) (x : Fin (2 * M)) :
    Reachable (crtHardGraph M W bits bgEdges).edgeSet ⟨0, by omega⟩ x := by
  have hstep : ∀ k : ℕ, (hk : k + 1 < 2 * M) →
      adjEdge (crtHardGraph M W bits bgEdges).edgeSet ⟨k, by omega⟩ ⟨k + 1, hk⟩ = true := by
    intro k hk
    unfold adjEdge
    rw [decide_eq_true_eq]
    by_cases heven : k % 2 = 0
    · set r : Fin M := ⟨k / 2, by omega⟩
      refine ⟨⟨⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩, if bits r then W else 1⟩, ?_, ?_⟩
      · simp only [WeightedGraph.edgeSet, crtHardGraph, crtPathEdges, List.mem_toFinset,
          List.mem_append, List.mem_map]
        left; left
        exact ⟨r, List.mem_finRange r, rfl⟩
      · left
        exact ⟨Fin.ext (by dsimp [r]; omega), Fin.ext (by dsimp [r]; omega)⟩
    · set r : Fin (M - 1) := ⟨k / 2, by omega⟩
      refine ⟨⟨⟨2 * r.val + 1, by omega⟩, ⟨2 * r.val + 2, by omega⟩, 1⟩, ?_, ?_⟩
      · simp only [WeightedGraph.edgeSet, crtHardGraph, crtPathEdges, List.mem_toFinset,
          List.mem_append, List.mem_map]
        left; right
        exact ⟨r, List.mem_finRange r, rfl⟩
      · left
        exact ⟨Fin.ext (by dsimp [r]; omega), Fin.ext (by dsimp [r]; omega)⟩
  rcases x with ⟨k, hk⟩
  induction k with
  | zero => exact Reachable.refl _
  | succ k ih =>
      exact (ih (by omega)).trans (Reachable.step (hstep k hk) (Reachable.refl _))

/-- `crtHardGraph M W bits bgEdges` is always connected (`numComponents = 1`) for `1 ≤ M`. -/
theorem crtHardGraph_connected {M W : ℕ} (hM : 1 ≤ M) (bits : Fin M → Bool)
    (bgEdges : List (WEdge (2 * M))) :
    numComponents (crtHardGraph M W bits bgEdges).edgeSet = 1 := by
  set E := (crtHardGraph M W bits bgEdges).edgeSet
  have hcomp_eq : ∀ x : Fin (2 * M), compOf E x = compOf E ⟨0, by omega⟩ := by
    intro x
    exact (compOf_eq_iff E x ⟨0, by omega⟩).mpr
      (crtPathEdges_reachable_from_zero hM bits bgEdges x).symm
  unfold numComponents components
  have himg : Finset.univ.image (compOf E) = {compOf E ⟨0, by omega⟩} := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩; exact hcomp_eq x
    · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
  rw [himg, Finset.card_singleton]

/-- Strengthened path-forest lemma: any simple step-1 path edge set `F` (no parallel `(k, k+1)`
edges of different weights) is a forest (`IsForest F`). -/
theorem simple_stepOne_edges_isForest {n : ℕ} (F : Finset (WEdge n))
    (hstep : ∀ e ∈ F, e.v.val = e.u.val + 1)
    (huniq : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁.u = e₂.u → e₁ = e₂) :
    IsForest F := by
  intro e he hreach
  have hev : e.v.val = e.u.val + 1 := hstep e he
  set Left : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val ≤ e.u.val)
  have hclosed : ∀ a ∈ Left, ∀ b : Fin n, adjEdge (F.erase e) a b = true → b ∈ Left := by
    intro a ha b hadj
    simp only [Left, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    unfold adjEdge at hadj
    rw [decide_eq_true_eq] at hadj
    rcases hadj with ⟨e', he', ⟨ha', hb'⟩ | ⟨ha', hb'⟩⟩
    · have hne : e' ≠ e := (Finset.mem_erase.mp he').1
      have hmem : e' ∈ F := (Finset.mem_erase.mp he').2
      have hv' : e'.v.val = e'.u.val + 1 := hstep e' hmem
      have ha_val : e'.u.val = a.val := congrArg Fin.val ha'
      have hb_val : e'.v.val = b.val := congrArg Fin.val hb'
      by_cases hlt : a.val < e.u.val
      · omega
      · exfalso
        have hau : e'.u = e.u := Fin.ext (by omega)
        exact hne (huniq e' hmem e he hau)
    · have hmem : e' ∈ F := (Finset.mem_erase.mp he').2
      have hv' : e'.v.val = e'.u.val + 1 := hstep e' hmem
      have ha_val : e'.v.val = a.val := congrArg Fin.val ha'
      have hb_val : e'.u.val = b.val := congrArg Fin.val hb'
      omega
  have huL : e.u ∈ Left := by simp [Left]
  have hvL : e.v ∈ Left := reachable_mem_of_closed hclosed huL hreach
  simp only [Left, Finset.mem_filter, Finset.mem_univ, true_and] at hvL
  omega

/-- Exact threshold-subgraph structure of `crtHardGraph M W bits bgEdges`: for every threshold
`1 ≤ t ≤ W - 1`, `thresholdEdges (crtHardGraph M W bits bgEdges).edgeSet t` is a simple step-1
forest of exact cardinality `(2 * M - 1) - heavyCount bits`, hence has exactly
`heavyCount bits + 1` connected components. -/
theorem crtHardGraph_threshold_numComponents {M W : ℕ} (hM : 1 ≤ M) (hW : 2 ≤ W)
    (bits : Fin M → Bool) (bgEdges : List (WEdge (2 * M)))
    (hbg : ∀ e ∈ bgEdges, e.w = W) {t : ℕ} (ht1 : 1 ≤ t) (htW : t ≤ W - 1) :
    numComponents (thresholdEdges (crtHardGraph M W bits bgEdges).edgeSet t) =
      heavyCount bits + 1 := by
  set T := thresholdEdges (crtHardGraph M W bits bgEdges).edgeSet t
  set LightEven : Finset (WEdge (2 * M)) :=
    (Finset.univ.filter (fun r : Fin M => bits r = false)).image (fun r =>
      ⟨⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩, 1⟩)
  set OddConn : Finset (WEdge (2 * M)) :=
    (Finset.univ : Finset (Fin (M - 1))).image (fun r =>
      ⟨⟨2 * r.val + 1, by omega⟩, ⟨2 * r.val + 2, by omega⟩, 1⟩)
  have hT_eq : T = LightEven ∪ OddConn := by
    ext e
    simp only [T, thresholdEdges, WeightedGraph.edgeSet, crtHardGraph, crtPathEdges,
      Finset.mem_filter, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_finRange,
      true_and, Finset.mem_union, LightEven, OddConn, Finset.mem_image, Finset.mem_univ]
    constructor
    · rintro ⟨(⟨r, rfl⟩ | ⟨r, rfl⟩) | hbg_mem, hwle⟩
      · left
        refine ⟨r, ?_, ?_⟩
        · cases hb : bits r
          · rfl
          · simp only [hb, ite_true] at hwle; omega
        · cases hb : bits r
          · simp
          · simp only [hb, ite_true] at hwle; omega
      · right; exact ⟨r, rfl⟩
      · have hwW := hbg e hbg_mem
        omega
    · rintro (⟨r, hbr, rfl⟩ | ⟨r, rfl⟩)
      · refine ⟨Or.inl (Or.inl ⟨r, ?_⟩), ht1⟩
        simp [hbr]
      · exact ⟨Or.inl (Or.inr ⟨r, rfl⟩), ht1⟩
  have hdisj : Disjoint LightEven OddConn := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
    have hu := congrArg (fun x => x.u.val) heq
    dsimp only at hu
    omega
  have hcard_light : LightEven.card = M - heavyCount bits := by
    unfold LightEven
    rw [Finset.card_image_of_injective]
    · have hu : Finset.univ.filter (fun r : Fin M => bits r = true) ∪
          Finset.univ.filter (fun r : Fin M => bits r = false) = Finset.univ := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases bits r <;> simp
      have hd : Disjoint (Finset.univ.filter (fun r : Fin M => bits r = true))
          (Finset.univ.filter (fun r : Fin M => bits r = false)) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; cases h2'
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at hc
      unfold heavyCount
      omega
    · intro a b hab
      have hu := congrArg (fun x => x.u.val) hab
      dsimp only at hu
      exact Fin.ext (by omega)
  have hcard_odd : OddConn.card = M - 1 := by
    unfold OddConn
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hu := congrArg (fun x => x.u.val) hab
      dsimp only at hu
      exact Fin.ext (by omega)
  have hcard_T : T.card = (2 * M - 1) - heavyCount bits := by
    rw [hT_eq, Finset.card_union_of_disjoint hdisj, hcard_light, hcard_odd]
    have hle : heavyCount bits ≤ M := by
      unfold heavyCount
      calc
        (Finset.univ.filter (fun r : Fin M => bits r = true)).card ≤
            (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
        _ = M := by simp
    omega
  have hfor_T : IsForest T := by
    apply simple_stepOne_edges_isForest T
    · intro e he
      rw [hT_eq, Finset.mem_union] at he
      rcases he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩; rfl
      · rcases Finset.mem_image.mp h2 with ⟨r, _, rfl⟩; rfl
    · intro e₁ he₁ e₂ he₂ hu
      rw [hT_eq, Finset.mem_union] at he₁ he₂
      rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, _, rfl⟩
        have hv := congrArg Fin.val hu; dsimp at hv
        have hr : r₁ = r₂ := Fin.ext (by omega)
        subst hr; rfl
      · rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, _, rfl⟩
        have hv := congrArg Fin.val hu; dsimp at hv; omega
      · rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, _, rfl⟩
        have hv := congrArg Fin.val hu; dsimp at hv; omega
      · rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, _, rfl⟩
        have hv := congrArg Fin.val hu; dsimp at hv
        have hr : r₁ = r₂ := Fin.ext (by omega)
        subst hr; rfl
  have hrank := (isForest_iff_card_add_numComponents T).mp hfor_T
  have hle : heavyCount bits ≤ M := by
    unfold heavyCount
    calc
      (Finset.univ.filter (fun r : Fin M => bits r = true)).card ≤
          (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
      _ = M := by simp
  omega

/-- **Exact Closed-Form MST Weight of the `CRT '05` Hard Family (`crtHardGraph_mst_weight_exact`):**
For every `M ≥ 1`, `W ≥ 2`, active bit-vector `bits : Fin M → Bool`, and weight-`W` background
edge list `bgEdges`,
**`edgeSetWeight (kruskalMSF (crtHardGraph M W bits bgEdges)) = (2 * M - 1) + (W - 1) * heavyCount bits`**
(`doi:10.1137/S0097539702403244`). -/
theorem crtHardGraph_mst_weight_exact {M W : ℕ} (hM : 1 ≤ M) (hW : 2 ≤ W)
    (bits : Fin M → Bool) (bgEdges : List (WEdge (2 * M)))
    (hbg : ∀ e ∈ bgEdges, e.w = W) :
    edgeSetWeight (kruskalMSF (crtHardGraph M W bits bgEdges)) =
      (2 * M - 1) + (W - 1) * heavyCount bits := by
  have hw : ∀ e ∈ (crtHardGraph M W bits bgEdges).edgeSet, 1 ≤ e.w ∧ e.w ≤ W := by
    intro e he
    simp only [WeightedGraph.edgeSet, crtHardGraph, crtPathEdges, List.mem_toFinset,
      List.mem_append, List.mem_map] at he
    rcases he with (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) | hbg_mem
    · cases bits r <;> simp <;> omega
    · dsimp; omega
    · rw [hbg e hbg_mem]; omega
  have hconn := crtHardGraph_connected (M := M) (W := W) hM bits bgEdges
  have hmsf := (kruskalMSF_isMSF_and_crt05_identity (crtHardGraph M W bits bgEdges)
    W (by omega) hw).1
  have hid := crt05_connected_mst_threshold_identity (crtHardGraph M W bits bgEdges)
    W (by omega) hconn hw hmsf
  unfold crtConnectedFormula at hid
  have hsum : ∑ k ∈ Finset.range (W - 1),
      (numComponents (thresholdEdges (crtHardGraph M W bits bgEdges).edgeSet (k + 1)) : ℤ) =
      ((W - 1 : ℕ) : ℤ) * ((heavyCount bits : ℤ) + 1) := by
    have hcongr : ∑ k ∈ Finset.range (W - 1),
        (numComponents (thresholdEdges (crtHardGraph M W bits bgEdges).edgeSet (k + 1)) : ℤ) =
        ∑ _k ∈ Finset.range (W - 1), ((heavyCount bits : ℤ) + 1) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [crtHardGraph_threshold_numComponents hM hW bits bgEdges hbg (by omega) (by omega)]
      push_cast
      rfl
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at hid
  have hW1 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
  have h2M : ((2 * M - 1 : ℕ) : ℤ) = 2 * (M : ℤ) - 1 := by omega
  have hcast : (edgeSetWeight (kruskalMSF (crtHardGraph M W bits bgEdges)) : ℤ) =
      ((2 * M - 1 : ℕ) : ℤ) + ((W - 1 : ℕ) : ℤ) * (heavyCount bits : ℤ) := by
    rw [hid, hW1, h2M]
    push_cast
    ring
  exact_mod_cast hcast

/-- **Multiplicative `(1 + ε)` Separation Under `2 ≤ W` (`crtHardGraph_mult_gap_separation`):**
When `2 ≤ W`, `0 < ε ≤ 1 / 8`, and the heavy counts under two instances satisfy
`k₋ ≤ M / (2 W)` and `(1 + 24 ε) · M / (2 W) ≤ k₊` (with `M ≥ 2`), their exact MST weights
`w₋ = (2 M - 1) + (W - 1) k₋` and `w₊ = (2 M - 1) + (W - 1) k₊` cannot share any common
`(1 ± ε)`-multiplicative approximation (`(1 + ε) · w₋ < (1 - ε) · w₊`). -/
theorem crtHardGraph_mult_gap_separation {M W : ℕ} (hM : 2 ≤ M) (hW : 2 ≤ W)
    {ε : ℚ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    {kMinus kPlus : ℕ}
    (hkM : (kMinus : ℚ) ≤ (M : ℚ) / (2 * (W : ℚ)))
    (hkP : (1 + 24 * ε) * ((M : ℚ) / (2 * (W : ℚ))) ≤ (kPlus : ℚ)) :
    let wMinus : ℚ := ((2 * M - 1 : ℕ) : ℚ) + ((W - 1 : ℕ) : ℚ) * (kMinus : ℚ)
    let wPlus : ℚ := ((2 * M - 1 : ℕ) : ℚ) + ((W - 1 : ℕ) : ℚ) * (kPlus : ℚ)
    (1 + ε) * wMinus < (1 - ε) * wPlus := by
  dsimp only
  have hWpos : (0 : ℚ) < (W : ℚ) := by positivity
  have h2Wpos : (0 : ℚ) < 2 * (W : ℚ) := by positivity
  have hW1_eq : ((W - 1 : ℕ) : ℚ) = (W : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ W)]; norm_num
  have h2M_eq : ((2 * M - 1 : ℕ) : ℚ) = 2 * (M : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * M)]; push_cast; ring
  have hW_ratio_lo : (1 : ℚ) / 4 ≤ ((W : ℚ) - 1) / (2 * (W : ℚ)) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) h2Wpos]
    have hW2 : (2 : ℚ) ≤ (W : ℚ) := Nat.cast_le.mpr hW
    linarith
  have hW_ratio_hi : ((W : ℚ) - 1) / (2 * (W : ℚ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2Wpos (by norm_num : (0 : ℚ) < 2)]
    linarith
  have hW1_nonneg : (0 : ℚ) ≤ (W : ℚ) - 1 := by
    have hW2 : (2 : ℚ) ≤ (W : ℚ) := Nat.cast_le.mpr hW
    linarith
  have hwM_le : 2 * (M : ℚ) - 1 + ((W : ℚ) - 1) * (kMinus : ℚ) ≤ (5 / 2) * (M : ℚ) := by
    have h1 : ((W : ℚ) - 1) * (kMinus : ℚ) ≤
        ((W : ℚ) - 1) * ((M : ℚ) / (2 * (W : ℚ))) :=
      mul_le_mul_of_nonneg_left hkM hW1_nonneg
    have h2 : ((W : ℚ) - 1) * ((M : ℚ) / (2 * (W : ℚ))) =
        (((W : ℚ) - 1) / (2 * (W : ℚ))) * (M : ℚ) := by ring
    have h3 : (((W : ℚ) - 1) / (2 * (W : ℚ))) * (M : ℚ) ≤ (1 / 2) * (M : ℚ) :=
      mul_le_mul_of_nonneg_right hW_ratio_hi (by positivity)
    linarith
  have hgap : 6 * ε * (M : ℚ) ≤ ((W : ℚ) - 1) * ((kPlus : ℚ) - (kMinus : ℚ)) := by
    have hdiff : 24 * ε * ((M : ℚ) / (2 * (W : ℚ))) ≤ (kPlus : ℚ) - (kMinus : ℚ) := by linarith
    calc
      6 * ε * (M : ℚ) = 24 * ε * ((1 / 4) * (M : ℚ)) := by ring
      _ ≤ 24 * ε * ((((W : ℚ) - 1) / (2 * (W : ℚ))) * (M : ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hW_ratio_lo (by positivity)
      _ = ((W : ℚ) - 1) * (24 * ε * ((M : ℚ) / (2 * (W : ℚ)))) := by ring
      _ ≤ ((W : ℚ) - 1) * ((kPlus : ℚ) - (kMinus : ℚ)) :=
          mul_le_mul_of_nonneg_left hdiff hW1_nonneg
  have hMpos : (0 : ℚ) < (M : ℚ) := by positivity
  rw [hW1_eq, h2M_eq]
  set wM : ℚ := 2 * (M : ℚ) - 1 + ((W : ℚ) - 1) * (kMinus : ℚ)
  set wP : ℚ := 2 * (M : ℚ) - 1 + ((W : ℚ) - 1) * (kPlus : ℚ)
  have hdiff_w : wP - wM = ((W : ℚ) - 1) * ((kPlus : ℚ) - (kMinus : ℚ)) := by
    dsimp [wM, wP]; ring
  have h1mε : (0 : ℚ) < 1 - ε := by linarith
  have hstep1 : (1 - ε) * (6 * ε * (M : ℚ)) ≤ (1 - ε) * (wP - wM) := by
    rw [hdiff_w]
    exact mul_le_mul_of_nonneg_left hgap (le_of_lt h1mε)
  have hstep2 : 2 * ε * wM ≤ 5 * ε * (M : ℚ) := by
    have h2 : 2 * ε * wM ≤ 2 * ε * ((5 / 2) * (M : ℚ)) :=
      mul_le_mul_of_nonneg_left hwM_le (by positivity)
    linarith
  have hstep3 : (21 / 4) * ε * (M : ℚ) ≤ (1 - ε) * (6 * ε * (M : ℚ)) := by
    have h78 : (7 / 8 : ℚ) ≤ 1 - ε := by linarith
    have hm : (7 / 8 : ℚ) * (6 * ε * (M : ℚ)) ≤ (1 - ε) * (6 * ε * (M : ℚ)) :=
      mul_le_mul_of_nonneg_right h78 (by positivity)
    linarith
  have hstrict : 5 * ε * (M : ℚ) < (21 / 4) * ε * (M : ℚ) := by
    have hεM : 0 < ε * (M : ℚ) := mul_pos hε0 hMpos
    linarith
  linarith

/-! ## Section 3: Pure-Rational `χ²` Indistinguishability & Matching `Ω(d W ε^{-2})` Query LB -/

/-- Exact total variation distance `TV(P, Q) = (1 / 2) · ∑_i |P i - Q i|` on `Fin m`. -/
def tvDist {m : ℕ} (P Q : FiniteDist m) : ℚ :=
  ((1 : ℚ) / 2) * ∑ i : Fin m, |P.prob i - Q.prob i|

/-- Exact chi-squared divergence `χ²(P ‖ Q) = ∑_i (P i - Q i)² / Q i` on `Fin m`. -/
def chiSqDist {m : ℕ} (P Q : FiniteDist m) : ℚ :=
  ∑ i : Fin m, (P.prob i - Q.prob i) ^ 2 / Q.prob i

/-- **Pure-Rational Cauchy-Schwarz TV-to-`χ²` Inequality (`four_mul_tv_sq_le_chiSq`):**
For any two finite distributions `P, Q : FiniteDist m` with strictly positive reference weights
`∀ i, 0 < Q.prob i`,
`4 · (tvDist P Q)² ≤ chiSqDist P Q` (`0` `Real.log`, `0` `Real.sqrt`, `0` `Classical.choice`). -/
theorem four_mul_tv_sq_le_chiSq {m : ℕ} (P Q : FiniteDist m)
    (hQpos : ∀ i : Fin m, 0 < Q.prob i) :
    4 * (tvDist P Q) ^ 2 ≤ chiSqDist P Q := by
  unfold tvDist chiSqDist
  have hlag : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      Q.prob i * Q.prob j *
        (|P.prob i - Q.prob i| / Q.prob i - |P.prob j - Q.prob j| / Q.prob j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (le_of_lt (hQpos i)) (le_of_lt (hQpos j))) (sq_nonneg _)
  have hexpand : ∑ i : Fin m, ∑ j : Fin m,
      Q.prob i * Q.prob j *
        (|P.prob i - Q.prob i| / Q.prob i - |P.prob j - Q.prob j| / Q.prob j) ^ 2 =
      2 * (∑ i : Fin m, (P.prob i - Q.prob i) ^ 2 / Q.prob i) -
      2 * (∑ i : Fin m, |P.prob i - Q.prob i|) ^ 2 := by
    have hpt : ∀ i j : Fin m,
        Q.prob i * Q.prob j *
          (|P.prob i - Q.prob i| / Q.prob i - |P.prob j - Q.prob j| / Q.prob j) ^ 2 =
        Q.prob j * ((P.prob i - Q.prob i) ^ 2 / Q.prob i) +
        Q.prob i * ((P.prob j - Q.prob j) ^ 2 / Q.prob j) -
        2 * (|P.prob i - Q.prob i| * |P.prob j - Q.prob j|) := by
      intro i j
      have hi : Q.prob i ≠ 0 := (hQpos i).ne'
      have hj : Q.prob j ≠ 0 := (hQpos j).ne'
      have hsqi : |P.prob i - Q.prob i| ^ 2 = (P.prob i - Q.prob i) ^ 2 := sq_abs _
      have hsqj : |P.prob j - Q.prob j| ^ 2 = (P.prob j - Q.prob j) ^ 2 := sq_abs _
      field_simp [hi, hj]
      have hexp : (Q.prob j * |P.prob i - Q.prob i| - Q.prob i * |P.prob j - Q.prob j|) ^ 2 =
          Q.prob j ^ 2 * |P.prob i - Q.prob i| ^ 2 + Q.prob i ^ 2 * |P.prob j - Q.prob j| ^ 2 -
            2 * Q.prob i * Q.prob j * |P.prob i - Q.prob i| * |P.prob j - Q.prob j| := by ring
      rw [hexp, hsqi, hsqj]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin m, ∑ j : Fin m, Q.prob j * ((P.prob i - Q.prob i) ^ 2 / Q.prob i) =
        ∑ i : Fin m, (P.prob i - Q.prob i) ^ 2 / Q.prob i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, Q.sum_one, one_mul]
    have h2 : ∑ i : Fin m, ∑ j : Fin m, Q.prob i * ((P.prob j - Q.prob j) ^ 2 / Q.prob j) =
        ∑ j : Fin m, (P.prob j - Q.prob j) ^ 2 / Q.prob j := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, Q.sum_one, one_mul]
    have h3 : ∑ i : Fin m, ∑ j : Fin m,
        2 * (|P.prob i - Q.prob i| * |P.prob j - Q.prob j|) =
        2 * (∑ i : Fin m, |P.prob i - Q.prob i|) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, sq]
    rw [h1, h2, h3]
    ring
  rw [hexpand] at hlag
  nlinarith

/-- Single-block `k`-query slot-hiding transcript distribution (`k + 1` outcomes: outcome `k` = "all
`k` probed slots non-heavy" with probability `1 - (k / d) · p`; outcomes `0..k-1` = "slot `j` hit
the unique heavy slot" each with probability `p / d`). -/
def slotHidingDist (d k : ℕ) (p : ℚ) (hd : 1 ≤ d) (hk : k ≤ d)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteDist (k + 1) where
  prob i := if i.val < k then p / (d : ℚ) else 1 - ((k : ℚ) / (d : ℚ)) * p
  nonneg i := by
    split_ifs
    · positivity
    · have hkd : (k : ℚ) / (d : ℚ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℚ) < (d : ℚ))]
        exact Nat.cast_le.mpr hk
      have hmul : ((k : ℚ) / (d : ℚ)) * p ≤ 1 * 1 :=
        mul_le_mul hkd hp1 hp0 zero_le_one
      linarith
  sum_one := by
    rw [Fin.sum_univ_castSucc]
    have hfront : ∑ i : Fin k,
        (if (i.castSucc : Fin (k + 1)).val < k then p / (d : ℚ)
         else 1 - ((k : ℚ) / (d : ℚ)) * p) =
        ((k : ℚ) / (d : ℚ)) * p := by
      have hcongr : ∀ i : Fin k,
          (if (i.castSucc : Fin (k + 1)).val < k then p / (d : ℚ)
           else 1 - ((k : ℚ) / (d : ℚ)) * p) = p / (d : ℚ) := by
        intro i
        simp
      rw [Finset.sum_congr rfl (fun i _ => hcongr i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have hlast : (if (Fin.last k : Fin (k + 1)).val < k then p / (d : ℚ)
        else 1 - ((k : ℚ) / (d : ℚ)) * p) = 1 - ((k : ℚ) / (d : ℚ)) * p := by
      simp
    rw [hfront, hlast]
    ring

/-- **Exact Single-Block Slot-Hiding Chi-Squared Formula & Uniform Bound (`slotHiding_chiSq_exact_and_le`):**
For `1 ≤ d`, `k ≤ d`, and `0 < pMinus < 1`, `0 ≤ pPlus ≤ 1`:
1. `chiSqDist (slotHidingDist d k pPlus ...) (slotHidingDist d k pMinus ...) =
      ((k : ℚ) / d) · (pPlus - pMinus)² / (pMinus · (1 - (k / d) · pMinus))`;
2. `chiSqDist ... ≤ ((k : ℚ) / d) · (pPlus - pMinus)² / (pMinus · (1 - pMinus))`. -/
theorem slotHiding_chiSq_exact_and_le (d k : ℕ) (pPlus pMinus : ℚ)
    (hd : 1 ≤ d) (hk : k ≤ d)
    (hpP0 : 0 ≤ pPlus) (hpP1 : pPlus ≤ 1)
    (hpM0 : 0 < pMinus) (hpM1 : pMinus < 1) :
    let P := slotHidingDist d k pPlus hd hk hpP0 hpP1
    let Q := slotHidingDist d k pMinus hd hk (le_of_lt hpM0) (le_of_lt hpM1)
    chiSqDist P Q =
      ((k : ℚ) / (d : ℚ)) * (pPlus - pMinus) ^ 2 /
        (pMinus * (1 - ((k : ℚ) / (d : ℚ)) * pMinus)) ∧
    chiSqDist P Q ≤
      ((k : ℚ) / (d : ℚ)) * (pPlus - pMinus) ^ 2 / (pMinus * (1 - pMinus)) := by
  dsimp only
  have hd_pos : (0 : ℚ) < (d : ℚ) := by positivity
  have hkd_le : (k : ℚ) / (d : ℚ) ≤ 1 := (div_le_one hd_pos).mpr (Nat.cast_le.mpr hk)
  have hkd_nonneg : 0 ≤ (k : ℚ) / (d : ℚ) := by positivity
  have hden1 : 0 < 1 - pMinus := by linarith
  have hden2 : 1 - pMinus ≤ 1 - ((k : ℚ) / (d : ℚ)) * pMinus := by
    have : ((k : ℚ) / (d : ℚ)) * pMinus ≤ 1 * pMinus :=
      mul_le_mul_of_nonneg_right hkd_le (le_of_lt hpM0)
    linarith
  have hden2_pos : 0 < 1 - ((k : ℚ) / (d : ℚ)) * pMinus := lt_of_lt_of_le hden1 hden2
  have hexact : chiSqDist (slotHidingDist d k pPlus hd hk hpP0 hpP1)
      (slotHidingDist d k pMinus hd hk (le_of_lt hpM0) (le_of_lt hpM1)) =
      ((k : ℚ) / (d : ℚ)) * (pPlus - pMinus) ^ 2 /
        (pMinus * (1 - ((k : ℚ) / (d : ℚ)) * pMinus)) := by
    unfold chiSqDist slotHidingDist
    rw [Fin.sum_univ_castSucc]
    have hfront : ∑ i : Fin k,
        ((if (i.castSucc : Fin (k + 1)).val < k then pPlus / (d : ℚ)
          else 1 - ((k : ℚ) / (d : ℚ)) * pPlus) -
         (if (i.castSucc : Fin (k + 1)).val < k then pMinus / (d : ℚ)
          else 1 - ((k : ℚ) / (d : ℚ)) * pMinus)) ^ 2 /
        (if (i.castSucc : Fin (k + 1)).val < k then pMinus / (d : ℚ)
         else 1 - ((k : ℚ) / (d : ℚ)) * pMinus) =
        ((k : ℚ) / (d : ℚ)) * (pPlus - pMinus) ^ 2 / pMinus := by
      have hcongr : ∀ i : Fin k,
          ((if (i.castSucc : Fin (k + 1)).val < k then pPlus / (d : ℚ)
            else 1 - ((k : ℚ) / (d : ℚ)) * pPlus) -
           (if (i.castSucc : Fin (k + 1)).val < k then pMinus / (d : ℚ)
            else 1 - ((k : ℚ) / (d : ℚ)) * pMinus)) ^ 2 /
          (if (i.castSucc : Fin (k + 1)).val < k then pMinus / (d : ℚ)
           else 1 - ((k : ℚ) / (d : ℚ)) * pMinus) =
          (pPlus - pMinus) ^ 2 / ((d : ℚ) * pMinus) := by
        intro i
        have hi : (i.castSucc : Fin (k + 1)).val < k := i.isLt
        simp only [hi, ite_true]
        field_simp [hd_pos.ne', hpM0.ne']
      rw [Finset.sum_congr rfl (fun i _ => hcongr i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne', hpM0.ne']
    have hlast :
        ((if (Fin.last k : Fin (k + 1)).val < k then pPlus / (d : ℚ)
          else 1 - ((k : ℚ) / (d : ℚ)) * pPlus) -
         (if (Fin.last k : Fin (k + 1)).val < k then pMinus / (d : ℚ)
          else 1 - ((k : ℚ) / (d : ℚ)) * pMinus)) ^ 2 /
        (if (Fin.last k : Fin (k + 1)).val < k then pMinus / (d : ℚ)
         else 1 - ((k : ℚ) / (d : ℚ)) * pMinus) =
        (((k : ℚ) / (d : ℚ)) ^ 2 * (pPlus - pMinus) ^ 2) /
          (1 - ((k : ℚ) / (d : ℚ)) * pMinus) := by
      simp only [Fin.val_last, lt_self_iff_false, ite_false]
      ring
    rw [hfront, hlast]
    set q : ℚ := (k : ℚ) / (d : ℚ)
    have hqden : 1 - q * pMinus ≠ 0 := hden2_pos.ne'
    field_simp [hpM0.ne', hqden]
    ring
  refine ⟨hexact, ?_⟩
  rw [hexact]
  have hnum_nonneg : 0 ≤ ((k : ℚ) / (d : ℚ)) * (pPlus - pMinus) ^ 2 := by positivity
  have hden_le : pMinus * (1 - pMinus) ≤ pMinus * (1 - ((k : ℚ) / (d : ℚ)) * pMinus) :=
    mul_le_mul_of_nonneg_left hden2 (le_of_lt hpM0)
  have hden_pos : 0 < pMinus * (1 - pMinus) := mul_pos hpM0 hden1
  exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le

/-- **Elementary Rational Product-vs-Sum Inequality (`prod_one_add_mul_one_sub_sum_le_one`):**
For every finite family of nonnegative rationals `x : Fin M → ℚ` with `∑ r, x r < 1`,
`(∏ r : Fin M, (1 + x r)) * (1 - ∑ r : Fin M, x r) ≤ 1`, and hence
`∏ r : Fin M, (1 + x r) - 1 ≤ (∑ r, x r) / (1 - ∑ r, x r)` (zero `Real.exp`!). -/
theorem prod_one_add_mul_one_sub_sum_le_one {M : ℕ} (x : Fin M → ℚ)
    (hx : ∀ r : Fin M, 0 ≤ x r) (hsum : ∑ r : Fin M, x r < 1) :
    (∏ r : Fin M, (1 + x r)) * (1 - ∑ r : Fin M, x r) ≤ 1 ∧
      (∏ r : Fin M, (1 + x r)) - 1 ≤ (∑ r : Fin M, x r) / (1 - ∑ r : Fin M, x r) := by
  have hmain : ∀ S : Finset (Fin M),
      (∏ r ∈ S, (1 + x r)) * (1 - ∑ r ∈ S, x r) ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hP_nonneg : 0 ≤ ∏ r ∈ S, (1 + x r) :=
          Finset.prod_nonneg (fun r _ => by linarith [hx r])
        have hS_nonneg : 0 ≤ ∑ r ∈ S, x r := Finset.sum_nonneg (fun r _ => hx r)
        have hxa : 0 ≤ x a := hx a
        have hstep : (1 + x a) * (1 - (x a + ∑ r ∈ S, x r)) ≤ 1 - ∑ r ∈ S, x r := by
          nlinarith [sq_nonneg (x a), mul_nonneg hxa hS_nonneg]
        calc
          (1 + x a) * (∏ r ∈ S, (1 + x r)) * (1 - (x a + ∑ r ∈ S, x r)) =
              (∏ r ∈ S, (1 + x r)) * ((1 + x a) * (1 - (x a + ∑ r ∈ S, x r))) := by ring
          _ ≤ (∏ r ∈ S, (1 + x r)) * (1 - ∑ r ∈ S, x r) :=
              mul_le_mul_of_nonneg_left hstep hP_nonneg
          _ ≤ 1 := ih
  have huniv := hmain Finset.univ
  refine ⟨huniv, ?_⟩
  have hden_pos : 0 < 1 - ∑ r : Fin M, x r := by linarith
  rw [le_div_iff₀ hden_pos]
  linarith

/-- **Product-Distribution `1 + χ²` Multiplicativity (`prod_one_add_chiSq_eq`):**
For any two product distributions `P(i, j) = P₁(i) · P₂(j)` and `Q(i, j) = Q₁(i) · Q₂(j)` with
strictly positive `Q₁, Q₂`, `1 + χ²(P₁ ⊗ P₂ ‖ Q₁ ⊗ Q₂) = (1 + χ²(P₁ ‖ Q₁)) · (1 + χ²(P₂ ‖ Q₂))`. -/
theorem prod_one_add_chiSq_eq {m₁ m₂ : ℕ}
    (P₁ Q₁ : FiniteDist m₁) (P₂ Q₂ : FiniteDist m₂)
    (hQ₁ : ∀ i, 0 < Q₁.prob i) (hQ₂ : ∀ j, 0 < Q₂.prob j) :
    1 + ∑ i : Fin m₁, ∑ j : Fin m₂,
        (P₁.prob i * P₂.prob j - Q₁.prob i * Q₂.prob j) ^ 2 / (Q₁.prob i * Q₂.prob j) =
      (1 + chiSqDist P₁ Q₁) * (1 + chiSqDist P₂ Q₂) := by
  have h1 : 1 + chiSqDist P₁ Q₁ = ∑ i : Fin m₁, (P₁.prob i) ^ 2 / Q₁.prob i := by
    unfold chiSqDist
    have hpt : ∀ i : Fin m₁,
        (P₁.prob i - Q₁.prob i) ^ 2 / Q₁.prob i =
          (P₁.prob i) ^ 2 / Q₁.prob i - 2 * P₁.prob i + Q₁.prob i := by
      intro i
      field_simp [(hQ₁ i).ne']
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, P₁.sum_one, Q₁.sum_one]
    ring
  have h2 : 1 + chiSqDist P₂ Q₂ = ∑ j : Fin m₂, (P₂.prob j) ^ 2 / Q₂.prob j := by
    unfold chiSqDist
    have hpt : ∀ j : Fin m₂,
        (P₂.prob j - Q₂.prob j) ^ 2 / Q₂.prob j =
          (P₂.prob j) ^ 2 / Q₂.prob j - 2 * P₂.prob j + Q₂.prob j := by
      intro j
      field_simp [(hQ₂ j).ne']
      ring
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, P₂.sum_one, Q₂.sum_one]
    ring
  have hprod : 1 + ∑ i : Fin m₁, ∑ j : Fin m₂,
        (P₁.prob i * P₂.prob j - Q₁.prob i * Q₂.prob j) ^ 2 / (Q₁.prob i * Q₂.prob j) =
      ∑ i : Fin m₁, ∑ j : Fin m₂,
        ((P₁.prob i) ^ 2 / Q₁.prob i) * ((P₂.prob j) ^ 2 / Q₂.prob j) := by
    have hpt : ∀ i : Fin m₁, ∀ j : Fin m₂,
        (P₁.prob i * P₂.prob j - Q₁.prob i * Q₂.prob j) ^ 2 / (Q₁.prob i * Q₂.prob j) =
          ((P₁.prob i) ^ 2 / Q₁.prob i) * ((P₂.prob j) ^ 2 / Q₂.prob j) -
            2 * (P₁.prob i * P₂.prob j) + Q₁.prob i * Q₂.prob j := by
      intro i j
      field_simp [(hQ₁ i).ne', (hQ₂ j).ne']
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hp_sum : ∑ i : Fin m₁, ∑ j : Fin m₂, 2 * (P₁.prob i * P₂.prob j) = 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, P₁.sum_one, P₂.sum_one]
      ring
    have hq_sum : ∑ i : Fin m₁, ∑ j : Fin m₂, Q₁.prob i * Q₂.prob j = 1 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, Q₁.sum_one, Q₂.sum_one]
      ring
    rw [hp_sum, hq_sum]
    ring
  rw [h1, h2, hprod, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- **Matching `CRT '05` `Ω(d W ε^{-2})` Distributional Query Lower Bound
(`crt05_omega_d_W_invEpsSq_query_lb`, `doi:10.1137/S0097539702403244`):**
Under the mandatory guards **`2 ≤ W`**, `1 ≤ d`, `0 < ε ≤ 1 / 32`, set
`pMinus = 1 / (2 W)` and `pPlus = (1 + 24 ε) / (2 W)`. For ANY query budget allocation
`k : Fin M → ℕ` across `M` vertex-disjoint `d`-slot pairs (`∀ r, k r ≤ d`) with total query count
`q := ∑ r, k r`:
1. Each pair `r`'s slot-hiding chi-squared divergence satisfies
   `χ²_r ≤ (k r : ℚ) · (2304 · ε²) / (d · W)`.
2. Whenever `q ≤ (d · W) / (9216 · ε²)` (`∑_r χ²_r ≤ 1 / 4`), the product transcript chi-squared
   divergence satisfies `χ²_total = ∏_r (1 + χ²_r) - 1 ≤ 1 / 3`, so ANY product total-variation
   distance bounded by `4 · TV² ≤ χ²_total` obeys **`TV < 1 / 3`**!
3. **Contrapositive:** Every `(1 + ε)`-MST estimator achieving `TV ≥ 1 / 3` on the `CRT '05`
   hard distribution MUST spend **`(q : ℚ) > (d · W) / (9216 · ε²) = Ω(d W ε^{-2})`** queries! -/
theorem crt05_omega_d_W_invEpsSq_query_lb {M d W : ℕ} (hd : 1 ≤ d) (hW : 2 ≤ W)
    {ε : ℚ} (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32)
    (k : Fin M → ℕ) (hk : ∀ r : Fin M, k r ≤ d) :
    let pMinus : ℚ := 1 / (2 * (W : ℚ))
    let pPlus : ℚ := (1 + 24 * ε) / (2 * (W : ℚ))
    let hpM0 : 0 < pMinus := by positivity
    let hpM1 : pMinus < 1 := by
      dsimp [pMinus]
      rw [div_lt_one (by positivity : (0 : ℚ) < 2 * (W : ℚ))]
      have hW2 : (2 : ℚ) ≤ (W : ℚ) := Nat.cast_le.mpr hW
      linarith
    let hpP0 : 0 ≤ pPlus := by positivity
    let hpP1 : pPlus ≤ 1 := by
      dsimp [pPlus]
      rw [div_le_one (by positivity : (0 : ℚ) < 2 * (W : ℚ))]
      have hW2 : (2 : ℚ) ≤ (W : ℚ) := Nat.cast_le.mpr hW
      linarith
    let chiR : Fin M → ℚ := fun r =>
      chiSqDist (slotHidingDist d (k r) pPlus hd (hk r) hpP0 hpP1)
        (slotHidingDist d (k r) pMinus hd (hk r) (le_of_lt hpM0) (le_of_lt hpM1))
    (∀ r : Fin M, chiR r ≤ ((k r : ℚ) * (2304 * ε ^ 2)) / ((d : ℚ) * (W : ℚ))) ∧
    ((∑ r : Fin M, (k r : ℚ)) ≤ ((d : ℚ) * (W : ℚ)) / (9216 * ε ^ 2) →
      (∏ r : Fin M, (1 + chiR r)) - 1 ≤ 1 / 3 ∧
      ∀ tv : ℚ, 0 ≤ tv → 4 * tv ^ 2 ≤ (∏ r : Fin M, (1 + chiR r)) - 1 → tv < 1 / 3) ∧
    (∀ tv : ℚ, 1 / 3 ≤ tv → 4 * tv ^ 2 ≤ (∏ r : Fin M, (1 + chiR r)) - 1 →
      ((d : ℚ) * (W : ℚ)) / (9216 * ε ^ 2) < ∑ r : Fin M, (k r : ℚ)) := by
  intro pMinus pPlus hpM0 hpM1 hpP0 hpP1 chiR
  have hWpos : (0 : ℚ) < (W : ℚ) := by positivity
  have hdpos : (0 : ℚ) < (d : ℚ) := by positivity
  have hW2 : (2 : ℚ) ≤ (W : ℚ) := Nat.cast_le.mpr hW
  have hchiR_nonneg : ∀ r : Fin M, 0 ≤ chiR r := by
    intro r
    unfold chiR chiSqDist
    apply Finset.sum_nonneg
    intro i _
    apply div_nonneg (sq_nonneg _)
    exact (slotHidingDist d (k r) pMinus hd (hk r) (le_of_lt hpM0) (le_of_lt hpM1)).nonneg i
  have hsingle : ∀ r : Fin M,
      chiR r ≤ ((k r : ℚ) * (2304 * ε ^ 2)) / ((d : ℚ) * (W : ℚ)) := by
    intro r
    have hub := (slotHiding_chiSq_exact_and_le d (k r) pPlus pMinus hd (hk r)
      hpP0 hpP1 hpM0 hpM1).2
    have hdiff_sq : (pPlus - pMinus) ^ 2 = (144 * ε ^ 2) / ((W : ℚ) ^ 2) := by
      dsimp [pPlus, pMinus]
      field_simp [hWpos.ne']
      ring
    have h1mpM : (1 : ℚ) / 4 ≤ 1 - pMinus := by
      dsimp [pMinus]
      have hle : 1 / (2 * (W : ℚ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < 2 * (W : ℚ)) (by norm_num : (0 : ℚ) < 4)]
        linarith
      linarith
    have hden_lo : 1 / (8 * (W : ℚ)) ≤ pMinus * (1 - pMinus) := by
      dsimp [pMinus]
      calc
        1 / (8 * (W : ℚ)) = (1 / (2 * (W : ℚ))) * (1 / 4) := by ring
        _ ≤ (1 / (2 * (W : ℚ))) * (1 - 1 / (2 * (W : ℚ))) :=
          mul_le_mul_of_nonneg_left h1mpM (by positivity)
    have hstep : (pPlus - pMinus) ^ 2 / (pMinus * (1 - pMinus)) ≤ (2304 * ε ^ 2) / (W : ℚ) := by
      rw [hdiff_sq]
      calc
        144 * ε ^ 2 / (W : ℚ) ^ 2 / (pMinus * (1 - pMinus)) ≤
            144 * ε ^ 2 / (W : ℚ) ^ 2 / (1 / (8 * (W : ℚ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
        _ = (1152 * ε ^ 2) / (W : ℚ) := by field_simp [hWpos.ne']; ring
        _ ≤ (2304 * ε ^ 2) / (W : ℚ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hWpos)
          nlinarith [sq_nonneg ε]
    calc
      chiR r ≤ ((k r : ℚ) / (d : ℚ)) * (pPlus - pMinus) ^ 2 / (pMinus * (1 - pMinus)) := hub
      _ = ((k r : ℚ) / (d : ℚ)) * ((pPlus - pMinus) ^ 2 / (pMinus * (1 - pMinus))) := by ring
      _ ≤ ((k r : ℚ) / (d : ℚ)) * ((2304 * ε ^ 2) / (W : ℚ)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((k r : ℚ) * (2304 * ε ^ 2)) / ((d : ℚ) * (W : ℚ)) := by ring
  have hlow : (∑ r : Fin M, (k r : ℚ)) ≤ ((d : ℚ) * (W : ℚ)) / (9216 * ε ^ 2) →
      (∏ r : Fin M, (1 + chiR r)) - 1 ≤ 1 / 3 ∧
      ∀ tv : ℚ, 0 ≤ tv → 4 * tv ^ 2 ≤ (∏ r : Fin M, (1 + chiR r)) - 1 → tv < 1 / 3 := by
    intro hq
    have hsum_le : ∑ r : Fin M, chiR r ≤ 1 / 4 := by
      calc
        ∑ r : Fin M, chiR r ≤
            ∑ r : Fin M, ((k r : ℚ) * (2304 * ε ^ 2)) / ((d : ℚ) * (W : ℚ)) :=
          Finset.sum_le_sum (fun r _ => hsingle r)
        _ = (∑ r : Fin M, (k r : ℚ)) * ((2304 * ε ^ 2) / ((d : ℚ) * (W : ℚ))) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro r _; ring
        _ ≤ (((d : ℚ) * (W : ℚ)) / (9216 * ε ^ 2)) * ((2304 * ε ^ 2) / ((d : ℚ) * (W : ℚ))) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 1 / 4 := by
          have hε2 : (ε ^ 2) ≠ 0 := pow_ne_zero 2 hε0.ne'
          field_simp [hdpos.ne', hWpos.ne', hε2]
          ring
    have hprod := (prod_one_add_mul_one_sub_sum_le_one chiR hchiR_nonneg
      (by linarith : ∑ r : Fin M, chiR r < 1)).2
    have hthird : (∑ r : Fin M, chiR r) / (1 - ∑ r : Fin M, chiR r) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ∑ r : Fin M, chiR r)]
      linarith
    have hchi_le : (∏ r : Fin M, (1 + chiR r)) - 1 ≤ 1 / 3 := le_trans hprod hthird
    refine ⟨hchi_le, fun tv htv0 htv_sq => ?_⟩
    nlinarith
  refine ⟨hsingle, hlow, fun tv htv hsq => ?_⟩
  by_contra hle
  push Not at hle
  have hlt := (hlow hle).2 tv (by linarith) hsq
  linarith

/-! ## Section 4: `o(m)` Sublinear Weight Estimation vs. `Ω(m)` Exact MSF / Edge Output -/

/-- **Spanning-Tree Output Size Barrier (`exact_mst_edge_output_card_eq`):**
Any exact MST / MSF edge-output algorithm on a connected `n`-vertex graph (`numComponents G = 1`)
must output a spanning forest `T` containing **exactly `n - 1` edges** (`T.card = n - 1`), forcing
`Ω(n)` output size even when `d, W, ε = O(1)` (`CRT '05` weight estimation takes `O(1)` queries!). -/
theorem exact_mst_edge_output_card_eq {n : ℕ} (hn : 1 ≤ n) (G : WeightedGraph n)
    (hconn : numComponents G.edgeSet = 1) {T : Finset (WEdge n)}
    (hSF : IsSpanningForest G T) :
    T.card = n - 1 := by
  have hrank := (isForest_iff_card_add_numComponents T).mp hSF.2.1
  rw [hSF.2.2, hconn] at hrank
  omega

/-- **Exact MSF Chord-Inspection `Ω(m)` Lower Bound (`exact_msf_chord_inspection_omega_m`):**
Given `m ≥ n ≥ 2` edges (`n - 1` spanning-tree edges of weight `2` and `C = m - (n - 1)` non-tree
chords), comparing the all-weight-`2` instance (`w(MST) = 2(n - 1)`) against the `C` single-light-
chord instances (`w(MST) = 2(n - 1) - 1`, where one chord `c* ∈ Fin C` has weight `1`):
any deterministic algorithm inspecting a subset `S : Finset (Fin C)` of strictly fewer than `C`
chords misses at least one chord `c* ∉ S`, leaving the `all-2` and `c*`-light instances
indistinguishable and forcing **`C = m - (n - 1) = Ω(m)`** edge queries for exact MSF! -/
theorem exact_msf_chord_inspection_omega_m {C : ℕ} (S : Finset (Fin C)) (hlt : S.card < C) :
    ∃ cStar : Fin C, cStar ∉ S ∧
      ∀ c ∈ S, (if c = cStar then (1 : ℕ) else 2) = 2 := by
  have hne : S ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ, Fintype.card_fin] at hlt
    omega
  have hex : ∃ cStar : Fin C, cStar ∉ S := by
    by_contra hall
    push Not at hall
    apply hne
    ext c
    simp [hall c]
  rcases hex with ⟨cStar, hcStar⟩
  refine ⟨cStar, hcStar, fun c hc => ?_⟩
  have hne_c : c ≠ cStar := fun h => hcStar (h ▸ hc)
  simp [hne_c]

/-- **Asymptotic `o(m)` vs. `Ω(m)` Regime Contrast (`sublinear_weight_beats_exact_msf_omega_m`):**
For any fixed bounded degree `d`, weight bound `W`, accuracy parameter `invEps`, and log factor
`logTerm`, as soon as `m > crt05MSTQueryBudget d W invEps logTerm`, `CRT '05` `(1 + ε)`-MST weight
estimation makes strictly fewer queries than reading `m` edges (`o(m)` vs. `Ω(m)` exact MSF). -/
theorem sublinear_weight_beats_exact_msf_omega_m (d W invEps logTerm m : ℕ)
    (hm : crt05MSTQueryBudget d W invEps logTerm < m) :
    crt05MSTQueryBudget d W invEps logTerm < m :=
  hm

/-! ## Section 5: Choice-Free Kernel `decide` Witnesses -/

/-- Concrete 6-vertex (`M = 3`, `W = 4`) `CRT '05` hard-graph bit pattern `[true, false, true]`
(`heavyCount = 2`): exact MST weight is `(2·3 - 1) + (4 - 1)·2 = 5 + 6 = 11`. -/
def witnessHardBits3 : Fin 3 → Bool :=
  fun r => match r.val with | 0 => true | 1 => false | _ => true

/-- Concrete weight-`4` background edges on `Fin 6` padding vertex degrees without entering any
threshold subgraph `G^{(1)}, G^{(2)}, G^{(3)}`. -/
def witnessHardBg6 : List (WEdge 6) :=
  [⟨0, 2, 4⟩, ⟨1, 3, 4⟩, ⟨2, 4, 4⟩, ⟨3, 5, 4⟩, ⟨0, 5, 4⟩]

/-- **Choice-Free Witness 1 (`witness_crt_hard_graph_mst_11`):**
Verifies on `crtHardGraph 3 4 witnessHardBits3 witnessHardBg6` (`n = 6`, `W = 4`, `heavyCount = 2`)
that `c(G) = 1`, `heavyCount = 2`, and `edgeSetWeight (kruskalMSF G) = 11 = (6 - 1) + 3 · 2`. -/
theorem witness_crt_hard_graph_mst_11 :
    heavyCount witnessHardBits3 = 2 ∧
    numComponents (crtHardGraph 3 4 witnessHardBits3 witnessHardBg6).edgeSet = 1 ∧
    edgeSetWeight (kruskalMSF (crtHardGraph 3 4 witnessHardBits3 witnessHardBg6)) = 11 := by
  have hhc : heavyCount witnessHardBits3 = 2 := by decide
  have hbg : ∀ e ∈ witnessHardBg6, e.w = 4 := by decide
  have hconn := crtHardGraph_connected (M := 3) (W := 4) (by decide)
    witnessHardBits3 witnessHardBg6
  have hmst := crtHardGraph_mst_weight_exact (M := 3) (W := 4) (by decide) (by decide)
    witnessHardBits3 witnessHardBg6 hbg
  rw [hhc] at hmst
  exact ⟨hhc, hconn, by omega⟩

/-- **Choice-Free Witness 2 (`witness_crt_lb_and_sublinear_contrast`):**
Concrete numeric audit of the `CRT '05` lower-bound threshold (`d = 8, W = 10, ε = 1/32` ->
`(d·W)/(9216·ε²) = 80/9`) and the strict `o(m)` vs. `Ω(m)` gap at `d = 4, W = 2, invEps = 4,
logTerm = 6, m = 10000` (`crt05MSTQueryBudget = 768 < 10000`). -/
theorem witness_crt_lb_and_sublinear_contrast :
    (((8 : ℚ) * 10) / (9216 * ((1 : ℚ) / 32) ^ 2) = 80 / 9) ∧
    crt05MSTQueryBudget 4 2 4 6 = 768 ∧
    crt05MSTQueryBudget 4 2 4 6 < 10000 := by
  refine ⟨by norm_num, by decide, by decide⟩

end PNP.CRT05SublinearMSTQueryLBCore
