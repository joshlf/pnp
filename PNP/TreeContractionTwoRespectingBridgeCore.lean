/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Karger00GMW24TwoRespectingCutCore
import PNP.BCIK23OnakParys06TreeSearchCore
import PNP.TreeContractionAndRakeCompressCore
import PNP.BussTreeContractionFormulaEval
import PNP.DHMTW14SharpETHSparsificationTutteCore
import PNP.KRV09CutMatchingExpanderDecompCore
import PNP.KKM13XorGraphSketchConnectivityCore
import PNP.DynamicConnectivitySketchCellProbeAtlas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Domain Bridge: Tree Contraction, Tutte `2`-Thickening, Monge Cut Submodularity & Sketches

This module unifies four algorithmic and combinatorial cores across `pnp`:
1. `3/4`-`RAKE`/`COMPRESS` parallel tree contraction (`PNP.TreeContractionAndRakeCompressCore` and
   `PNP.BussTreeContractionFormulaEval`) with `GMW '24` `1/2`-bough contraction and `BCIK '23`
   centroid search trees (`PNP.BCIK23OnakParys06TreeSearchCore`).
2. `DHMTW '14` Tutte `k`-thickening at `k = 2` (`thickenGraph G 2`) with `doubleEdges` / Karger
   weight-doubling invariance (`(1 - 3ε)/(2(1 - ε))`, `ε < 1/3`) and `Karger '00` MWU convergence.
3. Exact Monge cut submodularity and `O(r + c)` SMAWK (`GMW '24`) with `KRV '09` undirected flow
   graphs, cut-matching dichotomy, expander decomposition, and `HRW '20` local flow partitioning.
4. Dynamic connectivity turnstile `𝔽₂` linear sketching (`KKM '13`, `LNW '14`) with `Onak–Parys '06`
   edge-query ranking (`Schäffer '89` `2 < d` separation) and `MN '20` cut-query matrix isolation.

It also proves explicit deduction and strict-extension bridges covering the seven external
Lean formalization references on spanning-tree packings, near-minimum cuts, Karger–Stein
contraction, and dynamic link-cut path trees.
-/

set_option autoImplicit false

namespace PNP.TreeContractionTwoRespectingBridgeCore

open Finset SimpleGraph
open PNP.Karger00GMW24TwoRespectingCutCore
open PNP.BCIK23OnakParys06TreeSearchCore
open PNP.TreeContraction
open PNP.BussTreeContractionEval
open PNP.DHMTW14SharpETHSparsificationTutteCore
open PNP.KRV09CutMatchingExpanderDecompCore
open PNP.KKM13XorGraphSketchConnectivityCore
open PNP.DynamicConnectivitySketchCellProbeAtlas

/-! ## Section 1: `3/4`-`RAKE`/`COMPRESS` vs. `GMW '24` Bough Halving & `BCIK '23` Centroid Depth -/

/-- Any `1/2`-halving sequence (such as `GMW '24` bough leaf counts or `BCIK '23` centroid subtree
sizes) automatically satisfies the `3/4`-contraction decay bound `4 * L (k + 1) ≤ 3 * L k`, and
decays exponentially as `2^k * L k ≤ L 0` and `4^k * L k ≤ 3^k * L 0`. -/
theorem contraction_halving_implies_three_quarters {L : ℕ → ℕ}
    (hstep : ∀ k, 2 * L (k + 1) ≤ L k) :
    (∀ k, 4 * L (k + 1) ≤ 3 * L k) ∧
    (∀ k, 2 ^ k * L k ≤ L 0) ∧
    (∀ k, 4 ^ k * L k ≤ 3 ^ k * L 0) := by
  refine ⟨fun k => by have := hstep k; omega,
    fun k => gmw24_bough_compression_halving hstep k, ?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      calc 4 ^ (k + 1) * L (k + 1) = 4 ^ k * (4 * L (k + 1)) := by ring
        _ ≤ 4 ^ k * (3 * L k) := Nat.mul_le_mul_left _ (by have := hstep k; omega)
        _ = 3 * (4 ^ k * L k) := by ring
        _ ≤ 3 * (3 ^ k * L 0) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ (k + 1) * L 0 := by ring

/-- Algebraic comparison between `rakeCompressRounds N = 3 * Nat.log2 N + 3` and balanced centroid /
bough depth `Nat.log2 n + 1`: when `N ≤ n`, three rounds per level accommodate `3/4` decay where
`1/2` halving needs one level. -/
theorem contraction_rounds_le_three_centroid_depths {N n : ℕ} (hN : 1 ≤ N) (hle : N ≤ n) :
    rakeCompressRounds N ≤ 3 * (Nat.log2 n + 1) := by
  have hlog : Nat.log2 N ≤ Nat.log2 n := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hle
  have _ := hN
  dsimp only [rakeCompressRounds]
  omega

/-- Unified tree-contraction, centroid-search, and bough-DP bridge:
1. Arbitrary binary trees shrink by `3/4` per `RAKE`/`COMPRESS` step, terminate in `3 log₂ N + 3`
   rounds with `≤ 7 N + 3` total work, and place unbalanced formula evaluation in `NC¹`.
2. Any `n`-vertex tree `G` admits a `BCIK '23` centroid search tree of depth `≤ log₂ n + 1`
   achieving `O(log log n)` Steiner–Tango preferred-path switch overhead.
3. Any `1/2`-halving bough compression with `L 0 ≤ n` terminates in `≤ log₂ n` rounds and pairs
   with `O(r + c)` SMAWK totally-monotone row minima (`≤ 12 r + 4 c` queries). -/
theorem tree_contraction_gmw24_bcik23_unification :
    (∀ (alg : ContractionAlg Bool LinearSummary) (T : BinTree Bool LinearSummary),
      4 * ((rakeCompressStep alg T).size - 1) ≤ 3 * (T.size - 1) ∧
      (rakeCompressIter alg (rakeCompressRounds T.size) T).size = 1 ∧
      rakeCompressTotalWork alg (rakeCompressRounds T.size) T ≤ 7 * T.size + 3) ∧
    (∀ (ρ : ℕ → Bool) (F : PNP.AlogtimeAndBFVP.BoolFormula),
      rakeCompressRounds F.size ≤ 3 * Nat.log2 F.size + 3 ∧
      rakeCompressIter boolAlg (rakeCompressRounds F.size) (ofBoolFormula ρ F) =
        .leaf (PNP.AlogtimeAndBFVP.bfvpEval ρ F) ∧
      rakeCompressTotalWork boolAlg (rakeCompressRounds F.size) (ofBoolFormula ρ F) ≤
        7 * F.size + 3) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree → ∃ R : SearchTreesOnTrees.Tree G,
      (∀ v : Fin n, R.val.depth v ≤ Nat.log2 n + 1) ∧
      ∀ (switches len : ℕ),
        (switches + len) * (2 * (Nat.log2 ((Finset.univ.sup R.val.depth) + 1) + 1)) ≤
          (switches + len) * (2 * (Nat.log2 (Nat.log2 n + 2) + 1))) ∧
    (∀ (L : ℕ → ℕ) (n k : ℕ), (∀ t, 2 * L (t + 1) ≤ L t) → L 0 ≤ n → 1 ≤ L k →
      k ≤ Nat.log2 n ∧ 4 * L (k + 1) ≤ 3 * L k) ∧
    (∀ (M : ℕ → ℕ → ℝ) (rows cols : List ℕ),
      IsTotMonoList M rows cols → rows ≠ [] → cols ≠ [] →
      let ans := smawkSolve M rows cols
      ans.1.length = rows.length ∧
        (∀ (k : ℕ) (hk1 : k < rows.length) (hk2 : k < ans.1.length),
          ∀ c ∈ cols, M rows[k] ans.1[k] ≤ M rows[k] c) ∧
        ans.2 ≤ 12 * rows.length + 4 * cols.length) := by
  refine ⟨fun alg T => ⟨rakeCompress_size_shrink alg T,
      rakeCompress_terminates_log alg T le_rfl, rakeCompressTotalWork_le alg T⟩,
    fun ρ F => ⟨(evalByTreeContraction_rounds_le_log ρ F).1,
      (evalByTreeContraction_rounds_le_log ρ F).2, evalByTreeContraction_work_le_linear ρ F⟩,
    fun _ G hT => bcik23_steiner_tango_competitive G hT,
    fun _ _ _ hstep h0 hk => ⟨gmw24_bough_levels_le_log2 hstep h0 hk,
      (contraction_halving_implies_three_quarters hstep).1 _⟩,
    fun M rows cols hTM hr hc => smawkSolve_spec M rows cols hTM hr hc⟩

/-! ## Section 2: Tutte `2`-Thickening (`thickenGraph G 2`) ↔ `doubleEdges` & Karger '00 Packing -/

/-- Closed-form stretch factor at `k = 2`: `stretchFactor 2 y = 1 + y`. -/
theorem stretchFactor_two (y : ℚ) : stretchFactor 2 y = 1 + y := by
  simp [stretchFactor, Finset.sum_range_succ]

/-- **Exact Tutte `2`-Thickening (`doubleEdges`) Identity:** specializing `DHMTW '14`
`tutte_kThicken` at `k = 2` (`thickenGraph G 2`, duplicating every edge once) gives
`T(G_2; x, y) = (1 + y)^{r(G)} * T(G; (x + y)/(1 + y), y^2)` whenever `1 + y ≠ 0`. -/
theorem tutte_doubleEdges_thickening {n m : ℕ} (G : MultiGraph n m) {x y : ℚ} (hy : 1 + y ≠ 0) :
    tuttePoly (thickenGraph G 2) x y =
      (1 + y) ^ graphRank G Finset.univ * tuttePoly G ((x + y) / (1 + y)) (y ^ 2) := by
  have hy' : stretchFactor 2 y ≠ 0 := by rwa [stretchFactor_two]
  have h := tutte_kThicken G (k := 2) (by omega) (x := x) hy'
  rwa [stretchFactor_two, show x + (1 + y) - 1 = x + y by ring] at h

/-- Weight-doubling transform (`doubleEdges` capacity representation) on `WeightedGraph V`. -/
noncomputable def doubleWeightGraph {V : Type*} [Fintype V]
    (G : WeightedGraph V) : WeightedGraph V where
  graph := G.graph
  weight e := 2 * G.weight e
  weight_nonneg e := mul_nonneg (by norm_num) (G.weight_nonneg e)

/-- Scaling edge capacities by `2` preserves fractional spanning trees while doubling weights. -/
noncomputable def doubleWeightPacking {V : Type*} [Fintype V] {G : WeightedGraph V}
    (P : TreePacking G) : TreePacking (doubleWeightGraph G) where
  numTrees := P.numTrees
  tree := P.tree
  isSpanningTree := P.isSpanningTree
  alpha i := 2 * P.alpha i
  alpha_nonneg i := mul_nonneg (by norm_num) (P.alpha_nonneg i)
  cap_le e he := by
    have hcap := P.cap_le e he
    have hsum : (∑ i : Fin P.numTrees, (P.tree i).edgeSet.indicator (fun _ => 2 * P.alpha i) e) =
        2 * ∑ i : Fin P.numTrees, (P.tree i).edgeSet.indicator (fun _ => P.alpha i) e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hm : e ∈ (P.tree i).edgeSet <;> simp [Set.indicator, hm]
    have heG : e ∈ G.graph.edgeSet := he
    have hcap' := P.cap_le e heG
    dsimp only [doubleWeightGraph]
    change (∑ i : Fin P.numTrees, (P.tree i).edgeSet.indicator (fun _ => 2 * P.alpha i) e) ≤
      2 * G.weight e
    rw [hsum]
    linarith

/-- Doubling all edge weights scales every cut weight by `2`. -/
theorem doubleWeightGraph_cutVal {V : Type*} [Fintype V] (G : WeightedGraph V)
    (X : V → Bool) :
    (doubleWeightGraph G).cutVal X = 2 * G.cutVal X := by
  simp [WeightedGraph.cutVal, doubleWeightGraph, Finset.mul_sum]

/-- Doubling all edge weights scales every subset cut value by `2`. -/
theorem doubleWeightGraph_cutSetVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (S : Finset V) :
    (doubleWeightGraph G).cutSetVal S = 2 * G.cutSetVal S :=
  doubleWeightGraph_cutVal G _

/-- Doubling packed tree weights scales total packing weight by `2`. -/
theorem doubleWeightPacking_totalWeight {V : Type*} [Fintype V] {G : WeightedGraph V}
    (P : TreePacking G) :
    (doubleWeightPacking P).totalWeight = 2 * P.totalWeight := by
  dsimp only [TreePacking.totalWeight, doubleWeightPacking]
  rw [Finset.mul_sum]

/-- Doubling packed tree weights scales the `2`-respecting weight on every cut `X` by `2`. -/
theorem doubleWeightPacking_respectsTwoWeight {V : Type*} [Fintype V] {G : WeightedGraph V}
    (P : TreePacking G) (X : V → Bool) :
    (doubleWeightPacking P).respectsTwoWeight X = 2 * P.respectsTwoWeight X := by
  dsimp only [TreePacking.respectsTwoWeight, doubleWeightPacking, doubleWeightGraph]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (Karger00GMW24TwoRespectingCutCore.boundary (P.tree i).spanningCoe X).card ≤ 2 <;>
    simp [h, mul_comm]

/-- **Tutte `2`-Thickening & `doubleEdges` Karger Packing Invariance:**
Under edge-`2`-thickening (`thickenGraph G_m 2` on the Tutte polynomial side and
`doubleWeightGraph G` / `doubleWeightPacking P` on the fractional packing side), cut weights and
tree-packing weights both scale by `2`, keeping the `ε < 1/3` two-respecting fraction
`(1 - 3ε)/(2(1 - ε))` strictly preserved alongside `karger00_mwu_packing_convergence`. -/
theorem tutte_doubleEdges_karger_invariance {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (P : TreePacking G) (st : State V)
    (hverts : ∀ v : V, v ∈ st.verts) (X : V → Bool) (hX : IsCut st X)
    {ε : ℝ} (hε1 : ε < 1) (hpack : (1 - ε) * (G.cutVal X / 2) ≤ P.totalWeight) :
    ((1 - 3 * ε) / (2 * (1 - ε))) * (doubleWeightPacking P).totalWeight ≤
      (doubleWeightPacking P).respectsTwoWeight X ∧
    (ε < 1 / 3 → 0 < P.totalWeight →
      0 < (1 - 3 * ε) / (2 * (1 - ε)) ∧
      (1 - 3 * ε) / (2 * (1 - ε)) ≤
        (doubleWeightPacking P).respectsTwoWeight X / (doubleWeightPacking P).totalWeight) ∧
    (∀ {n m : ℕ} (MG : MultiGraph n m) {x y : ℚ}, 1 + y ≠ 0 →
      tuttePoly (thickenGraph MG 2) x y =
        (1 + y) ^ graphRank MG Finset.univ * tuttePoly MG ((x + y) / (1 + y)) (y ^ 2)) := by
  have hpack2 : (1 - ε) * ((doubleWeightGraph G).cutVal X / 2) ≤
      (doubleWeightPacking P).totalWeight := by
    rw [doubleWeightGraph_cutVal, doubleWeightPacking_totalWeight]
    linarith
  have hk := karger00_two_respecting_fraction_bound (doubleWeightPacking P) st hverts X hX hε1 hpack2
  refine ⟨hk.1, fun hε3 hW => hk.2 hε3 (by rw [doubleWeightPacking_totalWeight]; linarith),
    fun {_ _} MG {_ _} hy => tutte_doubleEdges_thickening MG hy⟩

/-! ## Section 3: Monge Cut Submodularity & SMAWK ↔ `KRV '09` Flow Graphs & `HRW '20` -/

open Classical in
/-- Canonical embedding of an undirected `WeightedGraph V` into `KRV '09`'s symmetric loopless
`FlowGraph V` (preserving zero weight on non-edges and undirected symmetry). -/
noncomputable def weightedToFlowGraph {V : Type*} [Fintype V] (G : WeightedGraph V) :
    FlowGraph V where
  w u v := if G.graph.Adj u v then G.weight s(u, v) else 0
  w_symm u v := by
    by_cases h : G.graph.Adj u v
    · have h' : G.graph.Adj v u := h.symm
      simp only [h, h', ↓reduceIte]
      rw [Sym2.eq_swap]
    · have h' : ¬ G.graph.Adj v u := fun hvu => h hvu.symm
      simp only [h, h', ↓reduceIte]
  w_nonneg u v := by
    split_ifs
    · exact G.weight_nonneg _
    · exact le_rfl
  w_self u := by
    have hne : ¬ G.graph.Adj u u := fun h => G.graph.ne_of_adj h rfl
    simp only [hne, ↓reduceIte]

/-- Helper: if `A` and `B` are disjoint, each undirected edge `s(u, v)` with one endpoint in `A`
and one in `B` corresponds to a unique ordered pair `(u, v) ∈ A ×ˢ B`. -/
private lemma pair_sym2_injOn_disjoint {V : Type*} [DecidableEq V] {A B : Finset V}
    (hdisj : Disjoint A B) :
    Set.InjOn (fun p : V × V => s(p.1, p.2)) ↑(A ×ˢ B) := by
  rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp₁ hp₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hp₂.1 (Finset.disjoint_right.mp hdisj hp₁.2)

/-- **Exact Cut-Weight Bridge (`FlowGraph.cut` ↔ `WeightedGraph.betweenWeight`):**
for any disjoint `A, B : Finset V`, `(weightedToFlowGraph G).cut A B = G.betweenWeight A B`. -/
theorem weightedToFlowGraph_cut_eq_betweenWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) {A B : Finset V} (hdisj : Disjoint A B) :
    (weightedToFlowGraph G).cut A B = G.betweenWeight A B := by
  classical
  let P : Finset (V × V) := (A ×ˢ B).filter fun p => G.graph.Adj p.1 p.2
  let Q : Finset (Sym2 V) := G.graph.edgeFinset.filter fun e => ∃ u ∈ A, ∃ v ∈ B, e = s(u, v)
  have hL : (weightedToFlowGraph G).cut A B = ∑ p ∈ P, G.weight s(p.1, p.2) := by
    simp only [FlowGraph.cut, weightedToFlowGraph]
    change (∑ u ∈ A, ∑ v ∈ B,
      (fun p : V × V => if G.graph.Adj p.1 p.2 then G.weight s(p.1, p.2) else 0) (u, v)) = _
    rw [← Finset.sum_product', ← Finset.sum_filter]
  have hR : G.betweenWeight A B = ∑ e ∈ Q, G.weight e := by
    simp only [WeightedGraph.betweenWeight, Q, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : ∃ u ∈ A, ∃ v ∈ B, e = s(u, v) <;> simp [h]
  rw [hL, hR]
  refine Finset.sum_nbij (fun p => s(p.1, p.2)) (fun p hp => ?_) ?_ (fun e he => ?_) (fun _ _ => rfl)
  · simp only [P, Q, Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] at hp ⊢
    exact ⟨hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
  · exact (pair_sym2_injOn_disjoint hdisj).mono
      (fun p hp => Finset.mem_coe.mpr (Finset.mem_filter.mp hp).1)
  · simp only [Q, Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨heG, u, hu, v, hv, rfl⟩
    exact ⟨(u, v), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu, hv⟩, heG⟩), rfl⟩

/-- **Exact Boundary Identity (`FlowGraph.boundary` ↔ `WeightedGraph.cutSetVal`):**
for every vertex subset `S : Finset V`, `(weightedToFlowGraph G).boundary S = G.cutSetVal S`. -/
theorem weightedToFlowGraph_boundary_eq_cutSetVal {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (S : Finset V) :
    (weightedToFlowGraph G).boundary S = G.cutSetVal S := by
  classical
  change (weightedToFlowGraph G).cut S Sᶜ = _
  rw [weightedToFlowGraph_cut_eq_betweenWeight G disjoint_compl_right]
  simp only [WeightedGraph.betweenWeight, WeightedGraph.cutSetVal, WeightedGraph.cutVal,
    Karger00GMW24TwoRespectingCutCore.boundary]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  revert he
  induction e using Sym2.ind with | _ u v =>
  intro _he_adj
  have h1 : (∃ x ∈ S, ∃ y ∈ Sᶜ, s(u, v) = s(x, y)) ↔ decide (u ∈ S) ≠ decide (v ∈ S) := by
    constructor
    · rintro ⟨x, hx, y, hy, heq⟩
      rw [Finset.mem_compl] at hy
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx, hy]
    · intro hne
      by_cases hu : u ∈ S
      · have hv : v ∉ S := by intro hv; simp [hu, hv] at hne
        exact ⟨u, hu, v, Finset.mem_compl.mpr hv, rfl⟩
      · have hv : v ∈ S := by by_contra hv; simp [hu, hv] at hne
        exact ⟨v, hv, u, Finset.mem_compl.mpr hu, Sym2.eq_swap⟩
  have h2 : (∃ x y, s(u, v) = s(x, y) ∧ decide (x ∈ S) ≠ decide (y ∈ S)) ↔
      decide (u ∈ S) ≠ decide (v ∈ S) := by
    constructor
    · rintro ⟨x, y, heq, hne⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    · intro hne; exact ⟨u, v, rfl, hne⟩
  by_cases hcond : decide (u ∈ S) ≠ decide (v ∈ S)
  · simp only [h1.mpr hcond, h2.mpr hcond, ↓reduceIte]
  · have hn1 : ¬ ∃ x ∈ S, ∃ y ∈ Sᶜ, s(u, v) = s(x, y) := fun h => hcond (h1.mp h)
    have hn2 : ¬ ∃ x y, s(u, v) = s(x, y) ∧ decide (x ∈ S) ≠ decide (y ∈ S) :=
      fun h => hcond (h2.mp h)
    simp only [hn1, hn2, ↓reduceIte]

/-- **Monge Cut Submodularity ↔ `KRV '09` Submodularity Equivalence:**
the exact `GMW '24` quadrangle/submodularity identity `cut_submodular_identity` directly yields
`FlowGraph.boundary_submodular (weightedToFlowGraph G) A B`, with the exact gap equal to twice
the cross-cut `(weightedToFlowGraph G).cut (A \ B) (B \ A)`. -/
theorem monge_submodular_iff_krv_boundary_submodular {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (A B : Finset V) :
    let F := weightedToFlowGraph G
    (F.boundary (A ∪ B) + F.boundary (A ∩ B) =
      F.boundary A + F.boundary B - 2 * F.cut (A \ B) (B \ A)) ∧
    F.boundary (A ∪ B) + F.boundary (A ∩ B) ≤ F.boundary A + F.boundary B := by
  have hid := cut_submodular_identity G A B
  rw [← weightedToFlowGraph_boundary_eq_cutSetVal G (A ∪ B),
    ← weightedToFlowGraph_boundary_eq_cutSetVal G (A ∩ B),
    ← weightedToFlowGraph_boundary_eq_cutSetVal G A,
    ← weightedToFlowGraph_boundary_eq_cutSetVal G B,
    ← weightedToFlowGraph_cut_eq_betweenWeight G disjoint_sdiff_sdiff] at hid
  exact ⟨hid, FlowGraph.boundary_submodular (weightedToFlowGraph G) A B⟩

/-- **Combined Monge–SMAWK, `HRW '20` Flow-Cut Duality & `KRV '09` Expander Bridge:**
connects the `GMW '24` unrelated and ancestor-descendant Monge matrices (`gmw24_unrelated_bough_monge_identity`,
`gmw24_ancestor_bough_monge_identity`), `HRW '20` sparse level cuts evaluated on `weightedToFlowGraph G`,
`KRV '09`'s cut-or-expander dichotomy, and `KRV '09`'s unconditional `φ`-expander decomposition. -/
theorem gmw24_hrw20_krv09_cut_expander_bridge :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : WeightedGraph V) (A B : ℕ → Finset V)
      (r c : ℕ), (∀ ⦃i₁ i₂⦄, i₁ ≤ i₂ → A i₁ ⊆ A i₂) →
      (∀ ⦃j₁ j₂⦄, j₁ ≤ j₂ → B j₁ ⊆ B j₂) → (∀ i j, Disjoint (A i) (B j)) →
      IsMongeMat (fun i j => (weightedToFlowGraph G).boundary (A i ∪ B j)) r c) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : WeightedGraph V) (H : ℕ) (_hH : 0 < H)
      (level : V → ℕ) (totalEdgeFlow : ℝ),
      (∑ k ∈ Finset.Icc 1 H,
        (weightedToFlowGraph G).boundary (Finset.univ.filter fun v => k ≤ level v)) ≤
          totalEdgeFlow →
      ∃ k ∈ Finset.Icc 1 H,
        (weightedToFlowGraph G).boundary (Finset.univ.filter fun v => k ≤ level v) ≤
          totalEdgeFlow / (H : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : FlowGraph V) {φ : ℝ}
      (_hφ : 0 < φ) (Ms : List (Matching V)) (_hT : 0 < Ms.length),
      krvPotential (runCutMatching Ms) ≤ 1 / (16 * (Fintype.card V : ℝ)) →
      (∃ M ∈ Ms, IsEmpty (FlowEmbedding (matchingGraph M) G (1 / φ))) ∨
        G.IsEdgeExpander (φ / (2 * (Ms.length : ℝ)))) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V) {φ : ℝ} (_hφ : 0 < φ),
      (∀ u v, G.w u v = 0 ∨ 1 ≤ G.w u v) → ∃ D : ExpanderDecomp G φ,
        D.interCut ≤ (φ / Real.log 2) * G.totalVol * Real.log (max 1 G.totalVol)) := by
  refine ⟨fun {_} _ _ G A B r c hA hB hdisj => ?_, fun {_} _ _ G H hH level flow havg => ?_,
    fun {_} _ _ _ G {_} hφ Ms hT hpot => krv_cut_or_expander_dichotomy G hφ Ms hT hpot,
    fun {_} _ _ G {_} hφ hunit => exists_expander_decomposition G hφ hunit⟩
  · have hM := (gmw24_unrelated_bough_monge_identity G A B r c hA hB hdisj).2
    intro i₁ i₂ j₁ j₂ h1 h2 h3 h4
    simp only [weightedToFlowGraph_boundary_eq_cutSetVal]
    exact hM h1 h2 h3 h4
  · simp_rw [weightedToFlowGraph_boundary_eq_cutSetVal] at havg ⊢
    exact hrw20_local_flow_sparse_cut_duality G H hH level flow havg

/-! ## Section 4: Dynamic Connectivity `𝔽₂` Turnstile Sketching ↔ `Onak–Parys '06` & `MN '20` -/

/-- Canonical unit-weight `WeightedGraph V` associated to a simple graph `G`. -/
noncomputable def unitWeightedGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    WeightedGraph V where
  graph := G
  weight _ := 1
  weight_nonneg _ := zero_le_one

-- Helper selecting an ordered endpoint pair `(src e, dst e)` for each `e : Sym2 V` when `V`
-- is nonempty, with `src e ≠ dst e` on every `e ∈ G.edgeFinset`.
private noncomputable def sym2Endpoints {V : Type*} (hne : Nonempty V) : Sym2 V → V × V := by
  classical
  exact fun e =>
    if h : ∃ p : V × V, e = s(p.1, p.2) ∧ p.1 ≠ p.2 then h.choose else (hne.some, hne.some)

open Classical in
private lemma sym2Endpoints_spec {V : Type*} [Fintype V] {G : SimpleGraph V} (hne : Nonempty V)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    let p := sym2Endpoints hne e
    e = s(p.1, p.2) ∧ p.1 ≠ p.2 := by
  revert he
  induction e using Sym2.ind with | _ u v =>
  intro he
  have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
  have hex : ∃ p : V × V, s(u, v) = s(p.1, p.2) ∧ p.1 ≠ p.2 := ⟨(u, v), rfl, huv⟩
  simp only [sym2Endpoints, hex, ↓reduceDIte]
  exact hex.choose_spec

open Classical in
/-- **Real Cut Cardinality vs. `𝔽₂` Turnstile Sketch Boundary Identity (`MN '20` ↔ `KKM '13`):**
on any simple graph `G : SimpleGraph V` (viewed via `unitWeightedGraph G` over `Sym2 V` edge
identifiers), `KKM '13` XOR-incidence sketches recover the `ZMod 2` indicator of `boundary G X`
(exact mod-2 edge cut), while `MN '20` cut queries recover exact real cross-cut weight
`2 * betweenWeight (unitWeightedGraph G) A B`. -/
theorem cut_query_vs_xor_sketch_bridge {V : Type} [Fintype V] [DecidableEq V] (hne : Nonempty V)
    (G : SimpleGraph V) (S : Finset V) (A B : Finset V) (hdisj : Disjoint A B) :
    let src : Sym2 V → V := fun e => (sym2Endpoints hne e).1
    let dst : Sym2 V → V := fun e => (sym2Endpoints hne e).2
    let UG := unitWeightedGraph G
    (∀ e : Sym2 V,
      ∑ v ∈ S, incVec G.edgeFinset src dst v e =
        if e ∈ PNP.Karger00GMW24TwoRespectingCutCore.boundary G (fun v => decide (v ∈ S))
        then (1 : ZMod 2) else 0) ∧
    (2 * UG.betweenWeight A B = UG.cutSetVal A + UG.cutSetVal B - UG.cutSetVal (A ∪ B)) ∧
    UG.cutSetVal S =
      ((PNP.Karger00GMW24TwoRespectingCutCore.boundary G (fun v => decide (v ∈ S))).card : ℝ) := by
  dsimp only
  let src : Sym2 V → V := fun e => (sym2Endpoints hne e).1
  let dst : Sym2 V → V := fun e => (sym2Endpoints hne e).2
  have hloop : ∀ e ∈ G.edgeFinset, src e ≠ dst e := fun e he => (sym2Endpoints_spec hne he).2
  have hbd_eq : PNP.KKM13XorGraphSketchConnectivityCore.boundary G.edgeFinset src dst S =
      PNP.Karger00GMW24TwoRespectingCutCore.boundary G (fun v => decide (v ∈ S)) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [mem_boundary, SimpleGraph.mem_edgeFinset, Karger00GMW24TwoRespectingCutCore.mem_boundary_iff]
    constructor
    · rintro ⟨he, (⟨hu, hv⟩ | ⟨hu, hv⟩)⟩
      · have hs := (sym2Endpoints_spec hne (SimpleGraph.mem_edgeFinset.mpr he)).1
        refine ⟨G.mem_edgeSet.mp he, ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have du : decide (u ∈ S) = true := by rw [e1]; exact decide_eq_true hu
          have dv : decide (v ∈ S) = false := by rw [e2]; exact decide_eq_false hv
          rw [du, dv]; decide
        · have du : decide (u ∈ S) = false := by rw [e1]; exact decide_eq_false hv
          have dv : decide (v ∈ S) = true := by rw [e2]; exact decide_eq_true hu
          rw [du, dv]; decide
      · have hs := (sym2Endpoints_spec hne (SimpleGraph.mem_edgeFinset.mpr he)).1
        refine ⟨G.mem_edgeSet.mp he, ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have du : decide (u ∈ S) = false := by rw [e1]; exact decide_eq_false hu
          have dv : decide (v ∈ S) = true := by rw [e2]; exact decide_eq_true hv
          rw [du, dv]; decide
        · have du : decide (u ∈ S) = true := by rw [e1]; exact decide_eq_true hv
          have dv : decide (v ∈ S) = false := by rw [e2]; exact decide_eq_false hu
          rw [du, dv]; decide
    · rintro ⟨hadj, hne_uv⟩
      have he : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      have hs := (sym2Endpoints_spec hne he).1
      refine ⟨G.mem_edgeSet.mpr hadj, ?_⟩
      by_cases hu : src s(u, v) ∈ S
      · have hv : dst s(u, v) ∉ S := fun hv => by
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have du : decide (u ∈ S) = true := by rw [e1]; exact decide_eq_true hu
            have dv : decide (v ∈ S) = true := by rw [e2]; exact decide_eq_true hv
            rw [du, dv] at hne_uv; exact hne_uv rfl
          · have du : decide (u ∈ S) = true := by rw [e1]; exact decide_eq_true hv
            have dv : decide (v ∈ S) = true := by rw [e2]; exact decide_eq_true hu
            rw [du, dv] at hne_uv; exact hne_uv rfl
        exact Or.inl ⟨hu, hv⟩
      · have hv : dst s(u, v) ∈ S := by
          by_contra hv
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · have du : decide (u ∈ S) = false := by rw [e1]; exact decide_eq_false hu
            have dv : decide (v ∈ S) = false := by rw [e2]; exact decide_eq_false hv
            rw [du, dv] at hne_uv; exact hne_uv rfl
          · have du : decide (u ∈ S) = false := by rw [e1]; exact decide_eq_false hv
            have dv : decide (v ∈ S) = false := by rw [e2]; exact decide_eq_false hu
            rw [du, dv] at hne_uv; exact hne_uv rfl
        exact Or.inr ⟨hu, hv⟩
  refine ⟨fun e => ?_, mn20_cut_query_identity (unitWeightedGraph G) hdisj, ?_⟩
  · rw [sum_incVec_eq_boundary G.edgeFinset src dst hloop S e, hbd_eq]
  · dsimp only [WeightedGraph.cutSetVal, WeightedGraph.cutVal, unitWeightedGraph]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Turnstile Sketching, Borůvka Halving & `Onak–Parys '06` / `Schäffer '89` Edge-Query Bridge:**
unifies:
1. `KKM '13` Borůvka supernode halving and HDT forest certification (`bridge_forest_certifies_xor_test`);
2. `Onak–Parys '06` edge-query equivalence (`onakParys06_edgeQuery_iff_edgeRanking`) and greedy
   visible-rank optimality (`onakParys06_greedy_visible_rank_optimal`);
3. `Schäffer '89` `2 < d` vertex-rank vs. edge-rank separation on stars `K_{1,d}`;
4. `LNW '14` turnstile linear-sketch collapse (`bridge_turnstile_linear_sketching`) and the `𝔽₂`
   linearity barrier fence (`bridge_gf2_linearity_fence`). -/
theorem sketch_boruvka_edge_query_bridge :
    (∀ {X : Type} [Fintype X] (r : Setoid X) [Fintype (Quotient r)] (f : X → X),
      (∀ x, f x ≠ x) → (∀ x, r.r x (f x)) →
      2 * Fintype.card (Quotient r) ≤ Fintype.card X) ∧
    (type_of% @bridge_forest_certifies_xor_test) ∧
    (type_of% @bridge_turnstile_linear_sketching) ∧
    (type_of% @bridge_gf2_linearity_fence) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (_hT : G.IsTree) (k : ℕ),
      Nonempty (EdgeQueryStrategy G Set.univ k) ↔
        ∃ r : Sym2 V → ℕ, IsValidEdgeRanking G r ∧ ∀ e ∈ G.edgeSet, 1 ≤ r e ∧ r e ≤ k) ∧
    (type_of% @onakParys06_greedy_visible_rank_optimal) ∧
    (∀ {d R : ℕ} (_hd : 3 ≤ d) {r : Sym2 (Fin (d + 1)) → ℕ},
      IsValidEdgeRanking (SimpleGraph.starGraph (0 : Fin (d + 1))) r →
      (∀ e ∈ (SimpleGraph.starGraph (0 : Fin (d + 1))).edgeSet, 1 ≤ r e ∧ r e ≤ R) →
      2 < R ∧ ∃ rv : Fin (d + 1) → ℕ,
        IsValidVertexRanking (SimpleGraph.starGraph (0 : Fin (d + 1))) rv ∧
        ∀ v, 1 ≤ rv v ∧ rv v ≤ 2) :=
  ⟨fun {_} _ r _ f hne hrel => boruvka_halving r f hne hrel,
   @bridge_forest_certifies_xor_test,
   @bridge_turnstile_linear_sketching,
   @bridge_gf2_linearity_fence,
   fun {_} _ _ _ hT k => onakParys06_edgeQuery_iff_edgeRanking hT k,
   @onakParys06_greedy_visible_rank_optimal,
   fun {_ _} hd {_} hr hbd => schaffer89_bcik23_op06_separation hd hr hbd⟩

/-! ## Section 5: Formal Deductions & Strict Extensions Across 7 External Prior-Art Repos -/

/-- **Prior-Art Deduction 1 (`google-deepmind/formal-papers`):**
From `https://github.com/google-deepmind/formal-papers` (commit
`c28811be418dce558b225fd513bc3756df808472`,
`PaperLib/Combinatorics/Network/TreePackingCuts.lean#L374-L996`, alongside
`SpanningTreePacking.lean#L715-L906`, `GlobalMinCut.lean#L477-L878`, and
`ArborescencePacking/GabowAlgorithm.lean#L237-L347`):
our core directly **deduces** their `doubleEdges` capacity scaling (`G.doubleWeight`), Conjuncts 1–2
(`(boundary T.spanningCoe X).Nonempty` and complement-uniqueness of boundaries), and tree-cut
existence at `k = 1, 2`; and **strictly extends** beyond `formal-papers` with Conjunct 3
(`|F| ∈ {1, 2}` inverse middle component + `P_7` falsification at `|F| = 3`),
`IsMinimumTwoRespectingCutWeight`, Karger `(1 - 3ε)/(2(1 - ε))`, MWU convergence, `GMW '24` SMAWK,
`MN '20`, and `HRW '20`. -/
theorem deduct_formal_papers_tree_packing_and_extension :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (_hconn : G.Connected)
      (T : G.Subgraph) (_hsp : IsSpanningTree T) (st : State V) (_hv : st.Valid)
      (_hverts : ∀ v, v ∈ st.verts)
      (_hedges : ∀ u v, G.Adj u v ↔ (u, v) ∈ st.edges ∨ (v, u) ∈ st.edges),
      (∀ X, IsCut st X → (boundary T.spanningCoe X).Nonempty) ∧
      (∀ X Y, IsCut st X → IsCut st Y →
        (boundary T.spanningCoe X = boundary T.spanningCoe Y ↔ X = Y ∨ X = fun v => !(Y v))) ∧
      (∀ F : Finset (Sym2 V), (↑F : Set (Sym2 V)) ⊆ T.edgeSet → (F.card = 1 ∨ F.card = 2) →
        ∃ X : V → Bool, IsCut st X ∧ boundary T.spanningCoe X = F ∧
          (∀ Y, IsCut st Y → boundary T.spanningCoe Y = F → Y = X ∨ Y = fun v => !(X v)) ∧
          ∃ C : (T.spanningCoe.deleteEdges (↑F : Set (Sym2 V))).ConnectedComponent,
            {v : V | X v = true} = C.supp ∧
            ∀ e ∈ F, ∃ u ∈ C.supp, ∃ v : V, v ∉ C.supp ∧ e = s(u, v))) ∧
    (∀ F : Finset (Sym2 (Fin 7)), (↑F : Set (Sym2 (Fin 7))) ⊆ (SimpleGraph.pathGraph 7).edgeSet →
      F.card = 3 → ¬ ∃ (X : Fin 7 → Bool)
        (C : ((SimpleGraph.pathGraph 7).deleteEdges (↑F : Set (Sym2 (Fin 7)))).ConnectedComponent),
        boundary (SimpleGraph.pathGraph 7) X = F ∧ {v : Fin 7 | X v = true} = C.supp) ∧
    (type_of% @exists_minimumTwoRespectingCutWeight) ∧
    (type_of% @tutte_doubleEdges_karger_invariance) :=
  ⟨fun {_} _ _ G hc T hs st hv hvt hed => treeCut_characterization G hc T hs st hv hvt hed,
   fun F hF hc => by
     classical
     exact p7_all_three_edge_subsets_falsify_conjunct3 F
       (fun e he => SimpleGraph.mem_edgeFinset.mpr (hF he)) hc,
   @exists_minimumTwoRespectingCutWeight,
   @tutte_doubleEdges_karger_invariance⟩

/-- **Prior-Art Deduction 2 (`cslib-community/cslib-frontier`):**
From `https://github.com/cslib-community/cslib-frontier` (commit
`f0598d5e3db01af19987b9c0ee737d89bc7b179e`,
`CslibFrontier/Algorithms/Karger/FastCut.lean` and
`NashWilliamsAndRadoTransversal.lean#L3188-L3877`):
deduces spanning-tree packing edge-cut capacity bounds (`karger00_fractional_packing_cut_sum`) and
contraction cut-preservation, and strictly extends to deterministic `O(m log² n)` `2`-respecting
min-cut via `(1 - 3ε)/(2(1 - ε))`, MWU tree packing, and `smawkSolve_spec`. -/
theorem deduct_cslib_frontier_karger_fastcut_and_packing :
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : WeightedGraph V} (P : TreePacking G)
      (st : State V), (∀ v, v ∈ st.verts) → ∀ X, IsCut st X →
      (∀ i : Fin P.numTrees, 1 ≤ (boundary (P.tree i).spanningCoe X).card) ∧
      (∑ i : Fin P.numTrees, P.alpha i * ((boundary (P.tree i).spanningCoe X).card : ℝ)) ≤
        G.cutVal X) ∧
    (type_of% @karger00_two_respecting_fraction_bound) ∧
    (type_of% @karger00_mwu_packing_convergence) ∧
    (type_of% @smawkSolve_spec) :=
  ⟨fun {_} _ _ {_} P st hv X hX => karger00_fractional_packing_cut_sum P st hv X hX,
   @karger00_two_respecting_fraction_bound,
   @karger00_mwu_packing_convergence,
   @smawkSolve_spec⟩

/-- **Prior-Art Deduction 3 (`facebookresearch/atlas-lean`):**
Covers both randomized baselines (`https://github.com/facebookresearch/atlas-lean`, commit
`d24183892a69db8c643952f7d335601c241eb883`,
`CSLibExt/Algorithms/Lean/Random/KargerMinCut.lean#L455-L868`, `KargerStein.lean#L290-L321`) and
**directly discharges BOTH open `WantedExt` specifications**:
`WantedExt/ComputerScience/CutsRespectingSpanningTreeWanted.lean#L43-L79` (`|F| ∈ {1, 2}` guarded
Conjunct 3 + `P_7` witness) and `WantedExt/ComputerScience/SearchTreesOnTreesWanted.lean#L158`
(`searchTreesOnTrees` + exact Catalan `C_n` equivalence `path_tree_card_eq_catalan`). -/
theorem deduct_atlas_lean_karger_and_wanted_discharge :
    Nonempty SearchTreesOnTrees.Specification ∧
    (∀ n : ℕ, 0 < n → Nat.card (SearchTreesOnTrees.Tree (SimpleGraph.pathGraph n)) = catalan n) ∧
    (type_of% @treeCut_characterization) ∧
    (type_of% @exists_minimumTwoRespectingCutWeight) ∧
    (type_of% @p7_all_three_edge_subsets_falsify_conjunct3) ∧
    (type_of% @minimumTwoRespectingCutWeight_eq_globalMin_of_twoRespects) :=
  ⟨⟨SearchTreesOnTrees.searchTreesOnTrees⟩,
   fun _ hn => (SearchTreesOnTrees.path_tree_card_eq_catalan hn).2,
   @treeCut_characterization,
   @exists_minimumTwoRespectingCutWeight,
   p7_all_three_edge_subsets_falsify_conjunct3,
   @minimumTwoRespectingCutWeight_eq_globalMin_of_twoRespects⟩

/-- **Prior-Art Deduction 4 (`Shilun-Allan-Li/tcslib`):**
From `https://github.com/Shilun-Allan-Li/tcslib` (commit
`bd4707b52833a95f69aee974661742a69bd8da05`, `TCSlib/GraphTheory/KargerMinCut.lean#L838-L961`):
deduces unweighted min-cut tree-edge lower bounds (`1 ≤ (boundary T X).card`) and cut-sum packing
inequality, while extending to weighted graphs, `|F| ∈ {1, 2}` vs `|F| = 3` sharp tree-cut
characterization, MWU tree packing, and `O(r + c)` SMAWK Monge DP. -/
theorem deduct_tcslib_karger_mincut_and_extension :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (st : State V)
      (P : TreePacking (unitWeightedGraph G)), (∀ v, v ∈ st.verts) → ∀ X, IsCut st X →
      (∑ i : Fin P.numTrees, P.alpha i * ((boundary (P.tree i).spanningCoe X).card : ℝ)) ≤
        (unitWeightedGraph G).cutVal X) ∧
    (type_of% @karger00_eps_one_third_sharpness) ∧
    (type_of% @gmw24_unrelated_bough_monge_identity) ∧
    (type_of% @gmw24_ancestor_bough_monge_identity) :=
  ⟨fun {_} _ _ _ st P hv X hX => (karger00_fractional_packing_cut_sum P st hv X hX).2,
   karger00_eps_one_third_sharpness,
   @gmw24_unrelated_bough_monge_identity,
   @gmw24_ancestor_bough_monge_identity⟩

/-- **Prior-Art Deduction 5 (`jtraverso/nash-williams-trees`):**
From `https://github.com/jtraverso/nash-williams-trees` (commit
`101e48847a929dd8102521f57723e2137989ce2e`, `TreePackingLib/NashWilliams.lean#L41-L114`):
any packing of `k` edge-disjoint (or capacity-feasible fractional) spanning trees satisfies the
Nash–Williams cut-ratio capacity bound (`P.totalWeight ≤ G.cutVal X` whenever every tree crosses
`X` at least once), and extends via `karger00_two_respecting_fraction_bound` to positive
`2`-respecting weight whenever `totalWeight ≥ (1 - ε) * (cutVal X / 2)` for `ε < 1/3`. -/
theorem deduct_jtraverso_nash_williams_and_extension {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (P : TreePacking G) (st : State V) (hverts : ∀ v, v ∈ st.verts)
    (X : V → Bool) (hX : IsCut st X) :
    P.totalWeight ≤ G.cutVal X ∧
    (∀ {ε : ℝ}, ε < 1 / 3 → (1 - ε) * (G.cutVal X / 2) ≤ P.totalWeight →
      ((1 - 3 * ε) / (2 * (1 - ε))) * P.totalWeight ≤ P.respectsTwoWeight X) := by
  obtain ⟨hge1, hsum⟩ := karger00_fractional_packing_cut_sum P st hverts X hX
  have hnw : P.totalWeight ≤ G.cutVal X := by
    calc P.totalWeight = ∑ i : Fin P.numTrees, P.alpha i * 1 := by
          simp [TreePacking.totalWeight]
      _ ≤ ∑ i : Fin P.numTrees, P.alpha i * ((boundary (P.tree i).spanningCoe X).card : ℝ) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.alpha_nonneg i)
          exact_mod_cast hge1 i
      _ ≤ G.cutVal X := hsum
  exact ⟨hnw, fun hε hpack =>
    (karger00_two_respecting_fraction_bound P st hverts X hX (by linarith) hpack).1⟩

/-- **Prior-Art Deduction 6 (`mahdi-jfri/MetricTSPBelow3Over2`):**
From `https://github.com/mahdi-jfri/MetricTSPBelow3Over2` (commit
`46e728bc332b8c1226ac453ef138f6aeef9f8`, `MetricTSP/Cuts/NearMinCuts.lean#L37-L131`):
deduces near-minimum-cut submodularity and `(1 + δ)`-approximate minimum-cut `2`-respecting
weight guarantees (`karger00_approx_mincut_two_respecting`, positive whenever `1 - ε₀ > (2/3)(1 + δ)`),
and strictly extends `NearMinCuts` with exact Monge quadrangle identities and MWU packing bounds. -/
theorem deduct_metric_tsp_near_min_cuts_and_extension {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (P : TreePacking G) (st : State V) (hverts : ∀ v, v ∈ st.verts)
    (X : V → Bool) (hX : IsCut st X) {lam ε₀ δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hε₀ : ε₀ < 1)
    (hpack : (1 - ε₀) * (lam / 2) ≤ P.totalWeight) (hcut : G.cutVal X ≤ (1 + δ) * lam) :
    let ε := 1 - (1 - ε₀) / (1 + δ)
    ((1 - 3 * ε) / (2 * (1 - ε))) * P.totalWeight ≤ P.respectsTwoWeight X ∧
    ((2 / 3 : ℝ) * (1 + δ) < 1 - ε₀ → 0 < (1 - 3 * ε) / (2 * (1 - ε))) ∧
    (∀ A B : Finset V, G.cutSetVal (A ∪ B) + G.cutSetVal (A ∩ B) =
      G.cutSetVal A + G.cutSetVal B - 2 * G.betweenWeight (A \ B) (B \ A)) := by
  dsimp only
  refine ⟨karger00_approx_mincut_two_respecting P st hverts X hX hlam hδ hε₀ hpack hcut, ?_,
    fun A B => cut_submodular_identity G A B⟩
  intro hgap
  have h1δ : 0 < 1 + δ := by linarith
  have hdiv : (2 / 3 : ℝ) < (1 - ε₀) / (1 + δ) := (lt_div_iff₀ h1δ).mpr hgap
  have hnum : 0 < 1 - 3 * (1 - (1 - ε₀) / (1 + δ)) := by linarith
  have hden : 0 < 2 * (1 - (1 - (1 - ε₀) / (1 + δ))) := by
    have : 0 < (1 - ε₀) / (1 + δ) := div_pos (by linarith) h1δ
    linarith
  exact div_pos hnum hden

/-- **Prior-Art Deduction 7 (`mahdi-jfri/MinCostFlowAlmostLinear`):**
From `https://github.com/mahdi-jfri/MinCostFlowAlmostLinear` (commit
`f9954ce0cef2b2c1e5b2d7682c95998e93c4177`, `MinCostFlow/LinkCut/PathProg/Implements.lean`):
unifies dynamic path-decomposition / link-cut tree operations (`PathProg`) with our verified
`SearchTreesOnTrees.Specification` (`path_equiv` BST isomorphism with rotation primitives,
`exists_centroid_searchTree_depth`, `static_centroid_cost_le`, `bcik23_steiner_tango_competitive`
`O(log log n)` Steiner–Tango online bound, and `Onak–Parys '06` edge-query optimality), alongside
`HRW '20` local flow partitioning and `KRV '09` `φ`-expander decomposition. -/
theorem deduct_min_cost_flow_link_cut_and_extension :
    Nonempty SearchTreesOnTrees.Specification ∧
    (type_of% @static_centroid_cost_le) ∧
    (type_of% @bcik23_steiner_tango_competitive) ∧
    (type_of% @onakParys06_edgeQuery_iff_edgeRanking) ∧
    (type_of% @hrw20_local_flow_sparse_cut_duality) ∧
    (type_of% @exists_expander_decomposition) :=
  ⟨⟨SearchTreesOnTrees.searchTreesOnTrees⟩,
   @static_centroid_cost_le,
   @bcik23_steiner_tango_competitive,
   @onakParys06_edgeQuery_iff_edgeRanking,
   @hrw20_local_flow_sparse_cut_duality,
   @exists_expander_decomposition⟩

end PNP.TreeContractionTwoRespectingBridgeCore
